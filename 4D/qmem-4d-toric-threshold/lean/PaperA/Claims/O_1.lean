module

public import PaperA.NativeCriticalEncodingRowClosure
public import PaperA.RelayChamberFourReversibleGap
public import PaperA.RelayChamberThreeAppendixOClosed
public import PaperA.NativeCriticalWindowGeneralRates

/-!
# O.1 · Logical gap near the transition

Paper label: crit:thm:pinched-gap.

Checked Lean declarations:
- `PaperA.Relay.ThreeTorus.signed_gap_paperWidth_and_criticalWindow_of_provedRows`
- `PaperA.Relay.ThreeTorus.logicalFiberGap_paperCritical_full_window`
- `PaperA.Relay.Tube.nativeReversible_signed_gap_paperWidth_and_criticalWindow`
- `PaperA.NativeCriticalEncoding.native_four_dimensional_fiber_gap_in_cold_window`
- `PaperA.LowTemperature.native_four_dimensional_general_rate_gap_in_cold_window`

The following Lean source blocks belong to this result. The build restores each
block to its original module so that shared imports and private declarations
retain their original scope.
-/

-- P1 SOURCE PaperA.RelayChamberFourAppendixO block
/-
module

public import PaperA.RelayChamberCriticalRowWindow
public import PaperA.IsingCriticalFreeCubeRows

/-! Four-dimensional Appendix O.1, with the critical box rows proved
on the native Ising lattice. Both signed estimates share one constant. -/

@[expose] public section
namespace PaperA.Relay.Tube

noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.Ising PaperA.Ising.Xi PaperA.Ising.StaticWinding
open PaperA.Ising.GaussianReflection PaperA.Relay PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.PauliQuotient PaperA.LogicalFiber

set_option maxHeartbeats 1300000 in
theorem nativePinched_signed_gap_paperWidth_and_criticalWindow :
    ∃ C > (0 : ℝ), ∃ c₁ > (0 : ℝ),
      ∀ {L R : ℕ} [NeZero L] (hL : 5 ≤ L) (_ : 0 < R) (_ : 20*R ≤ L)
        {K g : ℝ} (low : plusCriticalCoupling/2 ≤ K) (_ : 0 < g)
        (base : SyndromeSection hL) (χ : logicalKernel hL →ₗ[Bit] Bit) (_ : χ ≠ 0)
        (rates : SingleFaceKMSRates (L := L))
        (_ : ∀ s e, g ≤ (nativeKMSSignedSystem hL (fun _ => nativeXiPaperPenalty K)
          (fun _ => nativeXiPaperPenalty K) base χ rates).rate s e)
        (f : Syndrome (L := L) → ℝ),
        let w := nativeXiPaperPenalty K
        let sys := nativeKMSSignedSystem hL (fun _ => w) (fun _ => w) base χ rates
        let hK : 0 < K := (div_pos plusCriticalCoupling_pos (by norm_num : (0 : ℝ) < 2)).trans_le low
        let cost := criticalChamberCost L R
        (g*Real.exp (-(C*(cost+plusCriticalInverseAxialLength K hK*(L : ℝ))))) *
          (∑ s, sys.π s * (f s)^2) ≤ sys.energy f ∧
        (max (plusCriticalCoupling-K) 0*(R : ℝ)^2 ≤ c₁ →
          (g*Real.exp (-(C*cost)))*(∑ s, sys.π s*(f s)^2) ≤ sys.energy f) := by
  let K₀ := plusCriticalCoupling/2
  let W := nativeXiPaperPenalty K₀
  let A := infraredFirstRowConstant criticalRowInfraredAmplitude
  let B := infraredSquareRowConstant criticalRowInfraredAmplitude
  let M := chamberPhysicalWindowFactor K₀
  let c₁ := 1/(128*A*M)
  let C := 20850+639*W+6*(162+648*(2*B))*(M*c₁)^2
  have h₀ : 0 < K₀ := div_pos plusCriticalCoupling_pos (by norm_num)
  have hW : 0 < W := nativeXiPaperPenalty_pos h₀
  have hA : 0 < A := by
    unfold A infraredFirstRowConstant
    positivity [criticalRowInfraredAmplitude_pos]
  have hB : 0 ≤ B := by
    unfold B infraredSquareRowConstant
    positivity [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hM : 0 < M := by
    have e : 0 < Real.exp (2*K₀)-1 := sub_pos.mpr
      (by simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr (show 0 < 2*K₀ by positivity))
    unfold M chamberPhysicalWindowFactor
    positivity
  have width : 64*A*(M*c₁) ≤ 1 := by
    have half : 64*A*(M*c₁) = (1 : ℝ)/2 := by
      unfold c₁
      field_simp [hA.ne',hM.ne']
      ring
    rw [half]
    norm_num
  have Ccompare : 20790+639*W ≤ C := by
    have extra : 0 ≤ 6*(162+648*(2*B))*(M*c₁)^2 := by positivity
    unfold C
    linarith only [extra]
  refine ⟨C,by unfold C; positivity,c₁,by unfold c₁; positivity,?_⟩
  intro L R inst hL hR thin K g low hg base χ nonzero rates floor f w sys hK cost
  have room : 10*R+2<L := by omega
  have penalty : nativeXiPaperPenalty K ≤ W := by
    have activity := native_xi_paper_activity_lower h₀ low
    rw [← nativeXiPaperPenalty_activity h₀] at activity
    exact neg_le_neg_iff.mp (Real.exp_le_exp.mp activity)
  have costNonneg : 0 ≤ cost := by
    have size : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
    dsimp only [cost,criticalChamberCost]
    exact add_nonneg
      (add_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity)
        (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg R))))) (Real.log_nonneg size)
  have massNonneg : 0 ≤ plusCriticalInverseAxialLength K hK := by
    rw [← chamberNativeMass_eq_plusCriticalInverseAxialLength hK]
    exact nativeAxialMass_nonnegative _ _
  have normNonneg : 0 ≤ ∑ s, sys.π s*(f s)^2 :=
    Finset.sum_nonneg fun s _ => mul_nonneg (sys.mass_pos s).le (sq_nonneg _)
  have widthBound := nativePinched_signed_gap_at_coupling hL hR room hK penalty hg
    base χ nonzero rates floor f
  have expCompare :
      Real.exp (-(C*(cost+plusCriticalInverseAxialLength K hK*(L : ℝ)))) ≤
        Real.exp (-((20790+639*W)*(cost+plusCriticalInverseAxialLength K hK*(L : ℝ)))) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right Ccompare (by positivity)))
  refine ⟨(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left expCompare hg.le) normNonneg).trans
    widthBound,?_⟩
  intro window
  rcases le_total K plusCriticalCoupling with cold | hot
  · have band : (plusCriticalCoupling-K)*(R : ℝ)^2 ≤ c₁ := by
      simpa only [max_eq_left (sub_nonneg.mpr cold)] using window
    exact nativePinched_signed_gap_cold_plusCriticalPhysicalWindow_of_centerRows
      hL hR room h₀ low cold hA hB width band
      (fun s => (native_critical_free_cube_rows R hR s).1)
      (fun s => (native_critical_free_cube_rows R hR s).2)
      penalty hg base χ nonzero rates floor f
  · have zero : plusCriticalInverseAxialLength K hK = 0 := by
      simp only [plusCriticalInverseAxialLength,dite_eq_right (not_lt_of_ge hot)]
    simpa only [zero,zero_mul,add_zero] using
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left expCompare hg.le) normNonneg).trans
        widthBound

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberFourAppendixO

-- P1 SOURCE PaperA.RelayChamberFourReversibleGap block
/-
module

public import PaperA.RelayChamberFourAppendixO

/-! The four-dimensional O.1 bounds for reversible rates specified
directly on legal syndromes and native update labels. -/

@[expose] public section
namespace PaperA.Relay.Tube

noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.Ising PaperA.Ising.Xi PaperA.Ising.StaticWinding
open PaperA.Relay PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.PauliQuotient PaperA.LogicalFiber

variable {L : ℕ} [NeZero L]

/-- The paper's signed form with any reversible single-face rate
family, using the native syndrome mass and the filling-section sign. -/
def nativeReversibleSignedSystem (hL : 5 ≤ L) (w : ℝ)
    (base : SyndromeSection hL) (χ : logicalKernel hL →ₗ[Bit] Bit)
    (rate : Syndrome (L := L) → SingleFaceLabel L → ℝ)
    (nonneg : ∀ s a, 0 ≤ rate s a)
    (balance : ∀ s a,
      syndromeGibbsWeight (fun _ => w) (fun _ => w) (updateSyndrome hL a s) *
        rate (updateSyndrome hL a s) a = syndromeGibbsWeight (fun _ => w) (fun _ => w) s * rate s a) :
    SignedSystem (Syndrome (L := L)) (SingleFaceLabel L) :=
  { nativeKMSSignedSystem hL (fun _ => w) (fun _ => w) base χ (referenceRelayRates 1 zero_lt_one) with
    rate := rate
    rate_nonneg := nonneg
    balance := balance }

set_option maxHeartbeats 1300000 in
/-- Fixed-neighborhood O.1 for every positive rate floor and every
native reversible update rule. -/
theorem nativeReversible_signed_gap_paperWidth_and_criticalWindow :
    ∃ C > (0 : ℝ), ∃ c₁ > (0 : ℝ),
      ∀ {L R : ℕ} [NeZero L] (hL : 5 ≤ L) (_ : 0 < R) (_ : 20*R ≤ L)
        {K g : ℝ} (low : plusCriticalCoupling/2 ≤ K) (hg : 0 < g)
        (base : SyndromeSection hL) (χ : logicalKernel hL →ₗ[Bit] Bit) (_ : χ ≠ 0)
        (rate : Syndrome (L := L) → SingleFaceLabel L → ℝ) (floor : ∀ s a, g ≤ rate s a)
        (balance : ∀ s a,
          syndromeGibbsWeight (fun _ => nativeXiPaperPenalty K) (fun _ => nativeXiPaperPenalty K)
            (updateSyndrome hL a s) * rate (updateSyndrome hL a s) a =
          syndromeGibbsWeight (fun _ => nativeXiPaperPenalty K) (fun _ => nativeXiPaperPenalty K) s * rate s a)
        (f : Syndrome (L := L) → ℝ),
        let w := nativeXiPaperPenalty K
        let sys := nativeReversibleSignedSystem hL w base χ rate (fun s a => hg.le.trans (floor s a)) balance
        let hK : 0 < K := (div_pos plusCriticalCoupling_pos (by norm_num : (0 : ℝ) < 2)).trans_le low
        let cost := criticalChamberCost L R
        (g*Real.exp (-(C*(cost+plusCriticalInverseAxialLength K hK*(L : ℝ)))))*sys.normSq f ≤ sys.energy f ∧
        (max (plusCriticalCoupling-K) 0*(R : ℝ)^2 ≤ c₁ →
          (g*Real.exp (-(C*cost)))*sys.normSq f ≤ sys.energy f) := by
  obtain ⟨C,hC,c₁,hc₁,bounds⟩ := nativePinched_signed_gap_paperWidth_and_criticalWindow
  let K₀ := plusCriticalCoupling/2
  let W := nativeXiPaperPenalty K₀
  let ρ := PaperA.PairChainSurvival.gw W
  let D := -Real.log ρ
  have K₀pos : 0 < K₀ := div_pos plusCriticalCoupling_pos (by norm_num)
  have ρpos : 0 < ρ := (PaperA.PairChainSurvival.gw_bounds W).1
  have Dnonneg : 0 ≤ D := neg_nonneg.mpr (Real.log_nonpos ρpos.le (PaperA.PairChainSurvival.gw_bounds W).2.le)
  refine ⟨C+D,by linarith,c₁,hc₁,?_⟩
  intro L R inst hL hR thin K g low hg base χ nonzero rate floor balance f w sys hK cost
  let ref := nativeKMSSignedSystem hL (fun _ => w) (fun _ => w) base χ (referenceRelayRates g hg)
  have hw : 0 < w := nativeXiPaperPenalty_pos hK
  have wW : w ≤ W := by
    have order := native_xi_paper_activity_lower K₀pos low
    rw [← nativeXiPaperPenalty_activity K₀pos] at order
    exact neg_le_neg_iff.mp (Real.exp_le_exp.mp order)
  have refFloor (s : Syndrome (L := L)) (a : SingleFaceLabel L) : g*ρ ≤ ref.rate s a := by
    have compare : referenceRateFloor W g ≤ referenceRateFloor w g := by
      rw [referenceRateFloor_eq,referenceRateFloor_eq]
      apply div_le_div_of_nonneg_left hg.le (by positivity)
      exact add_le_add_right
        (inv_anti₀ (by positivity)
          (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (neg_le_neg wW)) 4)) _
    exact compare.trans (native_reference_rate_floor hL base χ hw.le hg s a)
  have refEnergy : ref.energy f ≤ sys.energy f := by
    unfold SignedSystem.energy
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Finset.sum_le_sum
    intro s _
    apply Finset.sum_le_sum
    intro a _
    have rateLe : ref.rate s a ≤ sys.rate s a :=
      ((referenceRelayRates (L := L) g hg).rate_cap a _).trans (floor s a)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left rateLe (ref.mass_pos s).le) (sq_nonneg _)
  have costLarge : 1 ≤ cost := by
    have r : 1 ≤ (R : ℝ) := by exact_mod_cast hR
    have l : 1 ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
    have logL := Real.log_nonneg l
    have logR := Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg R))
    have term : 0 ≤ ((L : ℝ)/R)*Real.log ((R : ℝ)+1) := by positivity
    change 1 ≤ (R : ℝ) + ((L : ℝ)/R)*Real.log ((R : ℝ)+1) + Real.log L
    linarith only [r,term,logL]
  have massNonneg : 0 ≤ plusCriticalInverseAxialLength K hK := by
    rw [← chamberNativeMass_eq_plusCriticalInverseAxialLength hK]
    exact nativeAxialMass_nonnegative _ _
  have compare (t : ℝ) (ht : 1 ≤ t) :
      (g*Real.exp (-((C+D)*t)))*sys.normSq f ≤
        (g*ρ*Real.exp (-(C*t)))*ref.normSq f := by
    have expLe : Real.exp (-(D*t)) ≤ ρ := by
      have h := mul_le_mul_of_nonneg_left ht Dnonneg
      rw [mul_one] at h
      calc
        _ ≤ Real.exp (-D) := Real.exp_le_exp.mpr (neg_le_neg h)
        _ = ρ := by
          change Real.exp (-(-Real.log ρ)) = ρ
          rw [neg_neg,Real.exp_log ρpos]
    have split : -( (C+D)*t) = -(D*t)+ -(C*t) := by ring
    rw [split,Real.exp_add]
    change g*(Real.exp (-(D*t))*Real.exp (-(C*t)))*ref.normSq f ≤ _
    rw [mul_assoc g ρ]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right expLe (Real.exp_pos _).le) hg.le)
      (ref.normSq_nonneg f)
  have general := bounds hL hR thin low (mul_pos hg ρpos) base χ nonzero
    (referenceRelayRates g hg) refFloor f
  have full : 1 ≤ cost+plusCriticalInverseAxialLength K hK*(L : ℝ) :=
    costLarge.trans (le_add_of_nonneg_right (by positivity))
  exact ⟨((compare _ full).trans general.1).trans refEnergy,
    fun window => ((compare _ costLarge).trans (general.2 window)).trans refEnergy⟩

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberFourReversibleGap

-- P1 SOURCE PaperA.RelayChamberThreeAdjacentBridge block
/-
module

public import PaperA.RelayChamberThreeGlobalBridge

/-! Instantiate the bridge word on two adjacent native pinched charts.
The first chart is the coordinate origin, and the second is a transverse
translate. Integer winding is invariant under that relabeling. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical Fin.NatCast
open PaperA.Cubical PaperA.FK PaperA.Ising PaperA.Relay.Tube

variable {L R : ℕ} [NeZero L]

def translateVertex3 (offset x : Vertex L) : Vertex L := fun i => x i+offset i

theorem translateVertex3_shift (offset x : Vertex L) (i : Axis) :
    translateVertex3 offset (shift x i) = shift (translateVertex3 offset x) i := by
  funext j
  by_cases same : j=i
  · simp only [translateVertex3,shift,same,ite_true]
    abel
  · simp [translateVertex3,shift,same]

def translateBond3 (offset : Vertex L) : Bond L ↪ Bond L where
  toFun e := (e.1,translateVertex3 offset e.2)
  inj' := by
    intro e f eq
    change (e.1,translateVertex3 offset e.2) = (f.1,translateVertex3 offset f.2) at eq
    have axis := congrArg (Prod.fst : Bond L → Axis) eq
    have coords := congrArg (Prod.snd : Bond L → Vertex L) eq
    refine Prod.ext axis (funext fun i => ?_)
    exact add_right_cancel (congrFun coords i)

theorem translateBond3_src (offset : Vertex L) (e : Bond L) :
    (graph L).src (translateBond3 offset e) = translateVertex3 offset ((graph L).src e) := rfl

theorem translateBond3_dst (offset : Vertex L) (e : Bond L) :
    (graph L).dst (translateBond3 offset e) = translateVertex3 offset ((graph L).dst e) :=
  (translateVertex3_shift offset e.2 e.1).symm

def translateDirectedBond3 (offset : Vertex L) (b : DirectedBond L) : DirectedBond L :=
  (translateBond3 offset b.1,b.2)

private theorem translateDirectedBond3_source (offset : Vertex L) (b : DirectedBond L) :
    directedSource (translateDirectedBond3 offset b) = translateVertex3 offset (directedSource b) := by
  obtain ⟨e,forward⟩ := b
  cases forward
  · exact translateBond3_dst offset e
  · rfl

private theorem translateDirectedBond3_target (offset : Vertex L) (b : DirectedBond L) :
    directedTarget (translateDirectedBond3 offset b) = translateVertex3 offset (directedTarget b) := by
  obtain ⟨e,forward⟩ := b
  cases forward
  · rfl
  · exact translateBond3_dst offset e

theorem DirectedWalk.translate {u v : Vertex L} {word : List (DirectedBond L)}
    (p : DirectedWalk L u v word) (offset : Vertex L) :
    DirectedWalk L (translateVertex3 offset u) (translateVertex3 offset v) (word.map (translateDirectedBond3 offset)) := by
  induction p with
  | nil u => exact .nil _
  | @cons b v word _ ih =>
    rw [← translateDirectedBond3_source]
    exact .cons (translateDirectedBond3 offset b) ((translateDirectedBond3_target offset b).symm ▸ ih)

theorem directedCycle_translate_winding {u : Vertex L} {word : List (DirectedBond L)}
    (p : DirectedWalk L u u word) (offset : Vertex L) (i : Axis) :
    ((word.map (translateDirectedBond3 offset)).map (axialCutIncrement i)).sum =
      (word.map (axialCutIncrement i)).sum := by
  have displacement : ((word.map (translateDirectedBond3 offset)).map (axialIncrement i)).sum =
      (word.map (axialIncrement i)).sum := by
    rw [List.map_map]
    rfl
  rw [directedWalk_closed_displacement i (p.translate offset),directedWalk_closed_displacement i p] at displacement
  exact mul_left_cancel₀ (by exact_mod_cast NeZero.ne L) displacement

def adjacentCylinderBox3 (station : Axis) (gap : ℕ) (fits : gap+2*R<L) : Axis → Arc L :=
  fun i => ⟨0,if i=station then gap+2*R else 2*R,by split <;> omega⟩

omit [NeZero L] in
private theorem pinchedVertex3_transverse_val (d : Axis) (width : 2*R+1<L)
    (z : PinchedVertex3 (L:=L) (R:=R) d) (i : Axis) (transverse : i≠d) :
    (pinchedVertex3 d width z i).val ≤ 2*R := by
  have bound := (z.2 i).isLt
  simp only [chamberTop,transverse,ite_false] at bound
  simp only [pinchedVertex3,transverse,ite_false,add_zero]
  omega

theorem adjacentCylinderBox3_left (d station : Axis) (gap : ℕ) (fits : gap+2*R<L)
    (width : 2*R+1<L) (z : PinchedVertex3 (L:=L) (R:=R) d) :
    pinchedVertex3 d width z ∈ pairCylinder d (adjacentCylinderBox3 station gap fits) := by
  intro i transverse
  have h := pinchedVertex3_transverse_val d width z i transverse
  change ((pinchedVertex3 d width z i)-0).val ≤ if i=station then gap+2*R else 2*R
  rw [sub_zero]
  split <;> omega

theorem adjacentCylinderBox3_right (d station : Axis) (gap : ℕ) (fits : gap+2*R<L)
    (width : 2*R+1<L) (z : PinchedVertex3 (L:=L) (R:=R) d) :
    translateVertex3 (Pi.single station (gap : Fin L)) (pinchedVertex3 d width z) ∈
      pairCylinder d (adjacentCylinderBox3 station gap fits) := by
  intro i transverse
  have h := pinchedVertex3_transverse_val d width z i transverse
  let v := pinchedVertex3 d width z
  change (v i+(Pi.single station (gap : Fin L) : Vertex L) i-0).val ≤ if i=station then gap+2*R else 2*R
  rw [sub_zero]
  by_cases isStation : i=station
  · subst i
    simp only [Pi.single_eq_same,ite_true]
    have size : (gap : Fin L).val=gap := by rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
    have room : (v station).val+(gap : Fin L).val<L := by rw [size]; exact (Nat.add_le_add_right h _).trans_lt (by omega)
    rw [Fin.val_add_eq_of_add_lt room,size]
    exact (Nat.add_le_add_right (show (v station).val ≤ 2*R from h) gap).trans_eq (Nat.add_comm _ _)
  · simpa only [Pi.single_eq_of_ne isStation,add_zero,isStation,ite_false] using h

/-- Two occupied witnesses in adjacent pinched charts supply an actual
native bridge word, confined to their pair cylinder, with the uniform
slot record bound. The source charges do not enter the construction. -/
structure CylinderBridgeWalkWitness3 (d : Axis) (B : Axis → Arc L) (R : ℕ)
    (occupied leftSupport rightSupport : Finset (Bond L)) where
  leftStart : Vertex L
  rightStart : Vertex L
  leftWalk : List (DirectedBond L)
  rightWalk : List (DirectedBond L)
  leftClosed : DirectedWalk L leftStart leftStart leftWalk
  rightClosed : DirectedWalk L rightStart rightStart rightWalk
  leftSupported : ∀ e ∈ leftWalk.map Prod.fst, e ∈ leftSupport
  rightSupported : ∀ e ∈ rightWalk.map Prod.fst, e ∈ rightSupport
  leftWinding : ∀ i, (leftWalk.map (axialCutIncrement i)).sum=(Pi.single d (1:ℤ) : Axis → ℤ) i
  rightWinding : ∀ i, (rightWalk.map (axialCutIncrement i)).sum=(Pi.single d (1:ℤ) : Axis → ℤ) i
  render : CylinderBridgeWord d B R occupied (pairWalkMask leftWalk rightWalk)

theorem nativePinchedBridge_between3_with_walks (d station : Axis) (gap : ℕ)
    (room : 10*R+2<L) (positive : 0 < R) (spacing : gap+2*R ≤ 10*R+1)
    (port : BoxVertex R) (count : 0 < pinchedChamberCount L R)
    {ω₀ ω₁ : Finset (PinchedBond3 (L:=L) (R:=R) d)}
    (witness₀ : pinchedWitness3 d port ω₀) (witness₁ : pinchedWitness3 d port ω₁)
    (occupied : Finset (Bond L))
    (open₀ : ω₀.map (pinchedEmbedding3 d (by omega) port).edge ⊆ occupied)
    (open₁ : (ω₁.map (pinchedEmbedding3 d (by omega) port).edge).map
      (translateBond3 (Pi.single station (gap : Fin L))) ⊆ occupied) :
    Nonempty (CylinderBridgeWalkWitness3 d (adjacentCylinderBox3 (R:=R) station gap (by omega)) R occupied
      (ω₀.map (pinchedEmbedding3 d (by omega) port).edge)
      ((ω₁.map (pinchedEmbedding3 d (by omega) port).edge).map
        (translateBond3 (Pi.single station (gap : Fin L))))) := by
  have short : 2*R+1<L := by omega
  have hL : 5 ≤ L := by omega
  let f := pinchedEmbedding3 d short port
  let offset : Vertex L := Pi.single station (gap : Fin L)
  let box := adjacentCylinderBox3 station gap (show gap+2*R<L by omega)
  have size (i : Axis) : (box i).width ≤ 10*R+1 := by
    change (if i=station then gap+2*R else 2*R) ≤ _
    split <;> omega
  have gapRoom (i : Axis) (_ : i ≠ d) : (box i).width+1<L := by have := size i; omega
  let chart : CylinderPinchedReference d box R occupied :=
    ⟨hL,room,fun i _ => size i,port,count,ω₀,witness₀,
      adjacentCylinderBox3_left d station gap _ short,open₀⟩
  obtain ⟨a,first,p,firstMem,_,wind₀⟩ := pinchedWitness3_directed_native_winding d short port count witness₀
  obtain ⟨b,second,q,secondMem,_,wind₁⟩ := pinchedWitness3_directed_native_winding d short port count witness₁
  let moved := second.map (translateDirectedBond3 offset)
  have movedMap : moved.map Prod.fst = (second.map Prod.fst).map (translateBond3 offset) := by
    simp only [moved,List.map_map]
    rfl
  have left (e : Bond L) (he : e ∈ first.map Prod.fst) : e ∈ pairCylinderBonds d box := by
    obtain ⟨r,_,rfl⟩ := Finset.mem_map.mp (firstMem e he)
    apply mem_pairCylinderBonds.mpr
    change (graph L).src (f.edge r) ∈ _ ∧ (graph L).dst (f.edge r) ∈ _
    rw [f.src_eq,f.dst_eq]
    exact ⟨chart.chartInside _,chart.chartInside _⟩
  have movedMem (e : Bond L) (he : e ∈ moved.map Prod.fst) :
      e ∈ (ω₁.map f.edge).map (translateBond3 offset) := by
    rw [movedMap] at he
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
    exact Finset.mem_map.mpr ⟨r,secondMem _ hr,rfl⟩
  have right (e : Bond L) (he : e ∈ moved.map Prod.fst) : e ∈ pairCylinderBonds d box := by
    obtain ⟨r,hr,rfl⟩ := Finset.mem_map.mp (movedMem e he)
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hr
    apply mem_pairCylinderBonds.mpr
    rw [translateBond3_src,translateBond3_dst,f.src_eq,f.dst_eq]
    exact ⟨adjacentCylinderBox3_right d station gap _ short _,adjacentCylinderBox3_right d station gap _ short _⟩
  have same (i : Axis) : (first.map (axialCutIncrement i)).sum = (moved.map (axialCutIncrement i)).sum := by
    rw [wind₀,directedCycle_translate_winding q offset i,wind₁]
  let plan := cylinderBridgePlan_for_pair hL d box gapRoom occupied p (q.translate offset) left right
    (fun e he => open₀ (firstMem e he)) (fun e he => open₁ (movedMem e he)) same
  obtain ⟨word⟩ := cylinderBridgeWord_exists chart positive plan
    (pairWalkMask_subset first moved occupied (fun e he => open₀ (firstMem e he)) (fun e he => open₁ (movedMem e he)))
  have movedWind (i : Axis) : (moved.map (axialCutIncrement i)).sum = (Pi.single d (1:ℤ) : Axis → ℤ) i :=
    (directedCycle_translate_winding q offset i).trans (wind₁ i)
  exact ⟨⟨a,translateVertex3 offset b,first,moved,p,q.translate offset,firstMem,movedMem,wind₀,movedWind,word⟩⟩

theorem nativePinchedBridge_between3 (d station : Axis) (gap : ℕ)
    (room : 10*R+2<L) (positive : 0 < R) (spacing : gap+2*R ≤ 10*R+1)
    (port : BoxVertex R) (count : 0 < pinchedChamberCount L R)
    {ω₀ ω₁ : Finset (PinchedBond3 (L:=L) (R:=R) d)}
    (witness₀ : pinchedWitness3 d port ω₀) (witness₁ : pinchedWitness3 d port ω₁)
    (occupied : Finset (Bond L))
    (open₀ : ω₀.map (pinchedEmbedding3 d (by omega) port).edge ⊆ occupied)
    (open₁ : (ω₁.map (pinchedEmbedding3 d (by omega) port).edge).map
      (translateBond3 (Pi.single station (gap : Fin L))) ⊆ occupied) :
    Nonempty (Σ E : Finset (Bond L), CylinderBridgeWord d (adjacentCylinderBox3 (R:=R) station gap (by omega)) R occupied E) := by
  obtain ⟨W⟩ := nativePinchedBridge_between3_with_walks d station gap room positive spacing port count
    witness₀ witness₁ occupied open₀ open₁
  exact ⟨⟨_,W.render⟩⟩

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreeAdjacentBridge

-- P1 SOURCE PaperA.RelayChamberThreeAppendixO block
/-
module

public import PaperA.RelayChamberThreePhysicalGap
public import PaperA.RelayChamberThreeSpatialDecay
public import PaperA.RelayChamberThreeSubcriticalMass
public import PaperA.RelayChamberThreeCriticalExistence

section RelayChamberThreeFiberGap

/-! The infimum of normalized native signed forms over all seven
nontrivial three-dimensional characters has the optimized O.1 bound. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical BigOperators Topology
open Filter PaperA.Cubical PaperA.FK PaperA.Ising PaperA.Ising.Xi PaperA.Relay PaperA.Relay.Tube

variable {L : ℕ} [NeZero L]

def logicalFiberGap (base : FillingSection L) (w : ℝ) (rate : Syndrome L → Plaquette L → ℝ)
    (nonneg : ∀ s a, 0≤rate s a)
    (balance : ∀ s a, syndromeMass w (jump s a)*rate (jump s a) a=syndromeMass w s*rate s a) : ℝ :=
  sInf { e | ∃ (χ : SecondHomology L →ₗ[Bit] Bit), χ≠0 ∧ ∃ f : Syndrome L → ℝ,
    (∑ s, syndromeMass w s*(f s)^2)=1 ∧ e=(signedSystem base χ w rate nonneg balance).energy f }

theorem logicalFiberGap_ge_of_signedForms (base : FillingSection L) (w : ℝ)
    (rate : Syndrome L → Plaquette L → ℝ) (nonneg : ∀ s a, 0≤rate s a)
    (balance : ∀ s a, syndromeMass w (jump s a)*rate (jump s a) a=syndromeMass w s*rate s a)
    (lower : ℝ)
    (bound : ∀ χ : SecondHomology L →ₗ[Bit] Bit, χ≠0 → ∀ f : Syndrome L → ℝ,
      lower*(∑ s, syndromeMass w s*(f s)^2)≤(signedSystem base χ w rate nonneg balance).energy f) :
    lower≤logicalFiberGap base w rate nonneg balance := by
  unfold logicalFiberGap
  apply le_csInf
  · have size : 0<Nat.card {χ : SecondHomology L →ₗ[Bit] Bit // χ≠0} := by
      rw [nontrivialCharacter_card]
      decide
    obtain ⟨χ⟩ := (Nat.card_pos_iff.mp size).1
    exact ⟨(signedSystem base χ.val w rate nonneg balance).energy (fun _ => 1),
      χ.val,χ.property,(fun _ => 1),by simp [syndromeMass_sum],rfl⟩
  · rintro e ⟨χ,nonzero,f,norm,rfl⟩
    simpa only [norm,mul_one] using bound χ nonzero f

theorem logicalFiberGap_critical_penaltyWindow_at_radius {K₀ Kc K I c W g : ℝ}
    (h₀ : 0<K₀) (low : K₀≤K) (lowCritical : K₀≤Kc) (hI : 0≤I) (hc : 0≤c)
    (large : 4≤L) (logLarge : 1≤Real.log (L:ℝ)) (room : 10*criticalChamberRadius L+2<L)
    (small : 48*(1+234*I)*(chamberPhysicalWindowFactor K₀*(c/(1-Real.tanh Kc)))≤1)
    (window : (nativeXiPaperPenalty K-nativeXiPaperPenalty Kc)*((L:ℝ)*Real.log L)≤c)
    (criticalMassZero : freeAxialMass (Real.tanh Kc)=0)
    (infrared : CriticalCubeInfrared (isingNaturalParameter Kc) I)
    (hW : nativeXiPaperPenalty K≤W) (hg : 0<g)
    (base : FillingSection L) (rate : Syndrome L → Plaquette L → ℝ) (floor : ∀ s a, g≤rate s a)
    (balance : ∀ s a, syndromeMass (nativeXiPaperPenalty K) (jump s a)*rate (jump s a) a =
      syndromeMass (nativeXiPaperPenalty K) s*rate s a) :
    let w := nativeXiPaperPenalty K
    let C := 6*physicalCriticalGapConstant W K₀ I (c/(1-Real.tanh Kc))
    g*Real.exp (-(C*Real.sqrt ((L:ℝ)*Real.log L))) ≤
      logicalFiberGap base w rate (fun s a => hg.le.trans (floor s a)) balance := by
  intro w C
  apply logicalFiberGap_ge_of_signedForms
  intro χ nonzero f
  exact signed_gap_critical_penaltyWindow_at_radius h₀ low lowCritical hI hc large logLarge room small
    window criticalMassZero infrared hW hg base χ nonzero rate floor balance f

/-- Uniform in L, temperature, rate family and nontrivial character.
This includes the critical penalty, where the band inequality is zero. -/
theorem logicalFiberGap_critical_penaltyWindow_eventually {K₀ Kc I : ℝ}
    (h₀ : 0<K₀) (lowCritical : K₀≤Kc) (hI : 0≤I)
    (criticalMassZero : freeAxialMass (Real.tanh Kc)=0)
    (infrared : CriticalCubeInfrared (isingNaturalParameter Kc) I) :
    ∃ c>0, ∃ C>0, ∀ᶠ L : ℕ in atTop, ∀ inst : NeZero L, letI := inst
      ∀ {K g : ℝ}, K₀≤K → ∀ (hg : 0<g),
        (nativeXiPaperPenalty K-nativeXiPaperPenalty Kc)*((L:ℝ)*Real.log L)≤c →
      ∀ (base : FillingSection L) (rate : Syndrome L → Plaquette L → ℝ) (floor : ∀ s a, g≤rate s a)
        (balance : ∀ s a, syndromeMass (nativeXiPaperPenalty K) (jump s a)*rate (jump s a) a =
          syndromeMass (nativeXiPaperPenalty K) s*rate s a),
      g*Real.exp (-(C*Real.sqrt ((L:ℝ)*Real.log L))) ≤
        logicalFiberGap base (nativeXiPaperPenalty K) rate (fun s a => hg.le.trans (floor s a)) balance := by
  let δ := 1-Real.tanh Kc
  let u := 48*(1+234*I)*chamberPhysicalWindowFactor K₀
  let c := δ/(1+u)
  let W := nativeXiPaperPenalty K₀
  let C := 6*physicalCriticalGapConstant W K₀ I (c/δ)
  have dn : 0<δ := sub_pos.mpr (Real.tanh_lt_one _)
  have un : 0≤u := mul_nonneg (by positivity) (chamberPhysicalWindowFactor_nonneg h₀)
  have cpos : 0<c := div_pos dn (by linarith)
  have Wpos : 0<W := nativeXiPaperPenalty_pos h₀
  have Cpos : 0<C := by
    unfold C physicalCriticalGapConstant pinchedWidthConstant criticalPortCostConstant
    positivity
  have narrow : 48*(1+234*I)*(chamberPhysicalWindowFactor K₀*(c/δ))≤1 := by
    rw [← mul_assoc]
    change u*(c/δ)≤1
    have eq : c/δ=1/(1+u) := by
      dsimp [c]
      field_simp [dn.ne',show 1+u≠0 by linarith]
    rw [eq,mul_one_div]
    exact (div_le_one (by linarith)).mpr (by linarith)
  refine ⟨c,cpos,C,Cpos,?_⟩
  filter_upwards [critical_radius_eventually_has_room] with L geometry
  intro inst K g low hg window base rate floor balance
  have hW : nativeXiPaperPenalty K≤W := by
    have x := native_xi_paper_activity_lower h₀ low
    rw [← nativeXiPaperPenalty_activity h₀] at x
    have h : -nativeXiPaperPenalty K₀≤-nativeXiPaperPenalty K := Real.exp_le_exp.mp x
    have result : nativeXiPaperPenalty K≤nativeXiPaperPenalty K₀ := by linarith only [h]
    exact result
  exact logicalFiberGap_critical_penaltyWindow_at_radius h₀ low lowCritical hI cpos.le
    geometry.1 geometry.2.1 geometry.2.2 narrow window criticalMassZero infrared hW hg base rate floor balance

end
end PaperA.Relay.ThreeTorus

end
end RelayChamberThreeFiberGap

section RelayChamberThreeSusceptibility

/-! The free Ising susceptibility threshold and the wired plus
threshold coincide in three dimensions. This identifies the
coupling used in the published critical infrared estimate. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical BigOperators Topology
open Filter PaperA.FK PaperA.Ising PaperA.Ising.Xi

def cubeSusceptibility (x : ℝ) (R : ℕ) : ℝ :=
  ∑ v : BoxVertex R, freeLimitPair x 0 (cubeLatticePoint R v)

def finiteSusceptibility (x : ℝ) : Prop :=
  Summable (fun z : FreeLatticeVertex => freeLimitPair x 0 z)

private theorem cubeSusceptibility_eq_sum_map (x : ℝ) (R : ℕ) :
    cubeSusceptibility x R=∑ z ∈ Finset.univ.map
      (⟨cubeLatticePoint R,cubeLatticePoint_injective R⟩ : BoxVertex R ↪ FreeLatticeVertex),
      freeLimitPair x 0 z := by
  unfold cubeSusceptibility
  rw [Finset.sum_map]
  rfl

theorem finiteSusceptibility_iff_cubeSusceptibility_bounded {x : ℝ} (hx : 0≤x) (hx₁ : x≤1) :
    finiteSusceptibility x ↔ BddAbove (Set.range (cubeSusceptibility x)) := by
  constructor
  · intro finite
    refine ⟨∑' z : FreeLatticeVertex, freeLimitPair x 0 z,?_⟩
    rintro _ ⟨R,rfl⟩
    rw [cubeSusceptibility_eq_sum_map]
    exact Summable.sum_le_tsum _ (fun z _ => freeLimitPair_nonneg hx hx₁ 0 z) finite
  · rintro ⟨B,hB⟩
    apply summable_of_sum_le (fun z => freeLimitPair_nonneg hx hx₁ 0 z)
    intro D
    let R := ∑ z ∈ D, volumePadding z
    let emb : BoxVertex R ↪ FreeLatticeVertex := ⟨cubeLatticePoint R,cubeLatticePoint_injective R⟩
    have sub : D⊆Finset.univ.map emb := by
      intro z hz
      have top : volumePadding z≤R :=
        Finset.single_le_sum (f:=volumePadding) (fun _ _ => Nat.zero_le _) hz
      let inside := inFreeCube_mono top (latticePoint_in_padding z)
      exact Finset.mem_map.mpr ⟨vertexOfLatticePoint inside,Finset.mem_univ _,cubeLatticePoint_vertexOfLatticePoint inside⟩
    have bound := Finset.sum_le_sum_of_subset_of_nonneg sub (fun z _ _ => freeLimitPair_nonneg hx hx₁ 0 z)
    exact bound.trans ((cubeSusceptibility_eq_sum_map x R).symm.le.trans (hB ⟨R,rfl⟩))

theorem finiteSusceptibility_of_positive_mass {x : ℝ} (hx : 0<x) (hx₁ : x≤1) (hm : 0<freeAxialMass x) :
    finiteSusceptibility x := by
  obtain ⟨B,a,hB,ha,point⟩ := freeLimitPair_origin_exponential_of_positive_mass hx hx₁ hm
  let t (k : ℕ) := B*Real.exp (-(a*(k:ℝ)))
  let w (k : ℕ) := 26*((k:ℝ)+1)^2*t k
  have tn (k : ℕ) : 0≤t k := mul_nonneg hB.le (Real.exp_pos _).le
  let ρ := Real.exp (-a)
  have rp : 0<ρ := Real.exp_pos _
  have rl : ρ<1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)
  have s₀ := summable_geometric_of_lt_one rp.le rl
  have s₁ := summable_pow_mul_geometric_of_norm_lt_one (R:=ℝ) (r:=ρ) 1
    (by simpa only [Real.norm_eq_abs,abs_of_pos rp] using rl)
  have s₂ := summable_pow_mul_geometric_of_norm_lt_one (R:=ℝ) (r:=ρ) 2
    (by simpa only [Real.norm_eq_abs,abs_of_pos rp] using rl)
  have sum : Summable w := by
    have h := ((s₂.mul_left (26*B)).add (s₁.mul_left (52*B))).add (s₀.mul_left (26*B))
    apply h.congr
    intro k
    unfold w t
    have eq : Real.exp (-(a*(k:ℝ)))=ρ^k := by
      unfold ρ
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [eq]
    ring
  apply (finiteSusceptibility_iff_cubeSusceptibility_bounded hx.le hx₁).mpr
  refine ⟨∑' k, w k,?_⟩
  rintro _ ⟨R,rfl⟩
  have spatial (v : BoxVertex R) :
      latticeSupDistance (cubeLatticePoint R v) 0=cubeSupDistance (cubeCenter R) v := by
    simpa only [cubeLatticePoint_center,sub_zero] using latticeSupDistance_cube_points (cubeCenter R) v
  calc
    cubeSusceptibility x R ≤ ∑ v : BoxVertex R, t (cubeSupDistance (cubeCenter R) v) := by
      unfold cubeSusceptibility
      exact Finset.sum_le_sum (fun v _ => by rw [← spatial]; exact point _)
    _ ≤ ∑ k ∈ Finset.range (2*R+1), w k := weightedCubeShell_sum (cubeCenter R) t tn
    _ ≤ _ := Summable.sum_le_tsum _ (fun k _ => mul_nonneg (by positivity) (tn k)) sum

private theorem cubeInterior_sum_eq_susceptibility (x : ℝ) (R : ℕ) :
    (∑ z ∈ cubeInterior R, freeLimitPair x 0 (cubeLatticePoint (R+1) z))=cubeSusceptibility x R := by
  have stay (u : BoxVertex R) :
      cubeLatticePoint (R+1) ((cubeShellEmbedding R).vertex u)=cubeLatticePoint R u := by
    funext j
    change (((u j).val+1:ℕ):ℤ)-((R+1:ℕ):ℤ)=((u j).val:ℤ)-R
    omega
  change (∑ z ∈ Finset.univ.map (cubeShellEmbedding R).vertex, _)=_
  rw [Finset.sum_map]
  exact Finset.sum_congr rfl fun z _ => by rw [stay]

private theorem cubeBoundary_sum_add_susceptibility (x : ℝ) (R : ℕ) :
    (∑ z ∈ cubeBoundary (R+1), freeLimitPair x 0 (cubeLatticePoint (R+1) z))+
      cubeSusceptibility x R=cubeSusceptibility x (R+1) := by
  have interior (z : BoxVertex (R+1)) : z∉cubeBoundary (R+1) ↔ z∈cubeInterior R := by
    rw [cubeBoundary_not_mem,mem_cubeInterior]
    constructor <;> intro h j <;> have := h j <;> omega
  have apart : Disjoint (cubeBoundary (R+1)) (cubeInterior R) :=
    Finset.disjoint_left.mpr fun z hb hi => (interior z).mpr hi hb
  have cover : cubeBoundary (R+1)∪cubeInterior R=Finset.univ := by
    ext z
    simp only [Finset.mem_union,Finset.mem_univ,iff_true]
    by_cases h : z∈cubeBoundary (R+1)
    · exact .inl h
    · exact .inr ((interior z).mp h)
  rw [← cubeInterior_sum_eq_susceptibility,← Finset.sum_union apart,cover]
  rfl

theorem cubeExitCoefficient_le_susceptibility_increment {x : ℝ} (hx : 0≤x) (hx₁ : x≤1) (R : ℕ) :
    cubeExitCoefficient x (R+1)≤6*(cubeSusceptibility x (R+1)-cubeSusceptibility x R) := by
  let P (v : BoxVertex (R+1)) := freeLimitPair x 0 (cubeLatticePoint (R+1) v)
  let W := ∑ v ∈ cubeBoundary (R+1), P v
  have pos (v : BoxVertex (R+1)) : 0≤P v := freeLimitPair_nonneg hx hx₁ _ _
  have point (v : BoxVertex (R+1)) :
      x*sourceCorrelation (boxGraph (R+1)) (fun _ => x) (cubeCenter (R+1)) v≤P v := by
    apply (mul_le_of_le_one_left (sourceCorrelation_nonneg _ _ (fun _ => hx) _ _) hx₁).trans
    have h := cubePairCorrelation_le_freeLimitPair hx hx₁ (R+1) (cubeCenter (R+1)) v
    rwa [cubeLatticePoint_center] at h
  have face (d : Axis) (b : Bool) : (∑ v : CubeFacePoint (R+1) d b, P v.val)≤W := by
    let e : CubeFacePoint (R+1) d b ↪ BoxVertex (R+1) := ⟨Subtype.val,Subtype.val_injective⟩
    change (∑ v, P (e v))≤W
    rw [← Finset.sum_map]
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun v _ _ => pos v)
    intro v hv
    obtain ⟨z,_,rfl⟩ := Finset.mem_map.mp hv
    simp only [cubeBoundary,Finset.mem_filter,Finset.mem_univ,true_and]
    refine ⟨d,?_⟩
    cases b
    · exact .inl z.property
    · exact .inr z.property
  have raw : (∑ p : CubeExit (R+1), P p.2.2.val)≤6*W := by
    rw [Fintype.sum_sigma]
    simp_rw [Fintype.sum_sigma]
    calc
      _ ≤ ∑ _d : Axis, ∑ _b : Bool, W := Finset.sum_le_sum (fun d _ => Finset.sum_le_sum (fun b _ => face d b))
      _ = _ := by simp [Axis]; ring
  have split := cubeBoundary_sum_add_susceptibility x R
  change W+cubeSusceptibility x R=cubeSusceptibility x (R+1) at split
  have eq : W=cubeSusceptibility x (R+1)-cubeSusceptibility x R := by linarith only [split]
  unfold cubeExitCoefficient
  rw [← eq]
  exact (Finset.sum_le_sum (fun p _ => point p.2.2.val)).trans raw

theorem freeAxialMass_pos_of_finiteSusceptibility {x : ℝ} (hx : 0<x) (hx₁ : x≤1) (finite : finiteSusceptibility x) :
    0<freeAxialMass x := by
  by_contra! h
  have zero := le_antisymm h (freeAxialMass_nonnegative hx hx₁)
  have cut (R : ℕ) : 1≤cubeExitCoefficient x R := by
    have c := cubeExitCoefficient_ge_freeAxialMass hx hx₁ R
    simpa only [zero,zero_mul,neg_zero,Real.exp_zero] using c
  have lower (R : ℕ) : (R:ℝ)/6≤cubeSusceptibility x R := by
    induction R with
    | zero =>
      rw [Nat.cast_zero,zero_div]
      exact Finset.sum_nonneg fun v _ => freeLimitPair_nonneg hx.le hx₁ _ _
    | succ r ih =>
      have h := (cut (r+1)).trans (cubeExitCoefficient_le_susceptibility_increment hx.le hx₁ r)
      rw [Nat.cast_succ]
      linarith only [ih,h]
  obtain ⟨B,hB⟩ := (finiteSusceptibility_iff_cubeSusceptibility_bounded hx.le hx₁).mp finite
  obtain ⟨R,hR⟩ := exists_nat_gt (6*B)
  have cap := (lower R).trans (hB ⟨R,rfl⟩)
  linarith only [cap,hR]

theorem finiteSusceptibility_iff_below_plusCritical {K : ℝ} (hK : 0<K) :
    finiteSusceptibility (Real.tanh K) ↔ K<cubePlusCriticalCoupling := by
  have xp := native_xi_positive_tanh hK
  have x₁ := (Real.tanh_lt_one K).le
  constructor
  · intro finite
    by_contra! warm
    have mass := freeAxialMass_pos_of_finiteSusceptibility xp x₁ finite
    rw [freeAxialMass_at_or_above_plusCritical_eq_zero cubePlusCriticalCoupling_pos warm] at mass
    exact lt_irrefl _ mass
  · intro cold
    exact finiteSusceptibility_of_positive_mass xp x₁ (freeAxialMass_pos_below_plusCritical hK cold)

def susceptibilityCriticalCoupling : ℝ :=
  sInf {K : ℝ | 0<K ∧ ¬finiteSusceptibility (Real.tanh K)}

theorem susceptibilityCriticalCoupling_eq_plusCritical : susceptibilityCriticalCoupling=cubePlusCriticalCoupling := by
  unfold susceptibilityCriticalCoupling
  have eq : {K : ℝ | 0<K ∧ ¬finiteSusceptibility (Real.tanh K)}=Set.Ici cubePlusCriticalCoupling := by
    ext K
    constructor
    · rintro ⟨hK,h⟩
      exact le_of_not_gt (fun below => h ((finiteSusceptibility_iff_below_plusCritical hK).mpr below))
    · intro warm
      have hK : 0<K := cubePlusCriticalCoupling_pos.trans_le warm
      exact ⟨hK,fun h => (not_lt_of_ge warm) ((finiteSusceptibility_iff_below_plusCritical hK).mp h)⟩
  rw [eq,csInf_Ici]

private theorem sourceSum_zeroActivity {V E : Type*} [Fintype V] [Fintype E]
    (G : Graph V E) (ξ : Bits V) : sourceSum G (fun _ => 0) ξ=if ξ=0 then 1 else 0 := by
  unfold sourceSum
  rw [Finset.sum_eq_single ∅]
  · have zero : edgeBits (∅ : Finset E)=0 := by funext e; simp [edgeBits]
    rw [zero,map_zero]
    simp [sourceWeight,eq_comm]
  · intro s _ hs
    have nonempty : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs
    have n : s.card≠0 := (Finset.card_pos.mpr nonempty).ne'
    have weight : sourceWeight (fun _ => 0) s=0 := by
      simp [sourceWeight,Finset.prod_const,zero_pow n]
    rw [weight]
    split <;> rfl
  · simp

private theorem sourceCorrelation_zeroActivity_of_ne {V E : Type*} [Fintype V] [Fintype E]
    (G : Graph V E) {u v : V} (hne : u≠v) : sourceCorrelation G (fun _ => 0) u v=0 := by
  have two : twoSource u v≠0 := by
    intro eq
    have read := congrFun eq u
    simp [twoSource,hne] at read
  unfold sourceCorrelation
  rw [sourceSum_zeroActivity,sourceSum_zeroActivity]
  simp [two]

theorem finiteSusceptibility_zero : finiteSusceptibility 0 := by
  have off (z : FreeLatticeVertex) (hne : z≠0) : freeLimitPair 0 0 z=0 := by
    apply le_antisymm _ (freeLimitPair_nonneg (by norm_num) (by norm_num) _ _)
    apply ciSup_le
    intro R
    by_cases inside : InFreeCube R z
    · have h0 : InFreeCube R (0:FreeLatticeVertex) := by intro j; simp
      have separate : vertexOfLatticePoint h0≠vertexOfLatticePoint inside := by
        intro same
        have h := congrArg (cubeLatticePoint R) same
        rw [cubeLatticePoint_vertexOfLatticePoint,cubeLatticePoint_vertexOfLatticePoint] at h
        exact hne h.symm
      rw [freeVolumePair_eq h0 inside]
      exact (sourceCorrelation_zeroActivity_of_ne (boxGraph R) separate).le
    · rw [freeVolumePair,dite_eq_right (fun h => inside h.2)]
  apply summable_of_sum_le (fun z => freeLimitPair_nonneg (by norm_num) (by norm_num) _ _)
  intro D
  calc
    _ ≤ ∑ z ∈ D, if z=0 then (1:ℝ) else 0 := Finset.sum_le_sum (fun z _ => by
      by_cases h : z=0
      · simpa only [h,ite_true] using freeLimitPair_le_one (by norm_num : (0:ℝ)≤0) (by norm_num : (0:ℝ)≤1) 0 0
      · simp [h,off z h])
    _ ≤ 1 := by
      rw [Finset.sum_ite_eq']
      split <;> norm_num

theorem susceptibilityCriticalCoupling_eq_nonnegative_definition :
    susceptibilityCriticalCoupling=sInf {K : ℝ | 0≤K ∧ ¬finiteSusceptibility (Real.tanh K)} := by
  unfold susceptibilityCriticalCoupling
  congr 1
  ext K
  constructor
  · exact fun h => ⟨h.1.le,h.2⟩
  · rintro ⟨hn,h⟩
    refine ⟨lt_of_le_of_ne hn (fun z => ?_),h⟩
    subst K
    rw [Real.tanh_zero] at h
    exact h finiteSusceptibility_zero

end
end PaperA.Relay.ThreeTorus

end
end RelayChamberThreeSusceptibility

section RelayChamberThreeAppendixO

/-! The three-dimensional part of Appendix O.1 at its physical
plus-magnetization threshold. Only the pointwise critical infrared
estimate is supplied to the optimized critical-window result. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical BigOperators Topology
open Filter PaperA.Cubical PaperA.FK PaperA.Ising PaperA.Ising.Xi PaperA.Relay PaperA.Relay.Tube

def physicalAxialMass (K : ℝ) : ℝ :=
  if K<cubePlusCriticalCoupling then freeAxialMass (Real.tanh K) else 0

theorem physicalAxialMass_eq_free (K : ℝ) : physicalAxialMass K=freeAxialMass (Real.tanh K) := by
  by_cases cold : K<cubePlusCriticalCoupling
  · simp [physicalAxialMass,cold]
  · simpa only [physicalAxialMass,ite_eq_right cold] using
      (freeAxialMass_at_or_above_plusCritical_eq_zero cubePlusCriticalCoupling_pos (le_of_not_gt cold)).symm

theorem physicalAxialMass_is_rate {K : ℝ} (hK : 0<K) :
    Tendsto (fun n : ℕ => -Real.log (freeAxialCorrelation (Real.tanh K) 0 n)/(n:ℝ))
      atTop (𝓝 (physicalAxialMass K)) := by
  rw [physicalAxialMass_eq_free]
  exact freeAxialMass_is_rate (native_xi_positive_tanh hK) (Real.tanh_lt_one _).le

theorem penalty_le_at_lower_coupling {K₀ K : ℝ} (h₀ : 0<K₀) (low : K₀≤K) :
    nativeXiPaperPenalty K≤nativeXiPaperPenalty K₀ := by
  have x := native_xi_paper_activity_lower h₀ low
  rw [← nativeXiPaperPenalty_activity h₀] at x
  have h : -nativeXiPaperPenalty K₀≤-nativeXiPaperPenalty K := Real.exp_le_exp.mp x
  linarith only [h]

theorem signed_gap_paperWidth {L R : ℕ} [NeZero L] (hR : 0<R) (thin : 20*R≤L)
    {K g : ℝ} (low : cubePlusCriticalCoupling/2≤K) (hg : 0<g)
    (base : FillingSection L) (χ : SecondHomology L →ₗ[Bit] Bit) (nonzero : χ≠0)
    (rate : Syndrome L → Plaquette L → ℝ) (floor : ∀ s a, g≤rate s a)
    (balance : ∀ s a, syndromeMass (nativeXiPaperPenalty K) (jump s a)*rate (jump s a) a =
      syndromeMass (nativeXiPaperPenalty K) s*rate s a)
    (f : Syndrome L → ℝ) :
    let w := nativeXiPaperPenalty K
    let C := pinchedWidthConstant (nativeXiPaperPenalty (cubePlusCriticalCoupling/2)) 7
    (g*Real.exp (-(C*pinchedWidthCost L R (physicalAxialMass K))))*
      (∑ s, syndromeMass w s*(f s)^2) ≤
      (signedSystem base χ w rate (fun s a => hg.le.trans (floor s a)) balance).energy f := by
  intro w C
  have h₀ : 0<cubePlusCriticalCoupling/2 := div_pos cubePlusCriticalCoupling_pos (by norm_num)
  have Kpos := h₀.trans_le low
  have room : 10*R+2<L := by omega
  have direct := signed_gap_with_freeAxialMass hR room (nativeXiPaperPenalty_pos Kpos)
    (penalty_le_at_lower_coupling h₀ low) hg base χ nonzero rate floor balance f
  rw [physicalAxialMass_eq_free]
  simpa only [nativeXiPaperPenalty_activity Kpos] using direct

theorem signed_gap_paperCriticalWidth {L R : ℕ} [NeZero L]
    (hR : 0<R) (thin : 20*R≤L) {K I c g : ℝ}
    (low : cubePlusCriticalCoupling/2≤K) (hI : 0≤I) (hc : 0≤c) (hg : 0<g)
    (small : 48*(1+234*(1+2*I))*(chamberPhysicalWindowFactor (cubePlusCriticalCoupling/2)*c)≤1)
    (window : max (cubePlusCriticalCoupling-K) 0*(R:ℝ)^2≤c)
    (infrared : CriticalInfraredAtOrigin susceptibilityCriticalCoupling I)
    (base : FillingSection L) (χ : SecondHomology L →ₗ[Bit] Bit) (nonzero : χ≠0)
    (rate : Syndrome L → Plaquette L → ℝ) (floor : ∀ s a, g≤rate s a)
    (balance : ∀ s a, syndromeMass (nativeXiPaperPenalty K) (jump s a)*rate (jump s a) a =
      syndromeMass (nativeXiPaperPenalty K) s*rate s a)
    (f : Syndrome L → ℝ) :
    let w := nativeXiPaperPenalty K
    let C := physicalCriticalGapConstant (nativeXiPaperPenalty (cubePlusCriticalCoupling/2))
      (cubePlusCriticalCoupling/2) (1+2*I) c
    (g*Real.exp (-(C*criticalChamberCost L R)))*
      (∑ s, syndromeMass w s*(f s)^2) ≤
      (signedSystem base χ w rate (fun s a => hg.le.trans (floor s a)) balance).energy f := by
  intro w C
  have KcPos := cubePlusCriticalCoupling_pos
  rw [susceptibilityCriticalCoupling_eq_plusCritical] at infrared
  have K₀pos : 0<cubePlusCriticalCoupling/2 := div_pos KcPos (by norm_num)
  exact signed_gap_critical_physical_of_infrared hR (by omega) K₀pos low
    (by linarith) (show 0≤1+2*I by linarith) hc small window
    (freeAxialMass_at_plusCritical_eq_zero KcPos)
    (criticalCubeInfrared_of_origin KcPos hI infrared)
    (penalty_le_at_lower_coupling K₀pos low) hg base χ nonzero rate floor balance f

/-- Both radius estimates in O.1 hold with one choice of constants,
uniform over the three-dimensional native signed systems. -/
theorem signed_gap_paperWidth_and_criticalWindow {I : ℝ} (hI : 0≤I)
    (infrared : CriticalInfraredAtOrigin susceptibilityCriticalCoupling I) :
    ∃ C>0, ∃ c₁>0, ∀ {L R : ℕ} [NeZero L] (_ : 0<R) (_ : 20*R≤L)
      {K g : ℝ} (_ : cubePlusCriticalCoupling/2≤K) (hg : 0<g)
      (base : FillingSection L) (χ : SecondHomology L →ₗ[Bit] Bit) (_ : χ≠0)
      (rate : Syndrome L → Plaquette L → ℝ) (floor : ∀ s a, g≤rate s a)
      (balance : ∀ s a, syndromeMass (nativeXiPaperPenalty K) (jump s a)*rate (jump s a) a =
        syndromeMass (nativeXiPaperPenalty K) s*rate s a)
      (f : Syndrome L → ℝ),
      let w := nativeXiPaperPenalty K
      let S := signedSystem base χ w rate (fun s a => hg.le.trans (floor s a)) balance
      (g*Real.exp (-(C*pinchedWidthCost L R (physicalAxialMass K))))*S.normSq f≤S.energy f ∧
        (max (cubePlusCriticalCoupling-K) 0*(R:ℝ)^2≤c₁ →
          (g*Real.exp (-(C*criticalChamberCost L R)))*S.normSq f≤S.energy f) := by
  let K₀ := cubePlusCriticalCoupling/2
  let A := 48*(1+234*(1+2*I))*chamberPhysicalWindowFactor K₀
  let c₁ := 1/(1+A)
  let W := nativeXiPaperPenalty K₀
  let C₁ := pinchedWidthConstant W 7
  let C₂ := physicalCriticalGapConstant W K₀ (1+2*I) c₁
  let C := max C₁ C₂
  have K₀pos : 0<K₀ := div_pos cubePlusCriticalCoupling_pos (by norm_num)
  have An : 0≤A := mul_nonneg (by positivity) (chamberPhysicalWindowFactor_nonneg K₀pos)
  have cpos : 0<c₁ := div_pos (by norm_num) (by linarith)
  have Wn : 0≤W := (nativeXiPaperPenalty_pos K₀pos).le
  have C₁pos : 0<C₁ := by unfold C₁ pinchedWidthConstant; positivity
  have small : 48*(1+234*(1+2*I))*(chamberPhysicalWindowFactor K₀*c₁)≤1 := by
    rw [← mul_assoc]
    change A*c₁≤1
    unfold c₁
    rw [mul_one_div]
    exact (div_le_one (by linarith)).mpr (by linarith)
  refine ⟨C,C₁pos.trans_le (le_max_left _ _),c₁,cpos,?_⟩
  intro L R inst hR thin K g low hg base χ nonzero rate floor balance f w S
  have Kpos := K₀pos.trans_le low
  have hL : 0<L := by omega
  have costn : 0≤criticalChamberCost L R := by
    unfold criticalChamberCost
    have one : (1:ℝ)≤L := by exact_mod_cast hL
    have rn : (1:ℝ)≤(R:ℝ)+1 := by linarith only [Nat.cast_nonneg (α:=ℝ) R]
    have logL := Real.log_nonneg one
    have logR := Real.log_nonneg rn
    positivity
  have massn : 0≤physicalAxialMass K := by
    rw [physicalAxialMass_eq_free]
    exact freeAxialMass_nonnegative (native_xi_positive_tanh Kpos) (Real.tanh_lt_one _).le
  have fulln : 0≤pinchedWidthCost L R (physicalAxialMass K) := by
    change 0≤criticalChamberCost L R+(physicalAxialMass K)*(L:ℝ)
    positivity
  have enlarge (t D : ℝ) (tn : 0≤t) (order : D≤C) :
      (g*Real.exp (-(C*t)))*S.normSq f≤(g*Real.exp (-(D*t)))*S.normSq f :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right order tn))) hg.le)
      (S.normSq_nonneg f)
  constructor
  · have direct := signed_gap_paperWidth hR thin low hg base χ nonzero rate floor balance f
    exact (enlarge _ C₁ fulln (le_max_left _ _)).trans direct
  · intro window
    have direct := signed_gap_paperCriticalWidth hR thin low hI cpos.le hg small window infrared
      base χ nonzero rate floor balance f
    exact (enlarge _ C₂ costn (le_max_right _ _)).trans direct

theorem logicalFiberGap_paperCritical_window {I : ℝ} (hI : 0≤I)
    (infrared : CriticalInfraredAtOrigin susceptibilityCriticalCoupling I) :
    ∃ c>0, ∃ C>0, ∀ᶠ L : ℕ in atTop, ∀ inst : NeZero L, letI := inst
      ∀ {K g : ℝ}, cubePlusCriticalCoupling/2≤K → ∀ (hg : 0<g),
        (nativeXiPaperPenalty K-nativeXiPaperPenalty cubePlusCriticalCoupling)*((L:ℝ)*Real.log L)≤c →
      ∀ (base : FillingSection L) (rate : Syndrome L → Plaquette L → ℝ) (floor : ∀ s a, g≤rate s a)
        (balance : ∀ s a, syndromeMass (nativeXiPaperPenalty K) (jump s a)*rate (jump s a) a =
          syndromeMass (nativeXiPaperPenalty K) s*rate s a),
      g*Real.exp (-(C*Real.sqrt ((L:ℝ)*Real.log L))) ≤
        logicalFiberGap base (nativeXiPaperPenalty K) rate (fun s a => hg.le.trans (floor s a)) balance := by
  rw [susceptibilityCriticalCoupling_eq_plusCritical] at infrared
  exact logicalFiberGap_critical_penaltyWindow_eventually
    (div_pos cubePlusCriticalCoupling_pos (by norm_num))
    (by linarith [cubePlusCriticalCoupling_pos]) (show 0≤1+2*I by linarith)
    (freeAxialMass_at_plusCritical_eq_zero cubePlusCriticalCoupling_pos)
    (criticalCubeInfrared_of_origin cubePlusCriticalCoupling_pos hI infrared)

end
end PaperA.Relay.ThreeTorus

end
end RelayChamberThreeAppendixO
-/
-- P1 END PaperA.RelayChamberThreeAppendixO

-- P1 SOURCE PaperA.RelayChamberThreeAppendixOClosed block
/-
module

public import PaperA.RelayChamberThreeAppendixO
public import PaperA.RelayChamberGapSublinear
public import PaperA.RelayChamberThreeCriticalFreeCubeRows

section RelayChamberThreeSublinearGap

/-! The three-dimensional O.1 estimate has a sublinear inverse-gap
exponent along every penalty sequence approaching the critical penalty. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical BigOperators Topology
open Filter PaperA.Cubical PaperA.Ising.Xi PaperA.Relay PaperA.Relay.Tube

def criticalPenalty : ℝ := nativeXiPaperPenalty cubePlusCriticalCoupling

theorem criticalPenalty_pos : 0<criticalPenalty := nativeXiPaperPenalty_pos cubePlusCriticalCoupling_pos

theorem mass_tendsto_zero_at_criticalPenalty {w : ℕ → ℝ}
    (limit : Tendsto w atTop (𝓝 criticalPenalty)) :
    Tendsto (fun L => freeAxialMass (Real.exp (-(w L)))) atTop (𝓝 0) := by
  have hK := cubePlusCriticalCoupling_pos
  have wcEq : Real.exp (-criticalPenalty)=Real.tanh cubePlusCriticalCoupling :=
    nativeXiPaperPenalty_activity hK
  have activity : Tendsto (fun L => Real.exp (-(w L))) atTop (𝓝 (Real.tanh cubePlusCriticalCoupling)) := by
    rw [← wcEq]
    exact ((Real.continuous_exp.comp continuous_neg).continuousAt.tendsto.comp limit)
  have positive := limit.eventually (lt_mem_nhds criticalPenalty_pos)
  have range : ∀ᶠ L : ℕ in atTop, 0<Real.exp (-(w L)) ∧ Real.exp (-(w L))≤1 := by
    filter_upwards [positive] with L hL
    exact ⟨Real.exp_pos _,Real.exp_le_one_iff.mpr (neg_nonpos.mpr hL.le)⟩
  exact freeAxialMass_tendsto_zero_of_activity_limit (native_xi_positive_tanh hK)
    (Real.tanh_lt_one _).le range activity (freeAxialMass_at_plusCritical_eq_zero hK)

def sublinearGapExponent (w : ℝ) (L : ℕ) : ℝ :=
  pinchedWidthConstant (criticalPenalty+1) 7*
    pinchedWidthCost L (criticalChamberRadius L) (freeAxialMass (Real.exp (-w)))

theorem sublinearGapExponent_div_tendsto_zero {w : ℕ → ℝ}
    (limit : Tendsto w atTop (𝓝 criticalPenalty)) :
    Tendsto (fun L => sublinearGapExponent (w L) L/(L:ℝ)) atTop (𝓝 0) := by
  let C := pinchedWidthConstant (criticalPenalty+1) 7
  have cost := (criticalChamberCost_div_tendsto_zero.add (mass_tendsto_zero_at_criticalPenalty limit)).const_mul C
  simp only [add_zero,mul_zero] at cost
  apply cost.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with L size
  have positive : (0:ℝ)<L := by exact_mod_cast size
  change C*(criticalChamberCost L (criticalChamberRadius L)/(L:ℝ)+freeAxialMass (Real.exp (-(w L))))=
    (C*(criticalChamberCost L (criticalChamberRadius L)+freeAxialMass (Real.exp (-(w L)))*(L:ℝ)))/(L:ℝ)
  rw [mul_div_assoc,add_div,mul_div_cancel_right₀ _ positive.ne']

theorem logicalFiberGap_eventually_ge_exp_sublinear {w : ℕ → ℝ}
    (limit : Tendsto w atTop (𝓝 criticalPenalty)) :
    ∀ᶠ L : ℕ in atTop, ∀ inst : NeZero L, letI := inst
      ∀ (base : FillingSection L) (rate : Syndrome L → Plaquette L → ℝ)
        {g : ℝ} (hg : 0<g) (floor : ∀ s a, g≤rate s a)
        (balance : ∀ s a, syndromeMass (w L) (jump s a)*rate (jump s a) a=syndromeMass (w L) s*rate s a),
        g*Real.exp (-(sublinearGapExponent (w L) L)) ≤
          logicalFiberGap base (w L) rate (fun s a => hg.le.trans (floor s a)) balance := by
  have radius := criticalChamberRadius_eventually_valid (by norm_num : (0:ℝ)<1/20)
  have low := limit.eventually (lt_mem_nhds criticalPenalty_pos)
  have high := limit.eventually (gt_mem_nhds (lt_add_of_pos_right criticalPenalty (by norm_num : (0:ℝ)<1)))
  filter_upwards [radius,low,high] with L hR low high
  intro inst base rate g hg floor balance
  let R := criticalChamberRadius L
  have thin : 20*R≤L := by
    have h := hR.2.1
    have hr : (20:ℝ)*(R:ℝ)≤L := by linarith only [h]
    exact_mod_cast hr
  apply logicalFiberGap_ge_of_signedForms
  intro χ nonzero f
  exact signed_gap_with_freeAxialMass hR.1 (by omega) low high.le hg base χ nonzero rate floor balance f

end
end PaperA.Relay.ThreeTorus

end
end RelayChamberThreeSublinearGap

section RelayChamberThreeAppendixOClosed

/-! Three-dimensional Appendix O.1 at the true critical coupling.
The free-cube rows, critical mass and center-to-port bounds are proved
for the native graphs. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical BigOperators Topology
open Filter PaperA.Cubical PaperA.FK PaperA.Ising PaperA.Ising.Xi PaperA.Relay PaperA.Relay.Tube

set_option maxHeartbeats 1300000 in
/-- Both radius estimates in O.1 hold with one choice of constants,
uniform over the three-dimensional native signed systems. -/
theorem signed_gap_paperWidth_and_criticalWindow_of_provedRows :
    ∃ C>0, ∃ c₁>0, ∀ {L R : ℕ} [NeZero L] (_ : 0<R) (_ : 20*R≤L)
      {K g : ℝ} (_ : cubePlusCriticalCoupling/2≤K) (hg : 0<g)
      (base : FillingSection L) (χ : SecondHomology L →ₗ[Bit] Bit) (_ : χ≠0)
      (rate : Syndrome L → Plaquette L → ℝ) (floor : ∀ s a, g≤rate s a)
      (balance : ∀ s a, syndromeMass (nativeXiPaperPenalty K) (jump s a)*rate (jump s a) a =
        syndromeMass (nativeXiPaperPenalty K) s*rate s a)
      (f : Syndrome L → ℝ),
      let w := nativeXiPaperPenalty K
      let S := signedSystem base χ w rate (fun s a => hg.le.trans (floor s a)) balance
      (g*Real.exp (-(C*pinchedWidthCost L R (physicalAxialMass K))))*S.normSq f≤S.energy f ∧
        (max (cubePlusCriticalCoupling-K) 0*(R:ℝ)^2≤c₁ →
          (g*Real.exp (-(C*criticalChamberCost L R)))*S.normSq f≤S.energy f) := by
  let K₀ := cubePlusCriticalCoupling/2
  let A := infraredFirstRowConstant criticalRowInfraredAmplitude
  let B := infraredSquareRowConstant criticalRowInfraredAmplitude
  let scale := 48*A*chamberPhysicalWindowFactor K₀
  let c₁ := 1/(1+scale)
  let W := nativeXiPaperPenalty K₀
  let C₁ := pinchedWidthConstant W 7
  let C₂ := pinchedWidthConstant W
    (criticalPortCostConstant 7 B (chamberPhysicalWindowFactor K₀*c₁))
  let C := max C₁ C₂
  have K₀pos : 0<K₀ := div_pos cubePlusCriticalCoupling_pos (by norm_num)
  have hA : 0<A := by
    unfold A infraredFirstRowConstant
    positivity [criticalRowInfraredAmplitude_pos]
  have hB : 0≤B := by
    unfold B infraredSquareRowConstant
    positivity
  have scaleNonneg : 0≤scale :=
    mul_nonneg (by positivity) (chamberPhysicalWindowFactor_nonneg K₀pos)
  have cpos : 0<c₁ := div_pos (by norm_num) (by linarith)
  have Wn : 0≤W := (nativeXiPaperPenalty_pos K₀pos).le
  have C₁pos : 0<C₁ := by unfold C₁ pinchedWidthConstant; positivity
  have small : 48*A*(chamberPhysicalWindowFactor K₀*c₁)≤1 := by
    rw [← mul_assoc]
    change scale*c₁≤1
    unfold c₁
    rw [mul_one_div]
    exact (div_le_one (by linarith)).mpr (by linarith)
  refine ⟨C,C₁pos.trans_le (le_max_left _ _),c₁,cpos,?_⟩
  intro L R inst hR thin K g low hg base χ nonzero rate floor balance f w S
  have Kpos := K₀pos.trans_le low
  have hL : 0<L := by omega
  have costn : 0≤criticalChamberCost L R := by
    unfold criticalChamberCost
    have one : (1:ℝ)≤L := by exact_mod_cast hL
    have rn : (1:ℝ)≤(R:ℝ)+1 := by linarith only [Nat.cast_nonneg (α:=ℝ) R]
    have logL := Real.log_nonneg one
    have logR := Real.log_nonneg rn
    positivity
  have massn : 0≤physicalAxialMass K := by
    rw [physicalAxialMass_eq_free]
    exact freeAxialMass_nonnegative (native_xi_positive_tanh Kpos) (Real.tanh_lt_one _).le
  have fulln : 0≤pinchedWidthCost L R (physicalAxialMass K) := by
    change 0≤criticalChamberCost L R+(physicalAxialMass K)*(L:ℝ)
    positivity
  have enlarge (t D : ℝ) (tn : 0≤t) (order : D≤C) :
      (g*Real.exp (-(C*t)))*S.normSq f≤(g*Real.exp (-(D*t)))*S.normSq f :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right order tn))) hg.le)
      (S.normSq_nonneg f)
  constructor
  · have direct := signed_gap_paperWidth hR thin low hg base χ nonzero rate floor balance f
    exact (enlarge _ C₁ fulln (le_max_left _ _)).trans direct
  · intro window
    have KcPos := cubePlusCriticalCoupling_pos
    have lowCritical : K₀≤cubePlusCriticalCoupling := by dsimp [K₀]; linarith
    have ports := cubePorts_of_freeAxialMass hR (native_xi_positive_tanh KcPos)
      (Real.tanh_lt_one cubePlusCriticalCoupling).le
    rw [freeAxialMass_at_plusCritical_eq_zero KcPos,zero_mul,add_zero] at ports
    have portsNatural : ∀ d : Axis, ∃ port : BoxVertex R, ∀ b : Bool,
        Real.exp (-(7*Real.log ((R:ℝ)+1)))≤
          graphNaturalCorrelation (boxGraph R) (isingNaturalParameter cubePlusCriticalCoupling)
            (cubeCenter R) (cubePort d port b) := by
      simpa only [graphNaturalCorrelation,naturalActivity_isingNaturalParameter KcPos] using ports
    have act : Real.exp (-w)=naturalActivity (isingNaturalParameter K) := by
      rw [nativeXiPaperPenalty_activity Kpos,naturalActivity_isingNaturalParameter Kpos]
    have direct := signed_gap_of_natural_criticalWindow hR (show 10*R+2<L by omega)
      hA hB (by norm_num : (0 : ℝ) ≤ 7)
      (mul_nonneg (chamberPhysicalWindowFactor_nonneg K₀pos) cpos.le) small
      (natural_window_of_physical K₀pos low lowCritical cpos.le window)
      (fun s => (critical_free_cube_natural_rows R hR s).1)
      (fun s => (critical_free_cube_natural_rows R hR s).2)
      portsNatural (nativeXiPaperPenalty_pos Kpos) (penalty_le_at_lower_coupling K₀pos low)
      act hg base χ nonzero rate floor balance f
    exact (enlarge _ C₂ costn (le_max_right _ _)).trans direct

set_option maxHeartbeats 1300000 in
/-- The gap at the critical penalty and throughout the cold penalty
interval, uniformly over native reversible three-dimensional rates. -/
theorem logicalFiberGap_paperCritical_full_window :
    ∃ c>0, ∃ C>0, ∀ᶠ L : ℕ in atTop, ∀ [NeZero L],
      ∀ w ∈ Set.Icc criticalPenalty (criticalPenalty+c/((L:ℝ)*Real.log L)),
      ∀ {g : ℝ} (hg : 0<g) (base : FillingSection L)
        (rate : Syndrome L → Plaquette L → ℝ) (floor : ∀ s a, g≤rate s a)
        (balance : ∀ s a, syndromeMass w (jump s a)*rate (jump s a) a =
          syndromeMass w s*rate s a),
      g*Real.exp (-(C*Real.sqrt ((L:ℝ)*Real.log L))) ≤
        logicalFiberGap base w rate (fun s a => hg.le.trans (floor s a)) balance := by
  obtain ⟨C,hC,c₁,hc₁,signed⟩ := signed_gap_paperWidth_and_criticalWindow_of_provedRows
  let K₀ := cubePlusCriticalCoupling/2
  let W := nativeXiPaperPenalty K₀
  let D := 1-Real.tanh cubePlusCriticalCoupling
  let c := D*c₁
  let d := W-criticalPenalty
  have KcPos := cubePlusCriticalCoupling_pos
  have h₀ : 0 < K₀ := div_pos KcPos (by norm_num)
  have hc₀ : K₀ < cubePlusCriticalCoupling := by dsimp [K₀]; linarith
  have hD : 0 < D := sub_pos.mpr (Real.tanh_lt_one _)
  have hc : 0 < c := mul_pos hD hc₁
  have dPos : 0 < d := by
    have order : Real.tanh K₀ < Real.tanh cubePlusCriticalCoupling := by
      refine lt_of_le_of_ne ?_ (fun eq => hc₀.ne (Real.tanh_injective eq))
      simpa only [nativeXiPaperPenalty_activity KcPos] using native_xi_paper_activity_lower h₀ hc₀.le
    have lg := Real.log_lt_log (native_xi_positive_tanh h₀) order
    dsimp [d,W,criticalPenalty,nativeXiPaperPenalty]
    linarith only [lg]
  have gapReady : ∀ᶠ L : ℕ in atTop, c/d ≤ (L : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  refine ⟨c,hc,6*C,by positivity,?_⟩
  filter_upwards [criticalChamberRadius_eventually_valid (by norm_num : (0 : ℝ) < 1/20),
    critical_radius_eventually_has_room,gapReady] with L geo large scale inst w hw g hg base rate floor balance
  let R := criticalChamberRadius L
  let ℓ := (L : ℝ)*Real.log L
  have hR : 0 < R := geo.1
  have logLarge : 1 ≤ Real.log (L : ℝ) := large.2.1
  have Lpos : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have ℓPos : 0 < ℓ := mul_pos Lpos (by linarith only [logLarge])
  have thin : 20*R ≤ L := by
    have fits : (20 : ℝ)*(R : ℝ) ≤ L := by linarith only [geo.2.1]
    exact_mod_cast fits
  have cap : w-criticalPenalty ≤ c/ℓ := by have bound := hw.2; linarith only [bound]
  have wW : w ≤ W := by
    have n_le : (L : ℝ) ≤ ℓ := le_mul_of_one_le_right Lpos.le logLarge
    have h := (div_le_iff₀ dPos).mp (scale.trans n_le)
    have ratio : c/ℓ ≤ d := (div_le_iff₀ ℓPos).mpr (by simpa only [mul_comm d ℓ] using h)
    unfold d at ratio
    linarith only [cap,ratio]
  have wPos : 0 < w := criticalPenalty_pos.trans_le hw.1
  let x := Real.exp (-w)
  let K := Real.artanh x
  have xPos : 0 < x := Real.exp_pos _
  have xLt : x < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr wPos)
  have xMem : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith only [xPos],xLt⟩
  have lowerX : Real.tanh K₀ ≤ x := by
    rw [← nativeXiPaperPenalty_activity h₀]
    exact Real.exp_le_exp.mpr (neg_le_neg wW)
  have upperX : x ≤ Real.tanh cubePlusCriticalCoupling := by
    rw [← nativeXiPaperPenalty_activity KcPos]
    exact Real.exp_le_exp.mpr (neg_le_neg hw.1)
  have low : K₀ ≤ K := by
    simpa only [Real.artanh_tanh] using
      Real.artanh_le_artanh (Real.neg_one_lt_tanh K₀) xLt lowerX
  have cold : K ≤ cubePlusCriticalCoupling := by
    simpa only [Real.artanh_tanh] using
      Real.artanh_le_artanh xMem.1 (Real.tanh_lt_one cubePlusCriticalCoupling) upperX
  have wEq : nativeXiPaperPenalty K = w := by
    unfold nativeXiPaperPenalty K
    rw [Real.tanh_artanh xMem,show Real.log x = -w from Real.log_exp (-w),neg_neg]
  have ℓband : (w-criticalPenalty)*ℓ ≤ c := (le_div_iff₀ ℓPos).mp cap
  have radius := (criticalChamberRadius_cost large.1 logLarge).2.1
  have square : (R:ℝ)^2 ≤ ℓ :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) radius 2).trans_eq (Real.sq_sqrt ℓPos.le)
  have band : max (cubePlusCriticalCoupling-K) 0*(R : ℝ)^2 ≤ c₁ := by
    rw [max_eq_left (sub_nonneg.mpr cold)]
    have coupling := couplingDifference_le_penaltyDifference (h₀.trans_le low) cold
    change cubePlusCriticalCoupling-K ≤ (nativeXiPaperPenalty K-criticalPenalty)/D at coupling
    rw [wEq] at coupling
    calc
      _ ≤ (cubePlusCriticalCoupling-K)*ℓ :=
        mul_le_mul_of_nonneg_left square (sub_nonneg.mpr cold)
      _ ≤ ((w-criticalPenalty)/D)*ℓ := mul_le_mul_of_nonneg_right coupling ℓPos.le
      _ = ((w-criticalPenalty)*ℓ)/D := by ring
      _ ≤ c/D := div_le_div_of_nonneg_right ℓband hD.le
      _ = c₁ := by unfold c; field_simp [hD.ne']
  have balanceK : ∀ s a, syndromeMass (nativeXiPaperPenalty K) (jump s a)*rate (jump s a) a =
      syndromeMass (nativeXiPaperPenalty K) s*rate s a := by
    simpa only [wEq] using balance
  apply logicalFiberGap_ge_of_signedForms
  intro χ nonzero f
  let sys := signedSystem base χ w rate (fun s a => hg.le.trans (floor s a)) balance
  have direct :
      (g*Real.exp (-(C*criticalChamberCost L R)))*sys.normSq f ≤ sys.energy f := by
    simpa only [wEq,sys] using (signed hR thin low hg base χ nonzero rate floor balanceK f).2 band
  have exponent : C*criticalChamberCost L R ≤ (6*C)*Real.sqrt ℓ := by
    have order := mul_le_mul_of_nonneg_left geo.2.2 hC.le
    change C*criticalChamberCost L R ≤ C*(6*Real.sqrt ℓ) at order
    exact order.trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg exponent)) hg.le)
    (sys.normSq_nonneg f)).trans direct

end
end PaperA.Relay.ThreeTorus

end
end RelayChamberThreeAppendixOClosed
-/
-- P1 END PaperA.RelayChamberThreeAppendixOClosed

-- P1 SOURCE PaperA.RelayChamberThreeAxialTorusCut block
/-
module

public import PaperA.RelayChamberThreeCubeExits
public import PaperA.IsingTorusShell

/-! The three-dimensional finite Simon inequality, on a periodic
torus and iterated in just the axial coordinate. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.Ising
open PaperA.Ising.Torus (coordDistance cycleNorm coordDistance_triangle coordDistance_symm coordDistance_self)

variable {L R : ℕ} [NeZero L]

def cubeVertexOnTorus (fits : 2*R+1≤L) : BoxVertex R ↪ Vertex L where
  toFun u j := (u j).castLE fits
  inj' := by
    intro u v eq
    funext j
    apply Fin.ext
    exact congrArg (fun z : Vertex L => (z j).val) eq

def cubeEdgeOnTorus (fits : 2*R+1≤L) : BoxBond R ↪ Bond L where
  toFun e := (e.val.1,cubeVertexOnTorus fits e.val.2)
  inj' := by
    intro e f eq
    apply Subtype.ext
    exact Prod.ext (congrArg (Prod.fst : Bond L → Axis) eq)
      ((cubeVertexOnTorus fits).injective (congrArg (Prod.snd : Bond L → Vertex L) eq))

def cubeEmbeddingOnTorus (fits : 2*R+1≤L) : (boxGraph R).Embedding (graph L) where
  vertex := cubeVertexOnTorus fits
  edge := cubeEdgeOnTorus fits
  src_eq _ := rfl
  dst_eq e := by
    funext j
    apply Fin.ext
    change (shift (cubeVertexOnTorus fits e.val.2) e.val.1 j).val=((boxGraph R).dst e j).val
    rw [boxGraph_dst_val]
    by_cases h : j=e.val.1
    · subst j
      have cap : (e.val.2 e.val.1).val+1<L := by have := e.property; omega
      simp only [shift,ite_true]
      rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1<L)]
      exact Nat.mod_eq_of_lt cap
    · simp [shift,h,cubeVertexOnTorus]

def translationRelabel3 (δ : Vertex L) : GraphRelabel (graph L) (graph L) where
  vertex := Equiv.addRight δ
  edge := Equiv.prodCongr (Equiv.refl _) (Equiv.addRight δ)
  ends e := .inl ⟨rfl,by
    funext j
    change shift (e.2+δ) e.1 j=(shift e.2 e.1+δ) j
    by_cases hit : j=e.1
    · simp [shift,hit,add_right_comm]
    · simp [shift,hit]⟩

private theorem torusStep_val_add (e : Bond L) (j : Axis) :
    (graph L).dst e j=if j=e.1 then (graph L).src e j+1 else (graph L).src e j := rfl

theorem cubeShell_covers_incident_on_torus (fits : 2*(R+1)+1≤L) (e : Bond L) :
    let i := cubeEmbeddingOnTorus fits
    (graph L).src e∈(cubeInterior R).map i.vertex ∨ (graph L).dst e∈(cubeInterior R).map i.vertex →
      e∈Set.range i.edge := by
  intro i incident
  have limits {x : Vertex L} (hx : x∈(cubeInterior R).map i.vertex) (j : Axis) :
      1≤(x j).val ∧ (x j).val≤2*R+1 := by
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hx
    exact (mem_cubeInterior v).mp hv j
  have supports : (∀ j, (e.2 j).val≤2*(R+1)) ∧ (e.2 e.1).val<2*(R+1) := by
    rcases incident with hs | hd
    · have cap (j : Axis) : (e.2 j).val≤2*R+1 := (limits hs j).2
      exact ⟨fun j => (cap j).trans (by omega),by have := cap e.1; omega⟩
    · have hDst : (graph L).dst e e.1=e.2 e.1+1 := by simp [graph,shift]
      have nonwrap : (e.2 e.1).val+1<L := by
        have upper := (e.2 e.1).isLt
        by_contra fail
        have endOf : (e.2 e.1).val+1=L := by omega
        have hz : ((e.2 e.1+1 : Fin L)).val=0 := by
          rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1<L),endOf,Nat.mod_self]
        have positive := (limits hd e.1).1
        rw [hDst,hz] at positive
        omega
      have read := (limits hd e.1).2
      rw [hDst,Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1<L),Nat.mod_eq_of_lt nonwrap] at read
      refine ⟨fun j => ?_,by omega⟩
      by_cases active : j=e.1
      · subst j
        omega
      · have read := (limits hd j).2
        rw [torusStep_val_add, if_neg active] at read
        change (e.2 j).val≤_ at read
        omega
  let v : BoxVertex (R+1) := fun j => ⟨(e.2 j).val,by have := supports.1 j; omega⟩
  let b : BoxBond (R+1) := ⟨(e.1,v),supports.2⟩
  exact ⟨b,Prod.ext rfl (funext fun j => Fin.ext rfl)⟩

private theorem coordDistance_castLE_le {n : ℕ} (size : n≤L) (a b : Fin n) :
    coordDistance (a.castLE size) (b.castLE size) ≤ (a.val-b.val)+(b.val-a.val) := by
  rcases le_total a b with h | h
  · have c : a.castLE size≤b.castLE size := h
    unfold coordDistance cycleNorm
    exact (min_le_left _ _).trans (by rw [Fin.sub_val_of_le c]; change b.val-a.val≤_; omega)
  · rw [coordDistance_symm]
    have c : b.castLE size≤a.castLE size := h
    unfold coordDistance cycleNorm
    exact (min_le_left _ _).trans (by rw [Fin.sub_val_of_le c]; change a.val-b.val≤_; omega)

private theorem torus_coordDistance_translation (δ u v : Vertex L) (j : Axis) :
    coordDistance ((u+δ) j) ((v+δ) j)=coordDistance (u j) (v j) := by
  change cycleNorm ((v j+δ j)-(u j+δ j))=cycleNorm (v j-u j)
  congr 1
  abel

theorem torus_bond_coordDistance_le_one (hL : 2≤L) (e : Bond L) (d : Axis) :
    coordDistance ((graph L).src e d) ((graph L).dst e d)≤1 := by
  rw [torusStep_val_add]
  by_cases hit : d=e.1
  · rw [if_pos hit,coordDistance,add_sub_cancel_left]
    exact (min_le_left _ _).trans (by rw [Fin.val_one',Nat.mod_eq_of_lt (by omega)])
  · simp [hit]

theorem torus_axial_correlation_le_finiteCut {x : ℝ} (hx : 0≤x) (hx₁ : x≤1) (hL : 2≤L)
    (R : ℕ) (C : Finset (Vertex L)) (o : Vertex L) (rootMem : o∈C)
    (inside : ∀ a ∈ C, ∀ d : Axis, coordDistance (o d) (a d)≤R)
    {α : ℝ} (αpos : 0<α) (contract : α<1)
    (cost : (∑ e, exitWeight (graph L) (fun _ => x) C o e)≤α) (d : Axis) (u v : Vertex L) :
    sourceCorrelation (graph L) (fun _ => x) u v≤α^(coordDistance (u d) (v d)/(R+1)) := by
  let move (s : Vertex L) := translationRelabel3 (s-o)
  let N (s : Vertex L) := C.map (move s).vertex.toEmbedding
  have moves (s : Vertex L) : (move s).vertex o=s := by
    change o+(s-o)=s
    abel
  have shiftedCoeff (s : Vertex L) : (∑ j, exitWeight (graph L) (fun _ => x) (N s) s j)≤α := by
    have read := (move s).sum_exitWeight_map (fun _ => x) C o
    change (∑ j, exitWeight (graph L) (fun _ => x) (N s) ((move s).vertex o) j)=_ at read
    rw [moves] at read
    exact read.le.trans cost
  have root (s : Vertex L) : s∈N s :=
    Finset.mem_map.mpr ⟨o,rootMem,moves s⟩
  have near (s t : Vertex L) (h : t∈N s) : coordDistance (s d) (t d)<R+1 := by
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp h
    change coordDistance (s d) ((move s).vertex w d)<R+1
    calc
      _ = coordDistance ((move s).vertex o d) ((move s).vertex w d) :=
        congrArg (fun z : Vertex L => coordDistance (z d) ((move s).vertex w d)) (moves s).symm
      _ = coordDistance (o d) (w d) := torus_coordDistance_translation (s-o) o w d
      _ < R+1 := Nat.lt_succ_of_le (inside w hw d)
  have exit (s : Vertex L) (e : Bond L) (a b : Vertex L) (cross : Crosses (graph L) (N s) e a b) :
      coordDistance (s d) (b d)≤R+1 := by
    have close := near s a cross.1
    have one : coordDistance (a d) (b d)≤1 := by
      have step := torus_bond_coordDistance_le_one hL e d
      rcases cross.2.2 with ⟨hs,ht⟩ | ⟨hs,ht⟩
      · rwa [hs,ht] at step
      · rw [coordDistance_symm]
        rwa [hs,ht] at step
    have triangle := coordDistance_triangle (s d) (a d) (b d)
    omega
  exact (finite_set_correlation_bound (graph L) (fun _ => hx) (fun _ => hx₁) (fun _ => le_rfl)
    (fun s t => coordDistance (s d) (t d))
    (fun s a t => coordDistance_triangle (s d) (a d) (t d)) N (by omega)
    root near exit αpos contract shiftedCoeff u v).1

theorem cubeInterior_axialDistance_le (fits : 2*(R+1)+1≤L) (a : BoxVertex (R+1))
    (ha : a∈cubeInterior R) (d : Axis) :
    coordDistance ((cubeVertexOnTorus fits (cubeCenter (R+1))) d) ((cubeVertexOnTorus fits a) d)≤R := by
  have cap := (mem_cubeInterior a).mp ha d
  refine (coordDistance_castLE_le fits (cubeCenter (R+1) d) (a d)).trans ?_
  change (R+1-(a d).val)+((a d).val-(R+1))≤R
  omega

/-- Every step of the Simon iteration can advance by at most R+1 in
the chosen axial coordinate, including on the periodic seam. -/
theorem torus_axial_correlation_le_cube_power {x : ℝ} (hx : 0≤x) (hx₁ : x≤1)
    (R : ℕ) (fits : 2*(R+1)+1≤L) (αpos : 0<cubeExitCoefficient x R)
    (contract : cubeExitCoefficient x R<1) (d : Axis) (u v : Vertex L) :
    sourceCorrelation (graph L) (fun _ => x) u v≤
      (cubeExitCoefficient x R)^(coordDistance (u d) (v d)/(R+1)) := by
  let i := cubeEmbeddingOnTorus fits
  let o := i.vertex (cubeCenter (R+1))
  let C := (cubeInterior R).map i.vertex
  have center : cubeCenter (R+1)∈cubeInterior R := by
    apply (mem_cubeInterior _).mpr
    intro j
    change 1≤R+1 ∧ R+1≤2*R+1
    omega
  have coeff : (∑ j, exitWeight (graph L) (fun _ => x) C o j)=cubeExitCoefficient x R :=
    (i.sum_exitWeight_map (fun _ => x) (cubeInterior R) (cubeCenter (R+1))
      (cubeShell_covers_incident_on_torus fits)).trans (cubeExitCoefficient_eq_exitWeight x R)
  apply torus_axial_correlation_le_finiteCut hx hx₁ (by omega) R C o
    (Finset.mem_map_of_mem i.vertex center) _ αpos contract coeff.le d u v
  intro b hb e
  obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hb
  exact cubeInterior_axialDistance_le fits a ha e

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreeAxialTorusCut

-- P1 SOURCE PaperA.RelayChamberThreeBoxEncoding block
/-
module

public import PaperA.RelayChamberThreeChamberCharts
public import PaperA.RelayChamberThreeLocalVariance

/-! Identify affine local cycles with the actual fixed-charge native
box used by the plaquette-scan variance estimate. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.Ising PaperA.Ising.StaticWinding PaperA.Relay.Tube PaperA.Relay.Current

variable {L : ℕ} [NeZero L] {V E : Type*} [Fintype E] {G : Graph V E}

theorem chartExtend_support (C : G.Embedding (graph L)) (s : Bits E) :
    edgeSupport (chartExtend C s)=(edgeSupport s).map C.edge := by
  ext e
  constructor
  · intro hm
    by_cases inside : e∈chartEdges C
    · obtain ⟨b,rfl⟩ := (chartEdges_mem C e).mp inside
      rw [mem_edgeSupport,chartExtend_image] at hm
      exact Finset.mem_map.mpr ⟨b,mem_edgeSupport.mpr hm,rfl⟩
    · exact ((mem_edgeSupport.mp hm) (chartExtend_off C s inside)).elim
  · intro hm
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hm
    rw [mem_edgeSupport,chartExtend_image]
    exact mem_edgeSupport.mp hb

def chartCharge (C : G.Embedding (graph L)) (ref : Bits E) : Bits (Vertex L) :=
  (incident (graph L)).mulVecLin (chartExtend C ref)

def chartBoxEncode (C : G.Embedding (graph L)) (B : Axis → Arc L)
    (same : ∀ e, e∈chartEdges C ↔ insideWord B (bondWord e))
    (ref : Bits E) (q : cycles G Finset.univ) : BoxState B (chartCharge C ref) := by
  let bits := chartExtend C (ref+q.val)
  refine ⟨edgeSupport bits,?_,?_⟩
  · intro e he
    apply (same e).mp
    by_contra absent
    exact (mem_edgeSupport.mp he) (chartExtend_off C (ref+q.val) absent)
  · rw [edgeBits_edgeSupport,chartCharge]
    change (incident (graph L)).mulVecLin (chartExtend C (ref+q.val))=_
    rw [map_add,map_add,show (incident (graph L)).mulVecLin (chartExtend C q.val)=0 from
      chartEmbed_even C _ q.property.1,add_zero]

theorem chartBoxEncode_bits (C : G.Embedding (graph L)) (B : Axis → Arc L)
    (same : ∀ e, e∈chartEdges C ↔ insideWord B (bondWord e))
    (ref : Bits E) (q : cycles G Finset.univ) :
    edgeBits (chartBoxEncode C B same ref q).val=chartExtend C (ref+q.val) :=
  edgeBits_edgeSupport _

theorem chartBox_ref_closed (C : G.Embedding (graph L)) (B : Axis → Arc L)
    (same : ∀ e, e∈chartEdges C ↔ insideWord B (bondWord e))
    (ref : Bits E) (X : BoxState B (chartCharge C ref)) :
    even G (chartRestrict C (edgeBits X.val)-ref) := by
  have exterior (e : Bond L) (off : e∉chartEdges C) : edgeBits X.val e=0 := by
    have absent : e∉X.val := fun h => off ((same e).mpr (X.property.1 e h))
    simp [edgeBits,absent]
  have extend := chartExtend_restrict_of_supported C (edgeBits X.val) exterior
  have closed : (incident (graph L)).mulVecLin
      (chartExtend C (chartRestrict C (edgeBits X.val)-ref))=0 := by
    rw [map_sub,extend,map_sub,X.property.2,chartCharge,sub_self]
  funext v
  have h := congrFun closed (C.vertex v)
  rw [chartEmbed_boundary_image] at h
  exact h

def chartBoxDecode (C : G.Embedding (graph L)) (B : Axis → Arc L)
    (same : ∀ e, e∈chartEdges C ↔ insideWord B (bondWord e))
    (ref : Bits E) (X : BoxState B (chartCharge C ref)) : cycles G Finset.univ :=
  ⟨chartRestrict C (edgeBits X.val)-ref,chartBox_ref_closed C B same ref X,
    fun e h => (h (Finset.mem_univ e)).elim⟩

def chartBoxEquiv (C : G.Embedding (graph L)) (B : Axis → Arc L)
    (same : ∀ e, e∈chartEdges C ↔ insideWord B (bondWord e))
    (ref : Bits E) : (cycles G Finset.univ) ≃ BoxState B (chartCharge C ref) where
  toFun := chartBoxEncode C B same ref
  invFun := chartBoxDecode C B same ref
  left_inv q := by
    apply Subtype.ext
    change chartRestrict C (edgeBits (chartBoxEncode C B same ref q).val)-ref=q.val
    rw [chartBoxEncode_bits,chartRestrict_extend]
    abel
  right_inv X := by
    apply Subtype.ext
    apply (edgeBitsEquiv (E:=Bond L)).injective
    change edgeBits (chartBoxEncode C B same ref (chartBoxDecode C B same ref X)).val=edgeBits X.val
    rw [chartBoxEncode_bits]
    have cancel : ref+(chartBoxDecode C B same ref X).val=chartRestrict C (edgeBits X.val) := by
      change ref+(chartRestrict C (edgeBits X.val)-ref)=_
      abel
    rw [cancel]
    apply chartExtend_restrict_of_supported C _ _
    intro e off
    have absent : e∉X.val := fun h => off ((same e).mpr (X.property.1 e h))
    simp [edgeBits,absent]

theorem chartBoxEquiv_weight (C : G.Embedding (graph L)) (B : Axis → Arc L)
    (same : ∀ e, e∈chartEdges C ↔ insideWord B (bondWord e))
    (ref : Bits E) (w : ℝ) (q : cycles G Finset.univ) :
    boxGibbsWeight w (chartBoxEquiv C B same ref q)=gibbsWeight (fun _ => w) (ref+q.val) := by
  unfold boxGibbsWeight
  change Real.exp (-w * ((edgeSupport (chartExtend C (ref+q.val))).card : ℝ))=_
  rw [chartExtend_support,Finset.card_map,gibbsWeight_const_pow,← Real.exp_nat_mul]
  congr 1
  have eq : edgeSupport (ref+q.val) = affineSyndromeSupport (ref+q.val) := by
    ext e
    rw [mem_edgeSupport]
    change _ ↔ e ∈ (Finset.univ : Finset E).filter (fun b => (ref+q.val) b ≠ 0)
    exact ⟨fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,fun h => (Finset.mem_filter.mp h).2⟩
  rw [eq,mul_comm]
  apply congrArg (fun A : Finset E => (A.card : ℝ)*(-w))
  ext e
  unfold affineSyndromeSupport
  exact ⟨fun h => Finset.mem_filter.mpr (Finset.mem_filter.mp h),
    fun h => Finset.mem_filter.mpr (Finset.mem_filter.mp h)⟩

theorem chartBoxEquiv_law (C : G.Embedding (graph L)) (B : Axis → Arc L)
    (same : ∀ e, e∈chartEdges C ↔ insideWord B (bondWord e))
    (ref : Bits E) (w : ℝ) (q : cycles G Finset.univ) :
    boxGibbsLaw w (chartBoxEquiv C B same ref q) =
      gibbsWeight (fun _ => w) (ref+q.val) / ∑ t : cycles G Finset.univ, gibbsWeight (fun _ => w) (ref+t.val) := by
  unfold boxGibbsLaw boxGibbsPartition
  rw [chartBoxEquiv_weight]
  congr 1
  rw [← Equiv.sum_comp (chartBoxEquiv C B same ref) (fun X => boxGibbsWeight w X)]
  exact Finset.sum_congr rfl fun t _ => chartBoxEquiv_weight C B same ref w t

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreeBoxEncoding

-- P1 SOURCE PaperA.RelayChamberThreeBridgeEnergy block
/-
module

public import PaperA.RelayChamberThreeGlobalSlot
public import PaperA.RelayChamberSignedPathCost

/-! A native bridge word has the required signed energy bound once the
input draw has the stated global joint density. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.Ising PaperA.Relay.Tube PaperA.Relay

variable {L R : ℕ} [NeZero L]

theorem runPlaquettes_append (s : Syndrome L) (a b : List (Plaquette L)) :
    runPlaquettes s (a++b) = runPlaquettes (runPlaquettes s a) b := by
  induction a generalizing s with
  | nil => rfl
  | cons p a ih => exact ih (jump s p)

theorem scanSign_append (base : FillingSection L) (χ : SecondHomology L →ₗ[Bit] Bit)
    (s : Syndrome L) (a b : List (Plaquette L)) :
    scanSign base χ s (a++b) = scanSign base χ s a * scanSign base χ (runPlaquettes s a) b := by
  induction a generalizing s with
  | nil => simp [scanSign,runPlaquettes]
  | cons p a ih =>
    change transitionSign base χ s p * scanSign base χ (jump s p) (a++b) =
      (transitionSign base χ s p * scanSign base χ (jump s p) a) * scanSign base χ (runPlaquettes (jump s p) a) b
    rw [ih,mul_assoc]

theorem runPlaquettes_take_successor (s : Syndrome L) (word : List (Plaquette L)) (i : ℕ) :
    runPlaquettes s (word.take (i+1)) =
      match word[i]? with
      | none => runPlaquettes s (word.take i)
      | some p => jump (runPlaquettes s (word.take i)) p := by
  by_cases inside : i<word.length
  · rw [List.take_succ_eq_append_getElem inside,runPlaquettes_append,getElem?_pos word i inside]
    rfl
  · rw [List.take_of_length_le (by omega : word.length ≤ i+1),
      List.take_of_length_le (by omega : word.length ≤ i),getElem?_neg word i inside]

def nativePlaquettePath (base : FillingSection L) (χ : SecondHomology L →ₗ[Bit] Bit)
    (w : ℝ) (rate : Syndrome L → Plaquette L → ℝ) (nonneg : ∀ s a, 0 ≤ rate s a)
    (balance : ∀ s a, syndromeMass w (jump s a)*rate (jump s a) a = syndromeMass w s*rate s a)
    (N : ℕ) (s : Syndrome L) (word : List (Plaquette L)) :
    NativePath (signedSystem base χ w rate nonneg balance) N where
  state i := runPlaquettes s (word.take i)
  action i := word[i]?
  valid i _ := by
    rw [runPlaquettes_take_successor]
    cases word[i]? <;> rfl

theorem nativePlaquettePath_sign (base : FillingSection L) (χ : SecondHomology L →ₗ[Bit] Bit)
    (w : ℝ) (rate : Syndrome L → Plaquette L → ℝ) (nonneg : ∀ s a, 0 ≤ rate s a)
    (balance : ∀ s a, syndromeMass w (jump s a)*rate (jump s a) a = syndromeMass w s*rate s a)
    (N : ℕ) (s : Syndrome L) (word : List (Plaquette L)) (i : ℕ) :
    (nativePlaquettePath base χ w rate nonneg balance N s word).transportSign i =
      scanSign base χ s (word.take i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [NativePath.transportSign,ih,NativePath.stepSign]
    by_cases inside : i<word.length
    · rw [List.take_succ_eq_append_getElem inside,scanSign_append]
      simp only [nativePlaquettePath,getElem?_pos word i inside,signedSystem,scanSign,mul_one]
    · rw [List.take_of_length_le (by omega : word.length ≤ i+1),
        List.take_of_length_le (by omega : word.length ≤ i)]
      simp only [nativePlaquettePath,getElem?_neg word i inside,mul_one]

theorem globalBridgeWord3_length {d : Axis} {B : Axis → Arc L} (room : 10*R+2<L)
    (width : ∀ i ≠ d, (B i).width ≤ 10*R+1) (supports : Finset (Finset (Bond L)))
    (bridge : ∀ ω ∈ supports, Σ E, CylinderBridgeWord d B R ω E) (ω : Finset (Bond L)) :
    (globalBridgeWord3 supports bridge ω).length ≤ 135*L^8 := by
  by_cases yes : ω ∈ supports
  · let bridgeWord := bridge ω yes
    have length : (globalBridgeWord3 supports bridge ω).length ≤
        bridgeWord.1.card*(2*pairSliceLengthBound d B+1)*bridgePieceBound L R := by
      simpa only [globalBridgeWord3,dite_eq_left yes,bridgeWord] using bridgeWord.2.length_le
    have bonds : Fintype.card (Bond L) = 3*L^3 := by simp [Bond,Vertex,Axis]
    have count : bridgeWord.1.card ≤ 3*L^3 := (Finset.card_le_univ _).trans_eq bonds
    have slice := pairSliceLengthBound_le d B (10*R+1) width
    have sliceCap : 2*pairSliceLengthBound d B+1 ≤ 5*L := by omega
    have pieceCap : bridgePieceBound L R ≤ 9*L^4 := by
      unfold bridgePieceBound
      have W : 10*R+1 ≤ L := by omega
      exact (Nat.mul_le_mul_right (L^3) (Nat.mul_le_mul_left 9 W)).trans_eq (by ring)
    exact length.trans ((Nat.mul_le_mul (Nat.mul_le_mul count sliceCap) pieceCap).trans_eq (by ring))
  · simp [globalBridgeWord3,yes]

theorem cylinderBridgeSyndrome_slot_marginal {d : Axis} {B : Axis → Arc L}
    {w : ℝ} (hw : 0 ≤ w) (supports : Finset (Finset (Bond L)))
    (bridge : ∀ ω ∈ supports, Σ E, CylinderBridgeWord d B R ω E)
    (inputs : Finset (Syndrome L × Finset (Bond L))) (valid : ∀ p ∈ inputs, p.2 ∈ supports)
    (mass : Syndrome L × Finset (Bond L) → ℝ) (H : ℝ) (hH : 0 ≤ H)
    (inputDensity : ∀ p ∈ inputs, mass p ≤ H * syndromeJoint (Real.exp (-w)) p.1 p.2)
    (t : ℕ) (s : Syndrome L) :
    let x := Real.exp (-w)
    let mask := fun ω => plaquetteMask3 ((globalBridgeWord3 supports bridge ω).take t)
    let cost := (bridgeRecordBound3 L R : ℝ)*(H/x^(45*bridgeContainerBound R))
    (∑ p ∈ inputs.filter (fun p => (chamberBridgeSlot mask bridgeSyndromeToggle p).1=s), mass p) ≤
      cost * syndromeMass w s := by
  intro x mask cost
  let dest := chamberBridgeSlot mask bridgeSyndromeToggle
  have cap (ω : Finset (Bond L)) :
      (∑ p ∈ inputs.filter (fun p => dest p=(s,ω)), mass p) ≤ cost * syndromeJoint x s ω :=
    cylinderBridgeGlobalSlot_marginal x (Real.exp_pos _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw))
      supports bridge inputs valid mass H hH inputDensity t (s,ω)
  calc
    (∑ p ∈ inputs.filter (fun p => (dest p).1=s), mass p) =
        ∑ ω : Finset (Bond L), ∑ p ∈ inputs.filter (fun p => dest p=(s,ω)), mass p := by
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      cases same : dest p with
      | mk a b =>
        by_cases hit : a=s
        · subst a
          simp [Prod.mk.injEq]
        · simp [Prod.mk.injEq,hit]
    _ ≤ ∑ ω : Finset (Bond L), cost * syndromeJoint x s ω := Finset.sum_le_sum fun ω _ => cap ω
    _ = _ := by rw [← Finset.mul_sum,syndromeJoint_firstMarginal]

theorem cylinderBridge_energy {d : Axis} {B : Axis → Arc L}
    (room : 10*R+2<L) (width : ∀ i ≠ d, (B i).width ≤ 10*R+1) {w g : ℝ} (hw : 0 ≤ w) (hg : 0 < g)
    (base : FillingSection L) (χ : SecondHomology L →ₗ[Bit] Bit)
    (rate : Syndrome L → Plaquette L → ℝ) (floor : ∀ s a, g ≤ rate s a)
    (balance : ∀ s a, syndromeMass w (jump s a)*rate (jump s a) a = syndromeMass w s*rate s a)
    (supports : Finset (Finset (Bond L))) (bridge : ∀ ω ∈ supports, Σ E, CylinderBridgeWord d B R ω E)
    (inputs : Finset (Syndrome L × Finset (Bond L))) (valid : ∀ p ∈ inputs, p.2 ∈ supports)
    (mass : Syndrome L × Finset (Bond L) → ℝ) (hmass : ∀ p ∈ inputs, 0 ≤ mass p) (H : ℝ) (hH : 0 ≤ H)
    (inputDensity : ∀ p ∈ inputs, mass p ≤ H * syndromeJoint (Real.exp (-w)) p.1 p.2)
    (f : Syndrome L → ℝ) :
    let M := signedSystem base χ w rate (fun s a => hg.le.trans (floor s a)) balance
    let N : ℕ := 135*L^8
    let cost := (bridgeRecordBound3 L R : ℝ)*(H/(Real.exp (-w))^(45*bridgeContainerBound R))
    let word := globalBridgeWord3 supports bridge
    (∑ p ∈ inputs, mass p * (f p.1 - scanSign base χ p.1 (word p.2)*f (runPlaquettes p.1 (word p.2)))^2) ≤
      (2*(N:ℝ)^2*cost/g)*M.energy f := by
  intro M N cost word
  let μ (p : Syndrome L × Finset (Bond L)) := if p ∈ inputs then mass p else 0
  let path (p : Syndrome L × Finset (Bond L)) : NativePath M N :=
    nativePlaquettePath base χ w rate (fun s a => hg.le.trans (floor s a)) balance N p.1 (word p.2)
  have measure_nonneg (p) : 0 ≤ μ p := by
    by_cases yes : p ∈ inputs <;> simp [μ,yes,hmass]
  have cost_nonneg : 0 ≤ cost := mul_nonneg (Nat.cast_nonneg _) (div_nonneg hH (pow_nonneg (Real.exp_pos _).le _))
  have slot (t : ℕ) (s : Syndrome L) : timeMarginal μ path t s ≤ cost*M.π s := by
    let mask := fun ω => plaquetteMask3 ((word ω).take t)
    let dest := chamberBridgeSlot mask bridgeSyndromeToggle
    have state (p) : (path p).state t = (dest p).1 := by
      change runPlaquettes p.1 ((word p.2).take t) = bridgeSyndromeToggle (mask p.2) p.1
      exact (bridgeSyndromeToggle_native p.1 _).symm
    have projected : timeMarginal μ path t s =
        ∑ p ∈ inputs.filter (fun p => (dest p).1=s), mass p := by
      rw [timeMarginal,Finset.sum_filter,← Finset.sum_subset (Finset.subset_univ inputs)]
      · apply Finset.sum_congr rfl
        intro p hp
        by_cases hit : (dest p).1=s <;> simp [state,μ,hp,hit]
      · intro p _ hp
        simp [μ,hp]
    rw [projected]
    exact cylinderBridgeSyndrome_slot_marginal hw supports bridge inputs valid mass H hH inputDensity t s
  have energy := chamberSigned_paths_le_energy μ measure_nonneg path cost_nonneg hg floor
    (fun t _ s => slot t s) f
  have start (p : Syndrome L × Finset (Bond L)) : (path p).state 0 = p.1 := rfl
  have finish (p : Syndrome L × Finset (Bond L)) : (path p).state N = runPlaquettes p.1 (word p.2) := by
    change runPlaquettes p.1 ((word p.2).take N) = _
    rw [List.take_of_length_le (globalBridgeWord3_length room width supports bridge p.2)]
  have sign (p : Syndrome L × Finset (Bond L)) : (path p).transportSign N = scanSign base χ p.1 (word p.2) := by
    change (nativePlaquettePath base χ w rate _ balance N p.1 (word p.2)).transportSign N = _
    rw [nativePlaquettePath_sign,List.take_of_length_le (globalBridgeWord3_length room width supports bridge p.2)]
  simp only [start,finish,sign] at energy
  refine le_trans ?_ energy
  rw [← Finset.sum_subset (Finset.subset_univ inputs)]
  · exact le_of_eq (Finset.sum_congr rfl (fun p hp => by simp only [μ,ite_eq_left hp]))
  · intro p _ hp
    simp [μ,hp]

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreeBridgeEnergy

-- P1 SOURCE PaperA.RelayChamberThreeBridgeJobPlan block
/-
module

public import PaperA.RelayChamberThreeCylinderWalk

/-! The three-dimensional bridge plan contains exact zero-winding
native jobs and the slice paths needed to account for off-support
bonds at every completed or active job. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.Ising PaperA.Ising.StaticWinding
open PaperA.Relay PaperA.Relay.Tube

variable {L : ℕ} [NeZero L]

omit [NeZero L] in
def pairSliceLengthBound (d : Axis) (B : Axis → Arc L) : ℕ :=
  ∑ i : Axis, if i=d then 0 else (B i).width

theorem paddedSliceLengthBound_eq (d : Axis) (B : Axis → Arc L) :
    chamberSliceLengthBound d.succ (padCylinderArc B) = pairSliceLengthBound d B := by
  rw [chamberSliceLengthBound, pairSliceLengthBound, Fin.sum_univ_succ]
  have zero : (0 : Fin 4) ≠ d.succ := (Fin.succ_ne_zero _).symm
  simp [zero,padCylinderArc]

omit [NeZero L] in
theorem pairSliceLengthBound_le (d : Axis) (B : Axis → Arc L) (r : ℕ)
    (width : ∀ i ≠ d, (B i).width ≤ r) : pairSliceLengthBound d B ≤ 2*r := by
  rw [pairSliceLengthBound,← Finset.sum_erase_add _ (fun i : Axis => if i=d then 0 else (B i).width)
    (Finset.mem_univ d)]
  simp only [ite_true,add_zero]
  calc
    _ ≤ ∑ _ ∈ (Finset.univ.erase d), r := by
      apply Finset.sum_le_sum
      intro i hi
      have off := Finset.ne_of_mem_erase hi
      rw [ite_eq_right off]
      exact width i off
    _ = _ := by simp [Finset.card_erase_of_mem,Axis]

def pairSliceRoot (d : Axis) (B : Axis → Arc L) : Vertex L :=
  dropVertex (chamberPairSliceRoot d.succ (padCylinderArc B))

structure CylinderSliceRoute (d : Axis) (B : Axis → Arc L) where
  endpoint : Vertex L
  level : endpoint d = 0
  word : List (Bond L)
  walk : BondWalk (graph L) (pairSliceRoot d B) endpoint word
  inside : ∀ e ∈ word, e ∈ pairCylinderBonds d B
  short : word.length ≤ pairSliceLengthBound d B

def projectedSliceRoute (hL : 5 ≤ L) (d : Axis) (B : Axis → Arc L)
    (u : ChamberSlicePoint (chamberPairCylinder d.succ (padCylinderArc B)) d.succ) :
    CylinderSliceRoute d B := by
  let paths := chamberPairCylinder_rootPaths hL d.succ (padCylinderArc B)
  refine ⟨dropVertex u.val,u.property.1,(paths.word u).map dropBond,
    cylinder_project_bondWalk hL d B (paths.route u),
    cylinder_project_word_inside hL d B (paths.route u),?_⟩
  rw [List.length_map,← paddedSliceLengthBound_eq]
  exact paths.short u

structure CylinderClosedWalkJob (d : Axis) (B : Axis → Arc L) where
  start : Vertex L
  word : List (DirectedBond L)
  walk : DirectedWalk L start start word
  inside : ∀ e ∈ word.map Prod.fst, e ∈ pairCylinderBonds d B
  zeroWinding : ∀ i, (word.map (axialCutIncrement i)).sum = 0

def CylinderClosedWalkJob.mask {d : Axis} {B : Axis → Arc L}
    (j : CylinderClosedWalkJob d B) : Bits (Bond L) :=
  walkBits (j.word.map Prod.fst)

theorem CylinderClosedWalkJob.zeroDisplacement {d : Axis} {B : Axis → Arc L}
    (job : CylinderClosedWalkJob d B) (i : Axis) : (job.word.map (axialIncrement i)).sum = 0 := by
  rw [directedWalk_closed_displacement i job.walk,job.zeroWinding,mul_zero]

def projectedCylinderJob (hL : 5 ≤ L) (d : Axis) (B : Axis → Arc L)
    (p : ChamberClosedJob (chamberPairCylinderBonds d.succ (padCylinderArc B))) :
    CylinderClosedWalkJob d B := by
  let chosen := cylinder_project_sheetWalk hL d B p.walk
  let directed := chosen.choose
  have info := chosen.choose_spec
  refine ⟨dropVertex p.start,directed,info.1,?_,info.2.2⟩
  rw [info.2.1]
  exact cylinder_project_word_inside hL d B p.walk

theorem projectedCylinderJob_labels (hL : 5 ≤ L) (d : Axis) (B : Axis → Arc L)
    (p : ChamberClosedJob (chamberPairCylinderBonds d.succ (padCylinderArc B))) :
    (projectedCylinderJob hL d B p).word.map Prod.fst = p.word.map dropBond :=
  (cylinder_project_sheetWalk hL d B p.walk).choose_spec.2.1

theorem projectedCylinderJob_length (hL : 5 ≤ L) (d : Axis) (B : Axis → Arc L)
    (p : ChamberClosedJob (chamberPairCylinderBonds d.succ (padCylinderArc B))) :
    (projectedCylinderJob hL d B p).word.length = p.word.length := by
  simpa only [List.length_map] using congrArg List.length (projectedCylinderJob_labels hL d B p)

theorem projectedCylinderJob_mask (hL : 5 ≤ L) (d : Axis) (B : Axis → Arc L)
    (p : ChamberClosedJob (chamberPairCylinderBonds d.succ (padCylinderArc B))) (e : Bond L) :
    (projectedCylinderJob hL d B p).mask e = walkBits p.word (padBond hL e) := by
  rw [CylinderClosedWalkJob.mask,projectedCylinderJob_labels]
  exact padded_walkBits_drop hL d B p.word (chamberSheetBondWalk_bonds_mem p.walk) e

private theorem projectedCylinderJobs_mask (hL : 5 ≤ L) (d : Axis) (B : Axis → Arc L)
    (jobs : List (ChamberClosedJob (chamberPairCylinderBonds d.succ (padCylinderArc B)))) (e : Bond L) :
    ((jobs.map (fun p => (projectedCylinderJob hL d B p).mask)).sum) e =
      ((jobs.map (fun p => walkBits p.word)).sum) (padBond hL e) := by
  induction jobs with
  | nil => rfl
  | cons p tail ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Pi.add_apply,Pi.add_apply,
      projectedCylinderJob_mask,ih]

structure CylinderBridgeJobPlan (d : Axis) (B : Axis → Arc L) (occupied E : Finset (Bond L)) where
  jobs : List (CylinderClosedWalkJob d B)
  bits : (jobs.map CylinderClosedWalkJob.mask).sum = edgeBits E
  size : (jobs.map (fun j => j.word.length)).sum ≤ E.card*(2*pairSliceLengthBound d B+1)
  completed : ∀ n : ℕ, ∃ routes : Fin 4 → CylinderSliceRoute d B, ∀ e ∉ occupied,
    (((jobs.take n).map CylinderClosedWalkJob.mask).sum) e ≠ 0 → ∃ j, e ∈ (routes j).word
  active : ∀ job ∈ jobs, ∃ routes : Fin 4 → CylinderSliceRoute d B, ∀ e ∈ job.word.map Prod.fst,
    e ∉ occupied → ∃ j, e ∈ (routes j).word

theorem cylinderBridgePlan_exists (hL : 5 ≤ L) (d : Axis) (B : Axis → Arc L)
    (room : ∀ i ≠ d, (B i).width+1 < L) (E : Finset (Bond L)) (inside : E ⊆ pairCylinderBonds d B)
    (evenE : even (graph L) (edgeBits E)) (axialZero : winding L (bondChain L (bondMask E)) d = 0) :
    Nonempty (CylinderBridgeJobPlan d B E E) := by
  let E4 := E.map (padBond hL)
  have incl4 : E4 ⊆ chamberPairCylinderBonds d.succ (padCylinderArc B) := by
    intro e he
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp he
    exact padBond_inCylinder hL d B (inside hb)
  have closed := padBond_even_mask hL E evenE
  have axZero4 : PaperA.FK.Torus.h (edgeBits E4) d.succ = 0 :=
    (padBond_winding_mask hL E d).trans axialZero
  obtain ⟨plan⟩ := chamberBridgeJobPlan_exists hL d.succ (padCylinderArc B) (padCylinder_room hL d B room)
    E4 E4 incl4 (fun _ h => h) closed axZero4
  let project := projectedCylinderJob hL d B
  have off (e : Bond L) (offE : e ∉ E) : padBond hL e ∉ E4 := by
    intro used
    obtain ⟨f,hf,eq⟩ := Finset.mem_map.mp used
    exact offE ((padBond hL).injective eq ▸ hf)
  refine ⟨⟨plan.jobs.map project,?_,?_,?_,?_⟩⟩
  · funext e
    rw [List.map_map,Function.comp_def,projectedCylinderJobs_mask]
    exact (congrFun plan.bits (padBond hL e)).trans (padded_edgeBits_map hL E e)
  · have same : ((plan.jobs.map project).map (fun j => j.word.length)).sum =
        (plan.jobs.map (fun p => p.word.length)).sum := by
      rw [List.map_map]
      congr 1
      apply List.map_congr_left
      intro p _
      exact projectedCylinderJob_length hL d B p
    have cap := plan.size
    change _ ≤ (E.map (padBond hL)).card*(2*chamberSliceLengthBound d.succ (padCylinderArc B)+1) at cap
    rw [Finset.card_map] at cap
    rw [same]
    exact cap.trans_eq (congrArg (fun S => E.card*(2*S+1)) (paddedSliceLengthBound_eq d B))
  · intro n
    obtain ⟨routes,trace⟩ := plan.completed n
    refine ⟨fun i => projectedSliceRoute hL d B (routes i),?_⟩
    intro e offE live
    rw [← List.map_take,List.map_map,Function.comp_def,projectedCylinderJobs_mask] at live
    obtain ⟨i,used⟩ := trace (padBond hL e) (off e offE) live
    exact ⟨i,by
      change e ∈ ((chamberPairCylinder_rootPaths hL d.succ (padCylinderArc B)).word (routes i)).map dropBond
      exact List.mem_map.mpr ⟨padBond hL e,used,dropBond_padBond hL e⟩⟩
  · intro job used
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp used
    obtain ⟨routes,trace⟩ := plan.active j hj
    refine ⟨fun i => projectedSliceRoute hL d B (routes i),?_⟩
    intro e seen offE
    rw [projectedCylinderJob_labels] at seen
    obtain ⟨f,hf,proj⟩ := List.mem_map.mp seen
    have same := padBond_dropBond_of_cylinder hL d B (chamberSheetBondWalk_bonds_mem j.walk f hf)
    have notSeen : f ∉ E4 := by
      rw [← same,proj]
      exact off e offE
    obtain ⟨i,route⟩ := trace f hf notSeen
    exact ⟨i,List.mem_map.mpr ⟨f,route,proj⟩⟩

/-- Select the jobs from the bridge mask alone. A larger occupied support
can only reduce the set of bonds needing a slice-route record. -/
def cylinderBridgePlan (hL : 5 ≤ L) (d : Axis) (B : Axis → Arc L)
    (room : ∀ i ≠ d, (B i).width+1 < L) (E : Finset (Bond L)) (inside : E ⊆ pairCylinderBonds d B)
    (evenE : even (graph L) (edgeBits E)) (axialZero : winding L (bondChain L (bondMask E)) d = 0) :
    CylinderBridgeJobPlan d B E E :=
  Classical.choice (cylinderBridgePlan_exists hL d B room E inside evenE axialZero)

def CylinderBridgeJobPlan.for_occupied {d : Axis} {B : Axis → Arc L} {A E O : Finset (Bond L)}
    (plan : CylinderBridgeJobPlan d B A E) (sub : A ⊆ O) : CylinderBridgeJobPlan d B O E := by
  refine ⟨plan.jobs,plan.bits,plan.size,?_,?_⟩
  · intro n
    obtain ⟨routes,trace⟩ := plan.completed n
    exact ⟨routes,fun e he h => trace e (fun ha => he (sub ha)) h⟩
  · intro j hj
    obtain ⟨routes,trace⟩ := plan.active j hj
    exact ⟨routes,fun e he h => trace e he (fun ha => h (sub ha))⟩

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreeBridgeJobPlan

-- P1 SOURCE PaperA.RelayChamberThreeBridgeScaling block
/-
module

public import PaperA.RelayChamberThreeBridgeEnergy

/-! The three-dimensional bridge constant has polynomial dependence
on the period and exponential dependence on the chamber radius. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section

private theorem succ_le_binary (n : ℕ) : n+1 ≤ 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    omega

set_option maxHeartbeats 600000 in
theorem bridgeRecordBound3_width (L R : ℕ) (hR : 0 < R) :
    bridgeRecordBound3 L R ≤ L^45*2^(14475*R) := by
  let K := bridgeContainerBound R
  have Kcap : K ≤ 74*R := by unfold K bridgeContainerBound; omega
  have binary : (8 : ℕ)^(2*K) = 2^(6*K) := by
    rw [show (8:ℕ)=2^3 by decide,← pow_mul]
    congr 1
    omega
  have perRoot : (K+1)*(8^(2*K)*2^(3*(2*K+1))) ≤ 2^(13*K+3) := by
    calc
      _ ≤ 2^K*(8^(2*K)*2^(3*(2*K+1))) := Nat.mul_le_mul_right _ (succ_le_binary K)
      _ = _ := by
        rw [binary,show 3*(2*K+1)=6*K+3 by omega,
          ← pow_add (2:ℕ) (6*K) (6*K+3),← pow_add (2:ℕ) K (6*K+(6*K+3))]
        exact congrArg (fun n : ℕ => (2:ℕ)^n) (by omega)
  calc
    bridgeRecordBound3 L R ≤ (L^3*2^(13*K+3))^15 := by
      change (L^3*((K+1)*(8^(2*K)*2^(3*(2*K+1)))))^15 ≤ (L^3*2^(13*K+3))^15
      exact Nat.pow_le_pow_left (Nat.mul_le_mul_left (L^3) perRoot) 15
    _ = L^45*2^(195*K+45) := by
      have exponent : (13*K+3)*15=195*K+45 := by omega
      rw [mul_pow,← pow_mul L 3 15,← pow_mul (2:ℕ) (13*K+3) 15,exponent,show 3*15=45 by decide]
    _ ≤ _ := by
      have exponents : 195*K+45≤14475*R := by omega
      exact Nat.mul_le_mul_left (L^45) (Nat.pow_le_pow_right (by decide : 0<2) exponents)

theorem bridgeRecordWeight3_scaling (L R : ℕ) (hR : 0 < R) {H w : ℝ} (hH : 0 ≤ H) (hw : 0 ≤ w) :
    (bridgeRecordBound3 L R : ℝ)*(H/(Real.exp (-w))^(45*bridgeContainerBound R)) ≤
      ((L:ℝ)^45*(2:ℝ)^(14475*R))*(H*Real.exp (3330*(R:ℝ)*w)) := by
  let k := 45*bridgeContainerBound R
  have small : k ≤ 3330*R := by unfold k bridgeContainerBound; omega
  have kc : (k : ℝ) ≤ 3330*(R : ℝ) := by exact_mod_cast small
  have records : (bridgeRecordBound3 L R : ℝ) ≤ (L:ℝ)^45*(2:ℝ)^(14475*R) := by
    exact_mod_cast bridgeRecordBound3_width L R hR
  have ratio : H/(Real.exp (-w))^k = H*Real.exp ((k:ℝ)*w) := by
    rw [← Real.exp_nat_mul,div_eq_mul_inv,← Real.exp_neg]
    congr 2
    ring
  change (bridgeRecordBound3 L R : ℝ)*(H/(Real.exp (-w))^k) ≤ _
  rw [ratio]
  exact mul_le_mul records
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right kc hw)) hH)
    (mul_nonneg hH (Real.exp_pos _).le) (by positivity)

theorem cylinderBridge_energy_coefficient_scaling (L R : ℕ) (hR : 0 < R)
    {H w g : ℝ} (hH : 0 ≤ H) (hw : 0 ≤ w) (hg : 0 < g) :
    let N : ℕ := 135*L^8
    let cost := (bridgeRecordBound3 L R : ℝ)*(H/(Real.exp (-w))^(45*bridgeContainerBound R))
    2*(N:ℝ)^2*cost/g ≤ (36450*(L:ℝ)^61*(2:ℝ)^(14475*R)*Real.exp (3330*(R:ℝ)*w))*(H/g) := by
  intro N cost
  have compare := bridgeRecordWeight3_scaling L R hR hH hw
  calc
    _ ≤ 2*(N:ℝ)^2*(((L:ℝ)^45*(2:ℝ)^(14475*R))*(H*Real.exp (3330*(R:ℝ)*w)))/g :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left compare (by positivity)) hg.le
    _ = _ := by
      dsimp only [N]
      push_cast
      ring

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreeBridgeScaling

-- P1 SOURCE PaperA.RelayChamberThreeBridgeSign block
/-
module

public import PaperA.RelayChamberThreeGlobalBridge
public import PaperA.RelayChamberThreeCylinder

/-! The sign of a native bridge word is determined by its reference
chain in the same pair cylinder and by its two endpoint fillings. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.Ising PaperA.Relay.Tube

variable {L R : ℕ} [NeZero L]

theorem plaquetteWordChain_inCylinder (d : Axis) (B : Axis → Arc L)
    (word : List (Plaquette L))
    (inside : ∀ a ∈ word, insideProduct (pairCylinderProduct d B) (plaquetteWord a)) :
    plaquetteWordChain word ∈ productChains (pairCylinderProduct d B) 2 := by
  intro z hz
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (chamberCellSum_mem_list hz)
  exact ⟨inside p hp,plaquetteWord_degree p⟩

/-- Close any reference membrane by the same fillings used for the native
endpoints. Its boundary is the symmetric difference of their syndromes. -/
def cylinderReferenceSurface (base : FillingSection L) (s t : Syndrome L)
    (ref : TwoChain L) (ends : d 3 ref.val = bondChain L (s.val+t.val)) : twoCycles L := by
  refine ⟨(base s).val.val+ref.val+(base t).val.val,?_⟩
  refine ⟨Submodule.add_mem _ (Submodule.add_mem _ (base s).val.property ref.property) (base t).val.property,?_⟩
  change d 3 ((base s).val.val+ref.val+(base t).val.val) = 0
  rw [map_add,map_add,(base s).property,(base t).property,ends,map_add]
  calc
    _ = (bondChain L s.val+bondChain L s.val)+(bondChain L t.val+bondChain L t.val) := by abel
    _ = _ := by simp only [ZModModule.add_self,add_zero]

theorem cylinderScanSign_eq_reference (axis : Axis) (B : Axis → Arc L)
    (base : FillingSection L) (χ : SecondHomology L →ₗ[Bit] Bit)
    (s : Syndrome L) (word : List (Plaquette L))
    (inside : ∀ a ∈ word, insideProduct (pairCylinderProduct axis B) (plaquetteWord a))
    (ref : TwoChain L) (localRef : ref.val ∈ productChains (pairCylinderProduct axis B) 2)
    (ends : d 3 ref.val = bondChain L (s.val+(runPlaquettes s word).val)) :
    scanSign base χ s word =
      spinSign (χ ((twoBoundaries L).mkQ (cylinderReferenceSurface base s (runPlaquettes s word) ref ends))) := by
  let native := scanSurface base s word
  let reference := cylinderReferenceSurface base s (runPlaquettes s word) ref ends
  have localDiff : (native+reference).val ∈ productChains (pairCylinderProduct axis B) 2 := by
    have same : (native+reference).val = plaquetteWordChain word+ref.val := by
      change ((base s).val.val+plaquetteWordChain word+(base (runPlaquettes s word)).val.val)+
        ((base s).val.val+ref.val+(base (runPlaquettes s word)).val.val) = _
      calc
        _ = (plaquetteWordChain word+ref.val)+((base s).val.val+(base s).val.val)+
          ((base (runPlaquettes s word)).val.val+(base (runPlaquettes s word)).val.val) := by abel
        _ = _ := by simp only [ZModModule.add_self,add_zero]
    rw [same]
    exact Submodule.add_mem _ (plaquetteWordChain_inCylinder axis B word inside) localRef
  have agree := cylinder_cycleClass_eq_reference (pairCylinderProduct axis B) axis
    (pairCylinderProduct_periodic axis B) native reference localDiff
  rw [scanSign_eq_character]
  change spinSign (χ ((twoBoundaries L).mkQ native)) = spinSign (χ ((twoBoundaries L).mkQ reference))
  rw [agree]

theorem cylinderScanSign_eq_of_same_endpoint (axis : Axis) (B : Axis → Arc L)
    (base : FillingSection L) (χ : SecondHomology L →ₗ[Bit] Bit)
    (s : Syndrome L) (first second : List (Plaquette L))
    (insideFirst : ∀ a ∈ first, insideProduct (pairCylinderProduct axis B) (plaquetteWord a))
    (insideSecond : ∀ a ∈ second, insideProduct (pairCylinderProduct axis B) (plaquetteWord a))
    (endpoints : runPlaquettes s first = runPlaquettes s second) :
    scanSign base χ s first = scanSign base χ s second := by
  let ref : TwoChain L := ⟨plaquetteWordChain second,plaquetteWordChain_grade second⟩
  have sameBoundary : d 3 ref.val = bondChain L (s.val+(runPlaquettes s first).val) := by
    change d 3 (plaquetteWordChain second) = _
    rw [plaquetteWordChain_boundary,endpoints,runPlaquettes_val]
    congr 1
    rw [← add_assoc,ZModModule.add_self,zero_add]
  rw [cylinderScanSign_eq_reference axis B base χ s first insideFirst ref
    (plaquetteWordChain_inCylinder axis B second insideSecond) sameBoundary,scanSign_eq_character]
  congr 3
  apply Subtype.ext
  change (base s).val.val+plaquetteWordChain second+(base (runPlaquettes s first)).val.val =
    (base s).val.val+plaquetteWordChain second+(base (runPlaquettes s second)).val.val
  rw [endpoints]

theorem CylinderBridgeWord.sign_eq_reference_word {axis : Axis} {B : Axis → Arc L}
    {O E : Finset (Bond L)} (bridge : CylinderBridgeWord axis B R O E)
    (base : FillingSection L) (χ : SecondHomology L →ₗ[Bit] Bit)
    (s : Syndrome L) (reference : List (Plaquette L))
    (insideRef : ∀ a ∈ reference, insideProduct (pairCylinderProduct axis B) (plaquetteWord a))
    (fills : plaquetteMask3 reference = E) :
    scanSign base χ s bridge.word = scanSign base χ s reference := by
  apply cylinderScanSign_eq_of_same_endpoint axis B base χ s bridge.word reference bridge.confined insideRef
  have target : plaquetteTrace bridge.word = plaquetteTrace reference := by
    have eq := congrArg bondMask (bridge.fills.trans fills.symm)
    change bondMask (plaquetteTrace bridge.word).support =
      bondMask (plaquetteTrace reference).support at eq
    simpa only [bondMask_supportOf] using eq
  apply Subtype.ext
  rw [runPlaquettes_val,runPlaquettes_val,target]

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreeBridgeSign

-- P1 SOURCE PaperA.RelayChamberThreeChamberCharts block
/-
module

public import PaperA.RelayChamberThreeRingBridges

/-! Each actual rectangular chamber is the full native box on its
interval, including the final extended chamber. Its internal
bond chart is onto the native bonds of that box. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus.PinchedStationRing3

noncomputable section
open scoped Classical Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid Tile PaperA.FK PaperA.Relay.Tube

variable {L R M : ℕ} [NeZero L] {normal : Axis}
variable (T : PinchedStationRing3 L R M normal)

abbrev ChamberIndex (L R M : ℕ) := Fin M × PinchedIndex L R

theorem chamberTop_le (j : PinchedIndex L R) (k : Axis) : chamberTop T.axial j k≤4*R := by
  have rho : pinchedRemainder L R ≤ 2*R := by
    have := Nat.mod_lt L (show 0<2*R+1 by omega)
    unfold pinchedRemainder
    omega
  have ext : pinchedExtension j≤2*R := by
    unfold pinchedExtension
    split <;> omega
  unfold chamberTop
  split <;> omega

def axialStart (j : PinchedIndex L R) (k : Axis) : ℕ := if k=T.axial then j.val*(2*R+1) else 0

def chamberBox (p : ChamberIndex L R M) (k : Axis) : Arc L :=
  ⟨T.shiftAt p.1 k+(T.axialStart p.2 k : Fin L),chamberTop T.axial p.2 k,by
    have := T.chamberTop_le p.2 k
    have := T.room
    omega⟩

theorem chamberBox_width (p : ChamberIndex L R M) (k : Axis) : (T.chamberBox p k).width≤4*R :=
  T.chamberTop_le p.2 k

def chamberChart (p : ChamberIndex L R M) : (rectangleGraph (chamberTop T.axial p.2)).Embedding (graph L) where
  vertex := (chamberIntoPinched T.axial T.port p.2).vertex.trans (T.tube p.1).embed.vertex
  edge := (chamberIntoPinched T.axial T.port p.2).edge.trans (T.tube p.1).embed.edge
  src_eq e :=
    ((T.tube p.1).embed.src_eq ((chamberIntoPinched T.axial T.port p.2).edge e)).trans
      (congrArg (T.tube p.1).embed.vertex ((chamberIntoPinched T.axial T.port p.2).src_eq e))
  dst_eq e :=
    ((T.tube p.1).embed.dst_eq ((chamberIntoPinched T.axial T.port p.2).edge e)).trans
      (congrArg (T.tube p.1).embed.vertex ((chamberIntoPinched T.axial T.port p.2).dst_eq e))

theorem chamberChart_edge_tube (p : ChamberIndex L R M) (e : RectangleBond (chamberTop T.axial p.2)) :
    (T.chamberChart p).edge e = (T.tube p.1).embed.edge (.inr ⟨p.2,e⟩) := rfl

theorem chamberChart_vertex_coord (p : ChamberIndex L R M)
    (u : RectangleVertex (chamberTop T.axial p.2)) (k : Axis) :
    (T.chamberChart p).vertex u k = (T.chamberBox p k).start+((u k).val : Fin L) := by
  have native : pinchedVertex3 T.axial T.short ⟨p.2,u⟩ k =
      ((u k).val : Fin L)+(T.axialStart p.2 k : Fin L) := by
    rw [← Nat.cast_add]
    apply Fin.ext
    have valid := (pinchedVertex3 T.axial T.short ⟨p.2,u⟩ k).isLt
    change (u k).val+T.axialStart p.2 k<L at valid
    rw [Fin.val_natCast,Nat.mod_eq_of_lt valid]
    rfl
  change pinchedVertex3 T.axial T.short ⟨p.2,u⟩ k+T.shiftAt p.1 k =
    (T.shiftAt p.1 k+(T.axialStart p.2 k : Fin L))+(u k).val
  rw [native]
  abel

theorem chamberChart_edge_direction (p : ChamberIndex L R M)
    (e : RectangleBond (chamberTop T.axial p.2)) : ((T.chamberChart p).edge e).1=e.val.1 := rfl

theorem chamberChart_edge_coord (p : ChamberIndex L R M)
    (e : RectangleBond (chamberTop T.axial p.2)) (k : Axis) :
    ((T.chamberChart p).edge e).2 k=(T.chamberBox p k).start+((e.val.2 k).val : Fin L) :=
  (congrFun ((T.chamberChart p).src_eq e) k).trans (T.chamberChart_vertex_coord p e.val.2 k)

theorem inside_bond_iff_axis (B : Axis → Arc L) (e : Bond L) :
    insideWord B (bondWord e) ↔ ∀ k, insideTile (B k) (edgeTile e.2 e.1 k) := by
  constructor
  · intro h k
    fin_cases k
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
  · intro h
    exact ⟨h 0,h 1,h 2,trivial⟩

theorem chamberChart_edges_iff (p : ChamberIndex L R M) (e : Bond L) :
    e∈chartEdges (T.chamberChart p) ↔ insideWord (T.chamberBox p) (bondWord e) := by
  rw [chartEdges_mem,inside_bond_iff_axis]
  constructor
  · rintro ⟨b,rfl⟩ k
    let B := T.chamberBox p k
    have coord : (((T.chamberChart p).edge b).2 k-B.start).val=(b.val.2 k).val := by
      rw [T.chamberChart_edge_coord]
      change (B.start+(b.val.2 k).val-B.start).val=_
      rw [add_sub_cancel_left,Fin.val_natCast,Nat.mod_eq_of_lt]
      exact lt_of_le_of_lt (Nat.le_of_lt_succ (b.val.2 k).isLt) B.width_lt
    rw [edgeTile,T.chamberChart_edge_direction]
    by_cases active : k=b.val.1
    · rw [ite_eq_left active]
      change (((T.chamberChart p).edge b).2 k-B.start).val+1≤B.width
      have width : B.width=chamberTop T.axial p.2 b.val.1 := by
        change chamberTop T.axial p.2 k=_
        rw [active]
      rw [coord,active,width]
      exact Nat.succ_le_of_lt b.property
    · rw [ite_eq_right active]
      change (((T.chamberChart p).edge b).2 k-B.start).val≤B.width
      rw [coord]
      exact Nat.le_of_lt_succ (b.val.2 k).isLt
  · intro localEdge
    let B := T.chamberBox p
    have on (k : Axis) : (e.2 k-(B k).start).val≤chamberTop T.axial p.2 k := by
      have h := localEdge k
      rw [edgeTile] at h
      by_cases active : k=e.1
      · rw [ite_eq_left active] at h
        exact (Nat.le_succ _).trans h
      · rw [ite_eq_right active] at h
        exact h
    let u : RectangleVertex (chamberTop T.axial p.2) :=
      fun k => ⟨(e.2 k-(B k).start).val,Nat.lt_succ_of_le (on k)⟩
    have strict : (u e.1).val<chamberTop T.axial p.2 e.1 := by
      have h := localEdge e.1
      rw [edgeTile,ite_eq_left rfl] at h
      exact h
    let b : RectangleBond (chamberTop T.axial p.2) := ⟨(e.1,u),strict⟩
    refine ⟨b,Prod.ext ?_ (funext fun k => ?_)⟩
    · exact T.chamberChart_edge_direction p b
    · rw [T.chamberChart_edge_coord]
      change (B k).start+(((e.2 k-(B k).start).val : ℕ) : Fin L)=e.2 k
      rw [Fin.cast_val_eq_self]
      abel

theorem chamberChart_edges_subset_tube (p : ChamberIndex L R M) :
    chartEdges (T.chamberChart p)⊆(T.tube p.1).edges := by
  intro e h
  obtain ⟨a,rfl⟩ := (chartEdges_mem _ _).mp h
  rw [T.chamberChart_edge_tube]
  exact chartEdges_image _ _

theorem chamberCharts_disjoint {p q : ChamberIndex L R M} (different : p≠q) :
    Disjoint (chartEdges (T.chamberChart p)) (chartEdges (T.chamberChart q)) := by
  rw [Finset.disjoint_left]
  intro e inP inQ
  by_cases tubes : p.1=q.1
  · obtain ⟨a,ha⟩ := (chartEdges_mem _ _).mp inP
    obtain ⟨b,hb⟩ := (chartEdges_mem _ _).mp inQ
    have common := ha.trans hb.symm
    rw [T.chamberChart_edge_tube,T.chamberChart_edge_tube,tubes] at common
    have chamber : p.2=q.2 :=
      congrArg Sigma.fst (Sum.inr.inj ((T.tube q.1).embed.edge.injective common))
    exact different (Prod.ext tubes chamber)
  · exact Finset.disjoint_left.mp (T.edge_apart tubes)
      (T.chamberChart_edges_subset_tube p inP) (T.chamberChart_edges_subset_tube q inQ)

end
end PaperA.Relay.ThreeTorus.PinchedStationRing3

-/
-- P1 END PaperA.RelayChamberThreeChamberCharts

-- P1 SOURCE PaperA.RelayChamberThreeChamberLaw block
/-
module

public import PaperA.RelayChamberThreeChamberCharts
public import PaperA.RelayChamberThreeFixedCutLaw
public import PaperA.RelayChamberThreeRingTagLaw
public import PaperA.RelayChamberFixedCutTensorization

/-! The fixed-exterior, fixed-tag three-dimensional fiber has the product
Gibbs law of its actual rectangular chambers. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus.PinchedStationRing3

noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.Ising PaperA.Relay.Tube PaperA.Relay
open PaperA.FiniteProductVariance PaperA.FiniteCayleyGap PaperA.Ising.StaticWinding

variable {L R M : ℕ} [NeZero L] {normal : Axis}
variable (T : PinchedStationRing3 L R M normal)

abbrev ChamberCoordinates := ∀ j : ChamberIndex L R M, PinchedLocalCycle3 T.axial j.2

abbrev chamberReference {b : T.ExteriorKey} {τ : RingTags M}
    (ref : T.TagFiber b τ) (i : Fin M) : PinchedTaggedCycle3 T.axial T.port T.count (τ.val i) :=
  T.taggedParts ref i

def chamberCoordinatesEquiv {b : T.ExteriorKey} {τ : RingTags M} (ref : T.TagFiber b τ) :
    T.TagFiber b τ ≃ T.ChamberCoordinates :=
  let e := T.tagFiberEquiv b τ
  let f (i : Fin M) := pinchedTaggedEquiv3 (T.chamberReference ref i)
  { toFun := fun s j => f j.1 (e s j.1) j.2
    invFun := fun q => e.symm (fun i => (f i).symm (fun j => q (i,j)))
    left_inv := by
      intro s
      apply e.injective
      change e (e.symm (fun i => (f i).symm (f i (e s i))))=e s
      exact (e.apply_symm_apply _).trans (funext fun i => (f i).symm_apply_apply (e s i))
    right_inv := by
      intro q
      funext j
      change f j.1 (e (e.symm (fun i => (f i).symm (fun k => q (i,k)))) j.1) j.2 = _
      have read := congrFun (e.apply_symm_apply (fun i => (f i).symm (fun k => q (i,k)))) j.1
      exact (congrArg (fun u => f j.1 u j.2) read).trans
        (congrFun ((f j.1).apply_symm_apply (fun k => q (j.1,k))) j.2) }

theorem state_read_tube {b : T.ExteriorKey} {τ : RingTags M} (s : T.TagFiber b τ) (i : Fin M) :
    chartRestrict (T.tube i).embed (syndromeBits s.val)=T.localSource b i+T.part s.val i := by
  have anchor : T.anchor s.val=T.anchorOn b := by unfold anchor; rw [s.property.1]
  rw [part,anchor,chartRestrict_add]
  unfold localSource
  rw [add_left_comm,ZModModule.add_self,add_zero]

theorem chamberCoordinates_decode_tube {b : T.ExteriorKey} {τ : RingTags M} (ref : T.TagFiber b τ)
    (q : T.ChamberCoordinates) (i : Fin M) :
    chartRestrict (T.tube i).embed (syndromeBits ((T.chamberCoordinatesEquiv ref).symm q).val) =
      chamberChain (fun k => T.localSource b i (.inl k)+(T.chamberReference ref i).val.val (.inl k))
        (fun k e => (T.localSource b i (.inr ⟨k,e⟩)+(T.chamberReference ref i).val.val (.inr ⟨k,e⟩))+
          (q (i,k)).val e) := by
  rw [T.state_read_tube]
  let e := T.tagFiberEquiv b τ
  let z := (T.chamberCoordinatesEquiv ref).symm q
  let f (i : Fin M) := pinchedTaggedEquiv3 (T.chamberReference ref i)
  have read : e z i = (f i).symm (fun k => q (i,k)) := by
    change e (e.symm (fun ℓ => (f ℓ).symm (fun k => q (ℓ,k)))) i = _
    exact congrFun (e.apply_symm_apply (fun ℓ => (f ℓ).symm (fun k => q (ℓ,k)))) i
  have changePart : T.part z.val i=((f i).symm (fun k => q (i,k))).val.val :=
    congrArg (fun p : T.TaggedCycle i (τ.val i) => p.val.val) read
  rw [changePart]
  exact pinchedTaggedEquiv3_affine_decode (T.chamberReference ref i) (T.localSource b i) (fun k => q (i,k))

theorem chamberCoordinates_decode_cut {b : T.ExteriorKey} {τ : RingTags M} (ref : T.TagFiber b τ)
    (q : T.ChamberCoordinates) (i : Fin M) (k : PinchedIndex L R) :
    syndromeBits ((T.chamberCoordinatesEquiv ref).symm q).val ((T.tube i).embed.edge (.inl k)) =
      syndromeBits ref.val ((T.tube i).embed.edge (.inl k)) := by
  have eq := congrFun (T.chamberCoordinates_decode_tube ref q i) (.inl k)
  have old := congrFun (T.state_read_tube ref i) (.inl k)
  exact eq.trans old.symm

theorem chamberCoordinates_decode_chamber {b : T.ExteriorKey} {τ : RingTags M} (ref : T.TagFiber b τ)
    (q : T.ChamberCoordinates) (j : ChamberIndex L R M) :
    chartRestrict (T.chamberChart j) (syndromeBits ((T.chamberCoordinatesEquiv ref).symm q).val) =
      chartRestrict (T.chamberChart j) (syndromeBits ref.val)+(q j).val := by
  funext e
  have eq := congrFun (T.chamberCoordinates_decode_tube ref q j.1) (.inr ⟨j.2,e⟩)
  have old := congrFun (T.state_read_tube ref j.1) (.inr ⟨j.2,e⟩)
  exact eq.trans (congrArg (· + (q j).val e) old.symm)

def conditionedLaw (w : ℝ) {b : T.ExteriorKey} {τ : RingTags M} (s : T.TagFiber b τ) : ℝ :=
  syndromeMass w s.val / T.tagMass w b τ

def localChamberLaw (w : ℝ) {b : T.ExteriorKey} {τ : RingTags M} (ref : T.TagFiber b τ)
    (j : ChamberIndex L R M) : PinchedLocalCycle3 T.axial j.2 → ℝ :=
  pinchedLocalLaw3 (T.chamberReference ref j.1) (T.localSource b j.1) w j.2

theorem localWeight_gibbs (w : ℝ) (b : T.ExteriorKey) (i : Fin M) (q : T.TubeCycle i) :
    T.localWeight w b i q=gibbsWeight (fun _ => w) (T.localSource b i+q.val) := by
  rw [gibbsWeight_const_pow]
  rfl

theorem tagWeight_gibbs (w : ℝ) (b : T.ExteriorKey) (i : Fin M) (c : Bit) :
    T.tagWeight w b i c=∑ q : PinchedTaggedCycle3 T.axial T.port T.count c,
      gibbsWeight (fun _ => w) (T.localSource b i+q.val.val) := by
  unfold tagWeight
  apply Finset.sum_congr
  · exact Finset.ext fun t => iff_of_true (Finset.mem_univ t) (Finset.mem_univ t)
  · intro q _
    exact T.localWeight_gibbs w b i q.val

theorem conditionedLaw_product (w : ℝ) {b : T.ExteriorKey} {τ : RingTags M}
    (ref s : T.TagFiber b τ) :
    T.conditionedLaw w s =
      productWeight (T.localChamberLaw w ref) (T.chamberCoordinatesEquiv ref s) := by
  unfold conditionedLaw productWeight
  rw [T.conditioned_fiber_product,Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  rw [T.localWeight_gibbs,T.tagWeight_gibbs]
  exact pinchedTaggedLaw3_eq_product (T.chamberReference ref i) (T.localSource b i) w (T.taggedParts s i)

theorem localChamberLaw_sum (w : ℝ) {b : T.ExteriorKey} {τ : RingTags M} (ref : T.TagFiber b τ)
    (j : ChamberIndex L R M) : ∑ q, T.localChamberLaw w ref j q=1 :=
  pinchedLocalLaw3_sum _ _ w _

theorem localChamberLaw_nonneg (w : ℝ) {b : T.ExteriorKey} {τ : RingTags M} (ref : T.TagFiber b τ)
    (j : ChamberIndex L R M) (q : PinchedLocalCycle3 T.axial j.2) : 0≤T.localChamberLaw w ref j q :=
  pinchedLocalLaw3_nonneg _ _ w _ q

end
end PaperA.Relay.ThreeTorus.PinchedStationRing3

-/
-- P1 END PaperA.RelayChamberThreeChamberLaw

-- P1 SOURCE PaperA.RelayChamberThreeChartBits block
/-
module

public import PaperA.RelayChamberThreeSyndromeBits
public import PaperA.RelayChamberSourceChartLaw
public import PaperA.RelayChamberPinchedChart

/-! Extend and restrict bit chains along a native tube chart. The
extension preserves incidence at every image vertex and gives zero
incidence off the vertex image. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.Ising PaperA.Relay.Tube PaperA.Relay.Current

variable {L : ℕ} [NeZero L] {V E : Type*} [Fintype E] {G : Graph V E}

def chartEdges (f : G.Embedding (graph L)) : Finset (Bond L) :=
  Finset.univ.map f.edge

theorem chartEdges_mem (f : G.Embedding (graph L)) (e : Bond L) :
    e ∈ chartEdges f ↔ ∃ b, f.edge b=e := by
  simp [chartEdges]

theorem chartEdges_image (f : G.Embedding (graph L)) (e : E) : f.edge e ∈ chartEdges f :=
  (chartEdges_mem f _).mpr ⟨e,rfl⟩

def chartEdgeEquiv (f : G.Embedding (graph L)) : E ≃ ↥(chartEdges f) :=
  chamberChartRangeEquiv f.edge

theorem chartEdgeEquiv_value (f : G.Embedding (graph L)) (e : E) :
    (chartEdgeEquiv f e).val = f.edge e := rfl

omit [Fintype E] in
def chartRestrict (f : G.Embedding (graph L)) (s : Bits (Bond L)) : Bits E :=
  fun e => s (f.edge e)

def chartExtend (f : G.Embedding (graph L)) : Bits E →ₗ[Bit] Bits (Bond L) where
  toFun s e := if h : e ∈ chartEdges f then s ((chartEdgeEquiv f).symm ⟨e,h⟩) else 0
  map_add' s t := by
    funext e
    change (if h : e ∈ chartEdges f then (s+t) ((chartEdgeEquiv f).symm ⟨e,h⟩) else 0) =
      (if h : e ∈ chartEdges f then s ((chartEdgeEquiv f).symm ⟨e,h⟩) else 0) +
      (if h : e ∈ chartEdges f then t ((chartEdgeEquiv f).symm ⟨e,h⟩) else 0)
    by_cases h : e ∈ chartEdges f <;> simp [h]
  map_smul' c s := by
    funext e
    change (if h : e ∈ chartEdges f then (c • s) ((chartEdgeEquiv f).symm ⟨e,h⟩) else 0) =
      c • (if h : e ∈ chartEdges f then s ((chartEdgeEquiv f).symm ⟨e,h⟩) else 0)
    by_cases h : e ∈ chartEdges f <;> simp [h]

theorem chartExtend_image (f : G.Embedding (graph L)) (s : Bits E) (e : E) :
    chartExtend f s (f.edge e) = s e := by
  change (if h : f.edge e ∈ chartEdges f then s ((chartEdgeEquiv f).symm ⟨f.edge e,h⟩) else 0) = _
  rw [dite_eq_left (chartEdges_image f e)]
  exact congrArg s ((chartEdgeEquiv f).symm_apply_apply e)

theorem chartExtend_off (f : G.Embedding (graph L)) (s : Bits E) {e : Bond L}
    (h : e ∉ chartEdges f) : chartExtend f s e = 0 := by
  change (if h : e ∈ chartEdges f then s ((chartEdgeEquiv f).symm ⟨e,h⟩) else 0) = _
  rw [dite_eq_right h]

theorem chartRestrict_extend (f : G.Embedding (graph L)) (s : Bits E) :
    chartRestrict f (chartExtend f s) = s := funext (chartExtend_image f s)

theorem chartExtend_restrict_image (f : G.Embedding (graph L)) (s : Bits (Bond L)) (e : E) :
    chartExtend f (chartRestrict f s) (f.edge e) = s (f.edge e) :=
  chartExtend_image f _ e

omit [Fintype E] in
theorem chartRestrict_add (f : G.Embedding (graph L)) (s t : Bits (Bond L)) :
    chartRestrict f (s+t)=chartRestrict f s+chartRestrict f t := rfl

omit [Fintype E] in
theorem chartRestrict_sub (f : G.Embedding (graph L)) (s t : Bits (Bond L)) :
    chartRestrict f (s-t)=chartRestrict f s-chartRestrict f t := rfl

theorem chartEmbed_boundary_image (f : G.Embedding (graph L)) (s : Bits E) (v : V) :
    (incident (graph L)).mulVecLin (chartExtend f s) (f.vertex v) = (incident G).mulVecLin s v := by
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct]
  symm
  apply Fintype.sum_of_injective f.edge f.edge.injective
  · intro e outside
    have off : e ∉ chartEdges f := fun yes => outside ((chartEdges_mem f e).mp yes)
    rw [chartExtend_off f s off,mul_zero]
  · intro e
    rw [chartExtend_image f s]
    simp only [incident,f.src_eq,f.dst_eq,f.vertex.injective.eq_iff]

theorem chartEmbed_boundary_off (f : G.Embedding (graph L)) (s : Bits E) {v : Vertex L}
    (outside : v ∉ Set.range f.vertex) :
    (incident (graph L)).mulVecLin (chartExtend f s) v=0 := by
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct]
  apply Finset.sum_eq_zero
  intro e _
  by_cases on : e ∈ chartEdges f
  · obtain ⟨b,rfl⟩ := (chartEdges_mem f e).mp on
    have miss (u : V) : v ≠ f.vertex u := fun h => outside ⟨u,h.symm⟩
    simp [incident,f.src_eq,f.dst_eq,miss]
  · rw [chartExtend_off f s on,mul_zero]

theorem chartEmbed_even (f : G.Embedding (graph L)) (s : Bits E) (closed : even G s) :
    even (graph L) (chartExtend f s) := by
  funext v
  by_cases on : v ∈ Set.range f.vertex
  · obtain ⟨u,rfl⟩ := on
    rw [chartEmbed_boundary_image,closed]
    rfl
  · exact chartEmbed_boundary_off f s on

theorem chartRestrict_of_restrict (f : G.Embedding (graph L)) (ω : Finset (Bond L)) :
    (f.restrict ω).map (chartEdgeEquiv f).toEmbedding = chamberBlockRestrict (chartEdges f) ω := by
  ext e
  obtain ⟨b,rfl⟩ := (chartEdgeEquiv f).surjective e
  simp only [Finset.mem_map,Equiv.toEmbedding_apply,(chartEdgeEquiv f).injective.eq_iff,exists_eq_right,
    chamberBlockRestrict_mem,chartEdgeEquiv_value,Graph.Embedding.mem_restrict]

theorem chartRestrict_affineSupport (f : G.Embedding (graph L)) (s : Bits (Bond L)) :
    affineSyndromeSupport (chartRestrict f s) = f.restrict (edgeSupport s) := by
  ext e
  rw [Graph.Embedding.mem_restrict,mem_edgeSupport]
  change e ∈ (Finset.univ : Finset E).filter (fun b => s (f.edge b) ≠ 0) ↔ _
  exact ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ e,h⟩⟩

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreeChartBits

-- P1 SOURCE PaperA.RelayChamberThreeChunkFaces block
/-
module

public import PaperA.RelayChamberThreeChunkMask
public import PaperA.RelayChamberThreeWalkRecords
public import PaperA.RelayChamberThreePaths

/-! Serialize the even mask of one closed piece by the native
three-dimensional chamber fill, retaining the local record bound. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.Ising PaperA.Ising.StaticWinding
open PaperA.Relay.Tube PaperA.Relay.Current

variable {L R : ℕ} [NeZero L]

def pairCylinderProduct (d : Axis) (B : Axis → Arc L) : Axis → Option (Arc L) :=
  fun i => if i=d then none else some (B i)

theorem pairCylinderProduct_periodic (d : Axis) (B : Axis → Arc L) :
    ∀ i, pairCylinderProduct d B i = none → i=d := by
  intro i h
  by_contra off
  simp [pairCylinderProduct,off] at h

private theorem insideProduct_of_box {n : ℕ} (box : Fin n → Arc L) (P : Fin n → Option (Arc L))
    (agree : ∀ i A, P i = some A → box i = A) (z : Word L n) (inside : insideWord box z) :
    insideProduct P z := by
  induction n with
  | zero => trivial
  | succ n ih =>
    obtain ⟨a,z⟩ := z
    refine ⟨?_,ih (Fin.tail box) (Fin.tail P) (fun i A eq => agree i.succ A eq) z inside.2⟩
    change insideAxis (P 0) a
    cases eq : P 0 with
    | none => trivial
    | some A => simpa only [insideAxis,← agree 0 A eq] using inside.1

def bridgePieceBound (L R : ℕ) : ℕ := 9*(10*R+1)*L^3

def bridgeContainerBound (R : ℕ) : ℕ := 6*(10*R+1)+8

structure CylinderChunkFaces (d : Axis) (B : Axis → Arc L) (R : ℕ) (target : Bits (Bond L)) where
  word : List (Plaquette L)
  bits : edgeBits (plaquetteTrace word).support = target
  length_le : word.length ≤ bridgePieceBound L R
  confined : ∀ p ∈ word, insideProduct (pairCylinderProduct d B) (plaquetteWord p)
  records : ∀ t, ConnectedBoxCover (bridgeContainerBound R) 3
    ((plaquetteTrace (word.take t)).support \ edgeSupport target)

theorem CylinderChunkMask.faces_exists {d : Axis} {B : Axis → Arc L} {target : Bits (Bond L)}
    (chunk : CylinderChunkMask d B R target) : Nonempty (CylinderChunkFaces d B R target) := by
  let word := chamberPlaquetteWord chunk.box chunk.bonds chunk.closed
  have mask : edgeSupport target = chunk.bonds :=
    (congrArg (fun s : Bits (Bond L) => edgeSupport s) chunk.bits).symm.trans (edgeSupport_edgeBits _)
  have span := chamberPlaquetteWord_length_le chunk.box _ chunk.closed chunk.inside (10*R+1) chunk.bounded
  have count : chunk.bonds.card ≤ 3*L^3 := by
    have size : Fintype.card (Bond L) = 3*L^3 := by simp [Bond,Vertex,Axis]
    exact (Finset.card_le_univ _).trans_eq size
  refine ⟨⟨word,?_,?_,?_,?_⟩⟩
  · rw [show plaquetteTrace word = bondMask chunk.bonds from
      chamberPlaquetteWord_fills chunk.box _ chunk.closed chunk.inside,bondMask_support]
    exact chunk.bits
  · exact span.trans ((Nat.mul_le_mul_left (3*(10*R+1)) count).trans_eq (by unfold bridgePieceBound; ring))
  · intro p mem
    apply insideProduct_of_box chunk.box _ _ (plaquetteWord p)
      (chamberPlaquetteWord_inside chunk.box _ chunk.closed chunk.inside p mem)
    intro i A eq
    by_cases axis : i=d
    · simp [pairCylinderProduct,axis] at eq
    · have value : B i=A := Option.some.inj (by simpa only [pairCylinderProduct,axis,ite_false] using eq)
      exact (chunk.transverse i axis).trans value
  · intro t
    rw [mask]
    exact chamberPlaquetteWord_prefix_connected_cover chunk.box _ chunk.closed chunk.inside (10*R+1) chunk.bounded t

def cylinderChunkFaces {d : Axis} {B : Axis → Arc L} {occupied : Finset (Bond L)}
    (C : CylinderPinchedReference d B R occupied) (x y : CylinderIntegerPoint d B)
    {raw : List (DirectedBond L)} (walk : IntegerDirectedWalk L x.val y.val raw)
    (short : raw.length ≤ R) (inPair : ∀ e ∈ raw.map Prod.fst, e ∈ pairCylinderBonds d B) :
    CylinderChunkFaces d B R (C.chunkBits x y raw) :=
  Classical.choice ((cylinderChunkMask_exists C x y walk short inPair).some.faces_exists)

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreeChunkFaces

-- P1 SOURCE PaperA.RelayChamberThreeChunkMask block
/-
module

public import PaperA.RelayChamberThreeIntegerWalk
public import PaperA.RelayChamberThreeSliceAttachment
public import PaperA.RelayChamberThreeReferenceProfile
public import PaperA.RelayChamberExpandedArc

/-! A short integer-walk piece, the two fixed attachments and the
occupied reference segment close to an even native mask in a short box. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical Fin.IntCast Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.Ising PaperA.Ising.StaticWinding
open PaperA.Relay.Current PaperA.Relay.Tube

variable {L R : ℕ} [NeZero L]

abbrev CylinderIntegerPoint (d : Axis) (B : Axis → Arc L) :=
  {z : IntegerVertex // projectInteger L z ∈ pairCylinder d B}

structure CylinderPinchedReference (d : Axis) (B : Axis → Arc L) (R : ℕ) (occupied : Finset (Bond L)) where
  large : 5 ≤ L
  room : 10*R+2 < L
  transverse : ∀ i ≠ d, (B i).width ≤ 10*R+1
  port : BoxVertex R
  count : 0 < pinchedChamberCount L R
  support : Finset (PinchedBond3 (L:=L) (R:=R) d)
  witness : pinchedWitness3 d port support
  chartInside : ∀ z : PinchedVertex3 (L:=L) (R:=R) d, pinchedVertex3 d (by omega) z ∈ pairCylinder d B
  supportsOpen : support.map (pinchedEmbedding3 d (by omega) port).edge ⊆ occupied

variable {d : Axis} {B : Axis → Arc L} {occupied : Finset (Bond L)}

theorem CylinderPinchedReference.shortRoom (C : CylinderPinchedReference d B R occupied) : 2*R+1<L := by
  have := C.room
  omega

theorem CylinderPinchedReference.refRoom (C : CylinderPinchedReference d B R occupied) : 8*R+2<L := by
  have := C.room
  omega

def CylinderPinchedReference.anchor (C : CylinderPinchedReference d B R occupied) (k : Fin L) : Vertex L :=
  (pinchedAnchor3 d C.shortRoom C.port C.count C.witness k).point

theorem CylinderPinchedReference.anchor_level (C : CylinderPinchedReference d B R occupied) (k : Fin L) :
    C.anchor k d = k := (pinchedAnchor3 d C.shortRoom C.port C.count C.witness k).level

private theorem bondWalk_end_mem {u v : Vertex L} {word : List (Bond L)} (p : BondWalk (graph L) u v word)
    (S : Set (Vertex L)) (start : u ∈ S)
    (all : ∀ b ∈ word, (graph L).src b ∈ S ∧ (graph L).dst b ∈ S) : v ∈ S := by
  induction p with
  | nil u => exact start
  | cons ends _ ih =>
    have here := all _ List.mem_cons_self
    have later (e) (he : e ∈ _) : (graph L).src e ∈ S ∧ (graph L).dst e ∈ S :=
      all e (List.mem_cons_of_mem _ he)
    rcases ends with ⟨_,target⟩ | ⟨source,_⟩
    · exact ih (target ▸ here.2) later
    · exact ih (source ▸ here.1) later

theorem CylinderPinchedReference.anchor_inside (C : CylinderPinchedReference d B R occupied) (k : Fin L) :
    C.anchor k ∈ pairCylinder d B := by
  let j := pinchedAxialIndex (R:=R) C.count k
  let a := pinchedAnchor3 d C.shortRoom C.port C.count C.witness k
  apply bondWalk_end_mem a.frontWalk _ (C.chartInside _) 
  intro e he
  have full : e ∈ pinchedReferenceBlock3 d C.shortRoom C.port C.witness j := by
    rw [a.split]
    exact List.mem_append.mpr (.inl he)
  obtain ⟨b,_,rfl⟩ := pinchedReferenceBlock3_origin d C.shortRoom C.port C.witness j e full
  let f := pinchedEmbedding3 d C.shortRoom C.port
  change (graph L).src (f.edge (.inr ⟨j,b⟩)) ∈ _ ∧ (graph L).dst (f.edge (.inr ⟨j,b⟩)) ∈ _
  rw [f.src_eq,f.dst_eq]
  exact ⟨C.chartInside _,C.chartInside _⟩

def CylinderPinchedReference.attachment (C : CylinderPinchedReference d B R occupied)
    (x : CylinderIntegerPoint d B) :
    CylinderAttachment3 d B (projectInteger L x.val) (C.anchor (projectInteger L x.val d)) :=
  cylinderAttachment3 C.large d B x.property (C.anchor_inside _) (C.anchor_level _).symm

def CylinderPinchedReference.profile (C : CylinderPinchedReference d B R occupied) (x : CylinderIntegerPoint d B) :
    Bits (Bond L) :=
  pinchedReferenceProfile3 d C.shortRoom C.port C.count C.witness (x.val d)

theorem CylinderPinchedReference.profile_off (C : CylinderPinchedReference d B R occupied)
    (x : CylinderIntegerPoint d B) (e : Bond L) (off : e ∉ occupied) : C.profile x e = 0 :=
  pinchedReferenceProfile3_off_support d C.shortRoom C.port C.count C.witness _ e (fun he => off (C.supportsOpen he))

def CylinderPinchedReference.chunkBits (C : CylinderPinchedReference d B R occupied)
    (x y : CylinderIntegerPoint d B) (raw : List (DirectedBond L)) : Bits (Bond L) :=
  walkBits (raw.map Prod.fst) + walkBits (C.attachment x).word + walkBits (C.attachment y).word +
    (C.profile x + C.profile y)

private theorem fourWalkMask_even {u v a b : Vertex L} {raw left right rail : List (Bond L)}
    (p : BondWalk (graph L) u v raw) (start : BondWalk (graph L) u a left)
    (finish : BondWalk (graph L) v b right) (ref : BondWalk (graph L) a b rail) :
    even (graph L) (walkBits raw+walkBits left+walkBits right+walkBits rail) := by
  have closed := p.append (finish.append (ref.reverse.append start.reverse))
  have same : walkBits (raw++(right++(rail.reverse++left.reverse))) =
      walkBits raw+walkBits left+walkBits right+walkBits rail := by
    rw [walkBits_append,walkBits_append,walkBits_append,walkBits_reverse,walkBits_reverse]
    abel
  rw [even,← same,closed.boundary,twoSource,ZModModule.add_self]

private theorem fourWalkMask_in_box (A : Axis → Arc L)
    (gap : ∀ i, (A i).width+1<L) (raw left right rail : List (Bond L))
    (fit : ∀ w ∈ [raw,left,right,rail], ∀ e ∈ w,
      (∀ i, (A i).contains ((graph L).src e i)) ∧ (∀ i, (A i).contains ((graph L).dst e i)))
    (e : Bond L) (he : e ∈ edgeSupport (walkBits raw+walkBits left+walkBits right+walkBits rail)) :
    insideWord A (bondWord e) := by
  have hit : ∃ w ∈ [raw,left,right,rail], e ∈ w := by
    by_contra absent
    have off (w : List (Bond L)) (hw : w ∈ [raw,left,right,rail]) : walkBits w e=0 :=
      walkBits_eq_zero_of_notMem (fun on => absent ⟨w,hw,on⟩)
    have nonzero := (Finset.mem_filter.mp he).2
    apply nonzero
    rw [Pi.add_apply,Pi.add_apply,Pi.add_apply,off raw (by simp),off left (by simp),
      off right (by simp),off rail (by simp)]
    rfl
  obtain ⟨w,hw,mem⟩ := hit
  exact inside_bondWord_of_endpoints A gap e (fit w hw e mem).1 (fit w hw e mem).2

structure CylinderChunkMask (d : Axis) (B : Axis → Arc L) (R : ℕ) (target : Bits (Bond L)) where
  box : Axis → Arc L
  bounded : ∀ i, (box i).width ≤ 10*R+1
  transverse : ∀ i ≠ d, box i = B i
  bonds : Finset (Bond L)
  bits : edgeBits bonds = target
  closed : even (graph L) (edgeBits bonds)
  inside : ∀ e ∈ bonds, insideWord box (bondWord e)

private theorem cylinderChunkMask_forward (C : CylinderPinchedReference d B R occupied)
    (x y : CylinderIntegerPoint d B) {raw : List (DirectedBond L)} (walk : IntegerDirectedWalk L x.val y.val raw)
    (short : raw.length ≤ R) (inPair : ∀ e ∈ raw.map Prod.fst, e ∈ pairCylinderBonds d B)
    (s : ℕ) (shortS : s ≤ R) (rise : y.val d=x.val d+(s:ℤ)) :
    Nonempty (CylinderChunkMask d B R (C.chunkBits x y raw)) := by
  let k := chamberIntegerResidue L (x.val d)
  let k' := chamberIntegerResidue L (y.val d)
  let j := pinchedAxialIndex (R:=R) C.count k
  let A := pinchedWindowArc3 d C.refRoom j
  have cap : A.width ≤ 8*R+1 := pinchedWindowArc3_width d C.refRoom j
  have room := C.room
  have expandedRoom : A.width+2*R<L := by omega
  let outer := chamberExpandedArc A R expandedRoom
  let box : Axis → Arc L := fun i => if i=d then outer else B i
  have bounds (i : Axis) : (box i).width ≤ 10*R+1 := by
    by_cases axis : i=d
    · rw [show box i=outer from ite_eq_left axis]
      change A.width+2*R ≤ _
      omega
    · simpa only [box,axis,ite_false] using C.transverse i axis
  have boxGap (i : Axis) : (box i).width+1<L := by have := bounds i; omega
  have atStart : A.contains k := pinchedWindowArc3_level d C.refRoom C.count k
  have atEnd : outer.contains k' := chamberExpandedArc_contains_integer A R expandedRoom atStart
    (by change x.val d-(R:ℤ) ≤ y.val d ∧ y.val d ≤ x.val d+(R:ℤ); rw [rise]; omega)
  have atBegin : outer.contains k := chamberExpandedArc_contains_move A R expandedRoom atStart 0 (Nat.zero_le _)
    (.inl (by simp))
  have slot : k' = ((k.val+s : ℕ) : Fin L) := by
    change chamberIntegerResidue L (y.val d) = _
    rw [rise]
    exact chamberFin_intCast_addNat (x.val d) s
  let ref := pinchedReferenceWindowWord3 d C.shortRoom C.port C.count C.witness k k'
  have info := pinchedReference_between_anchors3 d C.refRoom C.port C.count C.witness k s shortS
  have facts : BondWalk (graph L) (C.anchor k) (C.anchor k') ref ∧
      ∀ e ∈ ref, e ∈ C.support.map (pinchedEmbedding3 d C.shortRoom C.port).edge ∧
        A.contains ((graph L).src e d) ∧ A.contains ((graph L).dst e d) := by
    dsimp only [ref]
    rw [slot]
    exact info
  have compare : C.profile x + C.profile y = walkBits ref := by
    change pinchedReferenceProfile3 d C.shortRoom C.port C.count C.witness (x.val d) +
      pinchedReferenceProfile3 d C.shortRoom C.port C.count C.witness (y.val d) = _
    have shifted := pinchedReferenceProfile3_near d C.refRoom C.port C.count C.witness (x.val d) s shortS
    rwa [← rise] at shifted
  have localPoint {v : Vertex L} (hv : v ∈ pairCylinder d B) (axial : outer.contains (v d)) :
      ∀ i, (box i).contains (v i) := by
    intro i
    by_cases eq : i=d
    · subst i; simpa only [box,ite_true] using axial
    · simpa only [box,eq,ite_false] using hv i eq
  have localEdge (e : Bond L) (mem : e ∈ pairCylinderBonds d B)
      (left : outer.contains ((graph L).src e d)) (right : outer.contains ((graph L).dst e d)) :
      (∀ i, (box i).contains ((graph L).src e i)) ∧ (∀ i, (box i).contains ((graph L).dst e i)) :=
    ⟨localPoint (mem_pairCylinderBonds.mp mem).1 left,localPoint (mem_pairCylinderBonds.mp mem).2 right⟩
  have fit (word : List (Bond L))
      (mem : word ∈ [raw.map Prod.fst,(C.attachment x).word,(C.attachment y).word,ref])
      (e : Bond L) (used : e ∈ word) :
      (∀ i, (box i).contains ((graph L).src e i)) ∧ (∀ i, (box i).contains ((graph L).dst e i)) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp used
      obtain ⟨u,v,hs,ht,near⟩ := walk.endpoints_near_start b hb
      have integerBound : (raw.length : ℤ) ≤ (R:ℤ) := by exact_mod_cast short
      have left : outer.contains (projectInteger L u d) := chamberExpandedArc_contains_integer A R expandedRoom atStart
        (by change x.val d-(R:ℤ) ≤ u d ∧ u d ≤ x.val d+(R:ℤ); have t := (near d).1; omega)
      have right : outer.contains (projectInteger L v d) := chamberExpandedArc_contains_integer A R expandedRoom atStart
        (by change x.val d-(R:ℤ) ≤ v d ∧ v d ≤ x.val d+(R:ℤ); have t := (near d).2; omega)
      rw [hs] at left
      rw [ht] at right
      apply localEdge _ (inPair _ used)
      · obtain ⟨e,forward⟩ := b
        cases forward
        · exact right
        · exact left
      · obtain ⟨e,forward⟩ := b
        cases forward
        · exact left
        · exact right
    · obtain ⟨a,b⟩ := (C.attachment x).flat e used
      exact localEdge e ((C.attachment x).inside e used) (a.symm ▸ atBegin) (b.symm ▸ atBegin)
    · obtain ⟨a,b⟩ := (C.attachment y).flat e used
      exact localEdge e ((C.attachment y).inside e used) (a.symm ▸ atEnd) (b.symm ▸ atEnd)
    · obtain ⟨opened,a,b⟩ := facts.2 e used
      obtain ⟨source,hSource,rfl⟩ := Finset.mem_map.mp opened
      let f := pinchedEmbedding3 d C.shortRoom C.port
      have edgeIn : f.edge source ∈ pairCylinderBonds d B := by
        apply mem_pairCylinderBonds.mpr
        rw [f.src_eq,f.dst_eq]
        exact ⟨C.chartInside _,C.chartInside _⟩
      exact localEdge _ edgeIn
        (chamberExpandedArc_contains_move A R expandedRoom a 0 (Nat.zero_le _) (.inl (by simp)))
        (chamberExpandedArc_contains_move A R expandedRoom b 0 (Nat.zero_le _) (.inl (by simp)))
  let M := edgeSupport (walkBits (raw.map Prod.fst)+walkBits (C.attachment x).word+
    walkBits (C.attachment y).word+walkBits ref)
  have bits : edgeBits M = C.chunkBits x y raw := by
    rw [edgeBits_edgeSupport,CylinderPinchedReference.chunkBits,compare]
  have closed : even (graph L) (edgeBits M) := by
    rw [edgeBits_edgeSupport]
    exact fourWalkMask_even (directedWalk_bondWalk walk.to_directed) (C.attachment x).walk
      (C.attachment y).walk facts.1
  exact ⟨⟨box,bounds,fun i hi => ite_eq_right hi,M,bits,closed,
    fourWalkMask_in_box box boxGap _ _ _ _ fit⟩⟩

theorem cylinderChunkMask_exists (C : CylinderPinchedReference d B R occupied)
    (x y : CylinderIntegerPoint d B) {raw : List (DirectedBond L)} (walk : IntegerDirectedWalk L x.val y.val raw)
    (short : raw.length ≤ R) (inPair : ∀ e ∈ raw.map Prod.fst, e ∈ pairCylinderBonds d B) :
    Nonempty (CylinderChunkMask d B R (C.chunkBits x y raw)) := by
  have dist := walk.coordinate_distance_le d
  by_cases order : x.val d ≤ y.val d
  · let s := (y.val d-x.val d).toNat
    have exactS : (s:ℤ) = y.val d-x.val d := Int.toNat_of_nonneg (sub_nonneg.mpr order)
    exact cylinderChunkMask_forward C x y walk short inPair s (by omega) (by omega)
  · let s := (x.val d-y.val d).toNat
    have exactS : (s:ℤ) = x.val d-y.val d := Int.toNat_of_nonneg (by omega)
    have reverseLen : (raw.reverse.map oppositeBond).length ≤ R := by simpa only [List.length_map,List.length_reverse] using short
    have reverseIn (e) (he : e ∈ (raw.reverse.map oppositeBond).map Prod.fst) : e ∈ pairCylinderBonds d B := by
      rw [reverseDirectedWord_labels,List.mem_reverse] at he
      exact inPair e he
    have got := cylinderChunkMask_forward C y x walk.reverse reverseLen reverseIn s (by omega) (by omega)
    have same : C.chunkBits y x (raw.reverse.map oppositeBond) = C.chunkBits x y raw := by
      rw [CylinderPinchedReference.chunkBits,CylinderPinchedReference.chunkBits,reverseDirectedWord_labels,walkBits_reverse]
      abel
    rwa [same] at got

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreeChunkMask

-- P1 SOURCE PaperA.RelayChamberThreeControlledStripRing block
/-
module

public import PaperA.RelayChamberThreeStripHomology
public import PaperA.RelayChamberThreeBridgeEnergy

/-! Local bridge-to-strip comparisons telescope along the ordered
station ring. The geometric comparison at each station is explicit. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.Ising

variable {L : ℕ} [NeZero L]

/-- End corrections use the same section at repeated ring endpoints.
Each local difference lives and closes in the corresponding pair cylinder. -/
inductive ControlledStripScan (normal : Axis) (height : Fin L) :
    Fin L → TwoChain L → TwoChain L → List ℕ → List (Plaquette L) → Prop
  | nil (start : Fin L) (gauge : TwoChain L) : ControlledStripScan normal height start gauge gauge [] []
  | cons {start : Fin L} {left mid right : TwoChain L} {gaps : List ℕ}
      {word rest : List (Plaquette L)} (gap : ℕ) (B : Axis → Arc L) :
      left.val+plaquetteWordChain word+mid.val+straightStrip3 normal height start gap ∈
        productChains (pairCylinderProduct (firstTangent normal) B) 2 →
      d 3 (left.val+plaquetteWordChain word+mid.val+straightStrip3 normal height start gap) = 0 →
      ControlledStripScan normal height (start+(gap:Fin L)) mid right gaps rest →
      ControlledStripScan normal height start left right (gap::gaps) (word++rest)

private theorem plaquetteWordChain_append (a b : List (Plaquette L)) :
    plaquetteWordChain (a++b) = plaquetteWordChain a+plaquetteWordChain b := by
  rw [plaquetteWordChain,List.map_append,PaperA.Relay.Tube.chamberCellSum_append]
  rfl

theorem ControlledStripScan.fills_difference {normal : Axis} {height start : Fin L}
    {left right : TwoChain L} {gaps : List ℕ} {word : List (Plaquette L)}
    (scan : ControlledStripScan normal height start left right gaps word) :
    ∃ G ∈ grade (L:=L) (n:=3) 3,
      d 3 G = left.val+plaquetteWordChain word+right.val+straightStripRing3 normal height start gaps := by
  induction scan with
  | nil start gauge =>
    refine ⟨0,Submodule.zero_mem _,?_⟩
    change d 3 0 = gauge.val+0+gauge.val+0
    simp only [map_zero,add_zero,ZModModule.add_self]
  | @cons start left mid right gaps head rest gap B inPair closed tail ih =>
    obtain ⟨G,gradeG,boundaryG⟩ := cylinder_closed_faces_bound (pairCylinderProduct (firstTangent normal) B)
      (firstTangent normal) (pairCylinderProduct_periodic (firstTangent normal) B) inPair closed
    obtain ⟨H,gradeH,boundaryH⟩ := ih
    refine ⟨G+H,Submodule.add_mem _ (fun z hz => (gradeG hz).2) gradeH,?_⟩
    rw [map_add,boundaryG,boundaryH,plaquetteWordChain_append,straightStripRing3]
    calc
      _ = left.val+(plaquetteWordChain head+plaquetteWordChain rest)+right.val+
          (straightStrip3 normal height start gap+straightStripRing3 normal height (start+(gap:Fin L)) gaps)+
          (mid.val+mid.val) := by abel
      _ = _ := by simp only [ZModModule.add_self,add_zero]

theorem ControlledStripScan.closed_difference {normal : Axis} {height start : Fin L}
    {gauge : TwoChain L} {gaps : List ℕ} {word : List (Plaquette L)}
    (scan : ControlledStripScan normal height start gauge gauge gaps word) :
    ∃ G ∈ grade (L:=L) (n:=3) 3,
      d 3 G = plaquetteWordChain word+straightStripRing3 normal height start gaps := by
  obtain ⟨G,gradeG,eq⟩ := scan.fills_difference
  refine ⟨G,gradeG,?_⟩
  rw [eq]
  calc
    _ = plaquetteWordChain word+straightStripRing3 normal height start gaps+(gauge.val+gauge.val) := by abel
    _ = _ := by simp only [ZModModule.add_self,add_zero]

theorem ControlledStripScan.sign_eq_coordinateSheet {normal : Axis} {height start : Fin L}
    {gauge : TwoChain L} {gaps : List ℕ} {word : List (Plaquette L)}
    (scan : ControlledStripScan normal height start gauge gauge gaps word) (period : gaps.sum=L)
    (base : FillingSection L) (χ : SecondHomology L →ₗ[Bit] Bit) (s : Syndrome L) :
    scanSign base χ s word = spinSign (χ (coordinateSheetClass L normal)) := by
  obtain ⟨G,gradeG,eq⟩ := scan.closed_difference
  have refClosed := straightStripRing3_closed normal height start gaps period
  have nativeClosed : d 3 (plaquetteWordChain word) = 0 := by
    have dG : d 3 (d 3 G) = 0 := LinearMap.congr_fun (d_squared 3) G
    rwa [eq,map_add,refClosed,add_zero] at dG
  have returns : runPlaquettes s word=s := by
    have trace : plaquetteTrace word=0 := by
      apply bondChain_injective (L:=L)
      rw [← plaquetteWordChain_boundary,nativeClosed,map_zero]
    apply Subtype.ext
    rw [runPlaquettes_val,trace,add_zero]
  let reference : twoCycles L := ⟨straightStripRing3 normal height start gaps,
    by rw [straightStripRing3_eq]; exact straightStrip3_grade _ _ _ _,refClosed⟩
  let native : twoCycles L := ⟨plaquetteWordChain word,plaquetteWordChain_grade word,nativeClosed⟩
  have zero : (twoBoundaries L).mkQ (native+reference) = 0 := by
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    change ∃ v : grade (L:=L) (n:=3) 3, d 3 v.val = plaquetteWordChain word+straightStripRing3 normal height start gaps
    exact ⟨⟨G,gradeG⟩,eq⟩
  have sameClass : (twoBoundaries L).mkQ native = (twoBoundaries L).mkQ reference := by
    rwa [map_add,add_eq_zero_iff_eq_neg,ZModModule.neg_eq_self] at zero
  calc
    _ = spinSign (χ ((twoBoundaries L).mkQ native)) := scanSign_closed_eq_character base χ s word returns
    _ = spinSign (χ ((twoBoundaries L).mkQ reference)) := by rw [sameClass]
    _ = _ := by rw [show (twoBoundaries L).mkQ reference = coordinateSheetClass L normal from
      straightStripRing3_class normal height start gaps period]

theorem ControlledStripScan.sign_negative {normal : Axis} {height start : Fin L}
    {gauge : TwoChain L} {gaps : List ℕ} {word : List (Plaquette L)}
    (scan : ControlledStripScan normal height start gauge gauge gaps word) (period : gaps.sum=L)
    (base : FillingSection L) (χ : SecondHomology L →ₗ[Bit] Bit) (s : Syndrome L)
    (detected : spinSign (χ (coordinateSheetClass L normal)) = -1) :
    scanSign base χ s word = -1 :=
  (scan.sign_eq_coordinateSheet period base χ s).trans detected

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreeControlledStripRing

-- P1 SOURCE PaperA.RelayChamberThreeCoordinateStrips block
/-
module

public import PaperA.RelayChamberThreeBridgeSign
public import PaperA.RelayChamberThreeGauge

/-! Straight strips in the native coordinate plane have the two
axial circles as their boundary, including across the periodic seam. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical BigOperators Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid Tile PaperA.FK PaperA.Ising

variable {L : ℕ} [NeZero L]

theorem tangents_distinct (normal : Axis) : firstTangent normal ≠ secondTangent normal := by
  fin_cases normal <;> decide

def sheetPoint3 (normal : Axis) (height x y : Fin L) : Vertex L :=
  fun i => if i=firstTangent normal then x else if i=secondTangent normal then y else height

private theorem sheetPoint3_shift_first (normal : Axis) (height x y : Fin L) :
    shift (sheetPoint3 normal height x y) (firstTangent normal) = sheetPoint3 normal height (x+1) y := by
  funext i
  by_cases same : i=firstTangent normal <;> simp [shift,sheetPoint3,same]

private theorem sheetPoint3_shift_second (normal : Axis) (height x y : Fin L) :
    shift (sheetPoint3 normal height x y) (secondTangent normal) = sheetPoint3 normal height x (y+1) := by
  funext i
  by_cases same : i=secondTangent normal
  · subst i
    simp [shift,sheetPoint3,(tangents_distinct normal).symm]
  · simp [shift,sheetPoint3,same]

def straightAxialCircle3 (normal : Axis) (height y : Fin L) : Chain (Word L 3) :=
  ∑ x : Fin L, atom (bondWord (firstTangent normal,sheetPoint3 normal height x y))

def straightRow3 (normal : Axis) (height y : Fin L) : Chain (Word L 3) :=
  ∑ x : Fin L, atom (plaquetteWord (normal,sheetPoint3 normal height x y))

def straightStrip3 (normal : Axis) (height start : Fin L) (width : ℕ) : Chain (Word L 3) :=
  ∑ k ∈ Finset.range width, straightRow3 normal height (start+(k : Fin L))

theorem straightRow3_boundary (normal : Axis) (height y : Fin L) :
    d 3 (straightRow3 normal height y) = straightAxialCircle3 normal height y+straightAxialCircle3 normal height (y+1) := by
  let along (x : Fin L) := atom (bondWord (firstTangent normal,sheetPoint3 normal height x y))
  let next (x : Fin L) := atom (bondWord (firstTangent normal,sheetPoint3 normal height x (y+1)))
  let across (x : Fin L) := atom (bondWord (secondTangent normal,sheetPoint3 normal height x y))
  have one (x : Fin L) :
      d 3 (atom (plaquetteWord (normal,sheetPoint3 normal height x y))) =
        along x+next x+across x+across (x+1) := by
    rw [plaquetteWord_boundary]
    change _ = along x+next x+across x+across (x+1)
    simp only [sheetPoint3_shift_first,sheetPoint3_shift_second,along,next,across]
  have shiftSum : ∑ x : Fin L, across (x+1) = ∑ x : Fin L, across x :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin L)) across
  rw [straightRow3,map_sum]
  simp only [one,Finset.sum_add_distrib,shiftSum]
  change ((∑ x, along x)+(∑ x, next x)+(∑ x, across x)+(∑ x, across x)) = _
  calc
    _ = ((∑ x, along x)+(∑ x, next x))+((∑ x, across x)+(∑ x, across x)) := by abel
    _ = _ := by rw [ZModModule.add_self,add_zero]; rfl

theorem straightStrip3_boundary (normal : Axis) (height start : Fin L) (width : ℕ) :
    d 3 (straightStrip3 normal height start width) =
      straightAxialCircle3 normal height start+straightAxialCircle3 normal height (start+(width : Fin L)) := by
  induction width with
  | zero =>
    simp [straightStrip3,ZModModule.add_self]
  | succ k ih =>
    rw [straightStrip3,Finset.sum_range_succ,map_add,← straightStrip3,ih,straightRow3_boundary]
    rw [show (start+((k+1 : ℕ) : Fin L)) = (start+(k:Fin L))+1 by
      rw [Nat.cast_add,Nat.cast_one,add_assoc]]
    calc
      _ = straightAxialCircle3 normal height start+
          (straightAxialCircle3 normal height (start+(k:Fin L))+straightAxialCircle3 normal height (start+(k:Fin L)))+
          straightAxialCircle3 normal height ((start+(k:Fin L))+1) := by abel
      _ = _ := by simp only [ZModModule.add_self,add_zero]

theorem straightStrip3_append (normal : Axis) (height start : Fin L) (a b : ℕ) :
    straightStrip3 normal height start (a+b) =
      straightStrip3 normal height start a + straightStrip3 normal height (start+(a:Fin L)) b := by
  rw [straightStrip3,straightStrip3,straightStrip3,Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  rw [Nat.cast_add]
  abel

def straightStripRing3 (normal : Axis) (height start : Fin L) : List ℕ → Chain (Word L 3)
  | [] => 0
  | gap::rest => straightStrip3 normal height start gap +
      straightStripRing3 normal height (start+(gap:Fin L)) rest

theorem straightStripRing3_eq (normal : Axis) (height start : Fin L) (gaps : List ℕ) :
    straightStripRing3 normal height start gaps = straightStrip3 normal height start gaps.sum := by
  induction gaps generalizing start with
  | nil => simp [straightStripRing3,straightStrip3]
  | cons g gaps ih =>
    rw [straightStripRing3,ih,List.sum_cons,straightStrip3_append]

theorem straightStripRing3_closed (normal : Axis) (height start : Fin L) (gaps : List ℕ)
    (period : gaps.sum=L) : d 3 (straightStripRing3 normal height start gaps) = 0 := by
  rw [straightStripRing3_eq,straightStrip3_boundary,period]
  have wrap : (L : Fin L) = 0 := by apply Fin.ext; simp [Fin.val_natCast]
  rw [wrap,add_zero,ZModModule.add_self]

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreeCoordinateStrips

-- P1 SOURCE PaperA.RelayChamberThreeCriticalExistence block
/-
module

public import PaperA.RelayChamberThreeCriticalMass
public import PaperA.OrderedCriticalPlanarArm
public import PaperA.RelayDeletionAssociation

/-! A planar section of every genuine 3D cube gives a uniformly
positive boundary arm at high activity. A strict small-activity
cube cut gives a positive lower bound on the plus threshold. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section

open scoped BigOperators Classical NNReal
open PaperA.FK PaperA.Ising PaperA.Ising.Xi PaperA.Ising.StaticWinding PaperA.FiniteBadEvents
open PaperA.Relay.Tube PaperA.Relay.Marked

section MarkedBonds

variable {V E S : Type*} [Fintype V] [Fintype E]

private theorem marked_closed_mass_le (G : Graph V E) {x : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (D : Finset E) :
    graphEvent G (bondFromActivity fun _ => x) (fun ω => ∀ e ∈ D, e ∉ ω) ≤ (1-x)^D.card := by
  let H := Finset.univ \ D
  have event : (fun ω : Finset E => ∀ e ∈ D, e ∉ ω) = (fun ω => ω ⊆ H) := by
    funext ω
    apply propext
    simp only [H, Finset.subset_iff, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · intro h e hω hD
      exact h e hD hω
    · intro h e hD hω
      exact h hω hD
  have prefactor : closedOutsideFactor (fun _ : E => x) H = (1-x)^D.card := by
    unfold closedOutsideFactor
    calc
      _ = ∏ e : E, if e ∈ D then 1-x else 1 := by
        apply Finset.prod_congr rfl
        intro e _
        by_cases he : e ∈ D <;> simp [H,he]
      _ = ∏ _e ∈ D, (1-x) := by
        rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = _ := by simp
  rw [event, fk_closed_graphEvent_activity G _ (fun _ => hx) H, prefactor]
  have weights : sourceSum G (cavityActivity H (fun _ => x)) 0 ≤ sourceSum G (fun _ => x) 0 := by
    unfold sourceSum
    apply Finset.sum_le_sum
    intro A _
    split
    · unfold sourceWeight
      apply Finset.prod_le_prod₀
      · intro e _
        exact cavityActivity_nonneg H (fun _ => hx.1) e
      · intro e _
        by_cases he : e ∈ H <;> simp [cavityActivity,he,hx.1]
    · exact le_rfl
  have ratio := (div_le_one (sourceSum_zero_pos G _ (fun _ => hx.1))).2 weights
  exact mul_le_of_le_one_right (pow_nonneg (sub_nonneg.mpr hx.2) _) ratio

private theorem all_marked_bad_le (G : Graph V E) {x : ℝ} (hx : 0 ≤ x ∧ x ≤ 1)
    (marks : S → Finset E) (apart : Pairwise fun u v => Disjoint (marks u) (marks v))
    (two : ∀ u, (marks u).card ≤ 2) (A : Finset S) :
    graphEvent G (bondFromActivity fun _ => x)
      (allBad (fun u ω => ∃ e ∈ marks u, e ∉ ω) A) ≤ (2*(1-x))^A.card := by
  let I := ∀ u : A, (marks u.val : Type _)
  let p : E → ℝ := bondFromActivity (fun _ => x)
  let select (f : I) : A ↪ E := ⟨fun u => (f u).val, by
    intro u v eq
    apply Subtype.ext
    by_contra hn
    change (f u).val = (f v).val at eq
    exact Finset.disjoint_left.mp (apart hn) (f u).property (eq.symm ▸ (f v).property)⟩
  let chosen (f : I) := (Finset.univ : Finset A).map (select f)
  let Ev (f : I) (ω : Finset E) := ∀ e ∈ chosen f, e ∉ ω
  have cover (ω : Finset E) (h : allBad (fun u ω => ∃ e ∈ marks u, e ∉ ω) A ω) :
      ∃ f ∈ (Finset.univ : Finset I), Ev f ω := by
    have choices : ∀ u : A, ∃ e : marks u.val, e.val ∉ ω := by
      intro u
      obtain ⟨e,he,hn⟩ := h u.val u.property
      exact ⟨⟨e,he⟩,hn⟩
    choose f closed using choices
    refine ⟨f,Finset.mem_univ _,?_⟩
    intro e he
    obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp he
    exact closed u
  have count : Fintype.card I ≤ 2 ^ A.card := by
    change Fintype.card (∀ u : A, ↥(marks u.val)) ≤ 2 ^ A.card
    rw [Fintype.card_pi]
    calc
      _ ≤ ∏ _u : A, 2 := by
        apply Finset.prod_le_prod
        intro u _
        simpa using two u.val
      _ = _ := by simp
  have each (f : I) : graphEvent G p (Ev f) ≤ (1-x)^A.card := by
    simpa [p,Ev,chosen] using marked_closed_mass_le G hx (chosen f)
  calc
    _ ≤ ∑ f : I, graphEvent G p (Ev f) :=
      eventMass_le_sum (graphLaw_nonneg G (bondFromActivity_mem _ (fun _ => hx)))
        Finset.univ _ _ cover
    _ ≤ ∑ _f : I, (1-x)^A.card := Finset.sum_le_sum (fun f _ => each f)
    _ = (Fintype.card I : ℝ) * (1-x)^A.card := by simp
    _ ≤ 2^A.card * (1-x)^A.card :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast count) (pow_nonneg (sub_nonneg.mpr hx.2) _)
    _ = _ := (mul_pow ..).symm

end MarkedBonds

private abbrev PlaneSite (R : ℕ) := RectangleSite (R+1) (R+1)

private def planeVertex (R : ℕ) (u : PlaneSite R) : BoxVertex R := fun i =>
  if i = 0 then ⟨R+u.1.val, by have := u.1.isLt; omega⟩
  else if i = 1 then ⟨R+u.2.val, by have := u.2.isLt; omega⟩
  else cubeCenter R i

private theorem planeVertex_inj (R : ℕ) : Function.Injective (planeVertex R) := by
  intro u v eq
  have h₀ := congrArg (fun z : BoxVertex R => (z 0).val) eq
  have h₁ := congrArg (fun z : BoxVertex R => (z 1).val) eq
  simp [planeVertex, show (1 : Axis) ≠ 0 by decide] at h₀ h₁
  exact Prod.ext (Fin.ext h₀) (Fin.ext h₁)

private theorem planeVertex_near (R : ℕ) : planeVertex R (nearCorner R) = cubeCenter R := by
  funext i
  apply Fin.ext
  by_cases h₀ : i = 0 <;> by_cases h₁ : i = 1 <;> simp [planeVertex,h₀,h₁,nearCorner,cubeCenter]

private theorem planeVertex_far_boundary (R : ℕ) : planeVertex R (farCorner R) ∈ cubeBoundary R := by
  simp only [cubeBoundary,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨0,Or.inr (by simp [planeVertex,farCorner]; omega)⟩

private def planarOutgoing (R : ℕ) (u : PlaneSite R) : Finset (BoxBond R) :=
  Finset.univ.filter fun e => e.val.2 = planeVertex R u ∧
    ((e.val.1 = 0 ∧ u.1.val < R) ∨ (e.val.1 = 1 ∧ u.2.val < R))

private theorem planar_outgoing_card (R : ℕ) (u : PlaneSite R) : (planarOutgoing R u).card ≤ 2 := by
  have bound : (planarOutgoing R u).card ≤ ({(0 : Axis),1} : Finset Axis).card := by
    apply Finset.card_le_card_of_injOn (fun e : BoxBond R => e.val.1)
    · intro e he
      change e ∈ planarOutgoing R u at he
      change e.val.1 ∈ ({(0 : Axis),1} : Finset Axis)
      simp only [planarOutgoing,Finset.mem_filter,Finset.mem_univ,true_and] at he
      simpa only [Finset.mem_insert, Finset.mem_singleton] using he.2.elim
        (fun h => Or.inl (b := e.val.1 = 1) h.1) (fun h => Or.inr (a := e.val.1 = 0) h.1)
    · intro e he f hf eq
      change e ∈ planarOutgoing R u at he
      change f ∈ planarOutgoing R u at hf
      simp only [planarOutgoing,Finset.mem_filter,Finset.mem_univ,true_and] at he hf
      exact Subtype.ext (Prod.ext eq (he.1.trans hf.1.symm))
  exact bound.trans (by decide)

private theorem planar_outgoing_apart (R : ℕ) :
    Pairwise fun u v : PlaneSite R => Disjoint (planarOutgoing R u) (planarOutgoing R v) := by
  intro u v ne
  apply Finset.disjoint_left.mpr
  intro e he hf
  simp only [planarOutgoing,Finset.mem_filter,Finset.mem_univ,true_and] at he hf
  exact ne (planeVertex_inj R (he.1.symm.trans hf.1))

private theorem planar_outgoing_far (R : ℕ) : planarOutgoing R (farCorner R) = ∅ := by
  ext e
  simp [planarOutgoing,farCorner]

private def planarBad (R : ℕ) (u : PlaneSite R) (ω : Finset (BoxBond R)) : Prop :=
  ∃ e ∈ planarOutgoing R u, e ∉ ω

private theorem plane_horizontal_step {R : ℕ} {u v : PlaneSite R} {ω : Finset (BoxBond R)}
    (hx : u.1.val+1 = v.1.val) (hy : u.2.val = v.2.val) (good : ¬planarBad R u ω) :
    Step (boxGraph R) ω (planeVertex R u) (planeVertex R v) := by
  have inside : u.1.val < R := by have := v.1.isLt; omega
  let e : BoxBond R := ⟨(0,planeVertex R u), by simp [planeVertex]; omega⟩
  have marked : e ∈ planarOutgoing R u := by simp [planarOutgoing,e,inside]
  have openBond : e ∈ ω := by by_contra h; exact good ⟨e,marked,h⟩
  refine ⟨e,openBond,Or.inl ⟨rfl,?_⟩⟩
  funext i
  apply Fin.ext
  by_cases h₀ : i = 0
  · subst i
    simp [boxGraph,e,planeVertex]
    omega
  · by_cases h₁ : i = 1
    · subst i
      simp [boxGraph,e,planeVertex,h₀,hy]
    · simp [boxGraph,e,planeVertex,h₀,h₁]

private theorem plane_vertical_step {R : ℕ} {u v : PlaneSite R} {ω : Finset (BoxBond R)}
    (hx : u.1.val = v.1.val) (hy : u.2.val+1 = v.2.val) (good : ¬planarBad R u ω) :
    Step (boxGraph R) ω (planeVertex R u) (planeVertex R v) := by
  have inside : u.2.val < R := by have := v.2.isLt; omega
  have ne : (1 : Axis) ≠ 0 := by decide
  let e : BoxBond R := ⟨(1,planeVertex R u), by simp [planeVertex,ne]; omega⟩
  have marked : e ∈ planarOutgoing R u := by simp [planarOutgoing,e,inside]
  have openBond : e ∈ ω := by by_contra h; exact good ⟨e,marked,h⟩
  refine ⟨e,openBond,Or.inl ⟨rfl,?_⟩⟩
  funext i
  apply Fin.ext
  by_cases h₁ : i = 1
  · subst i
    simp [boxGraph,e,planeVertex,ne]
    omega
  · by_cases h₀ : i = 0
    · subst i
      simp [boxGraph,e,planeVertex,h₁,hx]
    · simp [boxGraph,e,planeVertex,h₀,h₁]

private theorem plane_corner_connection_implies_arm {R : ℕ} {ω : Finset (BoxBond R)}
    (h : goodReach rectangleNearest (planarBad R) ω (nearCorner R) (farCorner R)) :
    reachSet (boxGraph R) (cubeBoundary R) ω (cubeCenter R) := by
  refine ⟨planeVertex R (farCorner R), planeVertex_far_boundary R, ?_⟩
  rw [← planeVertex_near R]
  apply Relation.ReflTransGen.lift (planeVertex R) _ _ _ h
  rintro u v ⟨near,gu,gv⟩
  unfold rectangleNearest gridNearest at near
  rcases near with ⟨hx,hy | hy⟩ | ⟨hy,hx | hx⟩
  · exact plane_vertical_step hx hy gu
  · exact step_symm _ _ (plane_vertical_step hx.symm hy gv)
  · exact plane_horizontal_step hx hy gu
  · exact step_symm _ _ (plane_horizontal_step hx hy.symm gv)

private theorem cube_free_arm_le_plus (K : ℝ≥0) (hK : 0<(K:ℝ)) (r : ℕ) :
    graphEvent (boxGraph (r+1)) (bondFromActivity fun _ => Real.tanh (K:ℝ))
      (fun ω => reachSet (boxGraph (r+1)) (cubeBoundary (r+1)) ω (cubeCenter (r+1)))≤
        cubePlusMagnetization (K:ℝ) r := by
  let hub : BoxVertex (r+1) := 0
  have hHub : hub∈cubeBoundary (r+1) := by
    simp only [cubeBoundary,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨0,.inl rfl⟩
  rw [cubePlusMagnetization_eq_ising_plus hK]
  exact fk_reachSet_le_plus_center _ _ hub hHub _ (fun _ => K.property)
    ⟨cubeCenter _,(mem_variableInterior _ _).mpr (cubeCenter_not_mem_boundary (by omega))⟩

set_option maxHeartbeats 1300000 in
/-- Uniform probability in the free cube of reaching its true boundary,
at high activity. The plus-boundary magnetization is at least this large. -/
theorem cubePlus_ge_of_large_activity (K : ℝ≥0) (hK : 0<(K:ℝ))
    (large : 511/512 ≤ Real.tanh (K : ℝ)) (r : ℕ) :
    (63/64 : ℝ) ≤ cubePlusMagnetization (K : ℝ) r := by
  let R := r+1
  let x := Real.tanh (K : ℝ)
  let p : BoxBond R → ℝ := bondFromActivity (fun _ => x)
  let μ := graphLaw (boxGraph R) p
  let arm (ω : Finset (BoxBond R)) := reachSet (boxGraph R) (cubeBoundary R) ω (cubeCenter R)
  have x0 : 0 ≤ x := (by norm_num : (0 : ℝ) ≤ 511/512).trans large
  have x1 : x ≤ 1 := (Real.tanh_lt_one _).le
  have goodP := bondFromActivity_mem (fun _ : BoxBond R => x) (fun _ => ⟨x0,x1⟩)
  have joint (A : Finset (PlaneSite R)) :
      eventMass μ (allBad (planarBad R) A) ≤ (1/256 : ℝ)^A.card := by
    exact (all_marked_bad_le (boxGraph R) ⟨x0,x1⟩ (planarOutgoing R)
      (planar_outgoing_apart R) (planar_outgoing_card R) A).trans
      (pow_le_pow_left₀ (by dsimp [x] at *; linarith) (by change 2*(1-x) ≤ _; linarith) _)
  have failure := corner_connection_failure_le (R := R) (by dsimp [R]; omega)
    μ (graphLaw_nonneg (boxGraph R) goodP) (planarBad R) joint
    (by intro ω; simp [planarBad,planar_outgoing_far])
  have complement := eventMass_compl μ
    (fun ω => goodReach rectangleNearest (planarBad R) ω (nearCorner R) (farCorner R))
  rw [graphLaw_sum (boxGraph R) goodP] at complement
  have compare : eventMass μ
      (fun ω => goodReach rectangleNearest (planarBad R) ω (nearCorner R) (farCorner R)) ≤
      eventMass μ arm := eventMass_mono (graphLaw_nonneg (boxGraph R) goodP)
        (fun _ => plane_corner_connection_implies_arm)
  exact (show (63/64 : ℝ) ≤ eventMass μ arm by linarith).trans (cube_free_arm_le_plus K hK r)

/-- The set defining the critical coupling contains a finite coupling. -/
theorem cubePositivePlusCouplings_nonempty : cubePositivePlusCouplings.Nonempty := by
  have t : (511/512 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by constructor <;> norm_num
  have z : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by constructor <;> norm_num
  have h : 0 < Real.artanh (511/512 : ℝ) := by
    simpa only [Real.artanh_zero] using
      (Real.artanh_lt_artanh_iff z t).mpr (by norm_num : (0 : ℝ) < 511/512)
  let K : ℝ≥0 := ⟨Real.artanh (511/512 : ℝ),h.le⟩
  have large : (511/512 : ℝ) ≤ Real.tanh (K : ℝ) := by
    change _ ≤ Real.tanh (Real.artanh (511/512 : ℝ))
    rw [Real.tanh_artanh t]
  refine ⟨(K : ℝ),h, (by norm_num : (0 : ℝ) < 63/64).trans_le ?_⟩
  exact le_ciInf (cubePlus_ge_of_large_activity K h large)

theorem cubeExitCoefficient_zero {x : ℝ} (hx : 0≤x) :
    cubeExitCoefficient x 0=6*x := by
  have v0 (v : BoxVertex 0) : v=cubeCenter 0 := by
    funext j
    apply Fin.ext
    have := (v j).isLt
    change (v j).val=0
    omega
  have only (p : CubeExit 0) :
      sourceCorrelation (boxGraph 0) (fun _ => x) (cubeCenter 0) p.2.2.val=1 := by
    rw [v0 p.2.2.val,sourceCorrelation_self _ _ (fun _ => hx)]
  unfold cubeExitCoefficient
  simp only [only,mul_one,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,cubeExit_card]
  norm_num

theorem cubePlusCriticalCoupling_pos : 0<cubePlusCriticalCoupling := by
  have b : (1/12:ℝ)∈Set.Ioo (-1:ℝ) 1 := by constructor <;> norm_num
  have z : (0:ℝ)∈Set.Ioo (-1:ℝ) 1 := by constructor <;> norm_num
  have pos : 0<Real.artanh (1/12:ℝ) := by
    simpa only [Real.artanh_zero] using (Real.artanh_lt_artanh_iff z b).mpr (by norm_num : (0:ℝ)<1/12)
  apply pos.trans_le
  unfold cubePlusCriticalCoupling
  apply le_csInf cubePositivePlusCouplings_nonempty
  rintro K ⟨hK,ordered⟩
  by_contra! lower
  have xp := native_xi_positive_tanh hK
  have x₁ := (Real.tanh_lt_one K).le
  have tx : Real.tanh K∈Set.Ioo (-1:ℝ) 1 := ⟨by linarith,Real.tanh_lt_one K⟩
  have small : Real.tanh K<(1/12:ℝ) := (Real.artanh_lt_artanh_iff tx b).mp
    (by simpa only [Real.artanh_tanh] using lower)
  have cut : cubeExitCoefficient (Real.tanh K) 0<1 := by
    rw [cubeExitCoefficient_zero xp.le]
    linarith
  have mass := (freeAxialMass_pos_iff_strict_cut xp x₁).mpr ⟨0,cut⟩
  exact ordered.ne' (cubePlusInf_eq_zero_of_mass_pos hK mass)

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreeCriticalExistence

-- P1 SOURCE PaperA.RelayChamberThreeCriticalFreeCubeRows block
/-
module

public import PaperA.RelayChamberThreeInfraredModeEstimates
public import PaperA.RelayChamberThreeInfraredFrequencies
public import PaperA.RelayChamberThreeSubcriticalMass
public import PaperA.RelayChamberThreePortMass
public import PaperA.RelayChamberThreeMassCriterion
public import PaperA.RelayChamberThreeCriticalExistence
public import PaperA.RelayChamberCorrelationResponse
public import PaperA.NativeCriticalEncodingInfraredTransfer

section RelayChamberThreeInfraredBallEstimates

/-! The two spatial row bounds needed for the cold-window estimate.
The first moment uses an indicator on a double-radius ball, while the
second moment separates the low-frequency uniform bound from the
high-frequency Parseval estimate. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped BigOperators Classical
open PaperA.Ising.Torus (coordDistance cycleNorm)

def infraredFirstRowConstant (A : ℝ) : ℝ :=
  72*(64*(1+26*A)+64*A)

def infraredSquareRowConstant (A : ℝ) : ℝ :=
  3*(16*(1+26*A)^2+416*A^2)

variable {L : ℕ} [NeZero L]

private theorem ball_area_bounds {d : ℕ} (room : 4*d < L) :
    ((supBall (0 : Vertex L) d).card : ℝ) ≤ 8*((d : ℝ)+1)^3 ∧
    ((supBall (0 : Vertex L) (2*d)).card : ℝ) ≤ 64*((d : ℝ)+1)^3 ∧
    ((supBall (0 : Vertex L) (2*d)).card : ℝ) ≤ 8*((supBall (0 : Vertex L) d).card : ℝ) := by
  have c := supBall_card (0 : Vertex L) (show 2*d < L by omega)
  have cc := supBall_card (0 : Vertex L) (show 2*(2*d) < L by omega)
  rw [c,cc]
  push_cast
  constructor
  · have h : 2*(d : ℝ)+1 ≤ 2*((d : ℝ)+1) := by linarith
    have p := pow_le_pow_left₀ (by positivity : 0 ≤ 2*(d : ℝ)+1) h 3
    nlinarith only [p]
  constructor
  · have h : 2*(2*(d : ℝ))+1 ≤ 4*((d : ℝ)+1) := by linarith
    have p := pow_le_pow_left₀ (by positivity : 0 ≤ 2*(2*(d : ℝ))+1) h 3
    nlinarith only [p]
  · have h : 2*(2*(d : ℝ))+1 ≤ 2*(2*(d : ℝ)+1) := by linarith
    have p := pow_le_pow_left₀ (by positivity : 0 ≤ 2*(2*(d : ℝ))+1) h 3
    nlinarith only [p]

set_option maxHeartbeats 1600000 in
/-- Uniform local first and second moments on an auxiliary torus with
period 8*(2*R+1)*m. Only the normalized zero mode needs to be small;
all nonzero modes use the proved infrared inequality. -/
theorem native_auxiliary_torus_rows {R m : ℕ} (hR : 0 < R) (hm : 0 < m)
    [NeZero (2*(4*(2*R+1)*m))] {K A : ℝ} (hK : 0 < K) (hA : (16*K)⁻¹ ≤ A)
    (zeroCap : torusFrequencyCorrelation K (0 : Vertex (2*(4*(2*R+1)*m))) /
      (Fintype.card (Vertex (2*(4*(2*R+1)*m))) : ℝ) ≤ 1/((2*R+1 : ℕ) : ℝ)) :
    let T := 2*(4*(2*R+1)*m)
    (∑ z ∈ supBall (0 : Vertex T) (2*R), torusSpatialCorrelation K z) ≤
      infraredFirstRowConstant A*(R : ℝ)^2 ∧
    (∑ z ∈ supBall (0 : Vertex T) (2*R), (torusSpatialCorrelation K z)^2) ≤
      infraredSquareRowConstant A*(R : ℝ) := by
  intro T
  let d := 2*R
  let b := d+1
  let B := supBall (0 : Vertex T) d
  let S := supBall (0 : Vertex T) (2*d)
  let D := 1+26*A
  let H := 64*A*(b : ℝ)^2
  have posA : 0 < A := (inv_pos.mpr (by positivity : 0 < 16*K)).trans_le hA
  have bPos : 0 < (b : ℝ) := by dsimp [b]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have base : 4*(2*R+1) ≤ 4*(2*R+1)*m := Nat.le_mul_of_pos_right _ hm
  have room : 4*d < T := by dsimp [d,T]; omega
  have ⟨lo,cap,hi⟩ := native_scaled_torus_spectral_estimates (b := b) (m := m)
    (by dsimp [b]; omega) hm hK hA zeroCap
  have bounds := ball_area_bounds room
  have boundB : (B.card : ℝ) ≤ 8*(b : ℝ)^3 := by
    simpa only [B,b,Nat.cast_add,Nat.cast_one] using bounds.1
  have boundS : (S.card : ℝ) ≤ 64*(b : ℝ)^3 := by
    simpa only [S,b,Nat.cast_add,Nat.cast_one] using bounds.2.1
  have ratio : (S.card : ℝ) ≤ 8*(B.card : ℝ) := bounds.2.2
  have Bpos : 0 < (B.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr ⟨0,mem_supBall.mpr (by simp [coordDistance,cycleNorm])⟩ :
      0 < B.card)
  have bR : (b : ℝ)^2 ≤ 9*(R : ℝ)^2 := by
    have h : (b : ℝ) ≤ 3*(R : ℝ) := by
      have r : 1 ≤ (R : ℝ) := by exact_mod_cast hR
      dsimp [b,d]
      push_cast
      linarith
    calc
      _ ≤ (3*(R : ℝ))^2 := pow_le_pow_left₀ bPos.le h 2
      _ = _ := by ring
  constructor
  · change (∑ z ∈ B, torusSpatialCorrelation K z) ≤ _
    have throughTest := (torus_ball_row_sum_le_indicator_test (L := T) K hK.le d).trans
      (torus_indicator_test_of_spectrum hK.le m S (show 0 ≤ H by dsimp [H]; positivity) cap)
    have Dterm : 0 ≤ (S.card : ℝ)*(D/(b : ℝ))+H := by
      dsimp [H]
      positivity
    have boxed :
        (B.card : ℝ)*(∑ z ∈ B, torusSpatialCorrelation K z) ≤
          (B.card : ℝ)*(8*(64*D+64*A)*(b : ℝ)^2) := by
      calc
        _ ≤ (S.card : ℝ)^2*lowSpectralMass T K m + H*(S.card : ℝ) := throughTest
        _ ≤ (S.card : ℝ)^2*(D/(b : ℝ)) + H*(S.card : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_left lo (sq_nonneg _)) le_rfl
        _ = (S.card : ℝ)*((S.card : ℝ)*(D/(b : ℝ))+H) := by ring
        _ ≤ (8*(B.card : ℝ))*((S.card : ℝ)*(D/(b : ℝ))+H) :=
          mul_le_mul_of_nonneg_right ratio Dterm
        _ ≤ (8*(B.card : ℝ))*((64*(b : ℝ)^3)*(D/(b : ℝ))+H) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_right boundS (show 0 ≤ D/(b : ℝ) by positivity))
              le_rfl) (by positivity)
        _ = _ := by dsimp [H]; field_simp [bPos.ne']
    have row := (mul_le_mul_iff_right₀ Bpos).mp (by simpa only [mul_comm (B.card : ℝ)] using boxed)
    exact row.trans ((mul_le_mul_of_nonneg_left bR (by positivity : 0 ≤ 8*(64*D+64*A))).trans_eq
      (by dsimp [infraredFirstRowConstant,D]; ring))
  · change (∑ z ∈ B, (torusSpatialCorrelation K z)^2) ≤ _
    have low0 : 0 ≤ lowSpectralMass T K m := by
      unfold lowSpectralMass
      exact div_nonneg
        (Finset.sum_nonneg fun a _ => torusFrequencyCorrelation_nonneg hK.le a) (by positivity)
    have lowSq := pow_le_pow_left₀ low0 lo 2
    have bLin : (b : ℝ) ≤ 3*(R : ℝ) := by
      have r : 1 ≤ (R : ℝ) := by exact_mod_cast hR
      dsimp [b,d]
      push_cast
      linarith
    calc
      _ ≤ 2*(B.card : ℝ)*(lowSpectralMass T K m)^2 + 2*highSpectralSquareMass T K m :=
        torus_spatial_square_sum_of_spectrum hK.le m B
      _ ≤ 2*(B.card : ℝ)*(D/(b : ℝ))^2 + 2*(208*A^2*(b : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_left lowSq (by positivity)) (mul_le_mul_of_nonneg_left hi (by norm_num))
      _ ≤ 2*(8*(b : ℝ)^3)*(D/(b : ℝ))^2 + 2*(208*A^2*(b : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left boundB (show 0 ≤ (2 : ℝ) by norm_num))
          (sq_nonneg (D/(b : ℝ)))) le_rfl
      _ = (16*D^2+416*A^2)*(b : ℝ) := by field_simp [bPos.ne']; ring
      _ ≤ (16*D^2+416*A^2)*(3*(R : ℝ)) :=
        mul_le_mul_of_nonneg_left bLin (by positivity)
      _ = _ := by dsimp [infraredSquareRowConstant,D]; ring

end
end PaperA.Relay.ThreeTorus

end
end RelayChamberThreeInfraredBallEstimates

section RelayChamberThreeInfraredZeroMode

/-! The normalized zero Fourier mode of the periodic Ising two-point
function vanishes at each strictly subcritical coupling. This eliminates
the mode that Gaussian domination does not bound. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped BigOperators Classical Topology
open Filter PaperA.Ising PaperA.Ising.Xi PaperA.FK

/-- At fixed strictly subcritical coupling the spatial mean of the
actual periodic two-point function is arbitrarily small for all
sufficiently large even periods. -/
theorem native_subcritical_normalized_zeroMode_eventually {K : ℝ} (hK : 0 < K)
    (cold : K < cubePlusCriticalCoupling) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ _ : 5 ≤ 2*N, ∀ [NeZero (2*N)],
      0 ≤ torusCorrelationFourier K (0 : AddChar (Vertex (2*N)) ℂ) /
        (Fintype.card (Vertex (2*N)) : ℝ) ∧
      torusCorrelationFourier K (0 : AddChar (Vertex (2*N)) ℂ) /
        (Fintype.card (Vertex (2*N)) : ℝ) ≤ ε := by
  have activity := native_xi_positive_tanh hK
  have actUpper := (Real.tanh_lt_one K).le
  obtain ⟨R,ha1⟩ := exists_strict_cubeExitCoefficient_of_mass_pos activity actUpper
    (freeAxialMass_pos_below_plusCritical hK cold)
  let a := cubeExitCoefficient (Real.tanh K) R
  have ha : 0 < a := cubeExitCoefficient_pos activity actUpper R
  have fall : Tendsto (fun n : ℕ => a^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one ha.le ha1
  obtain ⟨m,hm⟩ := (fall.eventually (Iio_mem_nhds (show (0 : ℝ) < ε/2 by positivity))).exists
  let k := m*(R+1)
  let B : ℝ := ((2*k+1)^3 : ℕ)
  have sizeReady : ∀ᶠ N : ℕ in atTop, (B/(ε/2)) ≤ (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [sizeReady,eventually_ge_atTop (2*(R+1)+2*k+2)] with N big geometry hN nz
  let S := supBall (0 : Vertex (2*N)) k
  let corr (v : Vertex (2*N)) := isingCorrelation (graph (2*N)) (fun _ => K) 0 v
  let size : ℝ := Fintype.card (Vertex (2*N))
  have cardPos : 0 < size := by
    dsimp only [size]
    exact_mod_cast (Fintype.card_pos (α := Vertex (2*N)))
  have sizeVal : size = ((2*N : ℕ) : ℝ)^3 := by
    simp [size,Vertex,Axis]
  have sizeLower : (N : ℝ) ≤ size := by
    have N1 : 1 ≤ ((2*N : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2*N by omega)
    rw [sizeVal]
    calc
      (N : ℝ) ≤ ((2*N : ℕ) : ℝ) := by
        push_cast
        linarith only [Nat.cast_nonneg (α := ℝ) N]
      _ ≤ _ := le_self_pow₀ N1 (by norm_num : 3 ≠ 0)
  have hcard : (S.card : ℝ) = B := by
    rw [supBall_card (0 : Vertex (2*N)) (show 2*k < 2*N by omega)]
  have card_small : B ≤ (ε/2)*size := by
    have h := (div_le_iff₀ (show 0 < ε/2 by positivity)).mp (big.trans sizeLower)
    linarith only [h]
  have geom : 2*(R+1)+1 ≤ 2*N := by omega
  have nonneg (v : Vertex (2*N)) : 0 ≤ corr v := by
    unfold corr
    rw [isingCorrelation_eq_source _ _ (fun _ => hK.le)]
    exact sourceCorrelation_nonneg _ _ (fun _ => (native_xi_positive_tanh hK).le) _ _
  have smallOutside (v : Vertex (2*N)) (hv : v ∉ S) : corr v ≤ ε/2 := by
    have outside := hv
    rw [mem_supBall] at outside
    push Not at outside
    obtain ⟨d,far⟩ := outside
    have m_le : m ≤ PaperA.Ising.Torus.coordDistance
        ((0 : Vertex (2*N)) d) (v d)/(R+1) :=
      (Nat.le_div_iff_mul_le (by omega : 0 < R+1)).mpr far.le
    unfold corr
    rw [isingCorrelation_eq_source _ _ (fun _ => hK.le)]
    exact ((torus_axial_correlation_le_cube_power activity.le actUpper R geom ha ha1 d 0 v).trans
      (pow_le_pow_of_le_one ha.le ha1.le m_le)).trans hm.le
  have oneBound (v : Vertex (2*N)) : corr v ≤ 1 := by
    unfold corr
    rw [isingCorrelation_eq_source _ _ (fun _ => hK.le)]
    exact sourceCorrelation_le_one _ _ (fun _ => ⟨(native_xi_positive_tanh hK).le,(Real.tanh_lt_one _).le⟩) _ _
  have sumBound : (∑ v, corr v) ≤ B + (ε/2)*size := by
    calc
      _ ≤ ∑ v, ((if v ∈ S then (1:ℝ) else 0)+ε/2) := by
        apply Finset.sum_le_sum
        intro v _
        by_cases hv : v ∈ S
        · rw [ite_eq_left hv]
          linarith only [oneBound v,hε]
        · simpa only [ite_eq_right hv,zero_add] using smallOutside v hv
      _ = _ := by
        rw [Finset.sum_add_distrib,← Finset.sum_filter]
        have filter_eq : (Finset.univ.filter fun v => v ∈ S) = S := by ext v; simp
        rw [filter_eq]
        simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,mul_one,hcard,size]
        ring
  change 0 ≤ torusCorrelationFourier K (0 : AddChar (Vertex (2*N)) ℂ)/size ∧
    torusCorrelationFourier K (0 : AddChar (Vertex (2*N)) ℂ)/size ≤ ε
  have zeroMode : torusCorrelationFourier K (0 : AddChar (Vertex (2*N)) ℂ) = ∑ v, corr v := by
    simp [torusCorrelationFourier,corr]
  rw [zeroMode]
  refine ⟨div_nonneg (Finset.sum_nonneg fun v _ => nonneg v) cardPos.le,(div_le_iff₀ cardPos).mpr ?_⟩
  linarith only [sumBound,card_small]

end
end PaperA.Relay.ThreeTorus

end
end RelayChamberThreeInfraredZeroMode

section RelayChamberThreeCriticalFreeCubeRows

/-! Transfer the two torus estimates into every free cube. The
subcritical periodic volume is allowed to grow first, and continuity
in each fixed free cube then permits the critical coupling. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped BigOperators Classical Topology
open Filter PaperA.Ising PaperA.Ising.Xi PaperA.FK
open PaperA.Ising.Torus (cycleNorm)
open PaperA.NativeCriticalEncoding (finite_isingCorrelation_continuous)

/-- Uniform amplitude for couplings in the upper half of the strictly
subcritical interval. -/
def criticalRowInfraredAmplitude : ℝ := cubePlusCriticalCoupling⁻¹

theorem criticalRowInfraredAmplitude_pos : 0 < criticalRowInfraredAmplitude :=
  inv_pos.mpr cubePlusCriticalCoupling_pos

private theorem box_difference_mem_supBall {R L : ℕ} [NeZero L]
    (fit : 2*R+1 ≤ L) (u v : BoxVertex R) :
    (cubeEmbeddingOnTorus fit).vertex v - (cubeEmbeddingOnTorus fit).vertex u ∈ supBall 0 (2*R) := by
  apply mem_supBall.mpr
  intro j
  let a := (cubeEmbeddingOnTorus fit).vertex u j
  let b := (cubeEmbeddingOnTorus fit).vertex v j
  have ha : a.val < 2*R+1 := (u j).isLt
  have hb : b.val < 2*R+1 := (v j).isLt
  change cycleNorm ((b-a)-0) ≤ 2*R
  rw [sub_zero]
  by_cases order : a ≤ b
  · unfold cycleNorm
    refine (min_le_left _ _).trans ?_
    rw [Fin.sub_val_of_le order]
    omega
  · have eq : cycleNorm (b-a) = cycleNorm (a-b) := by
      rw [← neg_sub a b]
      simp [cycleNorm,min_comm]
    rw [eq]
    unfold cycleNorm
    refine (min_le_left _ _).trans ?_
    rw [Fin.sub_val_of_le (le_of_not_ge order)]
    omega

private theorem subcritical_free_cube_rows {K : ℝ}
    (hK : K ∈ Set.Ioo (cubePlusCriticalCoupling/2) cubePlusCriticalCoupling)
    (R : ℕ) (hR : 0 < R) (u : BoxVertex R) :
    (∑ v, isingCorrelation (boxGraph R) (fun _ => K) u v) ≤
      infraredFirstRowConstant criticalRowInfraredAmplitude*(R : ℝ)^2 ∧
    (∑ v, isingCorrelation (boxGraph R) (fun _ => K) u v ^ 2) ≤
      infraredSquareRowConstant criticalRowInfraredAmplitude*(R : ℝ) := by
  let b := 2*R+1
  let tol : ℝ := 1/(b : ℝ)
  have bPos : 0 < (b : ℝ) := by dsimp [b]; positivity
  have tolPos : 0 < tol := by dsimp [tol]; positivity
  have Kpos : 0 < K := (div_nonneg cubePlusCriticalCoupling_pos.le (by norm_num)).trans_lt hK.1
  obtain ⟨N₀,N₀_ready⟩ := eventually_atTop.mp (native_subcritical_normalized_zeroMode_eventually Kpos hK.2 tolPos)
  let m := N₀+1
  let N := 4*b*m
  let T := 2*N
  have hm : 0 < m := by dsimp [m]; omega
  have hNb : 4*b ≤ N := Nat.le_mul_of_pos_right _ hm
  have hNm : m ≤ N := Nat.le_mul_of_pos_left _ (by dsimp [b]; positivity)
  have size : 5 ≤ T := by dsimp [T,b] at *; omega
  let : NeZero T := ⟨by omega⟩
  have fit : 2*R+1 ≤ T := by dsimp [T,b] at *; omega
  have ready : N₀ ≤ N := by dsimp [m] at hNm; omega
  have mode : torusCorrelationFourier K (0 : AddChar (Vertex T) ℂ) /
      (Fintype.card (Vertex T) : ℝ) ≤ tol := (N₀_ready N ready size).2
  have mode' : torusFrequencyCorrelation K (0 : Vertex T) /
      (Fintype.card (Vertex T) : ℝ) ≤ tol := by
    simpa only [torusFrequencyCorrelation,torusFrequencyCharacter_zero] using mode
  have amp : (16*K)⁻¹ ≤ criticalRowInfraredAmplitude := by
    unfold criticalRowInfraredAmplitude
    apply (inv_le_inv₀ (show 0 < 16*K by positivity) cubePlusCriticalCoupling_pos).mpr
    linarith only [hK.1,cubePlusCriticalCoupling_pos]
  obtain ⟨first,square⟩ := native_auxiliary_torus_rows hR hm Kpos amp mode'
  let i := cubeEmbeddingOnTorus fit
  let move : BoxVertex R ↪ Vertex T := i.vertex.trans (Equiv.addRight (-i.vertex u)).toEmbedding
  let g (v : BoxVertex R) := isingCorrelation (boxGraph R) (fun _ => K) u v
  have mapIn : (Finset.univ.map move) ⊆ supBall (0 : Vertex T) (2*R) := by
    intro w hw
    obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hw
    change i.vertex v + -i.vertex u ∈ supBall (0 : Vertex T) (2*R)
    rw [← sub_eq_add_neg]
    exact box_difference_mem_supBall fit u v
  have g_nonneg (v : BoxVertex R) : 0 ≤ g v := by
    unfold g
    rw [isingCorrelation_eq_source _ _ (fun _ => Kpos.le)]
    exact sourceCorrelation_nonneg _ _ (fun _ => (native_xi_positive_tanh Kpos).le) _ _
  have compare (v : BoxVertex R) : g v ≤ torusSpatialCorrelation K (move v) := by
    unfold g torusSpatialCorrelation
    have mono : isingCorrelation (boxGraph R) (fun _ => K) u v ≤
        isingCorrelation (graph T) (fun _ => K) (i.vertex u) (i.vertex v) := by
      rw [isingCorrelation_eq_source _ _ (fun _ => Kpos.le),
        isingCorrelation_eq_source _ _ (fun _ => Kpos.le)]
      exact sourceCorrelation_le_embedding i (fun _ => Real.tanh K)
        (fun _ => ⟨(native_xi_positive_tanh Kpos).le,(Real.tanh_lt_one _).le⟩) _ _
    have shift := isingCorrelation_translation Kpos.le (-i.vertex u) (i.vertex u) (i.vertex v)
    rw [add_neg_cancel] at shift
    exact mono.trans_eq shift.symm
  constructor
  · change (∑ v, g v) ≤ _
    exact (calc
      _ ≤ ∑ v, torusSpatialCorrelation K (move v) := Finset.sum_le_sum (fun v _ => compare v)
      _ = ∑ z ∈ Finset.univ.map move, torusSpatialCorrelation K z := (Finset.sum_map ..).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg mapIn
        (fun z _ _ => torusSpatialCorrelation_nonneg Kpos.le z)).trans first
  · change (∑ v, (g v)^2) ≤ _
    exact (calc
      _ ≤ ∑ v, (torusSpatialCorrelation K (move v))^2 := Finset.sum_le_sum (fun v _ =>
        pow_le_pow_left₀ (g_nonneg v) (compare v) 2)
      _ = ∑ z ∈ Finset.univ.map move, (torusSpatialCorrelation K z)^2 :=
        (Finset.sum_map Finset.univ move (fun z => (torusSpatialCorrelation K z)^2)).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg mapIn (fun _ _ _ => sq_nonneg _)).trans square

/-- The uniform critical row estimates on the actual free boxes. They
are obtained from nonzero-mode infrared domination, suppression of the
subcritical zero mode, and finite-box continuity at criticality. -/
theorem native_critical_free_cube_rows (R : ℕ) (hR : 0 < R) (u : BoxVertex R) :
    (∑ v, sourceCorrelation (boxGraph R) (fun _ => Real.tanh cubePlusCriticalCoupling) u v) ≤
      infraredFirstRowConstant criticalRowInfraredAmplitude*(R : ℝ)^2 ∧
    (∑ v, sourceCorrelation (boxGraph R) (fun _ => Real.tanh cubePlusCriticalCoupling) u v ^ 2) ≤
      infraredSquareRowConstant criticalRowInfraredAmplitude*(R : ℝ) := by
  let G (K : ℝ) (v : BoxVertex R) := isingCorrelation (boxGraph R) (fun _ => K) u v
  let A := infraredFirstRowConstant criticalRowInfraredAmplitude*(R : ℝ)^2
  let B := infraredSquareRowConstant criticalRowInfraredAmplitude*(R : ℝ)
  have firstContinuous : Continuous (fun K : ℝ => ∑ v, G K v) :=
    continuous_finsetSum _ fun v _ => finite_isingCorrelation_continuous _ _ v
  have squareContinuous : Continuous (fun K : ℝ => ∑ v, (G K v)^2) :=
    continuous_finsetSum _ (fun v _ => (finite_isingCorrelation_continuous _ _ v).pow _)
  have half : cubePlusCriticalCoupling/2 < cubePlusCriticalCoupling := by
    linarith only [cubePlusCriticalCoupling_pos]
  have near : ∀ᶠ K : ℝ in 𝓝[Set.Iio cubePlusCriticalCoupling] cubePlusCriticalCoupling,
      cubePlusCriticalCoupling/2 < K :=
    (show 𝓝[Set.Iio cubePlusCriticalCoupling] cubePlusCriticalCoupling ≤ 𝓝 cubePlusCriticalCoupling from
      nhdsWithin_le_nhds) (Ioi_mem_nhds half)
  have both : ∀ᶠ K : ℝ in 𝓝[Set.Iio cubePlusCriticalCoupling] cubePlusCriticalCoupling,
      (∑ v, G K v) ≤ A ∧ (∑ v, (G K v)^2) ≤ B := by
    filter_upwards [near,self_mem_nhdsWithin (a := cubePlusCriticalCoupling)
      (s := Set.Iio cubePlusCriticalCoupling)] with K K0 cold
    exact subcritical_free_cube_rows ⟨K0,cold⟩ R hR u
  have first := le_of_tendsto
    (firstContinuous.continuousWithinAt (x := cubePlusCriticalCoupling) (s := Set.Iio cubePlusCriticalCoupling))
    (both.mono fun _ h => h.1)
  have square := le_of_tendsto
    (squareContinuous.continuousWithinAt (x := cubePlusCriticalCoupling) (s := Set.Iio cubePlusCriticalCoupling))
    (both.mono fun _ h => h.2)
  have identify (v : BoxVertex R) : G cubePlusCriticalCoupling v =
      sourceCorrelation (boxGraph R) (fun _ => Real.tanh cubePlusCriticalCoupling) u v :=
    isingCorrelation_eq_source _ _ (fun _ => cubePlusCriticalCoupling_pos.le) _ _
  exact ⟨by simpa only [identify] using first,by simpa only [identify] using square⟩

/-- The same row estimates in the natural parameter used by the
finite-volume temperature comparison. -/
theorem critical_free_cube_natural_rows (R : ℕ) (hR : 0 < R) (u : BoxVertex R) :
    (∑ v, graphNaturalCorrelation (boxGraph R) (isingNaturalParameter cubePlusCriticalCoupling) u v) ≤
      infraredFirstRowConstant criticalRowInfraredAmplitude*(R : ℝ)^2 ∧
    (∑ v, graphNaturalCorrelation (boxGraph R) (isingNaturalParameter cubePlusCriticalCoupling) u v ^ 2) ≤
      infraredSquareRowConstant criticalRowInfraredAmplitude*(R : ℝ) := by
  simpa only [graphNaturalCorrelation,naturalActivity_isingNaturalParameter cubePlusCriticalCoupling_pos]
    using native_critical_free_cube_rows R hR u

end
end PaperA.Relay.ThreeTorus

end
end RelayChamberThreeCriticalFreeCubeRows
-/
-- P1 END PaperA.RelayChamberThreeCriticalFreeCubeRows

-- P1 SOURCE PaperA.RelayChamberThreeCriticalMass block
/-
module

public import PaperA.RelayChamberThreeMassCriterion
public import PaperA.RelayChamberThreeWiredCut
public import PaperA.RelayPlusMagnetizationLimit

/-! Continuity of a strict three-dimensional cut and the wired-cube
bound force zero axial mass at the plus-magnetization threshold. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical BigOperators Topology
open Filter PaperA.FK PaperA.Ising PaperA.Ising.Xi PaperA.Ising.StaticWinding

def cubePositivePlusCouplings : Set ℝ :=
  {K | 0<K ∧ 0<⨅ r : ℕ, cubePlusMagnetization K r}

def cubePlusCriticalCoupling : ℝ := sInf cubePositivePlusCouplings

private theorem homogeneousSourceSum_continuous {V E : Type*} [Fintype V] [Fintype E]
    (G : Graph V E) (ξ : Bits V) : Continuous (fun x : ℝ => sourceSum G (fun _ => x) ξ) := by
  unfold sourceSum
  refine continuous_finsetSum Finset.univ ?_
  intro F _
  by_cases permitted : (incident G).mulVecLin (edgeBits F)=ξ
  · simp only [permitted,ite_true,sourceWeight,Finset.prod_const]
    exact continuous_id.pow F.card
  · simp only [permitted,ite_false]
    exact continuous_const

theorem cubeExitCoefficient_continuousAt {x : ℝ} (hx : 0≤x) (R : ℕ) :
    ContinuousAt (fun y => cubeExitCoefficient y R) x := by
  have corr (u : BoxVertex R) : ContinuousAt (fun y => sourceCorrelation (boxGraph R) (fun _ => y)
      (cubeCenter R) u) x := by
    change ContinuousAt (fun y => sourceSum (boxGraph R) (fun _ => y) (twoSource (cubeCenter R) u)/
      sourceSum (boxGraph R) (fun _ => y) 0) x
    exact (homogeneousSourceSum_continuous (boxGraph R) _).continuousAt.div
      (homogeneousSourceSum_continuous (boxGraph R) 0).continuousAt
      (sourceSum_zero_pos (boxGraph R) _ (fun _ => hx)).ne'
  have sum (S : Finset (CubeExit R)) : ContinuousAt (fun y =>
      ∑ a ∈ S, y*sourceCorrelation (boxGraph R) (fun _ => y) (cubeCenter R) a.2.2.val) x := by
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (show ContinuousAt (fun _ : ℝ => (0:ℝ)) x from continuousAt_const)
    | @insert a S absent ih =>
      simp only [Finset.sum_insert absent]
      exact (continuousAt_id.mul (corr a.2.2.val)).add ih
  exact sum Finset.univ

theorem cubePlusInf_eq_zero_of_mass_pos {K : ℝ} (hK : 0<K)
    (mass : 0<freeAxialMass (Real.tanh K)) :
    (⨅ r : ℕ, cubePlusMagnetization K r)=0 := by
  let x := Real.tanh K
  let m := freeAxialMass x
  have xp : 0<x := native_xi_positive_tanh hK
  have x₁ : x≤1 := (Real.tanh_lt_one _).le
  have plusNonneg := cubePlusMagnetization_nonneg hK
  have below : BddBelow (Set.range (cubePlusMagnetization K)) := ⟨0,fun _ ⟨r,eq⟩ => eq ▸ plusNonneg r⟩
  let t (r : ℕ) := m*(r:ℝ)
  have size : Tendsto t atTop atTop := Tendsto.const_mul_atTop mass tendsto_natCast_atTop_atTop
  have vanish := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp size).const_mul (54/m^2)
  rw [mul_zero] at vanish
  apply le_antisymm _ (le_ciInf plusNonneg)
  apply le_of_tendsto_of_tendsto tendsto_const_nhds vanish
  filter_upwards [eventually_ge_atTop (1:ℕ)] with r hr
  have rone : (1:ℝ)≤r := by exact_mod_cast hr
  have polynomial : 6*(2*(r:ℝ)+1)^2≤54*(r:ℝ)^2 := by
    have cap : (2*(r:ℝ)+1)^2≤(3*(r:ℝ))^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    nlinarith only [cap]
  calc
    _ ≤ cubePlusMagnetization K (r+1) := ciInf_le below _
    _ ≤ cubeExitCoefficient x r := cubePlusMagnetization_le_exitCoefficient hK r
    _ ≤ 6*(2*(r:ℝ)+1)^2*Real.exp (-(m*(r:ℝ))) := cubeExitCoefficient_le_mass_profile xp x₁ r
    _ ≤ 54*(r:ℝ)^2*Real.exp (-(m*(r:ℝ))) := mul_le_mul_of_nonneg_right polynomial (Real.exp_pos _).le
    _ = _ := by
      change 54*(r:ℝ)^2*Real.exp (-(m*(r:ℝ))) = 54/m^2*((m*(r:ℝ))^2*Real.exp (-(m*(r:ℝ))))
      have mn : m≠0 := mass.ne'
      field_simp [mn]

theorem cubeExitCoefficient_at_plusCritical_ge_one (hK : 0<cubePlusCriticalCoupling) (R : ℕ) :
    1≤cubeExitCoefficient (Real.tanh cubePlusCriticalCoupling) R := by
  by_contra! cut
  let Kc := cubePlusCriticalCoupling
  have tanhContinuous : Continuous Real.tanh := by
    change Continuous (fun t : ℝ => Real.tanh t)
    simp_rw [Real.tanh_eq]
    exact (Real.continuous_exp.sub (Real.continuous_exp.comp continuous_neg)).div
      (Real.continuous_exp.add (Real.continuous_exp.comp continuous_neg))
      (fun t => (add_pos (Real.exp_pos t) (Real.exp_pos (-t))).ne')
  have continuous : ContinuousAt (fun K => cubeExitCoefficient (Real.tanh K) R) Kc :=
    (cubeExitCoefficient_continuousAt (native_xi_positive_tanh hK).le R).comp
      tanhContinuous.continuousAt
  have near : {K : ℝ | cubeExitCoefficient (Real.tanh K) R<1}∈𝓝 Kc :=
    continuous.eventually (gt_mem_nhds cut)
  obtain ⟨δ,positive,inside⟩ := Metric.mem_nhds_iff.mp near
  have nonempty : cubePositivePlusCouplings.Nonempty := by
    by_contra empty
    have eq := Set.not_nonempty_iff_eq_empty.mp empty
    have bad : cubePlusCriticalCoupling=0 := by simp [cubePlusCriticalCoupling,eq]
    rw [bad] at hK
    exact lt_irrefl _ hK
  obtain ⟨J,hJ,hnear⟩ := exists_lt_of_csInf_lt nonempty (show Kc<Kc+δ/2 by linarith)
  have ordered : Kc≤J := csInf_le ⟨0,fun _ h => h.1.le⟩ hJ
  have Jnear : J∈Metric.ball Kc δ := by
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ordered)]
    linarith
  have strict : cubeExitCoefficient (Real.tanh J) R<1 := inside Jnear
  have mass := (freeAxialMass_pos_iff_strict_cut (native_xi_positive_tanh hJ.1) (Real.tanh_lt_one _).le).mpr ⟨R,strict⟩
  exact hJ.2.ne' (cubePlusInf_eq_zero_of_mass_pos hJ.1 mass)

theorem freeAxialMass_at_plusCritical_eq_zero (hK : 0<cubePlusCriticalCoupling) :
    freeAxialMass (Real.tanh cubePlusCriticalCoupling)=0 :=
  freeAxialMass_eq_zero_of_no_strict_cut (native_xi_positive_tanh hK) (Real.tanh_lt_one _).le
    (cubeExitCoefficient_at_plusCritical_ge_one hK)

theorem freeAxialCorrelation_mono_activity {x y : ℝ} (hx : 0≤x) (hy : y≤1) (order : x≤y)
    (d : Axis) (n : ℕ) :
    freeAxialCorrelation x d n≤freeAxialCorrelation y d n := by
  apply ciSup_le
  intro r
  apply le_trans _ (freeAxialBox_le_limit (hx.trans order) hy d n r)
  unfold freeAxialBox
  simpa only [sourceCorrelationOn_univ] using sourceCorrelationOn_mono (boxGraph (n+r)) Finset.univ
    (fun _ => hx) (fun _ => hy) (fun _ => order) (cubeCenter (n+r)) (cubeAxialPoint (n+r) d n (Nat.le_add_right _ _))

theorem freeAxialMass_antitone_activity {x y : ℝ} (hx : 0<x) (hy : y≤1) (order : x≤y) :
    freeAxialMass y≤freeAxialMass x := by
  unfold freeAxialMass axialMass
  apply le_csInf
  · exact ⟨_,1,Set.mem_Ici.mpr le_rfl,rfl⟩
  · rintro a ⟨n,hn,rfl⟩
    have below : BddBelow (((fun n : ℕ => axialCost (freeAxialCorrelation y 0) n/(n:ℝ))) '' Set.Ici 1) := by
      refine ⟨0,?_⟩
      rintro _ ⟨k,_,rfl⟩
      unfold axialCost
      have gpos := (freeAxialData (hx.trans_le order) hy 0).g_pos k
      exact div_nonneg (neg_nonneg.mpr
        (Real.log_nonpos gpos.le (freeAxialCorrelation_le_one (hx.le.trans order) hy 0 k))) (by positivity)
    apply (csInf_le below ⟨n,hn,rfl⟩).trans
    unfold axialCost
    exact div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log ((freeAxialData hx (order.trans hy) 0).g_pos n)
      (freeAxialCorrelation_mono_activity hx.le hy order 0 n))) (Nat.cast_nonneg _)

theorem freeAxialMass_at_or_above_plusCritical_eq_zero {K : ℝ}
    (hKc : 0<cubePlusCriticalCoupling) (warm : cubePlusCriticalCoupling≤K) :
    freeAxialMass (Real.tanh K)=0 := by
  have pos := native_xi_positive_tanh hKc
  have order : Real.tanh cubePlusCriticalCoupling≤Real.tanh K := by
    simpa only [nativeXiPaperPenalty_activity (hKc.trans_le warm)] using native_xi_paper_activity_lower hKc warm
  have antitone := freeAxialMass_antitone_activity pos (Real.tanh_lt_one _).le order
  rw [freeAxialMass_at_plusCritical_eq_zero hKc] at antitone
  exact le_antisymm antitone (freeAxialMass_nonnegative (pos.trans_le order) (Real.tanh_lt_one _).le)

theorem freeAxialBox_cost_continuousAt {x : ℝ} (hx : 0<x) (hx₁ : x≤1) (d : Axis) (n r : ℕ) :
    ContinuousAt (fun y : ℝ => -Real.log (freeAxialBox y d n r)/(n:ℝ)) x := by
  let G := boxGraph (n+r)
  let u := cubeCenter (n+r)
  let v := cubeAxialPoint (n+r) d n (Nat.le_add_right _ _)
  have path : 0<freeAxialBox x d n r :=
    (pow_pos hx n).trans_le (cubeAxialPoint_power_le hx.le hx₁ (n+r) d n (Nat.le_add_right _ _))
  have box : ContinuousAt (fun y => freeAxialBox y d n r) x := by
    change ContinuousAt (fun y => sourceSum G (fun _ => y) (twoSource u v)/sourceSum G (fun _ => y) 0) x
    exact (homogeneousSourceSum_continuous G (twoSource u v)).continuousAt.div
      (homogeneousSourceSum_continuous G 0).continuousAt (sourceSum_zero_pos G _ (fun _ => hx.le)).ne'
  have logBox : ContinuousAt (fun y => Real.log (freeAxialBox y d n r)) x :=
    ContinuousAt.comp' (f:=fun y => freeAxialBox y d n r) (g:=Real.log) (Real.continuousAt_log path.ne') box
  exact logBox.neg.div_const _

private theorem finiteAxialBoxCosts_bddBelow {x : ℝ} (hx : 0<x) (hx₁ : x≤1) :
    BddBelow (finiteBoxCosts (freeAxialBox x 0)) := by
  let D := freeAxialData hx hx₁ 0
  refine ⟨0,?_⟩
  rintro _ ⟨n,r,hn,hr,rfl⟩
  exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos (D.t_pos n r hn hr).le
    ((D.t_le_g n r hn hr).trans (D.g_le_one n)))) (Nat.cast_nonneg _)

theorem freeAxialMass_tendsto_zero_of_activity_limit {ι : Type*} {l : Filter ι} {x : ι → ℝ} {xc : ℝ}
    (hxc : 0<xc) (hxc₁ : xc≤1) (range : ∀ᶠ i in l, 0<x i ∧ x i≤1)
    (limit : Tendsto x l (𝓝 xc)) (massZero : freeAxialMass xc=0) :
    Tendsto (fun i => freeAxialMass (x i)) l (𝓝 0) := by
  have boxInf {v : ℝ} (hp : 0<v) (h₁ : v≤1) : freeAxialMass v=sInf (finiteBoxCosts (freeAxialBox v 0)) :=
    axialMass_eq_inf_finite_box_cost (freeAxialData hp h₁ 0)
  apply tendsto_order.mpr
  constructor
  · intro ε negative
    filter_upwards [range] with i hi
    exact negative.trans_le (freeAxialMass_nonnegative hi.1 hi.2)
  · intro ε positive
    have low : sInf (finiteBoxCosts (freeAxialBox xc 0))<ε := by
      rwa [← boxInf hxc hxc₁,massZero]
    have existsCost : (finiteBoxCosts (freeAxialBox xc 0)).Nonempty :=
      ⟨_,1,1,Nat.one_pos,Nat.one_pos,rfl⟩
    obtain ⟨_,⟨n,r,hn,hr,rfl⟩,small⟩ := exists_lt_of_csInf_lt existsCost low
    have close := ((freeAxialBox_cost_continuousAt hxc hxc₁ 0 n r).tendsto.comp limit).eventually (gt_mem_nhds small)
    filter_upwards [range,close] with i hi hc
    exact ((boxInf hi.1 hi.2).le.trans
      (csInf_le (finiteAxialBoxCosts_bddBelow hi.1 hi.2) ⟨n,r,hn,hr,rfl⟩)).trans_lt hc

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreeCriticalMass

-- P1 SOURCE PaperA.RelayChamberThreeCubeEmbedding block
/-
module

public import PaperA.RelayChamberThreePortSymmetry
public import PaperA.IsingCertificateEmbedding

/-! Ordinary subcubes of the native 3D free cube, with all internal
bonds accounted for exactly. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical
open PaperA.FK PaperA.Ising

variable {r R : ℕ}

def offsetCubeVertex (off : Axis → ℕ) (fits : ∀ i, off i+2*r≤2*R) :
    BoxVertex r ↪ BoxVertex R where
  toFun v i := ⟨(v i).val+off i,by have := fits i; have := (v i).isLt; omega⟩
  inj' := by
    intro u v eq
    funext j
    apply Fin.ext
    have read := congrArg (fun z : BoxVertex R => (z j).val) eq
    change (u j).val+off j=(v j).val+off j at read
    omega

@[simp] theorem offsetCubeVertex_val (off : Axis → ℕ) (fits : ∀ i, off i+2*r≤2*R)
    (u : BoxVertex r) (j : Axis) : (offsetCubeVertex off fits u j).val=(u j).val+off j := rfl

theorem offsetCubeVertex_range (off : Axis → ℕ) (fits : ∀ i, off i+2*r≤2*R) (v : BoxVertex R) :
    v∈Set.range (offsetCubeVertex off fits) ↔ ∀ i, off i≤(v i).val ∧ (v i).val≤off i+2*r := by
  constructor
  · rintro ⟨u,rfl⟩ i
    have := (u i).isLt
    rw [offsetCubeVertex_val]
    omega
  · intro inside
    use fun i => ⟨(v i).val-off i,by have := inside i; omega⟩
    funext i
    apply Fin.ext
    have := inside i
    change (v i).val-off i+off i=(v i).val
    omega

def offsetCubeEdge (off : Axis → ℕ) (fits : ∀ i, off i+2*r≤2*R) : BoxBond r ↪ BoxBond R where
  toFun e := ⟨(e.val.1,offsetCubeVertex off fits e.val.2),by
    change (e.val.2 e.val.1).val+off e.val.1<2*R
    have := e.property
    have := fits e.val.1
    omega⟩
  inj' := by
    intro e f eq
    refine Subtype.ext (Prod.ext (congrArg (fun b : BoxBond R => b.val.1) eq) ?_)
    exact (offsetCubeVertex off fits).injective (congrArg (fun b : BoxBond R => b.val.2) eq)

def offsetCubeEmbedding (off : Axis → ℕ) (fits : ∀ i, off i+2*r≤2*R) :
    (boxGraph r).Embedding (boxGraph R) where
  vertex := offsetCubeVertex off fits
  edge := offsetCubeEdge off fits
  src_eq _ := rfl
  dst_eq e := by
    funext j
    apply Fin.ext
    simp only [offsetCubeVertex_val,boxGraph_dst_val]
    change (e.val.2 j).val+off j+(if j=e.val.1 then 1 else 0)=_
    omega

def offsetCubeVertices (off : Axis → ℕ) (fits : ∀ i, off i+2*r≤2*R) : Finset (BoxVertex R) :=
  Finset.univ.map (offsetCubeVertex off fits)

theorem mem_offsetCubeVertices (off : Axis → ℕ) (fits : ∀ i, off i+2*r≤2*R) (v : BoxVertex R) :
    v∈offsetCubeVertices off fits ↔ ∀ i, off i≤(v i).val ∧ (v i).val≤off i+2*r := by
  rw [← offsetCubeVertex_range off fits]
  simp [offsetCubeVertices,Set.mem_range]

theorem internalEdges_offsetCube (off : Axis → ℕ) (fits : ∀ i, off i+2*r≤2*R) :
    internalEdges (boxGraph R) (offsetCubeVertices off fits)=Finset.univ.map (offsetCubeEdge off fits) := by
  ext e
  constructor
  · intro hit
    simp only [internalEdges,Finset.mem_filter,Finset.mem_univ,true_and] at hit
    obtain ⟨s,t⟩ := hit
    have start := (mem_offsetCubeVertices off fits ((boxGraph R).src e)).mp s
    have finish := (mem_offsetCubeVertices off fits ((boxGraph R).dst e)).mp t
    obtain ⟨v,hv⟩ := (offsetCubeVertex_range off fits ((boxGraph R).src e)).mpr start
    have read := congrArg (fun v : BoxVertex R => (v e.val.1).val) hv
    have cap := (finish e.val.1).2
    rw [boxGraph_dst_val,ite_eq_left rfl] at cap
    change (v e.val.1).val+off e.val.1=(e.val.2 e.val.1).val at read
    have fit : (v e.val.1).val<2*r := by omega
    refine Finset.mem_map.mpr ⟨⟨(e.val.1,v),fit⟩,Finset.mem_univ _,?_⟩
    exact Subtype.ext (Prod.ext rfl hv)
  · intro h
    obtain ⟨e,_,rfl⟩ := Finset.mem_map.mp h
    let i := offsetCubeEmbedding off fits
    change i.edge e∈internalEdges (boxGraph R) (offsetCubeVertices off fits)
    simp only [internalEdges,Finset.mem_filter,Finset.mem_univ,true_and]
    rw [i.src_eq,i.dst_eq]
    exact ⟨Finset.mem_map_of_mem i.vertex (Finset.mem_univ _),
      Finset.mem_map_of_mem i.vertex (Finset.mem_univ _)⟩

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreeCubeEmbedding

-- P1 SOURCE PaperA.RelayChamberThreeCubeExits block
/-
module

public import PaperA.RelayChamberThreeCubeEmbedding

/-! The three-dimensional modified Simon coefficient in the cube
one radius larger. Each outgoing edge is indexed by its interior face. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.Ising

variable {R : ℕ}

abbrev CubeFacePoint (R : ℕ) (d : Axis) (b : Bool) :=
  {u : BoxVertex R // (u d).val=(if b then 2*R else 0)}

abbrev CubeExit (R : ℕ) := Σ d : Axis, Σ b : Bool, CubeFacePoint R d b

def cubeShellEmbedding (R : ℕ) : (boxGraph R).Embedding (boxGraph (R+1)) :=
  offsetCubeEmbedding (fun _ => 1) (fun _ => by omega)

def cubeInterior (R : ℕ) : Finset (BoxVertex (R+1)) :=
  offsetCubeVertices (r:=R) (R:=R+1) (fun _ => 1) (fun _ => by omega)

theorem mem_cubeInterior (v : BoxVertex (R+1)) :
    v∈cubeInterior R ↔ ∀ i, 1≤(v i).val ∧ (v i).val≤2*R+1 := by
  simpa only [cubeInterior,add_comm 1] using
    (mem_offsetCubeVertices (r:=R) (R:=R+1) (fun _ => 1) (fun _ => by omega) v)

@[simp] theorem cubeShellEmbedding_center (R : ℕ) :
    (cubeShellEmbedding R).vertex (cubeCenter R)=cubeCenter (R+1) := rfl

def exitInside (a : CubeExit R) : BoxVertex (R+1) :=
  (cubeShellEmbedding R).vertex a.2.2.val

def exitOutside (a : CubeExit R) : BoxVertex (R+1) :=
  Function.update (exitInside a) a.1 ⟨if a.2.1 then 2*(R+1) else 0,by split <;> omega⟩

def exitBond (a : CubeExit R) : BoxBond (R+1) :=
  ⟨(a.1,if a.2.1 then exitInside a else exitOutside a),by
    have read : (exitInside a a.1).val=(a.2.2.val a.1).val+1 := rfl
    have face := a.2.2.property
    by_cases turn : a.2.1=true
    · simp only [turn,ite_true] at face ⊢
      omega
    · simp [turn,exitOutside]⟩

def exitTriple (a : CubeExit R) : BoxBond (R+1) × BoxVertex (R+1) × BoxVertex (R+1) :=
  (exitBond a,exitInside a,exitOutside a)

private theorem exitOutside_val (a : CubeExit R) :
    (exitOutside a a.1).val=(if a.2.1 then 2*(R+1) else 0) := by
  simp [exitOutside]

theorem exitTriple_crosses (a : CubeExit R) :
    Crosses (boxGraph (R+1)) (cubeInterior R) (exitBond a) (exitInside a) (exitOutside a) := by
  refine ⟨Finset.mem_map_of_mem (cubeShellEmbedding R).vertex (Finset.mem_univ _),?_,?_⟩
  · intro inside
    have cap := (mem_cubeInterior _).mp inside a.1
    rw [exitOutside_val] at cap
    split at cap <;> omega
  · have step := a.2.2.property
    have valInside (j : Axis) : (exitInside a j).val = (a.2.2.val j).val + 1 := rfl
    by_cases b : a.2.1=true
    · left
      refine ⟨by simp [boxGraph,exitBond,b],?_⟩
      funext j
      apply Fin.ext
      rw [boxGraph_dst_val]
      change ((if a.2.1 then exitInside a else exitOutside a) j).val+
        (if j=a.1 then 1 else 0)=_
      simp only [b,ite_true]
      by_cases axis : j=a.1
      · subst j
        have out := exitOutside_val a
        simp only [b,ite_true] at step out
        rw [ite_eq_left rfl,valInside,out]
        omega
      · simp [exitOutside,axis]
    · right
      refine ⟨by simp [boxGraph,exitBond,b],?_⟩
      funext j
      apply Fin.ext
      rw [boxGraph_dst_val]
      change ((if a.2.1 then exitInside a else exitOutside a) j).val+
        (if j=a.1 then 1 else 0)=_
      simp only [b,ite_false]
      by_cases axis : j=a.1
      · subst j
        have out : (exitOutside a a.1).val=0 := by simpa [b] using exitOutside_val a
        have first : (a.2.2.val a.1).val=0 := by simpa [b] using step
        simp [out,valInside,first,b]
      · simp [exitOutside,axis]

theorem exitTriple_injective (R : ℕ) : Function.Injective (exitTriple (R:=R)) := by
  rintro ⟨d,b,u⟩ ⟨e,c,v⟩ eq
  have axes : d=e := congrArg (fun p : BoxBond (R+1) × BoxVertex (R+1) × BoxVertex (R+1) => p.1.val.1) eq
  subst e
  have outside : exitOutside (R:=R) ⟨d,b,u⟩=exitOutside (R:=R) ⟨d,c,v⟩ :=
    congrArg (fun p => p.2.2) eq
  have res := congrArg (fun p : BoxVertex (R+1) => (p d).val) outside
  change (exitOutside (R:=R) ⟨d,b,u⟩ d).val=(exitOutside (R:=R) ⟨d,c,v⟩ d).val at res
  rw [exitOutside_val,exitOutside_val] at res
  have sides : b=c := by
    change (if b then 2*(R+1) else 0)=(if c then 2*(R+1) else 0) at res
    cases b <;> cases c <;> simp at res ⊢ <;> omega
  subst c
  have same : u=v := Subtype.ext ((cubeShellEmbedding R).vertex.injective (congrArg (fun p => p.2.1) eq))
  subst v
  rfl

theorem exists_exitTriple_of_crosses {e : BoxBond (R+1)} {u v : BoxVertex (R+1)}
    (h : Crosses (boxGraph (R+1)) (cubeInterior R) e u v) : (e,u,v)∈Set.range (exitTriple (R:=R)) := by
  let d := e.val.1
  have inside := (mem_cubeInterior u).mp h.1
  have outside := h.2.1
  obtain ⟨a,_,ha⟩ := Finset.mem_map.mp h.1
  change (cubeShellEmbedding R).vertex a=u at ha
  have atAxis : (u d).val=(a d).val+1 := by rw [← ha]; rfl
  have ub := (inside d).2
  have lb := (inside d).1
  rcases h.2.2 with ⟨source,target⟩ | ⟨source,target⟩
  · have step (j : Axis) : (v j).val=(u j).val+(if j=d then 1 else 0) := by
      rw [← source,← target,boxGraph_dst_val]
      rfl
    have top : (a d).val=2*R := by
      by_contra miss
      apply outside
      apply (mem_cubeInterior v).mpr
      intro j
      have idx := inside j
      by_cases hit : j=d
      · subst j
        have read : (v d).val=(u d).val+1 := by simpa using step d
        rw [read]
        omega
      · rw [step j,ite_eq_right hit,add_zero]
        exact idx
    let p : CubeExit R := ⟨d,true,⟨a,top⟩⟩
    refine ⟨p,?_⟩
    have edge : exitBond p=e := Subtype.ext (Prod.ext rfl (ha.trans source.symm))
    have A : exitInside p=u := ha
    have B : exitOutside p=v := by
      change Function.update (exitInside p) d _=_
      rw [A]
      funext j
      apply Fin.ext
      by_cases hit : j=d
      · subst j
        have read : (v d).val=(u d).val+1 := by simpa using step d
        rw [Function.update_self]
        change 2*(R+1)=(v d).val
        omega
      · rw [Function.update_of_ne hit,step,ite_eq_right hit,add_zero]
    exact Prod.ext edge (Prod.ext A B)
  · have step (j : Axis) : (u j).val=(v j).val+(if j=d then 1 else 0) := by
      rw [← source,← target,boxGraph_dst_val]
      rfl
    have bottom : (a d).val=0 := by
      by_contra miss
      apply outside
      apply (mem_cubeInterior v).mpr
      intro j
      have read := step j
      have bounds := inside j
      by_cases hit : j=d
      · subst j
        have axial : (u d).val=(v d).val+1 := by simpa using step d
        omega
      · simp only [ite_eq_right hit,add_zero] at read
        omega
    let p : CubeExit R := ⟨d,false,⟨a,bottom⟩⟩
    have A : exitInside p=u := ha
    have B : exitOutside p=v := by
      change Function.update (exitInside p) d _=_
      rw [A]
      funext j
      apply Fin.ext
      have read := step j
      by_cases hit : j=d
      · subst j
        rw [Function.update_self]
        have axial : (u d).val=(v d).val+1 := by simpa using step d
        change 0=(v d).val
        omega
      · rw [Function.update_of_ne hit]
        simpa only [ite_eq_right hit,add_zero] using read
    have edge : exitBond p=e := Subtype.ext (Prod.ext rfl (B.trans source.symm))
    exact ⟨p,Prod.ext edge (Prod.ext A B)⟩

def faceVertexEquiv (R : ℕ) (d : Axis) (b : Bool) :
    CubeFacePoint R d b ≃ ({j : Axis // j≠d} → Fin (2*R+1)) where
  toFun v j := v.val j.val
  invFun v := ⟨fun j => if h : j=d then ⟨if b then 2*R else 0,by cases b <;> simp⟩
      else v ⟨j,h⟩,by simp⟩
  left_inv v := by
    apply Subtype.ext
    funext j
    by_cases hj : j=d
    · subst j
      apply Fin.ext
      simp [v.property]
    · simp [hj]
  right_inv v := by
    funext j
    simp [j.property]

theorem cubeExit_card (R : ℕ) : Fintype.card (CubeExit R)=6*(2*R+1)^2 := by
  have axes (d : Axis) : Fintype.card {i : Axis // i≠d}=2 := by
    rw [Fintype.card_subtype_compl (fun i : Axis => i=d)]
    simp [Axis]
  have face (d : Axis) (b : Bool) : Fintype.card (CubeFacePoint R d b)=(2*R+1)^2 := by
    rw [Fintype.card_congr (faceVertexEquiv R d b),Fintype.card_fun,Fintype.card_fin,axes]
  simp only [CubeExit,Fintype.card_sigma,face,Finset.sum_const,Finset.card_univ,Fintype.card_bool,
    nsmul_eq_mul,Axis,Fintype.card_fin]
  ring

def cubeExitCoefficient (x : ℝ) (R : ℕ) : ℝ :=
  ∑ a : CubeExit R, x*sourceCorrelation (boxGraph R) (fun _ => x) (cubeCenter R) a.2.2.val

theorem cubeExitCoefficient_eq_exitWeight (x : ℝ) (R : ℕ) :
    (∑ j, exitWeight (boxGraph (R+1)) (fun _ => x) (cubeInterior R) (cubeCenter (R+1)) j)=
      cubeExitCoefficient x R := by
  symm
  unfold cubeExitCoefficient
  apply Fintype.sum_of_injective (exitTriple (R:=R)) (exitTriple_injective R)
  · rintro ⟨e,u,v⟩ off
    have miss : ¬ Crosses (boxGraph (R+1)) (cubeInterior R) e u v :=
      fun h => off (exists_exitTriple_of_crosses h)
    simp [exitWeight,miss]
  · intro a
    change _ = if Crosses (boxGraph (R+1)) (cubeInterior R) (exitBond a) (exitInside a) (exitOutside a)
      then x*sourceCorrelationOn (boxGraph (R+1)) (fun _ => x)
        (internalEdges (boxGraph (R+1)) (cubeInterior R)) (cubeCenter (R+1)) (exitInside a) else 0
    rw [ite_eq_left (exitTriple_crosses a)]
    have read := (cubeShellEmbedding R).sourceCorrelationOn_map (fun _ => x) Finset.univ
      (cubeCenter R) a.2.2.val
    rw [cubeShellEmbedding_center,sourceCorrelationOn_univ] at read
    have edges : internalEdges (boxGraph (R+1)) (cubeInterior R)=Finset.univ.map (cubeShellEmbedding R).edge :=
      internalEdges_offsetCube (r:=R) (R:=R+1) (fun _ => 1) (fun _ => by omega)
    rw [edges]
    exact (congrArg (x*·) read).symm

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreeCubeExits

-- P1 SOURCE PaperA.RelayChamberThreeCylinder block
/-
module

public import PaperA.RelayChamberThreeSyndrome
public import PaperA.RelayChamberCylinderExact

/-! A three-dimensional native pair cylinder with one periodic direction
has trivial second homology. The fourth coordinate used in the proof
is a singleton, so the resulting filling stays in the original cylinder. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.Cubical.Grid Tile PaperA.FK PaperA.Ising

variable {L : ℕ} [NeZero L]

private def singletonArc (L : ℕ) [NeZero L] : Arc L :=
  ⟨0,0,Nat.pos_of_ne_zero (NeZero.ne L)⟩

private theorem singletonArc_only_vertex (t : Tile L) (h : insideTile (singletonArc L) t) :
    t = vertex 0 := by
  cases t with
  | vertex v =>
    change (v-0).val ≤ 0 at h
    have zero : v.val = 0 := by simpa using h
    exact congrArg vertex (Fin.ext (zero.trans (Fin.val_zero _).symm))
  | edge x =>
    change (x-0).val+1 ≤ 0 at h
    omega

/-- An elementary cube filling supported in the same one-periodic cylinder. -/
theorem cylinder_closed_faces_bound (B : Axis → Option (Arc L)) (axis : Axis)
    (periodic : ∀ i, B i = none → i = axis) {C : Chain (Word L 3)}
    (localFace : C ∈ productChains B 2) (closed : d 3 C = 0) :
    ∃ G ∈ productChains B 3, d 3 G = C := by
  let B4 : Fin 4 → Option (Arc L) := Fin.cons (some (singletonArc L)) B
  have periodic4 (i : Fin 4) (h : B4 i = none) : i = axis.succ := by
    refine Fin.cases ?_ (fun j hj => congrArg Fin.succ (periodic j hj)) i h
    intro impossible
    change some (singletonArc L) = none at impossible
    contradiction
  let c4 := cons (vertex (0 : Fin L)) C
  have local4 : c4 ∈ productChains B4 2 := by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hv)
    obtain ⟨inside,degreeTwo⟩ := localFace hw
    exact ⟨⟨by simp [insideAxis,insideTile,Arc.contains,B4,singletonArc],inside⟩,degreeTwo⟩
  have closed4 : d 4 c4 = 0 := by
    change d 4 (cons (vertex (0 : Fin L)) C) = 0
    rw [d_vertex,closed,map_zero]
  obtain ⟨G,localG,boundary⟩ := PaperA.Relay.Tube.chamberProduct_closed_faces_bound B4 axis.succ
    periodic4 local4 closed4
  let G3 := recode (Prod.snd : Word L 4 → Word L 3) G
  have fromSingleton {z : Word L 4} (hz : z ∈ G.support) : z.1 = vertex 0 :=
    singletonArc_only_vertex z.1 (localG hz).1.1
  have liftBack : cons (vertex (0 : Fin L)) G3 = G := by
    apply on_support ((cons (vertex (0 : Fin L))).comp (recode Prod.snd)) LinearMap.id G
    intro z hz
    rw [LinearMap.comp_apply,recode_atom,cons_atom,LinearMap.id_apply]
    exact congrArg atom (Prod.ext (fromSingleton hz).symm rfl)
  refine ⟨G3,?_,?_⟩
  · intro w hw
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
    obtain ⟨inside,degreeThree⟩ := localG hz
    refine ⟨inside.2,?_⟩
    obtain ⟨t,z⟩ := z
    have shape : t = vertex 0 := fromSingleton hz
    subst t
    exact degreeThree
  · have inject : Function.Injective (cons (n:=3) (vertex (0 : Fin L))) :=
      Finsupp.mapDomain_injective (Prod.mk_right_injective _)
    apply inject
    rw [← d_vertex,liftBack,boundary]

theorem cylinder_cycleClass_zero (B : Axis → Option (Arc L)) (axis : Axis)
    (periodic : ∀ i, B i = none → i = axis) (C : twoCycles L)
    (localFace : C.val ∈ productChains B 2) : (twoBoundaries L).mkQ C = 0 := by
  obtain ⟨G,localG,boundary⟩ := cylinder_closed_faces_bound B axis periodic localFace C.property.2
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  change ∃ v : grade (L:=L) (n:=3) 3, d 3 v.val = C.val
  exact ⟨⟨G,fun w hw => (localG hw).2⟩,boundary⟩

/-- If the closed bridge and reference-strip chains differ only within
the pair cylinder, their characters agree. -/
theorem cylinder_cycleClass_eq_reference (B : Axis → Option (Arc L)) (axis : Axis)
    (periodic : ∀ i, B i = none → i = axis) (bridge ref : twoCycles L)
    (localDifference : (bridge+ref).val ∈ productChains B 2) :
    (twoBoundaries L).mkQ bridge = (twoBoundaries L).mkQ ref := by
  have result := cylinder_cycleClass_zero B axis periodic (bridge+ref) localDifference
  rwa [map_add,add_eq_zero_iff_eq_neg,ZModModule.neg_eq_self] at result

/-- A bridge chain and a proposed reference strip with matching boundary
can be exchanged inside their cylinder by an elementary cube boundary. -/
theorem cylinder_relative_faces_bound (B : Axis → Option (Arc L)) (axis : Axis)
    (periodic : ∀ i, B i = none → i = axis) (bridge ref : Chain (Word L 3))
    (sameBoundary : d 3 bridge = d 3 ref) (localDifference : bridge+ref ∈ productChains B 2) :
    ∃ G ∈ productChains B 3, d 3 G = bridge+ref := by
  exact cylinder_closed_faces_bound B axis periodic localDifference
    (by rw [map_add,sameBoundary,ZModModule.add_self])

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreeCylinder

-- P1 SOURCE PaperA.RelayChamberThreeCylinderMask block
/-
module

public import PaperA.RelayChamberThreeCylinderSlice
public import PaperA.RelayChamberThreeLocalWords

/-! Mask parity and winding are unchanged by placing the native
three-dimensional cylinder in the singleton-coordinate section. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.FK.Torus.IsingGeometry
open PaperA.Ising PaperA.Ising.StaticWinding

variable {L : ℕ} [NeZero L]

theorem padBond_anchor (hL : 5 ≤ L) (e : Bond L) :
    bondAnchor (padBond hL e) = (e.1.succ,padVertex e.2) :=
  bondAnchor_bondOfAnchor hL _ _

private theorem incidence_on_mask {V E : Type*} [Fintype E] (G : Graph V E)
    (A : Finset E) (x : V) :
    (incident G).mulVecLin (edgeBits A) x = ∑ e ∈ A, incident G x e := by
  change (∑ e : E, incident G x e * edgeBits A e) = _
  rw [← Finset.sum_subset (Finset.subset_univ A) (f := fun e => incident G x e * edgeBits A e)]
  · exact Finset.sum_congr rfl (fun e he => by simp [edgeBits,he])
  · intro e _ off
    simp [edgeBits,off]

private theorem incidence_pad (hL : 5 ≤ L) (e : Bond L) (x : PaperA.Cubical.Vertex L) :
    incident (PaperA.FK.Torus.graph L) x (padBond hL e) =
      (if x = padVertex ((graph L).src e) then 1 else 0) +
      (if x = padVertex ((graph L).dst e) then 1 else 0) := by
  rcases padBond_oriented hL e with ⟨a,b⟩ | ⟨a,b⟩
  · simp only [incident,a,b]
  · simp only [incident,a,b,add_comm]

theorem padBond_even_mask (hL : 5 ≤ L) (E : Finset (Bond L)) (closed : even (graph L) (edgeBits E)) :
    even (PaperA.FK.Torus.graph L) (edgeBits (E.map (padBond hL))) := by
  rw [even]
  ext x
  rw [incidence_on_mask,Finset.sum_map]
  by_cases flat : x 0 = 0
  · let u := dropVertex x
    have eq : padVertex u = x := padVertex_dropVertex x flat
    rw [← eq]
    have coeff (e : Bond L) :
        incident (PaperA.FK.Torus.graph L) (padVertex u) (padBond hL e) = incident (graph L) u e := by
      rw [incidence_pad]
      simp only [incident,padVertex_injective.eq_iff]
      split_ifs <;> rfl
    rw [Finset.sum_congr rfl (fun e _ => coeff e),← incidence_on_mask,closed]
    rfl
  · have zero (u : Vertex L) : x ≠ padVertex u := by
      intro eq
      apply flat
      rw [eq]
      simp [padVertex]
    simp only [incidence_pad,zero,ite_false,add_zero,Finset.sum_const_zero,Pi.zero_apply]

theorem cutValue_padBond (hL : 5 ≤ L) (d : Axis) (e : Bond L) :
    cutValue d.succ (padBond hL e).val = winding L (atom (bondWord e)) d := by
  rw [winding_bond]
  obtain ⟨i,x⟩ := e
  by_cases axis : i=d
  · subst i
    have read := anchor_bond_cut_zero_iff_nonwrap hL d.succ (padVertex x)
    change cutValue d.succ (padBond hL (d,x)).val = 0 ↔
      ((padVertex x) d.succ).val+1<L at read
    have hpos : (padVertex x) d.succ = x d := by simp [padVertex]
    rw [hpos] at read
    by_cases last : (x d).val+1=L
    · have nonzero : cutValue d.succ (padBond hL (d,x)).val ≠ 0 :=
        fun z => (Nat.ne_of_lt (read.mp z)) last
      have one : cutValue d.succ (padBond hL (d,x)).val = 1 :=
        (by decide : ∀ b : Bit, b ≠ 0 → b=1) _ nonzero
      simpa only [last,eq_self,ite_true,and_self] using one
    · have lt : (x d).val+1<L := by have := (x d).isLt; omega
      simpa only [last,eq_self,true_and,ite_false] using read.mpr lt
  · have dir : d.succ ≠ i.succ := fun eq => axis ((Fin.succ_injective _ eq).symm)
    change cutValue d.succ (bondOfAnchor hL i.succ (padVertex x)).val =
      (if i=d ∧ (x i).val+1=L then 1 else 0)
    simp [cutValue,bondOfAnchor,axis]

private theorem winding4_on_mask (A : Finset (PaperA.FK.Torus.Bond L)) (i : Fin 4) :
    PaperA.FK.Torus.h (edgeBits A) i = ∑ e ∈ A, cutValue i e.val := by
  change PaperA.Cubical.winding i (PaperA.FK.Torus.edgeEncoding (edgeBits A)) = _
  simp [PaperA.FK.Torus.edgeEncoding,Fintype.linearCombination_apply,edgeBits,PaperA.Cubical.winding,atom]

private theorem winding3_on_mask (A : Finset (Bond L)) (d : Axis) :
    winding L (bondChain L (bondMask A)) d = ∑ e ∈ A, winding L (atom (bondWord e)) d := by
  simp only [bondMask,map_sum,Finset.sum_apply,bondChain,recode_atom]

theorem padBond_winding_mask (hL : 5 ≤ L) (E : Finset (Bond L)) (d : Axis) :
    PaperA.FK.Torus.h (edgeBits (E.map (padBond hL))) d.succ = winding L (bondChain L (bondMask E)) d := by
  rw [winding4_on_mask,winding3_on_mask,Finset.sum_map]
  exact Finset.sum_congr rfl (fun e _ => cutValue_padBond hL d e)

theorem padded_walkBits_drop (hL : 5 ≤ L) (d : Axis) (B : Axis → Arc L)
    (word : List (PaperA.FK.Torus.Bond L))
    (inside : ∀ e ∈ word, e ∈ PaperA.Relay.Tube.chamberPairCylinderBonds d.succ (padCylinderArc B))
    (e : Bond L) : walkBits (word.map dropBond) e = walkBits word (padBond hL e) := by
  induction word with
  | nil => rfl
  | cons a word ih =>
    have round := padBond_dropBond_of_cylinder hL d B (inside a List.mem_cons_self)
    have matchEdge : e = dropBond a ↔ padBond hL e = a := by
      constructor
      · intro same
        rw [same,round]
      · intro same
        exact (dropBond_padBond hL e).symm.trans (congrArg dropBond same)
    rw [List.map_cons,walkBits_cons,walkBits_cons,Pi.add_apply,Pi.add_apply,
      ih (fun b hb => inside b (List.mem_cons_of_mem _ hb))]
    simp only [edgeBits,Finset.mem_singleton,matchEdge]

theorem padded_edgeBits_map (hL : 5 ≤ L) (A : Finset (Bond L)) (e : Bond L) :
    edgeBits (A.map (padBond hL)) (padBond hL e) = edgeBits A e := by
  simp only [edgeBits,Finset.mem_map,EmbeddingLike.apply_eq_iff_eq,
    exists_eq_right]
  split_ifs <;> rfl

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreeCylinderMask

-- P1 SOURCE PaperA.RelayChamberThreeCylinderSlice block
/-
module

public import PaperA.RelayChamberThreeWindingLift
public import PaperA.RelayChamberCylinderSupport
public import PaperA.IsingStaticCoverCut

/-! The three-dimensional pair cylinder is the singleton-coordinate
section of the physical four-dimensional pair cylinder. This
identification uses positive bond anchors, including the seam. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.FK.Torus.IsingGeometry
open PaperA.Ising.Torus PaperA.Ising.StaticWinding PaperA.Relay.Marked

variable {L : ℕ} [NeZero L]

def pairCylinder (d : Axis) (B : Axis → Arc L) : Set (Vertex L) :=
  {u | ∀ i ≠ d, (B i).contains (u i)}

def pairCylinderBonds (d : Axis) (B : Axis → Arc L) : Finset (Bond L) :=
  Finset.univ.filter (Inside (graph L) (pairCylinder d B))

theorem mem_pairCylinderBonds {d : Axis} {B : Axis → Arc L} {e : Bond L} :
    e ∈ pairCylinderBonds d B ↔
      (graph L).src e ∈ pairCylinder d B ∧ (graph L).dst e ∈ pairCylinder d B := by
  simp [pairCylinderBonds,Inside]

def padCylinderArc (B : Axis → Arc L) : Fin 4 → Arc L :=
  Fin.cons ⟨0,0,Nat.pos_of_ne_zero (NeZero.ne L)⟩ B

def padVertex (u : Vertex L) : PaperA.Cubical.Vertex L := Fin.cons 0 u

def dropVertex (x : PaperA.Cubical.Vertex L) : Vertex L := Fin.tail x

theorem dropVertex_padVertex (u : Vertex L) : dropVertex (padVertex u) = u := by
  funext i
  simp [dropVertex,padVertex]

theorem padVertex_dropVertex (x : PaperA.Cubical.Vertex L) (h : x 0 = 0) :
    padVertex (dropVertex x) = x := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [padVertex] using h.symm
  · rfl

theorem padVertex_injective : Function.Injective (padVertex (L:=L)) := by
  intro u v eq
  simpa only [dropVertex_padVertex] using congrArg dropVertex eq

def dropAxis (i : Fin 4) : Axis := ⟨i.val-1,by have := i.isLt; omega⟩

theorem dropAxis_succ (i : Axis) : dropAxis i.succ = i := by
  apply Fin.ext
  simp [dropAxis]

theorem succ_dropAxis (i : Fin 4) (h : i ≠ 0) : (dropAxis i).succ = i := by
  refine Fin.cases (fun no => (no rfl).elim) (fun j _ => congrArg Fin.succ (dropAxis_succ j)) i h

theorem padVertex_forward (u : Vertex L) (i : Axis) :
    forwardVertex i.succ (padVertex u) = padVertex (shift u i) := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [forwardVertex,padVertex,Function.update_of_ne (Fin.succ_ne_zero i).symm]
  · by_cases eq : k = i
    · subst k
      simp [forwardVertex,padVertex,shift]
    · have ne : k.succ ≠ i.succ := fun h => eq (Fin.succ_injective _ h)
      simp [forwardVertex,padVertex,shift,eq,ne]

def padBond (hL : 5 ≤ L) : Bond L ↪ PaperA.FK.Torus.Bond L where
  toFun e := bondOfAnchor hL e.1.succ (padVertex e.2)
  inj' := by
    intro e f eq
    have same := congrArg bondAnchor eq
    simp only [bondAnchor_bondOfAnchor] at same
    exact Prod.ext (Fin.succ_injective _ (congrArg Prod.fst same))
      (padVertex_injective (congrArg Prod.snd same))

def dropBond (e : PaperA.FK.Torus.Bond L) : Bond L :=
  (dropAxis (bondAnchor e).1,dropVertex (bondAnchor e).2)

theorem dropBond_padBond (hL : 5 ≤ L) (e : Bond L) : dropBond (padBond hL e) = e := by
  change (dropAxis (bondAnchor (bondOfAnchor hL e.1.succ (padVertex e.2))).1,
    dropVertex (bondAnchor (bondOfAnchor hL e.1.succ (padVertex e.2))).2) = e
  rw [bondAnchor_bondOfAnchor,dropAxis_succ,dropVertex_padVertex]

theorem padBond_oriented (hL : 5 ≤ L) (e : Bond L) :
    OrientedEnds (PaperA.FK.Torus.graph L) (padBond hL e)
      (padVertex ((graph L).src e)) (padVertex ((graph L).dst e)) := by
  change OrientedEnds (PaperA.FK.Torus.graph L) (bondOfAnchor hL e.1.succ (padVertex e.2))
    (padVertex e.2) (padVertex (shift e.2 e.1))
  rw [← padVertex_forward]
  exact anchoredBond_ends hL _ _

theorem padBond_map_ends (hL : 5 ≤ L) {e : Bond L} {u v : Vertex L}
    (ends : OrientedEnds (graph L) e u v) :
    OrientedEnds (PaperA.FK.Torus.graph L) (padBond hL e) (padVertex u) (padVertex v) := by
  rcases ends with ⟨hu,hv⟩ | ⟨hu,hv⟩
  · rw [← hu,← hv]
    exact padBond_oriented hL e
  · rw [← hu,← hv]
    exact (padBond_oriented hL e).symm

theorem paddedCylinder_vertex_iff (d : Axis) (B : Axis → Arc L) (x : PaperA.Cubical.Vertex L) :
    x ∈ PaperA.Relay.Tube.chamberPairCylinder d.succ (padCylinderArc B) ↔
      x 0 = 0 ∧ dropVertex x ∈ pairCylinder d B := by
  constructor
  · intro inside
    have flat := inside 0 (Fin.succ_ne_zero _).symm
    change ((x 0)-0).val ≤ 0 at flat
    refine ⟨Fin.ext (by simpa using flat),?_⟩
    intro i hi
    have two := inside i.succ (fun eq => hi (Fin.succ_injective _ eq))
    simpa [padCylinderArc,dropVertex,Fin.tail] using two
  · rintro ⟨flat,inside⟩ i
    refine Fin.cases ?_ (fun j => ?_) i
    · intro _
      change ((x 0)-0).val ≤ 0
      simp [flat]
    · intro hi
      have three := inside j (fun eq => hi (congrArg Fin.succ eq))
      simpa [padCylinderArc,dropVertex,Fin.tail] using three

theorem padVertex_inCylinder (d : Axis) (B : Axis → Arc L) {u : Vertex L}
    (inside : u ∈ pairCylinder d B) :
    padVertex u ∈ PaperA.Relay.Tube.chamberPairCylinder d.succ (padCylinderArc B) := by
  apply (paddedCylinder_vertex_iff d B _).mpr
  exact ⟨by simp [padVertex],by simpa only [dropVertex_padVertex] using inside⟩

theorem padBond_inCylinder (hL : 5 ≤ L) (d : Axis) (B : Axis → Arc L) {e : Bond L}
    (inside : e ∈ pairCylinderBonds d B) :
    padBond hL e ∈ PaperA.Relay.Tube.chamberPairCylinderBonds d.succ (padCylinderArc B) := by
  obtain ⟨hs,ht⟩ := mem_pairCylinderBonds.mp inside
  apply (PaperA.Relay.Tube.chamberPairCylinderBonds_iff _ _ _).mpr
  rcases padBond_oriented hL e with ⟨u,v⟩ | ⟨u,v⟩
  · exact ⟨u.symm ▸ padVertex_inCylinder d B hs,v.symm ▸ padVertex_inCylinder d B ht⟩
  · exact ⟨u.symm ▸ padVertex_inCylinder d B ht,v.symm ▸ padVertex_inCylinder d B hs⟩

theorem padBond_dropBond_of_cylinder (hL : 5 ≤ L) (d : Axis) (B : Axis → Arc L)
    {e : PaperA.FK.Torus.Bond L}
    (inside : e ∈ PaperA.Relay.Tube.chamberPairCylinderBonds d.succ (padCylinderArc B)) :
    padBond hL (dropBond e) = e := by
  let a := (bondAnchor e).2
  let i := (bondAnchor e).1
  obtain ⟨start,finish⟩ := PaperA.Relay.Scan.physical_anchor_endpoints hL e
    ((PaperA.Relay.Tube.chamberPairCylinderBonds_iff _ _ _).mp inside)
  have flat := ((paddedCylinder_vertex_iff d B a).mp start).1
  have flat' := ((paddedCylinder_vertex_iff d B (forwardVertex i a)).mp finish).1
  have nz : i ≠ 0 := by
    intro eq
    have impos : (1 : Fin L) = 0 := by simpa [forwardVertex,eq,flat] using flat'
    have h := congrArg Fin.val impos
    rw [Fin.val_one',Nat.mod_eq_of_lt (by omega : 1<L)] at h
    simp at h
  change bondOfAnchor hL (dropAxis i).succ (padVertex (dropVertex a)) = e
  rw [succ_dropAxis i nz,padVertex_dropVertex a flat]
  exact bondOfAnchor_bondAnchor hL e

theorem dropBond_inCylinder (hL : 5 ≤ L) (d : Axis) (B : Axis → Arc L)
    {e : PaperA.FK.Torus.Bond L}
    (inside : e ∈ PaperA.Relay.Tube.chamberPairCylinderBonds d.succ (padCylinderArc B)) :
    dropBond e ∈ pairCylinderBonds d B := by
  obtain ⟨hs,ht⟩ := PaperA.Relay.Tube.chamberPairCylinder_bond_endpoints _ _ _ inside
  have id := padBond_dropBond_of_cylinder hL d B inside
  have ends := padBond_oriented hL (dropBond e)
  rw [id] at ends
  apply mem_pairCylinderBonds.mpr
  rcases ends with ⟨a,b⟩ | ⟨a,b⟩
  · have x := ((paddedCylinder_vertex_iff d B (padVertex ((graph L).src (dropBond e)))).mp (a ▸ hs)).2
    have y := ((paddedCylinder_vertex_iff d B (padVertex ((graph L).dst (dropBond e)))).mp (b ▸ ht)).2
    simpa only [dropVertex_padVertex] using And.intro x y
  · have x := ((paddedCylinder_vertex_iff d B (padVertex ((graph L).src (dropBond e)))).mp (b ▸ ht)).2
    have y := ((paddedCylinder_vertex_iff d B (padVertex ((graph L).dst (dropBond e)))).mp (a ▸ hs)).2
    simpa only [dropVertex_padVertex] using And.intro x y

theorem padCylinder_room (hL : 5 ≤ L) (d : Axis) (B : Axis → Arc L)
    (room : ∀ i ≠ d, (B i).width+1 < L) :
    ∀ j ≠ d.succ, (padCylinderArc B j).width+1 < L := by
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · intro _
    change 0+1<L
    omega
  · intro hi
    exact room i (fun eq => hi (congrArg Fin.succ eq))

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreeCylinderSlice

-- P1 SOURCE PaperA.RelayChamberThreeCylinderWalk block
/-
module

public import PaperA.RelayChamberThreeCylinderMask
public import PaperA.RelayChamberBridgeJobPlan

/-! Project a scheduled cylinder walk into the three-dimensional native
graph, preserving each signed sheet crossing in the retained axes. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical Fin.IntCast
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.FK.Torus.IsingGeometry
open PaperA.Ising.Torus PaperA.Ising.StaticWinding PaperA.Relay

variable {L : ℕ} [NeZero L]

private theorem padBond_endpoints_ne (hL : 5 ≤ L) (e : Bond L) :
    padVertex ((graph L).src e) ≠ padVertex ((graph L).dst e) := by
  intro eq
  have atAxis := congrFun (padVertex_injective eq) e.1
  change e.2 e.1 = shift e.2 e.1 e.1 at atAxis
  rw [show shift e.2 e.1 e.1 = e.2 e.1+1 by simp [shift]] at atAxis
  have zero : (0 : Fin L) = 1 := add_left_cancel (by simpa only [add_zero] using atAxis)
  have impossible := congrArg Fin.val zero
  rw [Fin.val_one',Nat.mod_eq_of_lt (by omega : 1<L)] at impossible
  simp at impossible

private theorem padded_end_cases (hL : 5 ≤ L) (r : Bond L) {u v : PaperA.Cubical.Vertex L}
    (ends : OrientedEnds (PaperA.FK.Torus.graph L) (padBond hL r) u v) :
    (u = padVertex ((graph L).src r) ∧ v = padVertex ((graph L).dst r)) ∨
    (u = padVertex ((graph L).dst r) ∧ v = padVertex ((graph L).src r)) := by
  rcases padBond_oriented hL r with ⟨a,b⟩ | ⟨a,b⟩ <;> rcases ends with ⟨s,t⟩ | ⟨s,t⟩
  · exact .inl ⟨s.symm.trans a,t.symm.trans b⟩
  · exact .inr ⟨t.symm.trans b,s.symm.trans a⟩
  · exact .inr ⟨s.symm.trans a,t.symm.trans b⟩
  · exact .inl ⟨t.symm.trans b,s.symm.trans a⟩

theorem cylinder_project_step (hL : 5 ≤ L) (d : Axis) (B : Axis → Arc L)
    {e : PaperA.FK.Torus.Bond L} {u v : PaperA.Cubical.Vertex L}
    (inside : e ∈ PaperA.Relay.Tube.chamberPairCylinderBonds d.succ (padCylinderArc B))
    (ends : OrientedEnds (PaperA.FK.Torus.graph L) e u v) :
    ∃ b : DirectedBond L, b.1 = dropBond e ∧ directedSource b = dropVertex u ∧
      directedTarget b = dropVertex v ∧ ∀ i, axialCutIncrement i b = bondSheetJump e u i.succ := by
  let r := dropBond e
  have same : padBond hL r = e := padBond_dropBond_of_cylinder hL d B inside
  have anchor := same ▸ padBond_anchor hL r
  have classify := padded_end_cases hL r (same.symm ▸ ends)
  have jumpValue (i : Axis) :
      positiveSheetJump e i.succ = if r.1=i ∧ (r.2 r.1).val+1=L then 1 else 0 := by
    unfold positiveSheetJump
    rw [anchor]
    by_cases axis : r.1=i
    · subst i
      simp [padVertex]
    · have off : i.succ ≠ r.1.succ := fun eq => axis ((Fin.succ_injective _ eq).symm)
      simp [axis,off]
  rcases classify with ⟨hu,hv⟩ | ⟨hu,hv⟩
  · refine ⟨(r,true),rfl,?_,?_,?_⟩
    · simp [directedSource,hu,dropVertex_padVertex]
    · simp [directedTarget,hv,dropVertex_padVertex]
    · intro i
      have isAnchor : u = (bondAnchor e).2 := by rw [hu,anchor]; rfl
      rw [bondSheetJump,ite_eq_left isAnchor,jumpValue]
      rfl
  · refine ⟨(r,false),rfl,?_,?_,?_⟩
    · simp [directedSource,hu,dropVertex_padVertex]
    · simp [directedTarget,hv,dropVertex_padVertex]
    · intro i
      have offAnchor : u ≠ (bondAnchor e).2 := by
        rw [hu,anchor]
        exact (padBond_endpoints_ne hL r).symm
      rw [bondSheetJump,ite_eq_right offAnchor,Pi.neg_apply,jumpValue]
      change (if r.1=i ∧ (r.2 r.1).val+1=L then -1 else 0) =
        -(if r.1=i ∧ (r.2 r.1).val+1=L then 1 else 0)
      split_ifs <;> simp

theorem cylinder_project_sheetWalk (hL : 5 ≤ L) (d : Axis) (B : Axis → Arc L)
    {u v : PaperA.Cubical.Vertex L} {word : List (PaperA.FK.Torus.Bond L)} {δ : Fin 4 → ℤ}
    (walk : SheetBondWalk (PaperA.Relay.Tube.chamberPairCylinderBonds d.succ (padCylinderArc B)) u v word δ) :
    ∃ directed : List (DirectedBond L), DirectedWalk L (dropVertex u) (dropVertex v) directed ∧
      directed.map Prod.fst = word.map dropBond ∧
      ∀ i, (directed.map (axialCutIncrement i)).sum = δ i.succ := by
  induction walk with
  | nil u => exact ⟨[],.nil _,rfl,by simp⟩
  | @cons u x v e word δ inside ends tail ih =>
    obtain ⟨first,rEdge,start,stop,cross⟩ := cylinder_project_step hL d B inside ends
    obtain ⟨directed,p,labels,sums⟩ := ih
    refine ⟨first::directed,?_,?_,?_⟩
    · rw [← start]
      exact .cons first (stop.symm ▸ p)
    · rw [List.map_cons,List.map_cons,rEdge,labels]
    · intro i
      rw [List.map_cons,List.sum_cons,Pi.add_apply,cross,sums]

theorem directedWalk_bondWalk {u v : Vertex L} {word : List (DirectedBond L)}
    (walk : DirectedWalk L u v word) : BondWalk (graph L) u v (word.map Prod.fst) := by
  induction walk with
  | nil x => exact .nil x
  | cons b tail ih =>
    refine .cons ?_ ih
    obtain ⟨e,forward⟩ := b
    cases forward
    · exact .inr ⟨rfl,rfl⟩
    · exact .inl ⟨rfl,rfl⟩

theorem cylinder_project_bondWalk (hL : 5 ≤ L) (d : Axis) (B : Axis → Arc L)
    {u v : PaperA.Cubical.Vertex L} {word : List (PaperA.FK.Torus.Bond L)} {δ : Fin 4 → ℤ}
    (walk : SheetBondWalk (PaperA.Relay.Tube.chamberPairCylinderBonds d.succ (padCylinderArc B)) u v word δ) :
    BondWalk (graph L) (dropVertex u) (dropVertex v) (word.map dropBond) := by
  obtain ⟨directed,trace,labels,_⟩ := cylinder_project_sheetWalk hL d B walk
  rw [← labels]
  exact directedWalk_bondWalk trace

theorem cylinder_project_word_inside (hL : 5 ≤ L) (d : Axis) (B : Axis → Arc L)
    {u v : PaperA.Cubical.Vertex L} {word : List (PaperA.FK.Torus.Bond L)} {δ : Fin 4 → ℤ}
    (walk : SheetBondWalk (PaperA.Relay.Tube.chamberPairCylinderBonds d.succ (padCylinderArc B)) u v word δ) :
    ∀ e ∈ word.map dropBond, e ∈ pairCylinderBonds d B := by
  intro e he
  obtain ⟨edge,used,rfl⟩ := List.mem_map.mp he
  exact dropBond_inCylinder hL d B (PaperA.Relay.Tube.chamberSheetBondWalk_bonds_mem walk edge used)

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreeCylinderWalk

-- P1 SOURCE PaperA.RelayChamberThreeFixedCutLaw block
/-
module

public import PaperA.RelayChamberThreeFixedCuts
public import PaperA.RelayChamberFixedCutLaw

/-! Fixed-tag graph coordinates and the product law of the actual
rectangular chamber Gibbs measures. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.Ising PaperA.Ising.FreeLatticeBox
open PaperA.FiniteProductVariance PaperA.Relay.Tube

variable {L R : ℕ} {d : Axis} {port : BoxVertex R}

abbrev PinchedTaggedCycle3 (d : Axis) (port : BoxVertex R)
    (hn : 0 < pinchedChamberCount L R) (tag : Bit) :=
  {q : cycles (pinchedGraph3 (L := L) d port) Finset.univ // pinchedWind3 d port hn q = tag}

instance pinchedTaggedCycle3Fintype (d : Axis) (port : BoxVertex R)
    (hn : 0 < pinchedChamberCount L R) (tag : Bit) : Fintype (PinchedTaggedCycle3 d port hn tag) :=
  Fintype.ofFinite _

def pinchedTaggedTranslate3 {hn : 0 < pinchedChamberCount L R} {tag : Bit}
    (ref : PinchedTaggedCycle3 d port hn tag) :
    PinchedTaggedCycle3 d port hn tag ≃ PinchedTaggedCycle3 d port hn 0 where
  toFun q := ⟨q.val-ref.val,by rw [map_sub,q.property,ref.property,sub_self]⟩
  invFun q := ⟨ref.val+q.val,by rw [map_add,ref.property,q.property,add_zero]⟩
  left_inv q := Subtype.ext (by change ref.val + (q.val-ref.val) = q.val; abel)
  right_inv q := Subtype.ext (by change ref.val + q.val - ref.val = q.val; abel)

def pinchedTaggedEquiv3 {hn : 0 < pinchedChamberCount L R} {tag : Bit}
    (ref : PinchedTaggedCycle3 d port hn tag) :
    PinchedTaggedCycle3 d port hn tag ≃ ∀ j : PinchedIndex L R, PinchedLocalCycle3 d j :=
  (pinchedTaggedTranslate3 ref).trans (pinchedZeroTagEquiv3 d port hn)

theorem pinchedTaggedEquiv3_affine_decode {hn : 0 < pinchedChamberCount L R} {tag : Bit}
    (ref : PinchedTaggedCycle3 d port hn tag) (b : Bits (PinchedBond3 (L := L) (R := R) d))
    (p : ∀ j : PinchedIndex L R, PinchedLocalCycle3 d j) :
    b + ((pinchedTaggedEquiv3 ref).symm p).val.val =
      chamberChain (fun j => (b+ref.val.val) (.inl j))
        (fun j e => (b+ref.val.val) (.inr ⟨j,e⟩) + (p j).val e) := by
  funext e
  change b e + (ref.val.val e + chamberChain 0 (fun j => (p j).val) e) = _
  cases e with
  | inl j => simp [chamberChain]
  | inr e => rcases e with ⟨j,e⟩; simp [chamberChain,add_assoc]

def pinchedLocalGibbsWeight3 {hn : 0 < pinchedChamberCount L R} {tag : Bit}
    (ref : PinchedTaggedCycle3 d port hn tag) (b : Bits (PinchedBond3 (L := L) (R := R) d))
    (w : ℝ) (j : PinchedIndex L R) (q : PinchedLocalCycle3 d j) : ℝ :=
  gibbsWeight (fun _ => w) (fun e => (b+ref.val.val) (.inr ⟨j,e⟩) + q.val e)

theorem pinchedLocalGibbsWeight3_pos {hn : 0 < pinchedChamberCount L R} {tag : Bit}
    (ref : PinchedTaggedCycle3 d port hn tag) (b : Bits (PinchedBond3 (L := L) (R := R) d))
    (w : ℝ) (j : PinchedIndex L R) (q : PinchedLocalCycle3 d j) :
    0 < pinchedLocalGibbsWeight3 ref b w j q :=
  chamberGibbsWeight_pos w _

def pinchedLocalLaw3 {hn : 0 < pinchedChamberCount L R} {tag : Bit}
    (ref : PinchedTaggedCycle3 d port hn tag) (b : Bits (PinchedBond3 (L := L) (R := R) d))
    (w : ℝ) (j : PinchedIndex L R) (q : PinchedLocalCycle3 d j) : ℝ :=
  pinchedLocalGibbsWeight3 ref b w j q / ∑ t, pinchedLocalGibbsWeight3 ref b w j t

theorem pinchedLocalLaw3_sum {hn : 0 < pinchedChamberCount L R} {tag : Bit}
    (ref : PinchedTaggedCycle3 d port hn tag) (b : Bits (PinchedBond3 (L := L) (R := R) d))
    (w : ℝ) (j : PinchedIndex L R) :
    ∑ q, pinchedLocalLaw3 ref b w j q = 1 := by
  have pos : 0 < ∑ t, pinchedLocalGibbsWeight3 ref b w j t :=
    Finset.sum_pos' (fun t _ => (pinchedLocalGibbsWeight3_pos ref b w j t).le)
      ⟨0,Finset.mem_univ _,pinchedLocalGibbsWeight3_pos ref b w j 0⟩
  unfold pinchedLocalLaw3
  rw [← Finset.sum_div,div_self pos.ne']

theorem pinchedLocalLaw3_nonneg {hn : 0 < pinchedChamberCount L R} {tag : Bit}
    (ref : PinchedTaggedCycle3 d port hn tag) (b : Bits (PinchedBond3 (L := L) (R := R) d))
    (w : ℝ) (j : PinchedIndex L R) (q : PinchedLocalCycle3 d j) :
    0 ≤ pinchedLocalLaw3 ref b w j q :=
  div_nonneg (pinchedLocalGibbsWeight3_pos ref b w j q).le
    (Finset.sum_nonneg fun t _ => (pinchedLocalGibbsWeight3_pos ref b w j t).le)

private theorem chamberWeight_product_partition {I : Type*} {X : I → Type*}
    [Fintype I] [∀ i, Fintype (X i)] (K : ℝ) (v : ∀ i, X i → ℝ) :
    (∑ p : ∀ i, X i, K * ∏ j, v j (p j)) = K * ∏ j, ∑ q, v j q := by
  rw [← Finset.mul_sum,← Fintype.prod_sum]

theorem pinchedTaggedLaw3_eq_product {hn : 0 < pinchedChamberCount L R} {tag : Bit}
    (ref : PinchedTaggedCycle3 d port hn tag) (b : Bits (PinchedBond3 (L := L) (R := R) d))
    (w : ℝ) (q : PinchedTaggedCycle3 d port hn tag) :
    gibbsWeight (fun _ => w) (b+q.val.val) /
        (∑ s : PinchedTaggedCycle3 d port hn tag, gibbsWeight (fun _ => w) (b+s.val.val)) =
      ∏ j, pinchedLocalLaw3 ref b w j (pinchedTaggedEquiv3 ref q j) := by
  let _ : DecidableEq (PinchedIndex L R) := Classical.decEq _
  let e := pinchedTaggedEquiv3 ref
  let K := gibbsWeight (fun _ => w) (fun j : PinchedIndex L R => (b+ref.val.val) (.inl j))
  let W := pinchedLocalGibbsWeight3 ref b w
  have split (p : ∀ j : PinchedIndex L R, PinchedLocalCycle3 d j) :
      gibbsWeight (fun _ => w) (b+(e.symm p).val.val) = K * ∏ j, W j (p j) := by
    rw [pinchedTaggedEquiv3_affine_decode ref b p,chamber_assembly_gibbsWeight]
    rfl
  have all : (∑ s : PinchedTaggedCycle3 d port hn tag, gibbsWeight (fun _ => w) (b+s.val.val)) =
      K * ∏ j, ∑ p, W j p := by
    calc
      _ = ∑ p : ∀ j : PinchedIndex L R, PinchedLocalCycle3 d j,
          gibbsWeight (fun _ => w) (b+(e.symm p).val.val) :=
        (Equiv.sum_comp e.symm (fun s : PinchedTaggedCycle3 d port hn tag =>
          gibbsWeight (fun _ => w) (b+s.val.val))).symm
      _ = ∑ p : ∀ j : PinchedIndex L R, PinchedLocalCycle3 d j, K * ∏ j, W j (p j) :=
        Finset.sum_congr rfl fun p _ => split p
      _ = _ := chamberWeight_product_partition K W
  have num : gibbsWeight (fun _ => w) (b+q.val.val) = K * ∏ j, W j (e q j) := by
    simpa only [Equiv.symm_apply_apply] using split (e q)
  rw [num,all]
  unfold pinchedLocalLaw3
  rw [Finset.prod_div_distrib]
  exact mul_div_mul_left _ _ (chamberGibbsWeight_pos w _).ne'

end
end PaperA.Relay.ThreeTorus
-/
-- P1 END PaperA.RelayChamberThreeFixedCutLaw

-- P1 SOURCE PaperA.RelayChamberThreeFixedCuts block
/-
module

public import PaperA.RelayChamberThreeWitness
public import PaperA.RelayChamberFixedCuts

/-! Appendix O.1, the fixed-cut decomposition used in the chamber variance.
The single retained axial bond at each cut has the same bit on every
even increment. A zero-tag increment consists of independent closed
increments in the rectangular chambers. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.Ising PaperA.Ising.FreeLatticeBox
open PaperA.Relay.Scan PaperA.Relay.Current PaperA.Relay.Tube

variable {L R : ℕ} {d : Axis} {port : BoxVertex R}

private theorem pinchedInitialCut_crosses3 (hn : 0 < pinchedChamberCount L R)
    {j : PinchedIndex L R} (earlier : j.val < (pinchedLast hn).val)
    (e : PinchedBond3 (L := L) (R := R) d) :
    let G := pinchedGraph3 (L := L) d port
    let side := (Finset.univ : Finset (PinchedVertex3 (L := L) (R := R) d)).filter
      fun z => z.1.val ≤ j.val
    (G.src e ∈ side ∧ G.dst e ∉ side ∨ G.dst e ∈ side ∧ G.src e ∉ side) ↔
      e = .inl j ∨ e = .inl (pinchedLast hn) := by
  intro G side
  have on (z : PinchedVertex3 (L := L) (R := R) d) : z ∈ side ↔ z.1.val ≤ j.val := by simp [side]
  simp only [on]
  rcases e with k | ⟨k,e⟩
  · change ((k.val ≤ j.val ∧ ¬(pinchedNext k).val ≤ j.val) ∨
      ((pinchedNext k).val ≤ j.val ∧ ¬k.val ≤ j.val)) ↔
        Sum.inl k = Sum.inl j ∨ Sum.inl k = Sum.inl (pinchedLast hn)
    simp only [Sum.inl.injEq,Fin.ext_iff]
    have n : (pinchedLast hn).val = pinchedChamberCount L R - 1 := rfl
    have below := k.isLt
    by_cases next : k.val+1 < pinchedChamberCount L R
    · have step : (pinchedNext k).val = k.val+1 := by simp [pinchedNext,next]
      rw [step]
      omega
    · have step : (pinchedNext k).val = 0 := by simp [pinchedNext,next]
      rw [step]
      omega
  · change ((k.val ≤ j.val ∧ ¬k.val ≤ j.val) ∨ (k.val ≤ j.val ∧ ¬k.val ≤ j.val)) ↔
        ((.inr ⟨k,e⟩ : PinchedBond3 (L := L) (R := R) d) = .inl j ∨
          (.inr ⟨k,e⟩ : PinchedBond3 (L := L) (R := R) d) = .inl (pinchedLast hn))
    simp

theorem pinchedCycle3_cut_eq_tag (hn : 0 < pinchedChamberCount L R)
    (q : cycles (pinchedGraph3 (L := L) d port) Finset.univ) (j : PinchedIndex L R) :
    q.val (.inl j) = pinchedWind3 d port hn q := by
  let last := pinchedLast hn
  change q.val (.inl j) = q.val (.inl last)
  by_cases same : j=last
  · rw [same]
  have jBound := j.isLt
  have lastVal : last.val = pinchedChamberCount L R - 1 := rfl
  have different : j.val ≠ last.val := fun eq => same (Fin.ext eq)
  have before : j.val < last.val := by omega
  let G := pinchedGraph3 (L := L) d port
  let side := (Finset.univ : Finset (PinchedVertex3 (L := L) (R := R) d)).filter fun z => z.1.val ≤ j.val
  let A := edgeSupport q.val
  let cuts : Finset (PinchedBond3 (L := L) (R := R) d) := {.inl j,.inl last}
  have restricted : cutEdges G A side = cuts.filter (· ∈ A) := by
    ext e
    simp only [cutEdges,Finset.mem_filter]
    have crossing : (G.src e ∈ side ∧ G.dst e ∉ side ∨ G.dst e ∈ side ∧ G.src e ∉ side) ↔
        e = .inl j ∨ e = .inl last := pinchedInitialCut_crosses3 (port := port) hn before e
    rw [crossing]
    simp [cuts,and_comm]
  have parity := cut_crossing_parity G A side
  have evenQ : (incident G).mulVecLin q.val = 0 := q.property.1
  rw [show edgeBits A = q.val from edgeBits_edgeSupport _,evenQ,restricted] at parity
  have sum : (∑ e ∈ cuts, q.val e) = 0 := by
    conv_lhs => rw [← edgeBits_edgeSupport q.val]
    change (∑ e ∈ cuts, edgeBits A e) = _
    have read : (∑ e ∈ cuts, edgeBits A e) = ((cuts.filter (· ∈ A)).card : Bit) := by
      rw [show ((cuts.filter (· ∈ A)).card : Bit) = ∑ _e ∈ cuts.filter (· ∈ A), (1 : Bit) by simp]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro e _
      by_cases hit : e ∈ A <;> simp [edgeBits,hit]
    rw [read,← parity]
    simp
  change (∑ e ∈ ({.inl j,.inl last} : Finset (PinchedBond3 (L := L) (R := R) d)), q.val e) = 0 at sum
  rw [Finset.sum_pair (fun eq => same (Sum.inl.inj eq)),add_eq_zero_iff_eq_neg,ZModModule.neg_eq_self] at sum
  exact sum

theorem pinchedCycle3_tag_eq_cutBits (hn : 0 < pinchedChamberCount L R)
    (q : cycles (pinchedGraph3 (L := L) d port) Finset.univ) :
    (fun j => q.val (.inl j)) = fun _ => pinchedWind3 d port hn q :=
  funext (pinchedCycle3_cut_eq_tag hn q)

abbrev PinchedLocalCycle3 (d : Axis) (j : PinchedIndex L R) :=
  ↥(cycles (rectangleGraph (chamberTop d j)) Finset.univ)

private theorem pinchedZeroShiftedSources3 (j : PinchedIndex L R) :
    shiftedChamberSource (chamberCuts d port) 0 0 j = 0 := by
  funext z
  simp [shiftedChamberSource,chamberCutContribution]

theorem pinchedCycle3_zeroTag_closed_parts (hn : 0 < pinchedChamberCount L R)
    (q : cycles (pinchedGraph3 (L := L) d port) Finset.univ) (tagZero : pinchedWind3 d port hn q = 0)
    (j : PinchedIndex L R) :
    even (rectangleGraph (chamberTop d j)) (fun e => q.val (.inr ⟨j,e⟩)) := by
  let chunks (k : PinchedIndex L R) (e : RectangleBond (chamberTop d k)) := q.val (.inr ⟨k,e⟩)
  have cuts : (fun k => q.val (.inl k)) = 0 := by rw [pinchedCycle3_tag_eq_cutBits hn q,tagZero]; rfl
  have glue : chamberChain 0 chunks = q.val := by
    funext e
    cases e with
    | inl k =>
      change 0 = q.val (.inl k)
      exact (congrFun cuts k).symm
    | inr e => rfl
  have closed : (incident (pinchedGraph3 (L := L) d port)).mulVecLin (chamberChain 0 chunks) = 0 := by
    rw [glue]
    exact q.property.1
  have localClosed := (chamber_assembly_sources_iff
    (fun k => rectangleGraph (chamberTop d k)) (chamberCuts d port) 0 chunks 0).mp closed j
  rw [pinchedZeroShiftedSources3] at localClosed
  exact localClosed

def pinchedAssembleCycles3 (d : Axis) (port : BoxVertex R) (chunks : ∀ j : PinchedIndex L R, PinchedLocalCycle3 d j) :
    ↥(cycles (pinchedGraph3 (L := L) d port) Finset.univ) :=
  ⟨chamberChain 0 (fun j => (chunks j).val),by
    refine ⟨?_,fun e off => (off (Finset.mem_univ e)).elim⟩
    apply (chamber_assembly_sources_iff
      (fun j => rectangleGraph (chamberTop d j)) (chamberCuts d port) 0 (fun j => (chunks j).val) 0).mpr
    intro j
    have closed : (incident (rectangleGraph (chamberTop d j))).mulVecLin (chunks j).val = 0 :=
      (chunks j).property.1
    rw [pinchedZeroShiftedSources3]
    exact closed⟩

def pinchedZeroTagEquiv3 (d : Axis) (port : BoxVertex R) (hn : 0 < pinchedChamberCount L R) :
    {q : cycles (pinchedGraph3 (L := L) d port) Finset.univ // pinchedWind3 d port hn q = 0} ≃
      ∀ j : PinchedIndex L R, PinchedLocalCycle3 d j where
  toFun q j := ⟨fun e => q.val.val (.inr ⟨j,e⟩),
    pinchedCycle3_zeroTag_closed_parts hn q.val q.property j,fun e off => (off (Finset.mem_univ e)).elim⟩
  invFun chunks := ⟨pinchedAssembleCycles3 d port chunks,rfl⟩
  left_inv q := by
    apply Subtype.ext
    apply Subtype.ext
    funext e
    cases e with
    | inl j => exact ((pinchedCycle3_cut_eq_tag hn q.val j).trans q.property).symm
    | inr e => rfl
  right_inv chunks := by
    funext j
    exact Subtype.ext rfl

end
end PaperA.Relay.ThreeTorus
-/
-- P1 END PaperA.RelayChamberThreeFixedCuts

-- P1 SOURCE PaperA.RelayChamberThreeFreeAxial block
/-
module

public import PaperA.RelayChamberThreeCubeEmbedding
public import PaperA.IsingStaticRateLimits

/-! The free axial two-point limit on the actual three-dimensional
cube exhaustion and its subadditive inverse correlation length. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical Topology
open Filter PaperA.FK PaperA.Ising

def cubeAxialPoint (R : ℕ) (d : Axis) (n : ℕ) (inside : n≤R) : BoxVertex R :=
  fun i => ⟨R+(if i=d then n else 0),by split <;> omega⟩

theorem cubeAxialPoint_congr {R : ℕ} (d : Axis) {n m : ℕ} (eq : n=m) (hn : n≤R) (hm : m≤R) :
    cubeAxialPoint R d n hn=cubeAxialPoint R d m hm := by
  subst m
  rfl

@[simp] theorem cubeAxialPoint_zero (R : ℕ) (d : Axis) :
    cubeAxialPoint R d 0 (Nat.zero_le R)=cubeCenter R := by
  funext j
  apply Fin.ext
  by_cases h : j=d <;> simp [cubeAxialPoint,cubeCenter,h]

theorem cubeAxialPoint_power_le {x : ℝ} (hx : 0≤x) (hx₁ : x≤1) (R : ℕ) (d : Axis)
    (n : ℕ) (inside : n≤R) :
    x^n≤sourceCorrelation (boxGraph R) (fun _ => x) (cubeCenter R) (cubeAxialPoint R d n inside) := by
  induction n with
  | zero =>
    rw [cubeAxialPoint_zero,pow_zero,sourceCorrelation_self _ _ (fun _ => hx)]
  | succ n ih =>
    have prev : n≤R := by omega
    let e : BoxBond R := ⟨(d,cubeAxialPoint R d n prev),by
      change R+(if d=d then n else 0)<2*R
      rw [ite_eq_left rfl]
      omega⟩
    have target : (boxGraph R).dst e=cubeAxialPoint R d (n+1) inside := by
      funext j
      apply Fin.ext
      rw [boxGraph_dst_val]
      change R+(if j=d then n else 0)+(if j=d then 1 else 0)=R+(if j=d then n+1 else 0)
      by_cases h : j=d <;> simp [h,add_assoc]
    have edge : x≤sourceCorrelation (boxGraph R) (fun _ => x) (cubeAxialPoint R d n prev)
        (cubeAxialPoint R d (n+1) inside) := by
      have h := sourceCorrelation_ge_edge (boxGraph R) (fun _ => x) (fun _ => ⟨hx,hx₁⟩) e
      rw [target] at h
      exact h
    rw [pow_succ]
    exact (mul_le_mul (ih prev) edge hx (sourceCorrelation_nonneg _ _ (fun _ => hx) _ _)).trans
      (sourceCorrelation_ge_mul _ _ (fun _ => ⟨hx,hx₁⟩) _ _ _)

def cubeAxialShift {r R : ℕ} (d : Axis) (k : ℕ) (room : r+k≤R) :
    (boxGraph r).Embedding (boxGraph R) :=
  offsetCubeEmbedding (fun i => R-r+(if i=d then k else 0)) (fun i => by split <;> omega)

theorem cubeAxialShift_point {r R : ℕ} (d : Axis) (k n : ℕ) (room : r+k≤R) (inside : n≤r) :
    (cubeAxialShift d k room).vertex (cubeAxialPoint r d n inside)=
      cubeAxialPoint R d (k+n) (by omega) := by
  funext j
  apply Fin.ext
  change r+(if j=d then n else 0)+(R-r+(if j=d then k else 0))=R+(if j=d then k+n else 0)
  by_cases h : j=d <;> simp only [h,ite_true,ite_false] <;> omega

theorem cubeAxialShift_center {r R : ℕ} (d : Axis) (k : ℕ) (room : r+k≤R) :
    (cubeAxialShift d k room).vertex (cubeCenter r)=cubeAxialPoint R d k (by omega) := by
  simpa only [cubeAxialPoint_zero,Nat.add_zero] using cubeAxialShift_point d k 0 room (Nat.zero_le r)

def freeAxialBox (x : ℝ) (d : Axis) (n m : ℕ) : ℝ :=
  sourceCorrelation (boxGraph (n+m)) (fun _ => x)
    (cubeCenter (n+m)) (cubeAxialPoint (n+m) d n (Nat.le_add_right _ _))

def freeAxialCorrelation (x : ℝ) (d : Axis) (n : ℕ) : ℝ :=
  ⨆ m : ℕ, freeAxialBox x d n m

theorem freeAxialBox_mono {x : ℝ} (hx : 0≤x) (hx₁ : x≤1) (d : Axis) (n : ℕ) :
    Monotone (freeAxialBox x d n) := by
  intro i j ij
  let room : n+i+0≤n+j := by omega
  have respect := sourceCorrelation_le_embedding (cubeAxialShift d 0 room) (fun _ => x)
    (fun _ => ⟨hx,hx₁⟩) (cubeCenter (n+i)) (cubeAxialPoint (n+i) d n (Nat.le_add_right _ _))
  rw [cubeAxialShift_center,cubeAxialPoint_zero,cubeAxialShift_point] at respect
  change freeAxialBox x d n i ≤ sourceCorrelation (boxGraph (n+j)) (fun _ => x)
    (cubeCenter (n+j)) (cubeAxialPoint (n+j) d (0+n) (by omega)) at respect
  have eq : cubeAxialPoint (n+j) d (0+n) (by omega)=
      cubeAxialPoint (n+j) d n (Nat.le_add_right _ _) := by
    exact cubeAxialPoint_congr d (Nat.zero_add n) _ _
  rw [eq] at respect
  exact respect

theorem freeAxialBox_bddAbove {x : ℝ} (hx : 0≤x) (hx₁ : x≤1) (d : Axis) (n : ℕ) :
    BddAbove (Set.range (freeAxialBox x d n)) :=
  ⟨1,by rintro _ ⟨k,rfl⟩; exact sourceCorrelation_le_one _ _ (fun _ => ⟨hx,hx₁⟩) _ _⟩

theorem freeAxialBox_le_limit {x : ℝ} (hx : 0≤x) (hx₁ : x≤1) (d : Axis) (n k : ℕ) :
    freeAxialBox x d n k≤freeAxialCorrelation x d n :=
  le_ciSup (freeAxialBox_bddAbove hx hx₁ d n) k

theorem freeAxialBox_tendsto {x : ℝ} (hx : 0≤x) (hx₁ : x≤1) (d : Axis) (n : ℕ) :
    Tendsto (freeAxialBox x d n) atTop (𝓝 (freeAxialCorrelation x d n)) :=
  tendsto_atTop_ciSup (freeAxialBox_mono hx hx₁ d n) (freeAxialBox_bddAbove hx hx₁ d n)

theorem freeAxialCorrelation_power_le {x : ℝ} (hx : 0≤x) (hx₁ : x≤1) (d : Axis) (n : ℕ) :
    x^n≤freeAxialCorrelation x d n :=
  (cubeAxialPoint_power_le hx hx₁ (n+0) d n (Nat.le_add_right _ _)).trans (freeAxialBox_le_limit hx hx₁ d n 0)

theorem freeAxialCorrelation_le_one {x : ℝ} (hx : 0≤x) (hx₁ : x≤1) (d : Axis) (n : ℕ) :
    freeAxialCorrelation x d n≤1 :=
  ciSup_le (fun _ => sourceCorrelation_le_one _ _ (fun _ => ⟨hx,hx₁⟩) _ _)

theorem freeAxialCorrelation_ge_mul {x : ℝ} (hx : 0≤x) (hx₁ : x≤1) (d : Axis) (n m : ℕ) :
    freeAxialCorrelation x d n * freeAxialCorrelation x d m≤freeAxialCorrelation x d (n+m) := by
  apply le_of_tendsto_of_tendsto ((freeAxialBox_tendsto hx hx₁ d n).mul (freeAxialBox_tendsto hx hx₁ d m))
    (freeAxialBox_tendsto hx hx₁ d (n+m))
  filter_upwards with k
  let R := n+m+k
  let u := cubeCenter R
  let v := cubeAxialPoint R d n (by unfold R; omega)
  let w := cubeAxialPoint R d (n+m) (by unfold R; omega)
  let i := cubeAxialShift (r:=n+k) (R:=R) d 0 (by unfold R; omega)
  let j := cubeAxialShift (r:=m+k) (R:=R) d n (by unfold R; omega)
  have first : freeAxialBox x d n k≤sourceCorrelation (boxGraph R) (fun _ => x) u v := by
    have h := sourceCorrelation_le_embedding i (fun _ => x) (fun _ => ⟨hx,hx₁⟩)
      (cubeCenter (n+k)) (cubeAxialPoint (n+k) d n (Nat.le_add_right _ _))
    dsimp only [i] at h
    rw [cubeAxialShift_center,cubeAxialPoint_zero,cubeAxialShift_point] at h
    have eq : cubeAxialPoint R d (0+n) (by unfold R; omega)=v := cubeAxialPoint_congr d (Nat.zero_add n) _ _
    rw [eq] at h
    exact h
  have second : freeAxialBox x d m k≤sourceCorrelation (boxGraph R) (fun _ => x) v w := by
    have h := sourceCorrelation_le_embedding j (fun _ => x) (fun _ => ⟨hx,hx₁⟩)
      (cubeCenter (m+k)) (cubeAxialPoint (m+k) d m (Nat.le_add_right _ _))
    simpa only [j,cubeAxialShift_point,cubeAxialShift_center,Function.comp_def,freeAxialBox,v,w] using h
  have pos : 0≤freeAxialBox x d m k := sourceCorrelation_nonneg _ _ (fun _ => hx) _ _
  exact (mul_le_mul first second pos (sourceCorrelation_nonneg _ _ (fun _ => hx) _ _)).trans
    (sourceCorrelation_ge_mul (boxGraph R) (fun _ => x) (fun _ => ⟨hx,hx₁⟩) u v w)

def freeAxialData {x : ℝ} (hx : 0<x) (hx₁ : x≤1) (d : Axis) : StaticWinding.FreeAxialData where
  g := freeAxialCorrelation x d
  t := freeAxialBox x d
  g_pos n := (pow_pos hx n).trans_le (freeAxialCorrelation_power_le hx.le hx₁ d n)
  g_le_one n := freeAxialCorrelation_le_one hx.le hx₁ d n
  association := freeAxialCorrelation_ge_mul hx.le hx₁ d
  t_pos n k _ _ := (pow_pos hx n).trans_le (cubeAxialPoint_power_le hx.le hx₁ _ d n _)
  t_le_g n k _ _ := freeAxialBox_le_limit hx.le hx₁ d n k
  t_limit n _ := freeAxialBox_tendsto hx.le hx₁ d n

def freeAxialMass (x : ℝ) : ℝ := StaticWinding.axialMass (freeAxialCorrelation x 0)

theorem freeAxialMass_is_rate {x : ℝ} (hx : 0<x) (hx₁ : x≤1) :
    Tendsto (fun n : ℕ => -Real.log (freeAxialCorrelation x 0 n)/(n:ℝ)) atTop (𝓝 (freeAxialMass x)) :=
  StaticWinding.axial_cost_per_step_tendsto_mass (freeAxialData hx hx₁ 0)

theorem freeAxialMass_nonnegative {x : ℝ} (hx : 0<x) (hx₁ : x≤1) : 0≤freeAxialMass x := by
  unfold freeAxialMass StaticWinding.axialMass StaticWinding.axialCost
  apply le_csInf
  · exact ⟨_,1,Set.mem_Ici.mpr le_rfl,rfl⟩
  · rintro _ ⟨n,_,rfl⟩
    exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos ((freeAxialData hx hx₁ 0).g_pos n).le
      ((freeAxialData hx hx₁ 0).g_le_one n))) (by positivity)

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreeFreeAxial

-- P1 SOURCE PaperA.RelayChamberThreeGauge block
/-
module

public import PaperA.RelayChamberThreeSigned

/-! The three-dimensional chamber can select a negative coordinate
sheet for any nonzero character. Changing the filling section
conjugates the same native signed form by a pointwise sign. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.Ising PaperA.Relay

variable {L : ℕ} [NeZero L]

def coordinateTwoCycle (L : ℕ) [NeZero L] (i : Axis) : twoCycles L :=
  ⟨sheetCycle L i,sheetCycle_grade i,sheetCycle_closed i⟩

def coordinateSheetClass (L : ℕ) [NeZero L] (i : Axis) : SecondHomology L :=
  (twoBoundaries L).mkQ (coordinateTwoCycle L i)

theorem secondHomology_eq_sum_coordinateSheets (h : SecondHomology L) :
    ∃ a : Bits Axis, h = ∑ i, a i • coordinateSheetClass L i := by
  obtain ⟨z,rfl⟩ := (twoBoundaries L).mkQ_surjective h
  let a := cycleCoordinates L z
  let c : twoCycles L := ∑ i, a i • coordinateTwoCycle L i
  have coeff : cycleCoordinates L c = a := by
    change cycleCoordinates L (∑ i, a i • coordinateTwoCycle L i) = a
    have sheet (i : Axis) : cycleCoordinates L (coordinateTwoCycle L i) = Pi.single i 1 :=
      sheetCycle_coordinates i
    rw [map_sum]
    simp only [map_smul,sheet]
    funext j
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply,smul_eq_mul,Pi.single_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ ne
      simp [Ne.symm ne]
    · simp
  have same : (twoBoundaries L).mkQ z = (twoBoundaries L).mkQ c := by
    apply (Submodule.Quotient.eq _).mpr
    rw [← cycleCoordinates_ker]
    change cycleCoordinates L (z-c) = 0
    rw [map_sub,coeff,sub_self]
  refine ⟨a,same.trans ?_⟩
  simp only [c,map_sum,map_smul,coordinateSheetClass]

/-- Every nonzero character is negative on at least one of the three
coordinate-plane sheets. -/
theorem exists_negative_coordinateSheet (χ : SecondHomology L →ₗ[Bit] Bit) (nonzero : χ ≠ 0) :
    ∃ i : Axis, spinSign (χ (coordinateSheetClass L i)) = -1 := by
  by_contra! all
  have zero (i : Axis) : χ (coordinateSheetClass L i) = 0 := by
    by_contra h
    exact all i (by simp [spinSign,h])
  apply nonzero
  apply LinearMap.ext
  intro h
  obtain ⟨a,hs⟩ := secondHomology_eq_sum_coordinateSheets h
  rw [hs,map_sum]
  simp only [map_smul,zero,smul_zero,Finset.sum_const_zero,LinearMap.zero_apply]

theorem nontrivialCharacter_card : Nat.card {χ : SecondHomology L →ₗ[Bit] Bit // χ ≠ 0} = 7 := by
  let b := (Pi.basisFun Bit Axis).map (homologyCoordinates L).symm
  let e : Bits Axis ≃ (SecondHomology L →ₗ[Bit] Bit) := (b.constr Bit).toEquiv
  letI : Fintype (SecondHomology L →ₗ[Bit] Bit) := Fintype.ofEquiv _ e
  have all : Fintype.card (SecondHomology L →ₗ[Bit] Bit) = 8 := by
    rw [← Fintype.card_congr e,Fintype.card_fun,Fintype.card_fin,ZMod.card]
    decide
  have single : Fintype.card {χ : SecondHomology L →ₗ[Bit] Bit // χ = 0} = 1 :=
    Fintype.card_ofSubsingleton ⟨0,rfl⟩
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl,all,single]

def fillingDifferenceCycle (first second : FillingSection L) (s : Syndrome L) : twoCycles L := by
  refine ⟨(first s).val.val+(second s).val.val,⟨Submodule.add_mem _ (first s).val.property (second s).val.property,?_⟩⟩
  change d 3 ((first s).val.val+(second s).val.val) = 0
  rw [map_add,(first s).property,(second s).property,ZModModule.add_self]

def fillingDifference (first second : FillingSection L) (s : Syndrome L) : SecondHomology L :=
  (twoBoundaries L).mkQ (fillingDifferenceCycle first second s)

theorem transitionClass_change_filling (first second : FillingSection L) (s : Syndrome L) (p : Plaquette L) :
    transitionClass second s p =
      transitionClass first s p + fillingDifference first second s + fillingDifference first second (jump s p) := by
  unfold transitionClass fillingDifference
  rw [← map_add,← map_add]
  congr 1
  apply Subtype.ext
  let t := jump s p
  let a := (first s).val.val
  let b := (first t).val.val
  let c := (second s).val.val
  let d := (second t).val.val
  let face := atom (plaquetteWord p)
  change c+face+d = (a+face+b)+(a+c)+(b+d)
  calc
    _ = (c+face+d)+(a+a)+(b+b) := by rw [ZModModule.add_self,ZModModule.add_self,add_zero,add_zero]
    _ = _ := by abel

def fillingGauge (first second : FillingSection L) (χ : SecondHomology L →ₗ[Bit] Bit)
    (s : Syndrome L) : ℝ := spinSign (χ (fillingDifference first second s))

theorem transitionSign_change_filling (first second : FillingSection L) (χ : SecondHomology L →ₗ[Bit] Bit)
    (s : Syndrome L) (p : Plaquette L) :
    transitionSign second χ s p =
      fillingGauge first second χ s * transitionSign first χ s p * fillingGauge first second χ (jump s p) := by
  unfold transitionSign fillingGauge
  rw [transitionClass_change_filling first second,map_add,map_add,spinSign_add,spinSign_add]
  ring

private theorem fillingGauge_square (first second : FillingSection L) (χ : SecondHomology L →ₗ[Bit] Bit)
    (s : Syndrome L) : (fillingGauge first second χ s)^2 = 1 := by
  unfold fillingGauge spinSign
  split <;> norm_num

theorem signedSystem_energy_change_filling (first second : FillingSection L) (χ : SecondHomology L →ₗ[Bit] Bit)
    (w : ℝ) (rate : Syndrome L → Plaquette L → ℝ) (nonneg : ∀ s p, 0 ≤ rate s p)
    (balance : ∀ s p, syndromeMass w (jump s p) * rate (jump s p) p = syndromeMass w s * rate s p)
    (f : Syndrome L → ℝ) :
    (signedSystem first χ w rate nonneg balance).energy (fun s => fillingGauge first second χ s * f s) =
      (signedSystem second χ w rate nonneg balance).energy f := by
  let gauge := fillingGauge first second χ
  unfold SignedSystem.energy
  apply congrArg ((1/2 : ℝ)* ·)
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro p _
  let M := signedSystem first χ w rate nonneg balance
  let N := signedSystem second χ w rate nonneg balance
  have factor : M.diff (fun s => gauge s*f s) s p = (gauge s)*N.diff f s p := by
    change gauge s*f s - transitionSign first χ s p*(gauge (jump s p)*f (jump s p)) =
      gauge s*(f s-transitionSign second χ s p*f (jump s p))
    rw [transitionSign_change_filling first second]
    change gauge s*f s - transitionSign first χ s p*(gauge (jump s p)*f (jump s p)) =
      gauge s*(f s-(gauge s*transitionSign first χ s p*gauge (jump s p))*f (jump s p))
    calc
      _ = gauge s*f s-(gauge s)^2*transitionSign first χ s p*gauge (jump s p)*f (jump s p) := by
        rw [fillingGauge_square first second χ s]
        ring
      _ = _ := by ring
  change (syndromeMass w s*rate s p)*(M.diff (fun s => gauge s*f s) s p)^2 =
    (syndromeMass w s*rate s p)*(N.diff f s p)^2
  rw [factor,mul_pow,show (gauge s)^2=1 from fillingGauge_square first second χ s,one_mul]

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreeGauge

-- P1 SOURCE PaperA.RelayChamberThreeGaussianDomination block
/-
module

public import PaperA.IsingGraphReflectionCut
public import PaperA.RelayChamberThreeGeometry

/-! Reflection across a bond plane on the even three-dimensional torus. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical Fin.NatCast
open PaperA.FK PaperA.Ising PaperA.Ising.GaussianReflection

variable {N : ℕ} [NeZero (2*N)]

private def reflected (d : Axis) (o : Fin (2*N)) (v : Vertex (2*N)) : Vertex (2*N) :=
  fun i => if i = d then o+o-1-v i else v i

private theorem reflected_involutive (d : Axis) (o : Fin (2*N)) :
    Function.Involutive (reflected d o) := by
  intro v
  funext i
  by_cases hit : i = d
  · simp only [reflected,hit,ite_true]
    abel
  · simp [reflected,hit]

private theorem reflected_shift_tangent (d a : Axis) (o : Fin (2*N))
    (v : Vertex (2*N)) (tangent : a ≠ d) :
    reflected d o (shift v a) = shift (reflected d o v) a := by
  funext i
  by_cases hi : i = d
  · subst i
    simp [reflected,shift,Ne.symm tangent]
  · simp [reflected,shift,hi]

private theorem shift_reflected_shift_normal (d : Axis) (o : Fin (2*N))
    (v : Vertex (2*N)) :
    shift (reflected d o (shift v d)) d = reflected d o v := by
  funext i
  by_cases hi : i = d
  · simp only [reflected,shift,hi,ite_true]
    abel
  · simp [reflected,shift,hi]

private def reflectedEdge (d : Axis) (o : Fin (2*N)) (e : Bond (2*N)) : Bond (2*N) :=
  (e.1,reflected d o (if e.1 = d then shift e.2 e.1 else e.2))

private theorem reflectedEdge_involutive (d : Axis) (o : Fin (2*N)) :
    Function.Involutive (reflectedEdge d o) := by
  rintro ⟨a,v⟩
  refine Prod.ext ?_ ?_
  · rfl
  change reflected d o (if a = d then
    shift (reflected d o (if a = d then shift v a else v)) a
    else reflected d o (if a = d then shift v a else v)) = v
  by_cases h : a = d
  · subst a
    simpa only [ite_true,shift_reflected_shift_normal] using reflected_involutive d o v
  · simpa only [ite_eq_right h] using reflected_involutive d o v

private def bondPlaneRelabel (d : Axis) (o : Fin (2*N)) :
    GraphRelabel (graph (2*N)) (graph (2*N)) where
  vertex := (reflected_involutive d o).toPerm _
  edge := (reflectedEdge_involutive d o).toPerm _
  ends := by
    rintro ⟨a,v⟩
    change (reflected d o (if a = d then shift v a else v) = reflected d o v ∧
        shift (reflected d o (if a = d then shift v a else v)) a = reflected d o (shift v a)) ∨
      (reflected d o (if a = d then shift v a else v) = reflected d o (shift v a) ∧
        shift (reflected d o (if a = d then shift v a else v)) a = reflected d o v)
    by_cases h : a = d
    · subst a
      exact Or.inr ⟨by rw [ite_eq_left rfl],by rw [ite_eq_left rfl,shift_reflected_shift_normal]⟩
    · exact Or.inl ⟨by rw [ite_eq_right h],by rw [ite_eq_right h,reflected_shift_tangent _ _ _ _ h]⟩

private def half (d : Axis) (o : Fin (2*N)) (v : Vertex (2*N)) : Prop :=
  (v d-o).val < N

private theorem val_cycle_last (hL : 5 ≤ 2*N) : (-1 : Fin (2*N)).val = 2*N-1 := by
  have one : (1 : Fin (2*N)).val = 1 := by
    rw [Fin.val_one' (2*N),Nat.mod_eq_of_lt (by omega : 1 < 2*N)]
  rw [Fin.val_neg,one]
  simp

private theorem val_reflected_cycle (hL : 5 ≤ 2*N) (j : Fin (2*N)) :
    (-1-j).val = 2*N-1-j.val := by
  rw [Fin.sub_val_of_le (show j ≤ (-1 : Fin (2*N)) from by
    change j.val ≤ (-1 : Fin (2*N)).val
    rw [val_cycle_last hL]
    have := j.isLt
    omega),val_cycle_last hL]

private theorem reflected_normal (d : Axis) (o : Fin (2*N)) (v : Vertex (2*N)) :
    reflected d o v d-o = -1-(v d-o) := by
  simp only [reflected,ite_true]
  abel

private theorem half_switched (hL : 5 ≤ 2*N) (d : Axis) (o : Fin (2*N)) (v : Vertex (2*N)) :
    half d o v ↔ ¬half d o ((bondPlaneRelabel d o).vertex v) := by
  change (v d-o).val < N ↔ ¬(reflected d o v d-o).val < N
  rw [reflected_normal,val_reflected_cycle hL]
  have := (v d-o).isLt
  omega

private theorem cycle_forward_of_crossing (hL : 5 ≤ 2*N) (j : Fin (2*N))
    (crossing : j.val < N ↔ ¬(j+1).val < N) : -1-j = j+1 := by
  apply Fin.ext
  rw [val_reflected_cycle hL]
  by_cases h : j.val + 1 < 2*N
  · rw [Fin.val_add_one_of_lt' h] at crossing ⊢
    have := j.isLt
    omega
  · have one : (1 : Fin (2*N)).val = 1 := by
      rw [Fin.val_one' (2*N),Nat.mod_eq_of_lt (by omega : 1 < 2*N)]
    have last : j.val+1 = 2*N := by have := j.isLt; omega
    rw [Fin.val_add,one,last,Nat.mod_self]
    omega

private theorem crossing_pair (hL : 5 ≤ 2*N) (d : Axis) (o : Fin (2*N))
    (e : CrossingEdge (graph (2*N)) (half d o)) :
    (bondPlaneRelabel d o).vertex ((graph (2*N)).src e.val) = (graph (2*N)).dst e.val := by
  obtain ⟨⟨a,v⟩,cross⟩ := e
  change half d o v ↔ ¬half d o (shift v a) at cross
  change reflected d o v = shift v a
  have normal : a = d := by
    by_contra ht
    have fixed : shift v a d = v d := by simp [shift,Ne.symm ht]
    unfold half at cross
    rw [fixed] at cross
    tauto
  subst a
  funext i
  by_cases hi : i = d
  · subst i
    have step : shift v d d-o = (v d-o)+1 := by
      simp only [shift,ite_true]
      abel
    unfold half at cross
    rw [step] at cross
    apply (sub_left_inj (G := Fin (2*N)) (a := o)).mp
    rw [reflected_normal,step]
    exact cycle_forward_of_crossing hL (v d-o) cross
  · simp [reflected,shift,hi]

private theorem selected_bond_crosses (hL : 5 ≤ 2*N) (e : Bond (2*N)) :
    half e.1 (e.2 e.1+1) ((graph (2*N)).src e) ↔
      ¬half e.1 (e.2 e.1+1) ((graph (2*N)).dst e) := by
  change (e.2 e.1-(e.2 e.1+1)).val < N ↔ ¬(shift e.2 e.1 e.1-(e.2 e.1+1)).val < N
  rw [show e.2 e.1-(e.2 e.1+1) = -1 by abel,val_cycle_last hL]
  simp only [shift,ite_true,sub_self,Fin.val_zero]
  omega

/-- Gaussian domination on the native graph, including both periodic
seams of the reflection through each selected bond. -/
theorem native_even_torus_gaussian_domination (hL : 5 ≤ 2*N) {K : ℝ} (hK : 0 ≤ K)
    (h : Vertex (2*N) → ℝ) :
    perturbedIsingPartition (graph (2*N)) K h ≤ perturbedIsingPartition (graph (2*N)) K 0 := by
  let P (e : Bond (2*N)) := half e.1 (e.2 e.1+1)
  let : ∀ e : Bond (2*N), Fintype (HalfVertex (P e)) := fun _ => Fintype.ofFinite _
  let : ∀ e : Bond (2*N), Fintype (InternalEdge (graph (2*N)) (P e)) := fun _ => Fintype.ofFinite _
  let : ∀ e : Bond (2*N), Fintype (CrossingEdge (graph (2*N)) (P e)) := fun _ => Fintype.ofFinite _
  apply perturbedIsingPartition_le_zero_of_reflectable (graph (2*N))
    (fun e => reflectionCutOfRelabel (bondPlaneRelabel e.1 (e.2 e.1+1)) (P e)
      (half_switched hL e.1 (e.2 e.1+1)) (reflected_involutive e.1 (e.2 e.1+1))
      (crossing_pair hL e.1 (e.2 e.1+1))) ?_ hK h
  exact fun e => ⟨⟨e,selected_bond_crosses hL e⟩,rfl⟩

end
end PaperA.Relay.ThreeTorus
-/
-- P1 END PaperA.RelayChamberThreeGaussianDomination

-- P1 SOURCE PaperA.RelayChamberThreeGeometry block
/-
module

public import PaperA.TorusHomology
public import PaperA.FKLaw

/-! The three-dimensional periodic cubical lattice in Appendix O.1.
Positive bonds and plaquettes are indexed by their actual anchors.
The chain operators are the existing cubical word operators at dimension three. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK
open Tile

abbrev Axis := Fin 3
abbrev Vertex (L : ℕ) := Axis → Fin L
abbrev Bond (L : ℕ) := Axis × Vertex L
/-- The first coordinate is the normal to the plaquette. -/
abbrev Plaquette (L : ℕ) := Axis × Vertex L

variable {L : ℕ} [NeZero L]

def shift (x : Vertex L) (i : Axis) : Vertex L :=
  fun j => if j = i then x j + 1 else x j

def graph (L : ℕ) [NeZero L] : Graph (Vertex L) (Bond L) where
  src b := b.2
  dst b := shift b.2 b.1

def vertexWord (x : Vertex L) : Word L 3 :=
  (vertex (x 0),vertex (x 1),vertex (x 2),())

def edgeTile (x : Vertex L) (i j : Axis) : Tile L :=
  if j = i then edge (x j) else vertex (x j)

def bondWord (b : Bond L) : Word L 3 :=
  (edgeTile b.2 b.1 0,edgeTile b.2 b.1 1,edgeTile b.2 b.1 2,())

def faceTile (x : Vertex L) (normal j : Axis) : Tile L :=
  if j = normal then vertex (x j) else edge (x j)

def plaquetteWord (p : Plaquette L) : Word L 3 :=
  (faceTile p.2 p.1 0,faceTile p.2 p.1 1,faceTile p.2 p.1 2,())

def firstTangent (normal : Axis) : Axis := ![1,0,0] normal
def secondTangent (normal : Axis) : Axis := ![2,2,1] normal

omit [NeZero L] in
theorem vertexWord_injective : Function.Injective (vertexWord (L := L)) := by
  intro x y he
  simp only [vertexWord,Prod.mk.injEq,Tile.vertex.injEq,and_true] at he
  funext j
  fin_cases j
  · exact he.1
  · exact he.2.1
  · exact he.2.2

omit [NeZero L] in
theorem bondWord_degree (b : Bond L) : degree (bondWord b) = 1 := by
  obtain ⟨i,x⟩ := b
  fin_cases i <;> simp [bondWord,edgeTile,degree]

omit [NeZero L] in
theorem plaquetteWord_degree (p : Plaquette L) : degree (plaquetteWord p) = 2 := by
  obtain ⟨i,x⟩ := p
  fin_cases i <;> simp [plaquetteWord,faceTile,degree]

omit [NeZero L] in
theorem bondWord_injective : Function.Injective (bondWord (L := L)) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ eq
  have addr (h : x 0 = y 0 ∧ x 1 = y 1 ∧ x 2 = y 2) : x = y := by
    funext k
    fin_cases k
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  fin_cases i <;> fin_cases j <;> simp [bondWord,edgeTile] at eq
  all_goals exact Prod.ext rfl (addr eq)

omit [NeZero L] in
theorem plaquetteWord_injective : Function.Injective (plaquetteWord (L := L)) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ eq
  have addr (h : x 0 = y 0 ∧ x 1 = y 1 ∧ x 2 = y 2) : x = y := by
    funext k
    fin_cases k
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  fin_cases i <;> fin_cases j <;> simp [plaquetteWord,faceTile] at eq
  all_goals exact Prod.ext rfl (addr eq)

omit [NeZero L] in
theorem exists_bondWord_of_degree_one {w : Word L 3} (hw : degree w = 1) :
    ∃ b : Bond L, bondWord b = w := by
  obtain ⟨a,b,c,⟨⟩⟩ := w
  cases a <;> cases b <;> cases c <;> simp [degree] at hw
  all_goals rename_i x y z
  · exact ⟨(2,![x,y,z]),by simp [bondWord,edgeTile]⟩
  · exact ⟨(1,![x,y,z]),by simp [bondWord,edgeTile]⟩
  · exact ⟨(0,![x,y,z]),by simp [bondWord,edgeTile]⟩

omit [NeZero L] in
theorem exists_plaquetteWord_of_degree_two {w : Word L 3} (hw : degree w = 2) :
    ∃ p : Plaquette L, plaquetteWord p = w := by
  obtain ⟨a,b,c,⟨⟩⟩ := w
  cases a <;> cases b <;> cases c <;> simp [degree] at hw
  all_goals rename_i x y z
  · exact ⟨(0,![x,y,z]),by simp [plaquetteWord,faceTile]⟩
  · exact ⟨(1,![x,y,z]),by simp [plaquetteWord,faceTile]⟩
  · exact ⟨(2,![x,y,z]),by simp [plaquetteWord,faceTile]⟩

private theorem d_atom_cons (a : Tile L) {n : ℕ} (w : Word L n) :
    d (n+1) (atom (Prod.mk a w : Word L (n+1))) =
      cons a (d n (atom w)) + (match a with
        | vertex _ => 0
        | edge x => atom (Prod.mk (vertex x) w : Word L (n+1)) + atom (Prod.mk (vertex (x+1)) w : Word L (n+1))) := by
  cases a with
  | vertex x => rw [← cons_atom (n:=n),d_vertex,add_zero]
  | edge x => rw [← cons_atom (n:=n),d_edge,add_assoc,cons_atom (n:=n),cons_atom (n:=n)]

theorem bondWord_boundary (b : Bond L) :
    d 3 (atom (bondWord b)) =
      atom (vertexWord ((graph L).src b)) + atom (vertexWord ((graph L).dst b)) := by
  obtain ⟨i,x⟩ := b
  have d0 : d (L:=L) 0 (atom ()) = 0 := rfl
  fin_cases i <;>
    simp [bondWord,vertexWord,edgeTile,graph,shift,d_atom_cons (n:=2),d_atom_cons (n:=1),
      d_atom_cons (n:=0),d0,cons_atom (n:=1),cons_atom (n:=2)]

theorem plaquetteWord_boundary (p : Plaquette L) :
    let i := firstTangent p.1
    let j := secondTangent p.1
    d 3 (atom (plaquetteWord p)) =
      atom (bondWord (i,p.2)) + atom (bondWord (i,shift p.2 j)) +
      atom (bondWord (j,p.2)) + atom (bondWord (j,shift p.2 i)) := by
  obtain ⟨k,x⟩ := p
  have d0 : d (L:=L) 0 (atom ()) = 0 := rfl
  fin_cases k <;>
    simp [plaquetteWord,faceTile,bondWord,edgeTile,shift,firstTangent,secondTangent,d_atom_cons (n:=2),
      d_atom_cons (n:=1),d_atom_cons (n:=0),d0,cons_atom (n:=1),cons_atom (n:=2)] <;> ac_rfl

/-- Recode the edge coefficients of the periodic lattice as cubical chains. -/
def bondChain (L : ℕ) [NeZero L] : Map (Bond L) (Word L 3) := recode bondWord

/-- Adjacency boundary of a binary edge chain, in the actual vertex labels. -/
def incidenceBoundary (L : ℕ) [NeZero L] : Map (Bond L) (Vertex L) :=
  recode (graph L).src + recode (graph L).dst

theorem bondChain_boundary (s : Chain (Bond L)) :
    d 3 (bondChain L s) = recode vertexWord (incidenceBoundary L s) := by
  apply on_support ((d 3).comp (bondChain L)) ((recode vertexWord).comp (incidenceBoundary L)) s
  intro b _
  simpa only [LinearMap.comp_apply,LinearMap.add_apply,bondChain,incidenceBoundary,map_add,recode_atom]
    using bondWord_boundary b

theorem bondChain_injective : Function.Injective (bondChain L) :=
  Finsupp.mapDomain_injective bondWord_injective

theorem bondChain_grade (s : Chain (Bond L)) : bondChain L s ∈ grade 1 := by
  intro w hw
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
  exact bondWord_degree b

theorem bondChain_even_iff (s : Chain (Bond L)) :
    d 3 (bondChain L s) = 0 ↔ incidenceBoundary L s = 0 := by
  rw [bondChain_boundary,← map_zero (recode vertexWord)]
  have inj : Function.Injective (recode (vertexWord (L := L))) :=
    Finsupp.mapDomain_injective vertexWord_injective
  exact inj.eq_iff

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreeGeometry

-- P1 SOURCE PaperA.RelayChamberThreeGlobalBridge block
/-
module

public import PaperA.RelayChamberThreeJobRecord
public import PaperA.RelayChamberThreeWindingPair

/-! The three-dimensional bridge word fills its exact native mask. All
prefixes have a common finite family of off-support bond records. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.Ising PaperA.Ising.StaticWinding
open PaperA.Relay.Tube PaperA.Relay.Current

variable {L R : ℕ} [NeZero L]

private theorem sliceRoute_cover {d : Axis} {B : Axis → Arc L} {O : Finset (Bond L)}
    (C : CylinderPinchedReference d B R O) {n : ℕ} (paths : Fin n → CylinderSliceRoute d B)
    (D : Finset (Bond L)) (cover : ∀ e ∈ D, ∃ i, e ∈ (paths i).word) :
    ConnectedBoxCover (bridgeContainerBound R) n D :=
  ConnectedBoxCover.of_walks _ n D (fun _ => pairSliceRoot d B) (fun i => (paths i).endpoint)
    (fun i => (paths i).word) (fun i => (paths i).walk)
    (fun i => (Nat.succ_le_succ (paths i).short).trans C.slice_bound) cover

private theorem renderedJob_in_support {d : Axis} {B : Axis → Arc L} {O : Finset (Bond L)}
    (C : CylinderPinchedReference d B R O) (hR : 0 < R) (job : CylinderClosedWalkJob d B)
    (paths : Fin 4 → CylinderSliceRoute d B)
    (cover : ∀ e ∈ job.word.map Prod.fst, e ∉ O → ∃ j, e ∈ (paths j).word) :
    ∃ word : List (Plaquette L), edgeBits (plaquetteMask3 word) = job.mask ∧
      word.length ≤ job.word.length*bridgePieceBound L R ∧
      (∀ a ∈ word, insideProduct (pairCylinderProduct d B) (plaquetteWord a)) ∧
      ∀ t, ConnectedBoxCover (bridgeContainerBound R) 11 (plaquetteMask3 (word.take t) \ O) := by
  let routes := (Finset.univ : Finset (Fin 4)).biUnion fun i => (paths i).word.toFinset
  let effective := O ∪ routes
  have grow : O ⊆ effective := Finset.subset_union_left
  have inRoute (e : Bond L) (he : e ∈ routes) : ∃ i, e ∈ (paths i).word := by
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp he
    exact ⟨i,List.mem_toFinset.mp hi⟩
  have opened (e : Bond L) (he : e ∈ job.word.map Prod.fst) : e ∈ effective := by
    by_cases old : e ∈ O
    · exact grow old
    · obtain ⟨i,hi⟩ := cover e he old
      exact Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,List.mem_toFinset.mpr hi⟩))
  obtain ⟨result⟩ := cylinderJobWord_exists C hR job grow opened
  refine ⟨result.word,result.bits,result.length_le,result.confined,?_⟩
  intro t
  have inRoutes := sliceRoute_cover C paths routes inRoute
  apply ((result.records t).union inRoutes).mono
  intro e he
  obtain ⟨on,off⟩ := Finset.mem_sdiff.mp he
  by_cases reroute : e ∈ routes
  · exact Finset.mem_union.mpr (.inr reroute)
  · exact Finset.mem_union.mpr (.inl (Finset.mem_sdiff.mpr ⟨on,fun h => (Finset.mem_union.mp h).elim off reroute⟩))

private theorem flatMap_slot {J A : Type*} (write : J → List A) (jobs : List J) (t : ℕ) :
    (jobs.flatMap write).take t = jobs.flatMap write ∨
    ∃ n j k, j ∈ jobs ∧ (jobs.flatMap write).take t = (jobs.take n).flatMap write ++ (write j).take k := by
  induction jobs generalizing t with
  | nil => exact .inl (by simp)
  | cons p jobs ih =>
    by_cases short : t ≤ (write p).length
    · exact .inr ⟨0,p,t,List.mem_cons_self,by simp [List.flatMap_cons,List.take_append_of_le_length short]⟩
    · have large := Nat.le_of_not_ge short
      have split : ((p::jobs).flatMap write).take t = write p++(jobs.flatMap write).take (t-(write p).length) := by
        rw [List.flatMap_cons,List.take_append,List.take_of_length_le large]
      rcases ih (t-(write p).length) with done | ⟨n,j,k,mem,eq⟩
      · exact .inl (by rw [split,done,List.flatMap_cons])
      · exact .inr ⟨n+1,j,k,List.mem_cons_of_mem _ mem,by
          rw [split,eq,List.take_succ_cons,List.flatMap_cons,List.append_assoc]⟩

private theorem allJobBits {d : Axis} {B : Axis → Arc L} (jobs : List (CylinderClosedWalkJob d B))
    (write : CylinderClosedWalkJob d B → List (Plaquette L))
    (exactMask : ∀ j ∈ jobs, edgeBits (plaquetteMask3 (write j)) = j.mask) :
    edgeBits (plaquetteMask3 (jobs.flatMap write)) = (jobs.map CylinderClosedWalkJob.mask).sum := by
  induction jobs with
  | nil => simpa only [List.flatMap_nil,List.map_nil,List.sum_nil] using plaquetteMask3_nil_bits (L:=L)
  | cons j jobs ih =>
    rw [List.flatMap_cons,plaquetteMask3_append_bits,exactMask j List.mem_cons_self,
      ih (fun q hq => exactMask q (List.mem_cons_of_mem _ hq)),List.map_cons,List.sum_cons]

private theorem allJobLengths {d : Axis} {B : Axis → Arc L} (jobs : List (CylinderClosedWalkJob d B))
    (write : CylinderClosedWalkJob d B → List (Plaquette L)) (cost : ℕ)
    (cap : ∀ j ∈ jobs, (write j).length ≤ j.word.length*cost) :
    (jobs.flatMap write).length ≤ (jobs.map (fun j => j.word.length)).sum*cost := by
  induction jobs with
  | nil => simp
  | cons j jobs ih =>
    simp only [List.flatMap_cons,List.map_cons,List.sum_cons,List.length_append,Nat.add_mul]
    exact Nat.add_le_add (cap j List.mem_cons_self) (ih (fun q hq => cap q (List.mem_cons_of_mem _ hq)))

structure CylinderBridgeWord (d : Axis) (B : Axis → Arc L) (R : ℕ) (occupied E : Finset (Bond L)) where
  word : List (Plaquette L)
  fills : plaquetteMask3 word = E
  length_le : word.length ≤ E.card*(2*pairSliceLengthBound d B+1)*bridgePieceBound L R
  confined : ∀ a ∈ word, insideProduct (pairCylinderProduct d B) (plaquetteWord a)
  records : ∀ t, ConnectedBoxCover (bridgeContainerBound R) 15 (plaquetteMask3 (word.take t) \ occupied)

theorem cylinderBridgeWord_exists {d : Axis} {B : Axis → Arc L} {O E : Finset (Bond L)}
    (C : CylinderPinchedReference d B R O) (hR : 0 < R) (plan : CylinderBridgeJobPlan d B O E)
    (openE : E ⊆ O) : Nonempty (CylinderBridgeWord d B R O E) := by
  have render (j : CylinderClosedWalkJob d B) (hj : j ∈ plan.jobs) :
      ∃ word : List (Plaquette L), edgeBits (plaquetteMask3 word) = j.mask ∧
        word.length ≤ j.word.length*bridgePieceBound L R ∧
        (∀ a ∈ word, insideProduct (pairCylinderProduct d B) (plaquetteWord a)) ∧
        ∀ t, ConnectedBoxCover (bridgeContainerBound R) 11 (plaquetteMask3 (word.take t) \ O) := by
    obtain ⟨routes,cover⟩ := plan.active j hj
    exact renderedJob_in_support C hR j routes cover
  let write (j : CylinderClosedWalkJob d B) : List (Plaquette L) :=
    if hj : j ∈ plan.jobs then (render j hj).choose else []
  have exactMask (j) (hj : j ∈ plan.jobs) : edgeBits (plaquetteMask3 (write j)) = j.mask := by
    simpa only [write,dite_eq_left hj] using (render j hj).choose_spec.1
  have lengths (j) (hj : j ∈ plan.jobs) : (write j).length ≤ j.word.length*bridgePieceBound L R := by
    simpa only [write,dite_eq_left hj] using (render j hj).choose_spec.2.1
  have localWord (j) (hj : j ∈ plan.jobs) : ∀ a ∈ write j, insideProduct (pairCylinderProduct d B) (plaquetteWord a) := by
    simpa only [write,dite_eq_left hj] using (render j hj).choose_spec.2.2.1
  have done := (allJobBits plan.jobs write exactMask).trans plan.bits
  have finish : plaquetteMask3 (plan.jobs.flatMap write) = E := by
    simpa only [edgeSupport_edgeBits] using congrArg edgeSupport done
  have size := (allJobLengths plan.jobs write _ lengths).trans (Nat.mul_le_mul_right _ plan.size)
  refine ⟨⟨plan.jobs.flatMap write,finish,size,?_,?_⟩⟩
  · intro a ha
    obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp ha
    exact localWord j hj a h
  · intro t
    rcases flatMap_slot write plan.jobs t with full | ⟨n,j,k,hj,split⟩
    · rw [full,finish,Finset.sdiff_eq_empty_iff_subset.mpr openE]
      exact ConnectedBoxCover.empty _ _ (by unfold bridgeContainerBound; omega)
    · let before := (plan.jobs.take n).flatMap write
      let during := (write j).take k
      have eq := allJobBits (plan.jobs.take n) write (fun q hq => exactMask q (List.mem_of_mem_take hq))
      obtain ⟨routes,trace⟩ := plan.completed n
      have prior : ConnectedBoxCover (bridgeContainerBound R) 4 (plaquetteMask3 before \ O) := by
        apply sliceRoute_cover C routes
        intro e he
        obtain ⟨on,off⟩ := Finset.mem_sdiff.mp he
        apply trace e off
        rw [← eq]
        change edgeBits (plaquetteMask3 before) e ≠ 0
        simp [edgeBits,on]
      have current : ConnectedBoxCover (bridgeContainerBound R) 11 (plaquetteMask3 during \ O) := by
        simpa only [during,write,dite_eq_left hj] using (render j hj).choose_spec.2.2.2 k
      rw [split]
      exact (prior.union current).mono (plaquetteMask3_append_outside before during O)

theorem CylinderBridgeWord.recordFamily {d : Axis} {B : Axis → Arc L} {O E : Finset (Bond L)}
    (bridge : CylinderBridgeWord d B R O E) (t : ℕ) :
    plaquetteMask3 (bridge.word.take t) \ O ∈ chamberBridgeRecordFamily (graph L) recordStep3 (bridgeContainerBound R) 15 :=
  (bridge.records t).recordFamily

theorem CylinderBridgeWord.extraBonds_le {d : Axis} {B : Axis → Arc L} {O E : Finset (Bond L)}
    (bridge : CylinderBridgeWord d B R O E) (t : ℕ) :
    (plaquetteMask3 (bridge.word.take t) \ O).card ≤ 45*bridgeContainerBound R := by
  exact (bridge.records t).card_le.trans_eq (by ring)

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreeGlobalBridge

-- P1 SOURCE PaperA.RelayChamberThreeGlobalSlot block
/-
module

public import PaperA.RelayChamberThreeGlobalBridge
public import PaperA.RelayChamberAugmentedSlots

/-! The completed native geometry gives the record family in the
global affine joint law of three-dimensional physical syndromes. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical BigOperators symmDiff
open PaperA.Cubical PaperA.FK PaperA.Ising PaperA.Relay.Tube PaperA.Relay.Current
open PaperA.ThermalFrame

variable {L R : ℕ} [NeZero L]

def syndromeSupport (s : Syndrome L) : Finset (Bond L) := s.val.support

def syndromeJoint (x : ℝ) (s : Syndrome L) (ω : Finset (Bond L)) : ℝ :=
  affineJoint x syndromeSupport s ω

theorem syndromeJoint_firstMarginal (w : ℝ) (s : Syndrome L) :
    (∑ ω : Finset (Bond L), syndromeJoint (Real.exp (-w)) s ω) = syndromeMass w s := by
  have partition : affinePartition (Real.exp (-w)) (syndromeSupport (L:=L)) =
      partitionFunction (penaltyEnergy (L:=L) w) := by
    unfold affinePartition partitionFunction
    apply Finset.sum_congr rfl
    intro q _
    rw [← Real.exp_nat_mul]
    congr 1
    unfold syndromeSupport penaltyEnergy
    ring
  unfold syndromeJoint
  rw [affineJoint_firstMarginal,affineGibbs,partition,syndromeMass_weight]
  rfl

def bridgeSyndromeToggle (D : Finset (Bond L)) (s : Syndrome L) : Syndrome L :=
  if allowed : bondMask D ∈ syndromeSpace L then
    ⟨s.val+bondMask D,Submodule.add_mem _ s.property allowed⟩
  else s

theorem bridgeSyndromeToggle_injective (D : Finset (Bond L)) :
    Function.Injective (bridgeSyndromeToggle D) := by
  intro s q eq
  by_cases allowed : bondMask D ∈ syndromeSpace L
  · have values := congrArg Subtype.val eq
    simp only [bridgeSyndromeToggle,dite_eq_left allowed] at values
    exact Subtype.ext (add_right_cancel values)
  · simpa only [bridgeSyndromeToggle,dite_eq_right allowed] using eq

private theorem syndromeSupport_apply (s : Syndrome L) (e : Bond L) :
    edgeBits (syndromeSupport s) e = s.val e := by
  rw [← bondMask_apply,syndromeSupport,bondMask_supportOf]

theorem bridgeSyndromeToggle_support (D : Finset (Bond L)) (s : Syndrome L)
    (allowed : bondMask D ∈ syndromeSpace L) :
    syndromeSupport (bridgeSyndromeToggle D s) = syndromeSupport s ∆ D := by
  apply (edgeBitsEquiv (E:=Bond L)).injective
  change edgeBits (syndromeSupport (bridgeSyndromeToggle D s)) = edgeBits (syndromeSupport s ∆ D)
  funext e
  have expand : edgeBits (syndromeSupport s ∆ D) e = edgeBits (syndromeSupport s) e + edgeBits D e := by
    by_cases inS : e ∈ syndromeSupport s <;> by_cases inD : e ∈ D <;>
      simp [edgeBits,Finset.mem_symmDiff,inS,inD,show (1:Bit)+1=0 by decide]
  rw [expand,syndromeSupport_apply,syndromeSupport_apply,← bondMask_apply]
  simp only [bridgeSyndromeToggle,dite_eq_left allowed,Finsupp.add_apply]

theorem plaquetteMask3_syndrome (word : List (Plaquette L)) :
    bondMask (plaquetteMask3 word) ∈ syndromeSpace L := by
  rw [plaquetteMask3,bondMask_supportOf]
  exact (mem_syndromeSpace_iff_fillable _).mpr
    ⟨plaquetteWordChain word,plaquetteWordChain_grade word,plaquetteWordChain_boundary word⟩

theorem bridgeSyndromeToggle_native (s : Syndrome L) (word : List (Plaquette L)) :
    bridgeSyndromeToggle (plaquetteMask3 word) s = runPlaquettes s word := by
  apply Subtype.ext
  rw [bridgeSyndromeToggle,dite_eq_left (plaquetteMask3_syndrome word),runPlaquettes_val]
  change s.val+bondMask (plaquetteTrace word).support = s.val+plaquetteTrace word
  rw [bondMask_supportOf]

def globalBridgeWord3 {d : Axis} {B : Axis → Arc L} (supports : Finset (Finset (Bond L)))
    (bridge : ∀ ω ∈ supports, Σ E, CylinderBridgeWord d B R ω E) (ω : Finset (Bond L)) : List (Plaquette L) :=
  if h : ω ∈ supports then (bridge ω h).2.word else []

def bridgeRecordBound3 (L R : ℕ) : ℕ :=
  (L^3*((bridgeContainerBound R+1)*(8^(2*bridgeContainerBound R)*2^(3*(2*bridgeContainerBound R+1)))))^15

/-- At each native bridge slot the input mass is transported to the
global joint law with the record count and the cost of the new bonds.
The starting density factor is an explicit hypothesis. -/
theorem cylinderBridgeGlobalSlot_marginal {d : Axis} {B : Axis → Arc L}
    (x : ℝ) (hx : 0 < x) (hx₁ : x ≤ 1) (supports : Finset (Finset (Bond L)))
    (bridge : ∀ ω ∈ supports, Σ E, CylinderBridgeWord d B R ω E)
    (inputs : Finset (Syndrome L × Finset (Bond L))) (valid : ∀ p ∈ inputs, p.2 ∈ supports)
    (mass : Syndrome L × Finset (Bond L) → ℝ) (H : ℝ) (hH : 0 ≤ H)
    (inputDensity : ∀ p ∈ inputs, mass p ≤ H * syndromeJoint x p.1 p.2)
    (t : ℕ) (q : Syndrome L × Finset (Bond L)) :
    let mask := fun ω => plaquetteMask3 ((globalBridgeWord3 supports bridge ω).take t)
    (∑ p ∈ inputs.filter (fun p => chamberBridgeSlot mask bridgeSyndromeToggle p = q), mass p) ≤
      (bridgeRecordBound3 L R : ℝ) * (H/x^(45*bridgeContainerBound R)) * syndromeJoint x q.1 q.2 := by
  intro mask
  have : Nonempty (Syndrome L) := ⟨0⟩
  let family := chamberBridgeRecordFamily (graph L) recordStep3 (bridgeContainerBound R) 15
  have records (p : Syndrome L × Finset (Bond L)) (hp : p ∈ inputs) :
      ConnectedBoxCover (bridgeContainerBound R) 15 (chamberBridgeAdded mask p.2) := by
    let word := (bridge p.2 (valid p hp)).2
    have same : chamberBridgeAdded mask p.2 = plaquetteMask3 (word.word.take t) \ p.2 := by
      ext e
      simp only [chamberBridgeAdded,mask,globalBridgeWord3,dite_eq_left (valid p hp),word,Finset.mem_sdiff]
    rw [same]
    exact word.records t
  have move (p : Syndrome L × Finset (Bond L)) (_ : p ∈ inputs) :
      syndromeSupport (bridgeSyndromeToggle (mask p.2) p.1) = syndromeSupport p.1 ∆ mask p.2 :=
    bridgeSyndromeToggle_support _ _ (plaquetteMask3_syndrome _)
  have cost (p : Syndrome L × Finset (Bond L)) (hp : p ∈ inputs) :
      (chamberBridgeAdded mask p.2).card ≤ 45*bridgeContainerBound R :=
    (records p hp).card_le.trans_eq (by ring)
  have cap := chamberBridgeSlot_marginal_le x hx hx₁ syndromeSupport mask bridgeSyndromeToggle
    bridgeSyndromeToggle_injective inputs family (45*bridgeContainerBound R)
    (by intro p hp; ext e; simpa only [Finset.mem_symmDiff] using Finset.ext_iff.mp (move p hp) e)
    (fun p hp => (records p hp).recordFamily) cost mass H hH inputDensity q
  have familyBound : (family.card : ℝ) ≤ bridgeRecordBound3 L R := by
    exact_mod_cast recordFamily3_card_le (L:=L) (bridgeContainerBound R) 15
  have ratio : 0 ≤ H/x^(45*bridgeContainerBound R) := div_nonneg hH (pow_nonneg hx.le _)
  unfold syndromeJoint
  convert cap.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right familyBound ratio)
    (affineJoint_nonneg x hx hx₁ syndromeSupport q.1 q.2)) using 1
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext p
  simp only [Finset.mem_filter]

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreeGlobalSlot

-- P1 SOURCE PaperA.RelayChamberThreeInfraredFourier block
/-
module

public import PaperA.RelayChamberThreeInfraredMode
public import PaperA.RelayChamberThreeAxialTorusCut

/-! Identification of the finite spin-wave moment with the Fourier
transform of the three-dimensional torus two-point function. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped BigOperators Classical ComplexConjugate Fin.NatCast
open PaperA.FK PaperA.Cubical PaperA.Ising

variable {L : ℕ} [NeZero L]

theorem isingCorrelation_translation {K : ℝ} (hK : 0 ≤ K) (s u v : Vertex L) :
    isingCorrelation (graph L) (fun _ => K) (u+s) (v+s) =
      isingCorrelation (graph L) (fun _ => K) u v :=
  (translationRelabel3 s).isingCorrelation_map _ (fun _ => hK) u v

theorem isingCorrelation_swap (K : Bond L → ℝ) (u v : Vertex L) :
    isingCorrelation (graph L) K u v = isingCorrelation (graph L) K v u := by
  unfold isingCorrelation
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  rw [add_comm (s u) (s v)]

private theorem coordinate_steps_generate (v : Vertex L) :
    (∑ d : Axis, (v d).val • torusCoordinateStep d) = v := by
  funext j
  rw [Finset.sum_apply,Finset.sum_eq_single j]
  · have oneMultiple (n : ℕ) : n • (1 : Fin L) = (n : Fin L) := by
      induction n with
      | zero => simp
      | succ n ih => rw [succ_nsmul,ih,Nat.cast_succ]
    simp only [Pi.smul_apply,torusCoordinateStep,Pi.single_eq_same,oneMultiple]
    exact Fin.ext (by rw [Fin.val_natCast,Nat.mod_eq_of_lt (v j).isLt])
  · intro d _ hd
    simp [torusCoordinateStep,Pi.single_eq_of_ne (Ne.symm hd)]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- Only the trivial character has zero energy. -/
theorem torusCharEigenvalue_pos_of_nontrivial (ψ : AddChar (Vertex L) ℂ)
    (nontrivial : ψ ≠ 0) : 0 < torusCharEigenvalue ψ := by
  by_contra! h
  have zero := le_antisymm h (torusCharEigenvalue_nonneg ψ)
  have terms (d : Axis) : 0 ≤ 2-2*(ψ (torusCoordinateStep d)).re := by
    have leOne := (Complex.re_le_norm (ψ (torusCoordinateStep d))).trans_eq (ψ.norm_apply _)
    linarith
  have stepOne (d : Axis) : ψ (torusCoordinateStep d) = 1 := by
    have ub := Finset.single_le_sum (f := fun i : Axis => 2-2*(ψ (torusCoordinateStep i)).re)
      (fun i _ => terms i) (Finset.mem_univ d)
    change 2-2*(ψ (torusCoordinateStep d)).re ≤ torusCharEigenvalue ψ at ub
    rw [zero] at ub
    have re : (ψ (torusCoordinateStep d)).re = 1 := by linarith only [ub,terms d]
    have imSq := Complex.sq_norm_sub_sq_re (ψ (torusCoordinateStep d))
    rw [ψ.norm_apply,re,sub_self] at imSq
    have im : (ψ (torusCoordinateStep d)).im = 0 := sq_eq_zero_iff.mp imSq.symm
    exact Complex.ext (by simpa using re) (by simpa using im)
  have all (v : Vertex L) (S : Finset Axis) : ψ (∑ d ∈ S, (v d).val • torusCoordinateStep d) = 1 := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert d T hd ih =>
      rw [Finset.sum_insert hd,ψ.map_add_eq_mul,ψ.map_nsmul_eq_pow,ih,stepOne,one_pow,mul_one]
  apply nontrivial
  ext v
  change ψ v = 1
  rw [← coordinate_steps_generate v]
  exact all v Finset.univ

private theorem mode_norm_sq (ψ : AddChar (Vertex L) ℂ) (s : Bits (Vertex L)) :
    ‖torusSpinMode ψ s‖^2 =
      ∑ u, ∑ v, spinSign (s u) * spinSign (s v) * (ψ (u-v)).re := by
  unfold torusSpinMode
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.re_sum,Complex.im_sum,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
  rw [Finset.sum_mul,Finset.sum_mul]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  rw [sub_eq_add_neg u v,ψ.map_add_eq_mul,ψ.map_neg_eq_conj]
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

/-- The real Fourier transform of the two-point function based at the
origin, with the same finite Gibbs law as the chamber estimates. -/
def torusCorrelationFourier (K : ℝ) (ψ : AddChar (Vertex L) ℂ) : ℝ :=
  ∑ z, (ψ z).re * isingCorrelation (graph L) (fun _ => K) 0 z

set_option maxHeartbeats 1300000 in
theorem torus_spinMode_secondMoment_eq_fourier {K : ℝ} (hK : 0 ≤ K)
    (ψ : AddChar (Vertex L) ℂ) :
    (∑ s, isingWeight (graph L) (fun _ => K) s * ‖torusSpinMode ψ s‖^2) /
      (∑ s, isingWeight (graph L) (fun _ => K) s) =
        (Fintype.card (Vertex L) : ℝ) * torusCorrelationFourier K ψ := by
  let G := graph L
  let W := isingWeight G (fun _ => K)
  let Z := ∑ s, W s
  let A (u v : Vertex L) := ∑ s, W s * (spinSign (s u)*spinSign (s v))
  let p (u v : Vertex L) := (ψ (u-v)).re
  let corr := isingCorrelation G (fun _ => K)
  let term (s : Bits (Vertex L)) (u v : Vertex L) :=
    p u v * (W s * (spinSign (s u)*spinSign (s v)))
  have factor : (∑ s, W s * ‖torusSpinMode ψ s‖^2) = ∑ u, ∑ v, p u v * A u v := by
    calc
      _ = ∑ s, ∑ u, ∑ v, term s u v := by
        apply Finset.sum_congr rfl
        intro s _
        simp only [mode_norm_sq,Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
          unfold term p
          ring
      _ = ∑ u, ∑ s, ∑ v, term s u v := Finset.sum_comm
      _ = ∑ u, ∑ v, ∑ s, term s u v := Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = _ := by simp only [term,A,Finset.mul_sum]
  have enumerate :
      (letI : DecidableEq (Vertex L) := Classical.decEq _
       (Finset.univ : Finset (Bits (Vertex L)))) = Finset.univ :=
    congrArg (@Finset.univ (Bits (Vertex L))) (Subsingleton.elim _ _)
  have normalize (u v : Vertex L) : A u v/Z = corr u v := by
    unfold A Z corr isingCorrelation
    simp only [spinSign_add]
    rw [enumerate]
    congr 1
    exact Finset.sum_congr rfl fun s _ => by change W s * _ = _ * W s; ring
  have corr_rel (u v : Vertex L) : corr u v = corr 0 (u-v) := by
    calc
      _ = corr (u-v) 0 := by
        simpa only [corr,G,sub_eq_add_neg,add_neg_cancel] using
          (isingCorrelation_translation hK (-v) u v).symm
      _ = _ := isingCorrelation_swap _ _ _
  have row (v : Vertex L) :
      (∑ u, p u v * corr u v) = torusCorrelationFourier K ψ := by
    calc
      _ = ∑ u, (ψ (u-v)).re * corr 0 (u-v) := by
        exact Finset.sum_congr rfl fun u _ => by rw [corr_rel u v]
      _ = _ := by
        have shift := Equiv.sum_comp (Equiv.addRight (-v)) (fun z => (ψ z).re * corr 0 z)
        change (∑ u, (ψ (u + -v)).re * corr 0 (u + -v)) = _ at shift
        simpa only [sub_eq_add_neg,torusCorrelationFourier,corr,G] using shift
  change (∑ s, W s * ‖torusSpinMode ψ s‖^2)/Z = _
  rw [factor,Finset.sum_div]
  simp only [Finset.sum_div,mul_div_assoc,normalize]
  rw [Finset.sum_comm]
  simp [row,nsmul_eq_mul]

theorem torusCorrelationFourier_nonneg {K : ℝ} (hK : 0 ≤ K)
    (ψ : AddChar (Vertex L) ℂ) : 0 ≤ torusCorrelationFourier K ψ := by
  have numerator : 0 ≤ ∑ s, isingWeight (graph L) (fun _ => K) s * ‖torusSpinMode ψ s‖^2 :=
    Finset.sum_nonneg fun s _ => mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)
  have denominator : 0 ≤ ∑ s, isingWeight (graph L) (fun _ => K) s :=
    Finset.sum_nonneg fun _ _ => Real.exp_nonneg _
  have bound := div_nonneg numerator denominator
  rw [torus_spinMode_secondMoment_eq_fourier hK] at bound
  have cardPos : 0 < (Fintype.card (Vertex L) : ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := Vertex L))
  by_contra! h
  exact (not_lt_of_ge bound) (mul_neg_of_pos_of_neg cardPos h)

set_option maxHeartbeats 1000000 in
/-- The original Fourier two-point infrared bound on each nontrivial
character of the physical even torus. -/
theorem native_even_torus_fourier_correlation_le {N : ℕ} [NeZero (2*N)]
    (hL : 5 ≤ 2*N) {K : ℝ} (hK : 0 < K) (ψ : AddChar (Vertex (2*N)) ℂ)
    (nontrivial : ψ ≠ 0) :
    torusCorrelationFourier K ψ ≤ 1 / (K * torusCharEigenvalue ψ) := by
  have positive := torusCharEigenvalue_pos_of_nontrivial ψ nontrivial
  have moment := native_even_torus_infrared_mode hL hK ψ positive
  have cardPos : 0 < (Fintype.card (Vertex (2*N)) : ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := Vertex (2*N)))
  rw [torus_spinMode_secondMoment_eq_fourier hK.le] at moment
  apply (mul_le_mul_iff_right₀ cardPos).mp
  calc
    _ ≤ _ := moment
    _ = _ := by ring

end
end PaperA.Relay.ThreeTorus
-/
-- P1 END PaperA.RelayChamberThreeInfraredFourier

-- P1 SOURCE PaperA.RelayChamberThreeInfraredFrequencies block
/-
module

public import PaperA.RelayChamberThreeInfraredFourier
public import PaperA.IsingTorusInfraredFrequencies
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Explicit frequencies on the physical torus. The Fourier
Laplacian eigenvalue controls the square of the maximum cyclic
coordinate of the frequency. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped BigOperators Classical ComplexConjugate Fin.NatCast
open PaperA.Ising.Torus (cycleNorm coordDistance coordDistance_le_iff_offset)
open PaperA.Ising.GaussianReflection (coordinateCharacter cyclicCoordinateToZMod)

variable {L : ℕ} [NeZero L]

private theorem fin_cast_val_of_lt {a : ℕ} (h : a < L) : (a : Fin L).val = a := by
  rw [Fin.val_natCast,Nat.mod_eq_of_lt h]

def supBall (u : Vertex L) (k : ℕ) : Finset (Vertex L) :=
  Finset.univ.filter fun v => ∀ i, coordDistance (u i) (v i) ≤ k

omit [NeZero L] in
theorem mem_supBall {u v : Vertex L} {k : ℕ} :
    v ∈ supBall u k ↔ ∀ i, coordDistance (u i) (v i) ≤ k := by
  simp [supBall]

theorem supBall_card (u : Vertex L) {k : ℕ} (hk : 2 * k < L) :
    (supBall u k).card = (2 * k + 1) ^ 3 := by
  let e : (supBall u k) ≃ (Axis → Fin (2 * k + 1)) :=
    { toFun := fun v i => ⟨(v.val i - (u i - (k : Fin L))).val,
        Nat.lt_succ_iff.mpr ((coordDistance_le_iff_offset _ _ hk).mp (mem_supBall.mp v.property i))⟩
      invFun := fun a => ⟨fun i => (u i - (k : Fin L)) + ((a i).val : Fin L),
        mem_supBall.mpr fun i => (coordDistance_le_iff_offset _ _ hk).mpr (by
          rw [add_sub_cancel_left, fin_cast_val_of_lt (by have := (a i).isLt; omega)]
          exact Nat.le_of_lt_succ (a i).isLt)⟩
      left_inv := by
        intro v
        apply Subtype.ext
        funext i
        change (u i - (k : Fin L)) + (((v.val i - (u i - (k : Fin L))).val : ℕ) : Fin L) = _
        simp
      right_inv := by
        intro a
        funext i
        apply Fin.ext
        change (((u i - (k : Fin L)) + ((a i).val : Fin L)) - (u i - (k : Fin L))).val = _
        rw [add_sub_cancel_left, fin_cast_val_of_lt (by have := (a i).isLt; omega)] }
  rw [← Fintype.card_coe, Fintype.card_congr e]
  simp [Axis]

def supShell (u : Vertex L) (k : ℕ) : Finset (Vertex L) := supBall u k \ supBall u (k - 1)

theorem supShell_card (u : Vertex L) {k : ℕ} (hk : 2 * k < L) :
    (supShell u k).card = (2 * k + 1) ^ 3 - (2 * (k - 1) + 1) ^ 3 := by
  have hsub : supBall u (k - 1) ⊆ supBall u k := by
    intro v hv
    exact mem_supBall.mpr fun i => (mem_supBall.mp hv i).trans (Nat.sub_le _ _)
  rw [supShell, Finset.card_sdiff_of_subset hsub, supBall_card u hk, supBall_card u (by omega)]

/-- Product character indexed by three cyclic frequencies. -/
def torusFrequencyCharacter (a : Vertex L) : AddChar (Vertex L) ℂ where
  toFun v := ∏ d : Axis, coordinateCharacter (a d) (v d)
  map_zero_eq_one' := by
    simp [AddChar.map_zero_eq_one]
  map_add_eq_mul' u v := by
    simp only [Pi.add_apply,AddChar.map_add_eq_mul,Finset.prod_mul_distrib]

theorem torusFrequencyCharacter_step (a : Vertex L) (d : Axis) :
    torusFrequencyCharacter a (torusCoordinateStep d) = coordinateCharacter (a d) 1 := by
  change (∏ i : Axis, coordinateCharacter (a i) (torusCoordinateStep d i)) =
    coordinateCharacter (a d) 1
  rw [Finset.prod_eq_single d]
  · simp [torusCoordinateStep]
  · intro j _ hj
    simp [torusCoordinateStep,Pi.single_eq_of_ne hj]
  · intro h
    exact (h (Finset.mem_univ _)).elim

private theorem coordinate_eq_nsmul_one (b : Fin L) : b.val • (1 : Fin L) = b := by
  have multiple (n : ℕ) : n • (1 : Fin L) = (n : Fin L) := by
    induction n with
    | zero => simp
    | succ n ih => rw [succ_nsmul,ih,Nat.cast_succ]
  rw [multiple]
  exact Fin.ext (by rw [Fin.val_natCast,Nat.mod_eq_of_lt b.isLt])

private theorem coordinateCharacter_injective_at_one :
    Function.Injective (fun a : Fin L => coordinateCharacter a 1) := by
  intro a b eq
  change coordinateCharacter a 1 = coordinateCharacter b 1 at eq
  apply (ZMod.finEquiv L).injective
  apply AddChar.zmodAddEquiv.injective
  ext x
  obtain ⟨y,rfl⟩ := (ZMod.finEquiv L).surjective x
  change coordinateCharacter a y = coordinateCharacter b y
  conv_lhs => rw [← coordinate_eq_nsmul_one y,AddChar.map_nsmul_eq_pow,eq]
  rw [← AddChar.map_nsmul_eq_pow,coordinate_eq_nsmul_one]

theorem torusFrequencyCharacter_injective :
    Function.Injective (torusFrequencyCharacter (L := L)) := by
  intro a b eq
  funext d
  apply coordinateCharacter_injective_at_one
  have step := congrArg (fun ψ : AddChar (Vertex L) ℂ => ψ (torusCoordinateStep d)) eq
  simpa only [torusFrequencyCharacter_step] using step

def torusFrequencyEquiv : Vertex L ≃ AddChar (Vertex L) ℂ :=
  Equiv.ofBijective torusFrequencyCharacter
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨torusFrequencyCharacter_injective,AddChar.card_eq.symm⟩)

@[simp] theorem torusFrequencyEquiv_apply (a : Vertex L) :
    torusFrequencyEquiv a = torusFrequencyCharacter a := rfl

@[simp] theorem torusFrequencyCharacter_zero : torusFrequencyCharacter (0 : Vertex L) = 0 := by
  ext v
  change (∏ d : Axis, coordinateCharacter 0 (v d)) = 1
  have oneEq : AddChar.circleEquivComplex (1 : AddChar (ZMod L) Circle) =
      (1 : AddChar (ZMod L) ℂ) := by
    change AddChar.circleEquivComplex (0 : AddChar (ZMod L) Circle) = (0 : AddChar (ZMod L) ℂ)
    exact map_zero _
  simp [coordinateCharacter,cyclicCoordinateToZMod,oneEq]

/-- The maximum folded cyclic frequency. -/
def frequencyRadius (a : Vertex L) : ℕ :=
  Finset.univ.sup fun d : Axis => cycleNorm (a d)

theorem frequencyRadius_le_iff (a : Vertex L) (r : ℕ) :
    frequencyRadius a ≤ r ↔ a ∈ supBall (0 : Vertex L) r := by
  rw [mem_supBall,frequencyRadius,Finset.sup_le_iff]
  simp [coordDistance]

private theorem cycleNorm_double_le (a : Fin L) : 2*cycleNorm a ≤ L := by
  unfold cycleNorm
  by_cases az : a = 0
  · simp [az]
  · rw [Fin.val_neg,ite_eq_right az]
    have := a.isLt
    omega

theorem frequencyRadius_double_le (a : Vertex L) : 2*frequencyRadius a ≤ L := by
  obtain ⟨d,_,eq⟩ := Finset.exists_mem_eq_sup
    (Finset.univ : Finset Axis) Finset.univ_nonempty (fun d => cycleNorm (a d))
  unfold frequencyRadius
  rw [eq]
  exact cycleNorm_double_le _

theorem frequencyRadius_eq_zero_iff (a : Vertex L) :
    frequencyRadius a = 0 ↔ a = 0 := by
  constructor
  · intro zero
    have mem := (frequencyRadius_le_iff a 0).mp zero.le
    have dist := mem_supBall.mp mem
    funext d
    have dn := dist d
    change cycleNorm (a d - 0) ≤ 0 at dn
    rw [sub_zero] at dn
    by_contra ne
    change a d ≠ (0 : Fin L) at ne
    have valNZ : (a d).val ≠ 0 := fun h => ne (Fin.ext h)
    unfold cycleNorm at dn
    rw [Fin.val_neg,ite_eq_right ne] at dn
    have := (a d).isLt
    omega
  · rintro rfl
    simp [frequencyRadius,cycleNorm]

private theorem coordinateCharacter_re_one (a : Fin L) :
    (coordinateCharacter a 1).re = Real.cos (2*Real.pi*(a.val : ℝ)/L) := by
  have castEq : ZMod.finEquiv L a = ((a.val : ℤ) : ZMod L) := by
    rw [Int.cast_natCast]
    cases L with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n =>
      change a = (a.val : Fin (n+1))
      exact Fin.ext (by rw [Fin.val_natCast,Nat.mod_eq_of_lt a.isLt])
  have oneEq : cyclicCoordinateToZMod (L := L) 1 = 1 := by
    cases L with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n => rfl
  rw [coordinateCharacter,AddChar.compAddMonoidHom_apply,oneEq,castEq,AddChar.zmodAddEquiv_apply]
  change ((AddChar.zmod L ((a.val : ℤ) : ZMod L) (1 : ZMod L) : Circle) : ℂ).re = _
  rw [show (1 : ZMod L) = ((1 : ℤ) : ZMod L) from Int.cast_one.symm,AddChar.zmod_intCast, Circle.coe_exp]
  simp only [Int.cast_natCast,Int.cast_one,mul_one,Complex.exp_mul_I,Complex.add_re,Complex.mul_re,
    Complex.I_re,Complex.I_im,Complex.cos_ofReal_re,Complex.sin_ofReal_im,sub_zero,mul_zero,add_zero]
  rw [← mul_div_assoc]

private theorem cos_cycleNorm (a : Fin L) :
    Real.cos (2*Real.pi*(cycleNorm a : ℝ)/L) = Real.cos (2*Real.pi*(a.val : ℝ)/L) := by
  by_cases h : a.val ≤ (-a).val
  · simp [cycleNorm,min_eq_left h]
  · have ne : a ≠ 0 := by rintro rfl; exact h (by simp)
    unfold cycleNorm
    rw [min_eq_right (le_of_not_ge h),Fin.val_neg,ite_eq_right ne]
    rw [Nat.cast_sub (le_of_lt a.isLt)]
    have Lpos : (0 : ℝ) < L := by exact_mod_cast (NeZero.pos L)
    rw [show 2*Real.pi*((L : ℝ)-(a.val : ℝ))/L =
      2*Real.pi-2*Real.pi*(a.val : ℝ)/L by field_simp [Lpos.ne']]
    exact Real.cos_two_pi_sub _

private theorem coordinate_energy_lower (a : Fin L) :
    16*(cycleNorm a : ℝ)^2/(L : ℝ)^2 ≤ 2-2*(coordinateCharacter a 1).re := by
  have Lpos : (0 : ℝ) < L := by exact_mod_cast (NeZero.pos L)
  let t := (cycleNorm a : ℝ)/L
  have t0 : 0 ≤ t := div_nonneg (Nat.cast_nonneg _) Lpos.le
  have tHalf : t ≤ 1/2 := by
    apply (div_le_iff₀ Lpos).mpr
    have h : (2 : ℝ)*(cycleNorm a : ℝ) ≤ L := by exact_mod_cast cycleNorm_double_le a
    linarith
  have bound : 2*t ≤ Real.sin (Real.pi*t) := by
    have h := Real.mul_le_sin (mul_nonneg Real.pi_pos.le t0)
      (by linarith only [mul_le_mul_of_nonneg_left tHalf Real.pi_pos.le])
    convert h using 1
    field_simp [Real.pi_ne_zero]
  have sq := pow_le_pow_left₀ (by positivity : 0 ≤ 2*t) bound 2
  rw [coordinateCharacter_re_one,← cos_cycleNorm,
    show 2*Real.pi*(cycleNorm a : ℝ)/L = 2*(Real.pi*t) by dsimp [t]; ring,
    Real.cos_two_mul_eq_one_sub]
  rw [show 16*(cycleNorm a : ℝ)^2/(L : ℝ)^2 = 4*(2*t)^2 by dsimp [t]; ring]
  linarith only [sq]

/-- The cosine dispersion relation bounds the inverse Laplacian on each
frequency shell by a constant times the reciprocal square of the shell. -/
theorem torusFrequency_eigenvalue_lower (a : Vertex L) :
    16*(frequencyRadius a : ℝ)^2 / (L : ℝ)^2 ≤ torusCharEigenvalue (torusFrequencyCharacter a) := by
  obtain ⟨d,_,eq⟩ := Finset.exists_mem_eq_sup
    (Finset.univ : Finset Axis) Finset.univ_nonempty (fun d => cycleNorm (a d))
  change frequencyRadius a = cycleNorm (a d) at eq
  rw [eq]
  refine (coordinate_energy_lower (a d)).trans ?_
  unfold torusCharEigenvalue
  have termNonneg (i : Axis) :
      0 ≤ 2-2*(torusFrequencyCharacter a (torusCoordinateStep i)).re := by
    rw [torusFrequencyCharacter_step]
    exact (by positivity : 0 ≤ 16*(cycleNorm (a i):ℝ)^2/(L:ℝ)^2).trans (coordinate_energy_lower _)
  simpa only [torusFrequencyCharacter_step] using
    Finset.single_le_sum (f := fun i : Axis => 2-2*(torusFrequencyCharacter a (torusCoordinateStep i)).re)
      (fun i _ => termNonneg i) (Finset.mem_univ d)

end
end PaperA.Relay.ThreeTorus
-/
-- P1 END PaperA.RelayChamberThreeInfraredFrequencies

-- P1 SOURCE PaperA.RelayChamberThreeInfraredMode block
/-
module

public import PaperA.RelayChamberThreeGaussianDomination
public import PaperA.IsingGaussianSecondMoment
public import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality

/-! Discrete summation by parts and the finite spin-wave inequality on
the native three-dimensional torus. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped BigOperators Classical ComplexConjugate Fin.NatCast
open PaperA.FK PaperA.Cubical PaperA.Ising
open PaperA.Ising.GaussianReflection (perturbedBondEnergy spinGradientPairing ising_gradient_secondMoment_of_gaussian_domination)

variable {L : ℕ} [NeZero L]

def torusCoordinateStep (d : Axis) : Vertex L := Pi.single d 1

theorem shift_eq_add_step (d : Axis) (v : Vertex L) :
    shift v d = v + torusCoordinateStep d := by
  funext i
  by_cases eq : i = d
  · subst i
    simp [shift,torusCoordinateStep]
  · simp [shift,torusCoordinateStep,eq]

/-- The nonnegative discrete Laplacian with one forward and one backward
neighbor in each lattice direction. -/
def torusLaplacian {A : Type*} [AddCommGroup A] (h : Vertex L → A) (v : Vertex L) : A :=
  ∑ d : Axis, (h v + h v - h (v + torusCoordinateStep d) - h (v - torusCoordinateStep d))

private theorem sum_axis_diff (d : Axis) (f h : Vertex L → ℝ) :
    (∑ v, (f v-f (v+torusCoordinateStep d)) * (h v-h (v+torusCoordinateStep d))) =
      ∑ v, f v * (h v+h v-h (v+torusCoordinateStep d)-h (v-torusCoordinateStep d)) := by
  let e : Vertex L := torusCoordinateStep d
  let a (v : Vertex L) := f v * (h v - h (v+e))
  let b (v : Vertex L) := f v * (h v - h (v-e))
  have translate : (∑ v, b (v+e)) = ∑ v, b v := Equiv.sum_comp (Equiv.addRight e) b
  calc
    _ = ∑ v, (a v + b (v+e)) := by
      exact Finset.sum_congr rfl fun v _ => by
        dsimp only [a,b]
        rw [add_sub_cancel_right]
        change (f v-f (v+e)) * (h v-h (v+e)) = _
        ring
    _ = ∑ v, (a v + b v) := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,translate]
    _ = _ := Finset.sum_congr rfl fun v _ => by dsimp only [a,b,e]; ring

/-- Summation by parts for the forward-indexed native bonds. -/
theorem native_bond_pairing_eq_laplacian (f h : Vertex L → ℝ) :
    (∑ e : Bond L, (f ((graph L).src e)-f ((graph L).dst e)) *
        (h ((graph L).src e)-h ((graph L).dst e))) =
      ∑ v, f v * torusLaplacian h v := by
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ d : Axis, ∑ v, (f v-f (v+torusCoordinateStep d)) * (h v-h (v+torusCoordinateStep d)) := by
      exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun v _ => by
        change (f v-f (shift v d)) * (h v-h (shift v d)) = _
        rw [shift_eq_add_step]
    _ = ∑ d : Axis, ∑ v, f v * (h v+h v-h (v+torusCoordinateStep d)-h (v-torusCoordinateStep d)) :=
      Finset.sum_congr rfl fun d _ => sum_axis_diff d f h
    _ = _ := by
      rw [Finset.sum_comm]
      unfold torusLaplacian
      simp only [Finset.mul_sum]

theorem native_bond_energy_eq_laplacian (h : Vertex L → ℝ) :
    perturbedBondEnergy (graph L) h = ∑ v, h v * torusLaplacian h v := by
  simpa only [perturbedBondEnergy,pow_two] using native_bond_pairing_eq_laplacian h h

private theorem native_even_torus_gradient_secondMoment {N : ℕ} [NeZero (2*N)]
    (hL : 5 ≤ 2*N) {K : ℝ} (hK : 0 < K) (h : Vertex (2*N) → ℝ) :
    (∑ s, isingWeight (graph (2*N)) (fun _ => K) s *
      (spinGradientPairing (graph (2*N)) s h)^2) /
      (∑ s, isingWeight (graph (2*N)) (fun _ => K) s) ≤
        perturbedBondEnergy (graph (2*N)) h / K := by
  have bound := ising_gradient_secondMoment_of_gaussian_domination (graph (2*N)) hK h
    (fun a => native_even_torus_gaussian_domination hL (K := K/2) (by positivity) a)
  have enumerations :
      (letI : DecidableEq (Vertex (2*N)) := Classical.decEq _
       (Finset.univ : Finset (Bits (Vertex (2*N))))) = Finset.univ :=
    congrArg (@Finset.univ (Bits (Vertex (2*N)))) (Subsingleton.elim _ _)
  rw [enumerations] at bound
  exact bound

/-- The Laplacian energy of an additive character of the physical torus. -/
def torusCharEigenvalue (ψ : AddChar (Vertex L) ℂ) : ℝ :=
  ∑ d : Axis, (2 - 2 * (ψ (torusCoordinateStep d)).re)

theorem torusCharEigenvalue_nonneg (ψ : AddChar (Vertex L) ℂ) :
    0 ≤ torusCharEigenvalue ψ := by
  unfold torusCharEigenvalue
  apply Finset.sum_nonneg
  intro d _
  have re : (ψ (torusCoordinateStep d)).re ≤ 1 :=
    (Complex.re_le_norm _).trans_eq (ψ.norm_apply _)
  linarith

theorem torusLaplacian_char_re (ψ : AddChar (Vertex L) ℂ) (v : Vertex L) :
    torusLaplacian (fun u => (ψ u).re) v = torusCharEigenvalue ψ * (ψ v).re := by
  unfold torusLaplacian torusCharEigenvalue
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d _
  dsimp only
  rw [ψ.map_add_eq_mul,sub_eq_add_neg v (torusCoordinateStep d),ψ.map_add_eq_mul,ψ.map_neg_eq_conj]
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem torusLaplacian_char_im (ψ : AddChar (Vertex L) ℂ) (v : Vertex L) :
    torusLaplacian (fun u => (ψ u).im) v = torusCharEigenvalue ψ * (ψ v).im := by
  unfold torusLaplacian torusCharEigenvalue
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d _
  dsimp only
  rw [ψ.map_add_eq_mul,sub_eq_add_neg v (torusCoordinateStep d),ψ.map_add_eq_mul,ψ.map_neg_eq_conj]
  simp only [Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

/-- The unnormalized Fourier amplitude of one spin configuration. -/
def torusSpinMode (ψ : AddChar (Vertex L) ℂ) (s : Bits (Vertex L)) : ℂ :=
  ∑ v, (spinSign (s v) : ℂ) * ψ v

set_option maxHeartbeats 1200000 in
private theorem torus_eigenfunction_secondMoment {N : ℕ} [NeZero (2*N)]
    (hL : 5 ≤ 2*N) {K ell : ℝ} (hK : 0 < K) (hell : 0 < ell) (h : Vertex (2*N) → ℝ)
    (eigen : ∀ v, torusLaplacian h v = ell*h v) :
    ell * (∑ s, isingWeight (graph (2*N)) (fun _ => K) s * (∑ v, spinSign (s v)*h v)^2) ≤
      (∑ s, isingWeight (graph (2*N)) (fun _ => K) s) * (∑ v, (h v)^2) / K := by
  let G := graph (2*N)
  let W := isingWeight G (fun _ => K)
  let Z := ∑ s, W s
  let M := ∑ s, W s * (∑ v, spinSign (s v) * h v)^2
  let Q := ∑ v, (h v)^2
  have zPos : 0 < Z := by
    apply Finset.sum_pos
    · intro s _
      exact Real.exp_pos _
    · exact ⟨0,Finset.mem_univ _⟩
  have energy : perturbedBondEnergy G h = ell*Q := by
    rw [native_bond_energy_eq_laplacian h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by rw [eigen]; ring
  have pairing (s : Bits (Vertex (2*N))) :
      spinGradientPairing G s h = ell*(∑ v, spinSign (s v)*h v) := by
    dsimp only [spinGradientPairing,G]
    rw [native_bond_pairing_eq_laplacian (fun v => spinSign (s v)) h,Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by rw [eigen]; ring
  have numerator :
      (∑ s, W s * (spinGradientPairing G s h)^2) = ell^2*M := by
    unfold M
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [pairing]; ring
  have bound := native_even_torus_gradient_secondMoment hL hK h
  change (∑ s, W s * (spinGradientPairing G s h)^2)/Z ≤ perturbedBondEnergy G h/K at bound
  rw [numerator,energy] at bound
  have reduced := (div_le_div_iff₀ zPos hK).mp bound
  change ell*M ≤ Z*Q/K
  apply (le_div_iff₀ hK).mpr
  apply (mul_le_mul_iff_right₀ hell).mp
  linarith only [reduced]

set_option maxHeartbeats 1500000 in
/-- The finite normalized spin-wave moment at an arbitrary nonzero
Laplacian eigenvalue. The volume factor converts the unnormalized mode
to the conventional Fourier transform of the two-point function. -/
theorem native_even_torus_infrared_mode {N : ℕ} [NeZero (2*N)]
    (hL : 5 ≤ 2*N) {K : ℝ} (hK : 0 < K) (ψ : AddChar (Vertex (2*N)) ℂ)
    (hψ : 0 < torusCharEigenvalue ψ) :
    (∑ s, isingWeight (graph (2*N)) (fun _ => K) s * ‖torusSpinMode ψ s‖^2) /
      (∑ s, isingWeight (graph (2*N)) (fun _ => K) s) ≤
        (Fintype.card (Vertex (2*N)) : ℝ) / (K*torusCharEigenvalue ψ) := by
  let G := graph (2*N)
  let W := isingWeight G (fun _ => K)
  let Z := ∑ s, W s
  let ell := torusCharEigenvalue ψ
  let f (v : Vertex (2*N)) := (ψ v).re
  let g (v : Vertex (2*N)) := (ψ v).im
  have zPos : 0 < Z := by
    apply Finset.sum_pos
    · intro s _
      exact Real.exp_pos _
    · exact ⟨0,Finset.mem_univ _⟩
  have re := torus_eigenfunction_secondMoment hL hK hψ f (torusLaplacian_char_re ψ)
  have im := torus_eigenfunction_secondMoment hL hK hψ g (torusLaplacian_char_im ψ)
  have mode (s : Bits (Vertex (2*N))) :
      ‖torusSpinMode ψ s‖^2 = (∑ v, spinSign (s v)*f v)^2 + (∑ v, spinSign (s v)*g v)^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [torusSpinMode,Complex.mul_re,Complex.mul_im,f,g,pow_two]
  have total : (∑ v, (f v)^2) + (∑ v, (g v)^2) = (Fintype.card (Vertex (2*N)) : ℝ) := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _ : Vertex (2*N), (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro v _
        have normOne : ‖ψ v‖^2 = (1:ℝ) := by rw [ψ.norm_apply]; norm_num
        rw [Complex.sq_norm,Complex.normSq_apply] at normOne
        simpa only [f,g,pow_two] using normOne
      _ = _ := by simp
  have combined : ell*(∑ s, W s * ‖torusSpinMode ψ s‖^2) ≤
      Z * (Fintype.card (Vertex (2*N)) : ℝ) / K := by
    simp only [mode,mul_add,Finset.sum_add_distrib]
    rw [← total]
    rw [mul_add Z,add_div]
    exact add_le_add re im
  change (∑ s, W s * ‖torusSpinMode ψ s‖^2)/Z ≤
    (Fintype.card (Vertex (2*N)) : ℝ)/(K*ell)
  apply (div_le_div_iff₀ zPos (mul_pos hK hψ)).mpr
  have h := (le_div_iff₀ hK).mp combined
  linarith only [h]


end
end PaperA.Relay.ThreeTorus
-/
-- P1 END PaperA.RelayChamberThreeInfraredMode

-- P1 SOURCE PaperA.RelayChamberThreeInfraredModeEstimates block
/-
module

public import PaperA.RelayChamberThreeInfraredFrequencies
public import PaperA.RelayChamberThreeInfraredSpatialFourier

section RelayChamberThreeInfraredShellSums

/-! Three-dimensional mode counting for the first and square infrared
sums. The outermost Nyquist shell is included. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped BigOperators Classical

variable {L : ℕ} [NeZero L]

def frequencyShell (L : ℕ) [NeZero L] (r : ℕ) : Finset (Vertex L) :=
  Finset.univ.filter fun a => frequencyRadius a = r

theorem mem_frequencyShell {a : Vertex L} {r : ℕ} :
    a ∈ frequencyShell L r ↔ frequencyRadius a = r := by
  simp [frequencyShell]

theorem frequencyShell_eq_supShell {r : ℕ} (hr : 0 < r) :
    frequencyShell L r = supShell (0 : Vertex L) r := by
  ext a
  rw [mem_frequencyShell,supShell,Finset.mem_sdiff,
    ← frequencyRadius_le_iff,← frequencyRadius_le_iff]
  omega

/-- A quadratic cardinality bound, valid also on the last shell of an even
period where the two sides of the coordinate interval touch. -/
theorem frequencyShell_card_le (r : ℕ) (hr : 0 < r) :
    ((frequencyShell L r).card : ℝ) ≤ 26*(r : ℝ)^2 := by
  by_cases within : 2*r ≤ L
  · have sub : supBall (0 : Vertex L) (r-1) ⊆ supBall 0 r := by
      intro a ha
      apply (frequencyRadius_le_iff a r).mp
      exact ((frequencyRadius_le_iff a (r-1)).mpr ha).trans (Nat.sub_le _ _)
    have outer : (supBall (0 : Vertex L) r).card ≤ (2*r+1)^3 := by
      by_cases proper : 2*r < L
      · exact (supBall_card 0 proper).le
      · have equal : 2*r = L := by omega
        have total : Fintype.card (Vertex L) = L^3 := by simp [Vertex,Axis]
        calc
          _ ≤ Fintype.card (Vertex L) := Finset.card_le_univ _
          _ = L^3 := total
          _ ≤ _ := by rw [← equal]; exact Nat.pow_le_pow_left (by omega) _
    have inner := supBall_card (0 : Vertex L) (show 2*(r-1) < L by omega)
    rw [frequencyShell_eq_supShell hr,supShell,Finset.card_sdiff_of_subset sub,
      Nat.cast_sub (Finset.card_le_card sub),inner]
    push_cast
    rw [Nat.cast_sub (by omega : 1 ≤ r)]
    have outer' : ((supBall (0 : Vertex L) r).card : ℝ) ≤ (2*(r : ℝ)+1)^3 := by
      exact_mod_cast outer
    have rone : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have rp : 1 ≤ (r : ℝ)^2 := one_le_pow₀ rone
    simp only [Nat.cast_one]
    calc
      _ ≤ (2*(r : ℝ)+1)^3 - (2*((r : ℝ)-1)+1)^3 := sub_le_sub_right outer' _
      _ = 24*(r : ℝ)^2+2 := by ring
      _ ≤ _ := by linarith only [rp]
  · have empty : frequencyShell L r = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      have ha' := mem_frequencyShell.mp ha
      have bound := frequencyRadius_double_le a
      omega
    rw [empty,Finset.card_empty,Nat.cast_zero]
    positivity

private theorem sum_grouped_frequencyRadius (S : Finset ℕ) (f : Vertex L → ℝ) :
    (∑ a ∈ Finset.univ.filter (fun a : Vertex L => frequencyRadius a ∈ S), f a) =
      ∑ r ∈ S, ∑ a ∈ frequencyShell L r, f a := by
  let T := Finset.univ.filter fun a : Vertex L => frequencyRadius a ∈ S
  have maps (a : Vertex L) (ha : a ∈ T) : frequencyRadius a ∈ S :=
    (Finset.mem_filter.mp ha).2
  calc
    _ = ∑ r ∈ S, ∑ a ∈ T.filter (fun a => frequencyRadius a = r), f a :=
      (Finset.sum_fiberwise_of_maps_to maps f).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r hr
      have eq : T.filter (fun a => frequencyRadius a = r) = frequencyShell L r := by
        ext a
        simp only [T,frequencyShell,Finset.mem_filter,Finset.mem_univ,true_and]
        exact ⟨And.right,fun eq => ⟨eq.symm ▸ hr,eq⟩⟩
      rw [eq]

private theorem inverse_square_Ioc_le (m n : ℕ) (hm : 0 < m) (hmn : m ≤ n) :
    (∑ r ∈ Finset.Ioc m n, ((r : ℝ)^2)⁻¹) ≤ (m : ℝ)⁻¹ - (n : ℝ)⁻¹ := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    rw [Finset.sum_Ioc_succ_top h]
    have hn : (0 : ℝ) < n := by exact_mod_cast hm.trans_le h
    have hn' : 0 < (n : ℝ)+1 := by positivity
    have step : (((n : ℝ)+1)^2)⁻¹ ≤ (n : ℝ)⁻¹ - ((n : ℝ)+1)⁻¹ := by
      field_simp [hn.ne',hn'.ne']
      nlinarith
    push_cast
    linarith only [ih,step]

section Quantitative

variable {g : Vertex L → ℝ} {A : ℝ}
variable (hA : 0 ≤ A) (nonneg : ∀ a, 0 ≤ g a)
variable (infrared : ∀ a : Vertex L, a ≠ 0 →
  g a ≤ A*(L : ℝ)^2/(frequencyRadius a : ℝ)^2)

include hA infrared in
/-- Uniform envelope for inverse-square coefficients below a positive
cutoff, excluding the constant mode. -/
theorem frequency_low_sum_bound (m : ℕ) :
    (∑ a ∈ Finset.univ.filter (fun a : Vertex L => frequencyRadius a ∈ Finset.Icc 1 m), g a) ≤
      26*A*(L : ℝ)^2*(m : ℝ) := by
  rw [sum_grouped_frequencyRadius]
  have shell (r : ℕ) (hr : r ∈ Finset.Icc 1 m) :
      (∑ a ∈ frequencyShell L r, g a) ≤ 26*A*(L : ℝ)^2 := by
    have rPos : (0 : ℝ) < r := by exact_mod_cast (Finset.mem_Icc.mp hr).1
    calc
      _ ≤ ∑ _a ∈ frequencyShell L r, A*(L : ℝ)^2/(r : ℝ)^2 := by
        apply Finset.sum_le_sum
        intro a ha
        have rad := mem_frequencyShell.mp ha
        have ne : a ≠ 0 := by
          intro z
          have rz := (frequencyRadius_eq_zero_iff a).mpr z
          exact rPos.ne' (by exact_mod_cast rad.symm.trans rz)
        simpa only [rad] using infrared a ne
      _ = ((frequencyShell L r).card : ℝ) * (A*(L : ℝ)^2/(r : ℝ)^2) := by
        simp [nsmul_eq_mul]
      _ ≤ (26*(r : ℝ)^2) * (A*(L : ℝ)^2/(r : ℝ)^2) :=
        mul_le_mul_of_nonneg_right (frequencyShell_card_le r (by exact_mod_cast rPos)) (by positivity)
      _ = _ := by field_simp [rPos.ne']
  calc
    _ ≤ ∑ r ∈ Finset.Icc 1 m, 26*A*(L : ℝ)^2 := Finset.sum_le_sum shell
    _ = _ := by simp [nsmul_eq_mul,Nat.card_Icc,pow_two]; ring

include nonneg infrared in
/-- The squared high-frequency envelope in three dimensions is controlled
by the inverse cutoff. -/
theorem frequency_high_square_sum_bound (m : ℕ) (hm : 0 < m) (fit : m ≤ L/2) :
    (∑ a ∈ Finset.univ.filter (fun a : Vertex L => m < frequencyRadius a), (g a)^2) ≤
      26*A^2*(L : ℝ)^4*(m : ℝ)⁻¹ := by
  have support : (Finset.univ.filter fun a : Vertex L => m < frequencyRadius a) =
      (Finset.univ.filter fun a : Vertex L => frequencyRadius a ∈ Finset.Ioc m (L/2)) := by
    ext a
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Ioc]
    exact ⟨fun h => ⟨h,by have := frequencyRadius_double_le a; omega⟩,And.left⟩
  rw [support,sum_grouped_frequencyRadius]
  have shell (r : ℕ) (hr : r ∈ Finset.Ioc m (L/2)) :
      (∑ a ∈ frequencyShell L r, (g a)^2) ≤ 26*A^2*(L : ℝ)^4*((r : ℝ)^2)⁻¹ := by
    have hr' : 0 < r := hm.trans (Finset.mem_Ioc.mp hr).1
    have rPos : (0 : ℝ) < r := by exact_mod_cast hr'
    calc
      _ ≤ ∑ _a ∈ frequencyShell L r, (A*(L : ℝ)^2/(r : ℝ)^2)^2 := by
        apply Finset.sum_le_sum
        intro a ha
        have rad := mem_frequencyShell.mp ha
        have ne : a ≠ 0 := by
          intro z
          exact hr'.ne' (rad.symm.trans ((frequencyRadius_eq_zero_iff a).mpr z))
        exact pow_le_pow_left₀ (nonneg a) (by simpa only [rad] using infrared a ne) 2
      _ = ((frequencyShell L r).card : ℝ) * (A*(L : ℝ)^2/(r : ℝ)^2)^2 := by
        simp [nsmul_eq_mul]
      _ ≤ (26*(r : ℝ)^2) * (A*(L : ℝ)^2/(r : ℝ)^2)^2 :=
        mul_le_mul_of_nonneg_right (frequencyShell_card_le r hr') (by positivity)
      _ = _ := by field_simp [rPos.ne']
  calc
    _ ≤ ∑ r ∈ Finset.Ioc m (L/2), 26*A^2*(L : ℝ)^4*((r : ℝ)^2)⁻¹ := Finset.sum_le_sum shell
    _ = 26*A^2*(L : ℝ)^4*(∑ r ∈ Finset.Ioc m (L/2), ((r : ℝ)^2)⁻¹) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((inverse_square_Ioc_le m (L/2) hm fit).trans
        (sub_le_self _ (by positivity))) (by positivity)

end Quantitative
end
end PaperA.Relay.ThreeTorus

end
end RelayChamberThreeInfraredShellSums

section RelayChamberThreeInfraredSpatialRows

/-! Local spatial sums from the low and high parts of the discrete
Fourier transform. These are the two norms used by the critical
window comparison. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped BigOperators Classical ComplexConjugate
open PaperA.Ising.Torus (cycleNorm coordDistance cycleNorm_add)
open PaperA.Ising.GaussianReflection (finiteFourier finiteFourierInverse finiteFourierInverse_parseval finiteFourier_real_nonnegative_norm_le finiteFourier_parseval)

variable {L : ℕ} [NeZero L]

def torusFrequencyCorrelation (K : ℝ) (a : Vertex L) : ℝ :=
  torusCorrelationFourier K (torusFrequencyCharacter a)

def lowSpectralMass (L : ℕ) [NeZero L] (K : ℝ) (m : ℕ) : ℝ :=
  (∑ a ∈ Finset.univ.filter (fun a : Vertex L => frequencyRadius a ≤ m),
    torusFrequencyCorrelation K a) / (Fintype.card (Vertex L) : ℝ)

def highSpectralSquareMass (L : ℕ) [NeZero L] (K : ℝ) (m : ℕ) : ℝ :=
  (∑ a ∈ Finset.univ.filter (fun a : Vertex L => m < frequencyRadius a),
    (torusFrequencyCorrelation K a)^2) / (Fintype.card (Vertex L) : ℝ)

private theorem sum_torusFrequency {R : Type*} [AddCommMonoid R]
    (f : AddChar (Vertex L) ℂ → R) :
    (∑ ψ, f ψ) = ∑ a, f (torusFrequencyCharacter a) := by
  simpa only [torusFrequencyEquiv_apply] using (Equiv.sum_comp (torusFrequencyEquiv (L := L)) f).symm

private theorem torusVolume_pos (L : ℕ) [NeZero L] : 0 < (Fintype.card (Vertex L) : ℝ) := by
  exact_mod_cast (Fintype.card_pos (α := Vertex L))

theorem torusFrequencyCorrelation_nonneg {K : ℝ} (hK : 0 ≤ K) (a : Vertex L) :
    0 ≤ torusFrequencyCorrelation K a := torusCorrelationFourier_nonneg hK _

private def lowCoefficients (K : ℝ) (m : ℕ) (ψ : AddChar (Vertex L) ℂ) : ℂ :=
  if frequencyRadius (torusFrequencyEquiv.symm ψ) ≤ m then (torusCorrelationFourier K ψ : ℂ) else 0

private def highCoefficients (K : ℝ) (m : ℕ) (ψ : AddChar (Vertex L) ℂ) : ℂ :=
  if m < frequencyRadius (torusFrequencyEquiv.symm ψ) then (torusCorrelationFourier K ψ : ℂ) else 0

private theorem lowCoefficients_frequency (K : ℝ) (m : ℕ) (a : Vertex L) :
    lowCoefficients K m (torusFrequencyCharacter a) =
      if frequencyRadius a ≤ m then (torusFrequencyCorrelation K a : ℂ) else 0 := by
  have inv : torusFrequencyEquiv.symm (torusFrequencyCharacter a) = a :=
    (torusFrequencyEquiv (L := L)).symm_apply_apply a
  simp only [lowCoefficients,torusFrequencyCorrelation,inv]

private theorem highCoefficients_frequency (K : ℝ) (m : ℕ) (a : Vertex L) :
    highCoefficients K m (torusFrequencyCharacter a) =
      if m < frequencyRadius a then (torusFrequencyCorrelation K a : ℂ) else 0 := by
  have inv : torusFrequencyEquiv.symm (torusFrequencyCharacter a) = a :=
    (torusFrequencyEquiv (L := L)).symm_apply_apply a
  simp only [highCoefficients,torusFrequencyCorrelation,inv]

private theorem coefficient_split (K : ℝ) (m : ℕ) (ψ : AddChar (Vertex L) ℂ) :
    (torusCorrelationFourier K ψ : ℂ) = lowCoefficients K m ψ + highCoefficients K m ψ := by
  by_cases hm : frequencyRadius (torusFrequencyEquiv.symm ψ) ≤ m
  · rw [lowCoefficients,highCoefficients,ite_eq_left hm,ite_eq_right (not_lt_of_ge hm),add_zero]
  · rw [lowCoefficients,highCoefficients,ite_eq_right hm,ite_eq_left (lt_of_not_ge hm),zero_add]

private theorem low_inverse_norm_le {K : ℝ} (hK : 0 ≤ K) (m : ℕ) (v : Vertex L) :
    ‖finiteFourierInverse (lowCoefficients K m) v‖ ≤ lowSpectralMass L K m := by
  let V := (Fintype.card (Vertex L) : ℝ)
  have size : 0 < V := torusVolume_pos L
  have mass : (∑ ψ : AddChar (Vertex L) ℂ, ‖lowCoefficients K m ψ‖) =
      ∑ a ∈ Finset.univ.filter (fun a : Vertex L => frequencyRadius a ≤ m),
        torusFrequencyCorrelation K a := by
    rw [sum_torusFrequency,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a _
    rw [lowCoefficients_frequency]
    split
    · simp [Complex.norm_real,Real.norm_of_nonneg (torusFrequencyCorrelation_nonneg hK a)]
    · simp
  unfold finiteFourierInverse lowSpectralMass
  rw [norm_mul,norm_inv,Complex.norm_natCast,div_eq_inv_mul,← mass]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr size.le)
  refine (norm_sum_le _ _).trans_eq ?_
  simp only [norm_mul,AddChar.norm_apply,mul_one]

private theorem high_inverse_square_sum (K : ℝ) (m : ℕ) :
    (∑ v : Vertex L, ‖finiteFourierInverse (highCoefficients K m) v‖^2) = highSpectralSquareMass L K m := by
  rw [finiteFourierInverse_parseval]
  unfold highSpectralSquareMass
  congr 1
  rw [sum_torusFrequency,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  rw [highCoefficients_frequency]
  split <;> simp [Complex.norm_real,sq_abs]

/-- Local square-sum estimate from the low-mode mass and the global
high-mode square sum. -/
theorem torus_spatial_square_sum_of_spectrum {K : ℝ} (hK : 0 ≤ K)
    (m : ℕ) (S : Finset (Vertex L)) :
    (∑ v ∈ S, (torusSpatialCorrelation K v)^2) ≤
      2*(S.card : ℝ)*(lowSpectralMass L K m)^2 + 2*highSpectralSquareMass L K m := by
  let lo := finiteFourierInverse (V := Vertex L) (lowCoefficients K m)
  let hi := finiteFourierInverse (V := Vertex L) (highCoefficients K m)
  have split (v : Vertex L) : (torusSpatialCorrelation K v : ℂ) = lo v + hi v := by
    rw [← torusSpatialCorrelation_fourier_inversion hK v]
    unfold lo hi finiteFourierInverse
    simp only [coefficient_split K m,add_mul,Finset.sum_add_distrib,mul_add]
  have localBound (v : Vertex L) :
      (torusSpatialCorrelation K v)^2 ≤ 2*(lowSpectralMass L K m)^2 + 2*‖hi v‖^2 := by
    have low := low_inverse_norm_le hK m v
    have hs := norm_add_le (lo v) (hi v)
    rw [← split,Complex.norm_real] at hs
    have hg : (torusSpatialCorrelation K v)^2 = ‖torusSpatialCorrelation K v‖^2 := by
      rw [Real.norm_eq_abs,sq_abs]
    have hg' := pow_le_pow_left₀ (norm_nonneg _) hs 2
    have loSq := pow_le_pow_left₀ (norm_nonneg _) low 2
    rw [hg]
    calc
      _ ≤ (‖lo v‖ + ‖hi v‖)^2 := hg'
      _ ≤ 2*(‖lo v‖^2) + 2*(‖hi v‖^2) := by nlinarith only [sq_nonneg (‖lo v‖-‖hi v‖)]
      _ ≤ _ := by linarith only [loSq]
  have subset :
      (∑ v ∈ S, ‖hi v‖^2) ≤ highSpectralSquareMass L K m := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (f := fun v => ‖hi v‖^2) (fun v _ _ => sq_nonneg _)
    exact h.trans_eq (high_inverse_square_sum K m)
  calc
    _ ≤ ∑ v ∈ S, (2*(lowSpectralMass L K m)^2 + 2*‖hi v‖^2) := Finset.sum_le_sum (fun v _ => localBound v)
    _ = 2*(S.card : ℝ)*(lowSpectralMass L K m)^2 + 2*(∑ v ∈ S, ‖hi v‖^2) := by
      rw [Finset.sum_add_distrib,Finset.mul_sum]
      simp [nsmul_eq_mul]
      ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left subset (show 0 ≤ (2 : ℝ) by norm_num))

private def indicator (S : Finset (Vertex L)) (v : Vertex L) : ℝ := if v ∈ S then 1 else 0

omit [NeZero L] in
private theorem indicator_sum (S : Finset (Vertex L)) :
    (∑ v, indicator S v) = (S.card : ℝ) := by
  unfold indicator
  rw [← Finset.sum_filter]
  simp [show Finset.univ.filter (fun v => v ∈ S) = S from by ext v; simp]

omit [NeZero L] in
private theorem indicator_square_sum (S : Finset (Vertex L)) :
    (∑ v, (indicator S v)^2) = (S.card : ℝ) := by
  rw [← indicator_sum]
  exact Finset.sum_congr rfl fun v _ => by unfold indicator; split <;> norm_num

private theorem indicator_test_eq (K : ℝ) (S : Finset (Vertex L)) :
    (∑ x, ∑ y, indicator S x*indicator S y*torusSpatialCorrelation K (x-y)) =
      ∑ x ∈ S, ∑ y ∈ S, torusSpatialCorrelation K (x-y) := by
  have filter_eq : Finset.univ.filter (fun v => v ∈ S) = S := by ext v; simp
  rw [← filter_eq,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x ∈ S
  · rw [ite_eq_left hx,filter_eq,← filter_eq,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : y ∈ S <;> simp [indicator,hx,hy]
  · rw [ite_eq_right hx]
    simp [indicator,hx]

/-- Bound the covariance quadratic form of an indicator using the low
spectral mass and a uniform bound above the frequency cutoff. -/
theorem torus_indicator_test_of_spectrum {K : ℝ} (hK : 0 ≤ K)
    (m : ℕ) (S : Finset (Vertex L)) {H : ℝ} (hH : 0 ≤ H)
    (high : ∀ a : Vertex L, m < frequencyRadius a → torusFrequencyCorrelation K a ≤ H) :
    (∑ x ∈ S, ∑ y ∈ S, torusSpatialCorrelation K (x-y)) ≤
      (S.card : ℝ)^2*lowSpectralMass L K m + H*(S.card : ℝ) := by
  let f := indicator S
  let V := (Fintype.card (Vertex L) : ℝ)
  let W (a : Vertex L) := ‖finiteFourier (fun v => (f v : ℂ)) (torusFrequencyCharacter a)‖^2
  have Vpos : 0 < V := torusVolume_pos L
  have Wnonneg (a : Vertex L) : 0 ≤ W a := sq_nonneg _
  have cap (a : Vertex L) : W a ≤ (S.card : ℝ)^2 := by
    have le := finiteFourier_real_nonnegative_norm_le f (fun v => by unfold f indicator; split <;> norm_num)
      (torusFrequencyCharacter a)
    rw [indicator_sum S] at le
    exact pow_le_pow_left₀ (norm_nonneg _) le 2
  have squareMass : (∑ a, W a) = V*(S.card : ℝ) := by
    unfold W
    rw [← sum_torusFrequency (fun ψ => ‖finiteFourier (fun v => (f v : ℂ)) ψ‖^2),finiteFourier_parseval]
    congr 1
    simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs,f,indicator_square_sum]
  rw [← indicator_test_eq K S,torusSpatialCorrelation_test_quadratic hK,sum_torusFrequency]
  change V⁻¹*(∑ a, torusFrequencyCorrelation K a*W a) ≤ _
  have pointwise (a : Vertex L) :
      torusFrequencyCorrelation K a*W a ≤
        (if frequencyRadius a ≤ m then (S.card : ℝ)^2*torusFrequencyCorrelation K a else 0) +
          H*W a := by
    by_cases h : frequencyRadius a ≤ m
    · rw [ite_eq_left h]
      have nonnegative := torusFrequencyCorrelation_nonneg hK a
      have q := mul_le_mul_of_nonneg_left (cap a) nonnegative
      have extra := mul_nonneg hH (Wnonneg a)
      linarith only [q,extra]
    · rw [ite_eq_right h,zero_add]
      exact mul_le_mul_of_nonneg_right (high a (lt_of_not_ge h)) (Wnonneg a)
  calc
    _ ≤ V⁻¹*(∑ a, ((if frequencyRadius a ≤ m then (S.card : ℝ)^2*torusFrequencyCorrelation K a else 0)
          + H*W a)) := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun a _ => pointwise a))
            (inv_nonneg.mpr Vpos.le)
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_filter,← Finset.mul_sum,← Finset.mul_sum,squareMass]
      unfold lowSpectralMass
      change V⁻¹ * _ = (S.card : ℝ)^2 * ((_ : ℝ)/V) + _
      field_simp [Vpos.ne']

private theorem torus_supBall_sub_mem_double {d : ℕ} {u z : Vertex L}
    (hu : u ∈ supBall 0 d) (hz : z ∈ supBall 0 d) : u-z ∈ supBall 0 (2*d) := by
  apply mem_supBall.mpr
  intro j
  have a := (mem_supBall.mp hu j)
  have b := (mem_supBall.mp hz j)
  simp only [coordDistance,Pi.zero_apply,sub_zero] at a b ⊢
  change cycleNorm (u j-z j) ≤ 2*d
  rw [sub_eq_add_neg]
  refine (cycleNorm_add _ _).trans ?_
  have eq : cycleNorm (-z j) = cycleNorm (z j) := by simp [cycleNorm,min_comm]
  rw [eq]
  omega

/-- Positivity and translation reduce a local covariance row sum to the
indicator quadratic form on the double-radius ball. -/
theorem torus_ball_row_sum_le_indicator_test (K : ℝ) (hK : 0 ≤ K) (d : ℕ) :
    (((supBall (0 : Vertex L) d).card : ℝ) *
      ∑ z ∈ supBall (0 : Vertex L) d, torusSpatialCorrelation K z) ≤
    ∑ x ∈ supBall (0 : Vertex L) (2*d), ∑ y ∈ supBall (0 : Vertex L) (2*d),
      torusSpatialCorrelation K (x-y) := by
  let B := supBall (0 : Vertex L) d
  let S := supBall (0 : Vertex L) (2*d)
  let g := torusSpatialCorrelation (L := L) K
  have sub : B ⊆ S := by
    intro v hv
    exact mem_supBall.mpr fun j => (mem_supBall.mp hv j).trans (by omega)
  have row (x : Vertex L) (hx : x ∈ B) :
      (∑ z ∈ B,g z) ≤ ∑ y ∈ S,g (x-y) := by
    let move : Vertex L ≃ Vertex L := (show Function.Involutive (fun z : Vertex L => x-z) from
      fun z => sub_sub_cancel x z).toPerm _
    have mapped : B.map move.toEmbedding ⊆ S := by
      intro y hy
      obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hy
      exact torus_supBall_sub_mem_double hx hz
    calc
      _ = ∑ y ∈ B.map move.toEmbedding,g (x-y) := by
        rw [Finset.sum_map]
        apply Finset.sum_congr rfl
        intro z _
        change g z = g (x-(x-z))
        exact congrArg g (sub_sub_cancel x z).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg mapped (fun y _ _ => torusSpatialCorrelation_nonneg hK _)
  calc
    _ = ∑ _x ∈ B, ∑ z ∈ B,g z := by simp [nsmul_eq_mul,B,g]
    _ ≤ ∑ x ∈ B, ∑ y ∈ S,g (x-y) := Finset.sum_le_sum row
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub
      (fun x _ _ => Finset.sum_nonneg fun y _ => torusSpatialCorrelation_nonneg hK _)

end
end PaperA.Relay.ThreeTorus

end
end RelayChamberThreeInfraredSpatialRows

section RelayChamberThreeInfraredModeEstimates

/-! Uniform spectral estimates for a torus period that is a multiple of
the spatial scale. The zero mode is handled separately by the
subcritical limit. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped BigOperators Classical

variable {L : ℕ} [NeZero L]

theorem torusFrequencyCorrelation_ir_upper {N : ℕ} [NeZero (2*N)]
    (hL : 5 ≤ 2*N) {K A : ℝ} (hK : 0 < K) (hA : (16*K)⁻¹ ≤ A)
    (a : Vertex (2*N)) (ne : a ≠ 0) :
    torusFrequencyCorrelation K a ≤ A*(2*N : ℝ)^2/(frequencyRadius a : ℝ)^2 := by
  let r := (frequencyRadius a : ℝ)
  let ell := torusCharEigenvalue (torusFrequencyCharacter a)
  have size : 0 < (2*N : ℝ) := by exact_mod_cast (show 0 < 2*N by omega)
  have rPos : 0 < r := by
    dsimp [r]
    exact_mod_cast (Nat.pos_of_ne_zero (fun eq => ne ((frequencyRadius_eq_zero_iff a).mp eq)))
  have eig : 16*r^2/(2*N : ℝ)^2 ≤ ell := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using torusFrequency_eigenvalue_lower a
  have legit : torusFrequencyCharacter a ≠ 0 := by
    intro eq
    exact ne (torusFrequencyCharacter_injective (eq.trans torusFrequencyCharacter_zero.symm))
  calc
    _ ≤ 1/(K*ell) := native_even_torus_fourier_correlation_le hL hK _ legit
    _ ≤ 1/(K*(16*r^2/(2*N : ℝ)^2)) :=
      one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left eig hK.le)
    _ = (16*K)⁻¹*(2*N : ℝ)^2/r^2 := by field_simp [hK.ne',rPos.ne',size.ne']
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hA (sq_nonneg _)) (sq_nonneg _)

private theorem torusVolume_eq_period_pow (L : ℕ) [NeZero L] :
    (Fintype.card (Vertex L) : ℝ) = (L : ℝ)^3 := by
  simp [Vertex,Axis]

private theorem lowMass_split (K : ℝ) (m : ℕ) :
    lowSpectralMass L K m =
      (torusFrequencyCorrelation K (0 : Vertex L) +
        ∑ a ∈ Finset.univ.filter (fun a : Vertex L => frequencyRadius a ∈ Finset.Icc 1 m),
          torusFrequencyCorrelation K a) / (Fintype.card (Vertex L) : ℝ) := by
  let S := Finset.univ.filter (fun a : Vertex L => frequencyRadius a ∈ Finset.Icc 1 m)
  have noZero : (0 : Vertex L) ∉ S := by
    have rz := (frequencyRadius_eq_zero_iff (0 : Vertex L)).mpr rfl
    simp [S,rz]
  have eq :
      Finset.univ.filter (fun a : Vertex L => frequencyRadius a ≤ m) = insert 0 S := by
    ext a
    by_cases zero : a = 0
    · subst a
      simp [(frequencyRadius_eq_zero_iff (0 : Vertex L)).mpr rfl]
    · have pos := Nat.pos_of_ne_zero (fun h => zero ((frequencyRadius_eq_zero_iff a).mp h))
      simp [S,zero,Nat.one_le_iff_ne_zero.mpr pos.ne']
  unfold lowSpectralMass
  rw [eq,Finset.sum_insert noZero]

theorem lowSpectralMass_le_of_ir_envelope {K A Z : ℝ} (hA : 0 ≤ A) (m : ℕ)
    (zeroCap : torusFrequencyCorrelation K (0 : Vertex L)/(Fintype.card (Vertex L) : ℝ) ≤ Z)
    (bound : ∀ a : Vertex L, a ≠ 0 →
      torusFrequencyCorrelation K a ≤ A*(L : ℝ)^2/(frequencyRadius a : ℝ)^2) :
    lowSpectralMass L K m ≤ Z + 26*A*(m : ℝ)/(L : ℝ) := by
  rw [lowMass_split,add_div]
  apply add_le_add zeroCap
  have estimate := frequency_low_sum_bound (L := L) hA bound m
  rw [torusVolume_eq_period_pow]
  calc
    _ ≤ (26*A*(L : ℝ)^2*(m : ℝ))/(L : ℝ)^3 :=
      div_le_div_of_nonneg_right estimate (by positivity)
    _ = _ := by
      have pos : (0 : ℝ) < L := by exact_mod_cast (NeZero.pos L)
      field_simp [pos.ne']

theorem highSpectralSquareMass_le_of_ir_envelope {K A : ℝ} (m : ℕ)
    (hm : 0 < m) (fit : m ≤ L/2) (nonneg : ∀ a : Vertex L, 0 ≤ torusFrequencyCorrelation K a)
    (bound : ∀ a : Vertex L, a ≠ 0 →
      torusFrequencyCorrelation K a ≤ A*(L : ℝ)^2/(frequencyRadius a : ℝ)^2) :
    highSpectralSquareMass L K m ≤ 26*A^2*(L : ℝ)/(m : ℝ) := by
  have estimate := frequency_high_square_sum_bound (L := L) nonneg bound m hm fit
  unfold highSpectralSquareMass
  rw [torusVolume_eq_period_pow]
  calc
    _ ≤ (26*A^2*(L : ℝ)^4*(m : ℝ)⁻¹)/(L : ℝ)^3 :=
      div_le_div_of_nonneg_right estimate (by positivity)
    _ = _ := by
      have pos : (0 : ℝ) < L := by exact_mod_cast (NeZero.pos L)
      have mPos : (0 : ℝ) < m := by exact_mod_cast hm
      field_simp [pos.ne',mPos.ne']

/-- Uniform spectral data on the period L = 8*b*m when the constant
mode is at most b⁻¹, with cutoff m. -/
theorem native_scaled_torus_spectral_estimates {b m : ℕ} (hb : 0 < b) (hm : 0 < m)
    [NeZero (2*(4*b*m))] {K A : ℝ} (hK : 0 < K) (hA : (16*K)⁻¹ ≤ A)
    (zeroCap : torusFrequencyCorrelation K (0 : Vertex (2*(4*b*m))) /
      (Fintype.card (Vertex (2*(4*b*m))) : ℝ) ≤ 1/(b : ℝ)) :
    lowSpectralMass (2*(4*b*m)) K m ≤ (1+26*A)/(b : ℝ) ∧
    (∀ a : Vertex (2*(4*b*m)), m < frequencyRadius a →
      torusFrequencyCorrelation K a ≤ 64*A*(b : ℝ)^2) ∧
    highSpectralSquareMass (2*(4*b*m)) K m ≤ 208*A^2*(b : ℝ) := by
  let N := 4*b*m
  have bPos : (0 : ℝ) < b := by exact_mod_cast hb
  have mPos : (0 : ℝ) < m := by exact_mod_cast hm
  have apos : 0 < A := (inv_pos.mpr (by positivity : 0 < 16*K)).trans_le hA
  have bm : b*m ≥ 1 := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hb.ne' hm.ne')
  have enough : 5 ≤ 2*N := by
    have nLower : 4 ≤ N := by
      simpa only [N, mul_assoc, mul_one] using Nat.mul_le_mul_left 4 bm
    omega
  have fit : m ≤ (2*N)/2 := by
    dsimp [N]
    rw [Nat.mul_div_right _ (by norm_num : 0 < 2)]
    exact Nat.le_mul_of_pos_left m (by positivity)
  have size : ((2*N : ℕ) : ℝ) = 8*(b : ℝ)*(m : ℝ) := by dsimp [N]; push_cast; ring
  have bound (a : Vertex (2*N)) (ne : a ≠ 0) :
      torusFrequencyCorrelation K a ≤ A*((2*N : ℕ) : ℝ)^2/(frequencyRadius a : ℝ)^2 := by
    push_cast
    exact torusFrequencyCorrelation_ir_upper enough hK hA a ne
  refine ⟨?_,?_,?_⟩
  · have hlo := lowSpectralMass_le_of_ir_envelope (L := 2*N) apos.le m zeroCap bound
    rw [size] at hlo
    have loose : 26*A*(m : ℝ)/(8*(b : ℝ)*(m : ℝ)) ≤ 26*A/(b : ℝ) := by
      have eq : 26*A*(m : ℝ)/(8*(b : ℝ)*(m : ℝ)) = (26*A/(b : ℝ))/8 := by
        field_simp [bPos.ne',mPos.ne']
      rw [eq]
      exact div_le_self (by positivity) (by norm_num)
    exact hlo.trans ((add_le_add_right loose (1/(b : ℝ))).trans_eq (by ring))
  · intro a large
    have ne : a ≠ 0 := by
      intro z
      have := (frequencyRadius_eq_zero_iff a).mpr z
      omega
    have m_le : (m : ℝ) ≤ frequencyRadius a := by exact_mod_cast large.le
    calc
      _ ≤ A*((2*N : ℕ) : ℝ)^2/(frequencyRadius a : ℝ)^2 := bound a ne
      _ ≤ A*((2*N : ℕ) : ℝ)^2/(m : ℝ)^2 :=
        div_le_div_of_nonneg_left (by positivity) (pow_pos mPos _) (pow_le_pow_left₀ mPos.le m_le _)
      _ = _ := by rw [size]; field_simp [mPos.ne']; ring
  · have hi := highSpectralSquareMass_le_of_ir_envelope (L := 2*N) m hm fit
      (torusFrequencyCorrelation_nonneg hK.le) bound
    rw [size] at hi
    have eq : 26*A^2*(8*(b : ℝ)*(m : ℝ))/(m : ℝ) = 208*A^2*(b : ℝ) := by
      field_simp [mPos.ne']
      ring
    rwa [eq] at hi

end
end PaperA.Relay.ThreeTorus

end
end RelayChamberThreeInfraredModeEstimates
-/
-- P1 END PaperA.RelayChamberThreeInfraredModeEstimates

-- P1 SOURCE PaperA.RelayChamberThreeInfraredRows block
/-
module

public import PaperA.RelayChamberThreeAxialTorusCut

/-! Sum the pointwise three-dimensional critical infrared input over
free-cube shells. The shell area is quadratic in its radius. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical BigOperators Fin.NatCast
open PaperA.FK PaperA.Ising PaperA.Ising.Xi
open PaperA.Ising.Torus (coordDistance cycleNorm coordDistance_le_iff_offset coordDistance_symm coordDistance_self)

def cubeSupDistance {R : ℕ} (u v : BoxVertex R) : ℕ :=
  Finset.univ.sup fun i : Axis => ((u i).val-(v i).val)+((v i).val-(u i).val)

/-- The finite-free-cube form of the pointwise critical infrared input,
including the diagonal. -/
def CriticalCubeInfrared (h C : ℝ) : Prop :=
  ∀ (R : ℕ) (u v : BoxVertex R),
    graphNaturalCorrelation (boxGraph R) h u v≤C/((cubeSupDistance u v:ℝ)+1)

private def supBall {L : ℕ} [NeZero L] (u : Vertex L) (k : ℕ) : Finset (Vertex L) :=
  Finset.univ.filter fun v => ∀ i, coordDistance (u i) (v i)≤k

private theorem mem_supBall {L : ℕ} [NeZero L] {u v : Vertex L} {k : ℕ} :
    v∈supBall u k ↔ ∀ i, coordDistance (u i) (v i)≤k := by simp [supBall]

private theorem supBall_card {L : ℕ} [NeZero L] (u : Vertex L) {k : ℕ} (hk : 2*k<L) :
    (supBall u k).card=(2*k+1)^3 := by
  let e : (supBall u k) ≃ (Axis → Fin (2*k+1)) :=
    { toFun := fun v i => ⟨(v.val i-(u i-(k:Fin L))).val,
        Nat.lt_succ_iff.mpr ((coordDistance_le_iff_offset _ _ hk).mp (mem_supBall.mp v.property i))⟩
      invFun := fun a => ⟨fun i => (u i-(k:Fin L))+((a i).val:Fin L),
        mem_supBall.mpr fun i => (coordDistance_le_iff_offset _ _ hk).mpr (by
          rw [add_sub_cancel_left,Fin.val_natCast,Nat.mod_eq_of_lt (by have := (a i).isLt; omega)]
          exact Nat.le_of_lt_succ (a i).isLt)⟩
      left_inv := by
        intro v
        apply Subtype.ext
        funext i
        change (u i-(k:Fin L))+(((v.val i-(u i-(k:Fin L))).val:ℕ):Fin L)=_
        simp
      right_inv := by
        intro a
        funext i
        apply Fin.ext
        change (((u i-(k:Fin L))+((a i).val:Fin L))-(u i-(k:Fin L))).val=_
        rw [add_sub_cancel_left,Fin.val_natCast,Nat.mod_eq_of_lt (by have := (a i).isLt; omega)] }
  rw [← Fintype.card_coe,Fintype.card_congr e]
  simp [Axis]

private theorem coordDistance_short {L : ℕ} [NeZero L] (a b : Fin L)
    (huv : a≤b) (short : 2*(b.val-a.val)<L) :
    coordDistance a b=b.val-a.val := by
  by_cases same : a=b
  · subst b
    simp
  · have hlt : a.val<b.val := lt_of_le_of_ne huv (fun h => same (Fin.ext h))
    unfold coordDistance cycleNorm
    rw [neg_sub,Fin.sub_val_of_le huv,Fin.val_sub]
    rw [Nat.mod_eq_of_lt (by omega : L-b.val+a.val<L),min_eq_left (by omega)]

private theorem cubeSupDistance_le {R : ℕ} (u v : BoxVertex R) : cubeSupDistance u v≤2*R := by
  unfold cubeSupDistance
  apply Finset.sup_le
  intro i _
  have := (u i).isLt
  have := (v i).isLt
  omega

private theorem cubeSupShell_card_le {R k : ℕ} (u : BoxVertex R) (hk : k≤2*R) :
    ((Finset.univ.filter fun v : BoxVertex R => cubeSupDistance u v=k).card:ℝ)≤26*((k:ℝ)+1)^2 := by
  let L := 4*R+1
  letI : NeZero L := ⟨by unfold L; omega⟩
  let i := cubeVertexOnTorus (by unfold L; omega : 2*R+1≤L)
  let s := i u
  let F := Finset.univ.filter fun v : BoxVertex R => cubeSupDistance u v=k
  have ball (v : BoxVertex R) (j : ℕ) : i v∈supBall s j ↔ cubeSupDistance u v≤j := by
    rw [mem_supBall]
    have coord (d : Axis) : coordDistance (s d) (i v d)=
        ((u d).val-(v d).val)+((v d).val-(u d).val) := by
      have up := (u d).isLt
      have vp := (v d).isLt
      rcases le_total (u d).val (v d).val with ord | ord
      · have dist := coordDistance_short (s d) (i v d) ord (by
          change 2*((v d).val-(u d).val)<4*R+1
          omega)
        rw [dist]
        change (v d).val-(u d).val=(u d).val-(v d).val+((v d).val-(u d).val)
        omega
      · rw [coordDistance_symm,coordDistance_short (i v d) (s d) ord (by
          change 2*((u d).val-(v d).val)<4*R+1
          omega)]
        change (u d).val-(v d).val=(u d).val-(v d).val+((v d).val-(u d).val)
        omega
    simpa only [cubeSupDistance,coord,Finset.sup_le_iff,Finset.mem_univ,true_implies]
  by_cases zero : k=0
  · subst k
    have card : F.card≤(supBall s 0).card :=
      Finset.card_le_card_of_injOn i (fun v hv => (ball v 0).mpr ((Finset.mem_filter.mp hv).2.le)) i.injective.injOn
    rw [supBall_card s (show 2*0<L by unfold L; omega)] at card
    have cap : (F.card:ℝ)≤1 := by exact_mod_cast card
    exact cap.trans (by norm_num)
  let S := supBall s k \ supBall s (k-1)
  have subset : supBall s (k-1)⊆supBall s k := by
    intro v hv
    exact mem_supBall.mpr fun d => (mem_supBall.mp hv d).trans (Nat.sub_le _ _)
  have count : F.card≤S.card := by
    apply Finset.card_le_card_of_injOn i _ i.injective.injOn
    intro v hv
    have dist := (Finset.mem_filter.mp hv).2
    exact Finset.mem_sdiff.mpr ⟨(ball v k).mpr dist.le,fun h => by
      have near := (ball v (k-1)).mp h
      rw [dist] at near
      omega⟩
  have short : 2*k<L := by unfold L; omega
  have exactCount : S.card=(2*k+1)^3-(2*(k-1)+1)^3 := by
    change (supBall s k \ supBall s (k-1)).card=_
    rw [Finset.card_sdiff_of_subset subset,supBall_card s short,supBall_card s (by omega)]
  have order : (2*(k-1)+1)^3≤(2*k+1)^3 := Nat.pow_le_pow_left (by omega) _
  have h : (F.card:ℝ)≤(S.card:ℝ) := by exact_mod_cast count
  rw [exactCount,Nat.cast_sub order] at h
  have prev : ((k-1:ℕ):ℝ)=(k:ℝ)-1 := by
    rw [Nat.cast_sub (show 1≤k by omega),Nat.cast_one]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one,prev] at h
  change (F.card:ℝ)≤(2*(k:ℝ)+1)^3-(2*((k:ℝ)-1)+1)^3 at h
  have shape : (2*(k:ℝ)+1)^3-(2*((k:ℝ)-1)+1)^3=24*(k:ℝ)^2+2 := by ring
  rw [shape] at h
  exact h.trans (by nlinarith only [Nat.cast_nonneg (α:=ℝ) k,sq_nonneg (k:ℝ)])

theorem weightedCubeShell_sum {R : ℕ} (s : BoxVertex R) (w : ℕ → ℝ) (wn : ∀ k, 0≤w k) :
    (∑ z : BoxVertex R, w (cubeSupDistance s z))≤
      ∑ k ∈ Finset.range (2*R+1), (26*((k:ℝ)+1)^2)*w k := by
  have bins (z : BoxVertex R) (_ : z∈Finset.univ) : cubeSupDistance s z∈Finset.range (2*R+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (cubeSupDistance_le s z))
  rw [← Finset.sum_fiberwise_of_maps_to bins]
  apply Finset.sum_le_sum
  intro k hk
  let S := Finset.univ.filter fun z : BoxVertex R => cubeSupDistance s z=k
  have eq : (∑ z ∈ S, w (cubeSupDistance s z))=(S.card:ℝ)*w k := by
    calc
      _ = ∑ _z ∈ S, w k := Finset.sum_congr rfl fun z hz => by rw [(Finset.mem_filter.mp hz).2]
      _ = _ := by simp
  rw [eq]
  exact mul_le_mul_of_nonneg_right (cubeSupShell_card_le s (by simpa using hk)) (wn k)

theorem criticalCube_rows_of_infrared {h C : ℝ} (hC : 0≤C) (infrared : CriticalCubeInfrared h C)
    (R : ℕ) (hR : 0<R) (s : BoxVertex R) :
    ((∑ z : BoxVertex R, graphNaturalCorrelation (boxGraph R) h s z)≤(1+234*C)*(R:ℝ)^2) ∧
    ((∑ z : BoxVertex R, graphNaturalCorrelation (boxGraph R) h s z^2)≤78*C^2*(R:ℝ)) := by
  let a := fun k : ℕ => (k:ℝ)+1
  let G := fun z : BoxVertex R => graphNaturalCorrelation (boxGraph R) h s z
  have rone : (1:ℝ)≤R := by exact_mod_cast hR
  constructor
  · have compare := weightedCubeShell_sum s (fun k => C/a k) (fun _ => by unfold a; positivity)
    have term (k : ℕ) : 26*a k^2*(C/a k)=26*C*a k := by
      have cap : 0<a k := by unfold a; positivity
      field_simp
    calc
      _ ≤ ∑ z : BoxVertex R, C/a (cubeSupDistance s z) := Finset.sum_le_sum fun z _ => infrared R s z
      _ ≤ ∑ k ∈ Finset.range (2*R+1), 26*C*a k := by simpa only [← term,a] using compare
      _ ≤ ∑ _k ∈ Finset.range (2*R+1), 26*C*(2*(R:ℝ)+1) := by
        apply Finset.sum_le_sum
        intro k hk
        have cap : (k:ℝ)≤2*(R:ℝ) := by exact_mod_cast (show k≤2*R by simpa using hk)
        exact mul_le_mul_of_nonneg_left (by unfold a; linarith) (by positivity)
      _ = 26*C*(2*(R:ℝ)+1)^2 := by simp; ring
      _ ≤ _ := by
        have cap : (2*(R:ℝ)+1)^2≤(3*(R:ℝ))^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
        nlinarith only [mul_le_mul_of_nonneg_left cap (show 0≤26*C by positivity),sq_nonneg (R:ℝ)]
  · have compare := weightedCubeShell_sum s (fun k => C^2/a k^2) (fun _ => by unfold a; positivity)
    have point (z : BoxVertex R) : G z^2≤C^2/a (cubeSupDistance s z)^2 :=
      (pow_le_pow_left₀ (graphNaturalCorrelation_nonneg _ _ _ _) (infrared R s z) 2).trans_eq (div_pow _ _ _)
    have term (k : ℕ) : 26*a k^2*(C^2/a k^2)=26*C^2 := by
      have cap : 0<a k := by unfold a; positivity
      field_simp
    have regroup : (∑ k ∈ Finset.range (2*R+1), 26*a k^2*(C^2/a k^2))=
        ∑ _k ∈ Finset.range (2*R+1), 26*C^2 :=
      Finset.sum_congr rfl fun k _ => term k
    change _ ≤ ∑ k ∈ Finset.range (2*R+1), 26*a k^2*(C^2/a k^2) at compare
    rw [regroup] at compare
    calc
      _ ≤ ∑ z : BoxVertex R, C^2/a (cubeSupDistance s z)^2 := Finset.sum_le_sum fun z _ => point z
      _ ≤ ∑ _k ∈ Finset.range (2*R+1), 26*C^2 := compare
      _ = 26*C^2*(2*(R:ℝ)+1) := by simp; ring
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left rone (show 0≤26*C^2 by positivity)]

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreeInfraredRows

-- P1 SOURCE PaperA.RelayChamberThreeInfraredSpatialFourier block
/-
module

public import PaperA.IsingFiniteFourierConvolution
public import PaperA.RelayChamberThreeInfraredFourier
import PaperA.NativeXiPaperCertificate
import PaperA.IsingFiniteSet

/-! Fourier inversion and spatial test functions for the native torus
two-point kernel. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped BigOperators Classical ComplexConjugate
open PaperA.FK PaperA.Ising PaperA.Ising.Xi
open PaperA.Ising.GaussianReflection

variable {L : ℕ} [NeZero L]

/-- Covariance based at the origin on the native three-dimensional torus. -/
def torusSpatialCorrelation (K : ℝ) (z : Vertex L) : ℝ :=
  isingCorrelation (graph L) (fun _ => K) 0 z

theorem torusSpatialCorrelation_nonneg {K : ℝ} (hK : 0 ≤ K) (z : Vertex L) :
    0 ≤ torusSpatialCorrelation K z := by
  unfold torusSpatialCorrelation
  rw [isingCorrelation_eq_source _ _ (fun _ => hK)]
  have activity : 0 ≤ Real.tanh K := by
    rcases hK.eq_or_lt with rfl | pos
    · simp
    · exact (native_xi_positive_tanh pos).le
  exact sourceCorrelation_nonneg _ _ (fun _ => activity) _ _

theorem torusSpatialCorrelation_even {K : ℝ} (hK : 0 ≤ K) (z : Vertex L) :
    torusSpatialCorrelation K (-z) = torusSpatialCorrelation K z := by
  unfold torusSpatialCorrelation
  have shift := isingCorrelation_translation hK z (0 : Vertex L) (-z)
  simp only [zero_add,neg_add_cancel] at shift
  exact shift.symm.trans (isingCorrelation_swap _ _ _)

theorem finiteFourier_torusSpatialCorrelation {K : ℝ} (hK : 0 ≤ K)
    (ψ : AddChar (Vertex L) ℂ) :
    finiteFourier (fun z => (torusSpatialCorrelation K z : ℂ)) ψ =
      (torusCorrelationFourier K ψ : ℂ) := by
  unfold finiteFourier torusCorrelationFourier
  have star :
      conj (∑ z, (torusSpatialCorrelation K z : ℂ)*conj (ψ z)) =
        ∑ z, (torusSpatialCorrelation K z : ℂ)*conj (ψ z) := by
    rw [map_sum]
    simp only [map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
    have shift := Equiv.sum_comp (Equiv.neg (Vertex L))
      (fun z => (torusSpatialCorrelation K z : ℂ)*ψ z)
    change (∑ z, (torusSpatialCorrelation K (-z) : ℂ)*ψ (-z)) = _ at shift
    simp only [torusSpatialCorrelation_even hK,ψ.map_neg_eq_conj] at shift
    exact shift.symm
  have imZero : (∑ z, (torusSpatialCorrelation K z : ℂ)*conj (ψ z)).im = 0 := by
    have him := congrArg Complex.im star
    rw [Complex.conj_im] at him
    linarith
  apply Complex.ext
  · simp [Complex.re_sum,Complex.mul_re,torusSpatialCorrelation,mul_comm]
  · simpa only [Complex.ofReal_im] using imZero

theorem torusSpatialCorrelation_fourier_inversion {K : ℝ} (hK : 0 ≤ K)
    (v : Vertex L) :
    finiteFourierInverse (fun ψ => (torusCorrelationFourier K ψ : ℂ)) v =
      (torusSpatialCorrelation K v : ℂ) := by
  have transform := funext (finiteFourier_torusSpatialCorrelation (L := L) hK)
  rw [← transform,finiteFourierInverse_apply_fourier]

/-- A finite real spatial test of the covariance is weighted in Fourier
space by the squared modulus of its transform. -/
theorem torusSpatialCorrelation_test_quadratic {K : ℝ} (hK : 0 ≤ K)
    (f : Vertex L → ℝ) :
    (∑ x, ∑ y, f x*f y*torusSpatialCorrelation K (x-y)) =
      (Fintype.card (Vertex L) : ℝ)⁻¹ *
        ∑ ψ, torusCorrelationFourier K ψ * ‖finiteFourier (fun v => (f v : ℂ)) ψ‖^2 := by
  have eq := finiteFourier_real_test_quadratic (fun z => (torusSpatialCorrelation K z : ℂ)) f
  simp only [finiteFourier_torusSpatialCorrelation hK] at eq
  apply Complex.ofReal_injective
  push_cast
  push_cast at eq
  exact eq

end
end PaperA.Relay.ThreeTorus
-/
-- P1 END PaperA.RelayChamberThreeInfraredSpatialFourier

-- P1 SOURCE PaperA.RelayChamberThreeIntegerWalk block
/-
module

public import PaperA.RelayChamberThreeBridgeJobPlan

/-! A selected native bridge job lifts to an actual walk in the integer
cover. Cutting it into short pieces keeps the same ordered bond labels. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical Fin.IntCast
open PaperA.Cubical PaperA.FK

variable {L : ℕ} [NeZero L]

abbrev IntegerVertex := Axis → ℤ

def projectInteger (L : ℕ) [NeZero L] (z : IntegerVertex) : Vertex L :=
  fun i => (z i : Fin L)

def liftInteger (u : Vertex L) (sheet : IntegerVertex) : IntegerVertex :=
  fun i => ((u i).val : ℤ)+(L : ℤ)*sheet i

theorem projectInteger_lift (u : Vertex L) (sheet : IntegerVertex) :
    projectInteger L (liftInteger u sheet) = u := by
  funext i
  apply Fin.ext
  change (((((u i).val : ℤ)+(L : ℤ)*sheet i : ℤ) : Fin L)).val = _
  rw [Fin.val_intCast,Int.add_mul_emod_self_left,Int.emod_eq_of_lt (by positivity)
    (by exact_mod_cast (u i).isLt),Int.toNat_natCast]

/-- At each step the integer vertices project to the recorded native
endpoints, and their difference is the corresponding signed unit step. -/
inductive IntegerDirectedWalk (L : ℕ) [NeZero L] :
    IntegerVertex → IntegerVertex → List (DirectedBond L) → Prop
  | nil (x) : IntegerDirectedWalk L x x []
  | cons {x y z b word} :
      projectInteger L x = directedSource b →
      projectInteger L y = directedTarget b →
      (∀ i, y i-x i = axialIncrement i b) →
      IntegerDirectedWalk L y z word → IntegerDirectedWalk L x z (b::word)

theorem directedWalk_integerLift {u v : Vertex L} {word : List (DirectedBond L)}
    (walk : DirectedWalk L u v word) (sheet : IntegerVertex) :
    IntegerDirectedWalk L (liftInteger u sheet)
      (liftInteger v (sheet + fun i => (word.map (axialCutIncrement i)).sum)) word := by
  induction walk generalizing sheet with
  | nil u =>
    change IntegerDirectedWalk L (liftInteger u sheet) (liftInteger u (sheet+0)) []
    rw [add_zero]
    exact .nil _
  | @cons b v word tail ih =>
    let cross : IntegerVertex := fun i => axialCutIncrement i b
    have sheetAdd :
        sheet + (fun i => ((b::word).map (axialCutIncrement i)).sum) =
          (sheet+cross) + fun i => (word.map (axialCutIncrement i)).sum := by
      funext i
      simp only [List.map_cons,List.sum_cons,Pi.add_apply,cross,add_assoc]
    rw [sheetAdd]
    refine .cons (projectInteger_lift _ _) (projectInteger_lift _ _) (fun i => ?_) (ih (sheet+cross))
    rw [axialIncrement_eq]
    dsimp only [liftInteger,Pi.add_apply,cross]
    ring

theorem CylinderClosedWalkJob.integerLift {d : Axis} {B : Axis → Arc L}
    (job : CylinderClosedWalkJob d B) (sheet : IntegerVertex) :
    IntegerDirectedWalk L (liftInteger job.start sheet) (liftInteger job.start sheet) job.word := by
  have zero : (fun i => (job.word.map (axialCutIncrement i)).sum) = (0 : IntegerVertex) := funext job.zeroWinding
  simpa only [zero,add_zero] using directedWalk_integerLift job.walk sheet

theorem IntegerDirectedWalk.append {u v w : IntegerVertex} {a b : List (DirectedBond L)}
    (p : IntegerDirectedWalk L u v a) (q : IntegerDirectedWalk L v w b) :
    IntegerDirectedWalk L u w (a++b) := by
  induction p with
  | nil x => exact q
  | cons hs ht step _ ih => exact .cons hs ht step (ih q)

theorem IntegerDirectedWalk.take_drop {u v : IntegerVertex} {word : List (DirectedBond L)}
    (walk : IntegerDirectedWalk L u v word) (k : ℕ) :
    ∃ z, IntegerDirectedWalk L u z (word.take k) ∧ IntegerDirectedWalk L z v (word.drop k) := by
  induction walk generalizing k with
  | nil x =>
    refine ⟨x,?_,?_⟩ <;> simpa only [List.take_nil,List.drop_nil] using IntegerDirectedWalk.nil (L := L) x
  | @cons u x v b word hs ht step rest ih =>
    cases k with
    | zero => exact ⟨u,.nil _,.cons hs ht step rest⟩
    | succ k =>
      obtain ⟨a,p,q⟩ := ih k
      exact ⟨a,.cons hs ht step p,q⟩

omit [NeZero L] in
private theorem axialIncrement_bounds (i : Axis) (b : DirectedBond L) :
    -1 ≤ axialIncrement i b ∧ axialIncrement i b ≤ 1 := by
  obtain ⟨e,forward⟩ := b
  by_cases axis : e.1=i <;> cases forward <;> simp [axialIncrement,axis]

theorem IntegerDirectedWalk.coordinate_distance_le {u v : IntegerVertex} {word : List (DirectedBond L)}
    (walk : IntegerDirectedWalk L u v word) (i : Axis) :
    -(word.length : ℤ) ≤ v i-u i ∧ v i-u i ≤ (word.length : ℤ) := by
  induction walk with
  | nil x => simp
  | @cons u x v b word _ _ step _ ih =>
    have step := step i
    have cap := axialIncrement_bounds i b
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    omega

theorem IntegerDirectedWalk.short_piece {u v : IntegerVertex} {word : List (DirectedBond L)}
    (walk : IntegerDirectedWalk L u v word) (k : ℕ) :
    ∃ z, IntegerDirectedWalk L u z (word.take k) ∧ IntegerDirectedWalk L z v (word.drop k) ∧
      ∀ i, u i-(k:ℤ) ≤ z i ∧ z i ≤ u i+(k:ℤ) := by
  obtain ⟨z,p,q⟩ := walk.take_drop k
  refine ⟨z,p,q,fun i => ?_⟩
  have cap := p.coordinate_distance_le i
  have size : (word.take k).length ≤ k := by rw [List.length_take]; exact min_le_left _ _
  omega

theorem IntegerDirectedWalk.to_directed {u v : IntegerVertex} {word : List (DirectedBond L)}
    (walk : IntegerDirectedWalk L u v word) : DirectedWalk L (projectInteger L u) (projectInteger L v) word := by
  induction walk with
  | nil u => exact .nil _
  | @cons u x v b word hs ht _ tail ih =>
    rw [hs] at ⊢
    exact .cons b (ht ▸ ih)

theorem IntegerDirectedWalk.endpoints_near_start {u v : IntegerVertex} {word : List (DirectedBond L)}
    (walk : IntegerDirectedWalk L u v word) (b : DirectedBond L) (used : b ∈ word) :
    ∃ x y, projectInteger L x = directedSource b ∧ projectInteger L y = directedTarget b ∧
      ∀ i, (-(word.length : ℤ) ≤ x i-u i ∧ x i-u i ≤ (word.length : ℤ)) ∧
        (-(word.length : ℤ) ≤ y i-u i ∧ y i-u i ≤ (word.length : ℤ)) := by
  induction walk with
  | nil x => simp at used
  | @cons u x v f word hs ht step _ ih =>
    rcases List.mem_cons.mp used with rfl | later
    · refine ⟨u,x,hs,ht,fun i => ?_⟩
      have move := step i
      have cap := axialIncrement_bounds i b
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one,sub_self]
      omega
    · obtain ⟨a,c,ha,hc,near⟩ := ih later
      refine ⟨a,c,ha,hc,fun i => ?_⟩
      have move := step i
      have cap := axialIncrement_bounds i f
      have tail := near i
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
      omega

inductive IntegerWalkChunks (L : ℕ) [NeZero L] (r : ℕ) :
    IntegerVertex → IntegerVertex → List (DirectedBond L) → List (List (DirectedBond L)) → Prop
  | nil (u) : IntegerWalkChunks L r u u [] []
  | cons {u z v head tail pieces} :
      IntegerDirectedWalk L u z head → head ≠ [] → head.length ≤ r →
      IntegerWalkChunks L r z v tail pieces → IntegerWalkChunks L r u v (head++tail) (head::pieces)

theorem IntegerDirectedWalk.chunks {u v : IntegerVertex} {word : List (DirectedBond L)}
    (walk : IntegerDirectedWalk L u v word) {r : ℕ} (hr : 0 < r) :
    ∃ pieces, IntegerWalkChunks L r u v word pieces := by
  by_cases empty : word = []
  · subst word
    cases walk
    exact ⟨[],.nil _⟩
  · obtain ⟨z,p,q⟩ := walk.take_drop r
    have length : (word.take r).length ≤ r := by rw [List.length_take]; exact min_le_left _ _
    have nonempty : word.take r ≠ [] := by
      apply List.length_pos_iff.mp
      rw [List.length_take]
      exact lt_min hr (List.length_pos_iff.mpr empty)
    have smaller : (word.drop r).length < word.length := by
      rw [List.length_drop]
      have h := List.length_pos_iff.mpr empty
      omega
    obtain ⟨pieces,hpieces⟩ := q.chunks hr
    refine ⟨word.take r::pieces,?_⟩
    have h := IntegerWalkChunks.cons p nonempty length hpieces
    rw [List.take_append_drop] at h
    exact h
termination_by word.length

def oppositeBond (b : DirectedBond L) : DirectedBond L := (b.1,!b.2)

private theorem oppositeBond_source (b : DirectedBond L) : directedSource (oppositeBond b) = directedTarget b := by
  obtain ⟨e,forward⟩ := b
  cases forward <;> rfl

private theorem oppositeBond_target (b : DirectedBond L) : directedTarget (oppositeBond b) = directedSource b := by
  obtain ⟨e,forward⟩ := b
  cases forward <;> rfl

omit [NeZero L] in
private theorem oppositeBond_increment (b : DirectedBond L) (i : Axis) :
    axialIncrement i (oppositeBond b) = -axialIncrement i b := by
  obtain ⟨e,forward⟩ := b
  by_cases along : e.1=i <;> cases forward <;> simp [oppositeBond,axialIncrement,along]

theorem IntegerDirectedWalk.reverse {x y : IntegerVertex} {word : List (DirectedBond L)}
    (walk : IntegerDirectedWalk L x y word) : IntegerDirectedWalk L y x (word.reverse.map oppositeBond) := by
  induction walk with
  | nil u => exact .nil _
  | @cons u z v b word hs ht move _ ih =>
    have step (i : Axis) : u i-z i = axialIncrement i (oppositeBond b) := by
      rw [oppositeBond_increment,← move i]
      ring
    rw [List.reverse_cons,List.map_append,List.map_cons,List.map_nil]
    exact ih.append (.cons (ht.trans (oppositeBond_source b).symm)
      (hs.trans (oppositeBond_target b).symm) step (.nil _))

theorem reverseDirectedWord_labels (word : List (DirectedBond L)) :
    ((word.reverse.map oppositeBond).map Prod.fst) = (word.map Prod.fst).reverse := by
  rw [List.map_map,← List.map_reverse]
  rfl

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreeIntegerWalk

-- P1 SOURCE PaperA.RelayChamberThreeJobRecord block
/-
module

public import PaperA.RelayChamberThreeRenderedJob

/-! Bounds at every plaquette slot of one native bridge job. Completed
pieces leave only their two endpoint attachments outside the support. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.Ising PaperA.Ising.StaticWinding
open PaperA.Relay.Tube PaperA.Relay.Current

variable {L R : ℕ} [NeZero L]

theorem plaquetteMask3_append_outside (a b : List (Plaquette L)) (O : Finset (Bond L)) :
    plaquetteMask3 (a++b) \ O ⊆ (plaquetteMask3 a \ O) ∪ (plaquetteMask3 b \ O) := by
  intro e he
  obtain ⟨hit,off⟩ := Finset.mem_sdiff.mp he
  by_contra absent
  have noneA : e ∉ plaquetteMask3 a := fun on => absent (Finset.mem_union.mpr (.inl (Finset.mem_sdiff.mpr ⟨on,off⟩)))
  have noneB : e ∉ plaquetteMask3 b := fun on => absent (Finset.mem_union.mpr (.inr (Finset.mem_sdiff.mpr ⟨on,off⟩)))
  have value := congrFun (plaquetteMask3_append_bits a b) e
  simp [edgeBits,hit,noneA,noneB] at value

variable {d : Axis} {B : Axis → Arc L} {occupied effective : Finset (Bond L)}

theorem CylinderPinchedReference.slice_bound (C : CylinderPinchedReference d B R occupied) :
    pairSliceLengthBound d B+1 ≤ bridgeContainerBound R := by
  have cap := pairSliceLengthBound_le d B (10*R+1) C.transverse
  unfold bridgeContainerBound
  omega

private theorem attachmentPair_cover (C : CylinderPinchedReference d B R occupied)
    (x y : CylinderIntegerPoint d B) (D : Finset (Bond L))
    (cover : ∀ e ∈ D, e ∈ (C.attachment x).word ∨ e ∈ (C.attachment y).word) :
    ConnectedBoxCover (bridgeContainerBound R) 2 D := by
  let points (i : Fin 2) := if i=0 then x else y
  refine ConnectedBoxCover.of_walks _ 2 D
    (fun i => projectInteger L (points i).val) (fun i => C.anchor (projectInteger L (points i).val d))
    (fun i => (C.attachment (points i)).word) (fun i => (C.attachment (points i)).walk)
    (fun i => (Nat.succ_le_succ (C.attachment (points i)).short).trans C.slice_bound) ?_
  intro e he
  rcases cover e he with first | second
  · exact ⟨0,by simpa [points] using first⟩
  · exact ⟨1,by simpa [points,show (1 : Fin 2) ≠ 0 by decide] using second⟩

private theorem chunkBits_off_effective (C : CylinderPinchedReference d B R occupied)
    (incl : occupied ⊆ effective) (x y : CylinderIntegerPoint d B) (raw : List (DirectedBond L))
    (opened : ∀ e ∈ raw.map Prod.fst, e ∈ effective)
    (e : Bond L) (off : e ∉ effective) (hit : C.chunkBits x y raw e ≠ 0) :
    e ∈ (C.attachment x).word ∨ e ∈ (C.attachment y).word := by
  by_contra absent
  have rawZero := walkBits_eq_zero_of_notMem (fun on => off (opened e on))
  apply hit
  rw [CylinderPinchedReference.chunkBits,Pi.add_apply,Pi.add_apply,Pi.add_apply,Pi.add_apply,
    C.profile_off x e (fun on => off (incl on)),C.profile_off y e (fun on => off (incl on)),
    rawZero,walkBits_eq_zero_of_notMem (fun on => absent (.inl on)),
    walkBits_eq_zero_of_notMem (fun on => absent (.inr on))]
  rfl

theorem CylinderRenderedWalk.closed_prefix_cover {C : CylinderPinchedReference d B R occupied}
    {x : CylinderIntegerPoint d B} {raw : List (DirectedBond L)} {pieces : List (CylinderRenderedPiece C)}
    (render : CylinderRenderedWalk C x x raw pieces) (incl : occupied ⊆ effective)
    (opened : ∀ e ∈ raw.map Prod.fst, e ∈ effective) (t : ℕ) :
    ConnectedBoxCover (bridgeContainerBound R) 7 (plaquetteMask3 ((renderedCylinderWord pieces).take t) \ effective) := by
  rcases render.slot t with complete | ⟨p,before,prefixRaw,s,earlier,left,right,slot⟩
  · rw [complete]
    refine (ConnectedBoxCover.empty _ 7 (by unfold bridgeContainerBound; omega)).mono ?_
    intro e he
    obtain ⟨seen,off⟩ := Finset.mem_sdiff.mp he
    have nonzero : edgeBits (plaquetteMask3 (renderedCylinderWord pieces)) e ≠ 0 := by simp [edgeBits,seen]
    rw [render.closed_bits,walkBits_eq_zero_of_notMem (fun on => off (opened e on))] at nonzero
    exact (nonzero rfl).elim
  · let previous := plaquetteMask3 (renderedCylinderWord before)
    let active := plaquetteMask3 (p.faces.word.take s)
    let target := edgeSupport (C.chunkBits p.start p.finish p.raw)
    have openEarlier (e : Bond L) (he : e ∈ prefixRaw.map Prod.fst) : e ∈ effective := by
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp he
      exact opened _ (List.mem_map.mpr ⟨b,left b hb,rfl⟩)
    have openActive (e : Bond L) (he : e ∈ p.raw.map Prod.fst) : e ∈ effective := by
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp he
      exact opened _ (List.mem_map.mpr ⟨b,right b hb,rfl⟩)
    have previousCover : ConnectedBoxCover (bridgeContainerBound R) 2 (previous \ effective) := by
      apply attachmentPair_cover C x p.start
      intro e he
      obtain ⟨seen,off⟩ := Finset.mem_sdiff.mp he
      have nonzero : edgeBits previous e ≠ 0 := by simp [edgeBits,seen]
      change edgeBits (plaquetteMask3 (renderedCylinderWord before)) e ≠ 0 at nonzero
      rw [earlier.bits] at nonzero
      exact chunkBits_off_effective C incl x p.start prefixRaw openEarlier e off nonzero
    have localCover : ConnectedBoxCover (bridgeContainerBound R) 3 (active \ target) := p.faces.records s
    have pieceCover : ConnectedBoxCover (bridgeContainerBound R) 2 (target \ effective) := by
      apply attachmentPair_cover C p.start p.finish
      intro e he
      obtain ⟨seen,off⟩ := Finset.mem_sdiff.mp he
      exact chunkBits_off_effective C incl p.start p.finish p.raw openActive e off ((Finset.mem_filter.mp seen).2)
    rw [slot]
    apply (previousCover.union (localCover.union pieceCover)).mono
    intro e he
    rcases Finset.mem_union.mp (plaquetteMask3_append_outside _ _ _ he) with finished | ongoing
    · exact Finset.mem_union.mpr (.inl finished)
    · apply Finset.mem_union.mpr
      right
      obtain ⟨seen,off⟩ := Finset.mem_sdiff.mp ongoing
      by_cases on : e ∈ target
      · exact Finset.mem_union.mpr (.inr (Finset.mem_sdiff.mpr ⟨on,off⟩))
      · exact Finset.mem_union.mpr (.inl (Finset.mem_sdiff.mpr ⟨seen,on⟩))

structure CylinderJobWord (d : Axis) (B : Axis → Arc L) (R : ℕ) (effective : Finset (Bond L))
    (target : Bits (Bond L)) (len : ℕ) where
  word : List (Plaquette L)
  bits : edgeBits (plaquetteMask3 word) = target
  length_le : word.length ≤ len*bridgePieceBound L R
  confined : ∀ a ∈ word, insideProduct (pairCylinderProduct d B) (plaquetteWord a)
  records : ∀ t, ConnectedBoxCover (bridgeContainerBound R) 7 (plaquetteMask3 (word.take t) \ effective)

private theorem nonempty_job_start {u v : Vertex L} {word : List (DirectedBond L)}
    (p : DirectedWalk L u v word) (notEmpty : word ≠ [])
    (localW : ∀ e ∈ word.map Prod.fst, e ∈ pairCylinderBonds d B) : u ∈ pairCylinder d B := by
  cases p with
  | nil u => exact (notEmpty rfl).elim
  | cons b walk =>
    have here := mem_pairCylinderBonds.mp (localW b.1 (List.mem_map.mpr ⟨b,List.mem_cons_self,rfl⟩))
    obtain ⟨e,forward⟩ := b
    cases forward
    · exact here.2
    · exact here.1

theorem cylinderJobWord_exists (C : CylinderPinchedReference d B R occupied) (positive : 0 < R)
    (job : CylinderClosedWalkJob d B) (incl : occupied ⊆ effective)
    (opened : ∀ e ∈ job.word.map Prod.fst, e ∈ effective) :
    Nonempty (CylinderJobWord d B R effective job.mask job.word.length) := by
  by_cases empty : job.word = []
  · refine ⟨⟨[],?_,by simp,by simp,?_⟩⟩
    · rw [plaquetteMask3_nil_bits,CylinderClosedWalkJob.mask,empty]
      rfl
    · intro t
      have clean : plaquetteMask3 (([] : List (Plaquette L)).take t) \ effective = ∅ := by
        simp [plaquetteMask3,plaquetteTrace]
      rw [clean]
      exact ConnectedBoxCover.empty _ _ (by unfold bridgeContainerBound; omega)
  · let x : CylinderIntegerPoint d B :=
      ⟨liftInteger job.start 0,by rw [projectInteger_lift]; exact nonempty_job_start job.walk empty job.inside⟩
    obtain ⟨words,segments⟩ := (job.integerLift 0).chunks positive
    obtain ⟨pieces,hpieces⟩ := cylinderRenderedWalk_exists C segments job.inside x x rfl rfl
    exact ⟨⟨renderedCylinderWord pieces,hpieces.closed_bits,hpieces.length_le,
      renderedCylinderWord_confined pieces,hpieces.closed_prefix_cover incl opened⟩⟩

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreeJobRecord

-- P1 SOURCE PaperA.RelayChamberThreeLocalVariance block
/-
module

public import PaperA.RelayChamberThreePaths
public import PaperA.RelayChamberPositivePaths
public import PaperA.RelayDensity

/-! The two-copy comparison for the native three-dimensional chamber. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical BigOperators symmDiff
open PaperA.Cubical PaperA.Cubical.Grid Tile PaperA.FK PaperA.Ising PaperA.Ising.StaticWinding
open PaperA.Relay.Tube PaperA.Relay.Density PaperA.Relay.Exchange

variable {L : ℕ} [NeZero L]

local instance (priority := high) : DecidableEq (Bond L) := fun x y => Classical.propDecidable (x = y)

theorem sameBoundary_even_xor (X Y : Finset (Bond L))
    (same : (incident (graph L)).mulVecLin (edgeBits X) = (incident (graph L)).mulVecLin (edgeBits Y)) :
    even (graph L) (edgeBits (X ∆ Y)) := by
  rw [even,edgeBits_xor,map_add,same,ZModModule.add_self]

def boxPrefix (B : Axis → Arc L) (k : ℕ) (E : Finset (Bond L)) : Finset (Bond L) :=
  if h : even (graph L) (edgeBits E) then
    (plaquetteTrace ((chamberPlaquetteWord B E h).take k)).support
  else ∅

theorem boxPair_weight_le (B : Axis → Arc L) (X Y : Finset (Bond L))
    (same : (incident (graph L)).mulVecLin (edgeBits X) = (incident (graph L)).mulVecLin (edgeBits Y))
    (localBond : ∀ b ∈ X ∆ Y, insideWord B (bondWord b))
    (R : ℕ) (width : ∀ i, (B i).width ≤ R) {w : ℝ} (hw : 0 ≤ w) (k : ℕ) :
    pairWeight w (X,Y) ≤ Real.exp (36*w*R) * pairWeight w (toggle (boxPrefix B k) (X,Y)) := by
  have closed := sameBoundary_even_xor X Y same
  let D := (plaquetteTrace ((chamberPlaquetteWord B (X ∆ Y) closed).take k)).support
  have cap := chamberPlaquetteWord_prefix_outside B (X ∆ Y) closed localBond R width k
  have sameCard (A : Finset (Bond L)) :
      (D \ A).card ≤ (@sdiff (Finset (Bond L))
        (@Finset.instSDiff (Bond L) (fun a b => instDecidableEqProd a b)) D A).card := by
    apply Finset.card_le_card
    intro e he
    simpa only [Finset.mem_sdiff] using he
  have capD : (D \ (X ∆ Y)).card ≤ 18*R := (sameCard _).trans cap
  have capR : ((D \ (X ∆ Y)).card : ℝ) ≤ 18*R := by exact_mod_cast capD
  have expLe : Real.exp (-36*w*R) ≤ Real.exp (-2*w*(D \ (X ∆ Y)).card) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left capR hw]
  have low := (mul_le_mul_of_nonneg_right expLe (Real.exp_pos _).le).trans
    (pair_weight_lower hw X Y D (X ∆ Y) (by intro _ h; exact h))
  have lift := mul_le_mul_of_nonneg_left low (Real.exp_pos (36*w*R)).le
  rw [← mul_assoc,← Real.exp_add,show 36*w*(R:ℝ)+ -36*w*R=0 by ring,Real.exp_zero,one_mul] at lift
  unfold toggle
  rw [boxPrefix,dite_eq_left closed]
  exact lift

private theorem edgeEndpoints_inside (A : Arc L) (x : Fin L) (h : insideTile A (edge x)) :
    insideTile A (vertex x) ∧ insideTile A (vertex (x+1)) := by
  change (x-A.start).val+1 ≤ A.width at h
  have rel : (x+1-A.start).val = (x-A.start).val+1 := by
    rw [show x+1-A.start = (x-A.start)+1 by abel]
    exact Fin.val_add_one_of_lt' (by have := A.width_lt; omega)
  change (x-A.start).val ≤ A.width ∧ (x+1-A.start).val ≤ A.width
  rw [rel]
  exact ⟨by omega,h⟩

private theorem atomBoundary_inside {n : ℕ} {B : Fin n → Arc L} {w v : Word L n}
    (localW : insideWord B w) (used : v ∈ (d n (atom w)).support) : insideWord B v := by
  induction n with
  | zero => trivial
  | succ n ih =>
    obtain ⟨a,w⟩ := w
    rw [← cons_atom (n:=n) a w] at used
    cases a with
    | vertex x =>
      rw [d_vertex] at used
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support used)
      exact ⟨localW.1,ih localW.2 hz⟩
    | edge x =>
      rw [d_edge] at used
      rcases Finset.mem_union.mp (Finsupp.support_add used) with first | last
      · rcases Finset.mem_union.mp (Finsupp.support_add first) with boundary | twin
        · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support boundary)
          exact ⟨localW.1,ih localW.2 hz⟩
        · rw [cons_atom] at twin
          have eq := Finset.mem_singleton.mp (Finsupp.support_single_subset twin)
          subst v
          exact ⟨(edgeEndpoints_inside (B 0) x localW.1).1,localW.2⟩
      · rw [cons_atom] at last
        have eq := Finset.mem_singleton.mp (Finsupp.support_single_subset last)
        subst v
        exact ⟨(edgeEndpoints_inside (B 0) x localW.1).2,localW.2⟩

theorem trace_inside (B : Axis → Arc L) (l : List (Plaquette L))
    (localFace : ∀ p ∈ l, insideWord B (plaquetteWord p)) (e : Bond L)
    (used : e ∈ (plaquetteTrace l).support) : insideWord B (bondWord e) := by
  induction l with
  | nil => simp [plaquetteTrace] at used
  | cons p l ih =>
    change e ∈ (plaquetteBoundary p+plaquetteTrace l).support at used
    rcases Finset.mem_union.mp (Finsupp.support_add used) with head | tail
    · apply atomBoundary_inside (localFace p List.mem_cons_self)
      rw [← plaquetteBoundary_recode]
      change bondWord e ∈ ((plaquetteBoundary p).mapDomain bondWord).support
      rw [Finsupp.mapDomain_support_of_injective bondWord_injective]
      exact Finset.mem_image_of_mem _ head
    · exact ih (fun q hq => localFace q (List.mem_cons_of_mem _ hq)) tail

theorem bondMask_supportOf (c : Chain (Bond L)) : bondMask c.support = c := by
  ext e
  rw [bondMask_apply]
  by_cases zero : c e = 0
  · have off := Finsupp.notMem_support_iff.mpr zero
    simp [edgeBits,off,zero]
  · have on := Finsupp.mem_support_iff.mpr zero
    have one : c e = 1 := by
      exact (by decide : ∀ x : Bit, x ≠ 0 → x = 1) _ zero
    rw [one]
    simp [edgeBits,on]

theorem traceSupport_append (l m : List (Plaquette L)) :
    (plaquetteTrace (l++m)).support = (plaquetteTrace l).support ∆ (plaquetteTrace m).support := by
  have maskAdd (X Y : Finset (Bond L)) : bondMask (X ∆ Y) = bondMask X + bondMask Y := by
    ext e
    simp only [bondMask_apply,Finsupp.add_apply,edgeBits_xor,Pi.add_apply]
  have eq := congrArg Finsupp.support (maskAdd (plaquetteTrace l).support (plaquetteTrace m).support)
  rw [bondMask_support,bondMask_supportOf,bondMask_supportOf] at eq
  rw [plaquetteTrace,List.map_append,List.sum_append]
  exact eq.symm

theorem traceSupport_even (l : List (Plaquette L)) :
    even (graph L) (edgeBits (plaquetteTrace l).support) := by
  have closed : d 3 (bondChain L (plaquetteTrace l)) = 0 := by
    rw [plaquetteTrace_recode]
    exact LinearMap.congr_fun (d_squared 3) _
  have bound := (bondChain_even_iff _).mp closed
  rw [even]
  ext v
  have atV := congrArg (fun c : Chain (Vertex L) => c v) bound
  rw [incidenceBoundary_apply] at atV
  have coeff (e : Bond L) : edgeBits (plaquetteTrace l).support e = plaquetteTrace l e := by
    rw [← bondMask_apply,bondMask_supportOf]
  simpa only [show edgeBits (plaquetteTrace l).support = (fun e => plaquetteTrace l e) from funext coeff,
    Finsupp.zero_apply, Pi.zero_apply] using atV

abbrev BoxState (B : Axis → Arc L) (charge : Bits (Vertex L)) :=
  {X : Finset (Bond L) // (∀ e ∈ X, insideWord B (bondWord e)) ∧
    (incident (graph L)).mulVecLin (edgeBits X) = charge}

abbrev BoxFace (B : Axis → Arc L) := {p : Plaquette L // insideWord B (plaquetteWord p)}

instance boxStateFintype (B : Axis → Arc L) (charge : Bits (Vertex L)) :
    Fintype (BoxState B charge) := Fintype.ofFinite _

instance boxFaceFintype (B : Axis → Arc L) : Fintype (BoxFace B) := Fintype.ofFinite _

theorem boxState_xor_inside {B : Axis → Arc L} {charge : Bits (Vertex L)}
    (s t : BoxState B charge) : ∀ e ∈ s.val ∆ t.val, insideWord B (bondWord e) := by
  intro e he
  exact (Finset.mem_symmDiff.mp he).elim (fun h => s.property.1 _ h.1) (fun h => t.property.1 _ h.1)

def boxStateToggle {B : Axis → Arc L} {charge : Bits (Vertex L)}
    (s : BoxState B charge) (D : Finset (Bond L))
    (localBond : ∀ e ∈ D, insideWord B (bondWord e)) (closed : even (graph L) (edgeBits D)) :
    BoxState B charge := by
  refine ⟨s.val ∆ D,?_,?_⟩
  · intro e he
    exact (Finset.mem_symmDiff.mp he).elim (fun h => s.property.1 _ h.1) (fun h => localBond _ h.1)
  · rw [edgeBits_xor,map_add,s.property.2,show (incident (graph L)).mulVecLin (edgeBits D)=0 from closed,add_zero]

def boxJump {B : Axis → Arc L} {charge : Bits (Vertex L)} (s : BoxState B charge)
    (a : BoxFace B) : BoxState B charge :=
  boxStateToggle s (plaquetteTrace [a.val]).support
    (trace_inside B [a.val] (by intro p hp; exact (List.mem_singleton.mp hp).symm ▸ a.property))
    (traceSupport_even [a.val])

def boxPairWord {B : Axis → Arc L} {charge : Bits (Vertex L)} (s t : BoxState B charge) :
    List (Plaquette L) :=
  chamberPlaquetteWord B (s.val ∆ t.val) (sameBoundary_even_xor _ _ (s.property.2.trans t.property.2.symm))

theorem boxPairPrefix_eq {B : Axis → Arc L} {charge : Bits (Vertex L)}
    (s t : BoxState B charge) (k : ℕ) :
    boxPrefix B k (s.val ∆ t.val) = (plaquetteTrace ((boxPairWord s t).take k)).support := by
  rw [boxPrefix,dite_eq_left (sameBoundary_even_xor _ _ (s.property.2.trans t.property.2.symm))]
  rfl

theorem boxPairWord_inside {B : Axis → Arc L} {charge : Bits (Vertex L)}
    (s t : BoxState B charge) (a : Plaquette L) (h : a ∈ boxPairWord s t) :
    insideWord B (plaquetteWord a) :=
  chamberPlaquetteWord_inside _ _ _ (boxState_xor_inside s t) a h

def boxPairSlot {B : Axis → Arc L} {charge : Bits (Vertex L)}
    (k : ℕ) (p : BoxState B charge × BoxState B charge) : BoxState B charge × BoxState B charge := by
  let D := boxPrefix B k (p.1.val ∆ p.2.val)
  have formula : D = (plaquetteTrace ((boxPairWord p.1 p.2).take k)).support := boxPairPrefix_eq p.1 p.2 k
  have inside : ∀ e ∈ D, insideWord B (bondWord e) := by
    rw [formula]
    exact trace_inside B _ (fun a ha => boxPairWord_inside p.1 p.2 a (List.mem_of_mem_take ha))
  have closed : even (graph L) (edgeBits D) := by
    rw [formula]
    exact traceSupport_even _
  exact (boxStateToggle p.1 D inside closed,boxStateToggle p.2 D inside closed)

theorem boxPairSlot_values {B : Axis → Arc L} {charge : Bits (Vertex L)}
    (k : ℕ) (p : BoxState B charge × BoxState B charge) :
    ((boxPairSlot k p).1.val,(boxPairSlot k p).2.val) =
      toggle (boxPrefix B k) (p.1.val,p.2.val) := rfl

def boxPairPerm {B : Axis → Arc L} {charge : Bits (Vertex L)} (k : ℕ) :
    Equiv.Perm (BoxState B charge × BoxState B charge) :=
  Function.Involutive.toPerm (f := boxPairSlot k) (by
    intro p
    have twice := (boxPairSlot_values k (boxPairSlot k p)).trans
      ((congrArg (toggle (boxPrefix B k)) (boxPairSlot_values k p)).trans
        (toggle_involutive _ (p.1.val,p.2.val)))
    exact Prod.ext (Subtype.ext (congrArg Prod.fst twice)) (Subtype.ext (congrArg Prod.snd twice)))

theorem boxPairPerm_first {B : Axis → Arc L} {charge : Bits (Vertex L)} (k : ℕ)
    (p : BoxState B charge × BoxState B charge) :
    (boxPairPerm k p).1.val = p.1.val ∆ (plaquetteTrace ((boxPairWord p.1 p.2).take k)).support := by
  change p.1.val ∆ boxPrefix B k (p.1.val ∆ p.2.val) = _
  rw [boxPairPrefix_eq]

theorem boxPairPerm_start {B : Axis → Arc L} {charge : Bits (Vertex L)}
    (p : BoxState B charge × BoxState B charge) : (boxPairPerm 0 p).1 = p.1 := by
  apply Subtype.ext
  rw [boxPairPerm_first]
  simp [plaquetteTrace]

theorem boxPairWord_length {B : Axis → Arc L} {charge : Bits (Vertex L)}
    (s t : BoxState B charge) (R : ℕ) (width : ∀ i, (B i).width ≤ R) :
    (boxPairWord s t).length ≤ 9*R*L^3 := by
  have bound := chamberPlaquetteWord_length_le B _
    (sameBoundary_even_xor _ _ (s.property.2.trans t.property.2.symm)) (boxState_xor_inside s t) R width
  have counts : (s.val ∆ t.val).card ≤ 3*L^3 := by
    have size : Fintype.card (Bond L) = 3*L^3 := by simp [Bond,Vertex,Axis]
    exact (Finset.card_le_univ _).trans_eq size
  exact bound.trans ((Nat.mul_le_mul_left (3*R) counts).trans_eq (by ring))

theorem boxPairPerm_finish {B : Axis → Arc L} {charge : Bits (Vertex L)}
    (p : BoxState B charge × BoxState B charge) (R : ℕ) (width : ∀ i, (B i).width ≤ R) :
    (boxPairPerm (9*R*L^3) p).1 = p.2 := by
  have exit := chamberPlaquetteWord_fills B _
    (sameBoundary_even_xor _ _ (p.1.property.2.trans p.2.property.2.symm)) (boxState_xor_inside p.1 p.2)
  change plaquetteTrace (boxPairWord p.1 p.2) = bondMask (p.1.val ∆ p.2.val) at exit
  apply Subtype.ext
  rw [boxPairPerm_first,List.take_of_length_le (boxPairWord_length p.1 p.2 R width),exit,bondMask_support,
    ← symmDiff_assoc,symmDiff_self,bot_symmDiff]

theorem boxPairPerm_step {B : Axis → Arc L} {charge : Bits (Vertex L)}
    (p : BoxState B charge × BoxState B charge) (k : ℕ) :
    (boxPairPerm (k+1) p).1 = (boxPairPerm k p).1 ∨
      ∃ a : BoxFace B, (boxPairPerm (k+1) p).1 = boxJump (boxPairPerm k p).1 a := by
  let word := boxPairWord p.1 p.2
  by_cases step : k < word.length
  · let a : BoxFace B := ⟨word[k],boxPairWord_inside p.1 p.2 _ (List.getElem_mem step)⟩
    right
    refine ⟨a,Subtype.ext ?_⟩
    change (boxPairPerm (k+1) p).1.val = (boxPairPerm k p).1.val ∆ (plaquetteTrace [word[k]]).support
    rw [boxPairPerm_first,boxPairPerm_first]
    change p.1.val ∆ (plaquetteTrace (word.take (k+1))).support =
      (p.1.val ∆ (plaquetteTrace (word.take k)).support) ∆ (plaquetteTrace [word[k]]).support
    rw [List.take_succ_eq_append_getElem step,traceSupport_append,symmDiff_assoc]
  · left
    apply Subtype.ext
    rw [boxPairPerm_first,boxPairPerm_first]
    have length : word.length ≤ k := Nat.le_of_not_gt step
    exact congrArg (fun l => p.1.val ∆ (plaquetteTrace l).support)
      ((List.take_of_length_le (length.trans (Nat.le_succ k))).trans (List.take_of_length_le length).symm)

def boxGibbsWeight {B : Axis → Arc L} {charge : Bits (Vertex L)} (w : ℝ)
    (s : BoxState B charge) : ℝ := Real.exp (-w * (s.val.card : ℝ))

def boxGibbsPartition (B : Axis → Arc L) (charge : Bits (Vertex L)) (w : ℝ) : ℝ :=
  ∑ s : BoxState B charge, boxGibbsWeight w s

def boxGibbsLaw {B : Axis → Arc L} {charge : Bits (Vertex L)} (w : ℝ)
    (s : BoxState B charge) : ℝ := boxGibbsWeight w s / boxGibbsPartition B charge w

private theorem boxGibbsLaw_nonneg {B : Axis → Arc L} {charge : Bits (Vertex L)} (w : ℝ)
    (s : BoxState B charge) : 0 ≤ boxGibbsLaw w s :=
  div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

private theorem boxGibbsLaw_sum {B : Axis → Arc L} {charge : Bits (Vertex L)} (w : ℝ)
    (ref : BoxState B charge) : ∑ s : BoxState B charge, boxGibbsLaw w s = 1 := by
  have pos : 0 < boxGibbsPartition B charge w :=
    Finset.sum_pos' (fun _ _ => (Real.exp_pos _).le) ⟨ref,Finset.mem_univ _,Real.exp_pos _⟩
  unfold boxGibbsLaw
  rw [← Finset.sum_div]
  exact div_self pos.ne'

private theorem boxGibbsLaw_pair {B : Axis → Arc L} {charge : Bits (Vertex L)} (w : ℝ)
    (s t : BoxState B charge) :
    boxGibbsLaw w s * boxGibbsLaw w t = pairWeight w (s.val,t.val)/(boxGibbsPartition B charge w)^2 := by
  unfold boxGibbsLaw boxGibbsWeight pairWeight
  rw [div_mul_div_comm,← Real.exp_add,← mul_add,pow_two]

theorem boxPairPerm_density {B : Axis → Arc L} {charge : Bits (Vertex L)}
    (p : BoxState B charge × BoxState B charge) (R : ℕ) (width : ∀ i, (B i).width ≤ R)
    {w : ℝ} (hw : 0 ≤ w) (k : ℕ) :
    boxGibbsLaw w p.1 * boxGibbsLaw w p.2 ≤
      Real.exp (36*w*R) * (boxGibbsLaw w (boxPairPerm k p).1 * boxGibbsLaw w (boxPairPerm k p).2) := by
  rw [boxGibbsLaw_pair,boxGibbsLaw_pair,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have values := boxPairSlot_values k p
  change ((boxPairPerm k p).1.val,(boxPairPerm k p).2.val) = _ at values
  rw [values]
  exact boxPair_weight_le B _ _ (p.1.property.2.trans p.2.property.2.symm)
    (boxState_xor_inside p.1 p.2) R width hw k

theorem boxGibbs_variance_le {B : Axis → Arc L} {charge : Bits (Vertex L)}
    (ref : BoxState B charge) (R : ℕ) (width : ∀ i, (B i).width ≤ R) {w : ℝ} (hw : 0 ≤ w)
    (f : BoxState B charge → ℝ) :
    ((∑ s, boxGibbsLaw w s * f s^2) - (∑ s, boxGibbsLaw w s * f s)^2) ≤
      (((9*R*L^3 : ℕ) : ℝ)^2 * Real.exp (36*w*R)/2) *
        ∑ s, boxGibbsLaw w s * ∑ a : BoxFace B, (f (boxJump s a)-f s)^2 := by
  exact chamberPositivePairVariance _ (boxGibbsLaw_nonneg w) (boxGibbsLaw_sum w ref) boxJump boxPairPerm
    _ _ (fun p _ => boxPairPerm_start p) (fun p _ => boxPairPerm_finish p R width)
    (fun k _ p _ => boxPairPerm_step p k) (fun k _ p => boxPairPerm_density p R width hw k) f

/-- The two-copy estimate in the single-chamber Dirichlet normalization. -/
theorem boxGibbs_variance_le_rateForm {B : Axis → Arc L} {charge : Bits (Vertex L)}
    (ref : BoxState B charge) (R : ℕ) (width : ∀ i, (B i).width ≤ R) {w g : ℝ} (hw : 0 ≤ w)
    (hg : 0 < g) (f : BoxState B charge → ℝ)
    (rate : BoxState B charge → BoxFace B → ℝ) (floor : ∀ s a, g ≤ rate s a) :
    ((∑ s, boxGibbsLaw w s * f s^2) - (∑ s, boxGibbsLaw w s * f s)^2) ≤
      (((9*R*L^3 : ℕ) : ℝ)^2 * Real.exp (36*w*R) / g) *
        ((1/2 : ℝ) * ∑ s, boxGibbsLaw w s * ∑ a : BoxFace B, rate s a * (f (boxJump s a)-f s)^2) := by
  let k := ((9*R*L^3 : ℕ) : ℝ)^2 * Real.exp (36*w*R)
  let diff (s : BoxState B charge) (a : BoxFace B) := (f (boxJump s a)-f s)^2
  let U := ∑ s, boxGibbsLaw w s * ∑ a, diff s a
  let D := ∑ s, boxGibbsLaw w s * ∑ a, rate s a * diff s a
  have energy : g * U ≤ D := by
    unfold U D
    simp only [Finset.mul_sum,mul_left_comm g]
    exact Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (floor s a) (sq_nonneg _))
        (boxGibbsLaw_nonneg w s)
  have cut : U ≤ D / g := (le_div_iff₀ hg).mpr (by simpa only [mul_comm U g] using energy)
  have kn : 0 ≤ k / 2 := by dsimp [k]; positivity
  change _ ≤ k / g * ((1/2 : ℝ) * D)
  calc
    _ ≤ (k/2) * U := boxGibbs_variance_le ref R width hw f
    _ ≤ (k/2) * (D/g) := mul_le_mul_of_nonneg_left cut kn
    _ = _ := by ring

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreeLocalVariance

-- P1 SOURCE PaperA.RelayChamberThreeLocalWords block
/-
module

public import PaperA.RelayChamberThreeSyndrome
public import PaperA.RelayChamberConeWords
public import PaperA.RelayChamberTrailOrder

/-! Native three-dimensional local plaquette words in Appendix O.1.
The generic trail order and cubical cone serialization are reused in
dimension three. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.Ising PaperA.Ising.StaticWinding
open PaperA.Relay.Tube Tile

variable {L : ℕ} [NeZero L]

private theorem word_inside {B : Axis → Arc L} (t : Axis → Tile L) :
    insideWord B (t 0,t 1,t 2,()) ↔ ∀ i, insideTile (B i) (t i) := by
  change (insideTile (B 0) (t 0) ∧ insideTile (B 1) (t 1) ∧ insideTile (B 2) (t 2) ∧ True) ↔ _
  constructor
  · intro hm i
    fin_cases i
    · exact hm.1
    · exact hm.2.1
    · exact hm.2.2.1
  · intro hm
    exact ⟨hm 0,hm 1,hm 2,trivial⟩

theorem vertexWord_inside {B : Axis → Arc L} {x : Vertex L} :
    insideWord B (vertexWord x) ↔ ∀ i, (B i).contains (x i) :=
  word_inside (fun i => vertex (x i))

theorem edge_inside_endpoints {B : Axis → Arc L} {b : Bond L} (hb : insideWord B (bondWord b)) :
    insideWord B (vertexWord ((graph L).src b)) ∧ insideWord B (vertexWord ((graph L).dst b)) := by
  have each := (word_inside (edgeTile b.2 b.1)).mp hb
  have advance (A : Arc L) (y : Fin L) (h : (y-A.start).val+1 ≤ A.width) :
      A.contains y ∧ A.contains (y+1) := by
    have order : (y+1-A.start).val = (y-A.start).val+1 := by
      rw [show y+1-A.start = (y-A.start)+1 by abel]
      exact Fin.val_add_one_of_lt' (by have := A.width_lt; omega)
    exact ⟨by unfold Arc.contains; omega,by unfold Arc.contains; rw [order]; exact h⟩
  rw [vertexWord_inside,vertexWord_inside]
  constructor <;> intro j <;> by_cases hj : j = b.1
  · have h : (b.2 j-(B j).start).val+1 ≤ (B j).width := by
      simpa only [edgeTile,hj,ite_true,insideTile] using each j
    exact (advance _ _ h).1
  · simpa only [graph,edgeTile,hj,ite_false,insideTile] using each j
  · have h : (b.2 j-(B j).start).val+1 ≤ (B j).width := by
      simpa only [edgeTile,hj,ite_true,insideTile] using each j
    simpa only [graph,shift,hj,ite_true] using (advance _ _ h).2
  · simpa only [graph,shift,edgeTile,hj,ite_false,insideTile] using each j

def bondMask (A : Finset (Bond L)) : Chain (Bond L) := ∑ b ∈ A, atom b

theorem bondMask_apply (A : Finset (Bond L)) (b : Bond L) :
    bondMask A b = edgeBits A b := by
  unfold bondMask
  rw [Finset.sum_apply']
  by_cases hit : b ∈ A
  · rw [Finset.sum_eq_single b]
    · simp [atom,edgeBits,hit]
    · intro e _ diff
      simp [atom,Finsupp.single_apply,Ne.symm diff]
    · exact fun none => (none hit).elim
  · rw [show edgeBits A b = 0 by simp [edgeBits,hit]]
    apply Finset.sum_eq_zero
    intro e he
    have neq : b ≠ e := fun eq => hit (eq ▸ he)
    simp [atom,Finsupp.single_apply,edgeBits,hit,neq]

theorem bondMask_support (A : Finset (Bond L)) : (bondMask A).support = A := by
  ext b
  rw [Finsupp.mem_support_iff,bondMask_apply]
  by_cases hit : b ∈ A <;> simp [edgeBits,hit]

private def bondListChain (l : List (Bond L)) : Chain (Word L 3) :=
  chamberCellSum (l.map bondWord)

private theorem bondListChain_append (l m : List (Bond L)) :
    bondListChain (l++m) = bondListChain l + bondListChain m := by
  unfold bondListChain
  rw [List.map_append]
  exact chamberCellSum_append _ _

private theorem bondListChain_eq_mask {l : List (Bond L)} (hn : l.Nodup) :
    bondListChain l = bondChain L (bondMask l.toFinset) := by
  induction l with
  | nil => simp [bondListChain,bondMask,chamberCellSum]
  | cons b l ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp hn
    change atom (bondWord b) + bondListChain l = _
    rw [List.toFinset_cons,bondMask,Finset.sum_insert (by simpa using fresh),map_add,
      ih tail,bondMask]
    simp only [bondChain,recode_atom]

private theorem bondListChain_boundary {u v : Vertex L} {l : List (Bond L)}
    (walk : BondWalk (graph L) u v l) :
    d 3 (bondListChain l) = atom (vertexWord u)+atom (vertexWord v) := by
  induction walk with
  | nil u => simp [bondListChain,chamberCellSum,ZModModule.add_self]
  | @cons u x v b bs ends _ ih =>
    change d 3 (atom (bondWord b)+bondListChain bs) = _
    rw [map_add,bondWord_boundary,ih]
    have atEnds : atom (vertexWord ((graph L).src b))+atom (vertexWord ((graph L).dst b)) =
        atom (vertexWord u)+atom (vertexWord x) := by
      rcases ends with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> simp [h₁,h₂,add_comm]
    rw [atEnds]
    calc
      _ = (atom (vertexWord u)+atom (vertexWord v))+(atom (vertexWord x)+atom (vertexWord x)) := by abel
      _ = _ := by rw [ZModModule.add_self,add_zero]

private theorem walk_start_inside {B : Axis → Arc L} {u v : Vertex L} {l : List (Bond L)}
    (walk : BondWalk (graph L) u v l) (nonempty : l ≠ [])
    (localBond : ∀ b ∈ l, insideWord B (bondWord b)) : insideWord B (vertexWord u) := by
  cases walk with
  | nil _ => exact (nonempty rfl).elim
  | @cons u x v b bs ends _ =>
    have h := edge_inside_endpoints (localBond b List.mem_cons_self)
    rcases ends with ⟨a,_⟩ | ⟨_,b⟩
    · exact a ▸ h.1
    · exact b ▸ h.2

private theorem trail_prefix_boundary {B : Axis → Arc L} (ls : List (List (Bond L)))
    (loops : ∀ l ∈ ls, ∃ u, BondWalk (graph L) u u l)
    (localBond : ∀ b ∈ ls.flatten, insideWord B (bondWord b)) (j : ℕ) :
    d 3 (bondListChain (ls.flatten.take j)) = 0 ∨
      ∃ (a b : Vertex L), insideWord B (vertexWord a) ∧ insideWord B (vertexWord b) ∧
        d 3 (bondListChain (ls.flatten.take j)) = atom (vertexWord a)+atom (vertexWord b) := by
  induction ls generalizing j with
  | nil => exact Or.inl (by simp [bondListChain,chamberCellSum])
  | cons l rest ih =>
    obtain ⟨u,walk⟩ := loops l List.mem_cons_self
    change d 3 (bondListChain ((l++rest.flatten).take j)) = 0 ∨ _
    by_cases stop : j ≤ l.length
    · simp only [List.flatten_cons,List.take_append_of_le_length stop]
      by_cases empty : l.take j = []
      · left
        simp [empty,bondListChain,chamberCellSum]
      obtain ⟨v,prefixWalk⟩ := chamberBondWalk_take walk j
      have inside (e) (he : e ∈ l.take j) : insideWord B (bondWord e) :=
        localBond e (List.mem_append.mpr (Or.inl (List.mem_of_mem_take he)))
      refine Or.inr ⟨u,v,walk_start_inside prefixWalk empty inside,?_,bondListChain_boundary prefixWalk⟩
      exact walk_start_inside prefixWalk.reverse (by simpa using empty)
        (fun e he => inside e (List.mem_reverse.mp he))
    · have hdone : d 3 (bondListChain l) = 0 := by
        rw [bondListChain_boundary walk,ZModModule.add_self]
      simp only [List.flatten_cons,List.take_append,List.take_of_length_le (Nat.le_of_not_ge stop),
        bondListChain_append,map_add,hdone,zero_add]
      exact ih (fun a ha => loops a (List.mem_cons_of_mem _ ha))
        (fun b hb => localBond b (List.mem_append.mpr (Or.inr hb))) (j-l.length)

private theorem trails_boundary (ls : List (List (Bond L)))
    (loops : ∀ l ∈ ls, ∃ u, BondWalk (graph L) u u l) : d 3 (bondListChain ls.flatten) = 0 := by
  induction ls with
  | nil => simp [bondListChain,chamberCellSum]
  | cons l rest ih =>
    obtain ⟨u,walk⟩ := loops l List.mem_cons_self
    rw [List.flatten_cons,bondListChain_append,map_add,bondListChain_boundary walk,ZModModule.add_self,
      zero_add]
    exact ih (fun m hm => loops m (List.mem_cons_of_mem _ hm))

private theorem bondListChain_local {B : Axis → Arc L} (l : List (Bond L))
    (localBond : ∀ b ∈ l, insideWord B (bondWord b)) : bondListChain l ∈ localChains B 1 := by
  intro z hz
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (chamberCellSum_mem_list hz)
  exact ⟨localBond b hb,bondWord_degree b⟩

private theorem cone_boundary (B : Axis → Arc L) {c : Chain (Word L 3)} (hc : c ∈ localChains B 1) :
    d 3 (cone B c) = c + cone B (d 3 c) := by
  have each (z : Word L 3) (hz : z ∈ c.support) :
      d 3 (cone B (atom z)) + cone B (d 3 (atom z)) = atom z := by
    obtain ⟨inside,erank⟩ := hc hz
    simpa only [erank,Nat.one_ne_zero,ite_false,add_zero] using homotopy_atom B z inside
  have eq := on_support (((d 3).comp (cone B)) + ((cone B).comp (d 3))) LinearMap.id c each
  change d 3 (cone B c) + cone B (d 3 c) = c at eq
  calc
    _ = (d 3 (cone B c) + cone B (d 3 c)) + cone B (d 3 c) := by
      rw [add_assoc,ZModModule.add_self,add_zero]
    _ = _ := by rw [eq]

private theorem take_flatMap {X Y : Type*} (f : X → List Y) (l : List X) (i : ℕ) :
    ∃ j tail, (l.flatMap f).take i = (l.take j).flatMap f ++ tail ∧
      (tail = [] ∨ ∃ e ∈ l, ∃ t, tail = (f e).take t) := by
  induction l generalizing i with
  | nil => exact ⟨0,[],by simp,Or.inl rfl⟩
  | cons e l ih =>
    by_cases stop : i ≤ (f e).length
    · refine ⟨0,(f e).take i,?_,Or.inr ⟨e,List.mem_cons_self,i,rfl⟩⟩
      exact List.take_append_of_le_length stop
    · obtain ⟨j,tail,eq,active⟩ := ih (i-(f e).length)
      refine ⟨j+1,tail,?_,?_⟩
      · simp only [List.flatMap_cons,List.take_append,List.take_of_length_le (Nat.le_of_not_ge stop),
          eq,List.take_succ_cons,List.append_assoc]
      · rcases active with rfl | ⟨a,ha,t,rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨a,List.mem_cons_of_mem _ ha,t,rfl⟩

private theorem coneWords_sum (B : Axis → Arc L) (l : List (Bond L)) :
    chamberCellSum (l.flatMap fun b => chamberConeCells B (bondWord b)) = cone B (bondListChain l) := by
  induction l with
  | nil => simp [bondListChain,chamberCellSum]
  | cons b l ih =>
    change chamberCellSum (chamberConeCells B (bondWord b) ++ _) =
      cone B (atom (bondWord b)+bondListChain l)
    rw [chamberCellSum_append,chamberConeCells_sum]
    change cone B (atom (bondWord b)) +
      chamberCellSum (l.flatMap fun e => chamberConeCells B (bondWord e)) = _
    rw [ih,map_add]

def readPlaquette (w : Word L 3) : Plaquette L :=
  if legal : degree w = 2 then (exists_plaquetteWord_of_degree_two legal).choose else (0,0)

private theorem readPlaquette_word {w : Word L 3} (hw : degree w = 2) :
    plaquetteWord (readPlaquette w) = w := by
  rw [readPlaquette,dite_eq_left hw]
  exact (exists_plaquetteWord_of_degree_two hw).choose_spec

def chamberWords (B : Axis → Arc L) (A : Finset (Bond L)) (closed : even (graph L) (edgeBits A)) :
    List (Word L 3) :=
  (chamberEvenTrailLists (graph L) A closed).flatten.flatMap fun b => chamberConeCells B (bondWord b)

/-- A list of actual three-dimensional plaquettes, ordered by closed trails
and then by their coordinate strips. -/
def chamberPlaquetteWord (B : Axis → Arc L) (A : Finset (Bond L)) (closed : even (graph L) (edgeBits A)) :
    List (Plaquette L) := (chamberWords B A closed).map readPlaquette

def plaquetteTrace (l : List (Plaquette L)) : Chain (Bond L) :=
  (l.map plaquetteBoundary).sum

theorem plaquetteTrace_recode (l : List (Plaquette L)) :
    bondChain L (plaquetteTrace l) = d 3 (chamberCellSum (l.map plaquetteWord)) := by
  induction l with
  | nil => simp [plaquetteTrace,chamberCellSum]
  | cons p l ih =>
    change bondChain L (plaquetteBoundary p+plaquetteTrace l) =
      d 3 (atom (plaquetteWord p)+chamberCellSum (l.map plaquetteWord))
    rw [map_add,map_add,plaquetteBoundary_recode,ih]

private theorem chamberWords_plaquettes (B : Axis → Arc L) (A : Finset (Bond L))
    (closed : even (graph L) (edgeBits A)) (localBond : ∀ b ∈ A, insideWord B (bondWord b))
    (z : Word L 3) (hz : z ∈ chamberWords B A closed) : insideWord B z ∧ degree z = 2 := by
  obtain ⟨b,hm,part⟩ := List.mem_flatMap.mp hz
  have h := chamberConeCells_inside B
    (localBond b ((chamberEvenTrailLists_mem (graph L) A closed b).mp hm)) part
  simpa only [bondWord_degree] using h

private theorem chamberPlaquetteWord_take_recode (B : Axis → Arc L) (A : Finset (Bond L))
    (closed : even (graph L) (edgeBits A)) (localBond : ∀ b ∈ A, insideWord B (bondWord b)) (t : ℕ) :
    bondChain L (plaquetteTrace ((chamberPlaquetteWord B A closed).take t)) =
      d 3 (chamberCellSum ((chamberWords B A closed).take t)) := by
  rw [plaquetteTrace_recode,chamberPlaquetteWord,← List.map_take,List.map_map]
  apply congrArg (fun words => d 3 (chamberCellSum words))
  calc
    _ = ((chamberWords B A closed).take t).map id := by
      apply List.map_congr_left
      intro z hz
      exact readPlaquette_word (chamberWords_plaquettes B A closed localBond _ (List.mem_of_mem_take hz)).2
    _ = _ := List.map_id _

theorem chamberPlaquetteWord_fills (B : Axis → Arc L) (A : Finset (Bond L))
    (closed : even (graph L) (edgeBits A)) (localBond : ∀ b ∈ A, insideWord B (bondWord b)) :
    plaquetteTrace (chamberPlaquetteWord B A closed) = bondMask A := by
  let ls := chamberEvenTrailLists (graph L) A closed
  have info := chamberEvenTrailLists_spec (graph L) A closed
  have localPart (b) (hb : b ∈ ls.flatten) : insideWord B (bondWord b) :=
    localBond b ((chamberEvenTrailLists_mem (graph L) A closed b).mp hb)
  have exactFill := (box_exact B (by decide : 0 < 1) (bondListChain ls.flatten)
    (bondListChain_local ls.flatten localPart) (trails_boundary ls info.1)).2
  have read := chamberPlaquetteWord_take_recode B A closed localBond (chamberWords B A closed).length
  have plen : (chamberPlaquetteWord B A closed).length ≤ (chamberWords B A closed).length := by
    simp [chamberPlaquetteWord]
  rw [List.take_of_length_le plen,List.take_of_length_le le_rfl] at read
  apply bondChain_injective (L:=L)
  rw [read]
  change d 3 (chamberCellSum (ls.flatten.flatMap fun b => chamberConeCells B (bondWord b))) = _
  rw [coneWords_sum,exactFill,bondListChain_eq_mask info.2.1]
  have edges : ls.flatten.toFinset = A := by
    ext b
    simpa only [List.mem_toFinset] using chamberEvenTrailLists_mem (graph L) A closed b
  exact congrArg (fun S => bondChain L (bondMask S)) edges

private theorem bondChain_support (s : Chain (Bond L)) :
    (bondChain L s).support = s.support.image bondWord :=
  Finsupp.mapDomain_support_of_injective bondWord_injective _

/-- A prefix residual comes from at most two vertex tracks and one
unfinished edge strip. -/
theorem chamberPlaquetteWord_prefix_residual (B : Axis → Arc L) (A : Finset (Bond L))
    (closed : even (graph L) (edgeBits A)) (localBond : ∀ b ∈ A, insideWord B (bondWord b))
    (t : ℕ) :
    ∃ paths active : Chain (Word L 3),
      (paths = 0 ∨ ∃ u v : Vertex L, insideWord B (vertexWord u) ∧ insideWord B (vertexWord v) ∧
        paths = cone B (atom (vertexWord u)) + cone B (atom (vertexWord v))) ∧
      (active = 0 ∨ ∃ e ∈ A, ∃ t,
        active = d 3 (chamberCellSum ((chamberConeCells B (bondWord e)).take t))) ∧
      ∀ e ∈ (plaquetteTrace ((chamberPlaquetteWord B A closed).take t)).support \ A,
        bondWord e ∈ (paths+active).support := by
  let ls := chamberEvenTrailLists (graph L) A closed
  let f (b : Bond L) := chamberConeCells B (bondWord b)
  let l := (chamberPlaquetteWord B A closed).take t
  have info := chamberEvenTrailLists_spec (graph L) A closed
  have inside (b) (hb : b ∈ ls.flatten) : insideWord B (bondWord b) :=
    localBond b ((chamberEvenTrailLists_mem (graph L) A closed b).mp hb)
  obtain ⟨j,tail,split,active⟩ := take_flatMap f ls.flatten t
  let finished := ls.flatten.take j
  let C := bondListChain finished
  let paths := cone B (d 3 C)
  let strip := d 3 (chamberCellSum tail)
  have Cinside : C ∈ localChains B 1 :=
    bondListChain_local finished (fun b hb => inside b (List.mem_of_mem_take hb))
  have Csub : C.support ⊆ A.image bondWord := by
    intro z hz
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (chamberCellSum_mem_list hz)
    exact Finset.mem_image_of_mem _ ((chamberEvenTrailLists_mem (graph L) A closed b).mp (List.mem_of_mem_take hb))
  have combined : bondChain L (plaquetteTrace l) = C + (paths+strip) := by
    rw [chamberPlaquetteWord_take_recode B A closed localBond]
    change d 3 (chamberCellSum ((ls.flatten.flatMap f).take t)) = _
    rw [split,chamberCellSum_append,coneWords_sum,map_add,cone_boundary B Cinside]
    exact add_assoc _ _ _

  have pathForm : paths = 0 ∨ ∃ u v : Vertex L, insideWord B (vertexWord u) ∧ insideWord B (vertexWord v) ∧
      paths = cone B (atom (vertexWord u)) + cone B (atom (vertexWord v)) := by
    rcases trail_prefix_boundary ls info.1 inside j with zero | ⟨u,v,hu,hv,ends⟩
    · change d 3 C = 0 at zero
      exact Or.inl (by simp [paths,zero])
    · change d 3 C = _ at ends
      refine Or.inr ⟨u,v,hu,hv,?_⟩
      change cone B (d 3 C) = _
      rw [ends,map_add]
  have stripForm : strip = 0 ∨ ∃ e ∈ A, ∃ t,
      strip = d 3 (chamberCellSum ((chamberConeCells B (bondWord e)).take t)) := by
    rcases active with eq | ⟨b,hb,k,eq⟩
    · exact Or.inl (by simp [strip,eq,chamberCellSum])
    · exact Or.inr ⟨b,(chamberEvenTrailLists_mem (graph L) A closed b).mp hb,k,congrArg (d 3 ∘ chamberCellSum) eq⟩
  refine ⟨paths,strip,pathForm,stripForm,?_⟩
  intro b hb
  obtain ⟨seen,off⟩ := Finset.mem_sdiff.mp hb
  have seenWord : bondWord b ∈ (bondChain L (plaquetteTrace l)).support := by
    rw [bondChain_support]
    exact Finset.mem_image_of_mem _ seen
  rw [combined] at seenWord
  rcases Finset.mem_union.mp (Finsupp.support_add seenWord) with part | part
  · obtain ⟨a,ha,eq⟩ := Finset.mem_image.mp (Csub part)
    exact (off (bondWord_injective eq ▸ ha)).elim
  · exact part

/-- Each prefix has at most eighteen times the maximal box width in
boundary bonds outside the original even set. -/
theorem chamberPlaquetteWord_prefix_outside (B : Axis → Arc L) (A : Finset (Bond L))
    (closed : even (graph L) (edgeBits A)) (localBond : ∀ b ∈ A, insideWord B (bondWord b))
    (R : ℕ) (width : ∀ i, (B i).width ≤ R) (t : ℕ) :
    ((plaquetteTrace ((chamberPlaquetteWord B A closed).take t)).support \ A).card ≤ 18*R := by
  obtain ⟨paths,strip,pathForm,stripForm,outside⟩ := chamberPlaquetteWord_prefix_residual B A closed localBond t
  have pathsSmall : paths.support.card ≤ 6*R := by
    rcases pathForm with eq | ⟨a,b,ha,hb,eq⟩
    · simp [eq]
    · have one (u : Vertex L) (hu : insideWord B (vertexWord u)) :
          (cone B (atom (vertexWord u))).support.card ≤ 3*R := by
        rw [← chamberConeCells_sum]
        exact (chamberCellSum_card_le _).trans (chamberConeCells_length_le B hu R width)
      rw [eq]
      have sum := chamberChain_add_card_le (cone B (atom (vertexWord a))) (cone B (atom (vertexWord b)))
      have al := one a ha
      have bl := one b hb
      omega
  have stripSmall : strip.support.card ≤ 12*R := by
    rcases stripForm with eq | ⟨b,hb,k,eq⟩
    · simp [eq]
    · rw [eq]
      exact (chamberConeCells_edge_prefix_card_le B (localBond b hb) (bondWord_degree b) R k width).trans (by omega)
  have cap := chamberChain_add_card_le paths strip
  have injection := Finset.card_le_card_of_injOn bondWord outside bondWord_injective.injOn
  omega

theorem chamberPlaquetteWord_inside (B : Axis → Arc L) (A : Finset (Bond L))
    (closed : even (graph L) (edgeBits A)) (localBond : ∀ b ∈ A, insideWord B (bondWord b))
    (p : Plaquette L) (used : p ∈ chamberPlaquetteWord B A closed) :
    insideWord B (plaquetteWord p) := by
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp used
  have inside := chamberWords_plaquettes B A closed localBond w hw
  rw [readPlaquette_word inside.2]
  exact inside.1

private theorem length_flatMap_le {X Y : Type*} (l : List X) (f : X → List Y) (k : ℕ)
    (each : ∀ a ∈ l, (f a).length ≤ k) : (l.flatMap f).length ≤ k*l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
    have head := each a List.mem_cons_self
    have tail := ih (fun z hz => each z (List.mem_cons_of_mem _ hz))
    omega

theorem chamberPlaquetteWord_length_le (B : Axis → Arc L) (A : Finset (Bond L))
    (closed : even (graph L) (edgeBits A)) (localBond : ∀ b ∈ A, insideWord B (bondWord b))
    (R : ℕ) (width : ∀ i, (B i).width ≤ R) :
    (chamberPlaquetteWord B A closed).length ≤ 3*R*A.card := by
  rw [chamberPlaquetteWord,List.length_map]
  let ls := chamberEvenTrailLists (graph L) A closed
  have info := chamberEvenTrailLists_spec (graph L) A closed
  have edges : ls.flatten.toFinset = A := by
    ext b
    simpa only [List.mem_toFinset] using chamberEvenTrailLists_mem (graph L) A closed b
  have size : ls.flatten.length = A.card := by
    rw [← edges,List.toFinset_card_of_nodup info.2.1]
  change (ls.flatten.flatMap fun b => chamberConeCells B (bondWord b)).length ≤ _
  rw [← size]
  apply length_flatMap_le
  intro b hb
  exact chamberConeCells_length_le B
    (localBond b ((chamberEvenTrailLists_mem (graph L) A closed b).mp hb)) R width

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreeLocalWords

-- P1 SOURCE PaperA.RelayChamberThreeMassCriterion block
/-
module

public import PaperA.RelayChamberThreePortMass

/-! Characterize positive three-dimensional axial mass by a strict
finite exit cut. The reverse implication uses the two reflected
free cubes that share the selected port face. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.Ising PaperA.Ising.StaticWinding

theorem freeAxialBox_rotate (x : ℝ) (p : Equiv.Perm Axis) (d : Axis) (n k : ℕ) :
    freeAxialBox x (p d) n k=freeAxialBox x d n k := by
  let R := n+k
  let P := permCube R p
  have center : P.vertex (cubeCenter R)=cubeCenter R := rfl
  have point : P.vertex (cubeAxialPoint R d n (Nat.le_add_right _ _))=
      cubeAxialPoint R (p d) n (Nat.le_add_right _ _) := by
    funext j
    apply Fin.ext
    change R+(if p.symm j=d then n else 0)=R+(if j=p d then n else 0)
    have h : p.symm j=d ↔ j=p d :=
      ⟨fun eq => by simpa using congrArg p eq,fun eq => by rw [eq,Equiv.symm_apply_apply]⟩
    simp only [h]
  have read := cubeCorrelation_relabel x P (cubeCenter R) (cubeAxialPoint R d n (Nat.le_add_right _ _))
  rwa [center,point] at read

theorem freeAxialCorrelation_axis_independent (x : ℝ) (d : Axis) (n : ℕ) :
    freeAxialCorrelation x d n=freeAxialCorrelation x 0 n := by
  unfold freeAxialCorrelation
  congr 1
  funext k
  let p := Equiv.swap (0:Axis) d
  have h := freeAxialBox_rotate x p 0 n k
  rwa [show p 0=d by simp [p]] at h

theorem freeAxialCorrelation_le_exp_mass {x : ℝ} (hx : 0<x) (hx₁ : x≤1) (d : Axis) (n : ℕ) :
    freeAxialCorrelation x d n≤Real.exp (-(freeAxialMass x*(n:ℝ))) := by
  by_cases zero : n=0
  · rw [zero,Nat.cast_zero,mul_zero,neg_zero,Real.exp_zero]
    exact freeAxialCorrelation_le_one hx.le hx₁ d 0
  · rw [freeAxialCorrelation_axis_independent x d n]
    let D := freeAxialData hx hx₁ 0
    have slope := axialMass_le_cost D (Nat.pos_of_ne_zero zero)
    have nr : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero zero
    have h := (le_div_iff₀ nr).mp slope
    change freeAxialMass x*(n:ℝ)≤-Real.log (freeAxialCorrelation x 0 n) at h
    change D.g n≤_
    conv_lhs => rw [← Real.exp_log (D.g_pos n)]
    apply Real.exp_le_exp.mpr
    change Real.log (freeAxialCorrelation x 0 n)≤-(freeAxialMass x*(n:ℝ))
    linarith only [h]

theorem cube_port_square_le_freeAxial {x : ℝ} (hx : 0≤x) (hx₁ : x≤1) (R : ℕ)
    (d : Axis) (port : BoxVertex R) :
    (sourceCorrelation (boxGraph R) (fun _ => x) (cubeCenter R) (cubePort d port true))^2≤
      freeAxialCorrelation x d (2*R) := by
  let N := 2*R+R
  let i := cubeAxialShift (r:=R) (R:=N) d 0 (by unfold N; omega)
  let j := cubeAxialShift (r:=R) (R:=N) d (2*R) (by unfold N; omega)
  let u := cubeCenter N
  let v := i.vertex (cubePort d port true)
  let w := cubeAxialPoint N d (2*R) (by unfold N; omega)
  have contact : j.vertex (cubePort d port false)=v := by
    funext k
    apply Fin.ext
    change (cubePort d port false k).val+(N-R+(if k=d then 2*R else 0))=
      (cubePort d port true k).val+(N-R+(if k=d then 0 else 0))
    by_cases active : k=d
    · subst k
      simp [cubePort,N]
    · simp [cubePort,active]
  let F := sourceCorrelation (boxGraph R) (fun _ => x) (cubeCenter R) (cubePort d port true)
  have left : F≤sourceCorrelation (boxGraph N) (fun _ => x) u v := by
    have h := sourceCorrelation_le_embedding i (fun _ => x) (fun _ => ⟨hx,hx₁⟩)
      (cubeCenter R) (cubePort d port true)
    have center : i.vertex (cubeCenter R)=u := (cubeAxialShift_center d 0 _).trans (cubeAxialPoint_zero N d)
    rw [center] at h
    exact h
  have right : F≤sourceCorrelation (boxGraph N) (fun _ => x) v w := by
    have h := sourceCorrelation_le_embedding j (fun _ => x) (fun _ => ⟨hx,hx₁⟩)
      (cubeCenter R) (cubePort d port false)
    have center : j.vertex (cubeCenter R)=w := cubeAxialShift_center d (2*R) _
    rw [center,contact,sourceCorrelation_symm (boxGraph N) (fun _ => x) w v] at h
    have flip := cubePort_correlation_reflection x d port false
    change F=sourceCorrelation (boxGraph R) (fun _ => x) (cubeCenter R) (cubePort d port false) at flip
    change sourceCorrelation (boxGraph R) (fun _ => x) (cubeCenter R) (cubePort d port false)≤_ at h
    rwa [← flip] at h
  have Fn : 0≤F := sourceCorrelation_nonneg _ _ (fun _ => hx) _ _
  rw [pow_two]
  exact ((mul_le_mul left right Fn (sourceCorrelation_nonneg _ _ (fun _ => hx) _ _)).trans
    (sourceCorrelation_ge_mul _ _ (fun _ => ⟨hx,hx₁⟩) u v w)).trans
    (freeAxialBox_le_limit hx hx₁ d (2*R) R)

theorem cubeExitCoefficient_le_mass_profile {x : ℝ} (hx : 0<x) (hx₁ : x≤1) (R : ℕ) :
    cubeExitCoefficient x R≤6*(2*(R:ℝ)+1)^2*Real.exp (-(freeAxialMass x*(R:ℝ))) := by
  let m := freeAxialMass x
  let cap := Real.exp (-(m*(R:ℝ)))
  have F (d : Axis) (port : BoxVertex R) :
      sourceCorrelation (boxGraph R) (fun _ => x) (cubeCenter R) (cubePort d port true)≤cap := by
    let G := sourceCorrelation (boxGraph R) (fun _ => x) (cubeCenter R) (cubePort d port true)
    have upper := (cube_port_square_le_freeAxial hx.le hx₁ R d port).trans
      (freeAxialCorrelation_le_exp_mass hx hx₁ d (2*R))
    have form : Real.exp (-(freeAxialMass x*((2*R:ℕ):ℝ)))=cap^2 := by
      unfold cap m
      rw [← Real.exp_nat_mul]
      push_cast
      congr 1
      ring
    rw [form] at upper
    exact (pow_le_pow_iff_left₀ (sourceCorrelation_nonneg _ _ (fun _ => hx.le) _ _) (Real.exp_pos _).le (by decide : 2≠0)).mp upper
  have all (p : CubeExit R) : sourceCorrelation (boxGraph R) (fun _ => x) (cubeCenter R) p.2.2.val≤cap := by
    have port : cubePort p.1 p.2.2.val p.2.1=p.2.2.val := by
      funext j
      by_cases active : j=p.1
      · subst j
        apply Fin.ext
        simpa [cubePort] using p.2.2.property.symm
      · simp [cubePort,active]
    have right := F p.1 p.2.2.val
    by_cases side : p.2.1=true
    · have atPositive := (congrArg (fun b => cubePort p.1 p.2.2.val b) side).symm.trans port
      rwa [atPositive] at right
    · have off : p.2.1=false := Bool.eq_false_of_not_eq_true side
      have atNegative := (congrArg (fun b => cubePort p.1 p.2.2.val b) off).symm.trans port
      have flip := cubePort_correlation_reflection x p.1 p.2.2.val false
      change sourceCorrelation (boxGraph R) (fun _ => x) (cubeCenter R) (cubePort p.1 p.2.2.val true)=_ at flip
      rwa [flip,atNegative] at right
  unfold cubeExitCoefficient
  calc
    _ ≤ ∑ _p : CubeExit R, cap := Finset.sum_le_sum (fun p _ =>
      (mul_le_of_le_one_left (sourceCorrelation_nonneg _ _ (fun _ => hx.le) _ _) hx₁).trans (all p))
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,cubeExit_card]; push_cast; rfl

theorem exists_strict_cubeExitCoefficient_of_mass_pos {x : ℝ} (hx : 0<x) (hx₁ : x≤1)
    (mass : 0<freeAxialMass x) : ∃ R : ℕ, cubeExitCoefficient x R<1 := by
  let m := freeAxialMass x
  obtain ⟨R,high⟩ := exists_nat_gt (max 1 (324/m^3))
  have rone : 1<(R:ℝ) := (le_max_left _ _).trans_lt high
  have cut : 324/m^3<(R:ℝ) := (le_max_right _ _).trans_lt high
  have delta : 324<m^3*(R:ℝ) := by
    have h := (div_lt_iff₀ (pow_pos mass 3)).mp cut
    linarith only [h]
  have small : 6*(2*(R:ℝ)+1)^2 ≤ 54*(R:ℝ)^2 := by
    have h : (2*(R:ℝ)+1)^2≤(3*(R:ℝ))^2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    nlinarith only [h]
  have exp : (m*(R:ℝ))^3/6≤Real.exp (m*(R:ℝ)) := by
    have h := Real.pow_div_factorial_le_exp (m*(R:ℝ)) (by positivity) 3
    norm_num at h
    exact h
  have threshold : 54*(R:ℝ)^2<(m*(R:ℝ))^3/6 := by
    have scale := mul_lt_mul_of_pos_right delta (show 0<(R:ℝ)^2 by positivity)
    linarith only [scale]
  refine ⟨R,(cubeExitCoefficient_le_mass_profile hx hx₁ R).trans_lt ?_⟩
  rw [Real.exp_neg,← div_eq_mul_inv]
  exact (div_lt_one (Real.exp_pos _)).mpr (small.trans_lt (threshold.trans_le exp))

theorem freeAxialMass_eq_zero_of_no_strict_cut {x : ℝ} (hx : 0<x) (hx₁ : x≤1)
    (critical : ∀ R : ℕ, 1≤cubeExitCoefficient x R) : freeAxialMass x=0 := by
  apply le_antisymm _ (freeAxialMass_nonnegative hx hx₁)
  by_contra! h
  obtain ⟨R,cut⟩ := exists_strict_cubeExitCoefficient_of_mass_pos hx hx₁ h
  exact (not_lt_of_ge (critical R)) cut

theorem freeAxialMass_pos_iff_strict_cut {x : ℝ} (hx : 0<x) (hx₁ : x≤1) :
    0<freeAxialMass x ↔ ∃ R : ℕ, cubeExitCoefficient x R<1 := by
  refine ⟨exists_strict_cubeExitCoefficient_of_mass_pos hx hx₁,?_⟩
  rintro ⟨R,cut⟩
  have h := (cubeExitCoefficient_ge_freeAxialMass hx hx₁ R).trans_lt cut
  have p := Real.exp_lt_one_iff.mp h
  by_contra! absent
  have impossible := mul_nonpos_of_nonpos_of_nonneg absent (show 0≤(R:ℝ)+1 by positivity)
  linarith only [p,impossible]

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreeMassCriterion

-- P1 SOURCE PaperA.RelayChamberThreeNativeReference block
/-
module

public import PaperA.RelayChamberThreeSeam
public import PaperA.RelayChamberThreeWindingLift
public import PaperA.RelayChamberShortWalks

/-! The occupied pinched witness admits an actual directed native
closed walk of integer axial winding one. The closing cut is
traversed forward, and the rest of the walk avoids every seam. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.FK PaperA.Ising PaperA.Ising.StaticWinding
open PaperA.Relay.Tube

variable {L R : ℕ} [NeZero L]

theorem DirectedWalk.append {u v w : Vertex L} {a b : List (DirectedBond L)}
    (p : DirectedWalk L u v a) (q : DirectedWalk L v w b) : DirectedWalk L u w (a++b) := by
  induction p with
  | nil u => exact q
  | cons e _ ih => exact .cons e (ih q)

theorem directedWalk_of_bondWalk {u v : Vertex L} {word : List (Bond L)} (p : BondWalk (graph L) u v word) :
    ∃ directed : List (DirectedBond L), DirectedWalk L u v directed ∧ directed.map Prod.fst = word := by
  induction p with
  | nil u => exact ⟨[],.nil u,rfl⟩
  | @cons u x v e word ends tail ih =>
    obtain ⟨directed,p,labels⟩ := ih
    rcases ends with ⟨start,stop⟩ | ⟨stop,start⟩
    · refine ⟨(e,true)::directed,?_,by rw [List.map_cons,labels]⟩
      change ((graph L).src e) = u at start
      rw [← start]
      refine .cons (e,true) ?_
      change DirectedWalk L ((graph L).dst e) v directed
      rwa [stop]
    · refine ⟨(e,false)::directed,?_,by rw [List.map_cons,labels]⟩
      change ((graph L).dst e) = u at start
      rw [← start]
      refine .cons (e,false) ?_
      change DirectedWalk L ((graph L).src e) v directed
      rwa [stop]

omit [NeZero L] in
private theorem list_cut_sum_zero (i : Axis) (word : List (DirectedBond L))
    (noCut : ∀ b ∈ word, axialCutIncrement i b = 0) : (word.map (axialCutIncrement i)).sum = 0 := by
  induction word with
  | nil => rfl
  | cons b word ih =>
    rw [List.map_cons,List.sum_cons,noCut b List.mem_cons_self,
      ih (fun a ha => noCut a (List.mem_cons_of_mem _ ha)),zero_add]

theorem pinchedWitness3_directed_native_winding (d : Axis) (width : 2*R+1<L) (port : BoxVertex R)
    (hn : 0 < pinchedChamberCount L R) {ω : Finset (PinchedBond3 (L:=L) (R:=R) d)}
    (W : pinchedWitness3 d port ω) :
    ∃ (start : Vertex L) (word : List (DirectedBond L)), DirectedWalk L start start word ∧
      (∀ e ∈ word.map Prod.fst, e ∈ ω.map (pinchedEmbedding3 d width port).edge) ∧
      word.length ≤ ω.card ∧
      ∀ i, (word.map (axialCutIncrement i)).sum = (Pi.single d (1:ℤ) : Axis → ℤ) i := by
  let G := pinchedGraph3 (L:=L) d port
  let f := pinchedEmbedding3 d width port
  let closing := closingCut3 d hn
  let last : DirectedBond L := (f.edge closing,true)
  obtain ⟨walk,p,inErase,short⟩ := chamberReach_short_bondWalk (pinchedWitness3_reach_before_close hn W)
  have readEnds (e : PinchedBond3 (L:=L) (R:=R) d) (u v : PinchedVertex3 (L:=L) (R:=R) d)
      (ends : OrientedEnds G e u v) : OrientedEnds (graph L) (f.edge e) (f.vertex u) (f.vertex v) := by
    rcases ends with ⟨hs,ht⟩ | ⟨hs,ht⟩
    · exact .inl ⟨(f.src_eq e).trans (congrArg f.vertex hs),(f.dst_eq e).trans (congrArg f.vertex ht)⟩
    · exact .inr ⟨(f.src_eq e).trans (congrArg f.vertex hs),(f.dst_eq e).trans (congrArg f.vertex ht)⟩
  obtain ⟨word,q,labels⟩ := directedWalk_of_bondWalk (p.map f.vertex f.edge readEnds)
  have lastWalk : DirectedWalk L (f.vertex (G.src closing)) (f.vertex (G.dst closing)) [last] := by
    have start : directedSource last = f.vertex (G.src closing) := f.src_eq closing
    have stop : directedTarget last = f.vertex (G.dst closing) := f.dst_eq closing
    rw [← start,← stop]
    exact .cons last (.nil _)
  have openLast : closing ∈ ω := W.2 (pinchedLast hn)
  have cutLast (i : Axis) : axialCutIncrement i last = (Pi.single d (1:ℤ) : Axis → ℤ) i := by
    have axis : last.1.1=d := rfl
    have seam : (last.1.2 last.1.1).val+1=L := (pinchedBond3_closes_iff d width port hn closing).mpr rfl
    have lastD : (last.1.2 d).val+1=L := axis ▸ seam
    rw [axialCutIncrement,axis]
    by_cases same : d=i
    · subst i
      simp only [lastD,eq_self,and_self,ite_true,Pi.single_eq_same]
      rfl
    · simp [lastD,same,Ne.symm same]
  have cutBefore (i : Axis) (b : DirectedBond L) (hb : b ∈ word) : axialCutIncrement i b = 0 := by
    have native : b.1 ∈ walk.map f.edge := labels ▸ List.mem_map.mpr ⟨b,hb,rfl⟩
    obtain ⟨e,he,eq⟩ := List.mem_map.mp native
    have off : e ≠ closing := (Finset.mem_erase.mp (inErase e he)).1
    have nonwrap := fun wrap => off ((pinchedBond3_closes_iff d width port hn e).mp wrap)
    have no : ¬ (b.1.2 b.1.1).val+1=L := by
      rw [← eq]
      exact nonwrap
    simp [axialCutIncrement,no]
  have len : word.length = walk.length := by simpa only [List.length_map] using congrArg List.length labels
  refine ⟨_,word++[last],q.append lastWalk,?_,?_,?_⟩
  · intro e he
    rw [List.map_append,labels] at he
    rcases List.mem_append.mp he with used | used
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp used
      exact Finset.mem_map.mpr ⟨b,Finset.mem_of_mem_erase (inErase b hb),rfl⟩
    · have eq : e = f.edge closing := by simpa [last] using used
      exact Finset.mem_map.mpr ⟨closing,openLast,eq.symm⟩
  · rw [List.length_append,List.length_singleton,len,← Finset.card_erase_add_one openLast]
    exact Nat.add_le_add_right short 1
  · intro i
    rw [List.map_append,List.sum_append,list_cut_sum_zero i word (cutBefore i)]
    simp only [zero_add,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    exact cutLast i

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreeNativeReference

-- P1 SOURCE PaperA.RelayChamberThreePaths block
/-
module

public import PaperA.RelayChamberThreeSigned
public import PaperA.RelayChamberThreeLocalWords

/-! Native three-dimensional plaquette scans. The endpoint syndrome
is the boundary trace of the word, and a closed scan acquires the
character of its actual summed membrane. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.Ising PaperA.Relay.Tube

variable {L : ℕ} [NeZero L]

def runPlaquettes : Syndrome L → List (Plaquette L) → Syndrome L
  | s, [] => s
  | s, p :: rest => runPlaquettes (jump s p) rest

theorem runPlaquettes_val (s : Syndrome L) (word : List (Plaquette L)) :
    (runPlaquettes s word).val = s.val+plaquetteTrace word := by
  induction word generalizing s with
  | nil => simp [runPlaquettes,plaquetteTrace]
  | cons p rest ih =>
    rw [runPlaquettes,ih]
    change s.val+plaquetteBoundary p+plaquetteTrace rest = s.val+(plaquetteBoundary p+plaquetteTrace rest)
    rw [add_assoc]

def plaquetteWordChain (word : List (Plaquette L)) : Chain (Word L 3) :=
  chamberCellSum (word.map plaquetteWord)

theorem plaquetteWordChain_grade (word : List (Plaquette L)) : plaquetteWordChain word ∈ grade 2 := by
  intro z hz
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp (chamberCellSum_mem_list hz)
  exact plaquetteWord_degree p

theorem plaquetteWordChain_boundary (word : List (Plaquette L)) :
    d 3 (plaquetteWordChain word) = bondChain L (plaquetteTrace word) :=
  (plaquetteTrace_recode word).symm

/-- The surface of a scan, closed by the endpoint fillings. -/
def scanSurface (base : FillingSection L) (s : Syndrome L) (word : List (Plaquette L)) : twoCycles L := by
  let c := (base s).val.val+plaquetteWordChain word+(base (runPlaquettes s word)).val.val
  refine ⟨c,⟨Submodule.add_mem _ (Submodule.add_mem _ (base s).val.property (plaquetteWordChain_grade word))
    (base (runPlaquettes s word)).val.property,?_⟩⟩
  change d 3 c = 0
  unfold c
  rw [map_add,map_add,(base s).property,(base (runPlaquettes s word)).property,
    plaquetteWordChain_boundary,runPlaquettes_val,← map_add,ZModModule.add_self]

theorem scanSurface_nil (base : FillingSection L) (s : Syndrome L) : scanSurface base s [] = 0 := by
  apply Subtype.ext
  change (base s).val.val+0+(base s).val.val = 0
  rw [add_zero,ZModModule.add_self]

theorem scanSurface_cons (base : FillingSection L) (s : Syndrome L) (p : Plaquette L)
    (word : List (Plaquette L)) :
    scanSurface base s (p::word) = transitionCycle base s p + scanSurface base (jump s p) word := by
  apply Subtype.ext
  let a := (base s).val.val
  let b := (base (jump s p)).val.val
  let c := (base (runPlaquettes (jump s p) word)).val.val
  let P := atom (plaquetteWord p)
  let W := plaquetteWordChain word
  change a+(P+W)+c = (a+P+b)+(b+W+c)
  calc
    _ = (a+(P+W)+c)+(b+b) := by rw [ZModModule.add_self,add_zero]
    _ = _ := by abel

theorem scanSurface_closed_val (base : FillingSection L) (s : Syndrome L) (word : List (Plaquette L))
    (closed : runPlaquettes s word = s) : (scanSurface base s word).val = plaquetteWordChain word := by
  change (base s).val.val+plaquetteWordChain word+(base (runPlaquettes s word)).val.val = _
  rw [closed,add_comm (base s).val.val (plaquetteWordChain word),add_assoc,ZModModule.add_self,add_zero]

def scanSign (base : FillingSection L) (χ : SecondHomology L →ₗ[Bit] Bit) :
    Syndrome L → List (Plaquette L) → ℝ
  | _, [] => 1
  | s, p :: word => transitionSign base χ s p * scanSign base χ (jump s p) word

theorem scanSign_eq_character (base : FillingSection L) (χ : SecondHomology L →ₗ[Bit] Bit)
    (s : Syndrome L) (word : List (Plaquette L)) :
    scanSign base χ s word = spinSign (χ ((twoBoundaries L).mkQ (scanSurface base s word))) := by
  induction word generalizing s with
  | nil => simp [scanSign,scanSurface_nil]
  | cons p word ih =>
    rw [scanSign,ih,scanSurface_cons,map_add,map_add,spinSign_add]
    rfl

/-- A closed word realizes the sign of its physical two-cycle. -/
theorem scanSign_closed_eq_character (base : FillingSection L) (χ : SecondHomology L →ₗ[Bit] Bit)
    (s : Syndrome L) (word : List (Plaquette L)) (closed : runPlaquettes s word = s) :
    let z : twoCycles L := ⟨plaquetteWordChain word,plaquetteWordChain_grade word,by
      have trace := runPlaquettes_val s word
      rw [closed] at trace
      have zero : plaquetteTrace word = 0 := add_left_cancel (trace.symm.trans (add_zero _).symm)
      change d 3 (plaquetteWordChain word) = 0
      rw [plaquetteWordChain_boundary,zero,map_zero]⟩
    scanSign base χ s word = spinSign (χ ((twoBoundaries L).mkQ z)) := by
  intro z
  rw [scanSign_eq_character]
  have equal : scanSurface base s word = z := Subtype.ext (scanSurface_closed_val base s word closed)
  rw [equal]

theorem plaquetteBoundary_support_le_four (p : Plaquette L) :
    (plaquetteBoundary p).support.card ≤ 4 := by
  let i := firstTangent p.1
  let j := secondTangent p.1
  let a : Chain (Bond L) := atom (i,p.2)
  let b : Chain (Bond L) := atom (i,shift p.2 j)
  let c : Chain (Bond L) := atom (j,p.2)
  let e : Chain (Bond L) := atom (j,shift p.2 i)
  have size (b : Bond L) : (atom b).support.card = 1 := by simp [atom]
  have al : a.support.card = 1 := size _
  have bl : b.support.card = 1 := size _
  have cl : c.support.card = 1 := size _
  have el : e.support.card = 1 := size _
  have ab := chamberChain_add_card_le a b
  have abc := chamberChain_add_card_le (a+b) c
  have abce := chamberChain_add_card_le (a+b+c) e
  change (a+b+c+e).support.card ≤ 4
  omega

theorem heatBathRate_ge_referenceFloor {w γ : ℝ} (hw : 0 ≤ w) (hγ : 0 ≤ γ)
    (s : Syndrome L) (p : Plaquette L) :
    γ/(1+Real.exp (4*w)) ≤ heatBathRate w γ s p := by
  have count : (jump s p).val.support.card ≤ s.val.support.card+4 :=
    (chamberChain_add_card_le s.val (plaquetteBoundary p)).trans
      (Nat.add_le_add_left (plaquetteBoundary_support_le_four p) _)
  have countR : ((jump s p).val.support.card : ℝ) ≤ (s.val.support.card : ℝ)+4 := by
    exact_mod_cast count
  have energy : penaltyEnergy w (jump s p) - penaltyEnergy w s ≤ 4*w := by
    have mul := mul_le_mul_of_nonneg_left countR hw
    unfold penaltyEnergy
    linarith only [mul]
  unfold heatBathRate
  apply div_le_div_of_nonneg_left hγ (by positivity)
  exact add_le_add le_rfl (Real.exp_le_exp.mpr energy)

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreePaths

-- P1 SOURCE PaperA.RelayChamberThreePhysicalGap block
/-
module

public import PaperA.RelayChamberThreePinchedGap
public import PaperA.RelayChamberThreeWitnessCost
public import PaperA.RelayChamberOpenVarianceWindowScale
public import PaperA.RelayCriticalChamberScale
public import PaperA.RelayChamberThreePortMass
public import PaperA.RelayChamberThreeInfraredRows

section RelayChamberThreePinchedWidth

/-! Scale the actual finite three-dimensional signed gap to the O.1 width
bound, given a common center-to-port lower bound on the two cube faces. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.Ising PaperA.Relay PaperA.Relay.Tube

namespace PinchedStationRing3

theorem chamberBridgeCost_sum_le {L R : ℕ} (hL : 0<L) {w W : ℝ} (hw : 0≤w) (hW : w≤W)
    (wide : R≤L) :
    chamberVarianceCost L R w+bridgeEnergyCost L R w≤
      37746*(L:ℝ)^61*Real.exp ((14475+3330*W)*(R:ℝ)) := by
  have one : (1:ℝ)≤L := by exact_mod_cast hL
  have rn : (0:ℝ)≤R := Nat.cast_nonneg _
  have rw : (R:ℝ)≤L := by exact_mod_cast wide
  have Wn := hw.trans hW
  have chamber : chamberVarianceCost L R w≤1296*(L:ℝ)^61*Real.exp ((14475+3330*W)*(R:ℝ)) := by
    have vol : ((36*R*L^3 : ℕ):ℝ)^2≤1296*(L:ℝ)^61 := by
      push_cast
      calc
        _ ≤ (36*(L:ℝ)*(L:ℝ)^3)^2 :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left rw (by norm_num)) (by positivity)) 2
        _ = 1296*(L:ℝ)^8 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one (by decide)) (by norm_num)
    have exponent : 144*w*(R:ℝ) ≤ (14475+3330*W)*(R:ℝ) := by
      apply mul_le_mul_of_nonneg_right _ rn
      linarith
    exact mul_le_mul vol (Real.exp_le_exp.mpr exponent) (Real.exp_pos _).le (by positivity)
  have bridge : bridgeEnergyCost L R w≤36450*(L:ℝ)^61*Real.exp ((14475+3330*W)*(R:ℝ)) := by
    have two : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
    have power : (2:ℝ)^(14475*R)≤Real.exp (14475*(R:ℝ)) := by
      have expn := pow_le_pow_left₀ (show (0:ℝ)≤2 by norm_num) two (14475*R)
      rw [← Real.exp_nat_mul] at expn
      push_cast at expn
      simpa only [mul_one] using expn
    unfold bridgeEnergyCost
    rw [mul_assoc (36450*(L:ℝ)^61)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h := mul_le_mul_of_nonneg_right power (Real.exp_pos (3330*(R:ℝ)*w)).le
    rw [← Real.exp_add] at h
    apply h.trans (Real.exp_le_exp.mpr _)
    have hmul := mul_le_mul_of_nonneg_left hW (show 0≤3330*(R:ℝ) by positivity)
    linarith only [hmul]
  calc
    _ ≤ _ := add_le_add chamber bridge
    _ = _ := by ring

/-- All polynomial, rate and witness costs remain explicit. -/
theorem ringGapCost_le_exp {L R M : ℕ} (hL : 0<L) (hR : 0<R) (wide : R≤L) (count : M≤L)
    {w W g pStar H : ℝ} (hw : 0≤w) (hW : w≤W) (hg : 0<g) (positive : 0<pStar)
    (witnessLog : Real.log (2/pStar)≤H) :
    ringGapCost L R M w g pStar≤
      Real.exp ((14493+3330*W)*(R:ℝ)+63*Real.log (L:ℝ)+6*H)/g := by
  have lpos : (0:ℝ)<L := by exact_mod_cast hL
  have lone : (1:ℝ)≤L := by exact_mod_cast hL
  have rone : (1:ℝ)≤R := by exact_mod_cast hR
  have cm : (M:ℝ)≤L := by exact_mod_cast count
  have stations : 1+3*(M:ℝ)^2≤4*(L:ℝ)^2 := by
    linarith [pow_le_pow_left₀ (Nat.cast_nonneg M) cm 2,
      pow_le_pow_left₀ (show (0:ℝ)≤1 by norm_num) lone 2]
  have witness : (2/pStar)^6≤Real.exp (6*H) := by
    rw [← Real.exp_log (div_pos (by norm_num) positive),← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by norm_num; linarith)
  have volume : (L:ℝ)^63 = Real.exp (63*Real.log L) := by
    conv_lhs => rw [← Real.exp_log lpos,← Real.exp_nat_mul]
    norm_num
  have prefactor : (150984:ℝ) ≤ Real.exp (18*(R:ℝ)) := by
    have two : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
    calc
      _ ≤ (2:ℝ)^18 := by norm_num
      _ ≤ Real.exp 1^18 := pow_le_pow_left₀ (by norm_num) two 18
      _ = Real.exp 18 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  let A := (14475+3330*W)*(R:ℝ)
  let B := 2/pStar
  have boxBridge := chamberBridgeCost_sum_le hL hw hW wide
  have weightNonnegative : 0≤chamberVarianceCost L R w+bridgeEnergyCost L R w := by
    unfold chamberVarianceCost bridgeEnergyCost
    positivity
  calc
    _ = ((1+3*(M:ℝ)^2)*B^6*(chamberVarianceCost L R w+bridgeEnergyCost L R w))/g := by
      unfold ringGapCost B
      ring
    _ ≤ (4*(L:ℝ)^2*Real.exp (6*H)*(37746*(L:ℝ)^61*Real.exp A))/g := by
      apply div_le_div_of_nonneg_right _ hg.le
      exact mul_le_mul (mul_le_mul stations witness (by unfold B; positivity) (by positivity))
        boxBridge weightNonnegative (by positivity)
    _ = (150984*(L:ℝ)^63*(Real.exp (6*H)*Real.exp A))/g := by ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hg.le
      calc
        _ ≤ Real.exp (18*(R:ℝ))*(L:ℝ)^63*(Real.exp (6*H)*Real.exp A) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right prefactor (by positivity)) (by positivity)
        _ = _ := by
          rw [volume,← Real.exp_add,← Real.exp_add,← Real.exp_add]
          congr 1
          unfold A
          ring

end PinchedStationRing3

def pinchedWidthCost (L R : ℕ) (mass : ℝ) : ℝ :=
  (R:ℝ)+((L:ℝ)/R)*Real.log ((R:ℝ)+1)+Real.log (L:ℝ)+mass*(L:ℝ)

def pinchedWidthConstant (W D : ℝ) : ℝ := 14500+3330*W+6*(1+D+2*W)

/-- Finite three-dimensional O.1 width estimate for every nonzero character.
The input is a finite cube port on the detected sheet's axial direction. -/
theorem signed_gap_of_cubeArmFloor {L R : ℕ} [NeZero L] (hR : 0<R) (room : 10*R+2<L)
    {w W g mass q D : ℝ} (hw : 0<w) (hW : w≤W) (hg : 0<g) (hm : 0≤mass)
    (hq : 0<q) (hD : 0≤D)
    (armLog : -Real.log q ≤ D*Real.log ((R:ℝ)+1)+mass*((R:ℝ)+1))
    (ports : ∀ d : Axis, ∃ port : BoxVertex R, ∀ side : Bool,
      q ≤ sourceCorrelation (boxGraph R) (fun _ => Real.exp (-w)) (cubeCenter R) (cubePort d port side))
    (base : FillingSection L) (χ : SecondHomology L →ₗ[Bit] Bit) (nonzero : χ≠0)
    (rate : Syndrome L → Plaquette L → ℝ) (floor : ∀ s a, g≤rate s a)
    (balance : ∀ s a, syndromeMass w (jump s a)*rate (jump s a) a = syndromeMass w s*rate s a)
    (f : Syndrome L → ℝ) :
    (g*Real.exp (-(pinchedWidthConstant W D*pinchedWidthCost L R mass)))*
      (∑ s, syndromeMass w s*(f s)^2) ≤
      (signedSystem base χ w rate (fun s a => hg.le.trans (floor s a)) balance).energy f := by
  obtain ⟨normal,detect⟩ := exists_negative_coordinateSheet χ nonzero
  obtain ⟨port,arms⟩ := ports (firstTangent normal)
  let T := PinchedStationRing3.balanced normal port room hR
  let pStar := cubeArmWitnessFloor3 L R w q
  let H := (1+D+2*W)*((R:ℝ)+((L:ℝ)/R)*Real.log ((R:ℝ)+1))+2*mass*(L:ℝ)
  let Z := pinchedWidthConstant W D*pinchedWidthCost L R mass
  let S := signedSystem base χ w rate (fun s a => hg.le.trans (floor s a)) balance
  have positive : 0<pStar := cubeArmWitnessFloor3_pos L R w hq
  have free : pStar≤graphEvent (pinchedGraph3 (L:=L) T.axial T.port) (parameter (fun _ => w))
      (pinchedWitness3 T.axial T.port) := (T.bridge T.first).free_witness_ge_of_cubeArms hw hq arms
  have actual := T.norm_le_ringGapCost hw hg positive free base χ detect rate floor balance f
  have hL : 0<L := by omega
  have bound := PinchedStationRing3.ringGapCost_le_exp hL hR (show R≤L by omega)
    (Nat.div_le_self L (4*R+1)) hw.le hW hg positive (cubeArmWitness_log_cost hR hw.le hW hq hD hm armLog)
  change PinchedStationRing3.ringGapCost L R (L/(4*R+1)) w g pStar ≤
    Real.exp ((14493+3330*W)*(R:ℝ)+63*Real.log (L:ℝ)+6*H)/g at bound
  have coarse : (14493+3330*W)*(R:ℝ)+63*Real.log (L:ℝ)+6*H≤Z := by
    let a := ((L:ℝ)/R)*Real.log ((R:ℝ)+1)
    let b := Real.log (L:ℝ)
    let m := mass*(L:ℝ)
    have Wn : 0≤W := hw.le.trans hW
    have an : 0≤a := mul_nonneg (by positivity)
      (Real.log_nonneg (by have := Nat.cast_nonneg (α:=ℝ) R; linarith))
    have bn : 0≤b := Real.log_nonneg (by exact_mod_cast hL)
    have mn : 0≤m := mul_nonneg hm (Nat.cast_nonneg L)
    let C := pinchedWidthConstant W D
    have ca : 6*(1+D+2*W)≤C := by unfold C pinchedWidthConstant; linarith
    have cb : 63≤C := by unfold C pinchedWidthConstant; linarith
    have cm : 12≤C := by linarith
    have cr : 14493+3330*W+6*(1+D+2*W)≤C := by unfold C pinchedWidthConstant; linarith
    change (14493+3330*W)*(R:ℝ)+63*b+6*((1+D+2*W)*((R:ℝ)+a)+2*mass*(L:ℝ)) ≤ C*((R:ℝ)+a+b+m)
    have mscale : 2*mass*(L:ℝ)=2*m := by unfold m; ring
    rw [mscale]
    linarith only [mul_le_mul_of_nonneg_right ca an, mul_le_mul_of_nonneg_right cb bn,
      mul_le_mul_of_nonneg_right cm mn, mul_le_mul_of_nonneg_right cr (Nat.cast_nonneg (α:=ℝ) R)]
  have scale := bound.trans (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr coarse) hg.le)
  have norm := actual.trans (mul_le_mul_of_nonneg_right scale (S.energy_nonneg f))
  calc
    _ ≤ (g*Real.exp (-Z))*((Real.exp Z/g)*S.energy f) :=
      mul_le_mul_of_nonneg_left norm (by positivity)
    _ = _ := by
      have cancel : (g*Real.exp (-Z))*(Real.exp Z/g)=1 := by
        rw [Real.exp_neg]
        field_simp [hg.ne', (Real.exp_pos Z).ne']
      rw [← mul_assoc,cancel,one_mul]

end
end PaperA.Relay.ThreeTorus

end
end RelayChamberThreePinchedWidth

section RelayChamberThreeCriticalWindow

/-! Three-dimensional O.1 in the temperature window. The finite critical
row bounds and a critical center-to-port lower bound are explicit. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.Ising PaperA.Relay PaperA.Relay.Tube PaperA.Ising.Xi

def criticalPortCostConstant (D B c : ℝ) : ℝ := 2*D+2*(81*(1+12*B)/4)*c^2

private theorem log_radius_add_one_ge_half {R : ℕ} (hR : 0<R) :
    (1/2 : ℝ)≤Real.log ((R:ℝ)+1) := by
  have one : (1:ℝ)≤R := by exact_mod_cast hR
  have h := Real.log_le_sub_one_of_pos (show (0:ℝ)<(2:ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at h
  norm_num at h
  exact h.trans (Real.log_le_log (by norm_num) (by linarith))

/-- The same finite critical ports work on either side of the window. -/
theorem critical_cubeArms_of_centerRows {R : ℕ} (hR : 0<R)
    {h t A B D c : ℝ} (hA : 0<A) (hB : 0≤B) (hD : 0≤D) (hc : 0≤c)
    (small : 48*A*c≤1) (window : (h-t)*(R:ℝ)^2≤c)
    (rows : ∀ s : BoxVertex R, ∑ z : BoxVertex R, graphNaturalCorrelation (boxGraph R) h s z≤A*(R:ℝ)^2)
    (squares : ∀ s : BoxVertex R, ∑ z : BoxVertex R, graphNaturalCorrelation (boxGraph R) h s z^2≤B*(R:ℝ))
    (ports : ∀ d : Axis, ∃ port : BoxVertex R, ∀ side : Bool,
      Real.exp (-(D*Real.log ((R:ℝ)+1)))≤
        graphNaturalCorrelation (boxGraph R) h (cubeCenter R) (cubePort d port side)) :
    ∃ q : ℝ, 0<q ∧ -Real.log q≤criticalPortCostConstant D B c*Real.log ((R:ℝ)+1) ∧
      ∀ d : Axis, ∃ port : BoxVertex R, ∀ side : Bool,
        q≤graphNaturalCorrelation (boxGraph R) t (cubeCenter R) (cubePort d port side) := by
  let ℓ := Real.log ((R:ℝ)+1)
  let q₀ := Real.exp (-(D*ℓ))
  let J := 81*(1+12*B)/4
  let q := q₀^2*Real.exp (-(J*c^2))
  have Jn : 0≤J := by unfold J; positivity
  have nlog : 0≤ℓ := (by norm_num : (0:ℝ)≤1/2).trans (log_radius_add_one_ge_half hR)
  have q₀pos : 0<q₀ := Real.exp_pos _
  have qpos : 0<q := mul_pos (pow_pos q₀pos _) (Real.exp_pos _)
  have logq : -Real.log q≤criticalPortCostConstant D B c*ℓ := by
    unfold q q₀ criticalPortCostConstant
    rw [Real.log_mul (pow_pos q₀pos _).ne' (Real.exp_pos _).ne',Real.log_pow,Real.log_exp,Real.log_exp]
    have h := mul_le_mul_of_nonneg_left (log_radius_add_one_ge_half hR)
      (show 0≤2*J*c^2 by positivity)
    change (2*J*c^2)*(1/2)≤(2*J*c^2)*ℓ at h
    change -(2*(-(D*ℓ))+ -(J*c^2)) ≤ (2*D+2*J*c^2)*ℓ
    linarith only [h]
  refine ⟨q,qpos,logq,?_⟩
  intro d
  obtain ⟨port,arms⟩ := ports d
  refine ⟨port,?_⟩
  intro side
  by_cases warm : h≤t
  · have mono := graphNaturalCorrelation_mono (boxGraph R) (cubeCenter R) (cubePort d port side) warm
    have q₀cap : q₀≤1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hD nlog))
    have cap : q≤q₀ := by
      calc
        q ≤ q₀^2*1 := mul_le_mul_of_nonneg_left
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg Jn (sq_nonneg c)))) (sq_nonneg _)
        _ ≤ q₀ := by rw [mul_one,pow_two]; exact mul_le_of_le_one_right q₀pos.le q₀cap
    exact cap.trans ((arms side).trans mono)
  · let event (ω : Finset (BoxBond R)) := Reach (boxGraph R) ω (cubeCenter R) (cubePort d port side)
    have corr (x : ℝ) : graphNaturalCorrelation (boxGraph R) x (cubeCenter R) (cubePort d port side)=
        graphEvent (boxGraph R) (fun _ => naturalBondParameter x) event := by
      unfold graphNaturalCorrelation
      rw [sourceCorrelation_eq_fk_connected _ _ (fun _ => ⟨(naturalActivity_pos x).le,(naturalActivity_lt_one x).le⟩),
        bondFromActivity_natural]
    have center := arms side
    rw [corr h] at center
    rw [corr t]
    have cold := boxEvent_cold_transfer_of_centerRows R hR (sub_nonneg.mpr (le_of_not_ge warm))
      hA hB small window rows squares event q₀pos.le center
    rwa [show h-(h-t)=t by ring] at cold

theorem signed_gap_of_natural_criticalWindow {L R : ℕ} [NeZero L] (hR : 0<R) (room : 10*R+2<L)
    {h t W A B D c g : ℝ} (hA : 0<A) (hB : 0≤B) (hD : 0≤D) (hc : 0≤c)
    (small : 48*A*c≤1) (window : (h-t)*(R:ℝ)^2≤c)
    (rows : ∀ s : BoxVertex R, ∑ z : BoxVertex R, graphNaturalCorrelation (boxGraph R) h s z≤A*(R:ℝ)^2)
    (squares : ∀ s : BoxVertex R, ∑ z : BoxVertex R, graphNaturalCorrelation (boxGraph R) h s z^2≤B*(R:ℝ))
    (ports : ∀ d : Axis, ∃ port : BoxVertex R, ∀ side : Bool,
      Real.exp (-(D*Real.log ((R:ℝ)+1)))≤
        graphNaturalCorrelation (boxGraph R) h (cubeCenter R) (cubePort d port side))
    {w : ℝ} (hw : 0<w) (hW : w≤W) (activity : Real.exp (-w)=naturalActivity t) (hg : 0<g)
    (base : FillingSection L) (χ : SecondHomology L →ₗ[Bit] Bit) (nonzero : χ≠0)
    (rate : Syndrome L → Plaquette L → ℝ) (floor : ∀ s a, g≤rate s a)
    (balance : ∀ s a, syndromeMass w (jump s a)*rate (jump s a) a = syndromeMass w s*rate s a)
    (f : Syndrome L → ℝ) :
    (g*Real.exp (-(pinchedWidthConstant W (criticalPortCostConstant D B c)*criticalChamberCost L R)))*
      (∑ s, syndromeMass w s*(f s)^2) ≤
      (signedSystem base χ w rate (fun s a => hg.le.trans (floor s a)) balance).energy f := by
  obtain ⟨q,qPos,qLog,arms⟩ := critical_cubeArms_of_centerRows hR hA hB hD hc small window rows squares ports
  have Dn : 0≤criticalPortCostConstant D B c := by unfold criticalPortCostConstant; positivity
  have direct := signed_gap_of_cubeArmFloor hR room hw hW hg (le_refl 0) qPos Dn
    (by simpa only [zero_mul,add_zero] using qLog)
    (by simpa only [activity,graphNaturalCorrelation] using arms)
    base χ nonzero rate floor balance f
  simpa only [pinchedWidthCost,criticalChamberCost,zero_mul,add_zero] using direct

end
end PaperA.Relay.ThreeTorus

end
end RelayChamberThreeCriticalWindow

section RelayChamberThreePhysicalGap

/-! The native three-dimensional Appendix O.1 width estimate, and its
physical critical window with the critical Ising inputs exposed. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical BigOperators Topology
open Filter PaperA.Cubical PaperA.FK PaperA.Ising PaperA.Ising.Xi PaperA.Relay PaperA.Relay.Tube

variable {L R : ℕ} [NeZero L]

theorem signed_gap_with_freeAxialMass (hR : 0<R) (room : 10*R+2<L)
    {w W g : ℝ} (hw : 0<w) (hW : w≤W) (hg : 0<g)
    (base : FillingSection L) (χ : SecondHomology L →ₗ[Bit] Bit) (nonzero : χ≠0)
    (rate : Syndrome L → Plaquette L → ℝ) (floor : ∀ s a, g≤rate s a)
    (balance : ∀ s a, syndromeMass w (jump s a)*rate (jump s a) a = syndromeMass w s*rate s a)
    (f : Syndrome L → ℝ) :
    let mass := freeAxialMass (Real.exp (-w))
    (g*Real.exp (-(pinchedWidthConstant W 7*pinchedWidthCost L R mass)))*
      (∑ s, syndromeMass w s*(f s)^2) ≤
      (signedSystem base χ w rate (fun s a => hg.le.trans (floor s a)) balance).energy f := by
  intro mass
  have xPos : 0<Real.exp (-w) := Real.exp_pos _
  have xCap : Real.exp (-w)≤1 := Real.exp_le_one_iff.mpr (by linarith)
  let q := Real.exp (-(7*Real.log ((R:ℝ)+1)+mass*((R:ℝ)+1)))
  have qLog : -Real.log q≤7*Real.log ((R:ℝ)+1)+mass*((R:ℝ)+1) := by
    unfold q
    rw [Real.log_exp,neg_neg]
  exact signed_gap_of_cubeArmFloor hR room hw hW hg (freeAxialMass_nonnegative xPos xCap)
    (Real.exp_pos _) (by norm_num) qLog (cubePorts_of_freeAxialMass hR xPos xCap)
    base χ nonzero rate floor balance f

theorem chamberPhysicalWindowFactor_nonneg {K₀ : ℝ} (h₀ : 0<K₀) :
    0≤chamberPhysicalWindowFactor K₀ := by
  have den : 0<Real.exp (2*K₀)-1 := sub_pos.mpr
    (by simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr (show 0<2*K₀ by linarith))
  unfold chamberPhysicalWindowFactor
  positivity

theorem natural_window_of_physical {R : ℕ} {K₀ Kc K c : ℝ}
    (h₀ : 0<K₀) (low : K₀≤K) (lowCritical : K₀≤Kc) (hc : 0≤c)
    (window : max (Kc-K) 0*(R:ℝ)^2≤c) :
    (isingNaturalParameter Kc-isingNaturalParameter K)*(R:ℝ)^2≤chamberPhysicalWindowFactor K₀*c := by
  have factor := chamberPhysicalWindowFactor_nonneg h₀
  by_cases cold : K≤Kc
  · have delta := (isingNaturalParameter_delta h₀ low cold).2
    have cap : (Kc-K)*(R:ℝ)^2≤c :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)).trans window
    calc
      _ ≤ (chamberPhysicalWindowFactor K₀*(Kc-K))*(R:ℝ)^2 :=
        mul_le_mul_of_nonneg_right delta (sq_nonneg _)
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left cap factor
  · have hot := le_of_lt (lt_of_not_ge cold)
    have delta := (isingNaturalParameter_delta h₀ lowCritical hot).1
    exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)).trans (mul_nonneg factor hc)

def physicalCriticalGapConstant (W K₀ I c : ℝ) : ℝ :=
  pinchedWidthConstant W (criticalPortCostConstant 7 (78*I^2) (chamberPhysicalWindowFactor K₀*c))

theorem signed_gap_critical_physical_of_infrared (hR : 0<R) (room : 10*R+2<L)
    {K₀ Kc K I c W g : ℝ} (h₀ : 0<K₀) (low : K₀≤K) (lowCritical : K₀≤Kc)
    (hI : 0≤I) (hc : 0≤c)
    (small : 48*(1+234*I)*(chamberPhysicalWindowFactor K₀*c)≤1)
    (window : max (Kc-K) 0*(R:ℝ)^2≤c)
    (criticalMassZero : freeAxialMass (Real.tanh Kc)=0)
    (infrared : CriticalCubeInfrared (isingNaturalParameter Kc) I)
    (hW : nativeXiPaperPenalty K≤W) (hg : 0<g)
    (base : FillingSection L) (χ : SecondHomology L →ₗ[Bit] Bit) (nonzero : χ≠0)
    (rate : Syndrome L → Plaquette L → ℝ) (floor : ∀ s a, g≤rate s a)
    (balance : ∀ s a, syndromeMass (nativeXiPaperPenalty K) (jump s a)*rate (jump s a) a =
      syndromeMass (nativeXiPaperPenalty K) s*rate s a)
    (f : Syndrome L → ℝ) :
    let w := nativeXiPaperPenalty K
    (g*Real.exp (-(physicalCriticalGapConstant W K₀ I c*criticalChamberCost L R)))*
      (∑ s, syndromeMass w s*(f s)^2) ≤
      (signedSystem base χ w rate (fun s a => hg.le.trans (floor s a)) balance).energy f := by
  intro w
  have Kpos := h₀.trans_le low
  have Kcpos := h₀.trans_le lowCritical
  have xPos : 0<Real.tanh Kc := native_xi_positive_tanh Kcpos
  have ports := cubePorts_of_freeAxialMass hR xPos (Real.tanh_lt_one Kc).le
  simp only [criticalMassZero,zero_mul,add_zero] at ports
  have translatedPorts : ∀ d : Axis, ∃ port : BoxVertex R, ∀ b : Bool,
      Real.exp (-(7*Real.log ((R:ℝ)+1)))≤
        graphNaturalCorrelation (boxGraph R) (isingNaturalParameter Kc) (cubeCenter R) (cubePort d port b) := by
    simpa only [graphNaturalCorrelation,naturalActivity_isingNaturalParameter Kcpos] using ports
  have act : Real.exp (-w)=naturalActivity (isingNaturalParameter K) := by
    rw [nativeXiPaperPenalty_activity Kpos,naturalActivity_isingNaturalParameter Kpos]
  have rows := criticalCube_rows_of_infrared hI infrared R hR
  exact signed_gap_of_natural_criticalWindow hR room (by positivity) (by positivity) (by norm_num)
    (mul_nonneg (chamberPhysicalWindowFactor_nonneg h₀) hc) small
    (natural_window_of_physical h₀ low lowCritical hc window)
    (fun s => (rows s).1) (fun s => (rows s).2) translatedPorts (nativeXiPaperPenalty_pos Kpos) hW act hg
    base χ nonzero rate floor balance f

theorem signed_gap_critical_penaltyWindow_at_radius {K₀ Kc K I c W g : ℝ}
    (h₀ : 0<K₀) (low : K₀≤K) (lowCritical : K₀≤Kc) (hI : 0≤I) (hc : 0≤c)
    (large : 4≤L) (logLarge : 1≤Real.log (L:ℝ)) (room : 10*criticalChamberRadius L+2<L)
    (small : 48*(1+234*I)*(chamberPhysicalWindowFactor K₀*(c/(1-Real.tanh Kc)))≤1)
    (window : (nativeXiPaperPenalty K-nativeXiPaperPenalty Kc)*((L:ℝ)*Real.log L)≤c)
    (criticalMassZero : freeAxialMass (Real.tanh Kc)=0)
    (infrared : CriticalCubeInfrared (isingNaturalParameter Kc) I)
    (hW : nativeXiPaperPenalty K≤W) (hg : 0<g)
    (base : FillingSection L) (χ : SecondHomology L →ₗ[Bit] Bit) (nonzero : χ≠0)
    (rate : Syndrome L → Plaquette L → ℝ) (floor : ∀ s a, g≤rate s a)
    (balance : ∀ s a, syndromeMass (nativeXiPaperPenalty K) (jump s a)*rate (jump s a) a =
      syndromeMass (nativeXiPaperPenalty K) s*rate s a)
    (f : Syndrome L → ℝ) :
    let w := nativeXiPaperPenalty K
    let C := 6*physicalCriticalGapConstant W K₀ I (c/(1-Real.tanh Kc))
    (g*Real.exp (-(C*Real.sqrt ((L:ℝ)*Real.log L))))*
      (∑ s, syndromeMass w s*(f s)^2) ≤
      (signedSystem base χ w rate (fun s a => hg.le.trans (floor s a)) balance).energy f := by
  intro w C
  let R := criticalChamberRadius L
  let δ := 1-Real.tanh Kc
  let BR := physicalCriticalGapConstant W K₀ I (c/δ)
  obtain ⟨extent,radius,scale⟩ := criticalChamberRadius_cost large logLarge
  have Rpos : 0<R := extent
  have δpos : 0<δ := sub_pos.mpr (Real.tanh_lt_one _)
  have sizeNonneg : 0≤(L:ℝ)*Real.log L := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have square : (R:ℝ)^2≤(L:ℝ)*Real.log L :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) radius 2).trans_eq (Real.sq_sqrt sizeNonneg)
  have phys : max (Kc-K) 0*(R:ℝ)^2≤c/δ := by
    by_cases cold : K≤Kc
    · have δcap := couplingDifference_le_penaltyDifference (h₀.trans_le low) cold
      rw [max_eq_left (sub_nonneg.mpr cold)]
      calc
        _ ≤ (Kc-K)*((L:ℝ)*Real.log L) := mul_le_mul_of_nonneg_left square (sub_nonneg.mpr cold)
        _ ≤ ((nativeXiPaperPenalty K-nativeXiPaperPenalty Kc)/δ)*((L:ℝ)*Real.log L) :=
          mul_le_mul_of_nonneg_right δcap sizeNonneg
        _ = ((nativeXiPaperPenalty K-nativeXiPaperPenalty Kc)*((L:ℝ)*Real.log L))/δ := by ring
        _ ≤ _ := div_le_div_of_nonneg_right window δpos.le
    · rw [max_eq_right (sub_nonpos.mpr (le_of_lt (lt_of_not_ge cold))),zero_mul]
      exact div_nonneg hc δpos.le
  have direct := signed_gap_critical_physical_of_infrared Rpos room h₀ low lowCritical hI
    (div_nonneg hc δpos.le) small phys criticalMassZero infrared hW hg base χ nonzero rate floor balance f
  have wNonneg : 0≤W := (nativeXiPaperPenalty_pos (h₀.trans_le low)).le.trans hW
  have BRpos : 0≤BR := by unfold BR physicalCriticalGapConstant pinchedWidthConstant criticalPortCostConstant; positivity
  have exponent : BR*criticalChamberCost L R≤C*Real.sqrt ((L:ℝ)*Real.log L) := by
    have h := mul_le_mul_of_nonneg_left scale BRpos
    change BR*criticalChamberCost L R≤6*BR*Real.sqrt ((L:ℝ)*Real.log L)
    nlinarith only [h]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg exponent)) hg.le)
    (Finset.sum_nonneg fun s _ => mul_nonneg (syndromeMass_pos w s).le (sq_nonneg _))).trans direct

theorem critical_radius_eventually_has_room :
    ∀ᶠ L : ℕ in atTop, 4≤L ∧ 1≤Real.log (L:ℝ) ∧ 10*criticalChamberRadius L+2<L := by
  have radius := criticalChamberRadius_eventually_valid (by norm_num : (0:ℝ)<1/20)
  have big := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (Real.exp 1)
  filter_upwards [radius,big,eventually_ge_atTop (5:ℕ)] with L h hlog hl
  have logarithm : 1≤Real.log (L:ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hlog
  have hL : (5:ℝ)≤L := by exact_mod_cast hl
  have room : (10:ℝ)*(criticalChamberRadius L:ℝ)+2<L := by linarith [h.2.1]
  exact ⟨by omega,logarithm,by exact_mod_cast room⟩

end
end PaperA.Relay.ThreeTorus

end
end RelayChamberThreePhysicalGap
-/
-- P1 END PaperA.RelayChamberThreePhysicalGap

-- P1 SOURCE PaperA.RelayChamberThreePinched block
/-
module

public import PaperA.RelayChamberThreeTemperature
public import PaperA.RelayChamberLayout

/-! A pinched tube in the actual three-dimensional periodic graph.
Each rectangular chamber has one retained cut to the next chamber,
and the last chamber absorbs the remainder of the period. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical BigOperators Fin.NatCast
open PaperA.FK
open PaperA.Relay.Tube (PinchedIndex pinchedChamberCount pinchedRemainder pinchedExtension
  pinchedNext pinched_length pinchedLast pinchedFirst pinchedNext_last)

abbrev RectangleVertex (top : Axis → ℕ) := ∀ i, Fin (top i+1)
abbrev RectangleBond (top : Axis → ℕ) := {e : Axis × RectangleVertex top // (e.2 e.1).val < top e.1}

instance (top : Axis → ℕ) : Fintype (RectangleBond top) := Fintype.ofFinite _

def rectangleGraph (top : Axis → ℕ) : Graph (RectangleVertex top) (RectangleBond top) where
  src e := e.val.2
  dst e i :=
    if eq : i = e.val.1 then ⟨(e.val.2 i).val+1,by
      have h := e.property
      rw [eq]
      omega⟩ else e.val.2 i

theorem rectangleGraph_dst_val {top : Axis → ℕ} (e : RectangleBond top) (i : Axis) :
    ((rectangleGraph top).dst e i).val = (e.val.2 i).val + if i = e.val.1 then 1 else 0 := by
  by_cases eq : i = e.val.1 <;> simp [rectangleGraph,eq]

variable {L R : ℕ}

def chamberTop (d : Axis) (j : PinchedIndex L R) (i : Axis) : ℕ :=
  if i=d then 2*R+pinchedExtension j else 2*R

abbrev PinchedVertex3 (d : Axis) := Σ j : PinchedIndex L R, RectangleVertex (chamberTop d j)
abbrev PinchedBond3 (d : Axis) := PinchedIndex L R ⊕ Σ j : PinchedIndex L R, RectangleBond (chamberTop d j)

def chamberPort (d : Axis) (port : BoxVertex R) (j : PinchedIndex L R) (right : Bool) :
    RectangleVertex (chamberTop d j) :=
  fun i => if eq : i=d then
    ⟨if right then chamberTop d j i else 0,by cases right <;> simp⟩
  else ⟨(port i).val,by simpa only [chamberTop,eq,ite_false] using (port i).isLt⟩

def chamberCuts (d : Axis) (port : BoxVertex R) (j : PinchedIndex L R) :
    PinchedVertex3 (L:=L) (R:=R) d × PinchedVertex3 (L:=L) (R:=R) d :=
  (⟨j,chamberPort d port j true⟩,⟨pinchedNext j,chamberPort d port (pinchedNext j) false⟩)

def pinchedGraph3 (d : Axis) (port : BoxVertex R) :
    Graph (PinchedVertex3 (L:=L) (R:=R) d) (PinchedBond3 (L:=L) (R:=R) d) :=
  chamberAssembly (fun j => rectangleGraph (chamberTop d j)) (chamberCuts d port)

private theorem chamber_axial_end_lt (j : PinchedIndex L R) :
    j.val*(2*R+1)+2*R+pinchedExtension j < L := by
  have full := pinched_length L R
  have expand : (j.val+1)*(2*R+1) = j.val*(2*R+1)+(2*R+1) := by rw [Nat.add_mul,one_mul]
  by_cases last : j.val+1 = pinchedChamberCount L R
  · rw [pinchedExtension,ite_eq_left last]
    rw [last] at expand
    omega
  · rw [pinchedExtension,ite_eq_right last]
    have cap := Nat.mul_le_mul_right (2*R+1) (show j.val+1 ≤ pinchedChamberCount L R from j.isLt)
    omega

private theorem chamber_axial_before {j k : PinchedIndex L R} (earlier : j.val < k.val) :
    j.val*(2*R+1)+2*R+pinchedExtension j < k.val*(2*R+1) := by
  have next : j.val+1 ≤ k.val := by omega
  have notLast : j.val+1 ≠ pinchedChamberCount L R := by have := k.isLt; omega
  rw [pinchedExtension,ite_eq_right notLast]
  have cap := Nat.mul_le_mul_right (2*R+1) next
  rw [Nat.add_mul,one_mul] at cap
  omega

def pinchedVertex3 (d : Axis) (width : 2*R+1<L)
    (z : PinchedVertex3 (L:=L) (R:=R) d) : Vertex L :=
  fun i => ⟨(z.2 i).val+(if i=d then z.1.val*(2*R+1) else 0),by
    have cap := (z.2 i).isLt
    by_cases eq : i=d
    · have endlt := chamber_axial_end_lt z.1
      simp only [chamberTop,eq,ite_true] at cap ⊢
      omega
    · simp only [chamberTop,eq,ite_false,add_zero] at cap ⊢
      omega⟩

theorem pinchedVertex3_injective (d : Axis) (width : 2*R+1<L) :
    Function.Injective (pinchedVertex3 (L:=L) (R:=R) d width) := by
  rintro ⟨j,x⟩ ⟨k,y⟩ eq
  have axial := congrArg Fin.val (congrFun eq d)
  change (x d).val+(if d=d then j.val*(2*R+1) else 0) =
    (y d).val+(if d=d then k.val*(2*R+1) else 0) at axial
  simp only [ite_true,eq_self] at axial
  have xb := (x d).isLt
  have yb := (y d).isLt
  simp only [chamberTop,ite_true,eq_self] at xb yb
  have index : j = k := by
    apply Fin.ext
    rcases lt_trichotomy j.val k.val with less | same | more
    · have sep := chamber_axial_before less
      omega
    · exact same
    · have sep := chamber_axial_before more
      omega
  subst k
  congr 1
  funext i
  apply Fin.ext
  have read := congrArg Fin.val (congrFun eq i)
  exact Nat.add_right_cancel read

def pinchedDirection3 (d : Axis) (e : PinchedBond3 (L:=L) (R:=R) d) : Axis :=
  match e with
  | .inl _ => d
  | .inr ⟨_,e⟩ => e.val.1

def pinchedBond3 (d : Axis) (width : 2*R+1<L) (port : BoxVertex R)
    (e : PinchedBond3 (L:=L) (R:=R) d) : Bond L :=
  (pinchedDirection3 d e,pinchedVertex3 d width ((pinchedGraph3 d port).src e))

private theorem pinched_anchor_injective (d : Axis) (port : BoxVertex R) :
    Function.Injective (fun e : PinchedBond3 (L:=L) (R:=R) d =>
      (pinchedDirection3 d e,(pinchedGraph3 d port).src e)) := by
  intro a b eq
  have dir := congrArg Prod.fst eq
  have src := congrArg Prod.snd eq
  rcases a with j | ⟨j,a⟩ <;> rcases b with k | ⟨k,b⟩
  · exact congrArg Sum.inl (congrArg Sigma.fst src)
  · have ix : j=k := congrArg Sigma.fst src
    subst k
    have axis : d=b.val.1 := dir
    have atPort : chamberPort d port j true = b.val.2 := eq_of_heq (Sigma.mk.inj_iff.mp src).2
    have hl := b.property
    rw [← axis,← atPort] at hl
    simp [chamberPort] at hl
  · have ix : j=k := congrArg Sigma.fst src
    subst k
    have axis : a.val.1=d := dir
    have atPort : a.val.2=chamberPort d port j true := eq_of_heq (Sigma.mk.inj_iff.mp src).2
    have hl := a.property
    rw [axis,atPort] at hl
    simp [chamberPort] at hl
  · have ix : j=k := congrArg Sigma.fst src
    subst k
    have pair : a.val = b.val := Prod.ext dir (eq_of_heq (Sigma.mk.inj_iff.mp src).2)
    exact congrArg (fun e : RectangleBond (chamberTop d j) =>
      (Sum.inr ⟨j,e⟩ : PinchedBond3 (L:=L) (R:=R) d)) (Subtype.ext pair)

theorem pinchedBond3_injective (d : Axis) (width : 2*R+1<L) (port : BoxVertex R) :
    Function.Injective (pinchedBond3 (L:=L) d width port) := by
  intro a b eq
  exact pinched_anchor_injective d port (Prod.ext (congrArg (fun e : Bond L => e.1) eq)
    (pinchedVertex3_injective d width (congrArg (fun e : Bond L => e.2) eq)))

private theorem cut_axial_step (j : PinchedIndex L R) :
    (j.val*(2*R+1)+2*R+pinchedExtension j+1)%L = (pinchedNext j).val*(2*R+1) := by
  have expand : (j.val+1)*(2*R+1) = j.val*(2*R+1)+(2*R+1) := by rw [Nat.add_mul,one_mul]
  have full := pinched_length L R
  by_cases last : j.val+1 = pinchedChamberCount L R
  · have notNext : ¬ j.val+1 < pinchedChamberCount L R := by omega
    have endEq : j.val*(2*R+1)+2*R+pinchedExtension j+1=L := by
      rw [pinchedExtension,ite_eq_left last]
      rw [last] at expand
      omega
    rw [endEq,Nat.mod_self]
    simp [pinchedNext,notNext]
  · have next : j.val+1 < pinchedChamberCount L R := by have := j.isLt; omega
    have lt : (j.val+1)*(2*R+1)<L := by
      have lt' := Nat.mul_lt_mul_of_pos_right next (show 0<2*R+1 by omega)
      omega
    have ext : pinchedExtension j=0 := by simp [pinchedExtension,last]
    rw [show (pinchedNext j).val = j.val+1 by simp [pinchedNext,next],ext,← Nat.mod_eq_of_lt lt]
    congr 1
    omega

variable [NeZero L]

theorem pinchedBond3_dst (d : Axis) (width : 2*R+1<L) (port : BoxVertex R)
    (e : PinchedBond3 (L:=L) (R:=R) d) :
    (graph L).dst (pinchedBond3 d width port e) = pinchedVertex3 d width ((pinchedGraph3 d port).dst e) := by
  have one : (1 : Fin L).val=1 := by rw [Fin.val_one',Nat.mod_eq_of_lt (by omega : 1<L)]
  cases e with
  | inl j =>
    funext i
    apply Fin.ext
    change (shift (pinchedVertex3 d width (chamberCuts d port j).1) d i).val =
      (pinchedVertex3 d width (chamberCuts d port j).2 i).val
    by_cases eq : i=d
    · subst i
      rw [shift,ite_eq_left rfl,Fin.val_add,one]
      simp only [pinchedVertex3,chamberCuts,chamberPort,eq_self,ite_true,dite_eq_left,Fin.val_mk,
        chamberTop,Bool.false_eq_true,ite_false,Nat.zero_add]
      exact (by simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using cut_axial_step j)
    · simp [shift,pinchedVertex3,chamberCuts,chamberPort,eq]
  | inr je =>
    obtain ⟨j,b⟩ := je
    funext i
    apply Fin.ext
    change (shift (pinchedVertex3 d width ⟨j,(rectangleGraph (chamberTop d j)).src b⟩) b.val.1 i).val =
      (pinchedVertex3 d width ⟨j,(rectangleGraph (chamberTop d j)).dst b⟩ i).val
    by_cases eq : i=b.val.1
    · simp only [shift,eq,ite_true]
      have inc := rectangleGraph_dst_val b b.val.1
      simp only [eq_self,ite_true] at inc
      have dstBound := (pinchedVertex3 d width ⟨j,(rectangleGraph (chamberTop d j)).dst b⟩ b.val.1).isLt
      change ((rectangleGraph (chamberTop d j)).dst b b.val.1).val +
        (if b.val.1=d then j.val*(2*R+1) else 0)<L at dstBound
      rw [inc] at dstBound
      rw [Fin.val_add_one_of_lt' (by simp only [pinchedVertex3,rectangleGraph,Fin.val_mk]; omega)]
      simp only [pinchedVertex3,rectangleGraph,Fin.val_mk,eq_self,dite_eq_left]
      omega
    · simp [shift,eq,pinchedVertex3,rectangleGraph]

/-- Every retained native bond has the required endpoints, including the
single periodic cut of the last chamber. -/
def pinchedEmbedding3 (d : Axis) (width : 2*R+1<L) (port : BoxVertex R) :
    (pinchedGraph3 (L:=L) (R:=R) d port).Embedding (graph L) where
  vertex := ⟨pinchedVertex3 d width,pinchedVertex3_injective d width⟩
  edge := ⟨pinchedBond3 d width port,pinchedBond3_injective d width port⟩
  src_eq _ := rfl
  dst_eq e := pinchedBond3_dst d width port e

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreePinched

-- P1 SOURCE PaperA.RelayChamberThreePinchedChartBits block
/-
module

public import PaperA.RelayChamberThreeChartBits
public import PaperA.RelayChamberThreeAdjacentBridge

/-! A translated native pinched tube and the relation between its cut
coefficient and the winding of the extended three-dimensional chain. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical BigOperators Fin.NatCast
open PaperA.Cubical PaperA.FK PaperA.Ising PaperA.Relay.Tube PaperA.Relay.Current

variable {L R : ℕ} [NeZero L] {d : Axis}

structure PinchedTubeChart3 (L R : ℕ) [NeZero L] (d : Axis) where
  width : 2*R+1<L
  port : BoxVertex R
  offset : Vertex L
  axial : offset d=0
  sideRoom : ∀ i, i≠d → (offset i).val+2*R<L

namespace PinchedTubeChart3

abbrev localGraph (C : PinchedTubeChart3 L R d) := pinchedGraph3 (L:=L) d C.port

def embed (C : PinchedTubeChart3 L R d) : C.localGraph.Embedding (graph L) where
  vertex := ⟨fun v => translateVertex3 C.offset (pinchedVertex3 d C.width v),by
    intro v u h
    apply pinchedVertex3_injective d C.width
    funext i
    exact add_right_cancel (congrFun h i)⟩
  edge := (pinchedEmbedding3 d C.width C.port).edge.trans (translateBond3 C.offset)
  src_eq e := translateBond3_src _ _
  dst_eq e := by
    change (graph L).dst (translateBond3 C.offset (pinchedBond3 d C.width C.port e)) =
      translateVertex3 C.offset (pinchedVertex3 d C.width (C.localGraph.dst e))
    rw [translateBond3_dst,pinchedBond3_dst]

abbrev edges (C : PinchedTubeChart3 L R d) := chartEdges C.embed

theorem transverse_vertex_bound (C : PinchedTubeChart3 L R d) (v : PinchedVertex3 (L:=L) (R:=R) d)
    {i : Axis} (hi : i≠d) :
    (pinchedVertex3 d C.width v i).val ≤ 2*R := by
  have bound := (v.2 i).isLt
  simp only [chamberTop,hi,ite_false] at bound
  simp only [pinchedVertex3,hi,ite_false,add_zero]
  omega

theorem vertex_transverse_val (C : PinchedTubeChart3 L R d) (v : PinchedVertex3 (L:=L) (R:=R) d)
    {i : Axis} (hi : i≠d) :
    (C.embed.vertex v i).val = (pinchedVertex3 d C.width v i).val + (C.offset i).val := by
  have bound := C.transverse_vertex_bound v hi
  have room := C.sideRoom i hi
  exact Fin.val_add_eq_of_add_lt (by omega)

theorem edge_cut_iff (C : PinchedTubeChart3 L R d) (hn : 0 < pinchedChamberCount L R)
    (e : PinchedBond3 (L:=L) (R:=R) d) :
    ((C.embed.edge e).2 (C.embed.edge e).1).val+1=L ↔ e=closingCut3 d hn := by
  by_cases axis : pinchedDirection3 d e=d
  · have same : (C.embed.edge e).2 (C.embed.edge e).1 =
        (pinchedBond3 d C.width C.port e).2 (pinchedBond3 d C.width C.port e).1 := by
      change (pinchedBond3 d C.width C.port e).2 (pinchedDirection3 d e) +
        C.offset (pinchedDirection3 d e) = (pinchedBond3 d C.width C.port e).2 (pinchedDirection3 d e)
      rw [axis,C.axial,add_zero]
    rw [same,pinchedBond3_closes_iff]
  · have off : e≠closingCut3 d hn := fun h => axis (h ▸ rfl)
    apply iff_of_false _ off
    cases e with
    | inl j => exact (axis rfl).elim
    | inr jb =>
      obtain ⟨j,b⟩ := jb
      change b.val.1≠d at axis
      have bound : (b.val.2 b.val.1).val < chamberTop d j b.val.1 := b.property
      change (b.val.2 b.val.1).val < (if b.val.1=d then 2*R+pinchedExtension j else 2*R) at bound
      rw [ite_eq_right axis] at bound
      have val := C.vertex_transverse_val (C.localGraph.src (Sum.inr ⟨j,b⟩)) axis
      have room := C.sideRoom b.val.1 axis
      change (C.embed.vertex (C.localGraph.src (Sum.inr ⟨j,b⟩)) b.val.1).val+1≠L
      rw [val]
      change (b.val.2 b.val.1).val+(if b.val.1=d then j.val*(2*R+1) else 0)+
        (C.offset b.val.1).val+1≠L
      rw [ite_eq_right axis,add_zero]
      omega

theorem extend_winding (C : PinchedTubeChart3 L R d) (hn : 0 < pinchedChamberCount L R)
    (s : Bits (PinchedBond3 (L:=L) (R:=R) d)) (i : Axis) :
    windingBits L (chartExtend C.embed s) i = if i=d then s (closingCut3 d hn) else 0 := by
  rw [windingBits_sum]
  calc
    _ = ∑ e : PinchedBond3 (L:=L) (R:=R) d,
        s e * (if (C.embed.edge e).1=i ∧
          ((C.embed.edge e).2 (C.embed.edge e).1).val+1=L then 1 else 0) := by
      symm
      apply Fintype.sum_of_injective C.embed.edge C.embed.edge.injective
      · intro b off
        rw [chartExtend_off C.embed s (fun h => off ((chartEdges_mem _ _).mp h)),zero_mul]
      · intro e
        rw [chartExtend_image]
    _ = _ := by
      rw [Finset.sum_eq_single (closingCut3 d hn)]
      · have wrap := (C.edge_cut_iff hn (closingCut3 d hn)).mpr rfl
        have axis : (C.embed.edge (closingCut3 d hn)).1=d := rfl
        rw [axis] at wrap
        by_cases hi : i=d
        · subst i
          rw [axis,wrap]
          simp
        · rw [axis]
          simp only [hi,Ne.symm hi,false_and,ite_false,mul_zero]
      · intro e _ off
        simp [C.edge_cut_iff hn e,off]
      · simp

abbrev Increment (C : PinchedTubeChart3 L R d) (hn : 0 < pinchedChamberCount L R) :=
  {u : cycles C.localGraph Finset.univ // pinchedWind3 d C.port hn u=0}

instance incrementFintype (C : PinchedTubeChart3 L R d) (hn : 0 < pinchedChamberCount L R) :
    Fintype (C.Increment hn) := Fintype.ofFinite _

theorem extend_physical (C : PinchedTubeChart3 L R d) (hn : 0 < pinchedChamberCount L R)
    (s : C.Increment hn) : even (graph L) (chartExtend C.embed s.val.val) ∧
      windingBits L (chartExtend C.embed s.val.val)=0 := by
  refine ⟨chartEmbed_even C.embed _ s.val.property.1,?_⟩
  funext i
  rw [C.extend_winding hn]
  have zeroTag : s.val.val (closingCut3 d hn)=0 := s.property
  simp [zeroTag]

def atOrigin (d : Axis) (width : 2*R+1<L) (port : BoxVertex R) : PinchedTubeChart3 L R d where
  width := width
  port := port
  offset := 0
  axial := rfl
  sideRoom _ _ := by change 0+2*R<L; omega

def atStation (d station : Axis) (width : 2*R+1<L) (port : BoxVertex R)
    (hstation : station≠d) (gap : ℕ) (fits : gap+2*R<L) : PinchedTubeChart3 L R d where
  width := width
  port := port
  offset := Pi.single station (gap : Fin L)
  axial := Pi.single_eq_of_ne hstation.symm _
  sideRoom i _ := by
    by_cases h : i=station
    · subst i
      rw [Pi.single_eq_same,Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
      exact fits
    · rw [Pi.single_eq_of_ne h]
      change 0+2*R<L
      omega

theorem origin_station_apart (d station : Axis) (width : 2*R+1<L) (port₀ port₁ : BoxVertex R)
    (hstation : station≠d) (gap : ℕ) (fits : gap+2*R<L) (apart : 2*R<gap) :
    Disjoint (Set.range (atOrigin d width port₀).embed.vertex)
      (Set.range (atStation d station width port₁ hstation gap fits).embed.vertex) := by
  rw [Set.disjoint_left]
  rintro v ⟨u,hu⟩ ⟨z,hz⟩
  let T := atOrigin d width port₀
  let U := atStation d station width port₁ hstation gap fits
  have leftVal := T.vertex_transverse_val u hstation
  have leftBound := T.transverse_vertex_bound u hstation
  have rightVal := U.vertex_transverse_val z hstation
  have leftOffset : (T.offset station).val=0 := rfl
  have rightOffset : (U.offset station).val=gap := by
    change ((Pi.single station (gap : Fin L) : Vertex L) station).val=gap
    rw [Pi.single_eq_same,Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
  have eq := congrArg (fun x : Vertex L => (x station).val) (hu.trans hz.symm)
  change (T.embed.vertex u station).val=(U.embed.vertex z station).val at eq
  rw [leftVal,rightVal,leftOffset,rightOffset] at eq
  omega

end PinchedTubeChart3

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreePinchedChartBits

-- P1 SOURCE PaperA.RelayChamberThreePinchedGap block
/-
module

public import PaperA.RelayChamberThreeChamberLaw
public import PaperA.RelayChamberThreeBoxEncoding
public import PaperA.RelayChamberThreeRingBridgeMeans
public import PaperA.RelayChamberThreeBridgeScaling

section RelayChamberThreeChamberMoves

/-! Updating one fixed-charge native box coordinate is exactly a
single plaquette transition on the original syndrome. Its sign is
positive in the common section, and the chamber face sets are disjoint. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus.PinchedStationRing3

noncomputable section
open scoped Classical BigOperators symmDiff Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid Tile PaperA.FK PaperA.Ising PaperA.Ising.StaticWinding
open PaperA.Relay.Tube PaperA.Relay.Current PaperA.Relay.Exchange PaperA.FiniteProductVariance

variable {L R M : ℕ} [NeZero L] {normal : Axis}
variable (T : PinchedStationRing3 L R M normal)

def boxReference {b : T.ExteriorKey} {τ : RingTags M} (ref : T.TagFiber b τ) (j : ChamberIndex L R M) :=
  chartRestrict (T.chamberChart j) (syndromeBits ref.val)

abbrev ChamberState {b : T.ExteriorKey} {τ : RingTags M} (ref : T.TagFiber b τ) (j : ChamberIndex L R M) :=
  BoxState (T.chamberBox j) (chartCharge (T.chamberChart j) (T.boxReference ref j))

abbrev NativeChamberCoordinates {b : T.ExteriorKey} {τ : RingTags M} (ref : T.TagFiber b τ) :=
  ∀ j, T.ChamberState ref j

def chamberBoxEquiv {b : T.ExteriorKey} {τ : RingTags M} (ref : T.TagFiber b τ) (j : ChamberIndex L R M) :
    PinchedLocalCycle3 T.axial j.2 ≃ T.ChamberState ref j :=
  chartBoxEquiv (T.chamberChart j) (T.chamberBox j) (T.chamberChart_edges_iff j) (T.boxReference ref j)

def boxCoordinatesEquiv {b : T.ExteriorKey} {τ : RingTags M} (ref : T.TagFiber b τ) :
    T.TagFiber b τ ≃ T.NativeChamberCoordinates ref :=
  (T.chamberCoordinatesEquiv ref).trans (Equiv.piCongrRight (T.chamberBoxEquiv ref))

theorem boxReference_read {b : T.ExteriorKey} {τ : RingTags M} (ref : T.TagFiber b τ) (j : ChamberIndex L R M) :
    T.boxReference ref j =
      fun e => (T.localSource b j.1+(T.chamberReference ref j.1).val.val) (.inr ⟨j.2,e⟩) := by
  funext e
  exact congrFun (T.state_read_tube ref j.1) (.inr ⟨j.2,e⟩)

set_option maxHeartbeats 1300000 in
theorem localChamberLaw_box {b : T.ExteriorKey} {τ : RingTags M} (ref : T.TagFiber b τ)
    (j : ChamberIndex L R M) (w : ℝ) (q : PinchedLocalCycle3 T.axial j.2) :
    T.localChamberLaw w ref j q = boxGibbsLaw w (T.chamberBoxEquiv ref j q) := by
  symm
  refine (chartBoxEquiv_law (T.chamberChart j) (T.chamberBox j) (T.chamberChart_edges_iff j)
    (T.boxReference ref j) w q).trans ?_
  have eq (z : PinchedLocalCycle3 T.axial j.2) :
      gibbsWeight (fun _ => w) (T.boxReference ref j+z.val)=
      pinchedLocalGibbsWeight3 (T.chamberReference ref j.1) (T.localSource b j.1) w j.2 z := by
    rw [T.boxReference_read]
    rfl
  change _ = _ / ∑ z, pinchedLocalGibbsWeight3 (T.chamberReference ref j.1) (T.localSource b j.1) w j.2 z
  apply congrArg₂ (· / ·) (eq q)
  apply Finset.sum_congr
  · ext z
    simp only [Finset.mem_univ]
  · intro z _
    exact eq z

set_option maxHeartbeats 900000 in
theorem conditionedLaw_native_product {b : T.ExteriorKey} {τ : RingTags M} (ref s : T.TagFiber b τ) (w : ℝ) :
    T.conditionedLaw w s =
      productWeight (fun j => boxGibbsLaw w (B:=T.chamberBox j)
        (charge:=chartCharge (T.chamberChart j) (T.boxReference ref j))) (T.boxCoordinatesEquiv ref s) := by
  calc
    _ = ∏ j, T.localChamberLaw w ref j (T.chamberCoordinatesEquiv ref s j) :=
      T.conditionedLaw_product w ref s
    _ = _ := Finset.prod_congr rfl fun j _ =>
      T.localChamberLaw_box ref j w (T.chamberCoordinatesEquiv ref s j)

theorem boxCoordinates_read {b : T.ExteriorKey} {τ : RingTags M} (ref s : T.TagFiber b τ)
    (j : ChamberIndex L R M) (e : RectangleBond (chamberTop T.axial j.2)) :
    edgeBits ((T.boxCoordinatesEquiv ref s j).val) ((T.chamberChart j).edge e) =
      syndromeBits s.val ((T.chamberChart j).edge e) := by
  let c := T.chamberCoordinatesEquiv ref
  let q := c s
  have read := congrFun (T.chamberCoordinates_decode_chamber ref q j) e
  change chartRestrict (T.chamberChart j) (syndromeBits ((c.symm (c s)).val)) e =
    (T.boxReference ref j+(q j).val) e at read
  rw [c.symm_apply_apply] at read
  change edgeBits (chartBoxEncode (T.chamberChart j) (T.chamberBox j) (T.chamberChart_edges_iff j)
    (T.boxReference ref j) (q j)).val ((T.chamberChart j).edge e)=_
  rw [chartBoxEncode_bits,chartExtend_image]
  exact read.symm

theorem boxCoordinates_decode {b : T.ExteriorKey} {τ : RingTags M} (ref : T.TagFiber b τ)
    (q : T.NativeChamberCoordinates ref) (j : ChamberIndex L R M)
    (e : RectangleBond (chamberTop T.axial j.2)) :
    syndromeBits ((T.boxCoordinatesEquiv ref).symm q).val ((T.chamberChart j).edge e)=
      edgeBits (q j).val ((T.chamberChart j).edge e) := by
  have read := T.boxCoordinates_read ref ((T.boxCoordinatesEquiv ref).symm q) j e
  rw [Equiv.apply_symm_apply] at read
  exact read.symm

theorem tagFiber_read_cut {b : T.ExteriorKey} {τ : RingTags M} (ref s : T.TagFiber b τ)
    (i : Fin M) (k : PinchedIndex L R) :
    syndromeBits s.val ((T.tube i).embed.edge (.inl k))=syndromeBits ref.val ((T.tube i).embed.edge (.inl k)) := by
  let c := T.chamberCoordinatesEquiv ref
  have read := T.chamberCoordinates_decode_cut ref (c s) i k
  change syndromeBits ((c.symm (c s)).val) _=syndromeBits ref.val _ at read
  simpa only [c.symm_apply_apply] using read

theorem tagFiber_read_outside {b : T.ExteriorKey} {τ : RingTags M} (ref s : T.TagFiber b τ)
    (e : Bond L) (off : e∉T.allEdges) : syndromeBits s.val e=syndromeBits ref.val e :=
  T.exterior_eq_iff.mp (congrArg Subtype.val (s.property.1.trans ref.property.1.symm)) e off

theorem boxFace_mask (j : ChamberIndex L R M) (a : BoxFace (T.chamberBox j)) :
    plaquetteMask3 [a.val]⊆chartEdges (T.chamberChart j) := by
  intro e he
  apply (T.chamberChart_edges_iff j e).mpr
  exact trace_inside _ _ (by intro x hx; exact (List.mem_singleton.mp hx).symm ▸ a.property) e he

omit [NeZero L] in
private theorem arc_eq_of_projections (A B : Arc L)
    (start : A.start=B.start) (width : A.width=B.width) : A=B := by
  cases A
  cases B
  cases start
  cases width
  rfl

theorem chamber_face_in_tubeCylinder (j : ChamberIndex L R M) (a : BoxFace (T.chamberBox j)) :
    insideProduct (pairCylinderProduct T.axial (T.tubeBox j.1)) (plaquetteWord a.val) := by
  have one (k : Axis) : insideAxis (pairCylinderProduct T.axial (T.tubeBox j.1) k) (faceTile a.val.2 a.val.1 k) := by
    have old : insideTile (T.chamberBox j k) (faceTile a.val.2 a.val.1 k) := by
      fin_cases k
      · exact a.property.1
      · exact a.property.2.1
      · exact a.property.2.2.1
    by_cases h : k=T.axial
    · simp [pairCylinderProduct,h,insideAxis]
    · have eq : T.chamberBox j k=T.tubeBox j.1 k := by
        apply arc_eq_of_projections
        · change T.shiftAt j.1 k+(T.axialStart j.2 k : Fin L)=T.shiftAt j.1 k
          rw [axialStart,ite_eq_right h,Nat.cast_zero,add_zero]
        · change chamberTop T.axial j.2 k=2*R
          rw [chamberTop,ite_eq_right h]
      rw [pairCylinderProduct,ite_eq_right h,insideAxis,← eq]
      exact old
  exact ⟨one 0,one 1,one 2,trivial⟩

theorem boxFace_positive (base : FillingSection L) (χ : SecondHomology L →ₗ[Bit] Bit)
    (j : ChamberIndex L R M) (s : Syndrome L) (a : BoxFace (T.chamberBox j)) :
    transitionSign (T.gaugeSection base) χ s a.val=1 := by
  have support : plaquetteMask3 [a.val]⊆T.tubeEdges {j.1} := by
    intro e h
    exact (T.mem_tubeEdges _ _).mpr ⟨j.1,by simp,
      T.chamberChart_edges_subset_tube j (T.boxFace_mask j a h)⟩
  have phase := T.scanSign_within_tube base χ j.1 s [a.val] support (by
    intro u hu
    rw [List.mem_singleton.mp hu]
    exact T.chamber_face_in_tubeCylinder j a)
  simpa only [scanSign,mul_one] using phase

theorem boxJump_bits {B : Axis → Arc L} {charge : Bits (Vertex L)} (X : BoxState B charge) (a : BoxFace B) :
    edgeBits (boxJump X a).val=edgeBits X.val+edgeBits (plaquetteMask3 [a.val]) := by
  unfold boxJump boxStateToggle plaquetteMask3
  exact @edgeBits_xor _ (fun x y => Classical.propDecidable (x=y)) _ _

theorem boxCoordinates_update_native {b : T.ExteriorKey} {τ : RingTags M} (ref : T.TagFiber b τ)
    (q : T.NativeChamberCoordinates ref) (i : ChamberIndex L R M) (a : BoxFace (T.chamberBox i)) :
    letI : DecidableEq (ChamberIndex L R M) := Classical.decEq _
    ((T.boxCoordinatesEquiv ref).symm (Function.update q i (boxJump (q i) a))).val =
      jump ((T.boxCoordinatesEquiv ref).symm q).val a.val := by
  let : DecidableEq (ChamberIndex L R M) := Classical.decEq _
  let s := (T.boxCoordinatesEquiv ref).symm q
  let r := Function.update q i (boxJump (q i) a)
  let t := (T.boxCoordinatesEquiv ref).symm r
  let D := plaquetteMask3 [a.val]
  have support : D⊆chartEdges (T.chamberChart i) := T.boxFace_mask i a
  have update : syndromeBits (jump s.val a.val)=syndromeBits s.val+edgeBits D :=
    syndromeBits_run_word s.val [a.val]
  apply syndromeBits_injective
  change syndromeBits t.val=syndromeBits (jump s.val a.val)
  rw [update]
  funext e
  change syndromeBits t.val e=syndromeBits s.val e+edgeBits D e
  have zero (off : e∉D) : edgeBits D e=0 := by simp [edgeBits,off]
  by_cases hit : e∈T.allEdges
  · obtain ⟨j,_,hj⟩ := (T.mem_tubeEdges _ _).mp hit
    obtain ⟨v,rfl⟩ := (chartEdges_mem _ _).mp hj
    cases v with
    | inl k =>
      have absent : (T.tube j).embed.edge (.inl k)∉D := by
        intro he
        obtain ⟨f,eq⟩ := (chartEdges_mem _ _).mp (support he)
        rw [T.chamberChart_edge_tube] at eq
        by_cases same : i.1=j
        · rw [same] at eq
          exact Sum.inr_ne_inl ((T.tube j).embed.edge.injective eq)
        · exact Finset.disjoint_left.mp (T.edge_apart same)
            (T.chamberChart_edges_subset_tube i (support he)) (chartEdges_image _ _)
      rw [T.tagFiber_read_cut ref t,T.tagFiber_read_cut ref s]
      have hzero : edgeBits D ((T.tube j).embed.edge (.inl k))=0 := by simp [edgeBits,absent]
      rw [hzero,add_zero]
    | inr v =>
      obtain ⟨k,c⟩ := v
      let p : ChamberIndex L R M := (j,k)
      change syndromeBits t.val ((T.chamberChart p).edge c) =
        syndromeBits s.val ((T.chamberChart p).edge c)+edgeBits D ((T.chamberChart p).edge c)
      rw [T.boxCoordinates_decode ref r p c,T.boxCoordinates_decode ref q p c]
      by_cases same : p=i
      · subst i
        change edgeBits ((Function.update q p (boxJump (q p) a)) p).val _=_
        rw [Function.update_self,boxJump_bits]
        change (edgeBits (q p).val+edgeBits D) _=_
        rfl
      · have absent : (T.chamberChart p).edge c∉D := fun he =>
          Finset.disjoint_left.mp (T.chamberCharts_disjoint same) (chartEdges_image _ _) (support he)
        change edgeBits ((Function.update q i (boxJump (q i) a)) p).val _=_
        rw [Function.update_of_ne same,show edgeBits D ((T.chamberChart p).edge c)=0 by simp [edgeBits,absent],add_zero]
  · have absent : e∉D := fun he =>
      hit ((T.mem_tubeEdges _ _).mpr ⟨i.1,Finset.mem_univ _,T.chamberChart_edges_subset_tube i (support he)⟩)
    rw [T.tagFiber_read_outside ref t e hit,T.tagFiber_read_outside ref s e hit,zero absent,add_zero]

theorem common_face_anchor_bond (B : Axis → Arc L) (a : Plaquette L)
    (inside : insideWord B (plaquetteWord a)) :
    insideWord B (bondWord (firstTangent a.1,a.2)) := by
  apply (inside_bond_iff_axis B _).mpr
  intro k
  have h : insideTile (B k) (faceTile a.2 a.1 k) := by
    fin_cases k
    · exact inside.1
    · exact inside.2.1
    · exact inside.2.2.1
  by_cases tangent : k=firstTangent a.1
  · subst k
    have neq : firstTangent a.1≠a.1 := by
      generalize hi : a.1=i
      fin_cases i <;> decide
    simp only [edgeTile,faceTile,ite_eq_right neq] at h ⊢
    exact h
  · rw [edgeTile,ite_eq_right tangent]
    by_cases normal : k=a.1
    · rwa [faceTile,ite_eq_left normal] at h
    · rw [faceTile,ite_eq_right normal] at h
      exact (Nat.le_succ _).trans h

theorem chamberFaces_distinct {i j : ChamberIndex L R M} (different : i≠j) {a : Plaquette L}
    (hi : insideWord (T.chamberBox i) (plaquetteWord a)) (hj : insideWord (T.chamberBox j) (plaquetteWord a)) :
    False := by
  exact Finset.disjoint_left.mp (T.chamberCharts_disjoint different)
    ((T.chamberChart_edges_iff i _).mpr (common_face_anchor_bond _ _ hi))
    ((T.chamberChart_edges_iff j _).mpr (common_face_anchor_bond _ _ hj))

end
end PaperA.Relay.ThreeTorus.PinchedStationRing3

end
end RelayChamberThreeChamberMoves

section RelayChamberThreeRingGap

/-! Combine the actual averaged tag ring and bridge comparisons with
a conditional chamber-variance bound in the common gauge. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus.PinchedStationRing3

noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.Ising PaperA.Relay.Tube PaperA.Relay

variable {L R M : ℕ} [NeZero L] {normal : Axis}
variable (T : PinchedStationRing3 L R M normal)

def chamberVarianceCost (L R : ℕ) (w : ℝ) : ℝ :=
  ((36*R*L^3 : ℕ) : ℝ)^2*Real.exp (144*w*R)

def bridgeEnergyCost (L R : ℕ) (w : ℝ) : ℝ :=
  36450*(L:ℝ)^61*(2:ℝ)^(14475*R)*Real.exp (3330*(R:ℝ)*w)

def ringGapCost (L R M : ℕ) (w g pStar : ℝ) : ℝ :=
  (1+3*(M:ℝ)^2)*(2/pStar)^6*((chamberVarianceCost L R w+bridgeEnergyCost L R w)/g)

theorem norm_le_of_residual {w g pStar : ℝ} (hw : 0<w) (hg : 0<g) (positive : 0<pStar)
    (free : pStar≤graphEvent (pinchedGraph3 (L:=L) T.axial T.port) (parameter (fun _ => w))
      (pinchedWitness3 T.axial T.port))
    (base : FillingSection L) (χ : SecondHomology L →ₗ[Bit] Bit)
    (detect : spinSign (χ (coordinateSheetClass L normal)) = -1)
    (rate : Syndrome L → Plaquette L → ℝ) (floor : ∀ s a, g≤rate s a)
    (balance : ∀ s a, syndromeMass w (jump s a)*rate (jump s a) a = syndromeMass w s*rate s a)
    (f : Syndrome L → ℝ) :
    let S := signedSystem (T.gaugeSection base) χ w rate (fun s a => hg.le.trans (floor s a)) balance
    T.residual w f≤(chamberVarianceCost L R w/g)*S.energy f →
      (∑ s, syndromeMass w s*(f s)^2)≤ringGapCost L R M w g pStar*S.energy f := by
  intro S variance
  let B : ℝ := 2/pStar
  let H : ℝ := B^2
  let C := chamberVarianceCost L R w
  let D := bridgeEnergyCost L R w
  let A := (C+D)/g
  let V := T.residual w f
  let eye (i : Fin M) := (T.bridge i).shiftedBridgeDifference (T.shiftAt i) w (T.gaugeSection base) χ f
  have B_ge : 1≤B := by
    have pair := T.tagProbability_bounds hw positive free (T.exteriorKey (0 : Syndrome L)) T.first 0
    have le := pair.1.trans pair.2
    exact (le_div_iff₀ positive).mpr (by linarith)
  have he := S.energy_nonneg f
  have Vpos : 0≤V := Finset.sum_nonneg fun s _ => mul_nonneg (syndromeMass_pos w s).le (sq_nonneg _)
  have hC : 0≤C := by dsimp [C,chamberVarianceCost]; positivity
  have hD : 0≤D := by dsimp [D,bridgeEnergyCost]; positivity
  have Ac : 0≤A := div_nonneg (add_nonneg hC hD) hg.le
  have V_bound : V≤A*S.energy f := variance.trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_add_of_nonneg_right hD) hg.le) he)
  have eye_bound (i : Fin M) : eye i≤H*A*S.energy f := by
    have energy := (T.bridge i).shifted_draw_energy (T.shiftAt i) hw hg positive free
      (T.gaugeSection base) χ rate floor balance f
    have scale := cylinderBridge_energy_coefficient_scaling L R T.radius_pos (sq_nonneg B) hw.le hg
    dsimp only at energy scale
    calc
      _ ≤ _ := energy
      _ ≤ (D*(H/g))*S.energy f := mul_le_mul_of_nonneg_right scale he
      _ ≤ _ := by
        have h := div_le_div_of_nonneg_right (le_add_of_nonneg_left hC : D≤C+D) hg.le
        have mult := mul_le_mul_of_nonneg_left h (sq_nonneg B)
        rw [show D*(H/g)=H*(D/g) by ring]
        exact mul_le_mul_of_nonneg_right mult he
  let tag (k : ℕ) := T.tagDifference w χ f (T.stationAt k)
  let bridge (k : ℕ) := eye (T.stationAt k)
  have ring : 4*T.meanSquare w f ≤ M*B^2*∑ k ∈ Finset.range M, tag k := by
    have sum : (∑ i : Fin M, T.tagDifference w χ f i)=∑ k∈Finset.range M, tag k := by
      calc
        _ = ∑ i : Fin M, tag i.val := by
          apply Finset.sum_congr rfl
          intro i _
          have eq : T.stationAt i.val=i := Fin.ext (T.stationAt_val i.isLt)
          unfold tag
          rw [eq]
        _ = _ := Fin.sum_univ_eq_sum_range tag M
    rw [← sum]
    exact T.averaged_tagRing hw positive free χ detect f
  have err (k : ℕ) (_ : k<M) : tag k≤3*bridge k+3*B^2*(1+B^2)*V := by
    have base := T.tagDifference_le_bridge hw positive free base χ f (T.stationAt k)
    have one : 1≤B^2 := one_le_pow₀ B_ge
    have refineCost : 6*B^2≤3*B^2*(1+B^2) := by
      nlinarith only [mul_nonneg (sq_nonneg B) (sub_nonneg.mpr one)]
    exact base.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right refineCost Vpos))
  exact pinched_norm_le_of_signed_ring_and_path_costs M B_ge Ac he (T.norm_decomposition hw positive free f)
    tag bridge ring V_bound (fun k _ => eye_bound (T.stationAt k)) err

end
end PaperA.Relay.ThreeTorus.PinchedStationRing3

end
end RelayChamberThreeRingGap

section RelayChamberThreeChamberVariance

/-! Tensorize the actual conditional Gibbs law over chambers, run the
native box variance comparison in each coordinate, and sum over the
disjoint chamber face sets in the physical Dirichlet form. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus.PinchedStationRing3

noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.Ising PaperA.Relay.Tube PaperA.Relay
open PaperA.FiniteProductVariance PaperA.FiniteCayleyGap

variable {L R M : ℕ} [NeZero L] {normal : Axis}
variable (T : PinchedStationRing3 L R M normal)

private theorem finiteVariance_moments {X : Type*} [Fintype X] (μ f : X → ℝ)
    (normalized : ∑ x, μ x=1) :
    finiteVariance μ f=(∑ x, μ x*(f x)^2)-(finiteMean μ f)^2 := by
  let m := finiteMean μ f
  have term (x : X) : μ x*(f x-m)^2=μ x*(f x)^2-2*m*(μ x*f x)+m^2*μ x := by ring
  change (∑ x, μ x*(f x-m)^2)=_
  simp only [term,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,normalized,mul_one]
  change _ - 2*m*m + m^2 = _ - m^2
  ring

theorem chamberBoxLaw_sum (w : ℝ) {b : T.ExteriorKey} {τ : RingTags M}
    (ref : T.TagFiber b τ) (j : ChamberIndex L R M) :
    ∑ z : T.ChamberState ref j, boxGibbsLaw w z=1 := by
  rw [← Equiv.sum_comp (T.chamberBoxEquiv ref j) (fun z => boxGibbsLaw w z)]
  simp_rw [← T.localChamberLaw_box ref j w]
  exact T.localChamberLaw_sum w ref j

theorem chamberBoxLaw_nonneg (w : ℝ) {b : T.ExteriorKey} {τ : RingTags M}
    (ref : T.TagFiber b τ) (j : ChamberIndex L R M) (z : T.ChamberState ref j) :
    0≤boxGibbsLaw w z := by
  have h := T.localChamberLaw_nonneg w ref j ((T.chamberBoxEquiv ref j).symm z)
  rwa [T.localChamberLaw_box,Equiv.apply_symm_apply] at h

theorem chamberFace_sum_le (W : Plaquette L → ℝ) (positive : ∀ a, 0≤W a) :
    (∑ i : ChamberIndex L R M, ∑ a : BoxFace (T.chamberBox i), W a.val)≤∑ a, W a := by
  let emb : (Σ i : ChamberIndex L R M, BoxFace (T.chamberBox i)) ↪ Plaquette L :=
    ⟨fun p => p.2.val,by
      rintro ⟨i,a⟩ ⟨j,b⟩ h
      change a.val=b.val at h
      have same : i=j := by
        by_contra different
        exact T.chamberFaces_distinct different a.property (h.symm ▸ b.property)
      subst j
      have eq : a=b := Subtype.ext h
      subst b
      rfl⟩
  rw [← Fintype.sum_sigma (fun p : Σ i : ChamberIndex L R M, BoxFace (T.chamberBox i) => W p.2.val)]
  change (∑ p, W (emb p)) ≤ _
  rw [← Finset.sum_map]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun a _ _ => positive a)

private theorem transport_product_variance {A I : Type*} {X : I → Type*}
    [Fintype A] [Fintype I] [∀ i, Fintype (X i)]
    (e : A ≃ ∀ i, X i) (law : A → ℝ) (μ : ∀ i, X i → ℝ) (f : A → ℝ)
    (same : ∀ s, law s=productWeight μ (e s))
    (normalized : ∀ i, ∑ z, μ i z=1) (positive : ∀ i z, 0≤μ i z) :
    finiteVariance law f ≤
      ∑ i, finiteMean (productWeight μ)
        (fun x => finiteVariance (μ i) (fun z => f (e.symm (Function.update x i z)))) :=
  (ChamberPinchedGaugeLayout.chamberVariance_transport e law _ f same).le.trans
    (finiteVariance_le_sum_coordinateVariance μ normalized positive (fun x => f (e.symm x)))

private theorem finite_box_variance {B : Axis → PaperA.Cubical.Arc L} {charge : Bits (Vertex L)}
    (z₀ : BoxState B charge) (cap : ∀ i, (B i).width≤4*R)
    {w g : ℝ} (hw : 0≤w) (hg : 0<g) (F : BoxState B charge → ℝ)
    (r : BoxState B charge → BoxFace B → ℝ) (floor : ∀ z a, g≤r z a)
    (normalized : ∑ z : BoxState B charge, boxGibbsLaw w z=1) :
    finiteVariance (boxGibbsLaw w) F≤(chamberVarianceCost L R w/g)*
      ((1/2 : ℝ)*∑ z, boxGibbsLaw w z*∑ a, r z a*(F (boxJump z a)-F z)^2) := by
  have bound := boxGibbs_variance_le_rateForm z₀ (4*R) cap hw hg F r floor
  have coefficient :
      (((9*(4*R)*L^3 : ℕ) : ℝ)^2*Real.exp (36*w*((4*R:ℕ):ℝ))/g)=chamberVarianceCost L R w/g := by
    unfold chamberVarianceCost
    push_cast
    congr 1 <;> ring_nf
  rw [finiteVariance_moments _ _ normalized]
  simpa only [finiteMean,coefficient] using bound

set_option maxHeartbeats 4500000 in
theorem conditioned_variance_le_native {w g : ℝ} (hw : 0≤w) (hg : 0<g)
    (base : FillingSection L) (χ : SecondHomology L →ₗ[Bit] Bit)
    (rate : Syndrome L → Plaquette L → ℝ) (floor : ∀ s a, g≤rate s a)
    (balance : ∀ s a, syndromeMass w (jump s a)*rate (jump s a) a = syndromeMass w s*rate s a)
    {b : T.ExteriorKey} {τ : RingTags M} (ref : T.TagFiber b τ) (f : Syndrome L → ℝ) :
    let S := signedSystem (T.gaugeSection base) χ w rate (fun s a => hg.le.trans (floor s a)) balance
    finiteVariance (T.conditionedLaw w) (fun s : T.TagFiber b τ => f s.val) ≤
      (chamberVarianceCost L R w/g)*
        ((1/2 : ℝ)*∑ s : T.TagFiber b τ, T.conditionedLaw w s*
          ∑ a, rate s.val a*(S.diff f s.val a)^2) := by
  intro S
  let : DecidableEq (ChamberIndex L R M) := Classical.decEq _
  let X := T.NativeChamberCoordinates ref
  let e := T.boxCoordinatesEquiv ref
  let μ (j : ChamberIndex L R M) (z : T.ChamberState ref j) := boxGibbsLaw w z
  let ψ (q : X) := f (e.symm q).val
  let σ (q : X) := (e.symm q).val
  let C := chamberVarianceCost L R w/g
  let cost (i : ChamberIndex L R M) (q : X) :=
    ∑ a : BoxFace (T.chamberBox i), rate (σ q) a.val*(S.diff f (σ q) a.val)^2
  have sumμ : ∀ i, ∑ x, μ i x=1 := T.chamberBoxLaw_sum w ref
  have posμ : ∀ i z, 0≤μ i z := T.chamberBoxLaw_nonneg w ref
  have prodNonneg (x : X) : 0≤productWeight μ x := Finset.prod_nonneg (fun i _ => posμ i (x i))
  have Cpos : 0≤C := by dsimp [C,chamberVarianceCost]; positivity
  have law (s : T.TagFiber b τ) : T.conditionedLaw w s=productWeight μ (e s) :=
    T.conditionedLaw_native_product ref s w
  have productBound := transport_product_variance e _ μ (fun s => f s.val) law sumμ posμ
  have byCoord (i : ChamberIndex L R M) (q : X) :
      finiteVariance (μ i) (fun z => ψ (Function.update q i z)) ≤
        C*((1/2 : ℝ)*coordinateAverage μ i (cost i) q) := by
    let F (z : T.ChamberState ref i) := ψ (Function.update q i z)
    let r (z : T.ChamberState ref i) (a : BoxFace (T.chamberBox i)) :=
      rate (σ (Function.update q i z)) a.val
    have bound := finite_box_variance (q i) (T.chamberBox_width i) hw hg F r
      (fun z a => floor _ _) (sumμ i)
    have action (z : T.ChamberState ref i) (a : BoxFace (T.chamberBox i)) :
        σ (Function.update q i (boxJump z a))=jump (σ (Function.update q i z)) a.val := by
      have h := T.boxCoordinates_update_native ref (Function.update q i z) i a
      simpa only [Function.update_self,Function.update_idem] using h
    have diff (z : T.ChamberState ref i) (a : BoxFace (T.chamberBox i)) :
        (F (boxJump z a)-F z)^2=(S.diff f (σ (Function.update q i z)) a.val)^2 := by
      change (f (σ (Function.update q i (boxJump z a)))-f (σ (Function.update q i z)))^2 =
        (f (σ (Function.update q i z))-transitionSign (T.gaugeSection base) χ (σ (Function.update q i z)) a.val *
          f (jump (σ (Function.update q i z)) a.val))^2
      rw [action,T.boxFace_positive base χ i]
      ring
    refine bound.trans_eq ?_
    apply congrArg (C*·)
    apply congrArg ((1/2:ℝ)*·)
    change (∑ z, μ i z*∑ a, r z a*(F (boxJump z a)-F z)^2) =
      ∑ z, μ i z*cost i (Function.update q i z)
    apply Finset.sum_congr rfl
    intro z _
    apply congrArg (μ i z*·)
    apply Finset.sum_congr rfl
    intro a _
    exact congrArg (r z a*·) (diff z a)
  have averaged (i : ChamberIndex L R M) :
      finiteMean (productWeight μ) (fun q => finiteVariance (μ i) (fun z => ψ (Function.update q i z))) ≤
        C*((1/2 : ℝ)*finiteMean (productWeight μ) (cost i)) := by
    calc
      _ ≤ ∑ q, productWeight μ q*(C*((1/2 : ℝ)*coordinateAverage μ i (cost i) q)) :=
        Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (byCoord i q) (prodNonneg q)
      _ = _ := by
        have h := finiteMean_coordinateAverage μ sumμ i (cost i)
        change (∑ q, productWeight μ q*coordinateAverage μ i (cost i) q) =
          ∑ q, productWeight μ q*cost i q at h
        unfold finiteMean
        calc
          _ = ∑ q, (C*(1/2 : ℝ))*(productWeight μ q*coordinateAverage μ i (cost i) q) :=
            Finset.sum_congr rfl (fun q _ => by ring)
          _ = _ := by rw [← Finset.mul_sum,h,mul_assoc]
  calc
    _ ≤ ∑ i, finiteMean (productWeight μ)
      (fun q => finiteVariance (μ i) (fun z => ψ (Function.update q i z))) := productBound
    _ ≤ ∑ i, C*((1/2 : ℝ)*finiteMean (productWeight μ) (cost i)) :=
      Finset.sum_le_sum fun i _ => averaged i
    _ = C*((1/2 : ℝ)*∑ q, productWeight μ q*∑ i, cost i q) := by
      rw [← Finset.mul_sum,← Finset.mul_sum]
      unfold finiteMean
      congr 2
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun q _ => (Finset.mul_sum _ _ _).symm
    _ ≤ C*((1/2 : ℝ)*∑ q, productWeight μ q*∑ a, rate (σ q) a*(S.diff f (σ q) a)^2) := by
      apply mul_le_mul_of_nonneg_left _ Cpos
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro q _
      apply mul_le_mul_of_nonneg_left _ (prodNonneg q)
      exact T.chamberFace_sum_le (fun a => rate (σ q) a*(S.diff f (σ q) a)^2)
        (fun a => mul_nonneg (hg.le.trans (floor (σ q) a)) (sq_nonneg _))
    _ = _ := by
      congr 2
      rw [← Equiv.sum_comp e (fun q : X => productWeight μ q*∑ a, rate (σ q) a*(S.diff f (σ q) a)^2)]
      apply Finset.sum_congr rfl
      intro s _
      have state : σ (e s)=s.val := congrArg Subtype.val (e.symm_apply_apply s)
      rw [state,← law]

end
end PaperA.Relay.ThreeTorus.PinchedStationRing3

end
end RelayChamberThreeChamberVariance

section RelayChamberThreePinchedGap

/-! Average chamber variance over the physical Gibbs labels, and combine it with the
actual signed bridge ring. The finite estimate is in any filling section. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus.PinchedStationRing3

noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.Ising PaperA.Relay PaperA.Relay.Tube
open PaperA.FiniteProductVariance PaperA.FiniteCayleyGap

variable {L R M : ℕ} [NeZero L] {normal : Axis}
variable (T : PinchedStationRing3 L R M normal)

private theorem labelFiber_nonempty (w : ℝ) (b : T.ExteriorKey) (τ : RingTags M)
    (positive : 0<T.tagMass w b τ) : Nonempty (T.TagFiber b τ) := by
  by_contra absent
  haveI : IsEmpty (T.TagFiber b τ) := ⟨fun s => absent ⟨s⟩⟩
  have zero : T.tagMass w b τ=0 := by
    unfold tagMass
    exact Fintype.sum_empty _
  rw [zero] at positive
  exact lt_irrefl _ positive

private theorem tagMass_mul_conditioned_sum (w : ℝ) (b : T.ExteriorKey) (τ : RingTags M)
    (positive : 0<T.tagMass w b τ) (H : T.TagFiber b τ → ℝ) :
    T.tagMass w b τ*(∑ s, T.conditionedLaw w s*H s) =
      ∑ s, syndromeMass w s.val*H s := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [conditionedLaw,← mul_assoc,mul_comm (T.tagMass w b τ),div_mul_cancel₀ _ positive.ne']

theorem residual_eq_conditional_variance {w pStar : ℝ} (hw : 0<w) (positive : 0<pStar)
    (free : pStar≤graphEvent (pinchedGraph3 (L:=L) T.axial T.port) (parameter (fun _ => w))
      (pinchedWitness3 T.axial T.port)) (f : Syndrome L → ℝ) :
    T.residual w f=∑ b : T.ExteriorKey, ∑ τ : RingTags M, T.tagMass w b τ*
      finiteVariance (T.conditionedLaw w) (fun s : T.TagFiber b τ => f s.val) := by
  unfold residual
  rw [T.sum_states_by_tag (fun s => syndromeMass w s*(T.meanAt w f s-f s)^2)]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro τ _
  have Ppos := T.tagMass_pos hw positive free b τ
  have mean : finiteMean (T.conditionedLaw w) (fun s : T.TagFiber b τ => f s.val) =
      T.tagMean w f b τ := by
    apply (eq_div_iff Ppos.ne').mpr
    rw [mul_comm]
    exact T.tagMass_mul_conditioned_sum w b τ Ppos (fun s => f s.val)
  unfold finiteVariance
  rw [mean,T.tagMass_mul_conditioned_sum w b τ Ppos]
  apply Finset.sum_congr rfl
  intro s _
  rw [T.meanAt_eq_on_fiber w f s]
  ring

theorem residual_le_signed_energy {w g pStar : ℝ} (hw : 0<w) (hg : 0<g) (positive : 0<pStar)
    (free : pStar≤graphEvent (pinchedGraph3 (L:=L) T.axial T.port) (parameter (fun _ => w))
      (pinchedWitness3 T.axial T.port))
    (base : FillingSection L) (χ : SecondHomology L →ₗ[Bit] Bit)
    (rate : Syndrome L → Plaquette L → ℝ) (floor : ∀ s a, g≤rate s a)
    (balance : ∀ s a, syndromeMass w (jump s a)*rate (jump s a) a = syndromeMass w s*rate s a)
    (f : Syndrome L → ℝ) :
    T.residual w f≤(chamberVarianceCost L R w/g)*
      (signedSystem (T.gaugeSection base) χ w rate (fun s a => hg.le.trans (floor s a)) balance).energy f := by
  let S := signedSystem (T.gaugeSection base) χ w rate (fun s a => hg.le.trans (floor s a)) balance
  let H (s : Syndrome L) := ∑ a, rate s a*(S.diff f s a)^2
  let C := chamberVarianceCost L R w/g
  have bound (b : T.ExteriorKey) (τ : RingTags M) :
      T.tagMass w b τ*finiteVariance (T.conditionedLaw w) (fun s : T.TagFiber b τ => f s.val) ≤
        C*((1/2 : ℝ)*∑ s : T.TagFiber b τ, syndromeMass w s.val*H s.val) := by
    have Ppos := T.tagMass_pos hw positive free b τ
    obtain ⟨ref⟩ := T.labelFiber_nonempty w b τ Ppos
    have variance := T.conditioned_variance_le_native hw.le hg base χ rate floor balance ref f
    change finiteVariance (T.conditionedLaw w) (fun s : T.TagFiber b τ => f s.val) ≤
      C*((1/2 : ℝ)*∑ s : T.TagFiber b τ, T.conditionedLaw w s*H s.val) at variance
    have scaled := mul_le_mul_of_nonneg_left variance Ppos.le
    rw [mul_left_comm (T.tagMass w b τ) C,mul_left_comm (T.tagMass w b τ) (1/2 : ℝ),
      T.tagMass_mul_conditioned_sum w b τ Ppos] at scaled
    exact scaled
  have energy : S.energy f=(1/2 : ℝ)*∑ s, syndromeMass w s*H s := by
    unfold SignedSystem.energy
    apply congrArg ((1/2 : ℝ)*·)
    apply Finset.sum_congr rfl
    intro s _
    change (∑ a, syndromeMass w s*rate s a*(S.diff f s a)^2)=syndromeMass w s*H s
    unfold H
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => mul_assoc _ _ _
  change _ ≤ C*S.energy f
  rw [energy,T.residual_eq_conditional_variance hw positive free f,
    T.sum_states_by_tag (fun s => syndromeMass w s*H s)]
  simp only [Finset.mul_sum]
  exact Finset.sum_le_sum (fun b _ => Finset.sum_le_sum (fun τ _ => by
    simpa only [Finset.mul_sum] using bound b τ))

theorem norm_le_ringGapCost {w g pStar : ℝ} (hw : 0<w) (hg : 0<g) (positive : 0<pStar)
    (free : pStar≤graphEvent (pinchedGraph3 (L:=L) T.axial T.port) (parameter (fun _ => w))
      (pinchedWitness3 T.axial T.port))
    (base : FillingSection L) (χ : SecondHomology L →ₗ[Bit] Bit)
    (detect : spinSign (χ (coordinateSheetClass L normal)) = -1)
    (rate : Syndrome L → Plaquette L → ℝ) (floor : ∀ s a, g≤rate s a)
    (balance : ∀ s a, syndromeMass w (jump s a)*rate (jump s a) a = syndromeMass w s*rate s a)
    (f : Syndrome L → ℝ) :
    (∑ s, syndromeMass w s*(f s)^2)≤ringGapCost L R M w g pStar*
      (signedSystem base χ w rate (fun s a => hg.le.trans (floor s a)) balance).energy f := by
  let gauge := fillingGauge (T.gaugeSection base) base χ
  let F (s : Syndrome L) := gauge s*f s
  have norm : (∑ s, syndromeMass w s*(F s)^2)=∑ s, syndromeMass w s*(f s)^2 := by
    apply Finset.sum_congr rfl
    intro s _
    have unit : (gauge s)^2=1 := by unfold gauge fillingGauge spinSign; split <;> norm_num
    rw [show (F s)^2=(gauge s)^2*(f s)^2 by dsimp [F]; ring,unit,one_mul]
  have result := T.norm_le_of_residual hw hg positive free base χ detect rate floor balance F
    (T.residual_le_signed_energy hw hg positive free base χ rate floor balance F)
  change _ ≤ ringGapCost L R M w g pStar*
    (signedSystem (T.gaugeSection base) χ w rate (fun s a => hg.le.trans (floor s a)) balance).energy
      (fun s => fillingGauge (T.gaugeSection base) base χ s*f s) at result
  rw [norm,signedSystem_energy_change_filling] at result
  exact result

end
end PaperA.Relay.ThreeTorus.PinchedStationRing3

end
end RelayChamberThreePinchedGap
-/
-- P1 END PaperA.RelayChamberThreePinchedGap

-- P1 SOURCE PaperA.RelayChamberThreePortCosts block
/-
module

public import PaperA.RelayChamberThreeWitness

/-! The two free-cube ports and the last chamber's axial remainder
supply the three-dimensional pinched event at the paper's product cost. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.Ising PaperA.Ising.Xi PaperA.Ising.StaticWinding
open PaperA.Relay.Tube (PinchedIndex pinchedChamberCount pinchedRemainder pinchedExtension
  pinchedLast pinchedExtension_last)

variable {L R : ℕ}

def cubeCenter (R : ℕ) : BoxVertex R := fun _ => ⟨R,by omega⟩

def cubePort (d : Axis) (port : BoxVertex R) (right : Bool) : BoxVertex R :=
  fun i => if i=d then ⟨if right then 2*R else 0,by cases right <;> simp⟩ else port i

def cubeOffset (d : Axis) (j : PinchedIndex L R) (right : Bool) (i : Axis) : ℕ :=
  if right ∧ i=d then pinchedExtension j else 0

def chamberCubeVertex (d : Axis) (j : PinchedIndex L R) (side : Bool)
    (u : BoxVertex R) : RectangleVertex (chamberTop d j) :=
  fun i => ⟨(u i).val+cubeOffset d j side i,by
    have fit := (u i).isLt
    cases side <;> by_cases eq : i=d <;> simp [chamberTop,cubeOffset,eq] <;> omega⟩

theorem chamberCubeVertex_injective (d : Axis) (j : PinchedIndex L R) (side : Bool) :
    Function.Injective (chamberCubeVertex d j side) := by
  intro u v eq
  funext i
  apply Fin.ext
  exact Nat.add_right_cancel (congrArg Fin.val (congrFun eq i))

def chamberCubeBond (d : Axis) (j : PinchedIndex L R) (side : Bool) (b : BoxBond R) :
    RectangleBond (chamberTop d j) :=
  ⟨(b.val.1,chamberCubeVertex d j side b.val.2),by
    have fit := b.property
    cases side <;> by_cases eq : b.val.1=d <;>
      simp [chamberCubeVertex,chamberTop,cubeOffset,eq] at fit ⊢ <;> omega⟩

theorem chamberCubeBond_injective (d : Axis) (j : PinchedIndex L R) (side : Bool) :
    Function.Injective (chamberCubeBond d j side) := by
  intro u v eq
  apply Subtype.ext
  have pair := congrArg Subtype.val eq
  have axes : u.val.1 = v.val.1 := congrArg (fun z : Axis × RectangleVertex (chamberTop d j) => z.1) pair
  have vertices := congrArg (fun z : Axis × RectangleVertex (chamberTop d j) => z.2) pair
  exact Prod.ext axes (chamberCubeVertex_injective d j side vertices)

theorem chamberCubeBond_dst (d : Axis) (j : PinchedIndex L R) (side : Bool) (b : BoxBond R) :
    (rectangleGraph (chamberTop d j)).dst (chamberCubeBond d j side b) =
      chamberCubeVertex d j side ((boxGraph R).dst b) := by
  funext i
  apply Fin.ext
  rw [rectangleGraph_dst_val]
  by_cases eq : i=b.val.1
  · subst i
    simp [chamberCubeBond,chamberCubeVertex,boxGraph,Function.update_self]
    omega
  · simp [chamberCubeBond,chamberCubeVertex,boxGraph,Function.update_of_ne eq,eq]

def chamberCubeEmbedding (d : Axis) (j : PinchedIndex L R) (side : Bool) :
    (boxGraph R).Embedding (rectangleGraph (chamberTop d j)) where
  vertex := ⟨chamberCubeVertex d j side,chamberCubeVertex_injective d j side⟩
  edge := ⟨chamberCubeBond d j side,chamberCubeBond_injective d j side⟩
  src_eq _ := rfl
  dst_eq b := chamberCubeBond_dst d j side b

theorem chamberCubeVertex_port (d : Axis) (port : BoxVertex R) (j : PinchedIndex L R) (side : Bool) :
    chamberCubeVertex d j side (cubePort d port side) = chamberPort d port j side := by
  funext i
  apply Fin.ext
  cases side <;> by_cases eq : i=d <;> simp [chamberCubeVertex,cubeOffset,cubePort,chamberPort,chamberTop,eq]

def chamberSpineVertex (d : Axis) (j : PinchedIndex L R) (t : ℕ) (ht : t ≤ pinchedExtension j) :
    RectangleVertex (chamberTop d j) :=
  fun i => ⟨R+(if i=d then t else 0),by by_cases eq : i=d <;> simp [chamberTop,eq] <;> omega⟩

def chamberSpineBond (d : Axis) (j : PinchedIndex L R) (t : Fin (pinchedExtension j)) :
    RectangleBond (chamberTop d j) :=
  ⟨(d,chamberSpineVertex d j t.val t.isLt.le),by
    have fit := t.isLt
    simp [chamberTop,chamberSpineVertex]
    omega⟩

theorem chamberSpineBond_dst (d : Axis) (j : PinchedIndex L R) (t : Fin (pinchedExtension j)) :
    (rectangleGraph (chamberTop d j)).dst (chamberSpineBond d j t) =
      chamberSpineVertex d j (t.val+1) t.isLt := by
  funext i
  apply Fin.ext
  rw [rectangleGraph_dst_val]
  by_cases eq : i=d <;> simp [chamberSpineBond,chamberSpineVertex,eq,Nat.add_assoc]

private theorem chamberCubeVertex_center (d : Axis) (j : PinchedIndex L R) (side : Bool) :
    chamberCubeVertex d j side (cubeCenter R) =
      chamberSpineVertex d j (if side then pinchedExtension j else 0) (by cases side <;> simp) := by
  funext i
  apply Fin.ext
  cases side <;> by_cases eq : i=d <;> simp [chamberCubeVertex,cubeCenter,chamberSpineVertex,cubeOffset,eq]

private theorem chamberSpine_reach (d : Axis) (j : PinchedIndex L R)
    (ω : Finset (RectangleBond (chamberTop d j))) (openSpine : ∀ t, chamberSpineBond d j t ∈ ω) :
    Reach (rectangleGraph (chamberTop d j)) ω
      (chamberCubeVertex d j false (cubeCenter R)) (chamberCubeVertex d j true (cubeCenter R)) := by
  have route (n : ℕ) (bound : n ≤ pinchedExtension j) :
      Reach (rectangleGraph (chamberTop d j)) ω
        (chamberSpineVertex d j 0 (Nat.zero_le _)) (chamberSpineVertex d j n bound) := by
    induction n with
    | zero => exact .refl
    | succ n ih =>
      let t : Fin (pinchedExtension j) := ⟨n,bound⟩
      refine (ih t.isLt.le).tail ⟨chamberSpineBond d j t,openSpine t,Or.inl ⟨rfl,?_⟩⟩
      exact chamberSpineBond_dst d j t
  rw [chamberCubeVertex_center,chamberCubeVertex_center]
  exact route _ le_rfl

/-- Two free-arm factors and exactly one activity factor per extra
axial edge in this chamber. -/
theorem chamberPort_crossover_ge (d : Axis) (j : PinchedIndex L R) (port : BoxVertex R)
    {x q : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1) (hq : 0 ≤ q)
    (arms : ∀ side : Bool, q ≤ sourceCorrelation (boxGraph R) (fun _ => x) (cubeCenter R) (cubePort d port side)) :
    q^2*x^pinchedExtension j ≤ graphEvent (rectangleGraph (chamberTop d j)) (bondFromActivity (fun _ => x))
      (fun ω => Reach (rectangleGraph (chamberTop d j)) ω (chamberPort d port j false) (chamberPort d port j true)) := by
  let G := rectangleGraph (chamberTop d j)
  let p : RectangleBond (chamberTop d j) → ℝ := bondFromActivity (fun _ => x)
  have hp := bondFromActivity_mem (fun _ : RectangleBond (chamberTop d j) => x) (fun _ => ⟨hx,hx₁⟩)
  let E (t : Bool ⊕ Fin (pinchedExtension j)) (ω : Finset (RectangleBond (chamberTop d j))) : Prop :=
    match t with
    | .inl side => Reach (boxGraph R) ((chamberCubeEmbedding d j side).restrict ω) (cubeCenter R) (cubePort d port side)
    | .inr u => chamberSpineBond d j u ∈ ω
  let lo (t : Bool ⊕ Fin (pinchedExtension j)) : ℝ := t.elim (fun _ => q) (fun _ => x)
  have point (t : Bool ⊕ Fin (pinchedExtension j)) : lo t ≤ graphEvent G p (E t) := by
    cases t with
    | inl side =>
      have read := graphEvent_restrict_ge (chamberCubeEmbedding d j side) hp
        (fun ω => Reach (boxGraph R) ω (cubeCenter R) (cubePort d port side))
        (fun _ _ incl => reach_mono _ incl)
      exact ((arms side).trans_eq (sourceCorrelation_eq_fk_connected _ _ (fun _ => ⟨hx,hx₁⟩) _ _)).trans read
    | inr k =>
      have edge := graphEvent_occupied_ge_two_vertex G hp (chamberSpineBond d j k)
      have read : p (chamberSpineBond d j k)/(2-p (chamberSpineBond d j k)) = x := by
        have positive : 0 < 2-p (chamberSpineBond d j k) := by linarith [(hp (chamberSpineBond d j k)).2]
        apply (div_eq_iff positive.ne').mpr
        change 2*x/(1+x)=x*(2-2*x/(1+x))
        field_simp
        ring
      rw [read] at edge
      exact edge
  have increasing (t) (ω η : Finset (RectangleBond (chamberTop d j))) (incl : ω ⊆ η) : E t ω → E t η := by
    cases t with
    | inl side =>
      let e := chamberCubeEmbedding d j side
      exact reach_mono _ (fun b hb => (e.mem_restrict _ _).mpr (incl ((e.mem_restrict _ _).mp hb)))
    | inr k => exact fun hm => incl hm
  have prod : (∏ t, lo t) = q^2*x^pinchedExtension j := by simp [lo,Fintype.prod_sum_type]
  have weights : q^2*x^pinchedExtension j ≤ graphEvent G p (fun ω => ∀ t ∈ Finset.univ, E t ω) := by
    rw [← prod]
    have nonneg (t) : 0 ≤ lo t := by cases t <;> assumption
    exact (Finset.prod_le_prod₀ (fun t _ => nonneg t) (fun t _ => point t)).trans
      (graphEvent_all_ge_prod G hp Finset.univ E increasing)
  refine weights.trans (graphEvent_mono_event G hp ?_)
  intro ω event
  have reachLeft := reach_restrict_image (chamberCubeEmbedding d j false) ω (event (.inl false) (Finset.mem_univ _))
  have left := (componentOf_eq_iff_reach _ _ _ _).mp ((componentOf_eq_iff_reach _ _ _ _).mpr reachLeft).symm
  have right := reach_restrict_image (chamberCubeEmbedding d j true) ω (event (.inl true) (Finset.mem_univ _))
  have spine := chamberSpine_reach d j ω (fun u => event (.inr u) (Finset.mem_univ _))
  have move := left.trans (spine.trans right)
  change Reach G ω (chamberCubeVertex d j false (cubePort d port false))
    (chamberCubeVertex d j true (cubePort d port true)) at move
  simpa only [chamberCubeVertex_port] using move

theorem pinchedWitness3_fk_ge_of_cubeArms (d : Axis) (port : BoxVertex R)
    (hn : 0 < pinchedChamberCount L R) {x q : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1) (hq : 0 ≤ q)
    (arms : ∀ side : Bool, q ≤ sourceCorrelation (boxGraph R) (fun _ => x) (cubeCenter R) (cubePort d port side)) :
    q^(2*pinchedChamberCount L R)*x^(pinchedChamberCount L R+pinchedRemainder L R) ≤
      graphEvent (pinchedGraph3 (L:=L) d port) (bondFromActivity (fun _ => x)) (pinchedWitness3 d port) := by
  have bound := pinchedWitness3_fk_ge_of_floors (L:=L) d port (fun j => q^2*x^pinchedExtension j) hx hx₁
    (fun _ => by positivity) (fun j => chamberPort_crossover_ge d j port hx hx₁ hq arms)
  have power : (∏ j : PinchedIndex L R, x^pinchedExtension j) = x^pinchedRemainder L R := by
    rw [Finset.prod_eq_single (pinchedLast hn)]
    · rw [pinchedExtension_last]
    · intro j _ diff
      have nonlast : j.val+1 ≠ pinchedChamberCount L R := by
        intro atEnd
        apply diff
        apply Fin.ext
        change j.val = pinchedChamberCount L R-1
        omega
      simp [pinchedExtension,nonlast]
    · simp
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,← pow_mul,power] at bound
  simpa only [pow_add,mul_assoc,mul_left_comm,mul_comm] using bound

/-- Conditional finite-box readout on the cold side. The two central
arm lower bounds and the two critical row estimates are explicit inputs. -/
theorem pinchedWitness3_cold_of_centerRows (d : Axis) (port : BoxVertex R)
    (hn : 0 < pinchedChamberCount L R) (hR : 0 < R)
    {h a A B c q₀ : ℝ} (ha : 0 ≤ a) (hA : 0 < A) (hB : 0 ≤ B) (hq₀ : 0 ≤ q₀)
    (small : 48*A*c ≤ 1) (window : a*(R : ℝ)^2 ≤ c)
    (rows : ∀ s : BoxVertex R, ∑ z : BoxVertex R, graphNaturalCorrelation (boxGraph R) h s z ≤ A*(R : ℝ)^2)
    (squares : ∀ s : BoxVertex R, ∑ z : BoxVertex R, graphNaturalCorrelation (boxGraph R) h s z ^ 2 ≤ B*(R : ℝ))
    (centralArms : ∀ side : Bool, q₀ ≤ graphEvent (boxGraph R) (fun _ => naturalBondParameter h)
      (fun ω => Reach (boxGraph R) ω (cubeCenter R) (cubePort d port side))) :
    let x := naturalActivity (h-a)
    let q := q₀^2*Real.exp (-((81*(1+12*B)/4)*c^2))
    q^(2*pinchedChamberCount L R)*x^(pinchedChamberCount L R+pinchedRemainder L R) ≤
      graphEvent (pinchedGraph3 (L:=L) d port) (fun _ => naturalBondParameter (h-a)) (pinchedWitness3 d port) := by
  intro x q
  have xPos : 0 < x := naturalActivity_pos _
  have xCap : x ≤ 1 := (naturalActivity_lt_one _).le
  have qnonneg : 0 ≤ q := by unfold q; positivity
  have coldArms (side : Bool) : q ≤ sourceCorrelation (boxGraph R) (fun _ => x) (cubeCenter R) (cubePort d port side) := by
    have read := sourceCorrelation_eq_fk_connected (boxGraph R) (fun _ => x)
      (fun _ => ⟨xPos.le,xCap⟩) (cubeCenter R) (cubePort d port side)
    rw [read,show x = naturalActivity (h-a) from rfl,bondFromActivity_natural]
    exact boxEvent_cold_transfer_of_centerRows R hR ha hA hB small window rows squares
      (fun ω => Reach (boxGraph R) ω (cubeCenter R) (cubePort d port side)) hq₀ (centralArms side)
  have lower := pinchedWitness3_fk_ge_of_cubeArms d port hn xPos.le xCap qnonneg coldArms
  rw [show x = naturalActivity (h-a) from rfl,bondFromActivity_natural] at lower
  exact lower

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreePortCosts

-- P1 SOURCE PaperA.RelayChamberThreePortFloor block
/-
module

public import PaperA.RelayChamberThreeCubeExits

/-! The exact number of outgoing cube edges gives a shared two-face
port at the inverse-mass cost in O.1. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.Ising

theorem cubePorts_of_exitCoefficient {R : ℕ} {x a : ℝ} (hx : 0≤x) (hx₁ : x≤1)
    (amount : a≤cubeExitCoefficient x R) :
    ∀ d : Axis, ∃ port : BoxVertex R, ∀ b : Bool, a/(6*(2*(R:ℝ)+1)^2) ≤
      sourceCorrelation (boxGraph R) (fun _ => x) (cubeCenter R) (cubePort d port b) := by
  let N := 6*(2*(R:ℝ)+1)^2
  let μ := a/N
  let G (p : CubeExit R) := sourceCorrelation (boxGraph R) (fun _ => x) (cubeCenter R) p.2.2.val
  have npos : 0<N := by dsimp [N]; positivity
  have count : (Fintype.card (CubeExit R):ℝ)=N := by
    unfold N
    exact_mod_cast cubeExit_card R
  let p₀ : CubeExit R := ⟨0,false,⟨fun _ => 0,by simp⟩⟩
  have mean : (∑ _p : CubeExit R, μ)≤∑ p : CubeExit R, x*G p := by
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,count]
    change N*(a/N)≤cubeExitCoefficient x R
    rw [mul_comm,div_mul_cancel₀ _ npos.ne']
    exact amount
  obtain ⟨p,_,point⟩ := Finset.exists_le_of_sum_le ⟨p₀,Finset.mem_univ _⟩ mean
  have onePort : μ≤G p := point.trans
    (mul_le_of_le_one_left (sourceCorrelation_nonneg _ _ (fun _ => hx) _ _) hx₁)
  have read : cubePort p.1 p.2.2.val p.2.1=p.2.2.val := by
    funext j
    by_cases active : j=p.1
    · subst j
      apply Fin.ext
      simpa [cubePort] using p.2.2.property.symm
    · simp [cubePort,active]
  have twoPorts (b : Bool) : μ≤sourceCorrelation (boxGraph R) (fun _ => x) (cubeCenter R)
      (cubePort p.1 p.2.2.val b) := by
    by_cases eq : b=p.2.1
    · rwa [eq,read]
    · have boolean : ∀ u v : Bool, u≠v → u= !v := by decide
      have opposite := boolean b p.2.1 eq
      rw [opposite,cubePort_correlation_reflection,read]
      exact onePort
  intro d
  let rot := Equiv.swap p.1 d
  refine ⟨permBoxVertex R rot p.2.2.val,?_⟩
  intro b
  have rotation := cubePort_correlation_rotation x rot p.1 p.2.2.val b
  rw [show rot p.1=d by simp [rot]] at rotation
  rw [rotation]
  exact twoPorts b

theorem cubePorts_of_mass_cut {R : ℕ} (hR : 0<R) {x mass : ℝ} (hx : 0≤x) (hx₁ : x≤1)
    (cut : Real.exp (-(mass*((R:ℝ)+1)))≤cubeExitCoefficient x R) :
    ∀ d : Axis, ∃ port : BoxVertex R, ∀ b : Bool,
      Real.exp (-(7*Real.log ((R:ℝ)+1)+mass*((R:ℝ)+1)))≤
        sourceCorrelation (boxGraph R) (fun _ => x) (cubeCenter R) (cubePort d port b) := by
  let r := (R:ℝ)+1
  let N := 6*(2*(R:ℝ)+1)^2
  have rtwo : 2≤r := by
    have one : (1:ℝ)≤R := by exact_mod_cast hR
    dsimp [r]
    linarith
  have rpos : 0<r := by linarith
  have npos : 0<N := by dsimp [N]; positivity
  have size : N≤r^7 := by
    have low : 24≤r^5 := (by norm_num : (24:ℝ)≤2^5).trans (pow_le_pow_left₀ (by norm_num) rtwo 5)
    calc
      _ ≤ 6*(2*r)^2 := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact pow_le_pow_left₀ (by positivity) (by dsimp [r]; linarith) 2
      _ = 24*r^2 := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right low (sq_nonneg r)).trans_eq (by ring)
  have log : Real.log N≤7*Real.log r := by
    have h := Real.log_le_log npos size
    rw [Real.log_pow] at h
    simpa using h
  have scale : Real.exp (-(7*Real.log r+mass*r))≤Real.exp (-(mass*r))/N := by
    rw [← Real.exp_log npos,← Real.exp_sub]
    exact Real.exp_le_exp.mpr (by linarith)
  intro d
  obtain ⟨port,arms⟩ := cubePorts_of_exitCoefficient hx hx₁ cut d
  exact ⟨port,fun b => scale.trans (arms b)⟩

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreePortFloor

-- P1 SOURCE PaperA.RelayChamberThreePortMass block
/-
module

public import PaperA.RelayChamberThreeAxialTorusCut
public import PaperA.RelayChamberThreeFreeAxial
public import PaperA.RelayChamberThreePortFloor

/-! The three-dimensional inverse axial length gives the actual
finite cube's outgoing cut bound and its center-to-port lower bound. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.Ising
open PaperA.Ising.Torus (coordDistance cycleNorm coordDistance_self)

theorem cubeExitCoefficient_pos {x : ℝ} (hx : 0<x) (hx₁ : x≤1) (R : ℕ) :
    0<cubeExitCoefficient x R := by
  let v := cubeAxialPoint R 0 R le_rfl
  have top : (v (0:Axis)).val=(if true then 2*R else 0) := by
    change R+(if (0:Axis)=0 then R else 0)=2*R
    simp
    omega
  let p : CubeExit R := ⟨0,true,⟨v,top⟩⟩
  apply Finset.sum_pos'
  · intro j _
    exact mul_nonneg hx.le (sourceCorrelation_nonneg _ _ (fun _ => hx.le) _ _)
  · refine ⟨p,Finset.mem_univ _,?_⟩
    exact mul_pos hx ((pow_pos hx R).trans_le (cubeAxialPoint_power_le hx.le hx₁ R 0 R le_rfl))

theorem freeAxialCorrelation_le_of_uniform_torus {x α : ℝ} (hx : 0≤x) (hx₁ : x≤1) (R : ℕ)
    (d : Axis) (n : ℕ)
    (torus : ∀ (L : ℕ) [NeZero L], 2*(R+1)+1≤L → ∀ u v : Vertex L,
      sourceCorrelation (graph L) (fun _ => x) u v≤α^(coordDistance (u d) (v d)/(R+1))) :
    freeAxialCorrelation x d n≤α^(n/(R+1)) := by
  apply ciSup_le
  intro k
  let Q := n+k
  let L := 4*(Q+R+2)+5
  letI : NeZero L := ⟨by unfold L; omega⟩
  have fitBox : 2*Q+1≤L := by unfold L; omega
  have fitCut : 2*(R+1)+1≤L := by unfold L; omega
  let i := cubeEmbeddingOnTorus fitBox
  let u := i.vertex (cubeCenter Q)
  let v := i.vertex (cubeAxialPoint Q d n (by unfold Q; omega))
  have fromCube : freeAxialBox x d n k≤sourceCorrelation (graph L) (fun _ => x) u v :=
    sourceCorrelation_le_embedding i (fun _ => x) (fun _ => ⟨hx,hx₁⟩) _ _
  have dist : coordDistance (u d) (v d)=n := by
    have hu : (u d).val=Q := rfl
    have hv : (v d).val=Q+n := by change Q+(if d=d then n else 0)=_; rw [ite_eq_left rfl]
    have h : (u d)≤v d := (Fin.le_iff_val_le_val).mpr (by omega)
    have step : (v d-u d).val=n := by rw [Fin.sub_val_of_le h,hu,hv]; omega
    by_cases zero : n=0
    · have eq : u d=v d := Fin.ext (by omega)
      rw [eq,coordDistance_self,zero]
    · have nonzero : v d-u d≠0 := by
        intro bad
        rw [bad,Fin.val_zero] at step
        exact zero step.symm
      rw [coordDistance,cycleNorm,Fin.val_neg,ite_eq_right nonzero,step]
      have : 2*n<L := by unfold L Q; omega
      omega
  have finite := torus L fitCut u v
  rw [dist] at finite
  exact fromCube.trans finite

theorem freeAxialCorrelation_le_cube_power {x : ℝ} (hx : 0<x) (hx₁ : x≤1) (R : ℕ)
    (contract : cubeExitCoefficient x R<1) (d : Axis) (n : ℕ) :
    freeAxialCorrelation x d n≤(cubeExitCoefficient x R)^(n/(R+1)) :=
  freeAxialCorrelation_le_of_uniform_torus hx.le hx₁ R d n (fun L _ fits u v =>
    torus_axial_correlation_le_cube_power hx.le hx₁ R fits (cubeExitCoefficient_pos hx hx₁ R) contract d u v)

theorem cubeExitCoefficient_ge_freeAxialMass {x : ℝ} (hx : 0<x) (hx₁ : x≤1) (R : ℕ) :
    Real.exp (-(freeAxialMass x*((R:ℝ)+1)))≤cubeExitCoefficient x R := by
  let D := freeAxialData hx hx₁ 0
  let α := cubeExitCoefficient x R
  let k := R+1
  have kp : 0<k := by unfold k; omega
  have kr : 0<(k:ℝ) := by exact_mod_cast kp
  by_cases contract : α<1
  · have lower (n b : ℕ) : (D.g n)^b≤D.g (b*n) := by
      induction b with
      | zero =>
        rw [pow_zero,zero_mul]
        exact freeAxialCorrelation_power_le hx.le hx₁ 0 0
      | succ b ih =>
        rw [pow_succ,Nat.succ_mul]
        exact (mul_le_mul_of_nonneg_right ih (D.g_pos n).le).trans (D.association _ _)
    have slope : -Real.log α/(k:ℝ)≤freeAxialMass x := by
      unfold freeAxialMass StaticWinding.axialMass
      apply le_csInf
      · exact ⟨_,1,Set.mem_Ici.mpr le_rfl,rfl⟩
      · rintro _ ⟨n,hn,rfl⟩
        have np : 0<n := hn
        have nr : 0<(n:ℝ) := by exact_mod_cast np
        have up : D.g (k*n)≤α^n := by
          have h := freeAxialCorrelation_le_cube_power hx hx₁ R contract 0 (k*n)
          change D.g (k*n)≤α^((k*n)/k) at h
          have count : (k*n)/k=n := by rw [Nat.mul_comm k n,Nat.mul_div_left n kp]
          rwa [count] at h
        have compare := Real.log_le_log (pow_pos (D.g_pos n) k) ((lower n k).trans up)
        rw [Real.log_pow,Real.log_pow] at compare
        change -Real.log α/(k:ℝ)≤-Real.log (D.g n)/(n:ℝ)
        apply (div_le_div_iff₀ kr nr).mpr
        linarith only [compare]
    have e : Real.exp (-(freeAxialMass x*(k:ℝ)))≤α := by
      have apos : 0<α := cubeExitCoefficient_pos hx hx₁ R
      rw [← Real.exp_log apos]
      apply Real.exp_le_exp.mpr
      have h := (div_le_iff₀ kr).mp slope
      linarith only [h]
    simpa only [k,Nat.cast_add,Nat.cast_one] using e
  · exact (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (mul_nonneg (freeAxialMass_nonnegative hx hx₁) (by positivity)))).trans (le_of_not_gt contract)

theorem cubePorts_of_freeAxialMass {R : ℕ} (hR : 0<R) {x : ℝ} (hx : 0<x) (hx₁ : x≤1) :
    ∀ d : Axis, ∃ port : BoxVertex R, ∀ b : Bool,
      Real.exp (-(7*Real.log ((R:ℝ)+1)+freeAxialMass x*((R:ℝ)+1)))≤
        sourceCorrelation (boxGraph R) (fun _ => x) (cubeCenter R) (cubePort d port b) :=
  cubePorts_of_mass_cut hR hx.le hx₁ (cubeExitCoefficient_ge_freeAxialMass hx hx₁ R)

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreePortMass

-- P1 SOURCE PaperA.RelayChamberThreePortSymmetry block
/-
module

public import PaperA.RelayChamberThreePortCosts
public import PaperA.IsingCertificateTranslate

/-! Rotations of the native 3D cube and reflection across its central
axial plane give a common transverse offset on opposite port faces. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.Ising
variable {R : ℕ}

theorem boxGraph_dst_val (e : BoxBond R) (j : Axis) :
    ((boxGraph R).dst e j).val=(e.val.2 j).val+(if j=e.val.1 then 1 else 0) := by
  by_cases hit : j=e.val.1
  · subst j
    simp [boxGraph]
  · simp [boxGraph, Function.update_of_ne hit,hit]

def flipBoxVertex (b : Axis → Bool) (v : BoxVertex R) : BoxVertex R :=
  fun j => ⟨if b j then 2*R-(v j).val else (v j).val,by
    have := (v j).isLt
    split <;> omega⟩

theorem flipBoxVertex_involutive (b : Axis → Bool) : Function.Involutive (flipBoxVertex (R:=R) b) := by
  intro v
  funext j
  apply Fin.ext
  have := (v j).isLt
  by_cases h : b j=true
  · simp only [flipBoxVertex,h,ite_true]
    omega
  · simp [flipBoxVertex,h]

def flipBoxEdge (b : Axis → Bool) (e : BoxBond R) : BoxBond R :=
  ⟨(e.val.1,if b e.val.1 then flipBoxVertex b ((boxGraph R).dst e) else flipBoxVertex b e.val.2),by
    have he := e.property
    by_cases h : b e.val.1=true
    · simp [h,flipBoxVertex,boxGraph_dst_val]
      omega
    · simp [h,flipBoxVertex]
      exact he⟩

private theorem flipBoxEdge_src (b : Axis → Bool) (e : BoxBond R) :
    (boxGraph R).src (flipBoxEdge b e)=if b e.val.1 then
      flipBoxVertex b ((boxGraph R).dst e) else flipBoxVertex b ((boxGraph R).src e) := rfl

private theorem flipBoxEdge_dst (b : Axis → Bool) (e : BoxBond R) :
    (boxGraph R).dst (flipBoxEdge b e)=if b e.val.1 then
      flipBoxVertex b ((boxGraph R).src e) else flipBoxVertex b ((boxGraph R).dst e) := by
  funext j
  apply Fin.ext
  rw [boxGraph_dst_val]
  change (((boxGraph R).src (flipBoxEdge b e)) j).val+(if j=e.val.1 then 1 else 0)=_
  rw [flipBoxEdge_src]
  by_cases hd : b e.val.1=true <;> by_cases hj : j=e.val.1
  · subst j
    have h := e.property
    simp [hd,flipBoxVertex,boxGraph,Function.update_self]
    omega
  · simp [hd,flipBoxVertex,boxGraph,Function.update_of_ne hj,hj]
  · subst j
    simp [hd,flipBoxVertex,boxGraph]
  · simp [hd,flipBoxVertex,boxGraph,Function.update_of_ne hj,hj]

theorem flipBoxEdge_involutive (b : Axis → Bool) : Function.Involutive (flipBoxEdge (R:=R) b) := by
  intro e
  refine Subtype.ext (Prod.ext rfl ?_)
  change (boxGraph R).src (flipBoxEdge b (flipBoxEdge b e))=(boxGraph R).src e
  rw [flipBoxEdge_src,show (flipBoxEdge b e).val.1=e.val.1 from rfl,flipBoxEdge_dst,flipBoxEdge_src]
  by_cases h : b e.val.1=true <;> simpa [h] using
    flipBoxVertex_involutive b ((boxGraph R).src e)

def flipCube (R : ℕ) (b : Axis → Bool) : GraphRelabel (boxGraph R) (boxGraph R) where
  vertex := (flipBoxVertex_involutive b).toPerm (flipBoxVertex b)
  edge := (flipBoxEdge_involutive b).toPerm (flipBoxEdge b)
  ends e := by
    by_cases h : b e.val.1=true
    · exact .inr ⟨(flipBoxEdge_src b e).trans (ite_eq_left h),(flipBoxEdge_dst b e).trans (ite_eq_left h)⟩
    · exact .inl ⟨(flipBoxEdge_src b e).trans (ite_eq_right h),(flipBoxEdge_dst b e).trans (ite_eq_right h)⟩

def permBoxVertex (R : ℕ) (p : Equiv.Perm Axis) : Equiv.Perm (BoxVertex R) where
  toFun v := v ∘ p.symm
  invFun v := v ∘ p
  left_inv v := by ext j; simp
  right_inv v := by ext j; simp

@[simp] theorem permBoxVertex_apply (p : Equiv.Perm Axis) (v : BoxVertex R) (j : Axis) :
    permBoxVertex R p v j = v (p.symm j) := rfl

def permBoxEdge (R : ℕ) (p : Equiv.Perm Axis) : Equiv.Perm (BoxBond R) where
  toFun e := ⟨(p e.val.1,permBoxVertex R p e.val.2),by simpa using e.property⟩
  invFun e := ⟨(p.symm e.val.1,permBoxVertex R p.symm e.val.2),by simpa using e.property⟩
  left_inv e := Subtype.ext (Prod.ext (p.symm_apply_apply _) (by ext j; simp))
  right_inv e := Subtype.ext (Prod.ext (p.apply_symm_apply _) (by ext j; simp))

def permCube (R : ℕ) (p : Equiv.Perm Axis) : GraphRelabel (boxGraph R) (boxGraph R) where
  vertex := permBoxVertex R p
  edge := permBoxEdge R p
  ends e := .inl ⟨rfl,by
    funext j
    apply Fin.ext
    rw [boxGraph_dst_val]
    change (e.val.2 (p.symm j)).val+(if j=p e.val.1 then 1 else 0)=
      ((boxGraph R).dst e (p.symm j)).val
    rw [boxGraph_dst_val]
    have h : p.symm j=e.val.1 ↔ j=p e.val.1 := by
      constructor
      · intro same
        simpa using congrArg p same
      · rintro rfl
        simp
    simp only [h]⟩

theorem cubeCorrelation_relabel (x : ℝ) (P : GraphRelabel (boxGraph R) (boxGraph R)) (u v : BoxVertex R) :
    sourceCorrelation (boxGraph R) (fun _ => x) (P.vertex u) (P.vertex v)=
      sourceCorrelation (boxGraph R) (fun _ => x) u v := by
  have h := P.sourceCorrelationOn_map (fun _ => x) Finset.univ u v
  rw [Finset.map_univ_equiv,sourceCorrelationOn_univ,sourceCorrelationOn_univ] at h
  exact h

theorem cubePort_correlation_reflection (x : ℝ) (d : Axis) (port : BoxVertex R) (side : Bool) :
    sourceCorrelation (boxGraph R) (fun _ => x) (cubeCenter R) (cubePort d port (!side))=
      sourceCorrelation (boxGraph R) (fun _ => x) (cubeCenter R) (cubePort d port side) := by
  let P := flipCube R (fun j => decide (j=d))
  have center : P.vertex (cubeCenter R)=cubeCenter R := by
    funext j
    apply Fin.ext
    change (flipBoxVertex (fun j => decide (j=d)) (cubeCenter R) j).val=R
    by_cases h : j=d <;> simp [flipBoxVertex,cubeCenter,h] <;> omega
  have target : P.vertex (cubePort d port side)=cubePort d port (!side) := by
    funext j
    apply Fin.ext
    change (flipBoxVertex (fun j => decide (j=d)) (cubePort d port side) j).val=_
    by_cases h : j=d
    · subst j
      cases side <;> simp [flipBoxVertex,cubePort]
    · simp [flipBoxVertex,cubePort,h]
  have eq := cubeCorrelation_relabel x P (cubeCenter R) (cubePort d port side)
  rwa [center,target] at eq

theorem cubePort_correlation_rotation (x : ℝ) (p : Equiv.Perm Axis) (d : Axis) (port : BoxVertex R) (b : Bool) :
    sourceCorrelation (boxGraph R) (fun _ => x) (cubeCenter R) (cubePort (p d) (permBoxVertex R p port) b)=
      sourceCorrelation (boxGraph R) (fun _ => x) (cubeCenter R) (cubePort d port b) := by
  let P := permCube R p
  have center : P.vertex (cubeCenter R)=cubeCenter R := rfl
  have target : P.vertex (cubePort d port b)=cubePort (p d) (permBoxVertex R p port) b := by
    funext j
    change cubePort d port b (p.symm j)=cubePort (p d) (permBoxVertex R p port) b j
    by_cases h : j=p d
    · subst j
      simp [cubePort]
    · have off : p.symm j≠d := fun eq => h (by simpa using congrArg p eq)
      simp [cubePort,h,off]
  have eq := cubeCorrelation_relabel x P (cubeCenter R) (cubePort d port b)
  rwa [center,target] at eq

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreePortSymmetry

-- P1 SOURCE PaperA.RelayChamberThreeProjection block
/-
module

public import PaperA.RelayChamberThreeGeometry
public import PaperA.TorusMembraneBasis

/-! Read the winding and membrane coefficients of the periodic word
projection in dimension three. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical BigOperators Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK
open Tile

variable {L : ℕ} [NeZero L]

private def normalizedTile : Tile L → Tile L
  | vertex _ => vertex 0
  | edge _ => edge closingCoordinate

private def normalizedWord : {n : ℕ} → Word L n → Word L n
  | 0, w => w
  | _+1, (a,w) => (normalizedTile a,normalizedWord w)

private def verticesAtOrigin : {n : ℕ} → Word L n → Prop
  | 0, _ => True
  | _+1, (vertex x,w) => x = 0 ∧ verticesAtOrigin w
  | _+1, (edge _,w) => verticesAtOrigin w

private theorem normalizedWord_idem {n : ℕ} (w : Word L n) :
    normalizedWord (normalizedWord w) = normalizedWord w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,w⟩ := w
    cases a <;> simp [normalizedWord,normalizedTile,ih]

private theorem normalizedWord_origin {n : ℕ} (w : Word L n) :
    verticesAtOrigin (normalizedWord w) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    obtain ⟨a,w⟩ := w
    cases a <;> simp [normalizedWord,normalizedTile,verticesAtOrigin,ih]

private theorem normalizedWord_degree {n : ℕ} (w : Word L n) :
    degree (normalizedWord w) = degree w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,w⟩ := w
    cases a <;> simp [normalizedWord,normalizedTile,degree,ih]

private theorem closingCoordinate_last : (closingCoordinate (L:=L)).val+1 = L := by
  have pos := Nat.pos_of_ne_zero (NeZero.ne L)
  change L-1+1=L
  omega

private theorem normalizedWord_closing {n : ℕ} (w : Word L n) :
    usesClosingEdges (normalizedWord w) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    obtain ⟨a,w⟩ := w
    cases a <;> simp [normalizedWord,normalizedTile,usesClosingEdges,closingCoordinate_last,ih]

private theorem fullSweep_coefficient {n : ℕ} (c : Chain (Word L n)) (a : Tile L)
    (w : Word L n) :
    sweep 0 L c (a,w) = match a with
      | vertex _ => 0
      | edge _ => c w := by
  rw [sweep,LinearMap.sum_apply,Finset.sum_apply']
  cases a with
  | vertex x => simp [cons_coefficient (n:=n)]
  | edge x =>
    simp only [zero_add,cons_coefficient (n:=n),Tile.edge.injEq]
    rw [Finset.sum_eq_single x.val]
    · simp
    · intro j hj hne
      have off : (j : Fin L) ≠ x := by
        intro eq
        have h := congrArg Fin.val eq
        exact hne (by simpa [Fin.val_natCast,Nat.mod_eq_of_lt (Finset.mem_range.mp hj)] using h)
      simp [off]
    · intro none
      exact (none (Finset.mem_range.mpr x.isLt)).elim

private theorem torusP_atom_coefficient {n : ℕ} (v w : Word L n) :
    torusP n (atom v) w =
      if usesClosingEdges v ∧ normalizedWord v = normalizedWord w ∧ verticesAtOrigin w
      then 1 else 0 := by
  induction n with
  | zero =>
    cases v
    cases w
    simp [torusP,atom,normalizedWord,usesClosingEdges,verticesAtOrigin]
  | succ n ih =>
    obtain ⟨a,v⟩ := v
    obtain ⟨b,w⟩ := w
    rw [← cons_atom (n:=n) a v,p_cons]
    cases a with
    | vertex x =>
      cases b with
      | vertex y =>
        by_cases hy : y = 0
        · subst y
          simp [circleP,cons_coefficient (n:=n),ih,normalizedWord,normalizedTile,usesClosingEdges,
            verticesAtOrigin]
        · simp [circleP,cons_coefficient (n:=n),normalizedWord,normalizedTile,usesClosingEdges,
            verticesAtOrigin,hy,Ne.symm hy]
      | edge y =>
        simp [circleP,cons_coefficient (n:=n),normalizedWord,normalizedTile,usesClosingEdges,
          verticesAtOrigin]
    | edge x =>
      by_cases last : x.val+1=L <;> cases b <;>
        simp [circleP,last,fullSweep_coefficient (n:=n),ih,normalizedWord,normalizedTile,
          usesClosingEdges,verticesAtOrigin]

private theorem torusP_coefficient_normalized {n : ℕ} (c : Chain (Word L n)) (w : Word L n) :
    torusP n c w = if verticesAtOrigin w then torusP n c (normalizedWord w) else 0 := by
  rw [← expand_atoms c]
  simp only [map_sum,Finset.sum_apply',map_smul,Finsupp.smul_apply]
  by_cases origin : verticesAtOrigin w
  · rw [ite_eq_left origin]
    apply Finset.sum_congr rfl
    intro v _
    rw [torusP_atom_coefficient,torusP_atom_coefficient (n:=n) v (normalizedWord w)]
    simp [origin,normalizedWord_idem,normalizedWord_origin]
  · rw [ite_eq_right origin]
    apply Finset.sum_eq_zero
    intro v _
    simp [torusP_atom_coefficient,origin]

private theorem torusP_eq_zero_of_normalized {q : ℕ} (c : Chain (Word L 3)) (hc : c ∈ grade q)
    (vanish : ∀ w : Word L 3, degree w = q → torusP 3 c (normalizedWord w) = 0) :
    torusP 3 c = 0 := by
  ext w
  change torusP 3 c w = 0
  by_cases gradeW : degree w = q
  · simp [torusP_coefficient_normalized c w,vanish w gradeW]
  · exact Finsupp.notMem_support_iff.mp
      (fun hw => gradeW ((torusP_grade hc) hw))

def windingRepresentative (L : ℕ) [NeZero L] (i : Axis) : Word L 3 :=
  bondWord (i,fun j => if j = i then closingCoordinate else 0)

def sheetRepresentative (L : ℕ) [NeZero L] (normal : Axis) : Word L 3 :=
  plaquetteWord (normal,fun j => if j = normal then 0 else closingCoordinate)

private theorem normalized_bondWord (b : Bond L) :
    normalizedWord (bondWord b) = windingRepresentative L b.1 := by
  obtain ⟨j,x⟩ := b
  fin_cases j <;> rfl

private theorem normalized_plaquetteWord (p : Plaquette L) :
    normalizedWord (plaquetteWord p) = sheetRepresentative L p.1 := by
  obtain ⟨j,x⟩ := p
  fin_cases j <;> rfl

private theorem windingRepresentative_injective : Function.Injective (windingRepresentative L) := by
  intro i j eq
  exact congrArg Prod.fst (bondWord_injective eq)

private theorem sheetRepresentative_injective : Function.Injective (sheetRepresentative L) := by
  intro i j eq
  exact congrArg Prod.fst (plaquetteWord_injective eq)

/-- The three periodic cut parities of an edge chain. -/
def winding (L : ℕ) [NeZero L] : Chain (Word L 3) →ₗ[Bit] Bits Axis :=
  LinearMap.pi fun i => (Finsupp.lapply (windingRepresentative L i)).comp (torusP 3)

/-- The three periodic sheet coefficients of a two-chain. -/
def sheetCoordinates (L : ℕ) [NeZero L] : Chain (Word L 3) →ₗ[Bit] Bits Axis :=
  LinearMap.pi fun i => (Finsupp.lapply (sheetRepresentative L i)).comp (torusP 3)

theorem winding_bond (b : Bond L) (i : Axis) :
    winding L (atom (bondWord b)) i =
      if b.1 = i ∧ (b.2 b.1).val+1=L then 1 else 0 := by
  have last : usesClosingEdges (bondWord b) ↔ (b.2 b.1).val+1=L := by
    obtain ⟨j,x⟩ := b
    fin_cases j <;> simp [bondWord,edgeTile,usesClosingEdges]
  have closing : normalizedWord (windingRepresentative L i) = windingRepresentative L i := by
    exact normalized_bondWord (i,fun j => if j = i then closingCoordinate else 0)
  have anchor : verticesAtOrigin (windingRepresentative L i) := by
    rw [← closing]
    exact normalizedWord_origin _
  have orient : windingRepresentative L b.1 = windingRepresentative L i ↔ b.1 = i :=
    windingRepresentative_injective.eq_iff
  change torusP 3 (atom (bondWord b)) (windingRepresentative L i) = _
  rw [torusP_atom_coefficient,normalized_bondWord,closing]
  simp [last,anchor,orient,and_comm]

theorem winding_zero_iff_projection_zero {c : Chain (Word L 3)} (hc : c ∈ grade 1) :
    winding L c = 0 ↔ torusP 3 c = 0 := by
  constructor
  · intro hn
    apply torusP_eq_zero_of_normalized c hc
    intro w hw
    obtain ⟨b,rfl⟩ := exists_bondWord_of_degree_one hw
    rw [normalized_bondWord]
    exact congrFun hn b.1
  · intro hn
    funext j
    change torusP 3 c (windingRepresentative L j) = 0
    rw [hn]
    rfl

theorem sheetCoordinates_zero_iff_projection_zero {c : Chain (Word L 3)} (hc : c ∈ grade 2) :
    sheetCoordinates L c = 0 ↔ torusP 3 c = 0 := by
  constructor
  · intro hn
    apply torusP_eq_zero_of_normalized c hc
    intro w hw
    obtain ⟨p,rfl⟩ := exists_plaquetteWord_of_degree_two hw
    rw [normalized_plaquetteWord]
    exact congrFun hn p.1
  · intro hn
    funext j
    change torusP 3 c (sheetRepresentative L j) = 0
    rw [hn]
    rfl

/-- The oriented coordinate sheet after taking the periodic projection. -/
def sheetCycle (L : ℕ) [NeZero L] (i : Axis) : Chain (Word L 3) :=
  torusP 3 (atom (sheetRepresentative L i))

theorem sheetCycle_grade (i : Axis) : sheetCycle L i ∈ grade 2 :=
  torusP_grade (by simpa only [sheetRepresentative,plaquetteWord_degree] using grade_atom (sheetRepresentative L i))

theorem sheetCycle_closed (i : Axis) : d 3 (sheetCycle L i) = 0 :=
  torusP_cycle _ _

theorem sheetCycle_coordinates (i : Axis) :
    sheetCoordinates L (sheetCycle L i) = Pi.single i 1 := by
  have canon (j : Axis) : normalizedWord (sheetRepresentative L j) = sheetRepresentative L j :=
    normalized_plaquetteWord (j,fun k => if k = j then 0 else closingCoordinate)
  have anchor (j : Axis) : verticesAtOrigin (sheetRepresentative L j) := by
    rw [← canon j]
    exact normalizedWord_origin _
  have close : usesClosingEdges (sheetRepresentative L i) := by
    rw [← canon i]
    exact normalizedWord_closing _
  funext j
  change torusP 3 (torusP 3 (atom (sheetRepresentative L i))) (sheetRepresentative L j) = (Pi.single i (1 : Bit) : Bits Axis) j
  rw [torusP_idempotent,torusP_atom_coefficient,canon,canon]
  simp [close,anchor,sheetRepresentative_injective.eq_iff,Pi.single_apply,eq_comm]

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreeProjection

-- P1 SOURCE PaperA.RelayChamberThreeRecordCover block
/-
module

public import PaperA.RelayChamberThreeLocalWords
public import PaperA.RelayChamberConeTracks
public import PaperA.RelayChamberNativeRecords
public import PaperA.RelayChamberConnectedSets

/-! The three-dimensional chamber residual is confined to three small
connected vertex sets. Their counting uses the native bond labels. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.Ising PaperA.Ising.StaticWinding
open PaperA.Relay.Tube Tile

variable {L : ℕ} [NeZero L]

def nativeAdjacent (u v : Vertex L) : Prop := ∃ b : Bond L, OrientedEnds (graph L) b u v

private theorem adjacent_from_track {u v : Vertex L} (h : chamberTrackAdjacent u v) : nativeAdjacent u v := by
  obtain ⟨i,same,step⟩ := h
  rcases step with fwd | back
  · have eq : v = shift u i := by
      funext j
      by_cases yes : j=i
      · subst j
        simp [shift,fwd]
      · simp [shift,yes,same j yes]
    exact ⟨(i,u),.inl ⟨rfl,eq.symm⟩⟩
  · have eq : u = shift v i := by
      funext j
      by_cases yes : j=i
      · subst j
        simp [shift,back]
      · simp [shift,yes,(same j yes).symm]
    exact ⟨(i,v),.inr ⟨rfl,eq.symm⟩⟩

structure ConnectedRecordBox (L : ℕ) [NeZero L] (K : ℕ) where
  vertices : Finset (Vertex L)
  root : Vertex L
  root_mem : root ∈ vertices
  small : vertices.card ≤ K
  connected : ∀ v ∈ vertices, Relation.ReflTransGen
    (fun u v => u ∈ vertices ∧ v ∈ vertices ∧ nativeAdjacent u v) root v

private def connectedTrack (B : Axis → Arc L) (x : Vertex L) (R : ℕ)
    (inside : insideWord B (vertexWord x)) (width : ∀ i, (B i).width ≤ R) :
    ConnectedRecordBox L (3*(R+1)+1) := by
  refine ⟨chamberConeTrack B x,x,chamberConeTrack_self B x,?_,?_⟩
  · exact chamberConeTrack_card_le B x R
      (fun i => ((vertexWord_inside.mp inside) i).trans (width i))
  · intro v hv
    exact Relation.ReflTransGen.mono (fun _ _ h => ⟨h.1,h.2.1,adjacent_from_track h.2.2⟩) _ _
      (chamberConeTrack_connected B x v hv)

private def widenBox {K H : ℕ} (C : ConnectedRecordBox L K) (size : K ≤ H) : ConnectedRecordBox L H :=
  ⟨C.vertices,C.root,C.root_mem,C.small.trans size,C.connected⟩

private def emptyRecordBox (K : ℕ) (size : 1 ≤ K) : ConnectedRecordBox L K :=
  ⟨{0},0,by simp,by simpa using size,fun u hu => (Finset.mem_singleton.mp hu).symm ▸ Relation.ReflTransGen.refl⟩

private def joinBoxes {K H : ℕ} (P : ConnectedRecordBox L K) (Q : ConnectedRecordBox L H)
    (near : nativeAdjacent P.root Q.root) : ConnectedRecordBox L (K+H) := by
  let U := P.vertices ∪ Q.vertices
  have lp : P.vertices ⊆ U := Finset.subset_union_left
  have rq : Q.vertices ⊆ U := Finset.subset_union_right
  let adjacent (u v : Vertex L) := u ∈ U ∧ v ∈ U ∧ nativeAdjacent u v
  have lmap (u v : Vertex L) (h : u ∈ P.vertices ∧ v ∈ P.vertices ∧ nativeAdjacent u v) : adjacent u v :=
    ⟨lp h.1,lp h.2.1,h.2.2⟩
  have rmap (u v : Vertex L) (h : u ∈ Q.vertices ∧ v ∈ Q.vertices ∧ nativeAdjacent u v) : adjacent u v :=
    ⟨rq h.1,rq h.2.1,h.2.2⟩
  have cross : Relation.ReflTransGen adjacent P.root Q.root := .single ⟨lp P.root_mem,rq Q.root_mem,near⟩
  refine ⟨U,P.root,lp P.root_mem,(Finset.card_union_le _ _).trans (Nat.add_le_add P.small Q.small),?_⟩
  intro v hv
  rcases Finset.mem_union.mp hv with left | right
  · exact Relation.ReflTransGen.mono lmap _ _ (P.connected v left)
  · exact cross.trans (Relation.ReflTransGen.mono rmap _ _ (Q.connected v right))

private theorem corner_three (t : Axis → Tile L) (p : Vertex L) :
    chamberWordCorner (t 0,t 1,t 2,()) p ↔ ∀ i, chamberTileCorner (p i) (t i) := by
  change (chamberTileCorner (p 0) (t 0) ∧ chamberTileCorner (p 1) (t 1) ∧
    chamberTileCorner (p 2) (t 2) ∧ True) ↔ _
  constructor
  · intro hm i
    fin_cases i
    · exact hm.1
    · exact hm.2.1
    · exact hm.2.2.1
  · intro hm
    exact ⟨hm 0,hm 1,hm 2,trivial⟩

private theorem corner_vertex {u p : Vertex L} (corner : chamberWordCorner (vertexWord u) p) : p = u :=
  funext ((corner_three (fun i => vertex (u i)) p).mp corner)

private theorem corner_bond (b : Bond L) (p : Vertex L) :
    chamberWordCorner (bondWord b) p ↔ p = (graph L).src b ∨ p = (graph L).dst b := by
  rw [bondWord,corner_three]
  change (∀ i, chamberTileCorner (p i) (edgeTile b.2 b.1 i)) ↔ p=b.2 ∨ p=shift b.2 b.1
  constructor
  · intro each
    have ends : p b.1 = b.2 b.1 ∨ p b.1 = b.2 b.1+1 := by
      simpa only [edgeTile,eq_self,ite_true,chamberTileCorner] using each b.1
    have fixed (i : Axis) (hi : i≠b.1) : p i = b.2 i := by
      simpa only [edgeTile,hi,ite_false,chamberTileCorner] using each i
    rcases ends with same | next
    · left
      funext i
      by_cases eq : i=b.1
      · subst i
        exact same
      · exact fixed i eq
    · right
      funext i
      by_cases eq : i=b.1
      · subst i
        simpa [shift] using next
      · simpa [shift,eq] using fixed i eq
  · rintro (rfl | rfl) i <;> by_cases eq : i=b.1 <;> simp [edgeTile,shift,eq,chamberTileCorner]

private theorem boundary_corner {n : ℕ} {w v : Word L n} {p : Fin n → Fin L}
    (term : v ∈ (d n (atom w)).support) (corner : chamberWordCorner v p) :
    chamberWordCorner w p := by
  induction n with
  | zero => trivial
  | succ n ih =>
    obtain ⟨a,w⟩ := w
    rw [← cons_atom (n:=n) a w] at term
    cases a with
    | vertex x =>
      rw [d_vertex] at term
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support term)
      exact ⟨corner.1,ih hz corner.2⟩
    | edge x =>
      rw [d_edge] at term
      rcases Finset.mem_union.mp (Finsupp.support_add term) with first | last
      · rcases Finset.mem_union.mp (Finsupp.support_add first) with boundary | twin
        · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support boundary)
          exact ⟨corner.1,ih hz corner.2⟩
        · rw [cons_atom] at twin
          have eq := Finset.mem_singleton.mp (Finsupp.support_single_subset twin)
          subst v
          exact ⟨Or.inl corner.1,corner.2⟩
      · rw [cons_atom] at last
        have eq := Finset.mem_singleton.mp (Finsupp.support_single_subset last)
        subst v
        exact ⟨Or.inr corner.1,corner.2⟩

private theorem boundary_from_list {n : ℕ} {l : List (Word L n)} {w : Word L n}
    (mem : w ∈ (d n (chamberCellSum l)).support) : ∃ z ∈ l, w ∈ (d n (atom z)).support := by
  induction l with
  | nil => simp [chamberCellSum] at mem
  | cons z l ih =>
    rw [chamberCellSum,map_add] at mem
    rcases Finset.mem_union.mp (Finsupp.support_add mem) with head | tail
    · exact ⟨z,List.mem_cons_self,head⟩
    · obtain ⟨v,hv,term⟩ := ih tail
      exact ⟨v,List.mem_cons_of_mem _ hv,term⟩

private theorem vertex_track_bond (B : Axis → Arc L) (u : Vertex L) (e : Bond L)
    (inCone : bondWord e ∈ (cone B (atom (vertexWord u))).support) :
    e ∈ chamberContainerBonds (graph L) (chamberConeTrack B u) := by
  rw [← chamberConeCells_sum] at inCone
  have place (p : Vertex L) (corner : chamberWordCorner (bondWord e) p) : p ∈ chamberConeTrack B u := by
    obtain ⟨x,origin,m⟩ := chamberConeCells_corners_in_tracks B (chamberCellSum_mem_list inCone) corner
    rwa [corner_vertex origin] at m
  exact chamberConnectedSet_bond_mem (place _ ((corner_bond e _).mpr (.inl rfl)))
    (place _ ((corner_bond e _).mpr (.inr rfl)))

private theorem strip_track_bond (B : Axis → Arc L) (e f : Bond L) (k : ℕ)
    (onBoundary : bondWord f ∈ (d 3 (chamberCellSum ((chamberConeCells B (bondWord e)).take k))).support) :
    f ∈ chamberContainerBonds (graph L) (chamberConeTrack B ((graph L).src e) ∪ chamberConeTrack B ((graph L).dst e)) := by
  obtain ⟨z,onList,hf⟩ := boundary_from_list onBoundary
  have place (p : Vertex L) (corner : chamberWordCorner (bondWord f) p) :
      p ∈ chamberConeTrack B ((graph L).src e) ∪ chamberConeTrack B ((graph L).dst e) := by
    obtain ⟨x,origin,m⟩ := chamberConeCells_corners_in_tracks B (List.mem_of_mem_take onList) (boundary_corner hf corner)
    rcases (corner_bond e x).mp origin with left | right
    · exact Finset.mem_union.mpr (.inl (left ▸ m))
    · exact Finset.mem_union.mpr (.inr (right ▸ m))
  exact chamberConnectedSet_bond_mem (place _ ((corner_bond f _).mpr (.inl rfl)))
    (place _ ((corner_bond f _).mpr (.inr rfl)))

/-- At every local filling slot, three connected sets suffice to cover the
extra physical bonds. Each set has at most (6R+8) vertices. -/
theorem chamberPlaquetteWord_prefix_connected_cover (B : Axis → Arc L) (A : Finset (Bond L))
    (closed : even (graph L) (edgeBits A)) (localBond : ∀ b ∈ A, insideWord B (bondWord b))
    (R : ℕ) (width : ∀ i, (B i).width ≤ R) (t : ℕ) :
    ∃ C : Fin 3 → ConnectedRecordBox L (6*R+8),
      ∀ e ∈ (plaquetteTrace ((chamberPlaquetteWord B A closed).take t)).support \ A,
        ∃ j, e ∈ chamberContainerBonds (graph L) (C j).vertices := by
  obtain ⟨paths,active,pathForm,activeForm,outside⟩ := chamberPlaquetteWord_prefix_residual B A closed localBond t
  let dummy : ConnectedRecordBox L (6*R+8) := emptyRecordBox _ (by omega)
  have pathCarrier : ∃ P Q : ConnectedRecordBox L (6*R+8), ∀ e : Bond L, bondWord e ∈ paths.support →
      e ∈ chamberContainerBonds (graph L) P.vertices ∨ e ∈ chamberContainerBonds (graph L) Q.vertices := by
    rcases pathForm with eq | ⟨a,b,ha,hb,eq⟩
    · exact ⟨dummy,dummy,fun e he => by simp [eq] at he⟩
    · let P := widenBox (connectedTrack B a R ha width) (show 3*(R+1)+1 ≤ 6*R+8 by omega)
      let Q := widenBox (connectedTrack B b R hb width) (show 3*(R+1)+1 ≤ 6*R+8 by omega)
      refine ⟨P,Q,?_⟩
      intro e he
      rw [eq] at he
      exact (Finset.mem_union.mp (Finsupp.support_add he)).imp (vertex_track_bond B a e) (vertex_track_bond B b e)
  have activeCarrier : ∃ P : ConnectedRecordBox L (6*R+8), ∀ e : Bond L, bondWord e ∈ active.support →
      e ∈ chamberContainerBonds (graph L) P.vertices := by
    rcases activeForm with eq | ⟨b,hb,k,eq⟩
    · exact ⟨dummy,fun e he => by simp [eq] at he⟩
    · have h := edge_inside_endpoints (localBond b hb)
      let P := connectedTrack B ((graph L).src b) R h.1 width
      let Q := connectedTrack B ((graph L).dst b) R h.2 width
      let pair := joinBoxes P Q ⟨b,.inl ⟨rfl,rfl⟩⟩
      refine ⟨widenBox pair (by omega),?_⟩
      intro e he
      rw [eq] at he
      exact strip_track_bond B b e k he
  obtain ⟨P,Q,pathsInside⟩ := pathCarrier
  obtain ⟨S,stripInside⟩ := activeCarrier
  refine ⟨![P,Q,S],?_⟩
  intro e he
  rcases Finset.mem_union.mp (Finsupp.support_add (outside e he)) with path | strip
  · rcases pathsInside e path with first | second
    · exact ⟨0,first⟩
    · exact ⟨1,second⟩
  · exact ⟨2,stripInside e strip⟩

/-- Eight codes suffice for the six signed coordinate steps. The
two extra codes give idle steps. -/
def recordStep3 (x : Vertex L) (code : Fin 8) : Vertex L :=
  let step := chamberRecordDirection code
  if valid : step.1.val < 3 then
    let i : Axis := ⟨step.1.val,valid⟩
    if step.2 then shift x i else fun j => if j=i then x j-1 else x j
  else x

theorem nativeAdjacent_symm (u v : Vertex L) (near : nativeAdjacent u v) : nativeAdjacent v u := by
  obtain ⟨e,ends⟩ := near
  exact ⟨e,ends.symm⟩

theorem recordStep3_realizes (u v : Vertex L) (near : nativeAdjacent u v) :
    ∃ code, recordStep3 u code = v := by
  obtain ⟨⟨i,x⟩,ends⟩ := near
  change (x=u ∧ shift x i=v) ∨ (x=v ∧ shift x i=u) at ends
  have bound : i.castSucc.val<3 := i.isLt
  have ident : (⟨i.castSucc.val,bound⟩ : Axis) = i := rfl
  rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · refine ⟨chamberRecordDirection.symm (i.castSucc,true),?_⟩
    simp [recordStep3]
  · refine ⟨chamberRecordDirection.symm (i.castSucc,false),?_⟩
    simp only [recordStep3,Equiv.apply_symm_apply,bound,dite_eq_left,ident,Bool.false_eq_true,ite_false]
    funext j
    by_cases same : j=i <;> simp [same,shift]

private theorem record_container_ends {V E : Type*} [Fintype E]
    (G : Graph V E) (U : Finset V) {e : E} (he : e ∈ chamberContainerBonds G U) :
    G.src e ∈ U ∧ G.dst e ∈ U := (Finset.mem_filter.mp he).2

theorem recordBox_capacity (U : Finset (Vertex L)) :
    (chamberContainerBonds (graph L) U).card ≤ 3*U.card := by
  have incl : chamberContainerBonds (graph L) U ⊆ (Finset.univ : Finset Axis).product U := by
    intro e he
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _,(record_container_ends (graph L) U he).1⟩
  exact (Finset.card_le_card incl).trans_eq (by simp [Finset.card_product,Axis])

theorem recordFamily3_card_le (K n : ℕ) :
    (chamberBridgeRecordFamily (graph L) recordStep3 K n).card ≤
      (L^3*((K+1)*(8^(2*K)*2^(3*(2*K+1)))))^n := by
  have size : Fintype.card (Vertex L) = L^3 := by simp [Vertex,Axis]
  simpa only [size] using chamberBridgeRecordFamily_card_le (graph L) recordStep3 K n 3 recordBox_capacity

theorem chamberPlaquetteWord_prefix_recordFamily (B : Axis → Arc L) (A : Finset (Bond L))
    (closed : even (graph L) (edgeBits A)) (localBond : ∀ b ∈ A, insideWord B (bondWord b))
    (R : ℕ) (width : ∀ i, (B i).width ≤ R) (t : ℕ) :
    (plaquetteTrace ((chamberPlaquetteWord B A closed).take t)).support \ A ∈
      chamberBridgeRecordFamily (graph L) recordStep3 (6*R+8) 3 := by
  obtain ⟨C,cover⟩ := chamberPlaquetteWord_prefix_connected_cover B A closed localBond R width t
  exact chamberBridgeRecordFamily_mem_of_cover (graph L) recordStep3 (6*R+8) 3
    nativeAdjacent nativeAdjacent_symm recordStep3_realizes
    (fun j => (C j).vertices) (fun j => (C j).root) (fun j => (C j).root_mem) (fun j => (C j).small)
    (fun j => (C j).connected) _ cover

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreeRecordCover

-- P1 SOURCE PaperA.RelayChamberThreeReferenceAnchors block
/-
module

public import PaperA.RelayChamberThreeNativeReference
public import PaperA.RelayChamberReferenceWindow

/-! Choose the occupied reference once in each native chamber, and
choose an anchor of that same reference at every axial residue. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical Fin.NatCast
open PaperA.Cubical PaperA.FK PaperA.Ising PaperA.Ising.StaticWinding
open PaperA.Relay.Tube

variable {L R : ℕ} [NeZero L]

def pinchedChamberRoute (d : Axis) (port : BoxVertex R)
    {ω : Finset (PinchedBond3 (L:=L) (R:=R) d)} (W : pinchedWitness3 d port ω)
    (j : PinchedIndex L R) : List (RectangleBond (chamberTop d j)) :=
  (chamberReach_short_bondWalk (W.1 j)).choose

theorem pinchedChamberRoute_spec (d : Axis) (port : BoxVertex R)
    {ω : Finset (PinchedBond3 (L:=L) (R:=R) d)} (W : pinchedWitness3 d port ω) (j : PinchedIndex L R) :
    BondWalk (rectangleGraph (chamberTop d j)) (chamberPort d port j false) (chamberPort d port j true)
      (pinchedChamberRoute d port W j) ∧
    ∀ e ∈ pinchedChamberRoute d port W j, Sum.inr ⟨j,e⟩ ∈ ω := by
  obtain ⟨walk,support,_⟩ := (chamberReach_short_bondWalk (W.1 j)).choose_spec
  exact ⟨walk,fun e he => ((chamberIntoPinched d port j).mem_restrict _ _).mp (support e he)⟩

def pinchedReferenceBlock3 (d : Axis) (width : 2*R+1<L) (port : BoxVertex R)
    {ω : Finset (PinchedBond3 (L:=L) (R:=R) d)} (W : pinchedWitness3 d port ω)
    (j : PinchedIndex L R) : List (Bond L) :=
  (pinchedChamberRoute d port W j).map (fun e => pinchedBond3 d width port (.inr ⟨j,e⟩))

theorem pinchedReferenceBlock3_walk (d : Axis) (width : 2*R+1<L) (port : BoxVertex R)
    {ω : Finset (PinchedBond3 (L:=L) (R:=R) d)} (W : pinchedWitness3 d port ω)
    (j : PinchedIndex L R) :
    BondWalk (graph L) (pinchedVertex3 d width ⟨j,chamberPort d port j false⟩)
      (pinchedVertex3 d width ⟨j,chamberPort d port j true⟩) (pinchedReferenceBlock3 d width port W j) := by
  let loc := chamberIntoPinched d port j
  let f := pinchedEmbedding3 d width port
  apply (pinchedChamberRoute_spec d port W j).1.map
    (fun z => f.vertex (loc.vertex z)) (fun e => f.edge (loc.edge e))
  intro e u v ends
  have src : (graph L).src (f.edge (loc.edge e)) =
      f.vertex (loc.vertex ((rectangleGraph (chamberTop d j)).src e)) :=
    (f.src_eq _).trans (congrArg f.vertex (loc.src_eq _))
  have dst : (graph L).dst (f.edge (loc.edge e)) =
      f.vertex (loc.vertex ((rectangleGraph (chamberTop d j)).dst e)) :=
    (f.dst_eq _).trans (congrArg f.vertex (loc.dst_eq _))
  rcases ends with ⟨a,b⟩ | ⟨a,b⟩
  · exact .inl ⟨src.trans (congrArg (fun z => f.vertex (loc.vertex z)) a),
      dst.trans (congrArg (fun z => f.vertex (loc.vertex z)) b)⟩
  · exact .inr ⟨src.trans (congrArg (fun z => f.vertex (loc.vertex z)) a),
      dst.trans (congrArg (fun z => f.vertex (loc.vertex z)) b)⟩

theorem pinchedReferenceBlock3_origin (d : Axis) (width : 2*R+1<L) (port : BoxVertex R)
    {ω : Finset (PinchedBond3 (L:=L) (R:=R) d)} (W : pinchedWitness3 d port ω)
    (j : PinchedIndex L R) (b : Bond L) (used : b ∈ pinchedReferenceBlock3 d width port W j) :
    ∃ e : RectangleBond (chamberTop d j), Sum.inr ⟨j,e⟩ ∈ ω ∧
      pinchedBond3 d width port (.inr ⟨j,e⟩) = b := by
  obtain ⟨e,he,equal⟩ := List.mem_map.mp used
  exact ⟨e,(pinchedChamberRoute_spec d port W j).2 e he,equal⟩

theorem pinchedVertex3_axial_val (d : Axis) (width : 2*R+1<L)
    (v : PinchedVertex3 (L:=L) (R:=R) d) :
    (pinchedVertex3 d width v d).val = (v.2 d).val+v.1.val*(2*R+1) := by
  simp [pinchedVertex3]

private theorem pinchedReferenceBlock3_unit (d : Axis) (width : 2*R+1<L) (port : BoxVertex R)
    {ω : Finset (PinchedBond3 (L:=L) (R:=R) d)} (W : pinchedWitness3 d port ω)
    (j : PinchedIndex L R) (b : Bond L) (used : b ∈ pinchedReferenceBlock3 d width port W j) :
    ((graph L).src b d).val ≤ ((graph L).dst b d).val+1 ∧
      ((graph L).dst b d).val ≤ ((graph L).src b d).val+1 := by
  let hn : 0 < pinchedChamberCount L R := Nat.zero_lt_of_lt j.isLt
  obtain ⟨e,_,rfl⟩ := pinchedReferenceBlock3_origin d width port W j b used
  let b := pinchedBond3 d width port (.inr ⟨j,e⟩)
  have noSeam : (b.2 b.1).val+1 ≠ L := fun eq => Sum.inr_ne_inl
    ((pinchedBond3_closes_iff d width port hn (.inr ⟨j,e⟩)).mp eq)
  change (b.2 d).val ≤ (shift b.2 b.1 d).val+1 ∧
    (shift b.2 b.1 d).val ≤ (b.2 d).val+1
  by_cases along : d=b.1
  · rw [show shift b.2 b.1 d = b.2 d+1 by simp [shift,along]]
    have short : (b.2 d).val+1 < L := by
      have := (b.2 d).isLt
      rw [← along] at noSeam
      omega
    rw [Fin.val_add_one_of_lt' short]
    omega
  · simp [shift,along]

structure PinchedAnchor3 (d : Axis) (k : Fin L) (left right : Vertex L) (block : List (Bond L)) where
  point : Vertex L
  front : List (Bond L)
  back : List (Bond L)
  level : point d = k
  split : block = front++back
  frontWalk : BondWalk (graph L) left point front
  backWalk : BondWalk (graph L) point right back

theorem pinchedAnchor3_exists (d : Axis) (width : 2*R+1<L) (port : BoxVertex R)
    (hn : 0 < pinchedChamberCount L R) {ω : Finset (PinchedBond3 (L:=L) (R:=R) d)}
    (W : pinchedWitness3 d port ω) (k : Fin L) :
    let j := pinchedAxialIndex (R:=R) hn k
    Nonempty (PinchedAnchor3 d k
      (pinchedVertex3 d width ⟨j,chamberPort d port j false⟩)
      (pinchedVertex3 d width ⟨j,chamberPort d port j true⟩) (pinchedReferenceBlock3 d width port W j)) := by
  intro j
  have fits := pinchedAxialIndex_contains hn k
  change j.val*(2*R+1) ≤ k.val ∧ k.val ≤ j.val*(2*R+1)+(2*R+pinchedExtension j) at fits
  have lower : (pinchedVertex3 d width ⟨j,chamberPort d port j false⟩ d).val ≤ k.val := by
    simpa [pinchedVertex3_axial_val,chamberPort] using fits.1
  have upper : k.val ≤ (pinchedVertex3 d width ⟨j,chamberPort d port j true⟩ d).val := by
    simpa [pinchedVertex3_axial_val,chamberPort,chamberTop,Nat.add_comm] using fits.2
  obtain ⟨z,front,back,level,split,p,q⟩ := chamberBondWalk_split_at_level
    (pinchedReferenceBlock3_walk d width port W j) (fun x => (x d).val) k.val lower upper
    (pinchedReferenceBlock3_unit d width port W j)
  exact ⟨⟨z,front,back,Fin.ext level,split,p,q⟩⟩

def pinchedAnchor3 (d : Axis) (width : 2*R+1<L) (port : BoxVertex R)
    (hn : 0 < pinchedChamberCount L R) {ω : Finset (PinchedBond3 (L:=L) (R:=R) d)}
    (W : pinchedWitness3 d port ω) (k : Fin L) :
    let j := pinchedAxialIndex (R:=R) hn k
    PinchedAnchor3 d k
      (pinchedVertex3 d width ⟨j,chamberPort d port j false⟩)
      (pinchedVertex3 d width ⟨j,chamberPort d port j true⟩) (pinchedReferenceBlock3 d width port W j) :=
  Classical.choice (pinchedAnchor3_exists d width port hn W k)

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreeReferenceAnchors

-- P1 SOURCE PaperA.RelayChamberThreeReferenceCircle block
/-
module

public import PaperA.RelayChamberThreeReferenceMembrane

/-! Replace an occupied axial witness by its straight reference circle
using only a membrane inside the same tube. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.Ising

variable {L : ℕ} [NeZero L]

theorem straightAxialCircle3_closed (normal : Axis) (height y : Fin L) :
    d 3 (straightAxialCircle3 normal height y) = 0 := by
  let val (x : Fin L) := atom (vertexWord (sheetPoint3 normal height x y))
  have read (x : Fin L) : d 3 (atom (bondWord (firstTangent normal,sheetPoint3 normal height x y))) =
      val x+val (x+1) := by
    rw [bondWord_boundary]
    change val x+atom (vertexWord (shift (sheetPoint3 normal height x y) (firstTangent normal))) = _
    congr 2
    apply congrArg vertexWord
    funext j
    by_cases same : j=firstTangent normal <;> simp [shift,sheetPoint3,same]
  have sum : (∑ x : Fin L, val (x+1)) = ∑ x : Fin L, val x :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin L)) val
  rw [straightAxialCircle3,map_sum]
  simp only [read,Finset.sum_add_distrib,sum,ZModModule.add_self]

theorem straightAxialCircle3_winding (normal : Axis) (height y : Fin L) :
    winding L (straightAxialCircle3 normal height y) = Pi.single (firstTangent normal) 1 := by
  have close : (closingCoordinate (L:=L)).val+1=L := by
    have pos := Nat.pos_of_ne_zero (NeZero.ne L)
    change L-1+1=L
    omega
  funext i
  rw [straightAxialCircle3,map_sum,Finset.sum_apply]
  have term (x : Fin L) :
      winding L (atom (bondWord (firstTangent normal,sheetPoint3 normal height x y))) i =
        if firstTangent normal=i ∧ x.val+1=L then 1 else 0 := by
    rw [winding_bond]
    simp only [sheetPoint3,eq_self,ite_true]
  by_cases axis : i=firstTangent normal
  · subst i
    rw [Pi.single_eq_same,Finset.sum_eq_single closingCoordinate]
    · simpa only [eq_self,close,and_self,ite_true] using term (closingCoordinate (L:=L))
    · intro k _ other
      have off : k.val+1 ≠ L := by
        intro same
        apply other
        exact Fin.ext (by omega)
      simpa only [eq_self,off,true_and,ite_false] using term k
    · simp
  · rw [Pi.single_eq_of_ne axis]
    apply Finset.sum_eq_zero
    intro x _
    simpa only [Ne.symm axis,false_and,ite_false] using term x

theorem straightAxialCircle3_inside (normal : Axis) (height y : Fin L)
    (B : Axis → Arc L) (room : ∀ i ≠ firstTangent normal, (B i).width+1<L)
    (locations : ∀ i ≠ firstTangent normal,
      (B i).contains (if i=secondTangent normal then y else height)) :
    straightAxialCircle3 normal height y ∈ productChains (pairCylinderProduct (firstTangent normal) B) 1 := by
  unfold straightAxialCircle3
  apply Submodule.sum_mem
  intro x _
  let b : Bond L := (firstTangent normal,sheetPoint3 normal height x y)
  have bond : b ∈ pairCylinderBonds (firstTangent normal) B := by
    apply mem_pairCylinderBonds.mpr
    constructor
    · intro i hi
      simpa [b,graph,sheetPoint3,hi] using locations i hi
    · intro i hi
      simpa [b,graph,shift,sheetPoint3,hi] using locations i hi
  intro z hz
  change z ∈ (atom (bondWord b)).support at hz
  obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hz)
  exact ⟨pairCylinderBond_is_local room b bond,bondWord_degree b⟩

theorem cylinderStraightReferenceMembrane_exists (normal : Axis) (height y : Fin L)
    (B : Axis → Arc L) (room : ∀ i ≠ firstTangent normal, (B i).width+1<L)
    (locations : ∀ i ≠ firstTangent normal,
      (B i).contains (if i=secondTangent normal then y else height))
    {u : Vertex L} {word : List (DirectedBond L)} (p : DirectedWalk L u u word)
    (inside : ∀ e ∈ word.map Prod.fst, e ∈ pairCylinderBonds (firstTangent normal) B)
    (witnessWind : ∀ i, (word.map (axialCutIncrement i)).sum=(Pi.single (firstTangent normal) 1 : Axis → ℤ) i) :
    ∃ G ∈ productChains (pairCylinderProduct (firstTangent normal) B) 2,
      d 3 G = directedWalkChain3 word+straightAxialCircle3 normal height y := by
  apply cylinderClosedEdges_bound (firstTangent normal) B
  · exact Submodule.add_mem _ (directedWalkChain3_inside room word inside)
      (straightAxialCircle3_inside normal height y B room locations)
  · rw [map_add,directedWalkChain3_boundary p,straightAxialCircle3_closed]
    simp only [ZModModule.add_self,add_zero]
  · have same : winding L (directedWalkChain3 word) = Pi.single (firstTangent normal) 1 := by
      funext i
      rw [directedWalkChain3,← axialCutSum_modTwo,witnessWind,Pi.single_apply,Pi.single_apply]
      by_cases axis : i=firstTangent normal <;> simp [axis]
    rw [map_add,same,straightAxialCircle3_winding,ZModModule.add_self]

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreeReferenceCircle

-- P1 SOURCE PaperA.RelayChamberThreeReferenceMembrane block
/-
module

public import PaperA.RelayChamberThreeControlledStripRing
public import PaperA.RelayChamberThreeAdjacentBridge

/-! Local reference fillings in the three-dimensional winding cylinder.
Two confined native closed walks of the same winding differ by a
membrane supported in that cylinder. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.Cubical.Grid Tile PaperA.FK PaperA.Ising
open PaperA.Relay.Tube

variable {L : ℕ} [NeZero L]

theorem cylinderClosedEdges_bound (axis : Axis) (B : Axis → Arc L)
    {C : Chain (Word L 3)} (localEdges : C ∈ productChains (pairCylinderProduct axis B) 1)
    (closed : d 3 C = 0) (zeroWinding : winding L C = 0) :
    ∃ G ∈ productChains (pairCylinderProduct axis B) 2, d 3 G = C := by
  have g : C ∈ grade 1 := fun w hw => (localEdges hw).2
  have torusZero := (winding_zero_iff_projection_zero g).mp zeroWinding
  have fill : d 3 (torusH 3 C) = C := by
    simpa only [closed,torusZero,map_zero,add_zero] using torus_homotopy 3 C
  exact exists_product_filling _ localEdges (torusH_grade g) fill

def directedWalkChain3 (word : List (DirectedBond L)) : Chain (Word L 3) :=
  (word.map (fun b => atom (bondWord b.1))).sum

theorem directedWalkChain3_boundary {u v : Vertex L} {word : List (DirectedBond L)}
    (walk : DirectedWalk L u v word) :
    d 3 (directedWalkChain3 word) = atom (vertexWord u)+atom (vertexWord v) := by
  induction walk with
  | nil u =>
    change d 3 0 = atom (vertexWord u)+atom (vertexWord u)
    simp only [map_zero,ZModModule.add_self]
  | @cons b v word _ ih =>
    have step : d 3 (atom (bondWord b.1)) =
        atom (vertexWord (directedSource b))+atom (vertexWord (directedTarget b)) := by
      obtain ⟨e,forward⟩ := b
      cases forward
      · exact (bondWord_boundary e).trans (add_comm _ _)
      · exact bondWord_boundary e
    change d 3 (atom (bondWord b.1)+directedWalkChain3 word) = _
    rw [map_add,step,ih]
    calc
      _ = (atom (vertexWord (directedSource b))+atom (vertexWord v))+
          (atom (vertexWord (directedTarget b))+atom (vertexWord (directedTarget b))) := by abel
      _ = _ := by simp only [ZModModule.add_self,add_zero]

theorem pairCylinderBond_is_local {axis : Axis} {B : Axis → Arc L}
    (room : ∀ i ≠ axis, (B i).width+1<L) (e : Bond L) (inside : e ∈ pairCylinderBonds axis B) :
    insideProduct (pairCylinderProduct axis B) (bondWord e) := by
  obtain ⟨begin,finish⟩ := mem_pairCylinderBonds.mp inside
  have tile (i : Axis) : insideAxis (pairCylinderProduct axis B i) (edgeTile e.2 e.1 i) := by
    by_cases free : i=axis
    · simp [pairCylinderProduct,free,insideAxis]
    · rw [pairCylinderProduct,ite_eq_right free]
      change insideTile (B i) (edgeTile e.2 e.1 i)
      by_cases active : i=e.1
      · rw [edgeTile,ite_eq_left active]
        apply PaperA.Relay.Scan.inside_arc_edge_of_ends (B i) (room i free) _ (begin i free)
        simpa [graph,shift,active] using finish i free
      · rw [edgeTile,ite_eq_right active]
        exact begin i free
  exact ⟨tile 0,tile 1,tile 2,trivial⟩

theorem directedWalkChain3_inside {axis : Axis} {B : Axis → Arc L}
    (room : ∀ i ≠ axis, (B i).width+1<L) (word : List (DirectedBond L))
    (inside : ∀ e ∈ word.map Prod.fst, e ∈ pairCylinderBonds axis B) :
    directedWalkChain3 word ∈ productChains (pairCylinderProduct axis B) 1 := by
  induction word with
  | nil => exact Submodule.zero_mem _
  | cons b tail ih =>
    change atom (bondWord b.1)+directedWalkChain3 tail ∈ _
    refine Submodule.add_mem _ ?_ (ih (fun e he => inside e (by simpa only [List.map_cons] using List.mem_cons_of_mem _ he)))
    intro z hz
    obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hz)
    exact ⟨pairCylinderBond_is_local room b.1 (inside b.1 (List.mem_map.mpr ⟨b,List.mem_cons_self,rfl⟩)),
      bondWord_degree b.1⟩

/-- This fills the difference between a chosen witness walk and a
reference walk of the same winding inside the same tube. -/
theorem cylinderReferenceMembrane_exists (axis : Axis) (B : Axis → Arc L)
    (room : ∀ i ≠ axis, (B i).width+1<L)
    {u v : Vertex L} {first second : List (DirectedBond L)}
    (p : DirectedWalk L u u first) (q : DirectedWalk L v v second)
    (inFirst : ∀ e ∈ first.map Prod.fst, e ∈ pairCylinderBonds axis B)
    (inSecond : ∀ e ∈ second.map Prod.fst, e ∈ pairCylinderBonds axis B)
    (sameWinding : ∀ i, (first.map (axialCutIncrement i)).sum=(second.map (axialCutIncrement i)).sum) :
    ∃ G ∈ productChains (pairCylinderProduct axis B) 2,
      d 3 G = directedWalkChain3 first+directedWalkChain3 second := by
  apply cylinderClosedEdges_bound axis B
  · exact Submodule.add_mem _ (directedWalkChain3_inside room first inFirst)
      (directedWalkChain3_inside room second inSecond)
  · rw [map_add,directedWalkChain3_boundary p,directedWalkChain3_boundary q]
    simp only [ZModModule.add_self,add_zero]
  · funext i
    rw [map_add,Pi.add_apply,Pi.zero_apply,directedWalkChain3,directedWalkChain3,
      ← axialCutSum_modTwo,← axialCutSum_modTwo,sameWinding,ZModModule.add_self]

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreeReferenceMembrane

-- P1 SOURCE PaperA.RelayChamberThreeReferenceProfile block
/-
module

public import PaperA.RelayChamberThreeReferenceWindow

/-! The integer-parameter reference chain has the short window word as
its binary difference. The period term handles neighboring levels on
opposite sides of the physical seam. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical Fin.IntCast Fin.NatCast BigOperators
open PaperA.Cubical PaperA.FK PaperA.Ising PaperA.Ising.StaticWinding
open PaperA.Relay.Tube

variable {L R : ℕ} [NeZero L]

def pinchedReferenceStep3 (d : Axis) (width : 2*R+1<L) (port : BoxVertex R)
    {ω : Finset (PinchedBond3 (L:=L) (R:=R) d)} (W : pinchedWitness3 d port ω)
    (j : PinchedIndex L R) : Bits (Bond L) :=
  walkBits (pinchedReferenceBlock3 d width port W j) + edgeBits {pinchedBond3 d width port (.inl j)}

def pinchedReferenceFront3 (d : Axis) (width : 2*R+1<L) (port : BoxVertex R)
    (hn : 0 < pinchedChamberCount L R) {ω : Finset (PinchedBond3 (L:=L) (R:=R) d)}
    (W : pinchedWitness3 d port ω) (k : Fin L) : Bits (Bond L) :=
  walkBits (pinchedAnchor3 d width port hn W k).front

def pinchedReferenceProfile3 (d : Axis) (width : 2*R+1<L) (port : BoxVertex R)
    (hn : 0 < pinchedChamberCount L R) {ω : Finset (PinchedBond3 (L:=L) (R:=R) d)}
    (W : pinchedWitness3 d port ω) (z : ℤ) : Bits (Bond L) :=
  let k := chamberIntegerResidue L z
  chamberPeriodicReference (pinchedReferenceStep3 d width port W) (z/(L:ℤ))
    (pinchedAxialIndex hn k) (pinchedReferenceFront3 d width port hn W k)

theorem pinchedReferenceProfile3_off_support (d : Axis) (width : 2*R+1<L) (port : BoxVertex R)
    (hn : 0 < pinchedChamberCount L R) {ω : Finset (PinchedBond3 (L:=L) (R:=R) d)}
    (W : pinchedWitness3 d port ω) (z : ℤ) (e : Bond L)
    (off : e ∉ ω.map (pinchedEmbedding3 d width port).edge) :
    pinchedReferenceProfile3 d width port hn W z e = 0 := by
  apply chamberPeriodicReference_zero_off
  · intro j
    have block : e ∉ pinchedReferenceBlock3 d width port W j := by
      intro used
      obtain ⟨b,hb,eq⟩ := pinchedReferenceBlock3_origin d width port W j e used
      exact off (Finset.mem_map.mpr ⟨.inr ⟨j,b⟩,hb,eq⟩)
    have cut : e ≠ pinchedBond3 d width port (.inl j) := by
      intro eq
      exact off (Finset.mem_map.mpr ⟨.inl j,W.2 j,eq.symm⟩)
    simp [pinchedReferenceStep3,walkBits_eq_zero_of_notMem block,edgeBits,cut]
  · apply walkBits_eq_zero_of_notMem
    intro used
    let a := pinchedAnchor3 d width port hn W (z : Fin L)
    have inBlock : e ∈ pinchedReferenceBlock3 d width port W (pinchedAxialIndex hn (z : Fin L)) := by
      rw [a.split]
      exact List.mem_append.mpr (.inl used)
    obtain ⟨b,hb,eq⟩ := pinchedReferenceBlock3_origin d width port W _ e inBlock
    exact off (Finset.mem_map.mpr ⟨.inr ⟨_,b⟩,hb,eq⟩)

theorem pinchedReferenceProfile3_near (d : Axis) (room : 8*R+2<L) (port : BoxVertex R)
    (hn : 0 < pinchedChamberCount L R) {ω : Finset (PinchedBond3 (L:=L) (R:=R) d)}
    (W : pinchedWitness3 d port ω) (z : ℤ) (s : ℕ) (short : s ≤ R) :
    pinchedReferenceProfile3 d (by omega) port hn W z +
      pinchedReferenceProfile3 d (by omega) port hn W (z+(s : ℤ)) =
    walkBits (pinchedReferenceWindowWord3 d (by omega) port hn W
      (chamberIntegerResidue L z) (chamberIntegerResidue L (z+(s : ℤ)))) := by
  let k : Fin L := (z : Fin L)
  let k' : Fin L := ((k.val+s : ℕ) : Fin L)
  let j := pinchedAxialIndex (R:=R) hn k
  let J := pinchedAxialIndex (R:=R) hn k'
  let b := pinchedReferenceStep3 d (show 2*R+1<L by omega) port W
  let p := pinchedAnchor3 d (show 2*R+1<L by omega) port hn W k
  let q := pinchedAnchor3 d (show 2*R+1<L by omega) port hn W k'
  let ref := pinchedReferenceWindowWord3 d (show 2*R+1<L by omega) port hn W k k'
  have bitsSame (eq : J=j) : walkBits ref = walkBits p.front + walkBits q.front := by
    change walkBits (if J=j then p.front.reverse++q.front else _) = _
    rw [ite_eq_left eq,walkBits_append,walkBits_reverse]
  have bitsNext (ne : J≠j) : walkBits ref = b j+walkBits p.front+walkBits q.front := by
    let cut := pinchedBond3 d (show 2*R+1<L by omega) port (.inl j)
    change walkBits (if J=j then p.front.reverse++q.front else p.back++cut::q.front) = _
    rw [ite_eq_right ne,walkBits_append,walkBits_cons]
    change _ = (walkBits (pinchedReferenceBlock3 d (by omega) port W j)+edgeBits {cut})+
      walkBits p.front+walkBits q.front
    have split : walkBits (pinchedReferenceBlock3 d (by omega) port W j) =
        walkBits p.front + walkBits p.back := (congrArg walkBits p.split).trans (walkBits_append _ _)
    rw [split]
    symm
    calc
      _ = (walkBits p.front+walkBits p.front)+(walkBits p.back+(edgeBits {cut}+walkBits q.front)) := by abel
      _ = _ := by rw [ZModModule.add_self,zero_add]
  have casesWin := pinchedAxialIndex_nearby_cases hn (show R<L by omega) k s short
  change (k.val+s<L ∧ (J=j ∨ J.val=j.val+1)) ∨
    (L≤k.val+s ∧ j=pinchedLast hn ∧ J=pinchedFirst hn) at casesWin
  have residue : chamberIntegerResidue L (z+(s : ℤ)) = k' := chamberFin_intCast_addNat z s
  simp only [pinchedReferenceProfile3,residue,chamberIntegerPeriod_addNat z s (by omega : s < L)]
  change chamberPeriodicReference b (z/(L:ℤ)) j (walkBits p.front) +
    chamberPeriodicReference b (z/(L:ℤ)+(if k.val+s<L then 0 else 1)) J (walkBits q.front) = walkBits ref
  rcases casesWin with ⟨small,eq | next⟩ | ⟨wrap,last,first⟩
  · rw [ite_eq_left small,add_zero]
    have sameAnchor := congrArg (fun t => chamberPeriodicReference b (z/(L:ℤ)) t (walkBits q.front)) eq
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
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreeReferenceProfile

-- P1 SOURCE PaperA.RelayChamberThreeReferenceWindow block
/-
module

public import PaperA.RelayChamberThreeReferenceAnchors
public import PaperA.RelayChamberPinchedReferenceBits

/-! Any two nearby lifted levels of the chosen three-dimensional
reference are joined using at most two successive native chambers. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical Fin.IntCast Fin.NatCast
open PaperA.Cubical PaperA.FK PaperA.Ising PaperA.Ising.StaticWinding
open PaperA.Relay.Tube

variable {L R : ℕ} [NeZero L]

def pinchedWindowArc3 (d : Axis) (room : 8*R+2<L) (j : PinchedIndex L R) : Arc L :=
  pinchedReferenceWindowBox d.succ room j d.succ

theorem pinchedWindowArc3_width (d : Axis) (room : 8*R+2<L) (j : PinchedIndex L R) :
    (pinchedWindowArc3 d room j).width ≤ 8*R+1 :=
  pinchedReferenceWindowBox_width d.succ room j d.succ

theorem pinchedWindowArc3_start (d : Axis) (room : 8*R+2<L) (j : PinchedIndex L R) :
    (pinchedWindowArc3 d room j).start = ((j.val*(2*R+1) : ℕ) : Fin L) := by
  simp [pinchedWindowArc3,pinchedReferenceWindowBox]

theorem pinchedWindowArc3_size (d : Axis) (room : 8*R+2<L) (j : PinchedIndex L R) :
    (pinchedWindowArc3 d room j).width = chamberTop d j d+1+chamberTop d (pinchedNext j) d := by
  simp [pinchedWindowArc3,pinchedReferenceWindowBox,pinchedChamberTop,chamberTop]

private theorem pinchedWindowArc3_contains_of_offset (d : Axis) (room : 8*R+2<L) (j : PinchedIndex L R)
    (t : ℕ) (fits : t ≤ (pinchedWindowArc3 d room j).width) :
    (pinchedWindowArc3 d room j).contains ((j.val*(2*R+1) : ℕ) + (t : Fin L)) := by
  change (((j.val*(2*R+1) : ℕ) : Fin L) + (t : Fin L) - (pinchedWindowArc3 d room j).start).val ≤ _
  rw [pinchedWindowArc3_start,add_sub_cancel_left,Fin.val_natCast]
  exact (Nat.mod_le _ _).trans fits

theorem pinchedWindowArc3_vertex (d : Axis) (room : 8*R+2<L) (j J : PinchedIndex L R)
    (near : J=j ∨ J=pinchedNext j) (v : RectangleVertex (chamberTop d J)) :
    (pinchedWindowArc3 d room j).contains (pinchedVertex3 d (by omega) ⟨J,v⟩ d) := by
  let k := pinchedVertex3 d (show 2*R+1<L by omega) ⟨J,v⟩ d
  have read : k = ((J.val*(2*R+1) : ℕ) : Fin L) + ((v d).val : Fin L) := by
    conv_lhs => rw [← Fin.cast_val_eq_self k,pinchedVertex3_axial_val]
    rw [Nat.cast_add,add_comm]
  have size := (v d).isLt
  change (pinchedWindowArc3 d room j).contains k
  rw [read]
  rcases near with rfl | rfl
  · apply pinchedWindowArc3_contains_of_offset
    rw [pinchedWindowArc3_size]
    omega
  · rw [pinchedNext_axialStart_cast,add_assoc,← Nat.cast_add]
    apply pinchedWindowArc3_contains_of_offset
    rw [pinchedWindowArc3_size]
    have top : chamberTop d j d = 2*R+pinchedExtension j := by simp [chamberTop]
    omega

theorem pinchedWindowArc3_level (d : Axis) (room : 8*R+2<L)
    (hn : 0 < pinchedChamberCount L R) (k : Fin L) :
    (pinchedWindowArc3 d room (pinchedAxialIndex (R:=R) hn k)).contains k := by
  let j := pinchedAxialIndex (R:=R) hn k
  have fit := pinchedAxialIndex_contains hn k
  change j.val*(2*R+1) ≤ k.val ∧ k.val ≤ j.val*(2*R+1)+(2*R+pinchedExtension j) at fit
  let t := k.val-j.val*(2*R+1)
  have read : k = ((j.val*(2*R+1) : ℕ) : Fin L) + (t : Fin L) := by
    rw [← Nat.cast_add,show j.val*(2*R+1)+t=k.val by dsimp [t]; omega,Fin.cast_val_eq_self]
  change (pinchedWindowArc3 d room j).contains k
  rw [read]
  apply pinchedWindowArc3_contains_of_offset
  rw [pinchedWindowArc3_size]
  have top : chamberTop d j d = 2*R+pinchedExtension j := by simp [chamberTop]
  dsimp [t]
  omega

def pinchedReferenceWindowWord3 (d : Axis) (width : 2*R+1<L) (port : BoxVertex R)
    (hn : 0 < pinchedChamberCount L R) {ω : Finset (PinchedBond3 (L:=L) (R:=R) d)}
    (W : pinchedWitness3 d port ω) (k k' : Fin L) : List (Bond L) :=
  let j := pinchedAxialIndex (R:=R) hn k
  let p := pinchedAnchor3 d width port hn W k
  let q := pinchedAnchor3 d width port hn W k'
  if pinchedAxialIndex hn k'=j then p.front.reverse++q.front
  else p.back++pinchedBond3 d width port (.inl j)::q.front

private theorem pinchedReferenceBlock3_in_window (d : Axis) (room : 8*R+2<L) (port : BoxVertex R)
    {ω : Finset (PinchedBond3 (L:=L) (R:=R) d)} (W : pinchedWitness3 d port ω)
    (j J : PinchedIndex L R) (near : J=j ∨ J=pinchedNext j)
    (e : Bond L) (mem : e ∈ pinchedReferenceBlock3 d (by omega) port W J) :
    e ∈ ω.map (pinchedEmbedding3 d (by omega) port).edge ∧
      (pinchedWindowArc3 d room j).contains ((graph L).src e d) ∧
      (pinchedWindowArc3 d room j).contains ((graph L).dst e d) := by
  obtain ⟨b,hb,rfl⟩ := pinchedReferenceBlock3_origin d (by omega) port W J e mem
  let f := pinchedEmbedding3 d (show 2*R+1<L by omega) port
  refine ⟨Finset.mem_map.mpr ⟨.inr ⟨J,b⟩,hb,rfl⟩,?_⟩
  change (pinchedWindowArc3 d room j).contains ((graph L).src (f.edge (.inr ⟨J,b⟩)) d) ∧
    (pinchedWindowArc3 d room j).contains ((graph L).dst (f.edge (.inr ⟨J,b⟩)) d)
  rw [f.src_eq,f.dst_eq]
  exact ⟨pinchedWindowArc3_vertex d room j J near ((rectangleGraph (chamberTop d J)).src b),
    pinchedWindowArc3_vertex d room j J near ((rectangleGraph (chamberTop d J)).dst b)⟩

theorem pinchedReference_between_anchors3 (d : Axis) (room : 8*R+2<L) (port : BoxVertex R)
    (hn : 0 < pinchedChamberCount L R) {ω : Finset (PinchedBond3 (L:=L) (R:=R) d)}
    (W : pinchedWitness3 d port ω) (k : Fin L) (s : ℕ) (short : s ≤ R) :
    let k' : Fin L := ((k.val+s : ℕ) : Fin L)
    let j := pinchedAxialIndex (R:=R) hn k
    let p := pinchedAnchor3 d (by omega) port hn W k
    let q := pinchedAnchor3 d (by omega) port hn W k'
    let word := pinchedReferenceWindowWord3 d (by omega) port hn W k k'
    BondWalk (graph L) p.point q.point word ∧
      ∀ e ∈ word, e ∈ ω.map (pinchedEmbedding3 d (by omega) port).edge ∧
        (pinchedWindowArc3 d room j).contains ((graph L).src e d) ∧
        (pinchedWindowArc3 d room j).contains ((graph L).dst e d) := by
  intro k' j p q word
  let J := pinchedAxialIndex (R:=R) hn k'
  have near : J=j ∨ J=pinchedNext j := pinchedAxialIndex_nearby hn (by omega) k s short
  have viaFront (e : Bond L) (he : e ∈ q.front) : e ∈ pinchedReferenceBlock3 d (by omega) port W J := by
    rw [q.split]
    exact List.mem_append.mpr (.inl he)
  by_cases equal : J=j
  · have right : BondWalk (graph L) (pinchedVertex3 d (by omega) ⟨j,chamberPort d port j false⟩)
        q.point q.front := by
      have route := q.frontWalk
      change BondWalk (graph L) (pinchedVertex3 d (by omega) ⟨J,chamberPort d port J false⟩)
        q.point q.front at route
      have start := congrArg (fun t => pinchedVertex3 d (show 2*R+1<L by omega)
        ⟨t,chamberPort d port t false⟩) equal
      exact start ▸ route
    have read : word = p.front.reverse++q.front := ite_eq_left equal
    rw [read]
    refine ⟨p.frontWalk.reverse.append right,?_⟩
    intro e used
    rcases List.mem_append.mp used with left | right
    · apply pinchedReferenceBlock3_in_window d room port W j j (.inl rfl) e
      rw [p.split]
      exact List.mem_append.mpr (.inl (List.mem_reverse.mp left))
    · exact pinchedReferenceBlock3_in_window d room port W j J (.inl equal) e (viaFront e right)
  · have adj := near.resolve_left equal
    let f := pinchedEmbedding3 d (show 2*R+1<L by omega) port
    let cut := pinchedBond3 d (show 2*R+1<L by omega) port (.inl j)
    have read : word = p.back++cut::q.front := ite_eq_right equal
    have ends : OrientedEnds (graph L) cut
        (pinchedVertex3 d (by omega) ⟨j,chamberPort d port j true⟩)
        (pinchedVertex3 d (by omega) ⟨J,chamberPort d port J false⟩) := by
      rw [adj]
      exact .inl ⟨f.src_eq (.inl j),f.dst_eq (.inl j)⟩
    rw [read]
    refine ⟨p.backWalk.append (.cons ends q.frontWalk),?_⟩
    intro e used
    rcases List.mem_append.mp used with left | tail
    · apply pinchedReferenceBlock3_in_window d room port W j j (.inl rfl) e
      rw [p.split]
      exact List.mem_append.mpr (.inr left)
    · rcases List.mem_cons.mp tail with rfl | right
      · refine ⟨Finset.mem_map.mpr ⟨.inl j,W.2 j,rfl⟩,?_⟩
        change (pinchedWindowArc3 d room j).contains ((graph L).src (f.edge (.inl j)) d) ∧
          (pinchedWindowArc3 d room j).contains ((graph L).dst (f.edge (.inl j)) d)
        rw [f.src_eq,f.dst_eq]
        exact ⟨pinchedWindowArc3_vertex d room j j (.inl rfl) (chamberPort d port j true),
          pinchedWindowArc3_vertex d room j (pinchedNext j) (.inr rfl)
            (chamberPort d port (pinchedNext j) false)⟩
      · exact pinchedReferenceBlock3_in_window d room port W j J (.inr adj) e (viaFront e right)

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreeReferenceWindow

-- P1 SOURCE PaperA.RelayChamberThreeRenderedJob block
/-
module

public import PaperA.RelayChamberThreeChunkFaces
public import PaperA.RelayChamberThreeLocalVariance

/-! Concatenate the local native fills of an integer job. The fixed
attachment and reference chains cancel at each common endpoint. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.Ising PaperA.Ising.StaticWinding
open PaperA.Relay.Tube PaperA.Relay.Current

variable {L R : ℕ} [NeZero L]

def plaquetteMask3 (word : List (Plaquette L)) : Finset (Bond L) :=
  (plaquetteTrace word).support

theorem plaquetteMask3_append_bits (a b : List (Plaquette L)) :
    edgeBits (plaquetteMask3 (a++b)) = edgeBits (plaquetteMask3 a)+edgeBits (plaquetteMask3 b) := by
  funext e
  have coeff (w : List (Plaquette L)) : edgeBits (plaquetteMask3 w) e = plaquetteTrace w e := by
    rw [← bondMask_apply,plaquetteMask3,bondMask_supportOf]
  rw [Pi.add_apply,coeff,coeff,coeff]
  simp only [plaquetteTrace,List.map_append,List.sum_append,Finsupp.add_apply]

theorem plaquetteMask3_nil_bits : edgeBits (plaquetteMask3 ([] : List (Plaquette L))) = 0 := by
  funext e
  simp [plaquetteMask3,plaquetteTrace,edgeBits]

variable {d : Axis} {B : Axis → Arc L} {occupied : Finset (Bond L)}

structure CylinderRenderedPiece (C : CylinderPinchedReference d B R occupied) where
  start : CylinderIntegerPoint d B
  finish : CylinderIntegerPoint d B
  raw : List (DirectedBond L)
  faces : CylinderChunkFaces d B R (C.chunkBits start finish raw)

inductive CylinderRenderedWalk (C : CylinderPinchedReference d B R occupied) :
    CylinderIntegerPoint d B → CylinderIntegerPoint d B → List (DirectedBond L) →
      List (CylinderRenderedPiece C) → Prop
  | nil (x) : CylinderRenderedWalk C x x [] []
  | cons {y} (p : CylinderRenderedPiece C) {tail pieces} :
      p.raw ≠ [] → CylinderRenderedWalk C p.finish y tail pieces →
        CylinderRenderedWalk C p.start y (p.raw++tail) (p::pieces)

def renderedCylinderWord {C : CylinderPinchedReference d B R occupied} (pieces : List (CylinderRenderedPiece C)) :
    List (Plaquette L) := pieces.flatMap (fun p => p.faces.word)

theorem CylinderRenderedWalk.bits {C : CylinderPinchedReference d B R occupied}
    {x y : CylinderIntegerPoint d B} {raw : List (DirectedBond L)} {pieces : List (CylinderRenderedPiece C)}
    (render : CylinderRenderedWalk C x y raw pieces) :
    edgeBits (plaquetteMask3 (renderedCylinderWord pieces)) = C.chunkBits x y raw := by
  induction render with
  | nil x =>
    change edgeBits (plaquetteMask3 []) = C.chunkBits x x []
    rw [plaquetteMask3_nil_bits,CylinderPinchedReference.chunkBits,List.map_nil]
    change 0=0+walkBits (C.attachment x).word+walkBits (C.attachment x).word+
      (C.profile x+C.profile x)
    rw [zero_add,ZModModule.add_self,ZModModule.add_self,add_zero]
  | @cons y p tail pieces _ rest ih =>
    change edgeBits (plaquetteMask3 (p.faces.word++renderedCylinderWord pieces)) = _
    rw [plaquetteMask3_append_bits,show edgeBits (plaquetteMask3 p.faces.word) = _ from p.faces.bits,ih]
    simp only [CylinderPinchedReference.chunkBits,List.map_append,walkBits_append]
    calc
      _ = (walkBits (p.raw.map Prod.fst)+walkBits (tail.map Prod.fst)+walkBits (C.attachment p.start).word+
          walkBits (C.attachment y).word+(C.profile p.start+C.profile y))+
        (walkBits (C.attachment p.finish).word+walkBits (C.attachment p.finish).word)+
        (C.profile p.finish+C.profile p.finish) := by abel
      _ = _ := by simp only [ZModModule.add_self,add_zero]

theorem CylinderRenderedWalk.closed_bits {C : CylinderPinchedReference d B R occupied}
    {x : CylinderIntegerPoint d B} {raw : List (DirectedBond L)} {pieces : List (CylinderRenderedPiece C)}
    (render : CylinderRenderedWalk C x x raw pieces) :
    edgeBits (plaquetteMask3 (renderedCylinderWord pieces)) = walkBits (raw.map Prod.fst) := by
  rw [render.bits,CylinderPinchedReference.chunkBits]
  calc
    _ = walkBits (raw.map Prod.fst)+(walkBits (C.attachment x).word+walkBits (C.attachment x).word)+
      (C.profile x+C.profile x) := by abel
    _ = _ := by simp only [ZModModule.add_self,add_zero]

theorem CylinderRenderedWalk.length_le {C : CylinderPinchedReference d B R occupied}
    {x y : CylinderIntegerPoint d B} {raw : List (DirectedBond L)} {pieces : List (CylinderRenderedPiece C)}
    (render : CylinderRenderedWalk C x y raw pieces) :
    (renderedCylinderWord pieces).length ≤ raw.length*bridgePieceBound L R := by
  induction render with
  | nil x => simp [renderedCylinderWord]
  | @cons y p tail pieces nonempty rest ih =>
    have positive : 1 ≤ p.raw.length := List.length_pos_iff.mpr nonempty
    have cap : bridgePieceBound L R ≤ p.raw.length*bridgePieceBound L R := by
      simpa only [one_mul] using Nat.mul_le_mul_right (bridgePieceBound L R) positive
    change (p.faces.word++renderedCylinderWord pieces).length ≤ _
    rw [List.length_append,List.length_append,Nat.add_mul]
    exact Nat.add_le_add (p.faces.length_le.trans cap) ih

theorem renderedCylinderWord_confined {C : CylinderPinchedReference d B R occupied}
    (pieces : List (CylinderRenderedPiece C)) (a : Plaquette L) (ha : a ∈ renderedCylinderWord pieces) :
    insideProduct (pairCylinderProduct d B) (plaquetteWord a) := by
  obtain ⟨p,_,on⟩ := List.mem_flatMap.mp ha
  exact p.faces.confined a on

private theorem renderedWalk_end_in_pair {u v : Vertex L} {w : List (Bond L)}
    (walk : BondWalk (graph L) u v w) (start : u ∈ pairCylinder d B)
    (support : ∀ e ∈ w, e ∈ pairCylinderBonds d B) : v ∈ pairCylinder d B := by
  induction walk with
  | nil u => exact start
  | cons ends _ ih =>
    have pair := mem_pairCylinderBonds.mp (support _ List.mem_cons_self)
    rcases ends with ⟨_,target⟩ | ⟨source,_⟩
    · exact ih (target ▸ pair.2) (fun e he => support e (List.mem_cons_of_mem _ he))
    · exact ih (source ▸ pair.1) (fun e he => support e (List.mem_cons_of_mem _ he))

theorem cylinderRenderedWalk_exists (C : CylinderPinchedReference d B R occupied)
    {u v : IntegerVertex} {raw : List (DirectedBond L)} {words : List (List (DirectedBond L))}
    (chunks : IntegerWalkChunks L R u v raw words)
    (inPair : ∀ e ∈ raw.map Prod.fst, e ∈ pairCylinderBonds d B)
    (x y : CylinderIntegerPoint d B) (hx : x.val=u) (hy : y.val=v) :
    ∃ pieces, CylinderRenderedWalk C x y raw pieces := by
  induction chunks generalizing x y with
  | nil u =>
    have eq : x=y := Subtype.ext (hx.trans hy.symm)
    subst y
    exact ⟨[],.nil x⟩
  | @cons u z v head tail pieces walk nonempty short rest ih =>
    have left (e : Bond L) (he : e ∈ head.map Prod.fst) : e ∈ pairCylinderBonds d B := by
      apply inPair
      rw [List.map_append]
      exact List.mem_append.mpr (.inl he)
    have right (e : Bond L) (he : e ∈ tail.map Prod.fst) : e ∈ pairCylinderBonds d B := by
      apply inPair
      rw [List.map_append]
      exact List.mem_append.mpr (.inr he)
    have headWalk : IntegerDirectedWalk L x.val z head := hx.symm ▸ walk
    let mid : CylinderIntegerPoint d B :=
      ⟨z,renderedWalk_end_in_pair (directedWalk_bondWalk headWalk.to_directed) x.property left⟩
    let piece : CylinderRenderedPiece C := ⟨x,mid,head,cylinderChunkFaces C x mid headWalk short left⟩
    obtain ⟨cs,route⟩ := ih right mid y rfl hy
    exact ⟨piece::cs,.cons piece nonempty route⟩

theorem CylinderRenderedWalk.slot {C : CylinderPinchedReference d B R occupied}
    {x y : CylinderIntegerPoint d B} {raw : List (DirectedBond L)} {pieces : List (CylinderRenderedPiece C)}
    (render : CylinderRenderedWalk C x y raw pieces) (t : ℕ) :
    (renderedCylinderWord pieces).take t = renderedCylinderWord pieces ∨
    ∃ (next : CylinderRenderedPiece C) (before : List (CylinderRenderedPiece C))
      (prefixRaw : List (DirectedBond L)) (s : ℕ),
      CylinderRenderedWalk C x next.start prefixRaw before ∧
      (∀ b ∈ prefixRaw, b ∈ raw) ∧ (∀ b ∈ next.raw, b ∈ raw) ∧
      (renderedCylinderWord pieces).take t = renderedCylinderWord before ++ next.faces.word.take s := by
  induction render generalizing t with
  | nil x => exact .inl (by simp [renderedCylinderWord])
  | @cons y p tail pieces nonempty rest ih =>
    by_cases small : t ≤ p.faces.word.length
    · refine .inr ⟨p,[],[],t,.nil _,by simp,fun b hb => List.mem_append.mpr (.inl hb),?_⟩
      change (p.faces.word++renderedCylinderWord pieces).take t = []++p.faces.word.take t
      rw [List.take_append_of_le_length small,List.nil_append]
    · have large := Nat.le_of_not_ge small
      have split : (renderedCylinderWord (p::pieces)).take t =
          p.faces.word++(renderedCylinderWord pieces).take (t-p.faces.word.length) := by
        change (p.faces.word++renderedCylinderWord pieces).take t = _
        rw [List.take_append,List.take_of_length_le large]
      rcases ih (t-p.faces.word.length) with done | ⟨a,before,prefixRaw,s,earlier,left,right,eq⟩
      · exact .inl (by rw [split,done]; rfl)
      · refine .inr ⟨a,p::before,p.raw++prefixRaw,s,.cons p nonempty earlier,?_,?_,?_⟩
        · intro b hb
          exact List.mem_append.mpr ((List.mem_append.mp hb).imp id (left b))
        · exact fun b hb => List.mem_append.mpr (.inr (right b hb))
        · rw [split,eq]
          change _ = (p.faces.word++renderedCylinderWord before)++a.faces.word.take s
          rw [List.append_assoc]

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreeRenderedJob

-- P1 SOURCE PaperA.RelayChamberThreeRingBridgeMeans block
/-
module

public import PaperA.RelayChamberThreeRingReadout

/-! A pair's exterior and two absolute cuts determine the global
exterior and every relative tag. The native resampling therefore reads
the actual global conditional mean in the common gauge. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus.PinchedStationRing3

noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.Ising PaperA.Relay.Tube

variable {L R M : ℕ} [NeZero L] {normal : Axis}
variable (T : PinchedStationRing3 L R M normal)

theorem global_labels_of_pair (i : Fin M) {s t : Syndrome L}
    (keys : (T.bridge i).shiftedLabel (T.shiftAt i) s=(T.bridge i).shiftedLabel (T.shiftAt i) t) :
    T.exteriorKey s=T.exteriorKey t ∧ T.tagState s=T.tagState t := by
  let A := T.bridge i
  let e := translateBondEquiv3 (T.shiftAt i)
  let a := (translateSyndromeEquiv3 (T.shiftAt i)).symm s
  let b := (translateSyndromeEquiv3 (T.shiftAt i)).symm t
  have off (x : Bond L) (absent : x∉T.tubeEdges {i,T.next i}) : syndromeBits s x=syndromeBits t x := by
    let y := e.symm x
    have read : translateBond3 (T.shiftAt i) y=x := e.apply_symm_apply x
    have notLeft : y∉A.pair.leftTube.edges := fun yes => absent ((T.mem_tubeEdges _ _).mpr
      ⟨i,by simp,read ▸ (T.bridge_left_chart i y).mp yes⟩)
    have notRight : y∉A.pair.rightTube.edges := fun yes => absent ((T.mem_tubeEdges _ _).mpr
      ⟨T.next i,by simp,read ▸ (T.bridge_right_chart i y).mp yes⟩)
    have atExt : y∈A.pair.exterior := (chamberExteriorEdges_mem _ _ _).mpr ⟨notLeft,notRight⟩
    have h : A.pair.key A.count a=A.pair.key A.count b := keys
    have eval := A.pair.key_exterior_eq A.count h ⟨y,atExt⟩
    change syndromeBits ((translateSyndromeEquiv3 (T.shiftAt i)).symm s) y =
      syndromeBits ((translateSyndromeEquiv3 (T.shiftAt i)).symm t) y at eval
    rwa [syndromeBits_untranslate_edge,syndromeBits_untranslate_edge,read] at eval
  have ext : T.exterior s=T.exterior t :=
    T.exterior_eq_iff.mpr (fun x no => off x (fun y => no (T.tubeEdges_subset _ y)))
  have left := congrArg (fun z : A.Label => z.2.1) keys
  have right := congrArg (fun z : A.Label => z.2.2) keys
  change (A.shiftedLabel (T.shiftAt i) s).2.1=(A.shiftedLabel (T.shiftAt i) t).2.1 at left
  change (A.shiftedLabel (T.shiftAt i) s).2.2=(A.shiftedLabel (T.shiftAt i) t).2.2 at right
  rw [T.bridge_left_cut,T.bridge_left_cut] at left
  rw [T.bridge_right_cut,T.bridge_right_cut] at right
  refine ⟨Subtype.ext ext,Subtype.ext (funext fun j => ?_)⟩
  change T.tag s j=T.tag t j
  by_cases hi : j=i
  · subst j
    rw [T.tag_eq_cut_add i s,T.tag_eq_cut_add i t,T.anchor_eq ext,left]
  · by_cases hj : j=T.next i
    · subst j
      rw [T.tag_eq_cut_add _ s,T.tag_eq_cut_add _ t,T.anchor_eq ext,right]
    · have h : T.part s j=T.part t j := T.part_eq_of_agree ext fun x ht =>
        off x fun active => Finset.disjoint_left.mp (T.tubeEdges_disjoint (by simp [hi,hj])) active ht
      exact congrArg (fun u : T.LocalBits => u (closingCut3 T.axial T.count)) h

private def throughKey {S K : Type*} (key : S → K) (f : S → ℝ) (k : K) : ℝ :=
  if h : k∈Set.range key then f h.choose else 0

private theorem throughKey_read {S K : Type*} (key : S → K) (f : S → ℝ)
    (compatible : ∀ s t, key s=key t → f s=f t) (s : S) : throughKey key f (key s)=f s := by
  have h : key s∈Set.range key := ⟨s,rfl⟩
  rw [throughKey,dite_eq_left h]
  exact compatible _ _ h.choose_spec

theorem drawAt_global_expectation {w pStar : ℝ} (hw : 0<w) (positive : 0<pStar)
    (free : pStar≤graphEvent (pinchedGraph3 (L:=L) T.axial T.port) (parameter (fun _ => w))
      (pinchedWitness3 T.axial T.port)) (i : Fin M) (G : T.ExteriorKey → RingTags M → ℝ) :
    (∑ p : Syndrome L × Finset (Bond L), T.drawAt w i p*G (T.exteriorKey p.1) (T.tagState p.1)) =
      ∑ s, syndromeMass w s*G (T.exteriorKey s) (T.tagState s) := by
  let key := (T.bridge i).shiftedLabel (T.shiftAt i)
  let f (s : Syndrome L) := G (T.exteriorKey s) (T.tagState s)
  let test := throughKey key f
  have h : ∀ s, test (key s)=f s := by
    apply throughKey_read
    intro s t eq
    obtain ⟨ext,tag⟩ := T.global_labels_of_pair i eq
    unfold f
    rw [ext,tag]
  have equality := (T.bridge i).shiftedDraw_label_expectation (T.shiftAt i) hw positive free test
  change (∑ p : Syndrome L × Finset (Bond L), T.drawAt w i p*test (key p.1)) =
    ∑ s, syndromeMass w s*test (key s) at equality
  simpa only [h,f] using equality

theorem globalTagDifference_eq_bridge {w pStar : ℝ} (hw : 0<w) (positive : 0<pStar)
    (free : pStar≤graphEvent (pinchedGraph3 (L:=L) T.axial T.port) (parameter (fun _ => w))
      (pinchedWitness3 T.axial T.port))
    (base : FillingSection L) (χ : SecondHomology L →ₗ[Bit] Bit) (f : Syndrome L → ℝ) (i : Fin M) :
    T.tagDifference w χ f i=(T.bridge i).shiftedBridgeDifference (T.shiftAt i) w (T.gaugeSection base) χ
      (T.meanAt w f) := by
  rw [tagDifference,← T.drawAt_global_expectation hw positive free i (T.tagStep w χ f i)]
  unfold AdjacentBridge3.shiftedBridgeDifference
  apply Finset.sum_congr rfl
  intro p _
  by_cases active : p.2∈T.supportsAt i
  · obtain ⟨ext,tag⟩ := T.wordAt_tagState i p.1 p.2 active
    change T.drawAt w i p*T.tagStep w χ f i (T.exteriorKey p.1) (T.tagState p.1) =
      T.drawAt w i p*(T.meanAt w f p.1-scanSign (T.gaugeSection base) χ p.1 (T.wordAt i p.2)*
        T.meanAt w f (runPlaquettes p.1 (T.wordAt i p.2)))^2
    rw [T.wordAt_scanSign base χ i p.1 p.2 active]
    simp only [meanAt,tagStep,ext,tag]
  · let old := (translateSample3 (T.shiftAt i)).symm p
    have off : old∉(T.bridge i).inputs := fun yes =>
      active (((T.bridge i).mem_shiftedSupports (T.shiftAt i) p.2).mpr ((T.bridge i).inputs_valid yes))
    have noMass : T.drawAt w i p=0 := (T.bridge i).draw_zero_off_inputs hw positive free off
    change T.drawAt w i p*_ = T.drawAt w i p*_
    rw [noMass,zero_mul,zero_mul]

theorem tagDifference_le_bridge {w pStar : ℝ} (hw : 0<w) (positive : 0<pStar)
    (free : pStar≤graphEvent (pinchedGraph3 (L:=L) T.axial T.port) (parameter (fun _ => w))
      (pinchedWitness3 T.axial T.port))
    (base : FillingSection L) (χ : SecondHomology L →ₗ[Bit] Bit) (f : Syndrome L → ℝ) (i : Fin M) :
    T.tagDifference w χ f i ≤ 3*(T.bridge i).shiftedBridgeDifference (T.shiftAt i) w
      (T.gaugeSection base) χ f+6*(2/pStar)^2*T.residual w f := by
  rw [T.globalTagDifference_eq_bridge hw positive free base χ f i]
  exact (T.bridge i).shiftedBridgeDifference_replace_endpoints (T.shiftAt i) hw positive free
    (T.gaugeSection base) χ (T.meanAt w f) f

end
end PaperA.Relay.ThreeTorus.PinchedStationRing3

-/
-- P1 END PaperA.RelayChamberThreeRingBridgeMeans

-- P1 SOURCE PaperA.RelayChamberThreeRingBridges block
/-
module

public import PaperA.RelayChamberThreeRingSigns

/-! The shifted bridges use the two charts of the single station ring.
Their native endpoints keep the global exterior, flip exactly the two
adjacent tags, and read the common section's seam phase. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical BigOperators symmDiff
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.Ising PaperA.Relay.Tube PaperA.Relay.Current

variable {L R M : ℕ} [NeZero L] {normal : Axis}

theorem syndromeBits_translate_edge (δ : Vertex L) (s : Syndrome L) (e : Bond L) :
    syndromeBits (translateSyndrome3 δ s) (translateBond3 δ e)=syndromeBits s e :=
  Finsupp.mapDomain_apply_of_injective (translateBond3 δ).injective s.val e

theorem syndromeBits_untranslate_edge (δ : Vertex L) (s : Syndrome L) (e : Bond L) :
    syndromeBits ((translateSyndromeEquiv3 δ).symm s) e=syndromeBits s (translateBond3 δ e) := by
  let g := translateSyndromeEquiv3 δ
  have value := syndromeBits_translate_edge δ (g.symm s) e
  change syndromeBits (g (g.symm s)) (translateBond3 δ e)=_ at value
  rw [g.apply_symm_apply] at value
  exact value.symm

theorem plaquetteMask3_translate (δ : Vertex L) (word : List (Plaquette L)) :
    plaquetteMask3 (word.map (translateBond3 δ))=(plaquetteMask3 word).map (translateBond3 δ) := by
  have zero : translateSyndrome3 δ (0 : Syndrome L)=0 := by
    apply Subtype.ext
    change translateBondChain3 δ 0=0
    exact map_zero _
  have act := translateSyndrome3_scan δ (0 : Syndrome L) word
  rw [zero] at act
  have supports := congrArg syndromeSupport act
  rw [translateSyndrome3_support] at supports
  have mask (w : List (Plaquette L)) : syndromeSupport (runPlaquettes (0 : Syndrome L) w)=plaquetteMask3 w := by
    unfold syndromeSupport plaquetteMask3
    rw [runPlaquettes_val]
    change (0+plaquetteTrace w).support=_
    rw [zero_add]
  rw [mask,mask] at supports
  exact supports.symm

namespace PinchedStationRing3

variable (T : PinchedStationRing3 L R M normal)

abbrev wordAt (i : Fin M) := (T.bridge i).shiftedWord (T.shiftAt i)
abbrev supportsAt (i : Fin M) := (T.bridge i).shiftedSupports (T.shiftAt i)
abbrev drawAt (w : ℝ) (i : Fin M) := (T.bridge i).shiftedDraw (T.shiftAt i) w

theorem bridge_left_chart (i : Fin M) (e : Bond L) :
    e∈(T.bridge i).pair.leftTube.edges ↔ translateBond3 (T.shiftAt i) e∈(T.tube i).edges := by
  rw [chartEdges_mem,chartEdges_mem]
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨b,(T.bridge_left_edge i b).symm⟩
  · rintro ⟨b,hb⟩
    exact ⟨b,(translateBond3 _).injective ((T.bridge_left_edge i b).trans hb)⟩

theorem bridge_right_chart (i : Fin M) (e : Bond L) :
    e∈(T.bridge i).pair.rightTube.edges ↔ translateBond3 (T.shiftAt i) e∈(T.tube (T.next i)).edges := by
  rw [chartEdges_mem,chartEdges_mem]
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨b,(T.bridge_right_edge i b).symm⟩
  · rintro ⟨b,hb⟩
    exact ⟨b,(translateBond3 _).injective ((T.bridge_right_edge i b).trans hb)⟩

theorem wordAt_mask (i : Fin M) (ω : Finset (Bond L)) (h : ω∈T.supportsAt i) :
    plaquetteMask3 (T.wordAt i ω)⊆T.tubeEdges {i,T.next i} := by
  let A := T.bridge i
  let old := (Equiv.finsetCongr (translateBondEquiv3 (T.shiftAt i))).symm ω
  have active := (A.mem_shiftedSupports (T.shiftAt i) ω).mp h
  let W := A.walkWitness old active
  have oldBound : plaquetteMask3 (A.word old)⊆A.pair.leftTube.edges∪A.pair.rightTube.edges := by
    rw [A.word_mask old active]
    refine pairWalkMask_subset W.leftWalk W.rightWalk _ ?_ ?_
    · intro e he
      obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp (W.leftSupported e he)
      exact Finset.mem_union.mpr (.inl (chartEdges_image _ _))
    · intro e he
      obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp (W.rightSupported e he)
      exact Finset.mem_union.mpr (.inr (chartEdges_image _ _))
  change plaquetteMask3 ((A.word old).map (translateBond3 (T.shiftAt i)))⊆_
  rw [plaquetteMask3_translate]
  intro e he
  obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp he
  rcases Finset.mem_union.mp (oldBound hb) with hl | hr
  · exact (T.mem_tubeEdges _ _).mpr ⟨i,by simp,(T.bridge_left_chart i b).mp hl⟩
  · exact (T.mem_tubeEdges _ _).mpr ⟨T.next i,by simp,(T.bridge_right_chart i b).mp hr⟩

def cutBit (i : Fin M) (s : Syndrome L) : Bit :=
  chartRestrict (T.tube i).embed (syndromeBits s) (closingCut3 T.axial T.count)

theorem tag_eq_cut_add (i : Fin M) (s : Syndrome L) :
    T.tag s i=T.cutBit i s+T.cutBit i (T.anchor s) := rfl

theorem bridge_left_cut (i : Fin M) (s : Syndrome L) :
    ((T.bridge i).shiftedLabel (T.shiftAt i) s).2.1=T.cutBit i s := by
  change syndromeBits ((translateSyndromeEquiv3 (T.shiftAt i)).symm s)
    ((T.bridge i).pair.leftTube.embed.edge (closingCut3 T.axial T.count))=_
  rw [syndromeBits_untranslate_edge,T.bridge_left_edge]
  rfl

theorem bridge_right_cut (i : Fin M) (s : Syndrome L) :
    ((T.bridge i).shiftedLabel (T.shiftAt i) s).2.2=T.cutBit (T.next i) s := by
  change syndromeBits ((translateSyndromeEquiv3 (T.shiftAt i)).symm s)
    ((T.bridge i).pair.rightTube.embed.edge (closingCut3 T.axial T.count))=_
  rw [syndromeBits_untranslate_edge,T.bridge_right_edge]
  rfl

def tagToggle (_ : PinchedStationRing3 L R M normal) (i j : Fin M) : Bits (Fin M) := Pi.single i 1+Pi.single j 1

theorem tagToggle_left {i j : Fin M} (h : i≠j) : T.tagToggle i j i=1 := by
  simp [tagToggle,Pi.single_eq_of_ne h]

theorem tagToggle_right {i j : Fin M} (h : i≠j) : T.tagToggle i j j=1 := by
  simp [tagToggle,Pi.single_eq_of_ne h.symm]

theorem tagToggle_off {i j k : Fin M} (hi : k≠i) (hj : k≠j) : T.tagToggle i j k=0 := by
  simp [tagToggle,Pi.single_eq_of_ne hi,Pi.single_eq_of_ne hj]

theorem tag_eq_pair_flip {s t : Syndrome L} {i j : Fin M} (distinct : i≠j)
    (exterior : T.exterior s=T.exterior t)
    (first : T.cutBit i t=T.cutBit i s+1) (last : T.cutBit j t=T.cutBit j s+1)
    (off : ∀ k, k≠i → k≠j → T.part s k=T.part t k) :
    T.tag t=T.tag s+T.tagToggle i j := by
  funext k
  change T.tag t k=T.tag s k+T.tagToggle i j k
  by_cases hi : k=i
  · subst k
    rw [T.tagToggle_left distinct,T.tag_eq_cut_add i t,T.tag_eq_cut_add i s,T.anchor_eq exterior,first]
    abel
  · by_cases hj : k=j
    · subst k
      rw [T.tagToggle_right distinct,T.tag_eq_cut_add j t,T.tag_eq_cut_add j s,T.anchor_eq exterior,last]
      abel
    · rw [T.tagToggle_off hi hj,add_zero]
      exact congrArg (fun u : T.LocalBits => u (closingCut3 T.axial T.count)) (off k hi hj).symm

theorem wordAt_labels (i : Fin M) (s : Syndrome L) (ω : Finset (Bond L)) (h : ω∈T.supportsAt i) :
    T.labels (runPlaquettes s (T.wordAt i ω))=(T.exterior s,T.tag s+T.tagToggle i (T.next i)) := by
  let A := T.bridge i
  let t := runPlaquettes s (T.wordAt i ω)
  obtain ⟨ext,parts⟩ := T.exterior_and_parts_of_update (syndromeBits_run_word s (T.wordAt i ω))
    (T.wordAt_mask i ω h)
  have update := A.shifted_endpoint_key (T.shiftAt i) s ω h
  have left := congrArg (fun z : A.Label => z.2.1) update
  have right := congrArg (fun z : A.Label => z.2.2) update
  change (A.shiftedLabel (T.shiftAt i) t).2.1=(A.shiftedLabel (T.shiftAt i) s).2.1+1 at left
  change (A.shiftedLabel (T.shiftAt i) t).2.2=(A.shiftedLabel (T.shiftAt i) s).2.2+1 at right
  rw [T.bridge_left_cut,T.bridge_left_cut] at left
  rw [T.bridge_right_cut,T.bridge_right_cut] at right
  exact Prod.ext ext.symm (T.tag_eq_pair_flip (T.next_ne i).symm ext left right
    (fun k noI noJ => parts k (by simp [noI,noJ])))

theorem wordAt_scanSign (base : FillingSection L) (χ : SecondHomology L →ₗ[Bit] Bit)
    (i : Fin M) (s : Syndrome L) (ω : Finset (Bond L)) (h : ω∈T.supportsAt i) :
    scanSign (T.gaugeSection base) χ s (T.wordAt i ω)=T.stepPhase χ i := by
  have tags := congrArg Prod.snd (T.wordAt_labels i s ω h)
  have flip₁ := congrFun tags i
  have flip₂ := congrFun tags (T.next i)
  change T.tag (runPlaquettes s (T.wordAt i ω)) i=T.tag s i+T.tagToggle i (T.next i) i at flip₁
  change T.tag (runPlaquettes s (T.wordAt i ω)) (T.next i)=T.tag s (T.next i)+
    T.tagToggle i (T.next i) (T.next i) at flip₂
  rw [T.tagToggle_left (T.next_ne i).symm] at flip₁
  rw [T.tagToggle_right (T.next_ne i).symm] at flip₂
  exact T.adjacent_scanSign base χ i s (T.wordAt i ω) (T.wordAt_mask i ω h) flip₁ flip₂
    ((T.bridge i).shiftedWord_confined (T.shiftAt i) ω h)

end PinchedStationRing3
end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreeRingBridges

-- P1 SOURCE PaperA.RelayChamberThreeRingExterior block
/-
module

public import PaperA.RelayChamberThreeStationRing

/-! Split a three-dimensional physical syndrome at the full native
station ring. At fixed exterior, each tube increment is even and their
axial cut coefficients have even total parity. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus.PinchedStationRing3

noncomputable section
open scoped Classical BigOperators symmDiff
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.Ising PaperA.Relay.Tube PaperA.Relay.Current

variable {L R M : ℕ} [NeZero L] {normal : Axis}
variable (T : PinchedStationRing3 L R M normal)

def tubeEdges (sites : Finset (Fin M)) : Finset (Bond L) :=
  sites.biUnion fun i => (T.tube i).edges

abbrev allEdges := T.tubeEdges Finset.univ

theorem mem_tubeEdges (sites : Finset (Fin M)) (e : Bond L) :
    e∈T.tubeEdges sites ↔ ∃ i∈sites, e∈(T.tube i).edges := Finset.mem_biUnion

theorem tubeEdges_subset (sites : Finset (Fin M)) : T.tubeEdges sites ⊆ T.allEdges := by
  intro e h
  obtain ⟨i,_,atSite⟩ := (T.mem_tubeEdges sites e).mp h
  exact (T.mem_tubeEdges Finset.univ e).mpr ⟨i,Finset.mem_univ _,atSite⟩

theorem tubeEdges_disjoint {sites : Finset (Fin M)} {i : Fin M} (off : i∉sites) :
    Disjoint (T.tubeEdges sites) (T.tube i).edges := by
  rw [Finset.disjoint_left]
  intro e yes atI
  obtain ⟨j,hj,atJ⟩ := (T.mem_tubeEdges sites e).mp yes
  have different : j≠i := by
    intro eq
    exact off (eq ▸ hj)
  exact Finset.disjoint_left.mp (T.edge_apart different) atJ atI

def exterior (s : Syndrome L) : Bits (Bond L) :=
  fun e => if e∈T.allEdges then 0 else syndromeBits s e

theorem exterior_eq_iff {s t : Syndrome L} :
    T.exterior s=T.exterior t ↔ ∀ e∉T.allEdges, syndromeBits s e=syndromeBits t e := by
  constructor
  · intro h e off
    simpa only [exterior,ite_eq_right off] using congrFun h e
  · intro h
    funext e
    by_cases inTube : e∈T.allEdges
    · simp [exterior,inTube]
    · simpa only [exterior,ite_eq_right inTube] using h e inTube

abbrev ExteriorKey := Set.range T.exterior

def exteriorKey (s : Syndrome L) : T.ExteriorKey := ⟨T.exterior s,⟨s,rfl⟩⟩

def anchorOn (k : T.ExteriorKey) : Syndrome L := k.property.choose

def anchor (s : Syndrome L) : Syndrome L := T.anchorOn (T.exteriorKey s)

theorem anchor_exterior (s : Syndrome L) : T.exterior (T.anchor s)=T.exterior s :=
  (T.exteriorKey s).property.choose_spec

theorem anchor_eq {s t : Syndrome L} (h : T.exterior s=T.exterior t) :
    T.anchor s=T.anchor t :=
  congrArg T.anchorOn (Subtype.ext h)

abbrev LocalBits := Bits (PinchedBond3 (L:=L) (R:=R) T.axial)

def part (s : Syndrome L) (i : Fin M) : T.LocalBits :=
  chartRestrict (T.tube i).embed (syndromeBits s+syndromeBits (T.anchor s))

def extendParts (u : Fin M → T.LocalBits) : Bits (Bond L) :=
  ∑ i, chartExtend (T.tube i).embed (u i)

theorem extendParts_off (u : Fin M → T.LocalBits) {e : Bond L} (h : e∉T.allEdges) :
    T.extendParts u e=0 := by
  unfold extendParts
  rw [Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  exact chartExtend_off _ _ (fun hit => h ((T.mem_tubeEdges _ _).mpr ⟨i,Finset.mem_univ _,hit⟩))

theorem extendParts_at (u : Fin M → T.LocalBits) (i : Fin M)
    (e : PinchedBond3 (L:=L) (R:=R) T.axial) :
    T.extendParts u ((T.tube i).embed.edge e)=u i e := by
  unfold extendParts
  rw [Finset.sum_apply,Finset.sum_eq_single i]
  · exact chartExtend_image _ _ _
  · intro j _ diff
    exact chartExtend_off _ _ (fun h => Finset.disjoint_left.mp (T.edge_apart diff) h (chartEdges_image _ _))
  · simp

theorem split_supported (q : Bits (Bond L)) (off : ∀ e∉T.allEdges, q e=0) :
    T.extendParts (fun i => chartRestrict (T.tube i).embed q)=q := by
  funext e
  by_cases hit : e∈T.allEdges
  · obtain ⟨i,_,hi⟩ := (T.mem_tubeEdges _ _).mp hit
    obtain ⟨b,rfl⟩ := (chartEdges_mem _ _).mp hi
    exact T.extendParts_at _ i b
  · rw [T.extendParts_off _ hit,off e hit]

theorem split_delta (s : Syndrome L) :
    T.extendParts (T.part s)=syndromeBits s+syndromeBits (T.anchor s) := by
  apply T.split_supported
  intro e off
  change syndromeBits s e+syndromeBits (T.anchor s) e=0
  rw [(T.exterior_eq_iff.mp (T.anchor_exterior s)) e off,ZModModule.add_self]

theorem local_even_of_supported {q : Bits (Bond L)} (off : ∀ e∉T.allEdges, q e=0)
    (closed : even (graph L) q) (i : Fin M) :
    even (T.tube i).localGraph (chartRestrict (T.tube i).embed q) := by
  change (incident (graph L)).mulVecLin q=0 at closed
  rw [← T.split_supported q off] at closed
  unfold extendParts at closed
  rw [map_sum] at closed
  funext v
  have eval := congrFun closed ((T.tube i).embed.vertex v)
  rw [Finset.sum_apply,Finset.sum_eq_single i] at eval
  · exact (chartEmbed_boundary_image _ _ _).symm.trans eval
  · intro j _ diff
    exact chartEmbed_boundary_off _ _ (fun h => Set.disjoint_left.mp (T.vertex_apart diff) h ⟨v,rfl⟩)
  · simp

theorem part_even (s : Syndrome L) (i : Fin M) :
    even (T.tube i).localGraph (T.part s i) := by
  apply T.local_even_of_supported
  · intro e off
    change syndromeBits s e+syndromeBits (T.anchor s) e=0
    rw [(T.exterior_eq_iff.mp (T.anchor_exterior s)) e off,ZModModule.add_self]
  · change (incident (graph L)).mulVecLin (syndromeBits s+syndromeBits (T.anchor s))=0
    rw [map_add,(syndromeBits_physical s).1,(syndromeBits_physical (T.anchor s)).1,add_zero]

theorem extendParts_even (u : Fin M → T.LocalBits)
    (h : ∀ i, even (T.tube i).localGraph (u i)) : even (graph L) (T.extendParts u) := by
  change (incident (graph L)).mulVecLin (T.extendParts u)=0
  rw [extendParts,map_sum]
  exact Finset.sum_eq_zero (fun i _ => chartEmbed_even _ _ (h i))

def tag (s : Syndrome L) : Bits (Fin M) :=
  fun i => T.part s i (closingCut3 T.axial T.count)

theorem extendParts_winding (u : Fin M → T.LocalBits) (j : Axis) :
    windingBits L (T.extendParts u) j =
      if j=T.axial then ∑ i, u i (closingCut3 T.axial T.count) else 0 := by
  rw [extendParts,map_sum,Finset.sum_apply]
  by_cases same : j=T.axial <;> simp only [PinchedTubeChart3.extend_winding _ T.count,same,ite_true,ite_false,
    Finset.sum_const_zero]

theorem sum_tags (s : Syndrome L) : ∑ i, T.tag s i=0 := by
  have zero : windingBits L (syndromeBits s+syndromeBits (T.anchor s))=0 := by
    rw [map_add,(syndromeBits_physical s).2,(syndromeBits_physical (T.anchor s)).2,add_zero]
  have atAxis := T.extendParts_winding (T.part s) T.axial
  rw [T.split_delta,zero,Pi.zero_apply,ite_eq_left rfl] at atAxis
  exact atAxis.symm

def labels (s : Syndrome L) : Bits (Bond L) × Bits (Fin M) := (T.exterior s,T.tag s)

abbrev Label := Set.range T.labels

instance labelFintype : Fintype T.Label := Fintype.ofFinite _

def label (s : Syndrome L) : T.Label := ⟨T.labels s,⟨s,rfl⟩⟩

theorem label_eq_iff {s t : Syndrome L} : T.label s=T.label t ↔ T.exterior s=T.exterior t ∧ T.tag s=T.tag t := by
  constructor
  · intro eq
    exact ⟨congrArg (fun k : T.Label => k.val.1) eq,congrArg (fun k : T.Label => k.val.2) eq⟩
  · rintro ⟨hs,ht⟩
    exact Subtype.ext (Prod.ext hs ht)

theorem part_eq_of_agree {s t : Syndrome L} {i : Fin M} (ext : T.exterior s=T.exterior t)
    (agree : ∀ e∈(T.tube i).edges, syndromeBits s e=syndromeBits t e) : T.part s i=T.part t i := by
  funext b
  change syndromeBits s ((T.tube i).embed.edge b)+syndromeBits (T.anchor s) ((T.tube i).embed.edge b)=_
  rw [T.anchor_eq ext,agree _ (chartEdges_image _ _)]
  rfl

theorem exterior_and_parts_of_update {s t : Syndrome L} {D : Finset (Bond L)}
    (update : syndromeBits t=syndromeBits s+edgeBits D) {sites : Finset (Fin M)}
    (support : D⊆T.tubeEdges sites) :
    T.exterior s=T.exterior t ∧ ∀ i∉sites, T.part s i=T.part t i := by
  have read (e : Bond L) (off : e∉D) : syndromeBits s e=syndromeBits t e := by
    rw [update,Pi.add_apply,show edgeBits D e=0 by simp [edgeBits,off],add_zero]
  have exterior : T.exterior s=T.exterior t := T.exterior_eq_iff.mpr fun e off =>
    read e (fun he => off (T.tubeEdges_subset sites (support he)))
  exact ⟨exterior,fun i off => T.part_eq_of_agree exterior (fun e he =>
    read e (fun hd => Finset.disjoint_left.mp (T.tubeEdges_disjoint off) (support hd) he))⟩

theorem tags_of_update {s t : Syndrome L} {D : Finset (Bond L)}
    (update : syndromeBits t=syndromeBits s+edgeBits D)
    (exterior : T.exterior s=T.exterior t) (i : Fin M) :
    T.tag t i=T.tag s i+edgeBits D ((T.tube i).embed.edge (closingCut3 T.axial T.count)) := by
  change syndromeBits t _+syndromeBits (T.anchor t) _=(syndromeBits s _+syndromeBits (T.anchor s) _)+_
  rw [update,Pi.add_apply,T.anchor_eq exterior]
  abel

theorem syndromeBits_run_word (s : Syndrome L) (word : List (Plaquette L)) :
    syndromeBits (runPlaquettes s word)=syndromeBits s+edgeBits (plaquetteMask3 word) := by
  funext e
  change (runPlaquettes s word).val e=s.val e+edgeBits (plaquetteMask3 word) e
  rw [runPlaquettes_val,Finsupp.add_apply,← bondMask_apply]
  change _=s.val e+bondMask (plaquetteTrace word).support e
  rw [bondMask_supportOf]

end
end PaperA.Relay.ThreeTorus.PinchedStationRing3

-/
-- P1 END PaperA.RelayChamberThreeRingExterior

-- P1 SOURCE PaperA.RelayChamberThreeRingFibers block
/-
module

public import PaperA.RelayChamberThreeRingBridges
public import PaperA.RelayChamberTagRing

/-! At fixed exterior and even relative tags, the actual physical
syndrome fiber is the dependent product of the fixed-tag tube cycles. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus.PinchedStationRing3

noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.Ising PaperA.Relay.Tube PaperA.Relay

variable {L R M : ℕ} [NeZero L] {normal : Axis}
variable (T : PinchedStationRing3 L R M normal)

abbrev RingTags (M : ℕ) := ChamberTags (I:=Fin M) 0

def tagState (s : Syndrome L) : RingTags M := ⟨T.tag s,T.sum_tags s⟩

abbrev TubeCycle (i : Fin M) := cycles (T.tube i).localGraph Finset.univ

abbrev TaggedCycle (i : Fin M) (b : Bit) :=
  {u : T.TubeCycle i // u.val (closingCut3 T.axial T.count)=b}

instance taggedCycleFintype (i : Fin M) (b : Bit) : Fintype (T.TaggedCycle i b) := Fintype.ofFinite _

instance exteriorKeyFintype : Fintype T.ExteriorKey := Fintype.ofFinite _

abbrev TagFiber (b : T.ExteriorKey) (tags : RingTags M) :=
  {s : Syndrome L // T.exteriorKey s=b ∧ T.tagState s=tags}

instance tagFiberFintype (b : T.ExteriorKey) (tags : RingTags M) : Fintype (T.TagFiber b tags) :=
  Fintype.ofFinite _

theorem anchorOn_exterior (b : T.ExteriorKey) : T.exterior (T.anchorOn b)=b.val :=
  b.property.choose_spec

theorem label_eq_of_fiber {b : T.ExteriorKey} {tags : RingTags M} (s t : T.TagFiber b tags) :
    T.label s.val=T.label t.val :=
  T.label_eq_iff.mpr ⟨congrArg Subtype.val (s.property.1.trans t.property.1.symm),
    congrArg Subtype.val (s.property.2.trans t.property.2.symm)⟩

def taggedParts {b : T.ExteriorKey} {tags : RingTags M} (s : T.TagFiber b tags) :
    ∀ i, T.TaggedCycle i (tags.val i) :=
  fun i => ⟨⟨T.part s.val i,T.part_even s.val i,fun e h => (h (Finset.mem_univ e)).elim⟩,
    congrFun (congrArg Subtype.val s.property.2) i⟩

def assembleBits (b : T.ExteriorKey) {τ : RingTags M} (p : ∀ i, T.TaggedCycle i (τ.val i)) : Bits (Bond L) :=
  syndromeBits (T.anchorOn b)+T.extendParts (fun i => (p i).val.val)

theorem assembleBits_physical (b : T.ExteriorKey) {τ : RingTags M} (p : ∀ i, T.TaggedCycle i (τ.val i)) :
    even (graph L) (T.assembleBits b p) ∧ windingBits L (T.assembleBits b p)=0 := by
  have closed := T.extendParts_even (fun i => (p i).val.val) (fun i => (p i).val.property.1)
  have noWind : windingBits L (T.extendParts (fun i => (p i).val.val))=0 := by
    funext j
    rw [T.extendParts_winding]
    simp only [(p _).property,τ.property,ite_self,Pi.zero_apply]
  constructor
  · change (incident (graph L)).mulVecLin (T.assembleBits b p)=0
    rw [assembleBits,map_add,(syndromeBits_physical (T.anchorOn b)).1,closed,add_zero]
  · rw [assembleBits,map_add,(syndromeBits_physical (T.anchorOn b)).2,noWind,add_zero]

def assembleState (b : T.ExteriorKey) {τ : RingTags M} (p : ∀ i, T.TaggedCycle i (τ.val i)) : Syndrome L :=
  syndromeOfBits (T.assembleBits b p) (T.assembleBits_physical b p).1 (T.assembleBits_physical b p).2

theorem assembleState_bits (b : T.ExteriorKey) {τ : RingTags M} (p : ∀ i, T.TaggedCycle i (τ.val i)) :
    syndromeBits (T.assembleState b p)=T.assembleBits b p :=
  syndromeBits_ofBits _ (T.assembleBits_physical b p).1 (T.assembleBits_physical b p).2

theorem assembleState_exterior (b : T.ExteriorKey) {τ : RingTags M} (p : ∀ i, T.TaggedCycle i (τ.val i)) :
    T.exteriorKey (T.assembleState b p)=b := by
  apply Subtype.ext
  change T.exterior (T.assembleState b p)=b.val
  rw [← T.anchorOn_exterior b,T.exterior_eq_iff]
  intro e off
  have value := congrFun (T.assembleState_bits b p) e
  rw [value,assembleBits,Pi.add_apply,T.extendParts_off _ off,add_zero]

theorem assembleState_part (b : T.ExteriorKey) {τ : RingTags M} (p : ∀ i, T.TaggedCycle i (τ.val i))
    (i : Fin M) : T.part (T.assembleState b p) i=(p i).val.val := by
  have anchor : T.anchor (T.assembleState b p)=T.anchorOn b := by
    unfold anchor
    rw [T.assembleState_exterior b p]
  funext e
  change syndromeBits (T.assembleState b p) ((T.tube i).embed.edge e)+
    syndromeBits (T.anchor (T.assembleState b p)) ((T.tube i).embed.edge e) = _
  rw [T.assembleState_bits b p,assembleBits,anchor,Pi.add_apply,T.extendParts_at]
  rw [add_right_comm,ZModModule.add_self,zero_add]

def assembleFiber (b : T.ExteriorKey) {τ : RingTags M} (p : ∀ i, T.TaggedCycle i (τ.val i)) :
    T.TagFiber b τ :=
  ⟨T.assembleState b p, T.assembleState_exterior b p, Subtype.ext (funext fun i => by
    change T.part (T.assembleState b p) i (closingCut3 T.axial T.count)=τ.val i
    rw [T.assembleState_part b p i]
    exact (p i).property)⟩

def tagFiberEquiv (b : T.ExteriorKey) (τ : RingTags M) :
    T.TagFiber b τ ≃ ∀ i, T.TaggedCycle i (τ.val i) where
  toFun := T.taggedParts
  invFun := T.assembleFiber b
  left_inv := by
    intro s
    apply Subtype.ext
    apply syndromeBits_injective
    change syndromeBits (T.assembleState b (T.taggedParts s))=syndromeBits s.val
    rw [T.assembleState_bits b,assembleBits]
    have anchor : T.anchor s.val=T.anchorOn b := by unfold anchor; rw [s.property.1]
    change syndromeBits (T.anchorOn b)+T.extendParts (T.part s.val)=_
    rw [T.split_delta,anchor]
    rw [add_left_comm,ZModModule.add_self,add_zero]
  right_inv := by
    intro p
    funext i
    apply Subtype.ext
    apply Subtype.ext
    exact T.assembleState_part b p i

def stateFibers : (Syndrome L) ≃ Σ b : T.ExteriorKey, Σ τ : RingTags M, T.TagFiber b τ where
  toFun s := ⟨T.exteriorKey s,T.tagState s,⟨s,rfl,rfl⟩⟩
  invFun p := p.2.2.val
  left_inv _ := rfl
  right_inv := by
    rintro ⟨b,t,⟨s,hb,ht⟩⟩
    subst b
    subst t
    rfl

theorem sum_states_by_tag (F : Syndrome L → ℝ) :
    (∑ s, F s) = ∑ b : T.ExteriorKey, ∑ τ : RingTags M, ∑ s : T.TagFiber b τ, F s.val := by
  rw [← Equiv.sum_comp T.stateFibers.symm F,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro b _
  exact Fintype.sum_sigma (fun s : Σ τ : RingTags M, T.TagFiber b τ => F s.2.val)

end
end PaperA.Relay.ThreeTorus.PinchedStationRing3

-/
-- P1 END PaperA.RelayChamberThreeRingFibers

-- P1 SOURCE PaperA.RelayChamberThreeRingReadout block
/-
module

public import PaperA.RelayChamberThreeRingTagLaw

/-! The shared physical phase and the actual parity-conditioned tag law
give the signed ring inequality for three-dimensional conditional means. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus.PinchedStationRing3

noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.Ising PaperA.Relay.Tube PaperA.Relay

variable {L R M : ℕ} [NeZero L] {normal : Axis}
variable (T : PinchedStationRing3 L R M normal)

def stationAt (k : ℕ) : Fin M := if h : k<M then ⟨k,h⟩ else T.first

theorem stationAt_val {k : ℕ} (h : k<M) : (T.stationAt k).val=k := by
  rw [stationAt,dite_eq_left h]

theorem stationAt_closed : T.stationAt M=T.stationAt 0 := by
  rw [stationAt,dite_eq_right (lt_irrefl M),stationAt,dite_eq_left (by have := T.multiple; omega)]
  rfl

theorem stationAt_next {k : ℕ} (h : k<M) : T.stationAt (k+1)=T.next (T.stationAt k) := by
  rw [next,T.stationAt_val h,stationAt]

theorem tagToggle_eq_pair (i j : Fin M) : T.tagToggle i j=chamberPairToggle i j := by
  funext k
  by_cases a : k=i <;> by_cases b : k=j <;> simp [tagToggle,chamberPairToggle,Pi.single_apply,a,b]

def flipTags (i : Fin M) : Equiv.Perm (RingTags M) :=
  chamberTagTranslate 0 (chamberPairToggle i (T.next i)) (chamberPairToggle_even _ _)

theorem flipTags_at {k : ℕ} (h : k<M) (τ : RingTags M) :
    T.flipTags (T.stationAt k) τ=chamberTagRingMove 0 T.stationAt k τ := by
  apply Subtype.ext
  change τ.val+chamberPairToggle (T.stationAt k) (T.next (T.stationAt k)) =
    τ.val+chamberPairToggle (T.stationAt k) (T.stationAt (k+1))
  rw [T.stationAt_next h]

theorem wordAt_tagState (i : Fin M) (s : Syndrome L) (ω : Finset (Bond L)) (h : ω∈T.supportsAt i) :
    T.exteriorKey (runPlaquettes s (T.wordAt i ω))=T.exteriorKey s ∧
      T.tagState (runPlaquettes s (T.wordAt i ω))=T.flipTags i (T.tagState s) := by
  have eq := T.wordAt_labels i s ω h
  refine ⟨Subtype.ext (congrArg Prod.fst eq),Subtype.ext ?_⟩
  change T.tag (runPlaquettes s (T.wordAt i ω))=T.tag s+chamberPairToggle i (T.next i)
  rw [← T.tagToggle_eq_pair]
  exact congrArg Prod.snd eq

theorem tagRing_holonomy (χ : SecondHomology L →ₗ[Bit] Bit)
    (detected : spinSign (χ (coordinateSheetClass L normal)) = -1) (τ : RingTags M) :
    signedRingSign (chamberTagRingMove 0 T.stationAt) (fun k _ => T.stepPhase χ (T.stationAt k)) τ M = -1 := by
  let phase (k : ℕ) (_ : RingTags M) := T.stepPhase χ (T.stationAt k)
  let move := chamberTagRingMove 0 T.stationAt
  have earlier : ∀ k<M, signedRingSign move phase τ k=1 := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro before
      rw [signedRingSign,ih (by omega)]
      unfold phase stepPhase
      rw [T.stationAt_val (show k<M by omega),ite_eq_right (by omega),mul_one]
  have pos := T.multiple
  have last : M-1+1=M := by omega
  change signedRingSign move phase τ M = -1
  calc
    _ = signedRingSign move phase τ (M-1+1) := congrArg (signedRingSign move phase τ) last.symm
    _ = _ := by
      rw [signedRingSign,earlier _ (by omega)]
      unfold phase stepPhase
      rw [T.stationAt_val (show M-1<M by omega),ite_eq_left last,detected,one_mul]

theorem tagMass_ring {w pStar : ℝ} (hw : 0<w) (positive : 0<pStar)
    (free : pStar≤graphEvent (pinchedGraph3 (L:=L) T.axial T.port) (parameter (fun _ => w))
      (pinchedWitness3 T.axial T.port))
    (χ : SecondHomology L →ₗ[Bit] Bit) (detected : spinSign (χ (coordinateSheetClass L normal)) = -1)
    (b : T.ExteriorKey) (F : RingTags M → ℝ) :
    4*(∑ τ, T.tagMass w b τ*(F τ)^2) ≤ (M*(2/pStar)^2)*
      ∑ i : Fin M, ∑ τ, T.tagMass w b τ*(F τ-T.stepPhase χ i*F (T.flipTags i τ))^2 := by
  let a := T.tagProbability w b
  let m := T.exteriorMass w b
  let μ (τ : RingTags M) := T.tagMass w b τ/m
  let B : ℝ := 2/pStar
  have bounds (i : Fin M) (t : Bit) : pStar/2 ≤ a i t ∧ a i t≤1 :=
    T.tagProbability_bounds hw positive free b i t
  have B_ge : 1≤B := by
    have low := (bounds T.first 0).1.trans (bounds T.first 0).2
    exact (le_div_iff₀ positive).mpr (by linarith)
  have lower (i : Fin M) (t : Bit) : B⁻¹≤a i t := by
    change (2/pStar)⁻¹≤_
    rw [inv_div]
    exact (bounds i t).1
  have law (t : RingTags M) : μ t=chamberTagLaw 0 a t :=
    (T.exterior_tagLaw w b t).trans (T.tagLaw_normalized w b t).symm
  let move := chamberTagRingMove 0 T.stationAt
  have close (τ : RingTags M) : signedRingPrefix move M τ=τ := by
    change signedRingPrefix (chamberTagRingMove 0 T.stationAt) M τ=τ
    rw [chamberTagRingPrefix]
    apply Subtype.ext
    change τ.val+chamberPairToggle (T.stationAt 0) (T.stationAt M)=τ.val
    rw [T.stationAt_closed,chamberPairToggle,ZModModule.add_self,add_zero]
  have small (i j : Fin M) : (Finset.univ.filter (fun k => chamberPairToggle i j k≠0)).card≤2 := by
    have incl : Finset.univ.filter (fun k => chamberPairToggle i j k≠0)⊆{i,j} := by
      intro k hk
      by_contra absent
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at absent
      exact (Finset.mem_filter.mp hk).2 (by simp [chamberPairToggle,Pi.single_apply,absent.1,absent.2])
    exact (Finset.card_le_card incl).trans (by simpa using Finset.card_insert_le i ({j} : Finset (Fin M)))
  have density (k : ℕ) (_ : k<M) (τ : RingTags M) : μ τ≤B^2 * μ (signedRingPrefix move k τ) := by
    rw [law,law]
    change _≤B^2*chamberTagLaw 0 a (signedRingPrefix (chamberTagRingMove 0 T.stationAt) k τ)
    rw [chamberTagRingPrefix]
    exact chamberTagLaw_translate_le 0 a B_ge lower (fun i t => (bounds i t).2) _ _ 2
      (small (T.stationAt 0) (T.stationAt k)) τ
  have μNonneg (τ : RingTags M) : 0≤μ τ := by
    rw [law]
    exact chamberTagLaw_nonneg 0 a (fun i t => (div_pos positive (by norm_num)).le.trans (bounds i t).1) τ
  have ring :
      4*(∑ τ, μ τ*(F τ)^2) ≤ (M*B^2)* ∑ k ∈ Finset.range M,
        ∑ τ, μ τ*(F τ-T.stepPhase χ (T.stationAt k)*F (move k τ))^2 :=
    signedRing_comparison μ μNonneg move (fun k _ => T.stepPhase χ (T.stationAt k)) (fun k _ => T.stepPhase_sq χ (T.stationAt k))
      M (B^2) close (T.tagRing_holonomy χ detected) density F
  let g (k : ℕ) := ∑ τ, μ τ*(F τ-T.stepPhase χ (T.stationAt k)*F (T.flipTags (T.stationAt k) τ))^2
  have stepSum :
      (∑ k ∈ Finset.range M, ∑ τ, μ τ *
        (F τ-T.stepPhase χ (T.stationAt k)*F (move k τ))^2) =
      ∑ i : Fin M, ∑ τ, μ τ*(F τ-T.stepPhase χ i*F (T.flipTags i τ))^2 := by
    have view : (∑ i : Fin M,g i.val) = ∑ k ∈ Finset.range M,g k := Fin.sum_univ_eq_sum_range g M
    calc
      _ = ∑ k ∈ Finset.range M,g k := by
        apply Finset.sum_congr rfl
        intro k hk
        have h := Finset.mem_range.mp hk
        unfold g
        simp_rw [T.flipTags_at h]
        rfl
      _ = ∑ i : Fin M,g i.val := view.symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        have eq : T.stationAt i.val=i := Fin.ext (T.stationAt_val i.isLt)
        unfold g
        rw [eq]
  rw [stepSum] at ring
  have scale (G : RingTags M → ℝ) :
      m*(∑ τ, μ τ*G τ)=∑ τ, T.tagMass w b τ*G τ := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro τ _
    change m*((T.tagMass w b τ/m)*G τ)=_
    rw [← mul_assoc,mul_comm m,div_mul_cancel₀ _ (T.exteriorMass_pos w b).ne']
  have mpos : 0 ≤ m := (T.exteriorMass_pos w b).le
  calc
    _ = m*(4*(∑ τ, μ τ*(F τ)^2)) := by rw [mul_left_comm m 4,scale]
    _ ≤ m*((M*B^2)*∑ i : Fin M, ∑ τ, μ τ*(F τ-T.stepPhase χ i*F (T.flipTags i τ))^2) :=
      mul_le_mul_of_nonneg_left ring mpos
    _ = _ := by
      rw [mul_left_comm m,Finset.mul_sum]
      exact congrArg ((M*B^2)* ·) (Finset.sum_congr rfl fun i _ =>
        scale (fun τ => (F τ-T.stepPhase χ i*F (T.flipTags i τ))^2))

def tagMean (w : ℝ) (f : Syndrome L → ℝ) (b : T.ExteriorKey) (τ : RingTags M) : ℝ :=
  (∑ s : T.TagFiber b τ, syndromeMass w s.val*f s.val)/T.tagMass w b τ

def meanAt (w : ℝ) (f : Syndrome L → ℝ) (s : Syndrome L) : ℝ :=
  T.tagMean w f (T.exteriorKey s) (T.tagState s)

def tagStep (w : ℝ) (χ : SecondHomology L →ₗ[Bit] Bit) (f : Syndrome L → ℝ) (i : Fin M)
    (b : T.ExteriorKey) (τ : RingTags M) : ℝ :=
  (T.tagMean w f b τ-T.stepPhase χ i*T.tagMean w f b (T.flipTags i τ))^2

def tagDifference (w : ℝ) (χ : SecondHomology L →ₗ[Bit] Bit) (f : Syndrome L → ℝ) (i : Fin M) : ℝ :=
  ∑ s, syndromeMass w s*T.tagStep w χ f i (T.exteriorKey s) (T.tagState s)

def meanSquare (w : ℝ) (f : Syndrome L → ℝ) : ℝ := ∑ s, syndromeMass w s*(T.meanAt w f s)^2

def residual (w : ℝ) (f : Syndrome L → ℝ) : ℝ := ∑ s, syndromeMass w s*(T.meanAt w f s-f s)^2

theorem meanAt_eq_on_fiber (w : ℝ) (f : Syndrome L → ℝ) {b : T.ExteriorKey} {τ : RingTags M}
    (s : T.TagFiber b τ) : T.meanAt w f s.val=T.tagMean w f b τ := by
  rw [meanAt,s.property.1,s.property.2]

theorem sum_label_masses (w : ℝ) (G : T.ExteriorKey → RingTags M → ℝ) :
    (∑ s, syndromeMass w s*G (T.exteriorKey s) (T.tagState s)) =
      ∑ b : T.ExteriorKey, ∑ τ : RingTags M, T.tagMass w b τ*G b τ := by
  rw [T.sum_states_by_tag (fun s => syndromeMass w s*G (T.exteriorKey s) (T.tagState s))]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro τ _
  rw [tagMass,Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ => by rw [s.property.1,s.property.2]

theorem averaged_tagRing {w pStar : ℝ} (hw : 0<w) (positive : 0<pStar)
    (free : pStar≤graphEvent (pinchedGraph3 (L:=L) T.axial T.port) (parameter (fun _ => w))
      (pinchedWitness3 T.axial T.port))
    (χ : SecondHomology L →ₗ[Bit] Bit) (detected : spinSign (χ (coordinateSheetClass L normal)) = -1)
    (f : Syndrome L → ℝ) :
    4*T.meanSquare w f ≤ (M*(2/pStar)^2)*∑ i, T.tagDifference w χ f i := by
  unfold meanSquare tagDifference meanAt
  rw [T.sum_label_masses w (fun b t => (T.tagMean w f b t)^2)]
  simp_rw [T.sum_label_masses w (T.tagStep w χ f _)]
  rw [Finset.sum_comm (s:=(Finset.univ : Finset (Fin M))),Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_le_sum (fun b _ => T.tagMass_ring hw positive free χ detected b (T.tagMean w f b))

theorem norm_decomposition {w pStar : ℝ} (hw : 0<w) (positive : 0<pStar)
    (free : pStar≤graphEvent (pinchedGraph3 (L:=L) T.axial T.port) (parameter (fun _ => w))
      (pinchedWitness3 T.axial T.port)) (f : Syndrome L → ℝ) :
    (∑ s, syndromeMass w s*(f s)^2)=T.residual w f+T.meanSquare w f := by
  unfold residual meanSquare
  rw [← Finset.sum_add_distrib]
  rw [T.sum_states_by_tag (fun s => syndromeMass w s*(f s)^2),
    T.sum_states_by_tag (fun s => syndromeMass w s*(T.meanAt w f s-f s)^2+
      syndromeMass w s*(T.meanAt w f s)^2)]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro τ _
  let M := T.tagMean w f b τ
  let P (s : T.TagFiber b τ) := syndromeMass w s.val
  have denom : 0<T.tagMass w b τ := T.tagMass_pos hw positive free b τ
  have sum : (∑ s : T.TagFiber b τ, P s*f s.val)=T.tagMass w b τ*M := by
    change _ = T.tagMass w b τ*((∑ s : T.TagFiber b τ, P s*f s.val)/T.tagMass w b τ)
    rw [mul_comm (T.tagMass w b τ),div_mul_cancel₀ _ denom.ne']
  simp_rw [T.meanAt_eq_on_fiber w f]
  change (∑ s, P s*(f s.val)^2) = ∑ s, (P s*(M-f s.val)^2+P s*M^2)
  have term (s : T.TagFiber b τ) : P s*(M-f s.val)^2+P s*M^2 =
      P s*(f s.val)^2+(2*M^2)*P s-(2*M)*(P s*f s.val) := by ring
  simp only [term,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,sum]
  change _ = _+(2*M^2)*T.tagMass w b τ-2*M*(T.tagMass w b τ*M)
  ring

end
end PaperA.Relay.ThreeTorus.PinchedStationRing3

-/
-- P1 END PaperA.RelayChamberThreeRingReadout

-- P1 SOURCE PaperA.RelayChamberThreeRingSection block
/-
module

public import PaperA.RelayChamberThreeRingExterior

/-! A common filling section for the entire pinched station ring.
The reference strips carry the axial tags; each tube correction only
depends on its own increment relative to the exterior anchor. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus.PinchedStationRing3

noncomputable section
open scoped Classical BigOperators Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.Ising PaperA.Relay.Tube

variable {L R M : ℕ} [NeZero L] {normal : Axis}
variable (T : PinchedStationRing3 L R M normal)

def circle (i : Fin M) : Chain (Word L 3) := straightAxialCircle3 normal T.height (T.position i)

def prefixStrip (i : Fin M) : Chain (Word L 3) :=
  straightStrip3 normal T.height T.origin (T.offset i.val)

def ringStrip (i : Fin M) : Chain (Word L 3) :=
  straightStrip3 normal T.height (T.position i) (T.gap i.val)

def fullStrip : Chain (Word L 3) := straightStrip3 normal T.height T.origin L

theorem prefix_boundary (i : Fin M) :
    Grid.d 3 (T.prefixStrip i)=T.circle T.first+T.circle i := by
  rw [prefixStrip,straightStrip3_boundary,circle,circle,T.position_first]
  rfl

theorem prefix_first : T.prefixStrip T.first=0 := by
  rw [prefixStrip,T.offset_first]
  simp [straightStrip3]

theorem prefix_step (i : Fin M) :
    T.prefixStrip i+T.ringStrip i = straightStrip3 normal T.height T.origin (T.offset (i.val+1)) := by
  rw [T.offset_succ,straightStrip3_append]
  rfl

theorem prefix_pair_strip (i : Fin M) :
    T.prefixStrip i+T.prefixStrip (T.next i)+T.ringStrip i =
      if i.val+1=M then T.fullStrip else 0 := by
  by_cases h : i.val+1<M
  · have no : i.val+1 ≠ M := by omega
    rw [add_right_comm,T.prefix_step,ite_eq_right no]
    have same : T.prefixStrip (T.next i) =
        straightStrip3 normal T.height T.origin (T.offset (i.val+1)) := by
      simp only [prefixStrip,next,dite_eq_left h]
    rw [same,ZModModule.add_self]
  · have seam : i.val+1=M := by have := i.isLt; omega
    rw [ite_eq_left seam,next,dite_eq_right h,T.prefix_first,add_zero,T.prefix_step,seam,T.offset_period]
    rfl

theorem fullStrip_closed : Grid.d 3 T.fullStrip=0 := by
  rw [fullStrip,straightStrip3_boundary,Fin.natCast_self,add_zero,ZModModule.add_self]

def fullStripCycle : twoCycles L :=
  ⟨T.fullStrip,straightStrip3_grade _ _ _ _,T.fullStrip_closed⟩

theorem fullStrip_class : (twoBoundaries L).mkQ T.fullStripCycle=coordinateSheetClass L normal := by
  have ref := straightStripRing3_class normal T.height T.origin [L] (by simp)
  have read : straightStripRing3 normal T.height T.origin [L]=T.fullStrip := by
    rw [straightStripRing3_eq]
    simp [fullStrip]
  exact ((congrArg (twoBoundaries L).mkQ (Subtype.ext read)).symm.trans ref)

def tagStrips (a : Bits (Fin M)) : Chain (Word L 3) := ∑ i, a i • T.prefixStrip i

theorem tagStrips_grade (a : Bits (Fin M)) : T.tagStrips a ∈ grade 2 := by
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (straightStrip3_grade _ _ _ _))

theorem tagStrips_boundary {a : Bits (Fin M)} (even : ∑ i, a i=0) :
    Grid.d 3 (T.tagStrips a)=∑ i, a i • T.circle i := by
  simp only [tagStrips,map_sum,map_smul,T.prefix_boundary,smul_add,Finset.sum_add_distrib]
  rw [← Finset.sum_smul,even,zero_smul,zero_add]

theorem tagStrips_pair {a b : Bits (Fin M)} (i : Fin M)
    (first : b i=a i+1) (last : b (T.next i)=a (T.next i)+1)
    (elsewhere : ∀ j, j≠i → j≠T.next i → b j=a j) :
    T.tagStrips a+T.tagStrips b=T.prefixStrip i+T.prefixStrip (T.next i) := by
  have vec (j : Fin M) : a j+b j=(if j=i then 1 else 0)+(if j=T.next i then 1 else 0) := by
    by_cases left : j=i
    · subst j
      simp [first,(T.next_ne i).symm,← add_assoc,ZModModule.add_self]
    · by_cases right : j=T.next i
      · subst j
        simp [last,T.next_ne i,← add_assoc,ZModModule.add_self]
      · simp [elsewhere j left right,left,right,ZModModule.add_self]
  unfold tagStrips
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ j : Fin M, ((if j=i then 1 else 0 : Bit) • T.prefixStrip j +
        (if j=T.next i then 1 else 0 : Bit) • T.prefixStrip j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← add_smul,vec,add_smul]
    _ = _ := by
      rw [Finset.sum_add_distrib]
      simp [ite_smul]

def embeddedPart (i : Fin M) (u : T.LocalBits) : Chain (Word L 3) :=
  bondChain L (chainFromBits L (chartExtend (T.tube i).embed u))

theorem embeddedPart_local (i : Fin M) (u : T.LocalBits) :
    T.embeddedPart i u ∈ productChains (pairCylinderProduct T.axial (T.tubeBox i)) 1 := by
  intro z hz
  change z ∈ ((chainFromBits L (chartExtend (T.tube i).embed u)).mapDomain bondWord).support at hz
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hz)
  have here : e∈(T.tube i).edges := by
    by_contra off
    have nonzero := Finsupp.mem_support_iff.mp he
    rw [chainFromBits_value,chartExtend_off _ _ off] at nonzero
    exact nonzero rfl
  have room (j : Axis) (_ : j≠T.axial) : (T.tubeBox i j).width+1<L := T.short
  exact ⟨pairCylinderBond_is_local room e (T.tube_bond_in i e here),bondWord_degree e⟩

theorem embeddedPart_closed (i : Fin M) (u : T.LocalBits) (closed : even (T.tube i).localGraph u) :
    Grid.d 3 (T.embeddedPart i u)=0 := by
  unfold embeddedPart
  rw [bondChain_boundary]
  have zero :
      incidenceBoundary L (chainFromBits L (chartExtend (T.tube i).embed u))=0 := by
    ext v
    rw [incidenceBoundary_apply]
    have read : (fun b => chainFromBits L (chartExtend (T.tube i).embed u) b) =
        chartExtend (T.tube i).embed u := funext (chainFromBits_value _)
    rw [read,show (incident (graph L)).mulVecLin (chartExtend (T.tube i).embed u)=0 from
      chartEmbed_even _ _ closed]
    rfl
  rw [zero,map_zero]

theorem embeddedPart_winding (i : Fin M) (u : T.LocalBits) :
    winding L (T.embeddedPart i u)=u (closingCut3 T.axial T.count) • Pi.single T.axial 1 := by
  funext j
  change windingBits L (chartExtend (T.tube i).embed u) j = _
  rw [(T.tube i).extend_winding T.count u j]
  by_cases e : j=T.axial <;> simp [e,Pi.single_apply,eq_comm]

def residualChain (i : Fin M) (u : T.LocalBits) : Chain (Word L 3) :=
  T.embeddedPart i u+u (closingCut3 T.axial T.count) • T.circle i

theorem correction_exists (i : Fin M) (u : T.LocalBits)
    (closed : even (T.tube i).localGraph u) :
    ∃ c ∈ productChains (pairCylinderProduct T.axial (T.tubeBox i)) 2,
      Grid.d 3 c=T.residualChain i u := by
  apply cylinderClosedEdges_bound T.axial (T.tubeBox i)
  · exact Submodule.add_mem _ (T.embeddedPart_local i u)
      (Submodule.smul_mem _ _ (T.circle_local i))
  · rw [residualChain,map_add,map_smul,T.embeddedPart_closed i u closed,
      circle,straightAxialCircle3_closed,smul_zero,add_zero]
  · rw [residualChain,map_add,map_smul,T.embeddedPart_winding i u,
      circle,straightAxialCircle3_winding,ZModModule.add_self]

def correctionOf (i : Fin M) (u : {u : T.LocalBits // even (T.tube i).localGraph u}) : Chain (Word L 3) :=
  (T.correction_exists i u.val u.property).choose

def correction (s : Syndrome L) (i : Fin M) : Chain (Word L 3) :=
  T.correctionOf i ⟨T.part s i,T.part_even s i⟩

theorem correction_spec (s : Syndrome L) (i : Fin M) :
    T.correction s i ∈ productChains (pairCylinderProduct T.axial (T.tubeBox i)) 2 ∧
      Grid.d 3 (T.correction s i)=T.residualChain i (T.part s i) :=
  (T.correction_exists i (T.part s i) (T.part_even s i)).choose_spec

theorem correction_eq_of_part {s t : Syndrome L} {i : Fin M} (h : T.part s i=T.part t i) :
    T.correction s i=T.correction t i :=
  congrArg (T.correctionOf i) (Subtype.ext h)

def gaugeChain (s : Syndrome L) : Chain (Word L 3) :=
  T.tagStrips (T.tag s)+∑ i, T.correction s i

theorem gaugeChain_grade (s : Syndrome L) : T.gaugeChain s ∈ grade 2 :=
  Submodule.add_mem _ (T.tagStrips_grade (T.tag s))
    (Submodule.sum_mem _ (fun i _ _ hz => ((T.correction_spec s i).1 hz).2))

theorem gaugeChain_boundary (s : Syndrome L) :
    Grid.d 3 (T.gaugeChain s)=bondChain L (s.val+(T.anchor s).val) := by
  rw [gaugeChain,map_add,T.tagStrips_boundary (T.sum_tags s),map_sum]
  simp only [(T.correction_spec s _).2,residualChain,Finset.sum_add_distrib]
  change (∑ i, T.tag s i • T.circle i)+
    ((∑ i, T.embeddedPart i (T.part s i))+(∑ i, T.tag s i • T.circle i))=_
  rw [add_left_comm,ZModModule.add_self,add_zero]
  have glued :
      (∑ i, T.embeddedPart i (T.part s i)) =
        bondChain L (chainFromBits L (T.extendParts (T.part s))) := by
    simp only [extendParts,map_sum,embeddedPart]
  rw [glued,T.split_delta,map_add]
  exact congrArg (bondChain L)
    (congrArg₂ (·+·) (chainFromBits_of_chain s.val) (chainFromBits_of_chain (T.anchor s).val))

def gaugeSection (base : FillingSection L) : FillingSection L := fun s => by
  refine ⟨⟨(base (T.anchor s)).val.val+T.gaugeChain s,
    Submodule.add_mem _ (base (T.anchor s)).val.property (T.gaugeChain_grade s)⟩,?_⟩
  change Grid.d 3 ((base (T.anchor s)).val.val+T.gaugeChain s)=bondChain L s.val
  rw [map_add,(base (T.anchor s)).property,T.gaugeChain_boundary,← map_add]
  congr 1
  rw [add_left_comm,ZModModule.add_self,add_zero]

theorem scanSurface_gauge (base : FillingSection L) {s : Syndrome L} (word : List (Plaquette L))
    (same : T.exterior s=T.exterior (runPlaquettes s word)) :
    (scanSurface (T.gaugeSection base) s word).val =
      T.gaugeChain s+plaquetteWordChain word+T.gaugeChain (runPlaquettes s word) := by
  let t := runPlaquettes s word
  let ref := (base (T.anchor t)).val.val
  change ((base (T.anchor s)).val.val+T.gaugeChain s)+plaquetteWordChain word+
    ((base (T.anchor t)).val.val+T.gaugeChain t)=_
  rw [T.anchor_eq same]
  calc
    _ = (T.gaugeChain s+plaquetteWordChain word+T.gaugeChain t)+(ref+ref) := by dsimp [ref]; abel
    _ = _ := by rw [ZModModule.add_self,add_zero]

end
end PaperA.Relay.ThreeTorus.PinchedStationRing3

-/
-- P1 END PaperA.RelayChamberThreeRingSection

-- P1 SOURCE PaperA.RelayChamberThreeRingSigns block
/-
module

public import PaperA.RelayChamberThreeRingSection

/-! In the common filling section, a move within one tube has positive
phase, and consecutive tag flips have the sheet phase only at the seam. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus.PinchedStationRing3

noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.Ising PaperA.Relay.Tube

variable {L R M : ℕ} [NeZero L] {normal : Axis}
variable (T : PinchedStationRing3 L R M normal)

def localIncrement (sites : Finset (Fin M)) (s t : Syndrome L) (word : List (Plaquette L)) :
    Chain (Word L 3) :=
  (∑ i∈sites, (T.correction s i+T.correction t i))+plaquetteWordChain word

theorem localIncrement_local (sites : Finset (Fin M)) (s t : Syndrome L) (word : List (Plaquette L))
    (B : Axis → Arc L)
    (site : ∀ i∈sites, productChains (pairCylinderProduct T.axial (T.tubeBox i)) 2 ≤
      productChains (pairCylinderProduct T.axial B) 2)
    (wordLocal : plaquetteWordChain word∈productChains (pairCylinderProduct T.axial B) 2) :
    T.localIncrement sites s t word∈productChains (pairCylinderProduct T.axial B) 2 := by
  apply Submodule.add_mem _ _ wordLocal
  apply Submodule.sum_mem
  intro i hi
  exact Submodule.add_mem _ (site i hi (T.correction_spec s i).1) (site i hi (T.correction_spec t i).1)

theorem gaugeChain_split (sites : Finset (Fin M)) {s t : Syndrome L} (word : List (Plaquette L))
    (outside : ∀ i∉sites, T.part s i=T.part t i) :
    T.gaugeChain s+plaquetteWordChain word+T.gaugeChain t =
      T.localIncrement sites s t word+(T.tagStrips (T.tag s)+T.tagStrips (T.tag t)) := by
  have full : (∑ i∈sites, (T.correction s i+T.correction t i)) =
      ∑ i, (T.correction s i+T.correction t i) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ off
    rw [T.correction_eq_of_part (outside i off),ZModModule.add_self]
  unfold gaugeChain localIncrement
  rw [full,Finset.sum_add_distrib]
  abel

theorem scanSign_within_tube (base : FillingSection L) (χ : SecondHomology L →ₗ[Bit] Bit)
    (i : Fin M) (s : Syndrome L) (word : List (Plaquette L))
    (support : plaquetteMask3 word⊆T.tubeEdges {i})
    (inside : ∀ a∈word, insideProduct (pairCylinderProduct T.axial (T.tubeBox i)) (plaquetteWord a)) :
    scanSign (T.gaugeSection base) χ s word=1 := by
  let t := runPlaquettes s word
  obtain ⟨outside,parts⟩ := T.exterior_and_parts_of_update (syndromeBits_run_word s word) support
  have off (j : Fin M) (h : j≠i) : T.tag s j=T.tag t j :=
    congrArg (fun u : T.LocalBits => u (closingCut3 T.axial T.count)) (parts j (by simpa using h))
  have even : (∑ j, (T.tag s j+T.tag t j))=0 := by
    rw [Finset.sum_add_distrib,T.sum_tags s,T.sum_tags t,add_zero]
  have atI : T.tag s i=T.tag t i := by
    rw [Finset.sum_eq_single i (fun j _ h => by rw [off j h,ZModModule.add_self]) (by simp)] at even
    rwa [add_eq_zero_iff_eq_neg,ZModModule.neg_eq_self] at even
  have tags : T.tag s=T.tag t := by
    funext j
    by_cases h : j=i
    · simpa only [h] using atI
    · exact off j h
  have insideSurface :
      (scanSurface (T.gaugeSection base) s word).val∈productChains (pairCylinderProduct T.axial (T.tubeBox i)) 2 := by
    rw [T.scanSurface_gauge base word outside,T.gaugeChain_split {i} word parts,tags,ZModModule.add_self,add_zero]
    apply T.localIncrement_local _ _ _ _ _ _ (plaquetteWordChain_inCylinder _ _ _ inside)
    intro j h
    rw [Finset.mem_singleton.mp h]
  rw [scanSign_eq_character,cylinder_cycleClass_zero _ T.axial (pairCylinderProduct_periodic _ _) _ insideSurface,
    map_zero]
  rfl

def stepPhase (_ : PinchedStationRing3 L R M normal) (χ : SecondHomology L →ₗ[Bit] Bit) (i : Fin M) : ℝ :=
  if i.val+1=M then spinSign (χ (coordinateSheetClass L normal)) else 1

theorem adjacent_scanSign (base : FillingSection L) (χ : SecondHomology L →ₗ[Bit] Bit)
    (i : Fin M) (s : Syndrome L) (word : List (Plaquette L))
    (support : plaquetteMask3 word⊆T.tubeEdges {i,T.next i})
    (first : T.tag (runPlaquettes s word) i=T.tag s i+1)
    (last : T.tag (runPlaquettes s word) (T.next i)=T.tag s (T.next i)+1)
    (inside : ∀ a∈word, insideProduct (pairCylinderProduct T.axial (T.pairBox i)) (plaquetteWord a)) :
    scanSign (T.gaugeSection base) χ s word=T.stepPhase χ i := by
  let t := runPlaquettes s word
  let sites : Finset (Fin M) := {i,T.next i}
  let localPart := T.localIncrement sites s t word
  let native := scanSurface (T.gaugeSection base) s word
  let ref : twoCycles L := if i.val+1=M then T.fullStripCycle else 0
  obtain ⟨ext,unchanged⟩ := T.exterior_and_parts_of_update (syndromeBits_run_word s word) support
  have tags := T.tagStrips_pair i first last (by
    intro j h notNext
    exact congrArg (fun u : T.LocalBits => u (closingCut3 T.axial T.count))
      (unchanged j (by simp [h,notNext])).symm)
  have read : native.val=localPart+(T.prefixStrip i+T.prefixStrip (T.next i)) := by
    rw [T.scanSurface_gauge base word ext,T.gaugeChain_split sites word unchanged,tags]
  have refVal : ref.val=(T.prefixStrip i+T.prefixStrip (T.next i))+T.ringStrip i := by
    rw [T.prefix_pair_strip]
    unfold ref
    split <;> rfl
  have insideLocal : localPart∈productChains (pairCylinderProduct T.axial (T.pairBox i)) 2 := by
    apply T.localIncrement_local _ _ _ _ _ _ (plaquetteWordChain_inCylinder _ _ _ inside)
    intro j hi
    have mem : j=i ∨ j=T.next i := by simpa [sites] using hi
    rcases mem with eq | eq
    · subst j
      exact T.tube_left_local i 2
    · subst j
      exact T.tube_right_local i 2
  have supportDiff : (native+ref).val∈productChains (pairCylinderProduct T.axial (T.pairBox i)) 2 := by
    change native.val+ref.val∈_
    rw [read,refVal]
    let p := T.prefixStrip i+T.prefixStrip (T.next i)
    change (localPart+p)+(p+T.ringStrip i)∈_
    have cancel : (localPart+p)+(p+T.ringStrip i)=localPart+T.ringStrip i := by
      calc
        _ = (localPart+T.ringStrip i)+(p+p) := by abel
        _ = _ := by rw [ZModModule.add_self,add_zero]
    rw [cancel]
    exact Submodule.add_mem _ insideLocal (T.strip_local i)
  have same := cylinder_cycleClass_eq_reference _ T.axial (pairCylinderProduct_periodic _ _) native ref supportDiff
  rw [scanSign_eq_character,show (twoBoundaries L).mkQ (scanSurface (T.gaugeSection base) s word) =
    (twoBoundaries L).mkQ ref from same]
  unfold ref stepPhase
  split
  · rw [T.fullStrip_class]
  · rw [map_zero,map_zero]
    rfl

def seam (T : PinchedStationRing3 L R M normal) : Fin M := ⟨M-1,by have := T.multiple; omega⟩

theorem seam_iff (i : Fin M) : i.val+1=M ↔ i=T.seam := by
  constructor
  · intro h
    apply Fin.ext
    change i.val=M-1
    omega
  · rintro rfl
    have := T.multiple
    change M-1+1=M
    omega

theorem stepPhase_prod (χ : SecondHomology L →ₗ[Bit] Bit) :
    (∏ i, T.stepPhase χ i)=spinSign (χ (coordinateSheetClass L normal)) := by
  rw [Finset.prod_eq_single T.seam]
  · rw [stepPhase,ite_eq_left ((T.seam_iff _).mpr rfl)]
  · intro i _ h
    rw [stepPhase,ite_eq_right (fun hs => h ((T.seam_iff _).mp hs))]
  · simp

theorem stepPhase_sq (χ : SecondHomology L →ₗ[Bit] Bit) (i : Fin M) :
    (T.stepPhase χ i)^2=1 := by
  unfold stepPhase
  split
  · exact spinSign_sq_one _
  · norm_num

end
end PaperA.Relay.ThreeTorus.PinchedStationRing3

-/
-- P1 END PaperA.RelayChamberThreeRingSigns

-- P1 SOURCE PaperA.RelayChamberThreeRingTagLaw block
/-
module

public import PaperA.RelayChamberThreeRingWeights

/-! The free FK witness gives both local tag probabilities a common
lower bound. It controls the actual parity-conditioned exterior law. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus.PinchedStationRing3

noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.Ising PaperA.Relay.Tube PaperA.Relay

variable {L R M : ℕ} [NeZero L] {normal : Axis}
variable (T : PinchedStationRing3 L R M normal)

local instance (priority := high) pinchedDecidableEq : DecidableEq (PinchedBond3 (L:=L) (R:=R) (firstTangent normal)) :=
  Classical.decEq _

def localPartition (w : ℝ) (b : T.ExteriorKey) (i : Fin M) : ℝ :=
  affinePartition (Real.exp (-w)) (fun p : T.TubeCycle i =>
    affineSyndromeSupport (T.localSource b i+p.val))

theorem localPartition_pos (w : ℝ) (b : T.ExteriorKey) (i : Fin M) : 0 < T.localPartition w b i :=
  affinePartition_pos _ (Real.exp_pos _) _

def tagProbability (w : ℝ) (b : T.ExteriorKey) (i : Fin M) (c : Bit) : ℝ :=
  T.tagWeight w b i c / T.localPartition w b i

private theorem fixedSource_tag_ratio {V E : Type*} [Fintype E] (G : Graph V E)
    (b : Bits E) (w : ℝ) (wind : cycles G Finset.univ →ₗ[Bit] Bit) (t : Bit)
    [Fintype {q : cycles G Finset.univ // wind q=t}] :
    (∑ q : {q : cycles G Finset.univ // wind q=t},
      (Real.exp (-w))^(affineSyndromeSupport (b+q.val.val)).card) /
      affinePartition (Real.exp (-w)) (fun q : cycles G Finset.univ => affineSyndromeSupport (b+q.val)) =
      chamberSourceEventMass G b w (fun q _ => wind q=t) := by
  unfold chamberSourceEventMass
  rw [Finset.sum_comm]
  have pull (q : cycles G Finset.univ) :
      (∑ ω : Finset E, @ite ℝ (wind q=t) (Classical.propDecidable _) (chamberSourceJoint G b w q ω) 0) =
        if wind q=t then ∑ ω : Finset E, chamberSourceJoint G b w q ω else 0 := by
    by_cases h : wind q=t <;> simp [h]
  simp_rw [pull]
  rw [← Finset.sum_filter]
  rw [Finset.sum_subtype (p:=fun q : cycles G Finset.univ => wind q=t) _ (by simp)]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro q _
  unfold chamberSourceJoint affineJoint
  rw [← Finset.sum_div,sum_coveringWeight]

theorem tagProbability_event (w : ℝ) (b : T.ExteriorKey) (i : Fin M) (c : Bit) :
    T.tagProbability w b i c =
      chamberSourceEventMass (T.tube i).localGraph (T.localSource b i) w
        (fun q _ => pinchedWind3 T.axial T.port T.count q=c) := by
  unfold tagProbability tagWeight localWeight localPartition
  exact @fixedSource_tag_ratio _ _ _ (T.tube i).localGraph (T.localSource b i) w
    (pinchedWind3 T.axial T.port T.count) c (T.taggedCycleFintype i c)

theorem tagProbability_bounds {w pStar : ℝ} (hw : 0<w) (positive : 0<pStar)
    (free : pStar≤graphEvent (pinchedGraph3 (L:=L) T.axial T.port) (parameter (fun _ => w))
      (pinchedWitness3 T.axial T.port)) (b : T.ExteriorKey) (i : Fin M) (c : Bit) :
    pStar/2 ≤ T.tagProbability w b i c ∧ T.tagProbability w b i c≤1 := by
  rw [T.tagProbability_event]
  constructor
  · exact (chamberSource_tag_and_conditional_witness_ge _ (T.localSource b i) hw
      (pinchedWind3 T.axial T.port T.count) (pinchedWitness3 T.axial T.port)
      (fun _ _ h => pinchedWitness3_mono h) (fun _ => pinchedWitness3_supplies_odd_cycle T.count)
      positive free c).1
  · exact (chamberSourceEventMass_mono _ _ hw.le (fun _ _ _ => trivial)).trans_eq
      (chamberSourceEventMass_true _ _ _)

theorem tagLaw_normalized (w : ℝ) (b : T.ExteriorKey) (τ : RingTags M) :
    chamberTagLaw 0 (T.tagProbability w b) τ=chamberTagLaw 0 (T.tagWeight w b) τ := by
  unfold chamberTagLaw chamberTagProduct tagProbability
  simp only [Finset.prod_div_distrib,← Finset.sum_div]
  exact div_div_div_cancel_right₀ (Finset.prod_pos fun i _ => T.localPartition_pos w b i).ne' _ _

theorem tagMass_pos {w pStar : ℝ} (hw : 0<w) (positive : 0<pStar)
    (free : pStar≤graphEvent (pinchedGraph3 (L:=L) T.axial T.port) (parameter (fun _ => w))
      (pinchedWitness3 T.axial T.port)) (b : T.ExteriorKey) (τ : RingTags M) :
    0<T.tagMass w b τ := by
  rw [T.tagMass_product]
  apply mul_pos (T.fiberFactor_pos w b)
  apply Finset.prod_pos
  intro i _
  have low := (div_pos positive (by norm_num)).trans_le (T.tagProbability_bounds hw positive free b i (τ.val i)).1
  rw [tagProbability] at low
  exact (div_pos_iff_of_pos_right (T.localPartition_pos w b i)).mp low

theorem exteriorMass_pos (w : ℝ) (b : T.ExteriorKey) : 0<T.exteriorMass w b := by
  let s := T.anchorOn b
  let τ := T.tagState s
  have eq : T.exteriorKey s=b := Subtype.ext (T.anchorOn_exterior b)
  let a : T.TagFiber b τ := ⟨s,eq,rfl⟩
  have term : 0<T.tagMass w b τ := by
    unfold tagMass
    exact Finset.sum_pos' (fun t _ => (syndromeMass_pos w t.val).le)
      ⟨a,Finset.mem_univ _,syndromeMass_pos _ _⟩
  unfold exteriorMass
  exact Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun t _ => (syndromeMass_pos w t.val).le)
    ⟨τ,Finset.mem_univ _,term⟩

end
end PaperA.Relay.ThreeTorus.PinchedStationRing3

-/
-- P1 END PaperA.RelayChamberThreeRingTagLaw

-- P1 SOURCE PaperA.RelayChamberThreeRingWeights block
/-
module

public import PaperA.RelayChamberThreeRingFibers

/-! The three-dimensional Gibbs law gives the exact product on each
fixed-tag fiber and the parity-conditioned product law on its tags. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus.PinchedStationRing3

noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.Ising PaperA.Relay.Tube PaperA.Relay PaperA.ThermalFrame PaperA.Relay.Current

variable {L R M : ℕ} [NeZero L] {normal : Axis}
variable (T : PinchedStationRing3 L R M normal)

def edgeWeight (x : ℝ) (s : Bit) : ℝ := if s=0 then 1 else x

theorem edgeWeight_prod {E : Type*} [Fintype E] (x : ℝ) (q : Bits E) :
    (∏ e, edgeWeight x (q e))=x^(affineSyndromeSupport q).card := by
  calc
    _ = ∏ e, if e∈affineSyndromeSupport q then x else 1 := by
      apply Finset.prod_congr rfl
      intro e _
      by_cases h : q e=0 <;> simp [h,edgeWeight,affineSyndromeSupport]
    _ = _ := by simp

def localSource (b : T.ExteriorKey) (i : Fin M) : T.LocalBits :=
  chartRestrict (T.tube i).embed (syndromeBits (T.anchorOn b))

def localWeight (w : ℝ) (b : T.ExteriorKey) (i : Fin M) (u : T.TubeCycle i) : ℝ :=
  (Real.exp (-w))^(affineSyndromeSupport (T.localSource b i+u.val)).card

def outsideWeight (w : ℝ) (b : T.ExteriorKey) : ℝ :=
  ∏ e ∈ (Finset.univ \ T.allEdges), edgeWeight (Real.exp (-w)) (syndromeBits (T.anchorOn b) e)

theorem outsideWeight_pos (w : ℝ) (b : T.ExteriorKey) : 0 < T.outsideWeight w b := by
  unfold outsideWeight
  apply Finset.prod_pos
  intro e _
  unfold edgeWeight
  split <;> positivity

def tagWeight (w : ℝ) (b : T.ExteriorKey) (i : Fin M) (c : Bit) : ℝ :=
  ∑ p : T.TaggedCycle i c, T.localWeight w b i p.val

def tagMass (w : ℝ) (b : T.ExteriorKey) (τ : RingTags M) : ℝ :=
  ∑ s : T.TagFiber b τ, syndromeMass w s.val

def exteriorMass (w : ℝ) (b : T.ExteriorKey) : ℝ :=
  ∑ τ : RingTags M, T.tagMass w b τ

def fiberFactor (w : ℝ) (b : T.ExteriorKey) : ℝ :=
  T.outsideWeight w b / partitionFunction (penaltyEnergy (L:=L) w)

theorem fiberFactor_pos (w : ℝ) (b : T.ExteriorKey) : 0 < T.fiberFactor w b := by
  unfold fiberFactor
  apply div_pos (T.outsideWeight_pos w b)
  unfold partitionFunction
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨0,Finset.mem_univ _⟩

theorem coverWeight_state (w : ℝ) (s : Syndrome L) :
    (∏ e, edgeWeight (Real.exp (-w)) (syndromeBits s e)) =
      (Real.exp (-w))^s.val.support.card := by
  rw [edgeWeight_prod]
  congr 1
  exact congrArg Finset.card (syndromeSupport_eq_bits s).symm

theorem weight_assemble (w : ℝ) (b : T.ExteriorKey) {τ : RingTags M}
    (p : ∀ i, T.TaggedCycle i (τ.val i)) :
    syndromeMass w (T.assembleState b p) = T.fiberFactor w b * ∏ i, T.localWeight w b i (p i).val := by
  let s := T.assembleState b p
  let x := Real.exp (-w)
  have read : syndromeBits s = syndromeBits (T.anchorOn b)+T.extendParts (fun i => (p i).val.val) :=
    T.assembleState_bits b p
  have rest : (∏ e ∈ (Finset.univ \ T.allEdges), edgeWeight x (syndromeBits s e)) =
      T.outsideWeight w b := by
    apply Finset.prod_congr rfl
    intro e he
    rw [read,Pi.add_apply,T.extendParts_off _ (Finset.mem_sdiff.mp he).2,add_zero]
  have active : (∏ e∈T.allEdges, edgeWeight x (syndromeBits s e)) =
      ∏ i, T.localWeight w b i (p i).val := by
    change (∏ e ∈ (Finset.univ : Finset (Fin M)).biUnion (fun i => (T.tube i).edges),
      edgeWeight x (syndromeBits s e))=_
    rw [Finset.prod_biUnion (by
      intro i _ j _ diff
      exact T.edge_apart diff)]
    apply Finset.prod_congr rfl
    intro i _
    change (∏ e ∈ Finset.univ.map (T.tube i).embed.edge, edgeWeight x (syndromeBits s e))=_
    rw [Finset.prod_map]
    calc
      _ = ∏ e, edgeWeight x ((T.localSource b i+(p i).val.val) e) := by
        apply Finset.prod_congr rfl
        intro e _
        rw [read,Pi.add_apply,T.extendParts_at]
        rfl
      _ = _ := edgeWeight_prod _ _
  rw [syndromeMass_weight,← coverWeight_state, fiberFactor,← rest,← active]
  change ((∏ e, edgeWeight x (syndromeBits s e)) / _) =
    ((∏ e ∈ (Finset.univ \ T.allEdges), edgeWeight x (syndromeBits s e)) / _) *
    (∏ e ∈ T.allEdges, edgeWeight x (syndromeBits s e))
  rw [div_mul_eq_mul_div,Finset.prod_sdiff (Finset.subset_univ _)]

theorem syndromeMass_fiber (w : ℝ) {b : T.ExteriorKey} {τ : RingTags M} (s : T.TagFiber b τ) :
    syndromeMass w s.val=T.fiberFactor w b * ∏ i, T.localWeight w b i ((T.taggedParts s i).val) := by
  have h := (T.tagFiberEquiv b τ).left_inv s
  change T.assembleFiber b (T.taggedParts s)=s at h
  have same := congrArg Subtype.val h
  change T.assembleState b (T.taggedParts s)=s.val at same
  rw [← same]
  exact T.weight_assemble w b (T.taggedParts s)

theorem tagMass_product (w : ℝ) (b : T.ExteriorKey) (τ : RingTags M) :
    T.tagMass w b τ=T.fiberFactor w b * ∏ i, T.tagWeight w b i (τ.val i) := by
  let e := T.tagFiberEquiv b τ
  let W (i : Fin M) (p : T.TaggedCycle i (τ.val i)) := T.localWeight w b i p.val
  unfold tagMass
  simp_rw [T.syndromeMass_fiber w,← Finset.mul_sum]
  change T.fiberFactor w b * (∑ s, (fun p : ∀ i, T.TaggedCycle i (τ.val i) => ∏ i, W i (p i)) (e s)) = _
  exact (congrArg (T.fiberFactor w b * ·)
    (Equiv.sum_comp e (fun p : ∀ i, T.TaggedCycle i (τ.val i) => ∏ i, W i (p i)))).trans
      (congrArg (T.fiberFactor w b * ·) (Fintype.prod_sum W).symm)

theorem conditioned_fiber_product (w : ℝ) {b : T.ExteriorKey} {τ : RingTags M} (s : T.TagFiber b τ) :
    syndromeMass w s.val / T.tagMass w b τ =
      ∏ i, (T.localWeight w b i (T.taggedParts s i).val / T.tagWeight w b i (τ.val i)) := by
  rw [T.syndromeMass_fiber w s,T.tagMass_product w b τ,Finset.prod_div_distrib]
  exact mul_div_mul_left _ _ (T.fiberFactor_pos w b).ne'

set_option maxHeartbeats 800000 in
theorem exterior_tagLaw (w : ℝ) (b : T.ExteriorKey) (τ : RingTags M) :
    T.tagMass w b τ/T.exteriorMass w b=chamberTagLaw 0 (T.tagWeight w b) τ := by
  have factor (r : RingTags M) :
      T.tagMass w b r=T.fiberFactor w b*chamberTagProduct (T.tagWeight w b) r.val :=
    T.tagMass_product w b r
  have total : T.exteriorMass w b=T.fiberFactor w b*∑ r : RingTags M,
      chamberTagProduct (T.tagWeight w b) r.val := by
    unfold exteriorMass
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => factor r
  have normalized : (T.fiberFactor w b*chamberTagProduct (T.tagWeight w b) τ.val)/
      (T.fiberFactor w b*∑ r : RingTags M, chamberTagProduct (T.tagWeight w b) r.val) =
        chamberTagLaw 0 (T.tagWeight w b) τ :=
    calc
      _ = chamberTagProduct (T.tagWeight w b) τ.val /
          (∑ r : RingTags M, chamberTagProduct (T.tagWeight w b) r.val) :=
        mul_div_mul_left _ _ (T.fiberFactor_pos w b).ne'
      _ = _ := by
        unfold chamberTagLaw
        apply congrArg ((chamberTagProduct (T.tagWeight w b) τ.val) / ·)
        apply Finset.sum_congr
        · ext r
          simp
        · intro _ _
          rfl
  calc
    _ = _ := congrArg₂ (·/·) (factor τ) total
    _ = _ := normalized

end
end PaperA.Relay.ThreeTorus.PinchedStationRing3

-/
-- P1 END PaperA.RelayChamberThreeRingWeights

-- P1 SOURCE PaperA.RelayChamberThreeSeam block
/-
module

public import PaperA.RelayChamberThreeWitness
public import PaperA.RelayChamberThreeSyndrome

/-! The closing-cut bit of the pinched witness is the actual axial
homology of its native three-dimensional bond chain. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK
open PaperA.Relay.Tube (PinchedIndex pinchedChamberCount pinchedRemainder pinchedExtension
  pinched_length pinchedLast)

variable {L R : ℕ} [NeZero L]

theorem pinchedBond3_closes_iff (d : Axis) (width : 2*R+1<L) (port : BoxVertex R)
    (hn : 0 < pinchedChamberCount L R) (e : PinchedBond3 (L:=L) (R:=R) d) :
    ((pinchedBond3 d width port e).2 (pinchedBond3 d width port e).1).val+1 = L ↔ e = closingCut3 d hn := by
  cases e with
  | inl j =>
    have last : j = pinchedLast hn ↔ j.val+1=pinchedChamberCount L R := by
      rw [Fin.ext_iff]
      change j.val = pinchedChamberCount L R-1 ↔ _
      omega
    change (pinchedVertex3 d width (chamberCuts d port j).1 d).val+1=L ↔ Sum.inl j = Sum.inl (pinchedLast hn)
    simp only [pinchedVertex3,chamberCuts,chamberPort,eq_self,ite_true,dite_eq_left,Fin.val_mk,
      chamberTop,Sum.inl.injEq]
    rw [last]
    have full := pinched_length L R
    have expand : (j.val+1)*(2*R+1) = j.val*(2*R+1)+(2*R+1) := by rw [Nat.add_mul,one_mul]
    by_cases atEnd : j.val+1=pinchedChamberCount L R
    · apply iff_of_true _ atEnd
      rw [pinchedExtension,ite_eq_left atEnd]
      rw [atEnd] at expand
      omega
    · rw [pinchedExtension,ite_eq_right atEnd]
      have earlier : j.val+1 < pinchedChamberCount L R := by have := j.isLt; omega
      have strict := Nat.mul_lt_mul_of_pos_right earlier (show 0<2*R+1 by omega)
      exact iff_of_false (by omega) atEnd
  | inr jb =>
    obtain ⟨j,b⟩ := jb
    have dst := (pinchedVertex3 d width ⟨j,(rectangleGraph (chamberTop d j)).dst b⟩ b.val.1).isLt
    change ((rectangleGraph (chamberTop d j)).dst b b.val.1).val+(if b.val.1=d then j.val*(2*R+1) else 0)<L at dst
    rw [rectangleGraph_dst_val,ite_eq_left rfl] at dst
    change (b.val.2 b.val.1).val+(if b.val.1=d then j.val*(2*R+1) else 0)+1=L ↔
      Sum.inr ⟨j,b⟩ = (Sum.inl (pinchedLast hn) : PinchedBond3 (L:=L) (R:=R) d)
    exact iff_of_false (by omega) Sum.inr_ne_inl

def pinchedChainImage (d : Axis) (width : 2*R+1<L) (port : BoxVertex R)
    (s : Bits (PinchedBond3 (L:=L) (R:=R) d)) : Chain (Bond L) :=
  ∑ e, s e • atom (pinchedBond3 d width port e)

theorem pinchedChainImage_winding (d : Axis) (width : 2*R+1<L) (port : BoxVertex R)
    (hn : 0 < pinchedChamberCount L R) (s : Bits (PinchedBond3 (L:=L) (R:=R) d)) :
    winding L (bondChain L (pinchedChainImage d width port s)) = s (closingCut3 d hn) • (Pi.single d (1:Bit) : Bits Axis) := by
  funext i
  have coeff (e : PinchedBond3 (L:=L) (R:=R) d) :
      winding L (bondChain L (atom (pinchedBond3 d width port e))) i =
        if e = closingCut3 d hn ∧ d = i then 1 else 0 := by
    rw [bondChain,recode_atom,winding_bond]
    by_cases endEdge : e=closingCut3 d hn
    · subst e
      have wraps := (pinchedBond3_closes_iff d width port hn (closingCut3 d hn)).mpr rfl
      have axis : (pinchedBond3 d width port (closingCut3 d hn)).1 = d := rfl
      rw [axis] at wraps
      simp only [axis,wraps,eq_self,and_true,true_and]
    · have off : ¬ ((pinchedBond3 d width port e).2 (pinchedBond3 d width port e).1).val+1=L :=
        fun wraps => endEdge ((pinchedBond3_closes_iff d width port hn e).mp wraps)
      simp [endEdge,off]
  rw [pinchedChainImage,map_sum,map_sum,Finset.sum_apply]
  simp only [map_smul,Pi.smul_apply,smul_eq_mul,coeff]
  rw [Finset.sum_eq_single (closingCut3 d hn)]
  · simp [Pi.single_apply,eq_comm]
  · intro j _ other
    simp [other]
  · simp

theorem pinchedChainImage_closed (d : Axis) (width : 2*R+1<L) (port : BoxVertex R)
    (s : cycles (pinchedGraph3 (L:=L) d port) Finset.univ) :
    incidenceBoundary L (pinchedChainImage d width port s.val) = 0 := by
  let G := pinchedGraph3 (L:=L) d port
  let f := pinchedEmbedding3 d width port
  ext x
  change incidenceBoundary L (pinchedChainImage d width port s.val) x = 0
  rw [pinchedChainImage,map_sum,Finset.sum_apply']
  have entry (e : PinchedBond3 (L:=L) (R:=R) d) :
      incidenceBoundary L (s.val e • atom (pinchedBond3 d width port e)) x =
        (((if x = f.vertex (G.src e) then 1 else 0) +
          (if x = f.vertex (G.dst e) then 1 else 0)) * s.val e) := by
    have hs : (graph L).src (pinchedBond3 d width port e) = f.vertex (G.src e) := f.src_eq e
    have ht : (graph L).dst (pinchedBond3 d width port e) = f.vertex (G.dst e) := f.dst_eq e
    simp only [map_smul,Finsupp.smul_apply,incidenceBoundary,LinearMap.add_apply,recode_atom,Finsupp.add_apply,
      smul_eq_mul]
    by_cases h₁ : x=f.vertex (G.src e) <;> by_cases h₂ : x=f.vertex (G.dst e) <;>
      simp [atom,Finsupp.single_apply,hs,ht,h₁,h₂,eq_comm,mul_comm]
  simp only [entry]
  by_cases on : ∃ v, f.vertex v = x
  · obtain ⟨v,rfl⟩ := on
    have read : ((incident G).mulVecLin s.val) v = 0 := congrFun s.property.1 v
    refine Eq.trans ?_ read
    simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,incident]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h₁ : v=G.src e <;> by_cases h₂ : v=G.dst e <;>
      simp [f.vertex.injective.eq_iff,h₁,h₂]
  · exact Finset.sum_eq_zero fun e _ => by
      simp [show x ≠ f.vertex (G.src e) from fun hit => on ⟨G.src e,hit.symm⟩,
        show x ≠ f.vertex (G.dst e) from fun hit => on ⟨G.dst e,hit.symm⟩]

theorem pinchedChainImage_supported (d : Axis) (width : 2*R+1<L) (port : BoxVertex R)
    {ω : Finset (PinchedBond3 (L:=L) (R:=R) d)} {s : Bits (PinchedBond3 (L:=L) (R:=R) d)}
    (supported : s ∈ openSpace ω) :
    (pinchedChainImage d width port s).support ⊆ ω.map (pinchedEmbedding3 d width port).edge := by
  intro b mem
  by_contra absent
  have zero : pinchedChainImage d width port s b = 0 := by
    rw [pinchedChainImage,Finset.sum_apply']
    apply Finset.sum_eq_zero
    intro e _
    by_cases on : e ∈ ω
    · have off : b ≠ pinchedBond3 d width port e := fun eq => absent
        (Finset.mem_map.mpr ⟨e,on,eq.symm⟩)
      simp [Finsupp.smul_apply,atom,Finsupp.single_apply,off]
    · simp [Finsupp.smul_apply,supported e on]
  exact (Finsupp.mem_support_iff.mp mem) zero

theorem pinchedWitness3_native_axial_cycle (d : Axis) (width : 2*R+1<L) (port : BoxVertex R)
    (hn : 0 < pinchedChamberCount L R) {ω : Finset (PinchedBond3 (L:=L) (R:=R) d)}
    (W : pinchedWitness3 d port ω) :
    ∃ c : Chain (Bond L), c.support ⊆ ω.map (pinchedEmbedding3 d width port).edge ∧
      incidenceBoundary L c = 0 ∧ winding L (bondChain L c) = (Pi.single d (1:Bit) : Bits Axis) := by
  obtain ⟨s,supp,odd⟩ := pinchedWitness3_supplies_odd_cycle hn W
  refine ⟨pinchedChainImage d width port s.val,pinchedChainImage_supported d width port supp,
    pinchedChainImage_closed d width port s,?_⟩
  rw [pinchedChainImage_winding d width port hn]
  change s.val (closingCut3 d hn) = 1 at odd
  rw [odd,one_smul]

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreeSeam

-- P1 SOURCE PaperA.RelayChamberThreeSigned block
/-
module

public import PaperA.RelayChamberThreeSyndrome
public import PaperA.RelaySignedLaplacian
public import PaperA.IsingSpinBond
public import PaperA.ThermalFrame

/-! The three-dimensional single-plaquette Gibbs form and its
homological signs as an instance of the finite signed jump system. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.Ising
open PaperA.ThermalFrame

variable {L : ℕ} [NeZero L]

def penaltyEnergy (w : ℝ) (s : Syndrome L) : ℝ := w * (s.val.support.card : ℝ)

def syndromeMass (w : ℝ) : Syndrome L → ℝ := PaperA.ThermalFrame.gibbsWeight (penaltyEnergy w)

theorem syndromeMass_weight (w : ℝ) (s : Syndrome L) :
    syndromeMass w s =
      (Real.exp (-w))^s.val.support.card / partitionFunction (penaltyEnergy (L := L) w) := by
  unfold syndromeMass PaperA.ThermalFrame.gibbsWeight penaltyEnergy
  rw [← Real.exp_nat_mul]
  congr 2
  ring

private theorem syndromePartition_pos (w : ℝ) :
    0 < partitionFunction (penaltyEnergy (L := L) w) := by
  unfold partitionFunction
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨0,Finset.mem_univ _⟩

theorem syndromeMass_pos (w : ℝ) (s : Syndrome L) : 0 < syndromeMass w s :=
  div_pos (Real.exp_pos _) (syndromePartition_pos w)

theorem syndromeMass_sum (w : ℝ) : ∑ s : Syndrome L, syndromeMass w s = 1 :=
  gibbsWeight_sum _ (syndromePartition_pos w)

/-- The fillings of the endpoints and the intervening face form a closed
surface. Its class gives the transition sign. -/
def transitionCycle (base : FillingSection L) (s : Syndrome L) (p : Plaquette L) : twoCycles L := by
  let c := (base s).val.val + atom (plaquetteWord p) + (base (jump s p)).val.val
  have gp : atom (plaquetteWord p) ∈ grade 2 := by
    simpa only [plaquetteWord_degree] using grade_atom (plaquetteWord p)
  refine ⟨c,⟨Submodule.add_mem _ (Submodule.add_mem _ (base s).val.property gp)
    (base (jump s p)).val.property,?_⟩⟩
  change d 3 c = 0
  unfold c
  rw [map_add,map_add,(base s).property,(base (jump s p)).property,← plaquetteBoundary_recode]
  change bondChain L s.val + bondChain L (plaquetteBoundary p) +
    bondChain L (s.val + plaquetteBoundary p) = 0
  rw [← map_add,ZModModule.add_self]

def transitionClass (base : FillingSection L) (s : Syndrome L) (p : Plaquette L) :
    SecondHomology L :=
  (twoBoundaries L).mkQ (transitionCycle base s p)

theorem transitionClass_rev (base : FillingSection L) (s : Syndrome L) (p : Plaquette L) :
    transitionClass base (jump s p) p = transitionClass base s p := by
  unfold transitionClass
  congr 1
  apply Subtype.ext
  change (base (jump s p)).val.val + atom (plaquetteWord p) + (base (jump (jump s p) p)).val.val =
    (base s).val.val + atom (plaquetteWord p) + (base (jump s p)).val.val
  rw [jump_involutive]
  abel

def transitionSign (base : FillingSection L) (χ : SecondHomology L →ₗ[Bit] Bit)
    (s : Syndrome L) (p : Plaquette L) : ℝ :=
  spinSign (χ (transitionClass base s p))

theorem spinSign_sq_one (b : Bit) : spinSign b ^ 2 = 1 := by
  unfold spinSign
  split <;> norm_num

/-- The original labelled transitions, with any rates satisfying the
paper's detailed-balance input. -/
def signedSystem (base : FillingSection L) (χ : SecondHomology L →ₗ[Bit] Bit)
    (w : ℝ) (rate : Syndrome L → Plaquette L → ℝ) (nonneg : ∀ s p, 0 ≤ rate s p)
    (balance : ∀ s p, syndromeMass w (jump s p) * rate (jump s p) p =
      syndromeMass w s * rate s p) : SignedSystem (Syndrome L) (Plaquette L) where
  jump := jump
  sign := transitionSign base χ
  rate := rate
  π := syndromeMass w
  jump_rev := jump_involutive
  sign_rev s p := by simp only [transitionSign,transitionClass_rev]
  sign_sq _ _ := spinSign_sq_one _
  rate_nonneg := nonneg
  mass_pos := syndromeMass_pos w
  mass_sum := syndromeMass_sum w
  balance := balance

theorem signedSystem_energy (base : FillingSection L) (χ : SecondHomology L →ₗ[Bit] Bit)
    (w : ℝ) (rate : Syndrome L → Plaquette L → ℝ) (nonneg : ∀ s p, 0 ≤ rate s p)
    (balance : ∀ s p, syndromeMass w (jump s p) * rate (jump s p) p =
      syndromeMass w s * rate s p) (f : Syndrome L → ℝ) :
    (signedSystem base χ w rate nonneg balance).energy f =
      (1/2 : ℝ) * ∑ s, ∑ p, syndromeMass w s * rate s p *
        (f s - spinSign (χ (transitionClass base s p)) * f (jump s p))^2 := rfl

/-- The reference heat-bath rate of a single-plaquette transition. -/
def heatBathRate (w γ : ℝ) (s : Syndrome L) (p : Plaquette L) : ℝ :=
  γ / (1 + Real.exp (penaltyEnergy w (jump s p) - penaltyEnergy w s))

theorem heatBathRate_nonneg (w : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (s : Syndrome L) (p : Plaquette L) :
    0 ≤ heatBathRate w γ s p := div_nonneg hγ (by positivity)

theorem heatBathRate_balance (w γ : ℝ) (s : Syndrome L) (p : Plaquette L) :
    syndromeMass w (jump s p) * heatBathRate w γ (jump s p) p =
      syndromeMass w s * heatBathRate w γ s p := by
  unfold syndromeMass PaperA.ThermalFrame.gibbsWeight heatBathRate
  rw [jump_involutive]
  let a := penaltyEnergy w s
  let b := penaltyEnergy w (jump s p)
  let Z := partitionFunction (penaltyEnergy (L:=L) w)
  change Real.exp (-b)/Z * (γ/(1+Real.exp (a-b))) =
    Real.exp (-a)/Z * (γ/(1+Real.exp (b-a)))
  have ha : 0 < 1+Real.exp (a-b) := by positivity
  have hb : 0 < 1+Real.exp (b-a) := by positivity
  field_simp [ha.ne',hb.ne',(syndromePartition_pos (L:=L) w).ne']
  have hb' : Real.exp (-b)*Real.exp (b-a) = Real.exp (-a) := by rw [← Real.exp_add]; congr 1; ring
  have ha' : Real.exp (-a)*Real.exp (a-b) = Real.exp (-b) := by rw [← Real.exp_add]; congr 1; ring
  calc
    _ = (γ/Z)*(Real.exp (-b)+Real.exp (-b)*Real.exp (b-a)) := by ring
    _ = (γ/Z)*(Real.exp (-a)+Real.exp (-a)*Real.exp (a-b)) := by rw [ha',hb',add_comm]
    _ = _ := by ring

/-- The signed form with the Gibbs-reversible reference rates. -/
def referenceSignedSystem (base : FillingSection L) (χ : SecondHomology L →ₗ[Bit] Bit)
    (w : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) : SignedSystem (Syndrome L) (Plaquette L) :=
  signedSystem base χ w (heatBathRate w γ) (heatBathRate_nonneg w hγ) (heatBathRate_balance w γ)

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreeSigned

-- P1 SOURCE PaperA.RelayChamberThreeSliceAttachment block
/-
module

public import PaperA.RelayChamberThreeBridgeJobPlan
public import PaperA.RelayChamberReferenceAttachment

/-! Fixed transverse attachments in the three-dimensional pair
cylinder. Every bond of such a path stays at its endpoint axial level. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.Cubical.Grid Tile PaperA.FK PaperA.Ising PaperA.Ising.StaticWinding
open PaperA.Relay PaperA.Relay.Tube

variable {L : ℕ} [NeZero L]

private theorem cylinder_drop_sameLevel (hL : 5 ≤ L) (d : Axis) (B : Axis → Arc L)
    {e : PaperA.FK.Torus.Bond L} (inside : e ∈ chamberPairCylinderBonds d.succ (padCylinderArc B))
    (level : Fin L)
    (flat : (PaperA.FK.Torus.graph L).src e d.succ = level ∧ (PaperA.FK.Torus.graph L).dst e d.succ = level) :
    (graph L).src (dropBond e) d = level ∧ (graph L).dst (dropBond e) d = level := by
  have ends := padBond_oriented hL (dropBond e)
  rw [padBond_dropBond_of_cylinder hL d B inside] at ends
  rcases ends with ⟨a,b⟩ | ⟨a,b⟩
  · have x := congrFun a d.succ
    have y := congrFun b d.succ
    simpa [padVertex] using And.intro (x.symm.trans flat.1) (y.symm.trans flat.2)
  · have x := congrFun b d.succ
    have y := congrFun a d.succ
    simpa [padVertex] using And.intro (x.symm.trans flat.2) (y.symm.trans flat.1)

structure CylinderAttachment3 (d : Axis) (B : Axis → Arc L) (u v : Vertex L) where
  word : List (Bond L)
  walk : BondWalk (graph L) u v word
  short : word.length ≤ pairSliceLengthBound d B
  inside : ∀ e ∈ word, e ∈ pairCylinderBonds d B
  flat : ∀ e ∈ word, (graph L).src e d = u d ∧ (graph L).dst e d = u d

theorem cylinder_attachment3_exists (hL : 5 ≤ L) (d : Axis) (B : Axis → Arc L) {u v : Vertex L}
    (insideU : u ∈ pairCylinder d B) (insideV : v ∈ pairCylinder d B) (same : u d = v d) :
    Nonempty (CylinderAttachment3 d B u v) := by
  have same4 : padVertex u d.succ = padVertex v d.succ := by simpa [padVertex] using same
  obtain ⟨word,δ,walk,_,short,flat⟩ := chamberPairCylinder_slice_walk hL d.succ (padCylinderArc B)
    (padVertex_inCylinder d B insideU) (padVertex_inCylinder d B insideV) same4
  have path := cylinder_project_bondWalk hL d B walk
  rw [dropVertex_padVertex,dropVertex_padVertex] at path
  refine ⟨⟨word.map dropBond,path,?_,cylinder_project_word_inside hL d B walk,?_⟩⟩
  · rw [List.length_map,← paddedSliceLengthBound_eq]
    exact short
  · intro e he
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp he
    have orig := flat b hb
    have localB := chamberSheetBondWalk_bonds_mem walk b hb
    exact cylinder_drop_sameLevel hL d B localB (u d) (by simpa [padVertex] using orig)

def cylinderAttachment3 (hL : 5 ≤ L) (d : Axis) (B : Axis → Arc L) {u v : Vertex L}
    (insideU : u ∈ pairCylinder d B) (insideV : v ∈ pairCylinder d B) (same : u d = v d) :
    CylinderAttachment3 d B u v :=
  Classical.choice (cylinder_attachment3_exists hL d B insideU insideV same)

theorem inside_bondWord_of_endpoints (B : Axis → Arc L)
    (gap : ∀ i, (B i).width+1<L) (e : Bond L)
    (begin : ∀ i, (B i).contains ((graph L).src e i))
    (finish : ∀ i, (B i).contains ((graph L).dst e i)) :
    insideWord B (bondWord e) := by
  have coord (i : Axis) : insideTile (B i) (edgeTile e.2 e.1 i) := by
    by_cases active : i=e.1
    · rw [edgeTile,ite_eq_left active]
      apply PaperA.Relay.Scan.inside_arc_edge_of_ends (B i) (gap i) _ (begin i)
      simpa [graph,shift,active] using finish i
    · rw [edgeTile,ite_eq_right active]
      exact begin i
  exact ⟨coord 0,coord 1,coord 2,trivial⟩

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreeSliceAttachment

-- P1 SOURCE PaperA.RelayChamberThreeSpatialDecay block
/-
module

public import PaperA.RelayChamberThreeFreeAxial
public import Mathlib.Topology.Order.MonotoneConvergence
public import PaperA.RelayChamberThreeInfraredRows
public import PaperA.RelayChamberThreeMassCriterion

section RelayChamberThreeFreeVolume

/-! Free infinite-volume two-point correlations on the actual
three-dimensional lattice, with finite-cube comparison and
translation invariance. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical BigOperators Topology
open Filter PaperA.FK PaperA.Ising

abbrev FreeLatticeVertex := Axis → ℤ

def cubeLatticePoint (r : ℕ) (u : BoxVertex r) : FreeLatticeVertex :=
  fun i => (u i).val-r

def cubePairCorrelation (x : ℝ) (r : ℕ) (u v : BoxVertex r) : ℝ :=
  sourceCorrelation (boxGraph r) (fun _ => x) u v

def InFreeCube (r : ℕ) (u : FreeLatticeVertex) : Prop :=
  ∀ j, -(r : ℤ) ≤ u j ∧ u j ≤ r

theorem inFreeCube_mono {r R : ℕ} (h : r ≤ R) {u : FreeLatticeVertex} (hu : InFreeCube r u) :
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

theorem cubeLatticePoint_center (r : ℕ) : cubeLatticePoint r (cubeCenter r) = 0 := by
  funext j
  simp [cubeLatticePoint, cubeCenter]

theorem cubeLatticePoint_injective (r : ℕ) : Function.Injective (cubeLatticePoint r) := by
  intro u v h
  funext j
  apply Fin.ext
  have hj := congrFun h j
  simp only [cubeLatticePoint] at hj
  omega

def vertexOfLatticePoint {r : ℕ} {u : FreeLatticeVertex} (h : InFreeCube r u) : BoxVertex r :=
  fun j => ⟨(u j + r).toNat, by
    obtain ⟨hl, hh⟩ := h j
    have hc := Int.toNat_of_nonneg (show 0 ≤ u j + (r : ℤ) by omega)
    omega⟩

theorem cubeLatticePoint_vertexOfLatticePoint {r : ℕ} {u : FreeLatticeVertex} (h : InFreeCube r u) :
    cubeLatticePoint r (vertexOfLatticePoint h) = u := by
  funext j
  have hc := Int.toNat_of_nonneg (show 0 ≤ u j + (r : ℤ) by have := (h j).1; omega)
  change (((u j + (r : ℤ)).toNat : ℤ) - r) = u j
  omega

theorem vertexOfLatticePoint_cubeLatticePoint {r : ℕ} (v : BoxVertex r) (h : InFreeCube r (cubeLatticePoint r v)) :
    vertexOfLatticePoint h = v :=
  (cubeLatticePoint_injective r) (cubeLatticePoint_vertexOfLatticePoint h)

def volumePadding (u : FreeLatticeVertex) : ℕ := ∑ j : Axis, (u j).natAbs

theorem latticePoint_in_padding (u : FreeLatticeVertex) : InFreeCube (volumePadding u) u := by
  intro j
  have hi : (u j).natAbs ≤ volumePadding u :=
    Finset.single_le_sum (f := fun i : Axis => (u i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  have hh : |u j| ≤ (volumePadding u : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hi
  exact abs_le.mp hh

theorem eventually_in_free_cube (u : FreeLatticeVertex) : ∀ᶠ r in atTop, InFreeCube r u :=
  (eventually_ge_atTop (volumePadding u)).mono fun _ hr => inFreeCube_mono hr (latticePoint_in_padding u)

def freeVolumePair (x : ℝ) (r : ℕ) (u v : FreeLatticeVertex) : ℝ :=
  if h : InFreeCube r u ∧ InFreeCube r v then
    cubePairCorrelation x r (vertexOfLatticePoint h.1) (vertexOfLatticePoint h.2) else 0

theorem freeVolumePair_eq {x : ℝ} {r : ℕ} {u v : FreeLatticeVertex}
    (hu : InFreeCube r u) (hv : InFreeCube r v) :
    freeVolumePair x r u v = cubePairCorrelation x r (vertexOfLatticePoint hu) (vertexOfLatticePoint hv) := by
  unfold freeVolumePair
  exact dite_eq_left ⟨hu,hv⟩

theorem freeVolumePair_nonneg {x : ℝ} (hx : 0 ≤ x) (r : ℕ) (u v : FreeLatticeVertex) :
    0 ≤ freeVolumePair x r u v := by
  unfold freeVolumePair
  split
  · exact sourceCorrelation_nonneg _ _ (fun _ => hx) _ _
  · rfl

theorem freeVolumePair_le_one {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (r : ℕ) (u v : FreeLatticeVertex) :
    freeVolumePair x r u v ≤ 1 := by
  unfold freeVolumePair
  split
  · exact sourceCorrelation_le_one _ _ (fun _ => ⟨hx,hx1⟩) _ _
  · norm_num

theorem freeVolumePair_symm (x : ℝ) (r : ℕ) (u v : FreeLatticeVertex) :
    freeVolumePair x r u v = freeVolumePair x r v u := by
  by_cases h : InFreeCube r u ∧ InFreeCube r v
  · rw [freeVolumePair_eq h.1 h.2, freeVolumePair_eq h.2 h.1, cubePairCorrelation, cubePairCorrelation]
    exact sourceCorrelation_symm _ _ _ _
  · unfold freeVolumePair
    have hv : ¬(InFreeCube r v ∧ InFreeCube r u) := fun hs => h ⟨hs.2, hs.1⟩
    simp only [dite_eq_right h, dite_eq_right hv]

theorem freeVolumePair_le_translated {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1)
    {r R : ℕ} (hr : r ≤ R) (u v s : FreeLatticeVertex) (hs : InFreeCube (R-r) s) :
    freeVolumePair x r u v ≤ freeVolumePair x R (u+s) (v+s) := by
  by_cases h : InFreeCube r u ∧ InFreeCube r v
  · let off (j : Axis) := (((R-r : ℕ) : ℤ) + s j).toNat
    have ho (j : Axis) : (off j : ℤ) = ((R-r : ℕ) : ℤ) + s j :=
      Int.toNat_of_nonneg (by have := (hs j).1; omega)
    have hh (j : Axis) : off j + 2*r ≤ 2*R := by
      have h := ho j
      have := (hs j).2
      omega
    let i := offsetCubeEmbedding off hh
    have hpt (a : FreeLatticeVertex) (ha : InFreeCube r a) :
        cubeLatticePoint R (i.vertex (vertexOfLatticePoint ha)) = a+s := by
      funext j
      have hv := congrFun (cubeLatticePoint_vertexOfLatticePoint ha) j
      change ((vertexOfLatticePoint ha j).val : ℤ) - r = a j at hv
      change (((vertexOfLatticePoint ha j).val + off j : ℕ) : ℤ) - R = a j + s j
      rw [Int.natCast_add, ho]
      omega
    have hmem (a : FreeLatticeVertex) (ha : InFreeCube r a) : InFreeCube R (a+s) :=
      hpt a ha ▸ cubeLatticePoint_mem R (i.vertex (vertexOfLatticePoint ha))
    have hav (a : FreeLatticeVertex) (ha : InFreeCube r a) :
        i.vertex (vertexOfLatticePoint ha) = vertexOfLatticePoint (hmem a ha) :=
      (cubeLatticePoint_injective R) ((hpt a ha).trans (cubeLatticePoint_vertexOfLatticePoint _).symm)
    rw [freeVolumePair_eq h.1 h.2, freeVolumePair_eq (hmem u h.1) (hmem v h.2), ← hav u h.1, ← hav v h.2]
    exact sourceCorrelation_le_embedding i (fun _ => x) (fun _ => ⟨hx,hx1⟩) _ _
  · rw [freeVolumePair, dite_eq_right h]
    exact freeVolumePair_nonneg hx _ _ _

theorem freeVolumePair_monotone {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (u v : FreeLatticeVertex) :
    Monotone (fun r : ℕ => freeVolumePair x r u v) := by
  intro r R hr
  have h0 : InFreeCube (R-r) (0 : FreeLatticeVertex) := by
    intro j
    simp
  simpa only [add_zero] using freeVolumePair_le_translated hx hx1 hr u v 0 h0

def freeLimitPair (x : ℝ) (u v : FreeLatticeVertex) : ℝ := ⨆ r, freeVolumePair x r u v

private theorem bounded_volumePairs {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (u v : FreeLatticeVertex) :
    BddAbove (Set.range fun r : ℕ => freeVolumePair x r u v) :=
  ⟨1, by rintro _ ⟨r,rfl⟩; exact freeVolumePair_le_one hx hx1 r u v⟩

theorem freeVolumePair_le_limit {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (r : ℕ) (u v : FreeLatticeVertex) :
    freeVolumePair x r u v ≤ freeLimitPair x u v :=
  le_ciSup (bounded_volumePairs hx hx1 u v) r

theorem freeLimitPair_nonneg {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (u v : FreeLatticeVertex) :
    0 ≤ freeLimitPair x u v :=
  (freeVolumePair_nonneg hx 0 u v).trans (freeVolumePair_le_limit hx hx1 0 u v)

theorem freeLimitPair_le_one {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (u v : FreeLatticeVertex) :
    freeLimitPair x u v ≤ 1 :=
  ciSup_le fun r => freeVolumePair_le_one hx hx1 r u v

theorem freeVolumePair_tendsto {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (u v : FreeLatticeVertex) :
    Tendsto (fun r : ℕ => freeVolumePair x r u v) atTop (𝓝 (freeLimitPair x u v)) :=
  tendsto_atTop_ciSup (freeVolumePair_monotone hx hx1 u v) (bounded_volumePairs hx hx1 u v)

theorem freeLimitPair_symm (x : ℝ) (u v : FreeLatticeVertex) : freeLimitPair x u v = freeLimitPair x v u := by
  unfold freeLimitPair
  congr 1
  funext r
  exact freeVolumePair_symm x r u v

private theorem freeLimitPair_translate_le {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (u v s : FreeLatticeVertex) :
    freeLimitPair x u v ≤ freeLimitPair x (u+s) (v+s) := by
  apply ciSup_le
  intro r
  let R := r + volumePadding s
  have hr : r ≤ R := Nat.le_add_right _ _
  have hs : InFreeCube (R-r) s := by
    simpa [R] using latticePoint_in_padding s
  exact (freeVolumePair_le_translated hx hx1 hr u v s hs).trans
    (freeVolumePair_le_limit hx hx1 R (u+s) (v+s))

theorem freeLimitPair_translate {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (u v s : FreeLatticeVertex) :
    freeLimitPair x (u+s) (v+s) = freeLimitPair x u v := by
  apply le_antisymm _ (freeLimitPair_translate_le hx hx1 u v s)
  simpa only [add_neg_cancel_right] using freeLimitPair_translate_le hx hx1 (u+s) (v+s) (-s)

theorem freeLimitPair_ge_mul {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (u v w : FreeLatticeVertex) :
    freeLimitPair x u v * freeLimitPair x v w ≤ freeLimitPair x u w := by
  apply le_of_tendsto_of_tendsto ((freeVolumePair_tendsto hx hx1 u v).mul (freeVolumePair_tendsto hx hx1 v w))
    (freeVolumePair_tendsto hx hx1 u w)
  filter_upwards [eventually_in_free_cube u, eventually_in_free_cube v, eventually_in_free_cube w] with r hu hv hw
  rw [freeVolumePair_eq hu hv, freeVolumePair_eq hv hw, freeVolumePair_eq hu hw]
  exact sourceCorrelation_ge_mul _ _ (fun _ => ⟨hx,hx1⟩) _ _ _

theorem cubePairCorrelation_le_freeLimitPair {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (r : ℕ)
    (u v : BoxVertex r) :
    cubePairCorrelation x r u v ≤ freeLimitPair x (cubeLatticePoint r u) (cubeLatticePoint r v) := by
  have h := freeVolumePair_le_limit hx hx1 r (cubeLatticePoint r u) (cubeLatticePoint r v)
  rw [freeVolumePair_eq (cubeLatticePoint_mem r u) (cubeLatticePoint_mem r v),
    vertexOfLatticePoint_cubeLatticePoint u, vertexOfLatticePoint_cubeLatticePoint v] at h
  exact h

end
end PaperA.Relay.ThreeTorus

end
end RelayChamberThreeFreeVolume

section RelayChamberThreeSpatialInfrared

/-! The origin-based infrared estimate on the infinite cubic lattice
supplies the finite-box critical input. Translation and finite-volume
domination are internal to Lean. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.Ising PaperA.Ising.Xi

def latticeSupDistance (u v : FreeLatticeVertex) : ℕ :=
  Finset.univ.sup fun i : Axis => (u i-v i).natAbs

/-- External critical infrared estimate at a physical coupling K.
It is stated on nonzero displacements from the lattice origin. -/
def CriticalInfraredAtOrigin (K I : ℝ) : Prop :=
  ∀ z : FreeLatticeVertex, z≠0 →
    freeLimitPair (Real.tanh K) 0 z≤I/(latticeSupDistance z 0:ℝ)

theorem latticeSupDistance_cube_points {R : ℕ} (u v : BoxVertex R) :
    latticeSupDistance (cubeLatticePoint R v-cubeLatticePoint R u) 0=cubeSupDistance u v := by
  unfold latticeSupDistance cubeSupDistance
  congr 1
  funext j
  change (((v j).val:ℤ)-R-(((u j).val:ℤ)-R)-0).natAbs =
    ((u j).val-(v j).val)+((v j).val-(u j).val)
  omega

theorem cubeSupDistance_pos_of_ne {R : ℕ} {u v : BoxVertex R} (different : u≠v) :
    0<cubeSupDistance u v := by
  by_contra! h
  apply different
  funext j
  apply Fin.ext
  have term := (Finset.le_sup (f:=fun i : Axis => ((u i).val-(v i).val)+((v i).val-(u i).val))
    (Finset.mem_univ j)).trans h
  omega

theorem criticalCubeInfrared_of_origin {K I : ℝ} (hK : 0<K) (hI : 0≤I)
    (infrared : CriticalInfraredAtOrigin K I) :
    CriticalCubeInfrared (isingNaturalParameter K) (1+2*I) := by
  intro R u v
  let x := Real.tanh K
  have hx : 0<x := by
    unfold x
    rw [Real.tanh_eq]
    exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))) (by positivity)
  have h₁ : x≤1 := (Real.tanh_lt_one K).le
  unfold graphNaturalCorrelation
  rw [naturalActivity_isingNaturalParameter hK]
  by_cases same : u=v
  · subst v
    have d : cubeSupDistance u u=0 := by simp [cubeSupDistance]
    rw [d]
    simp only [Nat.cast_zero,zero_add,div_one]
    exact (sourceCorrelation_le_one _ _ (fun _ => ⟨hx.le,h₁⟩) _ _).trans (by linarith)
  · let a := cubeLatticePoint R u
    let b := cubeLatticePoint R v
    have nd : b-a≠0 := sub_ne_zero.mpr (fun eq => same ((cubeLatticePoint_injective R) eq.symm))
    have translate : freeLimitPair x a b=freeLimitPair x 0 (b-a) := by
      have read := freeLimitPair_translate hx.le h₁ a b (-a)
      simpa only [add_neg_cancel,←sub_eq_add_neg] using read.symm
    have actual := infrared (b-a) nd
    rw [latticeSupDistance_cube_points] at actual
    have distance : 1≤(cubeSupDistance u v:ℝ) := by exact_mod_cast cubeSupDistance_pos_of_ne same
    have scale : I/(cubeSupDistance u v:ℝ)≤(1+2*I)/((cubeSupDistance u v:ℝ)+1) := by
      apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
      have h := mul_le_mul_of_nonneg_left (show 1≤(cubeSupDistance u v:ℝ) from distance) hI
      nlinarith only [h,distance]
    exact ((cubePairCorrelation_le_freeLimitPair hx.le h₁ R u v).trans (translate.le.trans actual)).trans scale

def latticeAxialPoint (d : Axis) (n : ℕ) : FreeLatticeVertex :=
  fun i => if i=d then n else 0

theorem cubeLatticePoint_axial {R n : ℕ} (d : Axis) (inside : n≤R) :
    cubeLatticePoint R (cubeAxialPoint R d n inside)=latticeAxialPoint d n := by
  funext j
  change ((R+(if j=d then n else 0):ℕ):ℤ)-R=if j=d then (n:ℤ) else 0
  by_cases h : j=d <;> simp [h]

theorem freeLimitPair_axial_eq {x : ℝ} (hx : 0≤x) (hx₁ : x≤1) (d : Axis) (n : ℕ) :
    freeLimitPair x 0 (latticeAxialPoint d n)=freeAxialCorrelation x d n := by
  apply le_antisymm
  · apply ciSup_le
    intro R
    by_cases inside : n≤R
    · have h0 : InFreeCube R 0 := by intro j; simp
      have h1 : InFreeCube R (latticeAxialPoint d n) := by
        rw [← cubeLatticePoint_axial d inside]
        exact cubeLatticePoint_mem R _
      rw [freeVolumePair_eq h0 h1]
      have o : vertexOfLatticePoint h0=cubeCenter R := by
        apply cubeLatticePoint_injective R
        rw [cubeLatticePoint_vertexOfLatticePoint,cubeLatticePoint_center]
      have v : vertexOfLatticePoint h1=cubeAxialPoint R d n inside := by
        apply cubeLatticePoint_injective R
        rw [cubeLatticePoint_vertexOfLatticePoint,cubeLatticePoint_axial]
      rw [o,v]
      have room : n+(R-n)=R := by omega
      have bound := freeAxialBox_le_limit hx hx₁ d n (R-n)
      unfold freeAxialBox at bound
      generalize margin : R-n=k at room bound
      subst R
      exact bound
    · unfold freeVolumePair
      have out : ¬(InFreeCube R (0:FreeLatticeVertex) ∧ InFreeCube R (latticeAxialPoint d n)) := by
        intro h
        have cap := (h.2 d).2
        simp [latticeAxialPoint] at cap
        omega
      rw [dite_eq_right out]
      exact (pow_nonneg hx n).trans (freeAxialCorrelation_power_le hx hx₁ d n)
  · apply ciSup_le
    intro k
    unfold freeAxialBox
    have h := cubePairCorrelation_le_freeLimitPair hx hx₁ (n+k) (cubeCenter (n+k))
      (cubeAxialPoint (n+k) d n (Nat.le_add_right _ _))
    rwa [cubeLatticePoint_center,cubeLatticePoint_axial] at h

end
end PaperA.Relay.ThreeTorus

end
end RelayChamberThreeSpatialInfrared

section RelayChamberThreeSpatialDecay

/-! A strict exit coefficient controls free-volume correlations in
every direction. The result uses the native torus only as a finite
comparison graph, before taking the free-cube supremum. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.Ising
open PaperA.Ising.Torus (coordDistance cycleNorm coordDistance_symm coordDistance_self)

private theorem torus_short_difference {L : ℕ} [NeZero L] (a b : Fin L)
    (double : 2*(((a.val:ℤ)-(b.val:ℤ)).natAbs)<L) :
    coordDistance a b=((a.val:ℤ)-(b.val:ℤ)).natAbs := by
  have forward (u v : Fin L) (order : u≤v)
      (room : 2*(v.val-u.val)<L) : coordDistance u v=v.val-u.val := by
    by_cases same : u=v
    · subst v
      simp
    · have hlt : u.val<v.val := lt_of_le_of_ne order (fun h => same (Fin.ext h))
      unfold coordDistance cycleNorm
      rw [neg_sub,Fin.sub_val_of_le order,Fin.val_sub]
      rw [Nat.mod_eq_of_lt (by omega : L-v.val+u.val<L),min_eq_left (by omega)]
  rcases le_total a b with h | h
  · have eq : ((a.val:ℤ)-(b.val:ℤ)).natAbs=b.val-a.val := by change a.val≤b.val at h; omega
    rw [eq] at double ⊢
    exact forward a b h double
  · have eq : ((a.val:ℤ)-(b.val:ℤ)).natAbs=a.val-b.val := by change b.val≤a.val at h; omega
    rw [eq] at double ⊢
    rw [coordDistance_symm]
    exact forward b a h double

theorem freeLimitPair_origin_le_cube_power {x : ℝ} (hx : 0<x) (hx₁ : x≤1) (R : ℕ)
    (contract : cubeExitCoefficient x R<1) (z : FreeLatticeVertex) :
    freeLimitPair x 0 z≤(cubeExitCoefficient x R)^(latticeSupDistance z 0/(R+1)) := by
  obtain ⟨d,_,hd⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset Axis)
    ⟨0,Finset.mem_univ _⟩ (fun i => (z i-0).natAbs)
  have read : latticeSupDistance z 0=(z d).natAbs := by
    unfold latticeSupDistance
    simp only [Pi.zero_apply,sub_zero] at hd ⊢
    exact hd
  rw [read]
  apply ciSup_le
  intro Q
  by_cases inside : InFreeCube Q z
  · have origin : InFreeCube Q 0 := by intro j; simp
    have H0 : vertexOfLatticePoint origin=cubeCenter Q := by
      apply cubeLatticePoint_injective Q
      rw [cubeLatticePoint_vertexOfLatticePoint,cubeLatticePoint_center]
    rw [freeVolumePair_eq origin inside,H0]
    let L := 4*(Q+R+2)+5
    letI : NeZero L := ⟨by unfold L; omega⟩
    have fits : 2*Q+1≤L := by unfold L; omega
    have cutFits : 2*(R+1)+1≤L := by unfold L; omega
    let i := cubeEmbeddingOnTorus fits
    let u := i.vertex (cubeCenter Q)
    let v := i.vertex (vertexOfLatticePoint inside)
    have finite : cubePairCorrelation x Q (cubeCenter Q) (vertexOfLatticePoint inside)≤
        sourceCorrelation (graph L) (fun _ => x) u v :=
      sourceCorrelation_le_embedding i (fun _ => x) (fun _ => ⟨hx.le,hx₁⟩) _ _
    have zv := congrFun (cubeLatticePoint_vertexOfLatticePoint inside) d
    change ((v d).val:ℤ)-Q=z d at zv
    have start : (u d).val=Q := rfl
    have signed : ((u d).val:ℤ)-(v d).val=-(z d) := by rw [start]; omega
    have small : 2*(((u d).val:ℤ)-(v d).val).natAbs<L := by
      rw [signed,Int.natAbs_neg]
      have h := inside d
      unfold L
      omega
    have dist := torus_short_difference (u d) (v d) small
    rw [signed,Int.natAbs_neg] at dist
    have h := torus_axial_correlation_le_cube_power hx.le hx₁ R cutFits (cubeExitCoefficient_pos hx hx₁ R) contract d u v
    rw [dist] at h
    exact finite.trans h
  · unfold freeVolumePair
    rw [dite_eq_right (fun h => inside h.2)]
    exact pow_nonneg (cubeExitCoefficient_pos hx hx₁ R).le _

theorem freeLimitPair_origin_exponential_of_positive_mass {x : ℝ} (hx : 0<x) (hx₁ : x≤1)
    (mass : 0<freeAxialMass x) :
    ∃ B a : ℝ, 0<B ∧ 0<a ∧ ∀ z : FreeLatticeVertex,
      freeLimitPair x 0 z≤B*Real.exp (-(a*(latticeSupDistance z 0:ℝ))) := by
  obtain ⟨R,contract⟩ := exists_strict_cubeExitCoefficient_of_mass_pos hx hx₁ mass
  let α := cubeExitCoefficient x R
  let a := -Real.log α/((R+1:ℕ):ℝ)
  have ap : 0<α := cubeExitCoefficient_pos hx hx₁ R
  have logNeg : Real.log α<0 := Real.log_neg ap contract
  have kp : 0<R+1 := Nat.succ_pos _
  refine ⟨α⁻¹,a,inv_pos.mpr ap,div_pos (neg_pos.mpr logNeg) (by exact_mod_cast kp),?_⟩
  intro z
  let n := latticeSupDistance z 0
  let k := R+1
  have one : ((n:ℝ)/(k:ℝ))-1≤((n/k:ℕ):ℝ) := by
    have cap := Nat.mod_lt n (show 0<k from kp)
    have count := Nat.mod_add_div n k
    have hcap : ((n%k:ℕ):ℝ)<(k:ℝ) := by exact_mod_cast cap
    have hcount : ((n%k:ℕ):ℝ)+(k:ℝ)*((n/k:ℕ):ℝ)=n := by exact_mod_cast count
    have kr : 0<(k:ℝ) := by exact_mod_cast kp
    apply (sub_le_iff_le_add).mpr
    apply (div_le_iff₀ kr).mpr
    nlinarith only [hcap,hcount]
  have order := mul_le_mul_of_nonpos_right one logNeg.le
  calc
    _ ≤ α^(n/k) := freeLimitPair_origin_le_cube_power hx hx₁ R contract z
    _ = Real.exp (((n/k:ℕ):ℝ)*Real.log α) := by
      conv_lhs => rw [← Real.exp_log ap,← Real.exp_nat_mul]
    _ ≤ Real.exp (((n:ℝ)/(k:ℝ)-1)*Real.log α) := Real.exp_le_exp.mpr order
    _ = _ := by
      change Real.exp (((n:ℝ)/(k:ℝ)-1)*Real.log α)=α⁻¹*Real.exp (-(a*(n:ℝ)))
      conv_rhs => rw [← Real.exp_log ap,← Real.exp_neg,← Real.exp_add]
      congr 1
      unfold a k
      ring

end
end PaperA.Relay.ThreeTorus

end
end RelayChamberThreeSpatialDecay
-/
-- P1 END PaperA.RelayChamberThreeSpatialDecay

-- P1 SOURCE PaperA.RelayChamberThreeStationRing block
/-
module

public import PaperA.RelayChamberThreeTranslatedErrors
public import PaperA.RelayChamberThreeStripContainment
public import PaperA.RelayChamberBalancedStations
public import PaperA.RelayChamberGaugePairSupport

/-! A ring of the native pinched charts with the balanced paper spacing.
The right chart of each shifted bridge is the next chart of this same
ring, including at the seam. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical BigOperators Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid Tile PaperA.FK PaperA.Relay.Tube

variable {L R M : ℕ} [NeZero L]

structure PinchedStationRing3 (L R M : ℕ) (normal : Axis) where
  port : BoxVertex R
  room : 10*R+2<L
  radius_pos : 0<R
  multiple : 2≤M
  gap : ℕ → ℕ
  gap_bounds : ∀ j, 4*R+1 ≤ gap j ∧ gap j ≤ 6*R+1
  period : chamberStationOffset gap M = L

namespace PinchedStationRing3

variable {normal : Axis} (T : PinchedStationRing3 L R M normal)

def balanced (normal : Axis) (port : BoxVertex R) (room : 10*R+2<L) (hR : 0<R) :
    PinchedStationRing3 L R (L/(4*R+1)) normal :=
  ⟨port,room,hR,chamberBalancedStation_count L R room,chamberBalancedStationGap L R,
    chamberBalancedStationGap_fit L R room,chamberBalancedStationGap_once L R room⟩

abbrev axial (_ : PinchedStationRing3 L R M normal) := firstTangent normal
abbrev station (_ : PinchedStationRing3 L R M normal) := secondTangent normal

theorem transverse : T.station ≠ T.axial := (tangents_distinct normal).symm

theorem normal_ne_axial : normal ≠ T.axial := by
  change normal ≠ firstTangent normal
  fin_cases normal <;> decide
theorem normal_ne_station : normal ≠ T.station := by
  change normal ≠ secondTangent normal
  fin_cases normal <;> decide

def first : Fin M := ⟨0,by have := T.multiple; omega⟩
def next (i : Fin M) : Fin M :=
  if h : i.val+1<M then ⟨i.val+1,h⟩ else T.first

theorem next_ne (i : Fin M) : T.next i ≠ i := by
  intro eq
  have v := congrArg Fin.val eq
  unfold next at v
  split at v
  · simp only at v
    omega
  · change 0=i.val at v
    have := T.multiple
    omega

abbrev offset (j : ℕ) := chamberStationOffset T.gap j

theorem offset_period : T.offset M=L := T.period

theorem offset_first : T.offset T.first.val=0 := by
  change chamberStationOffset T.gap 0=0
  simp [chamberStationOffset]

theorem offset_succ (j : ℕ) : T.offset (j+1)=T.offset j+T.gap j :=
  chamberStationOffset_succ T.gap j

theorem offset_mono : Monotone T.offset := chamberStationOffset_mono T.gap

theorem offset_room (i : Fin M) : T.offset i.val+2*R<L := by
  have lePeriod := T.offset_mono (Nat.succ_le_of_lt i.isLt)
  rw [T.offset_period,T.offset_succ] at lePeriod
  have lo := (T.gap_bounds i.val).1
  omega

theorem offset_apart {i j : Fin M} (h : i.val<j.val) : T.offset i.val+2*R<T.offset j.val := by
  have hd := T.offset_mono (Nat.succ_le_of_lt h)
  rw [T.offset_succ] at hd
  have lo := (T.gap_bounds i.val).1
  omega

theorem offset_next (i : Fin M) :
    (T.offset (T.next i).val : Fin L) = (T.offset i.val : Fin L)+(T.gap i.val : Fin L) := by
  rw [← Nat.cast_add,← T.offset_succ]
  unfold next
  split
  · rfl
  · have seam : i.val+1=M := by have := i.isLt; omega
    rw [seam,T.offset_period,T.offset_first,Nat.cast_zero,Fin.natCast_self]

def shiftAt (i : Fin M) : Vertex L := Pi.single T.station (T.offset i.val : Fin L)

theorem shiftAt_next (i : Fin M) :
    T.shiftAt (T.next i)=T.shiftAt i+Pi.single T.station (T.gap i.val : Fin L) := by
  funext j
  by_cases same : j=T.station
  · subst j
    simp only [shiftAt,Pi.single_eq_same,Pi.add_apply,offset_next]
  · simp only [shiftAt,Pi.single_eq_of_ne same,Pi.add_apply,add_zero]

theorem short (T : PinchedStationRing3 L R M normal) : 2*R+1<L := by have := T.room; omega

theorem count (T : PinchedStationRing3 L R M normal) : 0<pinchedChamberCount L R := by
  unfold pinchedChamberCount
  exact Nat.div_pos T.short.le (by omega)

def tube (i : Fin M) : PinchedTubeChart3 L R T.axial :=
  PinchedTubeChart3.atStation T.axial T.station T.short T.port T.transverse (T.offset i.val) (T.offset_room i)

theorem tube_station_bounds (i : Fin M) (u : PinchedVertex3 (L:=L) (R:=R) T.axial) :
    T.offset i.val ≤ ((T.tube i).embed.vertex u T.station).val ∧
      ((T.tube i).embed.vertex u T.station).val≤T.offset i.val+2*R := by
  have room := T.offset_room i
  have h := (T.tube i).vertex_transverse_val u T.transverse
  have upper := (T.tube i).transverse_vertex_bound u T.transverse
  have shiftVal : ((T.tube i).offset T.station).val=T.offset i.val := by
    change ((T.shiftAt i) T.station).val=_
    rw [shiftAt,Pi.single_eq_same,Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
  rw [h,shiftVal]
  omega

theorem vertex_apart {i j : Fin M} (dist : i ≠ j) :
    Disjoint (Set.range (T.tube i).embed.vertex) (Set.range (T.tube j).embed.vertex) := by
  rw [Set.disjoint_left]
  rintro z ⟨u,hu⟩ ⟨v,hv⟩
  have eq := congrArg (fun x : Vertex L => (x T.station).val) (hu.trans hv.symm)
  obtain ⟨lu,uu⟩ := T.tube_station_bounds i u
  obtain ⟨lv,uv⟩ := T.tube_station_bounds j v
  have different : i.val≠j.val := fun h => dist (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne different with h | h
  · have apart := T.offset_apart h
    omega
  · have apart := T.offset_apart h
    omega

def pair (i j : Fin M) (dist : i≠j) : PinchedPair3 L R T.axial :=
  ⟨T.tube i,T.tube j,T.vertex_apart dist⟩

theorem edge_apart {i j : Fin M} (dist : i≠j) :
    Disjoint (T.tube i).edges (T.tube j).edges := (T.pair i j dist).edgeApart

def bridge (i : Fin M) : AdjacentBridge3 L R T.axial where
  station := T.station
  transverse := T.transverse
  gap := T.gap i.val
  separated := by have := (T.gap_bounds i.val).1; omega
  spacing := by have := (T.gap_bounds i.val).2; omega
  room := T.room
  positive := T.radius_pos
  port := T.port
  count := T.count

theorem translateBond3_comp (δ η : Vertex L) (e : Bond L) :
    translateBond3 δ (translateBond3 η e)=translateBond3 (δ+η) e := by
  refine Prod.ext ?_ ?_
  · rfl
  · funext j
    change (e.2 j+η j)+δ j=e.2 j+(δ j+η j)
    abel

theorem bridge_left_edge (i : Fin M) (e : PinchedBond3 (L:=L) (R:=R) T.axial) :
    translateBond3 (T.shiftAt i) ((T.bridge i).pair.leftTube.embed.edge e) = (T.tube i).embed.edge e := by
  rw [(T.bridge i).leftEdge_eq]
  rfl

theorem bridge_right_edge (i : Fin M) (e : PinchedBond3 (L:=L) (R:=R) T.axial) :
    translateBond3 (T.shiftAt i) ((T.bridge i).pair.rightTube.embed.edge e) = (T.tube (T.next i)).embed.edge e := by
  rw [(T.bridge i).rightEdge_eq]
  change translateBond3 (T.shiftAt i)
    (translateBond3 (Pi.single T.station (T.gap i.val : Fin L)) (pinchedBond3 T.axial T.short T.port e)) =
      translateBond3 (T.shiftAt (T.next i)) (pinchedBond3 T.axial T.short T.port e)
  rw [translateBond3_comp,shiftAt_next]

def tubeBox (i : Fin M) (j : Axis) : Arc L :=
  ⟨T.shiftAt i j,2*R,by have := T.room; omega⟩

abbrev pairBox (i : Fin M) := (T.bridge i).shiftedCylinder (T.shiftAt i)

theorem tube_vertex_in (i : Fin M) (u : PinchedVertex3 (L:=L) (R:=R) T.axial) :
    (T.tube i).embed.vertex u ∈ pairCylinder T.axial (T.tubeBox i) := by
  intro j hj
  change (((pinchedVertex3 T.axial T.short u) j + T.shiftAt i j)-T.shiftAt i j).val ≤ 2*R
  rw [add_sub_cancel_right]
  exact (T.tube i).transverse_vertex_bound u hj

theorem tube_bond_in (i : Fin M) (e : Bond L) (he : e∈(T.tube i).edges) :
    e∈pairCylinderBonds T.axial (T.tubeBox i) := by
  obtain ⟨a,rfl⟩ := (chartEdges_mem _ _).mp he
  rw [mem_pairCylinderBonds,(T.tube i).embed.src_eq,(T.tube i).embed.dst_eq]
  exact ⟨T.tube_vertex_in i _,T.tube_vertex_in i _⟩

theorem pairBox_start (i : Fin M) (j : Axis) : (T.pairBox i j).start=T.shiftAt i j := by
  change 0+T.shiftAt i j=_
  rw [zero_add]

theorem pairBox_width (i : Fin M) (j : Axis) :
    (T.pairBox i j).width=if j=T.station then T.gap i.val+2*R else 2*R := rfl

theorem productChains_subarc {A B : Axis → Arc L} {k : Axis → ℕ}
    (start : ∀ j ≠ T.axial, (A j).start=(B j).start+(k j : Fin L))
    (width : ∀ j ≠ T.axial, k j+(A j).width≤(B j).width) (n : ℕ) :
    productChains (pairCylinderProduct T.axial A) n ≤ productChains (pairCylinderProduct T.axial B) n := by
  intro C localC w hw
  obtain ⟨hit,deg⟩ := localC hw
  refine ⟨?_,deg⟩
  obtain ⟨a,b,c,⟨⟩⟩ := w
  have one (j : Axis) (x : Tile L) (old : insideAxis (pairCylinderProduct T.axial A j) x) :
      insideAxis (pairCylinderProduct T.axial B j) x := by
    by_cases h : j=T.axial
    · simp [pairCylinderProduct,h,insideAxis]
    · simp only [pairCylinderProduct,ite_eq_right h,insideAxis] at old ⊢
      exact chamberInsideTile_of_subarc (start j h) (width j h) old
  exact ⟨one 0 a hit.1,one 1 b hit.2.1,one 2 c hit.2.2.1,trivial⟩

theorem tube_left_local (i : Fin M) (n : ℕ) :
    productChains (pairCylinderProduct T.axial (T.tubeBox i)) n ≤
      productChains (pairCylinderProduct T.axial (T.pairBox i)) n := by
  apply T.productChains_subarc (k:=fun _ => 0) _ _ n
  · intro j _
    rw [T.pairBox_start,Nat.cast_zero,add_zero]
    rfl
  · intro j _
    rw [T.pairBox_width]
    change 0+2*R≤_
    split <;> omega

theorem tube_right_local (i : Fin M) (n : ℕ) :
    productChains (pairCylinderProduct T.axial (T.tubeBox (T.next i))) n ≤
      productChains (pairCylinderProduct T.axial (T.pairBox i)) n := by
  apply T.productChains_subarc (k:=fun j => if j=T.station then T.gap i.val else 0) _ _ n
  · intro j _
    rw [T.pairBox_start]
    change T.shiftAt (T.next i) j = _
    rw [T.shiftAt_next,Pi.add_apply]
    by_cases h : j=T.station
    · subst j
      simp only [eq_self,ite_true,Pi.single_eq_same]
    · simp only [h,ite_false,Pi.single_eq_of_ne h,Nat.cast_zero]
  · intro j _
    rw [T.pairBox_width]
    by_cases h : j=T.station <;> simp [h,tubeBox]

def height : Fin L := (T.port normal).val
def origin : Fin L := (T.port T.station).val

def position (i : Fin M) : Fin L := T.origin+(T.offset i.val : Fin L)

theorem position_next (i : Fin M) : T.position (T.next i)=T.position i+(T.gap i.val : Fin L) := by
  rw [position,position,T.offset_next,add_assoc]

theorem position_first : T.position T.first = T.origin := by
  simp only [position,T.offset_first,Nat.cast_zero,add_zero]

theorem strip_local (i : Fin M) :
    straightStrip3 normal T.height (T.position i) (T.gap i.val) ∈
      productChains (pairCylinderProduct T.axial (T.pairBox i)) 2 := by
  apply straightStrip3_inCylinder
  · rw [Arc.contains,T.pairBox_start,T.pairBox_width,ite_eq_right T.normal_ne_station,
      shiftAt,Pi.single_eq_of_ne T.normal_ne_station,sub_zero]
    have h := (T.port normal).isLt
    have := T.room
    change (((T.port normal).val : ℕ) : Fin L).val ≤ 2*R
    rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [T.pairBox_start,T.pairBox_width,ite_eq_left rfl,position,shiftAt,Pi.single_eq_same,add_sub_cancel_right]
    have h := (T.port T.station).isLt
    have := T.room
    change (((T.port T.station).val : ℕ) : Fin L).val + T.gap i.val ≤ _
    rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
    omega

theorem circle_local (i : Fin M) :
    straightAxialCircle3 normal T.height (T.position i) ∈
      productChains (pairCylinderProduct T.axial (T.tubeBox i)) 1 := by
  apply straightAxialCircle3_inside
  · intro j _
    have := T.room
    change 2*R+1<L
    omega
  · intro j notAxial
    rw [Arc.contains]
    by_cases atStation : j=T.station
    · subst j
      rw [ite_eq_left rfl]
      change (T.origin+(T.offset i.val : Fin L)-T.shiftAt i T.station).val ≤ 2*R
      rw [shiftAt,Pi.single_eq_same,add_sub_cancel_right]
      have h := (T.port T.station).isLt
      have := T.room
      change (((T.port T.station).val : ℕ) : Fin L).val ≤ 2*R
      rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [ite_eq_right atStation]
      change (T.height-T.shiftAt i j).val≤2*R
      rw [shiftAt,Pi.single_eq_of_ne atStation,sub_zero]
      have h := (T.port normal).isLt
      have := T.room
      change (((T.port normal).val : ℕ) : Fin L).val ≤ 2*R
      rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
      omega

end PinchedStationRing3
end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreeStationRing

-- P1 SOURCE PaperA.RelayChamberThreeStripContainment block
/-
module

public import PaperA.RelayChamberThreeReferenceCircle

/-! The straight reference strip joining the two translated port axes
is itself supported in the actual native pair cylinder. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid Tile PaperA.FK

variable {L R : ℕ} [NeZero L]

private theorem normal_ne_first (normal : Axis) : normal ≠ firstTangent normal := by
  fin_cases normal <;> decide

private theorem normal_ne_second (normal : Axis) : normal ≠ secondTangent normal := by
  fin_cases normal <;> decide

private theorem normal_of_other (normal i : Axis) (notFirst : i ≠ firstTangent normal)
    (notSecond : i ≠ secondTangent normal) : i=normal := by
  fin_cases normal <;> fin_cases i <;> simp_all [firstTangent,secondTangent]

theorem straightStrip3_inCylinder (normal : Axis) (B : Axis → Arc L)
    (height start : Fin L) (width : ℕ) (fitsHeight : (B normal).contains height)
    (fitsWidth : (start-(B (secondTangent normal)).start).val+width ≤ (B (secondTangent normal)).width) :
    straightStrip3 normal height start width ∈ productChains (pairCylinderProduct (firstTangent normal) B) 2 := by
  unfold straightStrip3 straightRow3
  apply Submodule.sum_mem
  intro k hk
  apply Submodule.sum_mem
  intro x _
  let point := sheetPoint3 normal height x (start+(k:Fin L))
  intro z hz
  change z ∈ (atom (plaquetteWord (normal,point))).support at hz
  obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hz)
  have every (i : Axis) : insideAxis (pairCylinderProduct (firstTangent normal) B i) (faceTile point normal i) := by
    by_cases free : i=firstTangent normal
    · simp [pairCylinderProduct,insideAxis,free]
    · rw [pairCylinderProduct,ite_eq_right free]
      change insideTile (B i) (faceTile point normal i)
      by_cases station : i=secondTangent normal
      · subst i
        rw [faceTile,ite_eq_right (normal_ne_second normal).symm]
        have atStation : point (secondTangent normal) = start+(k:Fin L) := by
          simp [point,sheetPoint3,(tangents_distinct normal).symm]
        rw [atStation]
        let A := B (secondTangent normal)
        change ((start+(k:Fin L))-A.start).val+1 ≤ A.width
        rw [show (start+(k:Fin L))-A.start = (start-A.start)+(k:Fin L) by abel,
          Fin.val_add,Fin.val_natCast,Nat.add_mod_mod]
        have bound := Nat.mod_le ((start-A.start).val+k) L
        have before := Finset.mem_range.mp hk
        change (start-A.start).val+width ≤ A.width at fitsWidth
        omega
      · have atNormal := normal_of_other normal i free station
        subst i
        rw [faceTile,ite_eq_left rfl]
        have read : point normal=height := by simp [point,sheetPoint3,normal_ne_first,normal_ne_second]
        exact read.symm ▸ fitsHeight
  exact ⟨⟨every 0,every 1,every 2,trivial⟩,plaquetteWord_degree _⟩

theorem adjacentStraightStrip3_contained (normal : Axis) (gap : ℕ) (room : gap+2*R<L) (port : BoxVertex R) :
    straightStrip3 normal ((port normal).val : Fin L) ((port (secondTangent normal)).val : Fin L) gap ∈
      productChains (pairCylinderProduct (firstTangent normal) (adjacentCylinderBox3 (secondTangent normal) gap room)) 2 := by
  apply straightStrip3_inCylinder
  · have fit := (port normal).isLt
    change ((((port normal).val : ℕ) : Fin L)-0).val ≤ if normal=secondTangent normal then gap+2*R else 2*R
    rw [sub_zero,ite_eq_right (normal_ne_second normal),Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
    omega
  · have fit := (port (secondTangent normal)).isLt
    change ((((port (secondTangent normal)).val : ℕ) : Fin L)-0).val+gap ≤
      if secondTangent normal=secondTangent normal then gap+2*R else 2*R
    rw [sub_zero,ite_eq_left rfl,Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
    omega

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreeStripContainment

-- P1 SOURCE PaperA.RelayChamberThreeStripHomology block
/-
module

public import PaperA.RelayChamberThreeCoordinateStrips

/-! A sequence of straight strips whose widths cover one period
represents the corresponding coordinate sheet. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical BigOperators Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid Tile PaperA.FK PaperA.Ising

variable {L : ℕ} [NeZero L]

private def stripNormalizedTile : Tile L → Tile L
  | vertex _ => vertex 0
  | edge _ => edge closingCoordinate

private def stripNormalizedWord : {n : ℕ} → Word L n → Word L n
  | 0,w => w
  | _+1,(a,w) => (stripNormalizedTile a,stripNormalizedWord w)

private theorem closing_val : (closingCoordinate (L:=L)).val+1=L := by
  have pos := Nat.pos_of_ne_zero (NeZero.ne L)
  change L-1+1=L
  omega

private theorem close_iff (x : Fin L) : x.val+1=L ↔ x=closingCoordinate := by
  constructor
  · intro hx
    apply Fin.ext
    have read := closing_val (L:=L)
    omega
  · rintro rfl
    exact closing_val

private theorem stripAtom_normalized {n : ℕ} (w : Word L n) :
    torusP n (atom w) =
      if usesClosingEdges w then torusP n (atom (stripNormalizedWord w)) else 0 := by
  induction n with
  | zero => simp [usesClosingEdges,stripNormalizedWord]
  | succ n ih =>
    obtain ⟨a,w⟩ := w
    rw [← cons_atom (n:=n) a w,p_cons,stripNormalizedWord,
      ← cons_atom (n:=n) (stripNormalizedTile a) (stripNormalizedWord w),p_cons,ih w]
    cases a with
    | vertex x =>
      by_cases hw : usesClosingEdges w <;> simp [circleP,stripNormalizedTile,usesClosingEdges,hw]
    | edge x =>
      by_cases hx : x.val+1=L <;> by_cases hw : usesClosingEdges w <;>
        simp [circleP,stripNormalizedTile,usesClosingEdges,hx,hw,closing_val]

private theorem coordinatePlaquette_normalized (normal : Axis) (h x y : Fin L) :
    stripNormalizedWord (plaquetteWord (normal,sheetPoint3 normal h x y)) = sheetRepresentative L normal := by
  fin_cases normal <;> rfl

private theorem coordinatePlaquette_closes (normal : Axis) (h x y : Fin L) :
    usesClosingEdges (plaquetteWord (normal,sheetPoint3 normal h x y)) ↔ x=closingCoordinate ∧ y=closingCoordinate := by
  fin_cases normal <;>
    simp [plaquetteWord,sheetPoint3,firstTangent,secondTangent,faceTile,usesClosingEdges,close_iff]

private theorem coordinatePlaquette_project (normal : Axis) (h x y : Fin L) :
    torusP 3 (atom (plaquetteWord (normal,sheetPoint3 normal h x y))) =
      if x=closingCoordinate ∧ y=closingCoordinate then sheetCycle L normal else 0 := by
  rw [stripAtom_normalized,coordinatePlaquette_closes,coordinatePlaquette_normalized,sheetCycle]
  split_ifs <;> rfl

private theorem straightRow3_projection (normal : Axis) (height y : Fin L) :
    torusP 3 (straightRow3 normal height y) = if y=closingCoordinate then sheetCycle L normal else 0 := by
  rw [straightRow3,map_sum]
  by_cases close : y=closingCoordinate
  · rw [ite_eq_left close,Finset.sum_eq_single closingCoordinate]
    · simpa [close] using coordinatePlaquette_project normal height (closingCoordinate (L:=L)) y
    · intro k _ off
      simpa [off] using coordinatePlaquette_project normal height k y
    · simp
  · rw [ite_eq_right close]
    apply Finset.sum_eq_zero
    intro k _
    simpa [close] using coordinatePlaquette_project normal height k y

theorem straightStrip3_full_projection (normal : Axis) (height start : Fin L) :
    torusP 3 (straightStrip3 normal height start L) = sheetCycle L normal := by
  rw [straightStrip3,map_sum]
  let values (y : Fin L) : Chain (Word L 3) :=
    if y=closingCoordinate then sheetCycle L normal else 0
  calc
    _ = ∑ k ∈ Finset.range L, values (start+(k:Fin L)) := by
      exact Finset.sum_congr rfl (fun k _ => straightRow3_projection normal height (start+(k:Fin L)))
    _ = ∑ y : Fin L, values (start+y) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => values (start+(k:Fin L)))]
      simp only [Fin.cast_val_eq_self]
    _ = ∑ y : Fin L, values y := Equiv.sum_comp (Equiv.addLeft start) values
    _ = _ := by simp [values]

theorem straightStrip3_grade (normal : Axis) (height start : Fin L) (width : ℕ) :
    straightStrip3 normal height start width ∈ grade 2 := by
  unfold straightStrip3 straightRow3
  apply Submodule.sum_mem
  intro k _
  apply Submodule.sum_mem
  intro x _
  simpa only [plaquetteWord_degree] using grade_atom (plaquetteWord (normal,sheetPoint3 normal height x (start+(k:Fin L))))

/-- The actual ordered ring of reference strips represents the selected
coordinate-plane class, even if its starting station lies at the seam. -/
theorem straightStripRing3_class (normal : Axis) (height start : Fin L) (gaps : List ℕ)
    (period : gaps.sum=L) :
    let cycle : twoCycles L := ⟨straightStripRing3 normal height start gaps,
      by rw [straightStripRing3_eq]; exact straightStrip3_grade _ _ _ _,
      straightStripRing3_closed normal height start gaps period⟩
    (twoBoundaries L).mkQ cycle = coordinateSheetClass L normal := by
  intro cycle
  have proj : torusP 3 cycle.val = sheetCycle L normal := by
    change torusP 3 (straightStripRing3 normal height start gaps) = _
    rw [straightStripRing3_eq,period,straightStrip3_full_projection]
  unfold coordinateSheetClass
  apply (Submodule.Quotient.eq _).mpr
  rw [← cycleCoordinates_ker]
  change cycleCoordinates L (cycle-coordinateTwoCycle L normal) = 0
  rw [map_sub]
  apply sub_eq_zero.mpr
  funext i
  change torusP 3 cycle.val (sheetRepresentative L i) =
    torusP 3 (sheetCycle L normal) (sheetRepresentative L i)
  rw [proj,sheetCycle,torusP_idempotent]

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreeStripHomology

-- P1 SOURCE PaperA.RelayChamberThreeSubcriticalMass block
/-
module

public import PaperA.RelayChamberThreeCriticalMass
public import PaperA.RelayFKSharpnessArm
public import PaperA.FKHalfSpaceSpinLimit

/-! Any contracting finite set in a 3D free cube gives positive axial
mass. The finite FK response then shows positive mass strictly below
the wired plus-magnetization threshold. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.Ising PaperA.Ising.Xi PaperA.Ising.StaticWinding
open PaperA.FK.LocalArmDensity (isingBondIntens)
open PaperA.Ising.Torus (coordDistance)

theorem freeAxialMass_pos_of_finiteCubeCut {x : ℝ} (hx : 0<x) (hx₁ : x≤1) (R : ℕ)
    (S : Finset (BoxVertex (R+1))) (root : cubeCenter (R+1)∈S) (inside : S⊆cubeInterior R)
    (small : finiteExitCoefficient (boxGraph (R+1)) x S (cubeCenter (R+1))<1) :
    0<freeAxialMass x := by
  let β := max (finiteExitCoefficient (boxGraph (R+1)) x S (cubeCenter (R+1))) 0
  let α := (1+β)/2
  have bn : 0≤β := le_max_right _ _
  have bc : β<1 := max_lt small (by norm_num)
  have ap : 0<α := by dsimp [α]; linarith
  have ac : α<1 := by dsimp [α]; linarith
  have scale : finiteExitCoefficient (boxGraph (R+1)) x S (cubeCenter (R+1))≤α :=
    (le_max_left _ _).trans (show β≤α by dsimp [α]; linarith)
  have up (n : ℕ) : freeAxialCorrelation x 0 n≤α^(n/(R+1)) := by
    apply freeAxialCorrelation_le_of_uniform_torus hx.le hx₁ R 0 n
    intro L inst fit u v
    let i := cubeEmbeddingOnTorus fit
    let C := S.map i.vertex
    let o := i.vertex (cubeCenter (R+1))
    have cover (e : Bond L) :
        (graph L).src e∈C ∨ (graph L).dst e∈C → e∈Set.range i.edge := by
      have sub : C⊆(cubeInterior R).map i.vertex := Finset.map_subset_map.mpr inside
      intro ends
      exact cubeShell_covers_incident_on_torus fit e (ends.imp (fun h => sub h) (fun h => sub h))
    have cost : (∑ e, exitWeight (graph L) (fun _ => x) C o e)≤α :=
      (i.sum_exitWeight_map (fun _ => x) S (cubeCenter (R+1)) cover).le.trans scale
    have spatial (a : Vertex L) (ha : a∈C) (d : Axis) : coordDistance (o d) (a d)≤R := by
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp ha
      exact cubeInterior_axialDistance_le fit v (inside hv) d
    exact torus_axial_correlation_le_finiteCut hx.le hx₁ (by omega) R C o
      (Finset.mem_map_of_mem i.vertex root) spatial ap ac cost 0 u v
  let k := R+1
  let D := freeAxialData hx hx₁ 0
  have kp : 0<k := by unfold k; omega
  have kr : 0<(k:ℝ) := by exact_mod_cast kp
  have lower (n b : ℕ) : (D.g n)^b≤D.g (b*n) := by
    induction b with
    | zero =>
      rw [pow_zero,zero_mul]
      exact freeAxialCorrelation_power_le hx.le hx₁ 0 0
    | succ b ih =>
      rw [pow_succ,Nat.succ_mul]
      exact (mul_le_mul_of_nonneg_right ih (D.g_pos n).le).trans (D.association _ _)
  have bound : -Real.log α/(k:ℝ)≤freeAxialMass x := by
    unfold freeAxialMass axialMass
    apply le_csInf
    · exact ⟨_,1,Set.mem_Ici.mpr le_rfl,rfl⟩
    · rintro _ ⟨n,hn,rfl⟩
      have nr : 0<(n:ℝ) := by exact_mod_cast (show 0<n from hn)
      have h := up (k*n)
      change D.g (k*n)≤α^((k*n)/k) at h
      have count : (k*n)/k=n := by rw [Nat.mul_comm k n,Nat.mul_div_left n kp]
      rw [count] at h
      have compare := Real.log_le_log (pow_pos (D.g_pos n) k) ((lower n k).trans h)
      rw [Real.log_pow,Real.log_pow] at compare
      change -Real.log α/(k:ℝ)≤-Real.log (D.g n)/(n:ℝ)
      apply (div_le_div_iff₀ kr nr).mpr
      linarith only [compare]
  exact (div_pos (neg_pos.mpr (Real.log_neg ap ac)) kr).trans_le bound

theorem cubeFreeBoundaryArm_le_plus {K : ℝ} (hK : 0<K) (r : ℕ) :
    graphEvent (boxGraph (r+1)) (bondFromActivity fun _ => Real.tanh K)
      (fun ω => reachSet (boxGraph (r+1)) (cubeBoundary (r+1)) ω (cubeCenter (r+1)))≤
        cubePlusMagnetization K r := by
  let hub : BoxVertex (r+1) := 0
  have hHub : hub∈cubeBoundary (r+1) := by
    simp only [cubeBoundary,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨0,.inl rfl⟩
  rw [cubePlusMagnetization_eq_ising_plus hK]
  exact fk_reachSet_le_plus_center _ _ hub hHub _ (fun _ => hK.le)
    ⟨cubeCenter _,(mem_variableInterior _ _).mpr (cubeCenter_not_mem_boundary (by omega))⟩

private theorem finiteParameter_activity {K : ℝ} (hK : 0<K) :
    fkActivityFromParameter (isingBondIntens K)=Real.tanh K := by
  let x := Real.tanh K
  have xp : 0<x := native_xi_positive_tanh hK
  have parameter : 2*x/(1+x)=isingBondIntens K :=
    fk_parameter_tanh (fun _ : Unit => K) ()
  have first : 0<1+x := by positivity
  have dp : 0<2-2*x/(1+x) := by
    have split : 2*x/(1+x)<2 := (div_lt_iff₀ first).mpr (by linarith)
    linarith
  rw [← parameter]
  unfold fkActivityFromParameter
  field_simp [first.ne',dp.ne']
  ring

theorem freeAxialMass_pos_below_plusCritical {K : ℝ} (hK : 0<K) (below : K<cubePlusCriticalCoupling) :
    0<freeAxialMass (Real.tanh K) := by
  by_contra! hmass
  let J := (K+cubePlusCriticalCoupling)/2
  have high : K<J := by dsimp [J]; linarith
  have Jlow : J<cubePlusCriticalCoupling := by dsimp [J]; linarith
  have Jp : 0<J := hK.trans high
  let p₀ := isingBondIntens K
  let p₁ := isingBondIntens J
  have pp : 0<p₀ := by
    unfold p₀ isingBondIntens
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have pcap : p₁<1 := by unfold p₁ isingBondIntens; linarith [Real.exp_pos (-2*J)]
  have strict : p₀<p₁ := by
    unfold p₀ p₁ isingBondIntens
    exact sub_lt_sub_left (Real.exp_lt_exp.mpr (by linarith)) _
  have lower : 0<1-Real.exp (-(p₁-p₀)/2) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have positive : 0<⨅ r : ℕ, cubePlusMagnetization J r := by
    apply lower.trans_le
    apply le_ciInf
    intro r
    let H := boxGraph (r+1)
    let B := cubeBoundary (r+1)
    have noCert (t : ℝ) (ht : t∈Set.Icc p₀ p₁) (S : Finset (BoxVertex (r+1)))
        (root : cubeCenter (r+1)∈S) (apart : Disjoint S B) :
        1≤finiteExitCoefficient H (fkActivityFromParameter t) S (cubeCenter (r+1)) := by
      have xp := native_xi_positive_tanh hK
      have x₁ := (Real.tanh_lt_one K).le
      have placed : S⊆cubeInterior r := by
        intro u hu
        have h := (cubeBoundary_not_mem u).mp (Finset.disjoint_left.mp apart hu)
        apply (mem_cubeInterior u).mpr
        intro k
        have := h k
        omega
      have initial : 1≤finiteExitCoefficient H (Real.tanh K) S (cubeCenter (r+1)) :=
        le_of_not_gt (fun cut => (not_lt_of_ge hmass)
          (freeAxialMass_pos_of_finiteCubeCut xp x₁ r S root placed cut))
      have mono : Real.tanh K≤fkActivityFromParameter t := by
        rw [← finiteParameter_activity hK]
        unfold fkActivityFromParameter
        apply (div_le_div_iff₀ (by linarith [strict,pcap]) (by linarith [ht.2,pcap])).mpr
        nlinarith only [ht.1]
      apply initial.trans
      exact Finset.sum_le_sum (fun e _ => exitWeight_mono H S (fun _ => xp.le)
        (fun _ => (fkActivityFromParameter_properties (pp.le.trans ht.1) (ht.2.trans_lt pcap)).2.1)
        (fun _ => mono) _ e)
    have arm := fk_reachSet_lower_of_no_contraction_between H B
      (cubeCenter_not_mem_boundary (by omega)) pp pcap strict.le noCert
    have parameter : (fun _ : BoxBond (r+1) => p₁)=bondFromActivity (fun _ => Real.tanh J) :=
      (funext (fk_parameter_tanh (fun _ : BoxBond (r+1) => J))).symm
    rw [parameter] at arm
    exact arm.trans (cubeFreeBoundaryArm_le_plus Jp r)
  have hJ : J∈cubePositivePlusCouplings := ⟨Jp,positive⟩
  have bounded : BddBelow cubePositivePlusCouplings := ⟨0,fun _ h => h.1.le⟩
  exact (not_lt_of_ge (csInf_le bounded hJ)) Jlow

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreeSubcriticalMass

-- P1 SOURCE PaperA.RelayChamberThreeSyndrome block
/-
module

public import PaperA.RelayChamberThreeProjection
public import Mathlib.LinearAlgebra.Quotient.Basic

/-! Legal binary syndromes and the two-dimensional homology of the
actual three-dimensional plaquette system. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK

variable {L : ℕ} [NeZero L]

abbrev TwoChain (L : ℕ) [NeZero L] := ↥(grade (L:=L) (n:=3) 2)

def syndromeSpace (L : ℕ) [NeZero L] : Submodule Bit (Chain (Bond L)) :=
  LinearMap.ker (incidenceBoundary L) ⊓ LinearMap.ker ((winding L).comp (bondChain L))

abbrev Syndrome (L : ℕ) [NeZero L] := ↥(syndromeSpace L)

instance : Fintype (Syndrome L) := by
  let repr (s : Syndrome L) : Bits (Bond L) := s.val
  letI : Finite (Syndrome L) :=
    Finite.of_injective repr (fun _ _ h => Subtype.ext (Finsupp.ext (congrFun h)))
  exact Fintype.ofFinite _

theorem winding_bondChain_apply (s : Chain (Bond L)) (i : Axis) :
    winding L (bondChain L s) i = ∑ b : Bond L, s b *
      (if b.1 = i ∧ (b.2 b.1).val+1=L then 1 else 0) := by
  have coeff (b : Bond L) : winding L (bondChain L (atom b)) i =
      (if b.1 = i ∧ (b.2 b.1).val+1=L then 1 else 0) := by
    simpa only [bondChain,recode_atom] using winding_bond b i
  rw [← Finset.sum_subset (Finset.subset_univ s.support) (fun b _ hb => by
    rw [Finsupp.notMem_support_iff.mp hb,zero_mul])]
  conv_lhs => rw [← expand_atoms s]
  rw [map_sum,map_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro b _
  rw [map_smul,map_smul,Pi.smul_apply,smul_eq_mul,coeff]

theorem incidenceBoundary_apply (s : Chain (Bond L)) (x : Vertex L) :
    incidenceBoundary L s x = ((incident (graph L)).mulVecLin (fun b => s b)) x := by
  change incidenceBoundary L s x = ∑ b : Bond L, incident (graph L) x b * s b
  rw [← Finset.sum_subset (Finset.subset_univ s.support) (fun b _ hb => by
    rw [Finsupp.notMem_support_iff.mp hb,mul_zero])]
  conv_lhs => rw [← expand_atoms s]
  rw [map_sum,Finset.sum_apply']
  apply Finset.sum_congr rfl
  intro b _
  simp only [map_smul,Finsupp.smul_apply,incidenceBoundary,LinearMap.add_apply,recode_atom,
    Finsupp.add_apply,smul_eq_mul]
  by_cases hs : x = (graph L).src b <;> by_cases ht : x = (graph L).dst b <;>
    simp [atom,incident,Finsupp.single_apply,hs,ht,eq_comm,mul_comm]

/-- Legal syndromes are exactly the even, zero-winding physical edge
chains. In particular every legal syndrome is filled by plaquettes. -/
theorem mem_syndromeSpace_iff_fillable (s : Chain (Bond L)) :
    s ∈ syndromeSpace L ↔ ∃ c ∈ grade 2, d 3 c = bondChain L s := by
  change (incidenceBoundary L s = 0 ∧ winding L (bondChain L s) = 0) ↔ _
  rw [← bondChain_even_iff,winding_zero_iff_projection_zero (bondChain_grade s)]
  constructor
  · rintro ⟨closed,wind⟩
    refine ⟨torusH 3 (bondChain L s),torusH_grade (bondChain_grade s),?_⟩
    simpa only [closed,wind,map_zero,add_zero] using torus_homotopy 3 (bondChain L s)
  · rintro ⟨c,_,boundary⟩
    rw [← boundary,torusP_boundary_zero]
    exact ⟨LinearMap.congr_fun (d_squared 3) c,rfl⟩

/-- View the four boundary bonds of a plaquette as an edge chain. -/
def plaquetteBoundary (p : Plaquette L) : Chain (Bond L) :=
  let i := firstTangent p.1
  let j := secondTangent p.1
  atom (i,p.2) + atom (i,shift p.2 j) + atom (j,p.2) + atom (j,shift p.2 i)

theorem plaquetteBoundary_recode (p : Plaquette L) :
    bondChain L (plaquetteBoundary p) = d 3 (atom (plaquetteWord p)) := by
  rw [plaquetteWord_boundary]
  simp only [plaquetteBoundary,bondChain,map_add,recode_atom]

theorem plaquetteBoundary_mem (p : Plaquette L) : plaquetteBoundary p ∈ syndromeSpace L :=
  (mem_syndromeSpace_iff_fillable _).mpr ⟨atom (plaquetteWord p),
    by simpa only [plaquetteWord_degree] using grade_atom (plaquetteWord p), (plaquetteBoundary_recode p).symm⟩

/-- Toggle the boundary of the given native plaquette. -/
def jump (s : Syndrome L) (p : Plaquette L) : Syndrome L :=
  s + ⟨plaquetteBoundary p,plaquetteBoundary_mem p⟩

theorem jump_involutive (s : Syndrome L) (p : Plaquette L) : jump (jump s p) p = s := by
  apply Subtype.ext
  change s.val + plaquetteBoundary p + plaquetteBoundary p = s.val
  rw [add_assoc,ZModModule.add_self,add_zero]

abbrev Filling (s : Syndrome L) := {c : TwoChain L // d 3 c.val = bondChain L s.val}
abbrev FillingSection (L : ℕ) [NeZero L] := ∀ s : Syndrome L, Filling s

/-- A concrete filling section from the periodic contracting homotopy. -/
def homotopyFilling (L : ℕ) [NeZero L] : FillingSection L := fun s => by
  have closed : d 3 (bondChain L s.val) = 0 :=
    (bondChain_even_iff s.val).mpr s.property.1
  have wind : torusP 3 (bondChain L s.val) = 0 :=
    (winding_zero_iff_projection_zero (bondChain_grade s.val)).mp s.property.2
  exact ⟨⟨torusH 3 (bondChain L s.val),torusH_grade (bondChain_grade s.val)⟩,
    by simpa only [closed,wind,map_zero,add_zero] using torus_homotopy 3 (bondChain L s.val)⟩

def twoCycles (L : ℕ) [NeZero L] : Submodule Bit (Chain (Word L 3)) :=
  grade 2 ⊓ LinearMap.ker (d 3)

instance : AddCommGroup (twoCycles L) := (twoCycles L).addCommGroup

def twoBoundaries (L : ℕ) [NeZero L] : Submodule Bit (twoCycles L) :=
  (LinearMap.range ((d 3).domRestrict (grade 3))).comap (twoCycles L).subtype

abbrev SecondHomology (L : ℕ) [NeZero L] := ((twoCycles L : Type) ⧸ twoBoundaries L)

def cycleCoordinates (L : ℕ) [NeZero L] : twoCycles L →ₗ[Bit] Bits Axis :=
  (sheetCoordinates L).comp (twoCycles L).subtype

theorem cycleCoordinates_ker : (cycleCoordinates L).ker = twoBoundaries L := by
  ext c
  change sheetCoordinates L c.val = 0 ↔
    ∃ g : grade (L:=L) (n:=3) 3, d 3 g.val = c.val
  rw [sheetCoordinates_zero_iff_projection_zero c.property.1]
  constructor
  · intro hn
    refine ⟨⟨torusH 3 c.val,torusH_grade c.property.1⟩,?_⟩
    have closed : d 3 c.val = 0 := c.property.2
    simpa only [closed,hn,map_zero,add_zero] using torus_homotopy 3 c.val
  · rintro ⟨g,hg⟩
    rw [← hg,torusP_boundary_zero]

theorem cycleCoordinates_surjective : Function.Surjective (cycleCoordinates L) := by
  intro a
  let sheet (i : Axis) : twoCycles L := ⟨sheetCycle L i,sheetCycle_grade i,sheetCycle_closed i⟩
  refine ⟨∑ i, a i • sheet i,?_⟩
  rw [map_sum]
  have read (i : Axis) : cycleCoordinates L (sheet i) = Pi.single i 1 := sheetCycle_coordinates i
  simp only [map_smul,read]
  funext j
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply,smul_eq_mul,Pi.single_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ ne
    simp [Ne.symm ne]
  · simp

/-- The actual plane-cycle quotient has one independent binary coordinate
for each of the three coordinate planes. -/
def homologyCoordinates (L : ℕ) [NeZero L] : SecondHomology L ≃ₗ[Bit] Bits Axis := by
  unfold SecondHomology
  rw [← cycleCoordinates_ker]
  exact (cycleCoordinates L).quotKerEquivOfSurjective cycleCoordinates_surjective

theorem secondHomology_card : Nat.card (SecondHomology L) = 8 := by
  rw [Nat.card_congr (homologyCoordinates L).toEquiv,Nat.card_eq_fintype_card,
    Fintype.card_fun,Fintype.card_fin,ZMod.card]
  decide

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreeSyndrome

-- P1 SOURCE PaperA.RelayChamberThreeSyndromeBits block
/-
module

public import PaperA.RelayChamberThreeGlobalSlot

/-! The bit-vector description of the same native syndromes used by
the three-dimensional plaquette dynamics and joint law. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.Ising PaperA.Relay.Current

variable {L : ℕ} [NeZero L]

def chainFromBits (L : ℕ) [NeZero L] : Bits (Bond L) →ₗ[Bit] Chain (Bond L) where
  toFun s := bondMask (edgeSupport s)
  map_add' a b := by
    ext e
    simp only [bondMask_apply,edgeBits_edgeSupport,Finsupp.add_apply,Pi.add_apply]
  map_smul' c a := by
    ext e
    simp only [bondMask_apply,edgeBits_edgeSupport,Finsupp.smul_apply,Pi.smul_apply,RingHom.id_apply]

theorem chainFromBits_value (s : Bits (Bond L)) (e : Bond L) : chainFromBits L s e = s e := by
  change bondMask (edgeSupport s) e = s e
  rw [bondMask_apply,edgeBits_edgeSupport]

theorem chainFromBits_injective : Function.Injective (chainFromBits L) := by
  intro s t eq
  funext e
  simpa only [chainFromBits_value] using congrArg (fun c : Chain (Bond L) => c e) eq

theorem chainFromBits_of_chain (c : Chain (Bond L)) : chainFromBits L (fun e => c e) = c := by
  ext e
  exact chainFromBits_value _ e

theorem chainFromBits_support (s : Bits (Bond L)) : (chainFromBits L s).support = edgeSupport s :=
  bondMask_support _

def windingBits (L : ℕ) [NeZero L] : Bits (Bond L) →ₗ[Bit] Bits Axis :=
  (winding L).comp ((bondChain L).comp (chainFromBits L))

theorem windingBits_sum (s : Bits (Bond L)) (i : Axis) :
    windingBits L s i = ∑ b : Bond L, s b * (if b.1=i ∧ (b.2 b.1).val+1=L then 1 else 0) := by
  change winding L (bondChain L (chainFromBits L s)) i = _
  rw [winding_bondChain_apply]
  simp only [chainFromBits_value]

def PhysicalBits3 (L : ℕ) [NeZero L] :=
  {s : Bits (Bond L) // even (graph L) s ∧ windingBits L s=0}

theorem mem_syndromeSpace_bits (s : Bits (Bond L)) :
    chainFromBits L s ∈ syndromeSpace L ↔ even (graph L) s ∧ windingBits L s=0 := by
  have eq : (incidenceBoundary L) (chainFromBits L s) = (incident (graph L)).mulVecLin s := by
    funext x
    rw [incidenceBoundary_apply]
    have same : (fun e => chainFromBits L s e) = s := funext (chainFromBits_value s)
    rw [same]
  change ((incidenceBoundary L) (chainFromBits L s) = 0 ∧ windingBits L s=0) ↔ _
  change (incidenceBoundary L) (chainFromBits L s) = 0 ∧ windingBits L s=0 ↔
    (incident (graph L)).mulVecLin s=0 ∧ windingBits L s=0
  constructor
  · intro h
    refine ⟨?_,h.2⟩
    rw [← eq,h.1]
    rfl
  · intro h
    refine ⟨?_,h.2⟩
    ext x
    exact (congrFun eq x).trans (congrFun h.1 x)

def syndromeBits (s : Syndrome L) : Bits (Bond L) := fun e => s.val e

theorem syndromeBits_injective : Function.Injective (syndromeBits (L:=L)) := by
  intro s t h
  exact Subtype.ext (Finsupp.ext (congrFun h))

theorem syndromeBits_physical (s : Syndrome L) :
    even (graph L) (syndromeBits s) ∧ windingBits L (syndromeBits s)=0 := by
  apply (mem_syndromeSpace_bits _).mp
  change chainFromBits L (fun e => s.val e) ∈ syndromeSpace L
  rw [chainFromBits_of_chain]
  exact s.property

theorem syndromeSupport_eq_bits (s : Syndrome L) : syndromeSupport s = edgeSupport (syndromeBits s) := by
  change s.val.support = edgeSupport (fun e => s.val e)
  rw [← chainFromBits_support,chainFromBits_of_chain]

def syndromeOfBits (s : Bits (Bond L)) (closed : even (graph L) s) (wind : windingBits L s=0) :
    Syndrome L := ⟨chainFromBits L s,(mem_syndromeSpace_bits s).mpr ⟨closed,wind⟩⟩

theorem syndromeBits_ofBits (s : Bits (Bond L)) (closed : even (graph L) s) (wind : windingBits L s=0) :
    syndromeBits (syndromeOfBits s closed wind) = s :=
  funext (chainFromBits_value s)

def syndromePhysicalBitsEquiv (L : ℕ) [NeZero L] : Syndrome L ≃ PhysicalBits3 L where
  toFun s := ⟨syndromeBits s,syndromeBits_physical s⟩
  invFun s := syndromeOfBits s.val s.property.1 s.property.2
  left_inv _ := syndromeBits_injective (syndromeBits_ofBits _ _ _)
  right_inv _ := Subtype.ext (syndromeBits_ofBits _ _ _)

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreeSyndromeBits

-- P1 SOURCE PaperA.RelayChamberThreeTemperature block
/-
module

public import PaperA.RelayChamberThreeGeometry
public import PaperA.RelayChamberCorrelationRows

/-! The three-dimensional finite-box temperature transfer in Appendix O.1.
Only the central row estimates and the central event lower bound
enter as hypotheses. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.Ising PaperA.Ising.Xi

abbrev BoxVertex (R : ℕ) := Axis → Fin (2*R+1)
abbrev BoxBond (R : ℕ) := {b : Axis × BoxVertex R // (b.2 b.1).val < 2*R}

instance (R : ℕ) : Fintype (BoxBond R) := Fintype.ofFinite _

def boxGraph (R : ℕ) : Graph (BoxVertex R) (BoxBond R) where
  src b := b.val.2
  dst b := Function.update b.val.2 b.val.1 ⟨(b.val.2 b.val.1).val+1,by have := b.property; omega⟩

theorem boxBond_card_le (R : ℕ) : Fintype.card (BoxBond R) ≤ 3*(2*R+1)^3 := by
  have cap := Fintype.card_le_of_injective (fun b : BoxBond R => b.val) Subtype.val_injective
  simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] using cap

theorem boxVertex_degree_le (R : ℕ) (s : BoxVertex R) : chamberIncidentDegree (boxGraph R) s ≤ 6 := by
  let G := boxGraph R
  let outgoing (e : {e : BoxBond R // G.src e = s}) := e.val.val.1
  let incoming (e : {e : BoxBond R // G.dst e = s}) := e.val.val.1
  have outInj : Function.Injective outgoing := by
    intro e f eq
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext eq (e.property.trans f.property.symm)
  have inInj : Function.Injective incoming := by
    intro e f eq
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext eq ?_
    have axis : e.val.val.1 = f.val.val.1 := eq
    funext j
    have read := congrFun (e.property.trans f.property.symm) j
    change Function.update e.val.val.2 e.val.val.1 _ j = Function.update f.val.val.2 f.val.val.1 _ j at read
    by_cases active : j = e.val.val.1
    · have other : j = f.val.val.1 := active.trans axis
      have left (x : Fin (2*R+1)) : Function.update e.val.val.2 e.val.val.1 x j = x := by
        rw [active,Function.update_self]
      have right (x : Fin (2*R+1)) : Function.update f.val.val.2 f.val.val.1 x j = x := by
        rw [other,Function.update_self]
      rw [left,right] at read
      have vals := congrArg Fin.val read
      have anchor : e.val.val.2 e.val.val.1 = f.val.val.2 f.val.val.1 :=
        Fin.ext (Nat.add_right_cancel vals)
      exact (congrArg e.val.val.2 active).trans (anchor.trans (congrArg f.val.val.2 other).symm)
    · have off : j ≠ f.val.val.1 := fun same => active (same.trans axis.symm)
      rwa [Function.update_of_ne active,Function.update_of_ne off] at read
  have tail := Nat.card_le_card_of_injective outgoing outInj
  have head := Nat.card_le_card_of_injective incoming inInj
  rw [Nat.card_eq_fintype_card (α := Axis)] at tail head
  change _ ≤ 3 at tail head
  let _ : DecidableEq (BoxVertex R) := fun _ _ => Classical.propDecidable _
  unfold chamberIncidentDegree
  rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card]
  change Nat.card {e : BoxBond R // G.src e = s} + Nat.card {e : BoxBond R // G.dst e = s} ≤ 6
  omega

/-- The uniform three-dimensional (R^4) open-edge variance bound in
the short reflected interval. -/
theorem boxNaturalVariance_window_of_centerRows (R : ℕ) (hR : 0 < R)
    {h δ A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (narrow : 48*δ*A*(R : ℝ)^2 ≤ 1)
    (rows : ∀ s : BoxVertex R, ∑ z : BoxVertex R, graphNaturalCorrelation (boxGraph R) h s z ≤ A*(R : ℝ)^2)
    (squares : ∀ s : BoxVertex R, ∑ z : BoxVertex R, graphNaturalCorrelation (boxGraph R) h s z ^ 2 ≤ B*(R : ℝ)) :
    ∀ t ∈ Set.Icc (h-δ) (h+δ),
      naturalOpenEdgeVariance (boxGraph R) t ≤ (81*(1+12*B)/4)*(R : ℝ)^4 := by
  have rone : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have rpos : (0 : ℝ) < R := by linarith only [rone]
  have p := graphNaturalCorrelation_squaredRows_of_center (boxGraph R) (δ := δ) (D := 6)
    (by norm_num) (mul_pos hA (pow_pos rpos 2)) (mul_nonneg hB rpos.le)
    (fun s => by exact_mod_cast boxVertex_degree_le R s)
    (by nlinarith only [narrow]) rows squares
  intro t ht
  have estimate := naturalOpenEdgeVariance_le_of_squared_rows (boxGraph R) t 6 (2*(B*(R : ℝ))) (by norm_num)
    (fun s => by exact_mod_cast boxVertex_degree_le R s) (p t ht)
  have size : (Fintype.card (BoxBond R) : ℝ) ≤ 81*(R : ℝ)^3 := by
    calc
      _ ≤ 3*(2*(R : ℝ)+1)^3 := by exact_mod_cast boxBond_card_le R
      _ ≤ 3*(3*(R : ℝ))^3 := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith only [rone]) 3) (by norm_num)
      _ = _ := by ring
  calc
    _ ≤ (Fintype.card (BoxBond R) : ℝ)*(1+6*(2*(B*(R : ℝ))))/4 := estimate
    _ ≤ (81*(R : ℝ)^3)*(1+6*(2*(B*(R : ℝ))))/4 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right size (by positivity)) (by norm_num)
    _ ≤ _ := by
      have gain := mul_le_mul_of_nonneg_left rone (show 0 ≤ 81*(R : ℝ)^3 by positivity)
      nlinarith only [gain]

/-- At separation (a R^2 le c), every central event lower bound
transfers with a loss independent of the radius in dimension three. -/
theorem boxEvent_cold_transfer_of_centerRows (R : ℕ) (hR : 0 < R)
    {h a A B c q : ℝ} (ha : 0 ≤ a) (hA : 0 < A) (hB : 0 ≤ B)
    (small : 48*A*c ≤ 1) (window : a*(R : ℝ)^2 ≤ c)
    (rows : ∀ s : BoxVertex R, ∑ z : BoxVertex R, graphNaturalCorrelation (boxGraph R) h s z ≤ A*(R : ℝ)^2)
    (squares : ∀ s : BoxVertex R, ∑ z : BoxVertex R, graphNaturalCorrelation (boxGraph R) h s z ^ 2 ≤ B*(R : ℝ))
    (D : Finset (BoxBond R) → Prop) (qnonneg : 0 ≤ q)
    (center : q ≤ graphEvent (boxGraph R) (fun _ => naturalBondParameter h) D) :
    q^2*Real.exp (-((81*(1+12*B)/4)*c^2)) ≤
      graphEvent (boxGraph R) (fun _ => naturalBondParameter (h-a)) D := by
  let C := 81*(1+12*B)/4
  have nonnegC : 0 ≤ C := by unfold C; positivity
  have narrow : 48*a*A*(R : ℝ)^2 ≤ 1 := by
    have cap := mul_le_mul_of_nonneg_left window (show 0 ≤ 48*A by positivity)
    linarith only [cap,small]
  have variance := boxNaturalVariance_window_of_centerRows R hR hA hB narrow rows squares
  have transfer := graphEvent_natural_transfer_of_variance (boxGraph R) h a (C*(R : ℝ)^4) q ha D qnonneg center variance
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg q)).trans transfer
  apply neg_le_neg
  have square := pow_le_pow_left₀ (mul_nonneg ha (sq_nonneg (R : ℝ))) window 2
  calc
    C*(R : ℝ)^4*a^2 = C*(a*(R : ℝ)^2)^2 := by ring
    _ ≤ C*c^2 := mul_le_mul_of_nonneg_left square nonnegC

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreeTemperature

-- P1 SOURCE PaperA.RelayChamberThreeTranslatedDraw block
/-
module

public import PaperA.RelayChamberThreeTranslation
public import PaperA.RelayChamberThreeWitnessKeyLaw

/-! Move the actual adjacent-pair input law and its labelled endpoint
to any location of the native periodic torus. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.Ising PaperA.Relay.Tube

variable {L R : ℕ} [NeZero L] {d : Axis}

def translateSample3 (δ : Vertex L) : Equiv.Perm (Syndrome L × Finset (Bond L)) :=
  (translateSyndromeEquiv3 δ).prodCongr (Equiv.finsetCongr (translateBondEquiv3 δ))

theorem translateSample3_joint (δ : Vertex L) (x : ℝ) (p : Syndrome L × Finset (Bond L)) :
    syndromeJoint x (translateSample3 δ p).1 (translateSample3 δ p).2=syndromeJoint x p.1 p.2 :=
  syndromeJoint_translate δ x p.1 p.2

namespace AdjacentBridge3

variable (A : AdjacentBridge3 L R d)

def shiftedDraw (δ : Vertex L) (w : ℝ) (p : Syndrome L × Finset (Bond L)) : ℝ :=
  let q := (translateSample3 δ).symm p
  A.draw w q.1 q.2

def shiftedOutputDraw (δ : Vertex L) (w : ℝ) (p : Syndrome L × Finset (Bond L)) : ℝ :=
  A.outputDraw w ((translateSample3 δ).symm p)

def shiftedWord (δ : Vertex L) (ω : Finset (Bond L)) : List (Plaquette L) :=
  (A.word ((Equiv.finsetCongr (translateBondEquiv3 δ)).symm ω)).map (translateBond3 δ)

def shiftedLabel (δ : Vertex L) (s : Syndrome L) : A.Label :=
  A.pair.key A.count ((translateSyndromeEquiv3 δ).symm s)

def shiftedSupports (δ : Vertex L) : Finset (Finset (Bond L)) :=
  A.supports.map (Equiv.finsetCongr (translateBondEquiv3 δ)).toEmbedding

theorem mem_shiftedSupports (δ : Vertex L) (ω : Finset (Bond L)) :
    ω ∈ A.shiftedSupports δ ↔ (Equiv.finsetCongr (translateBondEquiv3 δ)).symm ω ∈ A.supports := by
  let e := Equiv.finsetCongr (translateBondEquiv3 δ)
  constructor
  · intro hm
    obtain ⟨η,hη,eq⟩ := Finset.mem_map.mp hm
    change e η=ω at eq
    rw [← eq,Equiv.symm_apply_apply]
    exact hη
  · intro hm
    exact Finset.mem_map.mpr ⟨e.symm ω,hm,e.apply_symm_apply ω⟩

theorem shiftedDraw_sum (δ : Vertex L) {w pStar : ℝ} (hw : 0 < w) (positive : 0 < pStar)
    (free : pStar ≤ graphEvent (pinchedGraph3 (L:=L) d A.port) (parameter (fun _ => w))
      (pinchedWitness3 d A.port)) :
    (∑ p : Syndrome L × Finset (Bond L), A.shiftedDraw δ w p)=1 := by
  unfold shiftedDraw
  rw [Equiv.sum_comp (translateSample3 δ).symm (fun p => A.draw w p.1 p.2)]
  exact A.draw_sum hw positive free

theorem shiftedDraw_density (δ : Vertex L) {w pStar : ℝ} (hw : 0 < w) (positive : 0 < pStar)
    (free : pStar ≤ graphEvent (pinchedGraph3 (L:=L) d A.port) (parameter (fun _ => w))
      (pinchedWitness3 d A.port)) (p : Syndrome L × Finset (Bond L)) :
    0 ≤ A.shiftedDraw δ w p ∧ A.shiftedDraw δ w p ≤
      (2/pStar)^2*syndromeJoint (Real.exp (-w)) p.1 p.2 := by
  let q := (translateSample3 δ).symm p
  have move := translateSample3_joint δ (Real.exp (-w)) q
  change syndromeJoint (Real.exp (-w)) (translateSample3 δ ((translateSample3 δ).symm p)).1
    (translateSample3 δ ((translateSample3 δ).symm p)).2=syndromeJoint (Real.exp (-w)) q.1 q.2 at move
  rw [Equiv.apply_symm_apply] at move
  rw [move]
  exact A.pair.draw_density A.count hw positive free free q.1 q.2

theorem shiftedOutputDraw_density (δ : Vertex L) {w pStar : ℝ} (hw : 0 < w) (positive : 0 < pStar)
    (free : pStar ≤ graphEvent (pinchedGraph3 (L:=L) d A.port) (parameter (fun _ => w))
      (pinchedWitness3 d A.port)) (p : Syndrome L × Finset (Bond L)) :
    0 ≤ A.shiftedOutputDraw δ w p ∧ A.shiftedOutputDraw δ w p ≤
      (2/pStar)^2*syndromeJoint (Real.exp (-w)) p.1 p.2 := by
  let q := (translateSample3 δ).symm p
  have move := translateSample3_joint δ (Real.exp (-w)) q
  change syndromeJoint (Real.exp (-w)) (translateSample3 δ ((translateSample3 δ).symm p)).1
    (translateSample3 δ ((translateSample3 δ).symm p)).2=syndromeJoint (Real.exp (-w)) q.1 q.2 at move
  rw [Equiv.apply_symm_apply] at move
  rw [move]
  exact A.outputDraw_density hw positive free q

theorem shiftedWord_endpoint (δ : Vertex L) (s : Syndrome L) (ω : Finset (Bond L)) :
    (translateSyndromeEquiv3 δ).symm (runPlaquettes s (A.shiftedWord δ ω)) =
      runPlaquettes ((translateSyndromeEquiv3 δ).symm s)
        (A.word ((Equiv.finsetCongr (translateBondEquiv3 δ)).symm ω)) := by
  let e := translateSyndromeEquiv3 δ
  let word := A.word ((Equiv.finsetCongr (translateBondEquiv3 δ)).symm ω)
  apply e.injective
  change e (e.symm (runPlaquettes s (word.map (translateBond3 δ))))=e (runPlaquettes (e.symm s) word)
  rw [Equiv.apply_symm_apply]
  have rewrite : e (runPlaquettes (e.symm s) word) =
      runPlaquettes (e (e.symm s)) (word.map (translateBond3 δ)) :=
    translateSyndrome3_scan δ (e.symm s) word
  rw [rewrite,Equiv.apply_symm_apply]

theorem shifted_endpoint_key (δ : Vertex L) (s : Syndrome L) (ω : Finset (Bond L))
    (h : ω ∈ A.shiftedSupports δ) :
    A.shiftedLabel δ (runPlaquettes s (A.shiftedWord δ ω))=A.flipLabel (A.shiftedLabel δ s) := by
  unfold shiftedLabel
  rw [A.shiftedWord_endpoint]
  exact A.endpoint_key _ _ ((A.mem_shiftedSupports δ ω).mp h)

end AdjacentBridge3

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreeTranslatedDraw

-- P1 SOURCE PaperA.RelayChamberThreeTranslatedEnergy block
/-
module

public import PaperA.RelayChamberThreeTranslatedDraw

/-! Transport the marginal bound at every native plaquette slot by a
torus translation. The signed energy uses the rates and filling section
at the translated states, including moves across the periodic seam. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.Ising PaperA.Relay.Tube PaperA.Relay

variable {L R : ℕ} [NeZero L] {d : Axis}

theorem syndromeMass_translate (δ : Vertex L) (w : ℝ) (s : Syndrome L) :
    syndromeMass w (translateSyndrome3 δ s)=syndromeMass w s := by
  rw [syndromeMass_weight,syndromeMass_weight]
  change (Real.exp (-w))^(syndromeSupport (translateSyndrome3 δ s)).card/_ =
    (Real.exp (-w))^(syndromeSupport s).card/_
  rw [translateSyndrome3_support,Finset.card_map]

namespace AdjacentBridge3

variable (A : AdjacentBridge3 L R d)

theorem shiftedWord_map (δ : Vertex L) (ω : Finset (Bond L)) :
    A.shiftedWord δ (ω.map (translateBond3 δ)) = (A.word ω).map (translateBond3 δ) := by
  unfold shiftedWord
  exact congrArg (fun u => (A.word u).map (translateBond3 δ))
    ((Equiv.finsetCongr (translateBondEquiv3 δ)).symm_apply_apply ω)

theorem shiftedWord_length (δ : Vertex L) (ω : Finset (Bond L)) :
    (A.shiftedWord δ ω).length ≤ 135*L^8 := by
  rw [shiftedWord,List.length_map]
  exact globalBridgeWord3_length A.room (fun i _ => A.cylinder_width i) A.supports A.bridge _

theorem draw_prefix_marginal {w pStar : ℝ} (hw : 0 < w) (positive : 0 < pStar)
    (free : pStar ≤ graphEvent (pinchedGraph3 (L:=L) d A.port) (parameter (fun _ => w))
      (pinchedWitness3 d A.port)) (t : ℕ) (s : Syndrome L) :
    let H : ℝ := (2/pStar)^2
    let cost := (bridgeRecordBound3 L R : ℝ)*(H/(Real.exp (-w))^(45*bridgeContainerBound R))
    (∑ p : Syndrome L × Finset (Bond L),
      if runPlaquettes p.1 ((A.word p.2).take t)=s then A.draw w p.1 p.2 else 0) ≤
      cost * syndromeMass w s := by
  intro H cost
  have bound := cylinderBridgeSyndrome_slot_marginal hw.le A.supports A.bridge A.inputs
    (fun _ => A.inputs_valid) (fun p => A.draw w p.1 p.2) H (sq_nonneg _)
    (fun p _ => (A.pair.draw_density A.count hw positive free free p.1 p.2).2) t s
  rw [← Finset.sum_subset (Finset.subset_univ A.inputs)]
  · refine le_trans (le_of_eq ?_) bound
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    change (if runPlaquettes p.1 ((A.word p.2).take t)=s then A.draw w p.1 p.2 else 0) =
      (if bridgeSyndromeToggle (plaquetteMask3 ((A.word p.2).take t)) p.1=s then A.draw w p.1 p.2 else 0)
    rw [bridgeSyndromeToggle_native]
  · intro p _ h
    rw [A.draw_zero_off_inputs hw positive free h]
    simp

theorem shiftedDraw_prefix_marginal (δ : Vertex L) {w pStar : ℝ} (hw : 0 < w) (positive : 0 < pStar)
    (free : pStar ≤ graphEvent (pinchedGraph3 (L:=L) d A.port) (parameter (fun _ => w))
      (pinchedWitness3 d A.port)) (t : ℕ) (s : Syndrome L) :
    let H : ℝ := (2/pStar)^2
    let cost := (bridgeRecordBound3 L R : ℝ)*(H/(Real.exp (-w))^(45*bridgeContainerBound R))
    (∑ p : Syndrome L × Finset (Bond L),
      if runPlaquettes p.1 ((A.shiftedWord δ p.2).take t)=s then A.shiftedDraw δ w p else 0) ≤
      cost * syndromeMass w s := by
  intro H cost
  let e := translateSample3 δ
  let e₁ := translateSyndromeEquiv3 δ
  let target := e₁.symm s
  let test (p : Syndrome L × Finset (Bond L)) :=
    if runPlaquettes p.1 ((A.shiftedWord δ p.2).take t)=s then A.shiftedDraw δ w p else 0
  have sameMass : syndromeMass w target=syndromeMass w s := by
    have read := syndromeMass_translate δ w target
    change syndromeMass w (e₁ (e₁.symm s))=syndromeMass w target at read
    rwa [Equiv.apply_symm_apply,eq_comm] at read
  change (∑ p, test p) ≤ _
  rw [← Equiv.sum_comp e test,← sameMass]
  refine le_trans ?_ (A.draw_prefix_marginal hw positive free t target)
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro p _
  have reindex : A.shiftedDraw δ w (e p)=A.draw w p.1 p.2 := by
    unfold shiftedDraw
    rw [e.symm_apply_apply]
  have atSlot : runPlaquettes (e p).1 ((A.shiftedWord δ (e p).2).take t) =
      e₁ (runPlaquettes p.1 ((A.word p.2).take t)) := by
    change runPlaquettes (translateSyndrome3 δ p.1)
      ((A.shiftedWord δ (p.2.map (translateBond3 δ))).take t)=_
    rw [A.shiftedWord_map,← List.map_take]
    exact (translateSyndrome3_scan δ p.1 ((A.word p.2).take t)).symm
  have hit : e₁ (runPlaquettes p.1 ((A.word p.2).take t))=s ↔
      runPlaquettes p.1 ((A.word p.2).take t)=target := by
    constructor
    · intro h
      exact e₁.injective (h.trans (e₁.apply_symm_apply s).symm)
    · intro h
      exact (congrArg e₁ h).trans (e₁.apply_symm_apply s)
  unfold test
  rw [atSlot]
  by_cases yes : runPlaquettes p.1 ((A.word p.2).take t)=target
  · rw [ite_eq_left (hit.mpr yes),ite_eq_left yes,reindex]
  · have no : ¬e₁ (runPlaquettes p.1 ((A.word p.2).take t))=s := fun h => yes (hit.mp h)
    rw [ite_eq_right no,ite_eq_right yes]

theorem shifted_draw_energy (δ : Vertex L) {w g pStar : ℝ} (hw : 0 < w) (hg : 0 < g) (positive : 0 < pStar)
    (free : pStar ≤ graphEvent (pinchedGraph3 (L:=L) d A.port) (parameter (fun _ => w))
      (pinchedWitness3 d A.port))
    (base : FillingSection L) (χ : SecondHomology L →ₗ[Bit] Bit)
    (rate : Syndrome L → Plaquette L → ℝ) (floor : ∀ s a, g ≤ rate s a)
    (balance : ∀ s a, syndromeMass w (jump s a)*rate (jump s a) a = syndromeMass w s*rate s a)
    (f : Syndrome L → ℝ) :
    let M := signedSystem base χ w rate (fun s a => hg.le.trans (floor s a)) balance
    let N : ℕ := 135*L^8
    let H : ℝ := (2/pStar)^2
    let cost := (bridgeRecordBound3 L R : ℝ)*(H/(Real.exp (-w))^(45*bridgeContainerBound R))
    (∑ p : Syndrome L × Finset (Bond L),
      A.shiftedDraw δ w p *
        (f p.1 - scanSign base χ p.1 (A.shiftedWord δ p.2)*f (runPlaquettes p.1 (A.shiftedWord δ p.2)))^2) ≤
      (2*(N:ℝ)^2*cost/g)*M.energy f := by
  intro M N H cost
  let μ (p : Syndrome L × Finset (Bond L)) := A.shiftedDraw δ w p
  let path (p : Syndrome L × Finset (Bond L)) : NativePath M N :=
    nativePlaquettePath base χ w rate (fun s a => hg.le.trans (floor s a)) balance N p.1 (A.shiftedWord δ p.2)
  have nonneg (p) : 0 ≤ μ p := (A.shiftedDraw_density δ hw positive free p).1
  have costNonneg : 0 ≤ cost := mul_nonneg (Nat.cast_nonneg _) (div_nonneg (sq_nonneg _) (pow_nonneg (Real.exp_pos _).le _))
  have slot (t : ℕ) (s : Syndrome L) : timeMarginal μ path t s ≤ cost*M.π s := by
    refine le_trans (le_of_eq ?_) (A.shiftedDraw_prefix_marginal δ hw positive free t s)
    unfold timeMarginal
    apply Finset.sum_congr rfl
    intro p _
    have read : (path p).state t=runPlaquettes p.1 ((A.shiftedWord δ p.2).take t) := rfl
    by_cases h : runPlaquettes p.1 ((A.shiftedWord δ p.2).take t)=s
    · rw [ite_eq_left (read.trans h),ite_eq_left h]
    · have off : ¬(path p).state t=s := fun hs => h (read.symm.trans hs)
      rw [ite_eq_right off,ite_eq_right h]
  have start (p) : (path p).state 0=p.1 := rfl
  have finish (p) : (path p).state N=runPlaquettes p.1 (A.shiftedWord δ p.2) := by
    change runPlaquettes p.1 ((A.shiftedWord δ p.2).take N)=_
    rw [List.take_of_length_le (A.shiftedWord_length δ p.2)]
  have sign (p) : (path p).transportSign N=scanSign base χ p.1 (A.shiftedWord δ p.2) := by
    change (nativePlaquettePath base χ w rate _ balance N p.1 (A.shiftedWord δ p.2)).transportSign N=_
    rw [nativePlaquettePath_sign,List.take_of_length_le (A.shiftedWord_length δ p.2)]
  simpa only [start,finish,sign] using chamberSigned_paths_le_energy μ nonneg path costNonneg hg floor
    (fun t _ s => slot t s) f

end AdjacentBridge3

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreeTranslatedEnergy

-- P1 SOURCE PaperA.RelayChamberThreeTranslatedErrors block
/-
module

public import PaperA.RelayChamberThreeTranslatedGauge

/-! The two endpoint errors use the same physical law after translation,
so the adjacent-pair label comparison applies to arbitrary test functions. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus.AdjacentBridge3

noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.Ising PaperA.Relay.Tube

variable {L R : ℕ} [NeZero L] {d : Axis}
variable (A : AdjacentBridge3 L R d) (δ : Vertex L)

theorem shifted_endpoint_tests_le {w pStar : ℝ} (hw : 0 < w) (positive : 0 < pStar)
    (free : pStar ≤ graphEvent (pinchedGraph3 (L:=L) d A.port) (parameter (fun _ => w))
      (pinchedWitness3 d A.port)) (F : Syndrome L → ℝ) (nonneg : ∀ s, 0 ≤ F s) :
    let H : ℝ := (2/pStar)^2
    let V := ∑ s, syndromeMass w s * F s
    (∑ p : Syndrome L × Finset (Bond L), A.shiftedDraw δ w p*F p.1) ≤ H*V ∧
      (∑ p : Syndrome L × Finset (Bond L),
        A.shiftedDraw δ w p*F (runPlaquettes p.1 (A.shiftedWord δ p.2))) ≤ H*V := by
  intro H V
  let e := translateSample3 δ
  let e₁ := translateSyndromeEquiv3 δ
  have invDraw (p) : A.shiftedDraw δ w (e p)=A.draw w p.1 p.2 := by
    unfold shiftedDraw
    rw [e.symm_apply_apply]
  have translateV : (∑ s : Syndrome L, syndromeMass w s * F (e₁ s))=V := by
    unfold V
    rw [← Equiv.sum_comp e₁ (fun s => syndromeMass w s*F s)]
    apply Finset.sum_congr rfl
    intro s _
    exact congrArg (fun z : ℝ => z*F (e₁ s)) (syndromeMass_translate δ w s).symm
  constructor
  · rw [← Equiv.sum_comp e (fun p => A.shiftedDraw δ w p*F p.1)]
    simp_rw [invDraw]
    rw [← translateV]
    exact A.draw_test_le hw positive free (fun s => F (e₁ s)) (fun _ => nonneg _)
  · rw [← Equiv.sum_comp e (fun p => A.shiftedDraw δ w p*F (runPlaquettes p.1 (A.shiftedWord δ p.2)))]
    have endAt (p) : runPlaquettes (e p).1 (A.shiftedWord δ (e p).2)=e₁ (runPlaquettes p.1 (A.word p.2)) := by
      change runPlaquettes (translateSyndrome3 δ p.1) (A.shiftedWord δ (p.2.map (translateBond3 δ)))=_
      rw [A.shiftedWord_map]
      exact (translateSyndrome3_scan δ p.1 (A.word p.2)).symm
    simp_rw [invDraw,endAt]
    rw [← translateV]
    exact A.output_test_le hw positive free (fun s => F (e₁ s)) (fun _ => nonneg _)

theorem shiftedBridgeDifference_replace_endpoints {w pStar : ℝ} (hw : 0 < w) (positive : 0 < pStar)
    (free : pStar ≤ graphEvent (pinchedGraph3 (L:=L) d A.port) (parameter (fun _ => w))
      (pinchedWitness3 d A.port))
    (base : FillingSection L) (χ : SecondHomology L →ₗ[Bit] Bit) (F f : Syndrome L → ℝ) :
    A.shiftedBridgeDifference δ w base χ F ≤ 3*A.shiftedBridgeDifference δ w base χ f +
      6*(2/pStar)^2*∑ s, syndromeMass w s*(F s-f s)^2 := by
  let T := Syndrome L × Finset (Bond L)
  let H := (2/pStar)^2
  let μ (p : T) := A.shiftedDraw δ w p
  let finish (p : T) := runPlaquettes p.1 (A.shiftedWord δ p.2)
  let sign (p : T) := scanSign base χ p.1 (A.shiftedWord δ p.2)
  let err (s : Syndrome L) := (F s-f s)^2
  let V := ∑ s, syndromeMass w s*err s
  obtain ⟨first,last⟩ := A.shifted_endpoint_tests_le δ hw positive free err (fun _ => sq_nonneg _)
  have step (p : T) :
      (F p.1-sign p*F (finish p))^2 ≤
        3*(err p.1+(f p.1-sign p*f (finish p))^2+err (finish p)) := by
    have unit : (sign p)^2=1 := by
      unfold sign
      rw [scanSign_eq_character]
      exact spinSign_sq_one _
    have reverse : (f (finish p)-F (finish p))^2=err (finish p) := by
      unfold err
      ring
    rw [← reverse]
    exact signed_bridge_mean_square_le _ _ _ _ _ unit
  calc
    _ ≤ ∑ p, μ p*(3*(err p.1+(f p.1-sign p*f (finish p))^2+err (finish p))) :=
      Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (step p) (A.shiftedDraw_density δ hw positive free p).1
    _ = 3*(∑ p, μ p*err p.1)+3*A.shiftedBridgeDifference δ w base χ f+
        3*(∑ p, μ p*err (finish p)) := by
      have term (p : T) :
          μ p*(3*(err p.1+(f p.1-sign p*f (finish p))^2+err (finish p))) =
            3*(μ p*err p.1)+3*(μ p*(f p.1-sign p*f (finish p))^2)+3*(μ p*err (finish p)) := by ring
      simp only [term,Finset.sum_add_distrib,← Finset.mul_sum]
      rfl
    _ ≤ _ := by
      change _ ≤ 3*A.shiftedBridgeDifference δ w base χ f+6*H*V
      change (∑ p, μ p*err p.1) ≤ H*V at first
      change (∑ p, μ p*err (finish p)) ≤ H*V at last
      linarith only [first,last]

theorem shifted_label_energy_with_residual {w g pStar : ℝ} (hw : 0 < w) (hg : 0 < g) (positive : 0 < pStar)
    (free : pStar ≤ graphEvent (pinchedGraph3 (L:=L) d A.port) (parameter (fun _ => w))
      (pinchedWitness3 d A.port))
    (base : FillingSection L) (χ : SecondHomology L →ₗ[Bit] Bit)
    (rate : Syndrome L → Plaquette L → ℝ) (floor : ∀ s a, g ≤ rate s a)
    (balance : ∀ s a, syndromeMass w (jump s a)*rate (jump s a) a = syndromeMass w s*rate s a) :
    let M := signedSystem (A.shiftedAnchoredSection δ base) χ w rate (fun s a => hg.le.trans (floor s a)) balance
    let N : ℕ := 135*L^8
    let H : ℝ := (2/pStar)^2
    let cost := (bridgeRecordBound3 L R : ℝ)*(H/(Real.exp (-w))^(45*bridgeContainerBound R))
    ∃ ε : A.Label → ℝ, ∀ (F : A.Label → ℝ) (f : Syndrome L → ℝ),
      (∑ s : Syndrome L, syndromeMass w s *
        (F (A.shiftedLabel δ s)-ε (A.shiftedLabel δ s)*F (A.flipLabel (A.shiftedLabel δ s)))^2) ≤
        (6*(N:ℝ)^2*cost/g)*M.energy f+6*H*∑ s, syndromeMass w s*(F (A.shiftedLabel δ s)-f s)^2 := by
  intro M N H cost
  let S := A.shiftedAnchoredSection δ base
  obtain ⟨ε,phase⟩ := A.shiftedAnchoredBridge_phase δ base χ
  refine ⟨ε,fun F f => ?_⟩
  rw [← A.shiftedBridgeDifference_eq_labels δ hw positive free S χ F ε phase]
  refine (A.shiftedBridgeDifference_replace_endpoints δ hw positive free S χ
    (fun s => F (A.shiftedLabel δ s)) f).trans ?_
  have drawBound : A.shiftedBridgeDifference δ w S χ f ≤ (2*(N:ℝ)^2*cost/g)*M.energy f :=
    A.shifted_draw_energy δ hw hg positive free S χ rate floor balance f
  have coef : 3*((2*(N:ℝ)^2*cost/g)*M.energy f)=(6*(N:ℝ)^2*cost/g)*M.energy f := by ring
  exact add_le_add ((mul_le_mul_of_nonneg_left drawBound (by norm_num : (0 : ℝ) ≤ 3)).trans_eq coef)
    (le_refl _)

end
end PaperA.Relay.ThreeTorus.AdjacentBridge3

-/
-- P1 END PaperA.RelayChamberThreeTranslatedErrors

-- P1 SOURCE PaperA.RelayChamberThreeTranslatedGauge block
/-
module

public import PaperA.RelayChamberThreeTranslatedEnergy
public import PaperA.RelayChamberThreeWitnessGauge

/-! Local reference fillings and the bridge phase on a translated pair,
including a pair meeting the transverse seam. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.Cubical.Grid Tile PaperA.FK PaperA.Ising PaperA.Relay.Tube

variable {L R : ℕ} [NeZero L] {d : Axis}

def translateArc3 (k : Fin L) (B : Arc L) : Arc L := ⟨B.start+k,B.width,B.width_lt⟩

theorem translateTile3_inside (k : Fin L) (B : Arc L) (tile : Tile L) :
    insideTile (translateArc3 k B) (translateTile3 k tile) ↔ insideTile B tile := by
  have rel (x : Fin L) : (x+k)-(B.start+k)=x-B.start := by abel
  cases tile with
  | vertex x =>
    change ((x+k)-(B.start+k)).val≤B.width ↔ (x-B.start).val≤B.width
    rw [rel]
  | edge x =>
    change ((x+k)-(B.start+k)).val+1≤B.width ↔ (x-B.start).val+1≤B.width
    rw [rel]

theorem translateWord3_in_cylinder (δ : Vertex L) (d : Axis) (B : Axis → Arc L) (c : Word L 3) :
    insideProduct (pairCylinderProduct d (fun i => translateArc3 (δ i) (B i))) (translateWord3 δ c) ↔
      insideProduct (pairCylinderProduct d B) c := by
  have read (i : Axis) (tile : Tile L) :
      insideAxis (pairCylinderProduct d (fun j => translateArc3 (δ j) (B j)) i) (translateTile3 (δ i) tile) ↔
      insideAxis (pairCylinderProduct d B i) tile := by
    by_cases h : i=d
    · simp [pairCylinderProduct,h,insideAxis]
    · simpa only [pairCylinderProduct,ite_eq_right h,insideAxis] using translateTile3_inside (δ i) (B i) tile
  obtain ⟨a,b,c,⟨⟩⟩ := c
  change (insideAxis _ (translateTile3 (δ 0) a) ∧ insideAxis _ (translateTile3 (δ 1) b) ∧
    insideAxis _ (translateTile3 (δ 2) c) ∧ True) ↔
    (insideAxis (pairCylinderProduct d B 0) a ∧ insideAxis (pairCylinderProduct d B 1) b ∧
      insideAxis (pairCylinderProduct d B 2) c ∧ True)
  exact and_congr (read 0 a) (and_congr (read 1 b) (and_congr (read 2 c) Iff.rfl))

theorem translateChain3_in_cylinder (δ : Vertex L) (d : Axis) (B : Axis → Arc L) {c : Chain (Word L 3)}
    {n : ℕ} (confined : c∈productChains (pairCylinderProduct d B) n) :
    recode (translateWord3 δ) c ∈ productChains (pairCylinderProduct d (fun i => translateArc3 (δ i) (B i))) n := by
  intro z hz
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hz)
  exact ⟨(translateWord3_in_cylinder δ d B u).mpr (confined hu).1,
    (translateWord3_degree δ u).trans (confined hu).2⟩

namespace AdjacentBridge3

variable (A : AdjacentBridge3 L R d) (δ : Vertex L)

def shiftedCylinder (i : Axis) : Arc L := translateArc3 (δ i) (A.cylinder i)

def shiftedAnchor (s : Syndrome L) : Syndrome L :=
  translateSyndrome3 δ (A.anchor ((translateSyndromeEquiv3 δ).symm s))

def shiftedCorrection (s : Syndrome L) : Chain (Word L 3) :=
  recode (translateWord3 δ) (A.correction ((translateSyndromeEquiv3 δ).symm s))

theorem shiftedCorrection_spec (s : Syndrome L) :
    A.shiftedCorrection δ s ∈ productChains (pairCylinderProduct d (A.shiftedCylinder δ)) 2 ∧
      Grid.d 3 (A.shiftedCorrection δ s) = bondChain L (s.val+(A.shiftedAnchor δ s).val) := by
  let e := translateSyndromeEquiv3 δ
  let t := e.symm s
  have c := A.correction_spec t
  refine ⟨translateChain3_in_cylinder δ d A.cylinder c.1,?_⟩
  have graded : A.correction t ∈ grade 2 := fun z hz => (c.1 hz).2
  have inv : translateBondChain3 δ t.val=s.val := congrArg Subtype.val (e.apply_symm_apply s)
  change Grid.d 3 (recode (translateWord3 δ) (A.correction t)) =
    bondChain L (s.val+translateBondChain3 δ (A.anchor t).val)
  rw [translated_degree_two_boundary δ graded,c.2,← translated_bondChain,map_add,inv]

def shiftedAnchoredSection (base : FillingSection L) : FillingSection L := fun s => by
  let c := (base (A.shiftedAnchor δ s)).val.val+A.shiftedCorrection δ s
  refine ⟨⟨c,Submodule.add_mem _ (base (A.shiftedAnchor δ s)).val.property
    (fun z hz => ((A.shiftedCorrection_spec δ s).1 hz).2)⟩,?_⟩
  change Grid.d 3 ((base (A.shiftedAnchor δ s)).val.val+A.shiftedCorrection δ s)=bondChain L s.val
  rw [map_add,(base (A.shiftedAnchor δ s)).property,(A.shiftedCorrection_spec δ s).2,← map_add]
  congr 1
  rw [add_left_comm,ZModModule.add_self,add_zero]

theorem shiftedAnchoredSection_local (base : FillingSection L) {s t : Syndrome L}
    (same : A.shiftedLabel δ s=A.shiftedLabel δ t) :
    (A.shiftedAnchoredSection δ base s).val.val+(A.shiftedAnchoredSection δ base t).val.val ∈
      productChains (pairCylinderProduct d (A.shiftedCylinder δ)) 2 := by
  have sameAnchor : A.shiftedAnchor δ s=A.shiftedAnchor δ t :=
    congrArg (translateSyndrome3 δ) (A.anchor_eq_of_key same)
  change ((base (A.shiftedAnchor δ s)).val.val+A.shiftedCorrection δ s)+
    ((base (A.shiftedAnchor δ t)).val.val+A.shiftedCorrection δ t) ∈ _
  rw [sameAnchor]
  have cancel :
      ((base (A.shiftedAnchor δ t)).val.val+A.shiftedCorrection δ s)+
        ((base (A.shiftedAnchor δ t)).val.val+A.shiftedCorrection δ t) =
        A.shiftedCorrection δ s+A.shiftedCorrection δ t := by
    calc
      _ = (A.shiftedCorrection δ s+A.shiftedCorrection δ t)+
          ((base (A.shiftedAnchor δ t)).val.val+(base (A.shiftedAnchor δ t)).val.val) := by abel
      _ = _ := by rw [ZModModule.add_self,add_zero]
  rw [cancel]
  exact Submodule.add_mem _ (A.shiftedCorrection_spec δ s).1 (A.shiftedCorrection_spec δ t).1

theorem shiftedWord_confined (ω : Finset (Bond L)) (h : ω∈A.shiftedSupports δ) :
    ∀ a ∈ A.shiftedWord δ ω, insideProduct (pairCylinderProduct d (A.shiftedCylinder δ)) (plaquetteWord a) := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  rw [← translateWord3_plaquette]
  exact (translateWord3_in_cylinder δ d A.cylinder _).mpr
    (A.word_confined _ ((A.mem_shiftedSupports δ ω).mp h) b hb)

theorem shiftedAnchoredBridgeSign_eq_of_key (base : FillingSection L) (χ : SecondHomology L →ₗ[Bit] Bit)
    {s t : Syndrome L} (same : A.shiftedLabel δ s=A.shiftedLabel δ t)
    {ω η : Finset (Bond L)} (hω : ω∈A.shiftedSupports δ) (hη : η∈A.shiftedSupports δ) :
    scanSign (A.shiftedAnchoredSection δ base) χ s (A.shiftedWord δ ω) =
      scanSign (A.shiftedAnchoredSection δ base) χ t (A.shiftedWord δ η) := by
  let S := A.shiftedAnchoredSection δ base
  let wx := A.shiftedWord δ ω
  let wy := A.shiftedWord δ η
  let left := scanSurface S s wx
  let right := scanSurface S t wy
  let B := A.shiftedCylinder δ
  have endKey : A.shiftedLabel δ (runPlaquettes s wx)=A.shiftedLabel δ (runPlaquettes t wy) := by
    dsimp only [wx,wy]
    rw [A.shifted_endpoint_key δ s ω hω,A.shifted_endpoint_key δ t η hη,same]
  have fromLocal := A.shiftedAnchoredSection_local δ base same
  have toLocal := A.shiftedAnchoredSection_local δ base endKey
  have bridgeLocal := Submodule.add_mem (productChains (pairCylinderProduct d B) 2)
    (plaquetteWordChain_inCylinder d B wx (A.shiftedWord_confined δ ω hω))
    (plaquetteWordChain_inCylinder d B wy (A.shiftedWord_confined δ η hη))
  have inCylinder : (left+right).val ∈ productChains (pairCylinderProduct d B) 2 := by
    have combine :
        (left+right).val = ((S s).val.val+(S t).val.val) +
          (plaquetteWordChain wx+plaquetteWordChain wy) +
          ((S (runPlaquettes s wx)).val.val+(S (runPlaquettes t wy)).val.val) := by
      change ((S s).val.val+plaquetteWordChain wx+(S (runPlaquettes s wx)).val.val)+
        ((S t).val.val+plaquetteWordChain wy+(S (runPlaquettes t wy)).val.val)=_
      abel
    rw [combine]
    exact Submodule.add_mem _ (Submodule.add_mem _ fromLocal bridgeLocal) toLocal
  have sameClass := cylinder_cycleClass_eq_reference _ d (pairCylinderProduct_periodic d B)
    left right inCylinder
  rw [scanSign_eq_character,scanSign_eq_character]
  exact congrArg (fun c => spinSign (χ c)) sameClass

theorem shiftedAnchoredBridge_phase (base : FillingSection L) (χ : SecondHomology L →ₗ[Bit] Bit) :
    ∃ ε : A.Label → ℝ, ∀ s ω, ω∈A.shiftedSupports δ →
      scanSign (A.shiftedAnchoredSection δ base) χ s (A.shiftedWord δ ω)=ε (A.shiftedLabel δ s) := by
  by_cases h : (A.shiftedSupports δ).Nonempty
  · obtain ⟨η,hη⟩ := h
    let label := A.shiftedLabel δ
    let ε (k : A.Label) : ℝ := if hk : k ∈ Set.range label then
      scanSign (A.shiftedAnchoredSection δ base) χ hk.choose (A.shiftedWord δ η) else 1
    refine ⟨ε,fun s ω hω => ?_⟩
    have realized : label s ∈ Set.range label := ⟨s,rfl⟩
    change _ = if hk : label s ∈ Set.range label then
      scanSign (A.shiftedAnchoredSection δ base) χ hk.choose (A.shiftedWord δ η) else 1
    rw [dite_eq_left realized]
    exact A.shiftedAnchoredBridgeSign_eq_of_key δ base χ realized.choose_spec.symm hω hη
  · exact ⟨fun _ => 1, fun _ ω hω => (h ⟨ω,hω⟩).elim⟩

theorem shiftedDraw_label_expectation {w pStar : ℝ} (hw : 0 < w) (positive : 0 < pStar)
    (free : pStar ≤ graphEvent (pinchedGraph3 (L:=L) d A.port) (parameter (fun _ => w))
      (pinchedWitness3 d A.port)) (test : A.Label → ℝ) :
    (∑ p : Syndrome L × Finset (Bond L), A.shiftedDraw δ w p * test (A.shiftedLabel δ p.1)) =
      ∑ s : Syndrome L, syndromeMass w s * test (A.shiftedLabel δ s) := by
  let e := translateSample3 δ
  let e₁ := translateSyndromeEquiv3 δ
  calc
    _ = ∑ p : Syndrome L × Finset (Bond L), A.draw w p.1 p.2 * test (A.pair.key A.count p.1) := by
      rw [← Equiv.sum_comp e (fun p => A.shiftedDraw δ w p*test (A.shiftedLabel δ p.1))]
      apply Finset.sum_congr rfl
      intro p _
      change A.draw w (e.symm (e p)).1 (e.symm (e p)).2 * test (A.pair.key A.count (e₁.symm (e₁ p.1))) = _
      rw [e.symm_apply_apply,e₁.symm_apply_apply]
    _ = ∑ s : Syndrome L, syndromeMass w s * test (A.pair.key A.count s) :=
      A.draw_label_expectation hw positive free test
    _ = _ := by
      rw [← Equiv.sum_comp e₁ (fun s => syndromeMass w s*test (A.shiftedLabel δ s))]
      apply Finset.sum_congr rfl
      intro s _
      change _ = syndromeMass w (e₁ s) * test (A.pair.key A.count (e₁.symm (e₁ s)))
      rw [e₁.symm_apply_apply]
      exact congrArg (fun z : ℝ => z*test (A.pair.key A.count s)) (syndromeMass_translate δ w s).symm

def shiftedBridgeDifference (w : ℝ) (base : FillingSection L) (χ : SecondHomology L →ₗ[Bit] Bit)
    (f : Syndrome L → ℝ) : ℝ :=
  ∑ p : Syndrome L × Finset (Bond L), A.shiftedDraw δ w p *
    (f p.1 - scanSign base χ p.1 (A.shiftedWord δ p.2)*f (runPlaquettes p.1 (A.shiftedWord δ p.2)))^2

theorem shiftedBridgeDifference_eq_labels {w pStar : ℝ} (hw : 0 < w) (positive : 0 < pStar)
    (free : pStar ≤ graphEvent (pinchedGraph3 (L:=L) d A.port) (parameter (fun _ => w))
      (pinchedWitness3 d A.port))
    (base : FillingSection L) (χ : SecondHomology L →ₗ[Bit] Bit) (F ε : A.Label → ℝ)
    (phase : ∀ s ω, ω∈A.shiftedSupports δ →
      scanSign base χ s (A.shiftedWord δ ω)=ε (A.shiftedLabel δ s)) :
    A.shiftedBridgeDifference δ w base χ (fun s => F (A.shiftedLabel δ s)) =
      ∑ s : Syndrome L, syndromeMass w s *
        (F (A.shiftedLabel δ s)-ε (A.shiftedLabel δ s)*F (A.flipLabel (A.shiftedLabel δ s)))^2 := by
  let test (k : A.Label) := (F k-ε k*F (A.flipLabel k))^2
  rw [← A.shiftedDraw_label_expectation δ hw positive free test]
  unfold shiftedBridgeDifference
  apply Finset.sum_congr rfl
  intro p _
  by_cases occupies : p.2∈A.shiftedSupports δ
  · simp only [test,phase _ _ occupies,A.shifted_endpoint_key δ p.1 p.2 occupies]
  · let old := (translateSample3 δ).symm p
    have off : old ∉ A.inputs := fun yes => occupies ((A.mem_shiftedSupports δ p.2).mpr (A.inputs_valid yes))
    have noMass : A.shiftedDraw δ w p=0 := A.draw_zero_off_inputs hw positive free off
    rw [noMass,zero_mul,zero_mul]

theorem shiftedAnchored_label_energy {w g pStar : ℝ} (hw : 0 < w) (hg : 0 < g) (positive : 0 < pStar)
    (free : pStar ≤ graphEvent (pinchedGraph3 (L:=L) d A.port) (parameter (fun _ => w))
      (pinchedWitness3 d A.port))
    (base : FillingSection L) (χ : SecondHomology L →ₗ[Bit] Bit)
    (rate : Syndrome L → Plaquette L → ℝ) (floor : ∀ s a, g ≤ rate s a)
    (balance : ∀ s a, syndromeMass w (jump s a)*rate (jump s a) a = syndromeMass w s*rate s a) :
    let M := signedSystem (A.shiftedAnchoredSection δ base) χ w rate (fun s a => hg.le.trans (floor s a)) balance
    let N : ℕ := 135*L^8
    let H : ℝ := (2/pStar)^2
    let cost := (bridgeRecordBound3 L R : ℝ)*(H/(Real.exp (-w))^(45*bridgeContainerBound R))
    ∃ ε : A.Label → ℝ, ∀ F : A.Label → ℝ,
      (∑ s : Syndrome L, syndromeMass w s *
        (F (A.shiftedLabel δ s)-ε (A.shiftedLabel δ s)*F (A.flipLabel (A.shiftedLabel δ s)))^2) ≤
        (2*(N:ℝ)^2*cost/g)*M.energy (fun s => F (A.shiftedLabel δ s)) := by
  intro M N H cost
  obtain ⟨ε,phase⟩ := A.shiftedAnchoredBridge_phase δ base χ
  refine ⟨ε,fun F => ?_⟩
  rw [← A.shiftedBridgeDifference_eq_labels δ hw positive free (A.shiftedAnchoredSection δ base) χ F ε phase]
  exact A.shifted_draw_energy δ hw hg positive free
    (A.shiftedAnchoredSection δ base) χ rate floor balance (fun s => F (A.shiftedLabel δ s))

end AdjacentBridge3

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreeTranslatedGauge

-- P1 SOURCE PaperA.RelayChamberThreeTranslation block
/-
module

public import PaperA.RelayChamberThreeWitnessBridge

/-! Native translations preserve the physical syndrome space, joint
law and plaquette endpoints. These statements also hold for translations
whose support crosses the coordinate seam. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.Cubical.Grid Tile PaperA.FK PaperA.Relay.Tube

variable {L : ℕ} [NeZero L]

theorem translateVertex3_cancel (δ u : Vertex L) :
    translateVertex3 (-δ) (translateVertex3 δ u)=u := by
  funext i
  change u i+δ i+(-δ i)=u i
  simp [add_assoc]

theorem translateBond3_cancel (δ : Vertex L) (b : Bond L) :
    translateBond3 (-δ) (translateBond3 δ b)=b := by
  refine Prod.ext ?_ ?_
  · rfl
  · exact translateVertex3_cancel δ b.2

def translateBondEquiv3 (δ : Vertex L) : Bond L ≃ Bond L where
  toFun := translateBond3 δ
  invFun := translateBond3 (-δ)
  left_inv := translateBond3_cancel δ
  right_inv b := by simpa only [neg_neg] using translateBond3_cancel (-δ) b

def translateTile3 (k : Fin L) : Tile L → Tile L
  | vertex x => vertex (x+k)
  | edge x => edge (x+k)

def translateWord3 (δ : Vertex L) (w : Word L 3) : Word L 3 :=
  (translateTile3 (δ 0) w.1,translateTile3 (δ 1) w.2.1,translateTile3 (δ 2) w.2.2.1,())

omit [NeZero L] in
theorem translateWord3_degree (δ : Vertex L) (w : Word L 3) :
    degree (translateWord3 δ w)=degree w := by
  obtain ⟨a,b,c,⟨⟩⟩ := w
  cases a <;> cases b <;> cases c <;> rfl

omit [NeZero L] in
theorem translateWord3_bond (δ : Vertex L) (b : Bond L) :
    translateWord3 δ (bondWord b)=bondWord (translateBond3 δ b) := by
  obtain ⟨i,u⟩ := b
  fin_cases i <;> rfl

omit [NeZero L] in
theorem translateWord3_plaquette (δ : Vertex L) (p : Plaquette L) :
    translateWord3 δ (plaquetteWord p)=plaquetteWord (translateBond3 δ p) := by
  obtain ⟨i,u⟩ := p
  fin_cases i <;> rfl

def translateBondChain3 (δ : Vertex L) : Chain (Bond L) →ₗ[Bit] Chain (Bond L) :=
  recode (translateBond3 δ)

theorem translateBondChain3_boundary (δ : Vertex L) (p : Plaquette L) :
    translateBondChain3 δ (plaquetteBoundary p)=plaquetteBoundary (translateBond3 δ p) := by
  obtain ⟨i,u⟩ := p
  change recode (translateBond3 δ) (plaquetteBoundary (i,u))=plaquetteBoundary (i,translateVertex3 δ u)
  simp only [plaquetteBoundary,map_add,recode_atom]
  change atom (firstTangent i,translateVertex3 δ u)+
      atom (firstTangent i,translateVertex3 δ (shift u (secondTangent i)))+
      atom (secondTangent i,translateVertex3 δ u)+
      atom (secondTangent i,translateVertex3 δ (shift u (firstTangent i))) = _
  rw [translateVertex3_shift,translateVertex3_shift]

theorem translated_bondChain (δ : Vertex L) (s : Chain (Bond L)) :
    bondChain L (translateBondChain3 δ s)=recode (translateWord3 δ) (bondChain L s) := by
  apply on_support ((bondChain L).comp (translateBondChain3 δ))
    ((recode (translateWord3 δ)).comp (bondChain L)) s
  intro b _
  simp only [LinearMap.comp_apply,translateBondChain3,bondChain,recode_atom,translateWord3_bond]

theorem translated_degree_two_boundary (δ : Vertex L) {c : Chain (Word L 3)} (graded : c ∈ grade 2) :
    d 3 (recode (translateWord3 δ) c)=recode (translateWord3 δ) (d 3 c) := by
  apply on_support ((d 3).comp (recode (translateWord3 δ))) ((recode (translateWord3 δ)).comp (d 3)) c
  intro w hw
  obtain ⟨p,rfl⟩ := exists_plaquetteWord_of_degree_two (graded hw)
  change d 3 (recode (translateWord3 δ) (atom (plaquetteWord p))) =
    recode (translateWord3 δ) (d 3 (atom (plaquetteWord p)))
  rw [recode_atom,translateWord3_plaquette,← plaquetteBoundary_recode (translateBond3 δ p),
    ← plaquetteBoundary_recode p,← translated_bondChain,translateBondChain3_boundary]

theorem translateBondChain3_physical (δ : Vertex L) (s : Syndrome L) :
    translateBondChain3 δ s.val ∈ syndromeSpace L := by
  obtain ⟨c,graded,boundary⟩ := (mem_syndromeSpace_iff_fillable s.val).mp s.property
  refine (mem_syndromeSpace_iff_fillable _).mpr ⟨recode (translateWord3 δ) c,?_,?_⟩
  · intro w hw
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
    exact (translateWord3_degree δ z).trans (graded hz)
  · rw [translated_degree_two_boundary δ graded,boundary,translated_bondChain]

def translateSyndrome3 (δ : Vertex L) (s : Syndrome L) : Syndrome L :=
  ⟨translateBondChain3 δ s.val,translateBondChain3_physical δ s⟩

theorem translateSyndrome3_cancel (δ : Vertex L) (s : Syndrome L) :
    translateSyndrome3 (-δ) (translateSyndrome3 δ s)=s := by
  apply Subtype.ext
  apply on_support ((translateBondChain3 (-δ)).comp (translateBondChain3 δ)) LinearMap.id s.val
  intro b _
  simp only [LinearMap.comp_apply,LinearMap.id_apply,translateBondChain3,recode_atom,translateBond3_cancel]

def translateSyndromeEquiv3 (δ : Vertex L) : Equiv.Perm (Syndrome L) where
  toFun := translateSyndrome3 δ
  invFun := translateSyndrome3 (-δ)
  left_inv := translateSyndrome3_cancel δ
  right_inv s := by simpa only [neg_neg] using translateSyndrome3_cancel (-δ) s

theorem translateSyndrome3_support (δ : Vertex L) (s : Syndrome L) :
    syndromeSupport (translateSyndrome3 δ s)=(syndromeSupport s).map (translateBond3 δ) := by
  change (s.val.mapDomain (translateBond3 δ)).support=s.val.support.map _
  rw [Finsupp.mapDomain_support_of_injective (translateBond3 δ).injective]
  rw [Finset.map_eq_image]

theorem syndromeJoint_translate (δ : Vertex L) (x : ℝ) (s : Syndrome L) (ω : Finset (Bond L)) :
    syndromeJoint x (translateSyndrome3 δ s) (ω.map (translateBond3 δ))=syndromeJoint x s ω := by
  unfold syndromeJoint affineJoint
  rw [translateSyndrome3_support]
  exact congrArg (fun z : ℝ => z/affinePartition x (syndromeSupport (L:=L)))
    (chamberCoveringWeight_map_equiv (translateBondEquiv3 δ) x (syndromeSupport s) ω)

theorem translateSyndrome3_scan (δ : Vertex L) (s : Syndrome L) (word : List (Plaquette L)) :
    translateSyndrome3 δ (runPlaquettes s word) =
      runPlaquettes (translateSyndrome3 δ s) (word.map (translateBond3 δ)) := by
  have move (t : Syndrome L) (a : Plaquette L) :
      translateSyndrome3 δ (jump t a)=jump (translateSyndrome3 δ t) (translateBond3 δ a) := by
    apply Subtype.ext
    change translateBondChain3 δ (t.val+plaquetteBoundary a) =
      translateBondChain3 δ t.val+plaquetteBoundary (translateBond3 δ a)
    rw [map_add,translateBondChain3_boundary]
  induction word generalizing s with
  | nil => rfl
  | cons p tail ih =>
    change translateSyndrome3 δ (runPlaquettes (jump s p) tail) =
      runPlaquettes (jump (translateSyndrome3 δ s) (translateBond3 δ p)) (tail.map (translateBond3 δ))
    rw [ih,move]

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreeTranslation

-- P1 SOURCE PaperA.RelayChamberThreeTubeDraw block
/-
module

public import PaperA.RelayChamberThreeTubeLaw

/-! Initial law of the native bridge scan: first draw the actual
exterior-and-tag key, then the two independent witness-conditioned
tube factors and the exterior Bernoulli completion. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus.PinchedPair3

noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.Ising PaperA.Relay.Tube PaperA.Relay.Current

variable {L R : ℕ} [NeZero L] {d : Axis}
variable (P : PinchedPair3 L R d) (hn : 0 < pinchedChamberCount L R)

def fiberDraw (x : ℝ) (base : Syndrome L) (p : P.Coordinates hn) : ℝ :=
  P.fiberMass hn x base *
    (chamberConditionalDraw (P.leftTube.rowWeight hn x base) (P.leftTube.rowWitness hn) p.1 *
     chamberConditionalDraw (P.rightTube.rowWeight hn x base) (P.rightTube.rowWitness hn) p.2.1 *
     bernoulliUnionMass x (P.outsideSupport base) p.2.2)

abbrev RealizedKey := Set.range (P.key hn)

instance realizedKeyFintype : Fintype (P.RealizedKey hn) := Fintype.ofFinite _

def realizedKey (s : Syndrome L) : P.RealizedKey hn :=
  ⟨P.key hn s,⟨s,rfl⟩⟩

def keyBase (k : P.RealizedKey hn) : Syndrome L := k.property.choose

theorem keyBase_spec (k : P.RealizedKey hn) : P.key hn (P.keyBase hn k)=k.val :=
  k.property.choose_spec

theorem keyBase_match (k : P.RealizedKey hn) (s : Syndrome L) :
    P.key hn s=P.key hn (P.keyBase hn k) ↔ P.realizedKey hn s=k := by
  rw [P.keyBase_spec hn]
  exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩

def disintegrate : (Syndrome L × Finset (Bond L)) ≃
    Σ k : P.RealizedKey hn, P.Fiber hn (P.keyBase hn k) × Finset (Bond L) where
  toFun p :=
    let k := P.realizedKey hn p.1
    ⟨k,⟨p.1,(P.keyBase_match hn k p.1).mpr rfl⟩,p.2⟩
  invFun p := (p.2.1.val,p.2.2)
  left_inv _ := rfl
  right_inv := by
    rintro ⟨k,⟨⟨s,hs⟩,ω⟩⟩
    have same := (P.keyBase_match hn k s).mp hs
    subst k
    rfl

def draw (x : ℝ) (s : Syndrome L) (ω : Finset (Bond L)) : ℝ :=
  let p := P.disintegrate hn (s,ω)
  P.fiberDraw hn x (P.keyBase hn p.1) (P.jointEquiv hn (P.keyBase hn p.1) p.2)

theorem draw_onFiber (x : ℝ) (k : P.RealizedKey hn)
    (p : P.Fiber hn (P.keyBase hn k) × Finset (Bond L)) :
    P.draw hn x p.1.val p.2 =
      P.fiberDraw hn x (P.keyBase hn k) (P.jointEquiv hn (P.keyBase hn k) p) := by
  let z : Σ j : P.RealizedKey hn, P.Fiber hn (P.keyBase hn j) × Finset (Bond L) := ⟨k,p⟩
  have inv : (P.disintegrate hn).symm z=(p.1.val,p.2) := rfl
  unfold draw
  rw [← inv,Equiv.apply_symm_apply]

abbrev witnessProbability (C : PinchedTubeChart3 L R d) (x : ℝ) (base : Syndrome L) :=
  chamberWitnessProbability (C.rowWeight hn x base) (C.rowWitness hn)

theorem fiberDraw_reweight {x : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1) (base : Syndrome L)
    (s : P.Fiber hn base) (ω : Finset (Bond L))
    (hl : 0 < witnessProbability hn P.leftTube x base) (hr : 0 < witnessProbability hn P.rightTube x base) :
    P.fiberDraw hn x base (P.jointEquiv hn base (s,ω)) =
      syndromeJoint x s.val ω *
        chamberWitnessReweight (pinchedWitness3 d P.leftTube.port (P.leftTube.embed.restrict ω))
          (witnessProbability hn P.leftTube x base) *
        chamberWitnessReweight (pinchedWitness3 d P.rightTube.port (P.rightTube.embed.restrict ω))
          (witnessProbability hn P.rightTube x base) := by
  let p := P.jointEquiv hn base (s,ω)
  have coord := P.jointEquiv_apply hn base s ω
  have symm : (P.jointEquiv hn base).symm p=(s,ω) := (P.jointEquiv hn base).symm_apply_apply _
  have factor := P.syndromeJoint_conditioned_factor hn hx base p
  dsimp only at factor
  rw [symm] at factor
  have raw := (div_eq_iff (P.fiberMass_pos hn hx hx₁ base).ne').mp factor
  change P.fiberDraw hn x base p = _
  unfold fiberDraw
  rw [chamberConditionalDraw_eq_reweight _ _ _ hl,chamberConditionalDraw_eq_reweight _ _ _ hr,raw]
  have left : (P.leftTube.rowWitness hn p.1) =
      pinchedWitness3 d P.leftTube.port (P.leftTube.embed.restrict ω) :=
    congrArg (pinchedWitness3 d P.leftTube.port) (congrArg (fun q : P.Coordinates hn => q.1.2) coord)
  have right : (P.rightTube.rowWitness hn p.2.1) =
      pinchedWitness3 d P.rightTube.port (P.rightTube.embed.restrict ω) :=
    congrArg (pinchedWitness3 d P.rightTube.port) (congrArg (fun q : P.Coordinates hn => q.2.1.2) coord)
  rw [left,right]
  ring

theorem draw_reweight {x : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1) (s : Syndrome L) (ω : Finset (Bond L))
    (hl : 0 < witnessProbability hn P.leftTube x (P.keyBase hn (P.realizedKey hn s)))
    (hr : 0 < witnessProbability hn P.rightTube x (P.keyBase hn (P.realizedKey hn s))) :
    let base := P.keyBase hn (P.realizedKey hn s)
    P.draw hn x s ω = syndromeJoint x s ω *
      chamberWitnessReweight (pinchedWitness3 d P.leftTube.port (P.leftTube.embed.restrict ω))
        (witnessProbability hn P.leftTube x base) *
      chamberWitnessReweight (pinchedWitness3 d P.rightTube.port (P.rightTube.embed.restrict ω))
        (witnessProbability hn P.rightTube x base) := by
  intro base
  let p : P.Fiber hn base := ⟨s,(P.keyBase_match hn (P.realizedKey hn s) s).mpr rfl⟩
  exact P.fiberDraw_reweight hn hx hx₁ base p ω hl hr

theorem fiberDraw_sum {x : ℝ} (hx : 0 < x) (base : Syndrome L)
    (hl : 0 < witnessProbability hn P.leftTube x base) (hr : 0 < witnessProbability hn P.rightTube x base) :
    (∑ p : P.Coordinates hn, P.fiberDraw hn x base p)=P.fiberMass hn x base := by
  unfold fiberDraw
  rw [← Finset.mul_sum,chamberTriple_product_sum,chamberConditionalDraw_sum _ _ hl,
    chamberConditionalDraw_sum _ _ hr,bernoulliUnionMass_sum _ hx]
  simp

theorem draw_preserves_key_mass {x : ℝ} (hx : 0 < x) (k : P.RealizedKey hn)
    (hl : 0 < witnessProbability hn P.leftTube x (P.keyBase hn k))
    (hr : 0 < witnessProbability hn P.rightTube x (P.keyBase hn k)) :
    (∑ p : P.Fiber hn (P.keyBase hn k) × Finset (Bond L), P.draw hn x p.1.val p.2) =
      P.fiberMass hn x (P.keyBase hn k) := by
  simp_rw [P.draw_onFiber hn x k]
  rw [Equiv.sum_comp (P.jointEquiv hn (P.keyBase hn k))]
  exact P.fiberDraw_sum hn hx _ hl hr

theorem draw_sum {x : ℝ} (hx : 0 < x)
    (hl : ∀ k : P.RealizedKey hn, 0 < witnessProbability hn P.leftTube x (P.keyBase hn k))
    (hr : ∀ k : P.RealizedKey hn, 0 < witnessProbability hn P.rightTube x (P.keyBase hn k)) :
    (∑ z : Syndrome L × Finset (Bond L), P.draw hn x z.1 z.2)=1 := by
  let e := P.disintegrate hn
  calc
    _ = ∑ k : P.RealizedKey hn, P.fiberMass hn x (P.keyBase hn k) := by
      rw [← Equiv.sum_comp e.symm,Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro k _
      exact P.draw_preserves_key_mass hn hx k (hl k) (hr k)
    _ = 1 := by
      unfold fiberMass
      let F : (Σ k : P.RealizedKey hn, P.Fiber hn (P.keyBase hn k) × Finset (Bond L)) → ℝ :=
        fun z => syndromeJoint x z.2.1.val z.2.2
      have group := Fintype.sum_sigma F
      dsimp only [F] at group
      rw [← group]
      change (∑ z, (fun q : Syndrome L × Finset (Bond L) => syndromeJoint x q.1 q.2) (e.symm z))=1
      rw [Equiv.sum_comp e.symm (fun q : Syndrome L × Finset (Bond L) => syndromeJoint x q.1 q.2),
        Fintype.sum_prod_type]
      have : Nonempty (Syndrome L) := ⟨0⟩
      exact affineJoint_sum x hx syndromeSupport

theorem draw_density {w pStar : ℝ} (hw : 0 < w) (positive : 0 < pStar)
    (leftFree : pStar ≤ graphEvent P.leftTube.localGraph (parameter (fun _ => w))
      (pinchedWitness3 d P.leftTube.port))
    (rightFree : pStar ≤ graphEvent P.rightTube.localGraph (parameter (fun _ => w))
      (pinchedWitness3 d P.rightTube.port))
    (s : Syndrome L) (ω : Finset (Bond L)) :
    0 ≤ P.draw hn (Real.exp (-w)) s ω ∧
      P.draw hn (Real.exp (-w)) s ω ≤ (2/pStar)^2 * syndromeJoint (Real.exp (-w)) s ω := by
  let x := Real.exp (-w)
  let base := P.keyBase hn (P.realizedKey hn s)
  let B : ℝ := 2/pStar
  have hx : 0 < x := Real.exp_pos _
  have hx₁ : x ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le)
  have hB : 0 < B := div_pos (by norm_num) positive
  have invB : B⁻¹=pStar/2 := by simp [B]
  have left := P.leftTube.rowWitnessProbability_ge hn hw positive leftFree base
  have right := P.rightTube.rowWitnessProbability_ge hn hw positive rightFree base
  rw [← invB] at left right
  have pr : 0 < B⁻¹ := inv_pos.mpr hB
  have a := chamberWitnessReweight_mem_Icc (pinchedWitness3 d P.leftTube.port (P.leftTube.embed.restrict ω)) hB left
  have b := chamberWitnessReweight_mem_Icc (pinchedWitness3 d P.rightTube.port (P.rightTube.embed.restrict ω)) hB right
  have : Nonempty (Syndrome L) := ⟨s⟩
  have J : 0 ≤ syndromeJoint x s ω := affineJoint_nonneg x hx hx₁ syndromeSupport s ω
  rw [P.draw_reweight hn hx hx₁ s ω (pr.trans_le left) (pr.trans_le right)]
  exact ⟨mul_nonneg (mul_nonneg J a.1) b.1,by
    calc
      _ ≤ (syndromeJoint x s ω*B)*B :=
        mul_le_mul (mul_le_mul_of_nonneg_left a.2 J) b.2 b.1 (mul_nonneg J hB.le)
      _ = _ := by change _ = B^2 * syndromeJoint x s ω; ring⟩

theorem draw_positive_witness {x : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1)
    (s : Syndrome L) (ω : Finset (Bond L))
    (hl : 0 < witnessProbability hn P.leftTube x (P.keyBase hn (P.realizedKey hn s)))
    (hr : 0 < witnessProbability hn P.rightTube x (P.keyBase hn (P.realizedKey hn s)))
    (occupied : 0 < P.draw hn x s ω) :
    pinchedWitness3 d P.leftTube.port (P.leftTube.embed.restrict ω) ∧
      pinchedWitness3 d P.rightTube.port (P.rightTube.embed.restrict ω) ∧ syndromeSupport s ⊆ ω := by
  rw [P.draw_reweight hn hx hx₁ s ω hl hr] at occupied
  constructor
  · by_contra absent
    simp [chamberWitnessReweight,absent] at occupied
  · constructor
    · by_contra absent
      simp [chamberWitnessReweight,absent] at occupied
    · by_contra absent
      simp [syndromeJoint,affineJoint,coveringWeight,absent] at occupied

end
end PaperA.Relay.ThreeTorus.PinchedPair3

-/
-- P1 END PaperA.RelayChamberThreeTubeDraw

-- P1 SOURCE PaperA.RelayChamberThreeTubeFiber block
/-
module

public import PaperA.RelayChamberThreePinchedChartBits

/-! The exterior syndrome and the two cut tags determine exactly a
product of the two zero-tag local increment spaces. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.Ising PaperA.Relay.Tube PaperA.Relay.Current

variable {L R : ℕ} [NeZero L] {d : Axis}

structure PinchedPair3 (L R : ℕ) [NeZero L] (d : Axis) where
  leftTube : PinchedTubeChart3 L R d
  rightTube : PinchedTubeChart3 L R d
  vertexApart : Disjoint (Set.range leftTube.embed.vertex) (Set.range rightTube.embed.vertex)

namespace PinchedPair3

variable (P : PinchedPair3 L R d) (hn : 0 < pinchedChamberCount L R)

def adjacent (d station : Axis) (width : 2*R+1<L) (port₀ port₁ : BoxVertex R)
    (hstation : station≠d) (gap : ℕ) (fits : gap+2*R<L) (apart : 2*R<gap) :
    PinchedPair3 L R d where
  leftTube := PinchedTubeChart3.atOrigin d width port₀
  rightTube := PinchedTubeChart3.atStation d station width port₁ hstation gap fits
  vertexApart := PinchedTubeChart3.origin_station_apart d station width port₀ port₁ hstation gap fits apart

theorem edgeApart : Disjoint P.leftTube.edges P.rightTube.edges := by
  rw [Finset.disjoint_left]
  intro e left right
  obtain ⟨a,ha⟩ := (chartEdges_mem _ _).mp left
  obtain ⟨b,hb⟩ := (chartEdges_mem _ _).mp right
  exact Set.disjoint_left.mp P.vertexApart
    ⟨P.leftTube.localGraph.src a,by rw [← P.leftTube.embed.src_eq,ha]⟩
    ⟨P.rightTube.localGraph.src b,by rw [← P.rightTube.embed.src_eq,hb]⟩

abbrev exterior := chamberExteriorEdges P.leftTube.edges P.rightTube.edges

def key (s : Syndrome L) : Bits ↥P.exterior × Bit × Bit :=
  (fun e => syndromeBits s e.val,
    chartRestrict P.leftTube.embed (syndromeBits s) (closingCut3 d hn),
    chartRestrict P.rightTube.embed (syndromeBits s) (closingCut3 d hn))

abbrev Fiber (base : Syndrome L) := {s : Syndrome L // P.key hn s=P.key hn base}

instance fiberFintype (base : Syndrome L) : Fintype (P.Fiber hn base) := Fintype.ofFinite _

theorem key_exterior_eq {s base : Syndrome L} (h : P.key hn s=P.key hn base)
    (e : ↥P.exterior) : syndromeBits s e.val=syndromeBits base e.val :=
  congrFun (congrArg Prod.fst h) e

theorem key_leftTag_eq {s base : Syndrome L} (h : P.key hn s=P.key hn base) :
    chartRestrict P.leftTube.embed (syndromeBits s) (closingCut3 d hn) =
      chartRestrict P.leftTube.embed (syndromeBits base) (closingCut3 d hn) :=
  congrArg (fun z => z.2.1) h

theorem key_rightTag_eq {s base : Syndrome L} (h : P.key hn s=P.key hn base) :
    chartRestrict P.rightTube.embed (syndromeBits s) (closingCut3 d hn) =
      chartRestrict P.rightTube.embed (syndromeBits base) (closingCut3 d hn) :=
  congrArg (fun z => z.2.2) h

theorem split_delta {q : Bits (Bond L)} (off : ∀ e : ↥P.exterior, q e.val=0) :
    chartExtend P.leftTube.embed (chartRestrict P.leftTube.embed q) +
      chartExtend P.rightTube.embed (chartRestrict P.rightTube.embed q)=q := by
  funext e
  change chartExtend P.leftTube.embed (chartRestrict P.leftTube.embed q) e +
    chartExtend P.rightTube.embed (chartRestrict P.rightTube.embed q) e = q e
  by_cases onLeft : e∈P.leftTube.edges
  · have offRight : e∉P.rightTube.edges := fun h => Finset.disjoint_left.mp P.edgeApart onLeft h
    obtain ⟨a,rfl⟩ := (chartEdges_mem _ _).mp onLeft
    rw [chartExtend_restrict_image,chartExtend_off _ _ offRight,add_zero]
  · by_cases onRight : e∈P.rightTube.edges
    · obtain ⟨b,rfl⟩ := (chartEdges_mem _ _).mp onRight
      rw [chartExtend_off _ _ onLeft,chartExtend_restrict_image,zero_add]
    · have h : e∈P.exterior := (chamberExteriorEdges_mem _ _ e).mpr ⟨onLeft,onRight⟩
      rw [chartExtend_off _ _ onLeft,chartExtend_off _ _ onRight,add_zero,off ⟨e,h⟩]

theorem local_delta_even {q : Bits (Bond L)} (off : ∀ e : ↥P.exterior, q e.val=0)
    (closed : even (graph L) q) :
    even P.leftTube.localGraph (chartRestrict P.leftTube.embed q) ∧
      even P.rightTube.localGraph (chartRestrict P.rightTube.embed q) := by
  have split := P.split_delta off
  change (incident (graph L)).mulVecLin q=0 at closed
  rw [← split,map_add] at closed
  constructor
  · funext v
    have away : P.leftTube.embed.vertex v ∉ Set.range P.rightTube.embed.vertex :=
      fun h => Set.disjoint_left.mp P.vertexApart ⟨v,rfl⟩ h
    have eval := congrFun closed (P.leftTube.embed.vertex v)
    simpa only [Pi.add_apply,Pi.zero_apply,chartEmbed_boundary_image,chartEmbed_boundary_off _ _ away,
      add_zero] using eval
  · funext v
    have away : P.rightTube.embed.vertex v ∉ Set.range P.leftTube.embed.vertex :=
      fun h => Set.disjoint_left.mp P.vertexApart h ⟨v,rfl⟩
    have eval := congrFun closed (P.rightTube.embed.vertex v)
    simpa only [Pi.add_apply,Pi.zero_apply,chartEmbed_boundary_image,chartEmbed_boundary_off _ _ away,
      zero_add] using eval

theorem fixed_exterior_fixes_charges {s base : Syndrome L}
    (h : ∀ e : ↥P.exterior, syndromeBits s e.val=syndromeBits base e.val) :
    (incident P.leftTube.localGraph).mulVecLin (chartRestrict P.leftTube.embed (syndromeBits s)) =
      (incident P.leftTube.localGraph).mulVecLin (chartRestrict P.leftTube.embed (syndromeBits base)) ∧
    (incident P.rightTube.localGraph).mulVecLin (chartRestrict P.rightTube.embed (syndromeBits s)) =
      (incident P.rightTube.localGraph).mulVecLin (chartRestrict P.rightTube.embed (syndromeBits base)) := by
  let q := syndromeBits s-syndromeBits base
  have off (e : ↥P.exterior) : q e.val=0 := sub_eq_zero.mpr (h e)
  have closed : even (graph L) q := by
    change (incident (graph L)).mulVecLin (syndromeBits s-syndromeBits base)=0
    rw [map_sub,show (incident (graph L)).mulVecLin (syndromeBits s)=0 from (syndromeBits_physical s).1,
      show (incident (graph L)).mulVecLin (syndromeBits base)=0 from (syndromeBits_physical base).1,sub_zero]
  obtain ⟨left,right⟩ := P.local_delta_even off closed
  change (incident P.leftTube.localGraph).mulVecLin
    (chartRestrict P.leftTube.embed (syndromeBits s-syndromeBits base))=0 at left
  change (incident P.rightTube.localGraph).mulVecLin
    (chartRestrict P.rightTube.embed (syndromeBits s-syndromeBits base))=0 at right
  simpa only [chartRestrict_sub,map_sub,sub_eq_zero] using And.intro left right

abbrev Increments := P.leftTube.Increment hn × P.rightTube.Increment hn

def delta {base : Syndrome L} (s : P.Fiber hn base) : P.Increments hn := by
  let q := syndromeBits s.val-syndromeBits base
  have off (e : ↥P.exterior) : q e.val=0 := sub_eq_zero.mpr (P.key_exterior_eq hn s.property e)
  have closed : even (graph L) q := by
    change (incident (graph L)).mulVecLin (syndromeBits s.val-syndromeBits base)=0
    rw [map_sub,show (incident (graph L)).mulVecLin (syndromeBits s.val)=0 from (syndromeBits_physical s.val).1,
      show (incident (graph L)).mulVecLin (syndromeBits base)=0 from (syndromeBits_physical base).1,sub_zero]
  obtain ⟨left,right⟩ := P.local_delta_even off closed
  refine ⟨⟨⟨chartRestrict P.leftTube.embed q,left,fun e h => (h (Finset.mem_univ e)).elim⟩,?_⟩,
    ⟨⟨chartRestrict P.rightTube.embed q,right,fun e h => (h (Finset.mem_univ e)).elim⟩,?_⟩⟩
  · exact sub_eq_zero.mpr (P.key_leftTag_eq hn s.property)
  · exact sub_eq_zero.mpr (P.key_rightTag_eq hn s.property)

def sumBits (base : Syndrome L) (p : P.Increments hn) : Bits (Bond L) :=
  syndromeBits base + chartExtend P.leftTube.embed p.1.val.val + chartExtend P.rightTube.embed p.2.val.val

theorem sumBits_physical (base : Syndrome L) (p : P.Increments hn) :
    even (graph L) (P.sumBits hn base p) ∧ windingBits L (P.sumBits hn base p)=0 := by
  have hb := syndromeBits_physical base
  have h₀ := P.leftTube.extend_physical hn p.1
  have h₁ := P.rightTube.extend_physical hn p.2
  constructor
  · change (incident (graph L)).mulVecLin (P.sumBits hn base p)=0
    have hbase : (incident (graph L)).mulVecLin (syndromeBits base)=0 := hb.1
    have hl : (incident (graph L)).mulVecLin (chartExtend P.leftTube.embed p.1.val.val)=0 := h₀.1
    have hr : (incident (graph L)).mulVecLin (chartExtend P.rightTube.embed p.2.val.val)=0 := h₁.1
    simp only [sumBits,map_add,hbase,hl,hr,add_zero]
  · simp only [sumBits,map_add,hb.2,h₀.2,h₁.2,add_zero]

theorem restrict_sumBits_left (base : Syndrome L) (p : P.Increments hn) :
    chartRestrict P.leftTube.embed (P.sumBits hn base p) =
      chartRestrict P.leftTube.embed (syndromeBits base)+p.1.val.val := by
  funext e
  have off : P.leftTube.embed.edge e ∉ P.rightTube.edges := fun h =>
    Finset.disjoint_left.mp P.edgeApart (chartEdges_image _ _) h
  change syndromeBits base (P.leftTube.embed.edge e) +
    chartExtend P.leftTube.embed p.1.val.val (P.leftTube.embed.edge e) +
    chartExtend P.rightTube.embed p.2.val.val (P.leftTube.embed.edge e) =
      syndromeBits base (P.leftTube.embed.edge e)+p.1.val.val e
  rw [chartExtend_image,chartExtend_off _ _ off,add_zero]

theorem restrict_sumBits_right (base : Syndrome L) (p : P.Increments hn) :
    chartRestrict P.rightTube.embed (P.sumBits hn base p) =
      chartRestrict P.rightTube.embed (syndromeBits base)+p.2.val.val := by
  funext e
  have off : P.rightTube.embed.edge e ∉ P.leftTube.edges := fun h =>
    Finset.disjoint_left.mp P.edgeApart h (chartEdges_image _ _)
  change syndromeBits base (P.rightTube.embed.edge e) +
    chartExtend P.leftTube.embed p.1.val.val (P.rightTube.embed.edge e) +
    chartExtend P.rightTube.embed p.2.val.val (P.rightTube.embed.edge e) =
      syndromeBits base (P.rightTube.embed.edge e)+p.2.val.val e
  rw [chartExtend_image,chartExtend_off _ _ off,add_zero]

theorem sumBits_exterior (base : Syndrome L) (p : P.Increments hn) (e : ↥P.exterior) :
    P.sumBits hn base p e.val=syndromeBits base e.val := by
  obtain ⟨offLeft,offRight⟩ := (chamberExteriorEdges_mem _ _ e.val).mp e.property
  change syndromeBits base e.val+chartExtend P.leftTube.embed p.1.val.val e.val+
    chartExtend P.rightTube.embed p.2.val.val e.val=_
  rw [chartExtend_off _ _ offLeft,chartExtend_off _ _ offRight,add_zero,add_zero]

def assemble (base : Syndrome L) (p : P.Increments hn) : P.Fiber hn base := by
  let s := syndromeOfBits (P.sumBits hn base p) (P.sumBits_physical hn base p).1
    (P.sumBits_physical hn base p).2
  have exactBits : syndromeBits s=P.sumBits hn base p := syndromeBits_ofBits _ _ _
  refine ⟨s,Prod.ext (funext fun e => ?_) (Prod.ext ?_ ?_)⟩
  · change syndromeBits s e.val=syndromeBits base e.val
    rw [exactBits,P.sumBits_exterior hn]
  · change chartRestrict P.leftTube.embed (syndromeBits s) (closingCut3 d hn) = _
    rw [exactBits,P.restrict_sumBits_left hn]
    simp only [Pi.add_apply,show p.1.val.val (closingCut3 d hn)=0 from p.1.property,add_zero,key]
  · change chartRestrict P.rightTube.embed (syndromeBits s) (closingCut3 d hn) = _
    rw [exactBits,P.restrict_sumBits_right hn]
    simp only [Pi.add_apply,show p.2.val.val (closingCut3 d hn)=0 from p.2.property,add_zero,key]

theorem assemble_bits (base : Syndrome L) (p : P.Increments hn) :
    syndromeBits (P.assemble hn base p).val=P.sumBits hn base p :=
  syndromeBits_ofBits _ (P.sumBits_physical hn base p).1 (P.sumBits_physical hn base p).2

def fiberEquiv (base : Syndrome L) : P.Fiber hn base ≃ P.Increments hn where
  toFun := P.delta hn
  invFun := P.assemble hn base
  left_inv s := by
    apply Subtype.ext
    apply syndromeBits_injective
    rw [P.assemble_bits hn]
    let q := syndromeBits s.val-syndromeBits base
    have off (e : ↥P.exterior) : q e.val=0 :=
      sub_eq_zero.mpr (P.key_exterior_eq hn s.property e)
    have split := P.split_delta off
    change syndromeBits base+chartExtend P.leftTube.embed (chartRestrict P.leftTube.embed q)+
      chartExtend P.rightTube.embed (chartRestrict P.rightTube.embed q)=syndromeBits s.val
    rw [add_assoc,split]
    dsimp [q]
    abel
  right_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      apply Subtype.ext
      change chartRestrict P.leftTube.embed (syndromeBits (P.assemble hn base p).val - syndromeBits base) = _
      rw [chartRestrict_sub,P.assemble_bits hn,P.restrict_sumBits_left hn]
      abel
    · apply Subtype.ext
      apply Subtype.ext
      change chartRestrict P.rightTube.embed (syndromeBits (P.assemble hn base p).val - syndromeBits base) = _
      rw [chartRestrict_sub,P.assemble_bits hn,P.restrict_sumBits_right hn]
      abel

end PinchedPair3

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreeTubeFiber

-- P1 SOURCE PaperA.RelayChamberThreeTubeLaw block
/-
module

public import PaperA.RelayChamberThreeTubeFiber
public import PaperA.RelayChamberThreeTubeRow

/-! Disintegration of the actual three-dimensional syndrome and
occupied-support law on a fixed exterior and cut-tag key. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus.PinchedPair3

noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.Ising PaperA.Relay.Tube PaperA.Relay.Current

variable {L R : ℕ} [NeZero L] {d : Axis}
variable (P : PinchedPair3 L R d) (hn : 0 < pinchedChamberCount L R)

abbrev Coordinates := P.leftTube.Augmentation hn × P.rightTube.Augmentation hn × Finset ↥P.exterior

def supportEquiv : Finset (Bond L) ≃
    Finset (PinchedBond3 (L:=L) (R:=R) d) × Finset (PinchedBond3 (L:=L) (R:=R) d) × Finset ↥P.exterior :=
  (chamberSupportBlocks _ _ P.edgeApart).trans
    ((Equiv.finsetCongr (chartEdgeEquiv P.leftTube.embed).symm).prodCongr
      ((Equiv.finsetCongr (chartEdgeEquiv P.rightTube.embed).symm).prodCongr (Equiv.refl _)))

theorem supportEquiv_apply (ω : Finset (Bond L)) :
    P.supportEquiv ω = (P.leftTube.embed.restrict ω,P.rightTube.embed.restrict ω,
      chamberBlockRestrict P.exterior ω) := by
  let e₀ := Equiv.finsetCongr (chartEdgeEquiv P.leftTube.embed)
  let e₁ := Equiv.finsetCongr (chartEdgeEquiv P.rightTube.embed)
  change (e₀.symm (chamberBlockRestrict P.leftTube.edges ω),
    e₁.symm (chamberBlockRestrict P.rightTube.edges ω),chamberBlockRestrict P.exterior ω) = _
  rw [← chartRestrict_of_restrict P.leftTube.embed ω,← chartRestrict_of_restrict P.rightTube.embed ω]
  change (e₀.symm (e₀ (P.leftTube.embed.restrict ω)),
    e₁.symm (e₁ (P.rightTube.embed.restrict ω)),chamberBlockRestrict P.exterior ω)=_
  rw [e₀.symm_apply_apply,e₁.symm_apply_apply]

def jointEquiv (base : Syndrome L) : P.Fiber hn base × Finset (Bond L) ≃ P.Coordinates hn :=
  ((P.fiberEquiv hn base).prodCongr P.supportEquiv).trans {
    toFun p := ((p.1.1,p.2.1),(p.1.2,p.2.2.1),p.2.2.2)
    invFun p := ((p.1.1,p.2.1.1),p.1.2,p.2.1.2,p.2.2)
    left_inv _ := rfl
    right_inv _ := rfl
  }

theorem jointEquiv_apply (base : Syndrome L) (s : P.Fiber hn base) (ω : Finset (Bond L)) :
    P.jointEquiv hn base (s,ω) =
      (((P.delta hn s).1,P.leftTube.embed.restrict ω),((P.delta hn s).2,P.rightTube.embed.restrict ω),
        chamberBlockRestrict P.exterior ω) := by
  change (((P.delta hn s).1,(P.supportEquiv ω).1),
    ((P.delta hn s).2,(P.supportEquiv ω).2.1),(P.supportEquiv ω).2.2)=_
  rw [P.supportEquiv_apply]

def outsideSupport (base : Syndrome L) : Finset ↥P.exterior :=
  chamberBlockRestrict P.exterior (syndromeSupport base)

theorem outsideSupport_fiber {base : Syndrome L} (s : P.Fiber hn base) :
    P.outsideSupport s.val=P.outsideSupport base := by
  ext e
  simp only [outsideSupport,chamberBlockRestrict_mem,syndromeSupport_eq_bits,mem_edgeSupport]
  rw [P.key_exterior_eq hn s.property e]

theorem syndromeJoint_onCoordinates (x : ℝ) (base : Syndrome L) (p : P.Coordinates hn) :
    let z := (P.jointEquiv hn base).symm p
    syndromeJoint x z.1.val z.2 =
      P.leftTube.rowWeight hn x base p.1 * P.rightTube.rowWeight hn x base p.2.1 *
        coveringWeight x (P.outsideSupport base) p.2.2 / affinePartition x (syndromeSupport (L:=L)) := by
  intro z
  have coord := P.jointEquiv_apply hn base z.1 z.2
  rw [show (z.1,z.2)=z from rfl,Equiv.apply_symm_apply] at coord
  have readLeft : chartRestrict P.leftTube.embed (syndromeBits z.1.val) =
      chartRestrict P.leftTube.embed (syndromeBits base)+p.1.1.val.val := by
    have same := P.assemble_bits hn base (P.delta hn z.1)
    rw [show P.assemble hn base (P.delta hn z.1)=z.1 from (P.fiberEquiv hn base).symm_apply_apply z.1] at same
    rw [same,P.restrict_sumBits_left hn,congrArg (fun q : P.Coordinates hn => q.1.1) coord]
  have readRight : chartRestrict P.rightTube.embed (syndromeBits z.1.val) =
      chartRestrict P.rightTube.embed (syndromeBits base)+p.2.1.1.val.val := by
    have same := P.assemble_bits hn base (P.delta hn z.1)
    rw [show P.assemble hn base (P.delta hn z.1)=z.1 from (P.fiberEquiv hn base).symm_apply_apply z.1] at same
    rw [same,P.restrict_sumBits_right hn,congrArg (fun q : P.Coordinates hn => q.2.1.1) coord]
  have leftWeight :
      coveringWeight x (chamberBlockRestrict P.leftTube.edges (syndromeSupport z.1.val))
        (chamberBlockRestrict P.leftTube.edges z.2) = P.leftTube.rowWeight hn x base p.1 := by
    rw [← chartRestrict_of_restrict P.leftTube.embed (syndromeSupport z.1.val),
      ← chartRestrict_of_restrict P.leftTube.embed z.2,chamberCoveringWeight_map_equiv,
      syndromeSupport_eq_bits,← chartRestrict_affineSupport,readLeft]
    have leftSupport : P.leftTube.embed.restrict z.2=p.1.2 :=
      (congrArg (fun q : P.Coordinates hn => q.1.2) coord).symm
    rw [leftSupport]
    rfl
  have rightWeight :
      coveringWeight x (chamberBlockRestrict P.rightTube.edges (syndromeSupport z.1.val))
        (chamberBlockRestrict P.rightTube.edges z.2) = P.rightTube.rowWeight hn x base p.2.1 := by
    rw [← chartRestrict_of_restrict P.rightTube.embed (syndromeSupport z.1.val),
      ← chartRestrict_of_restrict P.rightTube.embed z.2,chamberCoveringWeight_map_equiv,
      syndromeSupport_eq_bits,← chartRestrict_affineSupport,readRight]
    have rightSupport : P.rightTube.embed.restrict z.2=p.2.1.2 :=
      (congrArg (fun q : P.Coordinates hn => q.2.1.2) coord).symm
    rw [rightSupport]
    rfl
  have outside : chamberBlockRestrict P.exterior z.2=p.2.2 :=
    (congrArg (fun q : P.Coordinates hn => q.2.2) coord).symm
  unfold syndromeJoint affineJoint
  rw [chamberCoveringWeight_split x _ _ P.edgeApart,leftWeight,rightWeight]
  change _ * _ * coveringWeight x (P.outsideSupport z.1.val)
    (chamberBlockRestrict P.exterior z.2)/_ = _
  rw [P.outsideSupport_fiber hn z.1,outside]

def fiberMass (x : ℝ) (base : Syndrome L) : ℝ :=
  ∑ p : P.Fiber hn base × Finset (Bond L), syndromeJoint x p.1.val p.2

theorem fiberMass_pos {x : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1) (base : Syndrome L) :
    0 < P.fiberMass hn x base := by
  have : Nonempty (Syndrome L) := ⟨base⟩
  let baseFiber : P.Fiber hn base := ⟨base,rfl⟩
  have atom : 0 < syndromeJoint x base Finset.univ := by
    unfold syndromeJoint
    rw [affineJoint_eq_pow]
    simp only [Finset.subset_univ,ite_true,Finset.card_univ,Nat.sub_self,pow_zero,mul_one]
    exact div_pos (pow_pos hx _) (affinePartition_pos _ hx _)
  unfold fiberMass
  exact Finset.sum_pos' (fun p _ => affineJoint_nonneg x hx hx₁ syndromeSupport p.1.val p.2)
    ⟨(baseFiber,Finset.univ),Finset.mem_univ _,atom⟩

theorem syndromeJoint_conditioned_factor {x : ℝ} (hx : 0 < x) (base : Syndrome L) (p : P.Coordinates hn) :
    let z := (P.jointEquiv hn base).symm p
    syndromeJoint x z.1.val z.2 / P.fiberMass hn x base =
      chamberNormalizedWeight (P.leftTube.rowWeight hn x base) p.1 *
      chamberNormalizedWeight (P.rightTube.rowWeight hn x base) p.2.1 *
        bernoulliUnionMass x (P.outsideSupport base) p.2.2 := by
  intro z
  let f := P.leftTube.rowWeight hn x base
  let g := P.rightTube.rowWeight hn x base
  let r := coveringWeight x (P.outsideSupport base)
  let Z := affinePartition x (syndromeSupport (L:=L))
  have sum : P.fiberMass hn x base = ((∑ a, f a)*(∑ b,g b)*(∑ c,r c))/Z := by
    unfold fiberMass
    rw [← Equiv.sum_comp (P.jointEquiv hn base).symm,← chamberTriple_product_sum,Finset.sum_div]
    exact Finset.sum_congr rfl fun q _ => P.syndromeJoint_onCoordinates hn x base q
  have : Nonempty (Syndrome L) := ⟨base⟩
  have Zpos : 0 < Z := affinePartition_pos _ hx _
  rw [P.syndromeJoint_onCoordinates hn x base p,sum]
  change (f p.1*g p.2.1*r p.2.2/Z)/(((∑ a,f a)*(∑ b,g b)*(∑ c,r c))/Z) = _
  rw [div_div_div_cancel_right₀ Zpos.ne',← chamberOutsideSupportLaw x hx]
  unfold chamberNormalizedWeight
  change _ = (f p.1 / ∑ a, f a) * (g p.2.1 / ∑ b, g b) * (r p.2.2 / ∑ c, r c)
  rw [div_mul_div_comm,div_mul_div_comm]

end
end PaperA.Relay.ThreeTorus.PinchedPair3

-/
-- P1 END PaperA.RelayChamberThreeTubeLaw

-- P1 SOURCE PaperA.RelayChamberThreeTubeRow block
/-
module

public import PaperA.RelayChamberThreePinchedChartBits

/-! The exact local factor of the global joint law is the affine
fixed-source law restricted to the base state's cut tag. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus.PinchedTubeChart3

noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.Ising PaperA.Relay.Tube PaperA.Relay.Current

variable {L R : ℕ} [NeZero L] {d : Axis}
local instance (priority := high) pinchedDecidableEq : DecidableEq (PinchedBond3 (L:=L) (R:=R) d) :=
  Classical.decEq _

variable (C : PinchedTubeChart3 L R d) (hn : 0 < pinchedChamberCount L R)

abbrev Augmentation := C.Increment hn × Finset (PinchedBond3 (L:=L) (R:=R) d)

def rowWeight (x : ℝ) (base : Syndrome L) (p : C.Augmentation hn) : ℝ :=
  coveringWeight x (affineSyndromeSupport (chartRestrict C.embed (syndromeBits base)+p.1.val.val)) p.2

def rowWitness (p : C.Augmentation hn) : Prop := pinchedWitness3 d C.port p.2

private theorem taggedCovering_event_mass {V E : Type*} [Fintype E] (G : Graph V E)
    (b : Bits E) (w : ℝ) (wind : cycles G Finset.univ →ₗ[Bit] Bit)
    [Fintype {s : cycles G Finset.univ // wind s=0}] (W : Finset E → Prop) :
    (∑ p : {s : cycles G Finset.univ // wind s=0} × Finset E,
      if W p.2 then coveringWeight (Real.exp (-w)) (affineSyndromeSupport (b+p.1.val.val)) p.2 else 0) =
      chamberSourceEventMass G b w (fun s ω => W ω ∧ wind s=0) *
        affinePartition (Real.exp (-w)) (fun s : cycles G Finset.univ => affineSyndromeSupport (b+s.val)) := by
  let Z := affinePartition (Real.exp (-w)) (fun s : cycles G Finset.univ => affineSyndromeSupport (b+s.val))
  have hz : 0 < Z := affinePartition_pos _ (Real.exp_pos _) _
  have zmul (p : {s : cycles G Finset.univ // wind s=0} × Finset E) :
      coveringWeight (Real.exp (-w)) (affineSyndromeSupport (b+p.1.val.val)) p.2 =
        chamberSourceJoint G b w p.1.val p.2*Z := by
    unfold chamberSourceJoint affineJoint
    exact (div_mul_cancel₀ _ hz.ne').symm
  have eventSum :
      (∑ p : {s : cycles G Finset.univ // wind s=0} × Finset E,
        if W p.2 then chamberSourceJoint G b w p.1.val p.2 else 0) =
        chamberSourceEventMass G b w (fun s ω => W ω ∧ wind s=0) := by
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    unfold chamberSourceEventMass
    apply Finset.sum_congr rfl
    intro ω _
    let F := (Finset.univ : Finset (cycles G Finset.univ)).filter (fun s => wind s=0)
    rw [← Finset.sum_subtype (p := fun s : cycles G Finset.univ => wind s=0)
      F (by simp [F]) (fun s => if W ω then chamberSourceJoint G b w s ω else 0)]
    unfold F
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro s _
    by_cases event : W ω <;> by_cases tag : wind s=0 <;> simp [event,tag]
  change _ = _*Z
  rw [← eventSum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  by_cases event : W p.2 <;> simp [event,zmul p]

theorem rowEvent_mass (w : ℝ) (base : Syndrome L)
    (W : Finset (PinchedBond3 (L:=L) (R:=R) d) → Prop) :
    let b := chartRestrict C.embed (syndromeBits base)
    (∑ p : C.Augmentation hn, if W p.2 then C.rowWeight hn (Real.exp (-w)) base p else 0) =
      chamberSourceEventMass C.localGraph b w (fun s ω => W ω ∧ pinchedWind3 d C.port hn s=0) *
        affinePartition (Real.exp (-w)) (fun s : cycles C.localGraph Finset.univ =>
          affineSyndromeSupport (b+s.val)) := by
  intro b
  unfold rowWeight
  exact @taggedCovering_event_mass _ _ _ C.localGraph (chartRestrict C.embed (syndromeBits base)) w
    (pinchedWind3 d C.port hn) (C.incrementFintype hn) W

theorem rowWitnessProbability_eq (w : ℝ) (base : Syndrome L) :
    let b := chartRestrict C.embed (syndromeBits base)
    chamberWitnessProbability (C.rowWeight hn (Real.exp (-w)) base) (C.rowWitness hn) =
      chamberSourceEventMass C.localGraph b w (fun s ω => pinchedWitness3 d C.port ω ∧
        pinchedWind3 d C.port hn s=0) /
        chamberSourceEventMass C.localGraph b w (fun s _ => pinchedWind3 d C.port hn s=0) := by
  intro b
  have all := C.rowEvent_mass hn w base (fun _ => True)
  simp only [ite_true,true_and] at all
  rw [chamberWitnessProbability_eq_ratio]
  change (∑ p : C.Augmentation hn, if pinchedWitness3 d C.port p.2 then
    C.rowWeight hn (Real.exp (-w)) base p else 0)/_ = _
  rw [C.rowEvent_mass hn w base (pinchedWitness3 d C.port),all]
  apply mul_div_mul_right
  exact (affinePartition_pos _ (Real.exp_pos _) (fun s : cycles C.localGraph Finset.univ =>
    affineSyndromeSupport (b+s.val))).ne'

theorem rowWitnessProbability_ge {w pStar : ℝ} (hw : 0 < w) (positive : 0 < pStar)
    (free : pStar ≤ graphEvent C.localGraph (parameter (fun _ => w)) (pinchedWitness3 d C.port))
    (base : Syndrome L) :
    pStar/2 ≤ chamberWitnessProbability (C.rowWeight hn (Real.exp (-w)) base) (C.rowWitness hn) := by
  rw [C.rowWitnessProbability_eq hn w base]
  exact (chamberSource_tag_and_conditional_witness_ge C.localGraph (chartRestrict C.embed (syndromeBits base))
    hw (pinchedWind3 d C.port hn) (pinchedWitness3 d C.port) (fun _ _ => pinchedWitness3_mono)
    (fun _ => pinchedWitness3_supplies_odd_cycle hn) positive free 0).2

end
end PaperA.Relay.ThreeTorus.PinchedTubeChart3

-/
-- P1 END PaperA.RelayChamberThreeTubeRow

-- P1 SOURCE PaperA.RelayChamberThreeWalkRecords block
/-
module

public import PaperA.RelayChamberThreeRecordCover
public import PaperA.RelayChamberThreeIntegerWalk
public import PaperA.RelayChamberConnectedSets

/-! A short native walk yields a small connected record container.
Covers can be joined without enlarging the individual containers. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.FK PaperA.Ising PaperA.Ising.StaticWinding
open PaperA.Relay.Tube

variable {L : ℕ} [NeZero L]

def ConnectedBoxCover (K n : ℕ) (D : Finset (Bond L)) : Prop :=
  ∃ boxes : Fin n → ConnectedRecordBox L K,
    ∀ e ∈ D, ∃ i, e ∈ chamberContainerBonds (graph L) (boxes i).vertices

theorem ConnectedBoxCover.mono {K n : ℕ} {D E : Finset (Bond L)}
    (cover : ConnectedBoxCover K n E) (incl : D ⊆ E) : ConnectedBoxCover K n D := by
  obtain ⟨boxes,h⟩ := cover
  exact ⟨boxes,fun e he => h e (incl he)⟩

theorem ConnectedBoxCover.widen {K H n : ℕ} {D : Finset (Bond L)}
    (cover : ConnectedBoxCover K n D) (size : K ≤ H) : ConnectedBoxCover H n D := by
  obtain ⟨boxes,cover⟩ := cover
  exact ⟨fun i => ⟨(boxes i).vertices,(boxes i).root,(boxes i).root_mem,
    (boxes i).small.trans size,(boxes i).connected⟩,cover⟩

theorem ConnectedBoxCover.union {K n m : ℕ} {D E : Finset (Bond L)}
    (first : ConnectedBoxCover K n D) (second : ConnectedBoxCover K m E) :
    ConnectedBoxCover K (n+m) (D ∪ E) := by
  obtain ⟨left,hleft⟩ := first
  obtain ⟨right,hright⟩ := second
  refine ⟨Fin.addCases left right,?_⟩
  intro e he
  rcases Finset.mem_union.mp he with le | ri
  · obtain ⟨i,hi⟩ := hleft e le
    exact ⟨i.castAdd m,by simpa only [Fin.addCases_left] using hi⟩
  · obtain ⟨i,hi⟩ := hright e ri
    exact ⟨i.natAdd n,by simpa only [Fin.addCases_right] using hi⟩

theorem ConnectedBoxCover.empty (K n : ℕ) (pos : 1 ≤ K) :
    ConnectedBoxCover (L:=L) K n ∅ := by
  let zero : ConnectedRecordBox L K :=
    ⟨{0},0,by simp,by simpa using pos,fun v hv => (Finset.mem_singleton.mp hv).symm ▸ .refl⟩
  exact ⟨fun _ => zero,by simp⟩

private theorem container_ends {V E : Type*} [Fintype E] (G : Graph V E) (U : Finset V) {e : E}
    (mem : e ∈ chamberContainerBonds G U) : G.src e ∈ U ∧ G.dst e ∈ U :=
  (Finset.mem_filter.mp mem).2

theorem connectedRecordBox_of_walk {u v : Vertex L} {word : List (Bond L)}
    (walk : BondWalk (graph L) u v word) :
    ∃ C : ConnectedRecordBox L (word.length+1), C.root = u ∧ v ∈ C.vertices ∧
      ∀ e ∈ word, e ∈ chamberContainerBonds (graph L) C.vertices := by
  induction walk with
  | nil u =>
    exact ⟨⟨{u},u,by simp,by simp,fun z hz => (Finset.mem_singleton.mp hz).symm ▸ .refl⟩,
      rfl,by simp,by simp⟩
  | @cons u z v e tail ends rest ih =>
    obtain ⟨C,root,stop,bonds⟩ := ih
    let V := insert u C.vertices
    have old : C.vertices ⊆ V := Finset.subset_insert _ _
    have start : u ∈ V := Finset.mem_insert_self _ _
    have mid : z ∈ V := old (root ▸ C.root_mem)
    have link : Relation.ReflTransGen (fun a b => a ∈ V ∧ b ∈ V ∧ nativeAdjacent a b) u z :=
      .single ⟨start,mid,e,ends⟩
    refine ⟨⟨V,u,start,?_,?_⟩,rfl,old stop,?_⟩
    · exact (Finset.card_insert_le _ _).trans (by have := C.small; simp only [List.length_cons]; omega)
    · intro t ht
      rcases Finset.mem_insert.mp ht with eq | ht
      · exact eq.symm ▸ .refl
      · have liftRel (a b : Vertex L) (h : a ∈ C.vertices ∧ b ∈ C.vertices ∧ nativeAdjacent a b) :
            a ∈ V ∧ b ∈ V ∧ nativeAdjacent a b := ⟨old h.1,old h.2.1,h.2.2⟩
        have rest := Relation.ReflTransGen.mono liftRel _ _ (C.connected t ht)
        exact link.trans (root ▸ rest)
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · rcases ends with ⟨hs,ht⟩ | ⟨hs,ht⟩
        · exact chamberConnectedSet_bond_mem (hs.symm ▸ start) (ht.symm ▸ mid)
        · exact chamberConnectedSet_bond_mem (hs.symm ▸ mid) (ht.symm ▸ start)
      · have mem := (bonds a ha)
        have ends := container_ends (graph L) C.vertices mem
        exact chamberConnectedSet_bond_mem (old ends.1) (old ends.2)

theorem ConnectedBoxCover.of_walks (K n : ℕ) (D : Finset (Bond L))
    (u v : Fin n → Vertex L) (words : Fin n → List (Bond L))
    (paths : ∀ i, BondWalk (graph L) (u i) (v i) (words i))
    (short : ∀ i, (words i).length+1 ≤ K) (fits : ∀ e ∈ D, ∃ i, e ∈ words i) :
    ConnectedBoxCover K n D := by
  choose boxes root stop bonds using fun i => connectedRecordBox_of_walk (paths i)
  refine ⟨fun i => ⟨(boxes i).vertices,(boxes i).root,(boxes i).root_mem,
    (boxes i).small.trans (short i),(boxes i).connected⟩,?_⟩
  intro e he
  obtain ⟨i,hi⟩ := fits e he
  exact ⟨i,bonds i e hi⟩

theorem ConnectedBoxCover.card_le {K n : ℕ} {D : Finset (Bond L)} (cover : ConnectedBoxCover K n D) :
    D.card ≤ n*(3*K) := by
  obtain ⟨boxes,includeD⟩ := cover
  let carriers (i : Fin n) := chamberContainerBonds (graph L) (boxes i).vertices
  have sub : D ⊆ (Finset.univ : Finset (Fin n)).biUnion carriers := by
    intro e he
    obtain ⟨i,hi⟩ := includeD e he
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hi⟩
  refine (Finset.card_le_card sub).trans ((Finset.card_biUnion_le).trans ?_)
  calc
    _ ≤ ∑ _ : Fin n, 3*K := Finset.sum_le_sum (fun i _ =>
      (recordBox_capacity (boxes i).vertices).trans (Nat.mul_le_mul_left 3 (boxes i).small))
    _ = _ := by simp

theorem ConnectedBoxCover.recordFamily {K n : ℕ} {D : Finset (Bond L)} (cover : ConnectedBoxCover K n D) :
    D ∈ chamberBridgeRecordFamily (graph L) recordStep3 K n := by
  obtain ⟨C,fits⟩ := cover
  exact chamberBridgeRecordFamily_mem_of_cover (graph L) recordStep3 K n
    nativeAdjacent nativeAdjacent_symm recordStep3_realizes
    (fun j => (C j).vertices) (fun j => (C j).root) (fun j => (C j).root_mem) (fun j => (C j).small)
    (fun j => (C j).connected) _ fits

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreeWalkRecords

-- P1 SOURCE PaperA.RelayChamberThreeWindingLift block
/-
module

public import PaperA.RelayChamberThreeProjection

/-! Integer displacement for oriented walks on the three-dimensional
native torus, with the mod-two crossing convention used by syndromes. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK

variable {L : ℕ} [NeZero L]

abbrev DirectedBond (L : ℕ) := Bond L × Bool

def axialIncrement (axis : Axis) (b : DirectedBond L) : ℤ :=
  if b.1.1 = axis then (if b.2 then 1 else -1) else 0

def axialCutIncrement (axis : Axis) (b : DirectedBond L) : ℤ :=
  if b.1.1 = axis ∧ (b.1.2 b.1.1).val+1=L then (if b.2 then 1 else -1) else 0

def directedSource (b : DirectedBond L) : Vertex L :=
  if b.2 then (graph L).src b.1 else (graph L).dst b.1

def directedTarget (b : DirectedBond L) : Vertex L :=
  if b.2 then (graph L).dst b.1 else (graph L).src b.1

inductive DirectedWalk (L : ℕ) [NeZero L] : Vertex L → Vertex L → List (DirectedBond L) → Prop
  | nil (u) : DirectedWalk L u u []
  | cons (b) {v l} : DirectedWalk L (directedTarget b) v l →
      DirectedWalk L (directedSource b) v (b::l)

private theorem forwardIncrement_eq (axis : Axis) (b : Bond L) :
    axialIncrement axis (b,true) =
      ((graph L).dst b axis).val - (((graph L).src b axis).val : ℤ) +
      (L : ℤ)*axialCutIncrement axis (b,true) := by
  obtain ⟨i,x⟩ := b
  by_cases along : i=axis
  · subst i
    change axialIncrement axis ((axis,x),true) =
      (shift x axis axis).val - ((x axis).val : ℤ) + (L : ℤ)*axialCutIncrement axis ((axis,x),true)
    by_cases seam : (x axis).val+1=L
    · have value : (x axis + 1).val = 0 := by
        rw [Fin.val_add,Fin.val_one',Nat.add_mod_mod,seam,Nat.mod_self]
      simp only [axialIncrement,axialCutIncrement,shift,eq_self,ite_true,true_and,seam,value,Nat.cast_zero,mul_one]
      omega
    · have room : (x axis).val+1 < L := by have := (x axis).isLt; omega
      simp only [axialIncrement,axialCutIncrement,shift,eq_self,ite_true,true_and,seam,ite_false,
        Fin.val_add_one_of_lt' room,Nat.cast_add,Nat.cast_one,mul_zero,add_zero]
      omega
  · have other : axis ≠ i := Ne.symm along
    simp [axialIncrement,axialCutIncrement,graph,shift,along,other]

theorem axialIncrement_eq (axis : Axis) (b : DirectedBond L) :
    axialIncrement axis b = (directedTarget b axis).val - ((directedSource b axis).val : ℤ) +
      (L : ℤ)*axialCutIncrement axis b := by
  obtain ⟨e,forward⟩ := b
  cases forward
  · have increment : axialIncrement axis (e,false) = -axialIncrement axis (e,true) := by
      by_cases h : e.1=axis <;> simp [axialIncrement,h]
    have cut : axialCutIncrement axis (e,false) = -axialCutIncrement axis (e,true) := by
      by_cases h : e.1=axis ∧ (e.2 e.1).val+1=L
      · simp only [axialCutIncrement,ite_eq_left h,Bool.false_eq_true,ite_false,ite_true]
      · simp only [axialCutIncrement,ite_eq_right h,neg_zero]
    rw [increment,cut,forwardIncrement_eq]
    simp only [directedSource,directedTarget,Bool.false_eq_true,ite_false]
    ring
  · exact forwardIncrement_eq axis e

theorem directedWalk_displacement (axis : Axis) {u v : Vertex L} {word : List (DirectedBond L)}
    (walk : DirectedWalk L u v word) :
    (word.map (axialIncrement axis)).sum =
      (v axis).val - ((u axis).val : ℤ) + (L : ℤ)*(word.map (axialCutIncrement axis)).sum := by
  induction walk with
  | nil u => simp
  | cons b tail ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,axialIncrement_eq axis b,ih]
    ring

theorem directedWalk_closed_displacement (axis : Axis) {u : Vertex L} {word : List (DirectedBond L)}
    (walk : DirectedWalk L u u word) :
    (word.map (axialIncrement axis)).sum = (L : ℤ)*(word.map (axialCutIncrement axis)).sum := by
  simpa only [sub_self,zero_add] using directedWalk_displacement axis walk

theorem axialCutIncrement_modTwo (axis : Axis) (b : DirectedBond L) :
    Int.cast (R := Bit) (axialCutIncrement axis b) = winding L (atom (bondWord b.1)) axis := by
  rw [winding_bond]
  by_cases seam : b.1.1=axis ∧ (b.1.2 b.1.1).val+1=L
  · rw [ite_eq_left seam]
    simp only [axialCutIncrement,ite_eq_left seam]
    cases b.2 <;> decide
  · rw [ite_eq_right seam]
    simp only [axialCutIncrement,ite_eq_right seam,Int.cast_zero]

/-- The oriented crossing total recovers the binary winding of the same
native walk, even when some bonds are traversed more than once. -/
theorem axialCutSum_modTwo (axis : Axis) (word : List (DirectedBond L)) :
    Int.cast (R := Bit) (word.map (axialCutIncrement axis)).sum =
      winding L ((word.map (fun b => atom (bondWord b.1))).sum) axis := by
  induction word with
  | nil => simp
  | cons b tail ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,Int.cast_add,axialCutIncrement_modTwo,
      ih,map_add,Pi.add_apply]

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreeWindingLift

-- P1 SOURCE PaperA.RelayChamberThreeWindingPair block
/-
module

public import PaperA.RelayChamberThreeBridgeJobPlan
public import PaperA.RelayChamberThreeNativeReference

/-! The XOR of two occupied native closed walks with equal integer
winding is the actual even zero-winding input mask of the bridge plan. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.Ising PaperA.Ising.StaticWinding
open PaperA.Relay.Current

variable {L : ℕ} [NeZero L]

def pairWalkMask (first second : List (DirectedBond L)) : Finset (Bond L) :=
  edgeSupport (walkBits (first.map Prod.fst) + walkBits (second.map Prod.fst))

theorem pairWalkMask_even {a b : Vertex L} {first second : List (DirectedBond L)}
    (p : DirectedWalk L a a first) (q : DirectedWalk L b b second) :
    even (graph L) (edgeBits (pairWalkMask first second)) := by
  rw [pairWalkMask,edgeBits_edgeSupport,even,map_add,(directedWalk_bondWalk p).boundary,
    (directedWalk_bondWalk q).boundary]
  simp [twoSource,ZModModule.add_self]

theorem pairWalkMask_subset (first second : List (DirectedBond L)) (A : Finset (Bond L))
    (p : ∀ e ∈ first.map Prod.fst, e ∈ A) (q : ∀ e ∈ second.map Prod.fst, e ∈ A) :
    pairWalkMask first second ⊆ A := by
  intro e he
  by_contra off
  have pOff : e ∉ first.map Prod.fst := fun h => off (p e h)
  have qOff : e ∉ second.map Prod.fst := fun h => off (q e h)
  have gone : (walkBits (first.map Prod.fst) + walkBits (second.map Prod.fst)) e = 0 := by
    rw [Pi.add_apply,walkBits_eq_zero_of_notMem pOff,walkBits_eq_zero_of_notMem qOff,zero_add]
  exact ((Finset.mem_filter.mp he).2) gone

private def bitsChain (s : Bits (Bond L)) : Chain (Bond L) := bondMask (edgeSupport s)

private theorem bitsChain_apply (s : Bits (Bond L)) (e : Bond L) : bitsChain s e = s e := by
  rw [bitsChain,bondMask_apply,edgeBits_edgeSupport]

private theorem bitsChain_add (a b : Bits (Bond L)) : bitsChain (a+b) = bitsChain a + bitsChain b := by
  ext e
  rw [bitsChain_apply,Finsupp.add_apply,bitsChain_apply,bitsChain_apply,Pi.add_apply]

private theorem bitsChain_singleton (b : Bond L) :
    bitsChain (edgeBits {b}) = atom b := by
  ext e
  rw [bitsChain_apply]
  by_cases same : e=b <;> simp [same,edgeBits,atom,Finsupp.single_apply]

private theorem directedWalkBits_chain (word : List (DirectedBond L)) :
    bondChain L (bitsChain (walkBits (word.map Prod.fst))) =
      (word.map (fun b => atom (bondWord b.1))).sum := by
  induction word with
  | nil =>
    apply (show bondChain L (bitsChain 0) = 0 from ?_)
    have zero : bitsChain (L:=L) 0 = 0 := by ext e; rw [bitsChain_apply]; rfl
    rw [zero,map_zero]
  | cons b tail ih =>
    rw [List.map_cons,walkBits_cons,bitsChain_add,map_add,ih,bitsChain_singleton,
      List.map_cons,List.sum_cons,bondChain,recode_atom]

theorem pairWalkMask_zero_winding (first second : List (DirectedBond L))
    (same : ∀ i, (first.map (axialCutIncrement i)).sum = (second.map (axialCutIncrement i)).sum) :
    winding L (bondChain L (bondMask (pairWalkMask first second))) = 0 := by
  funext i
  change winding L (bondChain L (bitsChain (walkBits (first.map Prod.fst) +
    walkBits (second.map Prod.fst)))) i = 0
  rw [bitsChain_add,map_add,map_add,Pi.add_apply,directedWalkBits_chain,directedWalkBits_chain,
    ← axialCutSum_modTwo,← axialCutSum_modTwo,same,ZModModule.add_self]

/-- The selected native pair can be passed directly to the bridge schedule.
Each walk is confined to the pair cylinder and uses occupied bonds. -/
def cylinderBridgePlan_for_pair (hL : 5 ≤ L) (d : Axis) (B : Axis → Arc L)
    (room : ∀ i ≠ d, (B i).width+1 < L) (occupied : Finset (Bond L))
    {a b : Vertex L} {first second : List (DirectedBond L)}
    (p : DirectedWalk L a a first) (q : DirectedWalk L b b second)
    (firstIn : ∀ e ∈ first.map Prod.fst, e ∈ pairCylinderBonds d B)
    (secondIn : ∀ e ∈ second.map Prod.fst, e ∈ pairCylinderBonds d B)
    (firstOpen : ∀ e ∈ first.map Prod.fst, e ∈ occupied)
    (secondOpen : ∀ e ∈ second.map Prod.fst, e ∈ occupied)
    (same : ∀ i, (first.map (axialCutIncrement i)).sum = (second.map (axialCutIncrement i)).sum) :
    CylinderBridgeJobPlan d B occupied (pairWalkMask first second) :=
  (cylinderBridgePlan hL d B room _ (pairWalkMask_subset first second _ firstIn secondIn)
    (pairWalkMask_even p q) (congrFun (pairWalkMask_zero_winding first second same) d)).for_occupied
      (pairWalkMask_subset first second occupied firstOpen secondOpen)

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreeWindingPair

-- P1 SOURCE PaperA.RelayChamberThreeWiredCut block
/-
module

public import PaperA.RelayChamberThreeCubeExits
public import PaperA.RelayFKBoundaryMagnetization
public import PaperA.NativeXiPaperCertificate
public import PaperA.RelayPlusMagnetizationLimit

/-! The free three-dimensional cut bounds the center plus
magnetization in the enclosing wired cube. All incident bonds of
the inner set are retained in the wired graph. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical BigOperators Topology
open PaperA.FK PaperA.Ising PaperA.Ising.StaticWinding PaperA.Ising.Xi

def cubeBoundary (R : ℕ) : Finset (BoxVertex R) :=
  Finset.univ.filter fun v => ∃ j : Axis, (v j).val=0 ∨ (v j).val=2*R

theorem cubeBoundary_not_mem {R : ℕ} (u : BoxVertex R) :
    u∉cubeBoundary R ↔ ∀ j, 0<(u j).val ∧ (u j).val<2*R := by
  simp only [cubeBoundary,Finset.mem_filter,Finset.mem_univ,true_and,not_exists,not_or]
  constructor
  · intro h j
    have := (u j).isLt
    have := h j
    omega
  · intro h j
    have := h j
    omega

theorem cubeCenter_not_mem_boundary {R : ℕ} (hR : 0<R) : cubeCenter R∉cubeBoundary R :=
  (cubeBoundary_not_mem _).mpr (fun j => by change 0<R ∧ R<2*R; omega)

def wiredBoundaryCorrelation {V E : Type*} [Fintype V] [Fintype E]
    (G : Graph V E) (B : Finset V) (x : E → ℝ) (v : V) : ℝ :=
  sourceCorrelation (G.collapseBoundary (·∈B)) x (boundaryVertex (·∈B) v) (.inl ())

def cubePlusMagnetization (K : ℝ) (r : ℕ) : ℝ :=
  wiredBoundaryCorrelation (boxGraph (r+1)) (cubeBoundary (r+1)) (fun _ => Real.tanh K) (cubeCenter (r+1))

private theorem wiredBoundaryCorrelation_nonneg {V E : Type*} [Fintype V] [Fintype E]
    (G : Graph V E) (B : Finset V) (x : E → ℝ) (hx : ∀ e, 0≤x e) (u : V) :
    0≤wiredBoundaryCorrelation G B x u :=
  sourceCorrelation_nonneg _ _ hx _ _

theorem cubePlusMagnetization_nonneg {K : ℝ} (hK : 0<K) (r : ℕ) : 0≤cubePlusMagnetization K r :=
  wiredBoundaryCorrelation_nonneg (boxGraph (r+1)) (cubeBoundary (r+1)) _
    (fun _ => (native_xi_positive_tanh hK).le) (cubeCenter (r+1))

private theorem wired_sourceCorrelation_eq_plus {V E : Type*} [Fintype V] [Fintype E]
    (G : Graph V E) (B : Finset V) {K : ℝ} (hK : 0<K) (u : ↥(variableInterior B)) :
    wiredBoundaryCorrelation G B (fun _ => Real.tanh K) u.val=
      conditionalCenterMean G (variableInterior B) (fun _ => K) u 0 := by
  let H := G.collapseBoundary (·∈B)
  let v := boundaryVertex (·∈B) u.val
  let hub : BoundaryVertex (·∈B) := .inl ()
  calc
    _ = spinCorrelation H (bondFromActivity (fun _ => Real.tanh K)) v hub :=
      (spinCorrelation_eq_sourceCorrelation H _ (fun _ => (native_xi_positive_tanh hK).le) v hub).symm
    _ = isingCorrelation H (fun _ => K) v hub := (isingCorrelation_eq_spinBond H _ v hub).symm
    _ = _ := isingCorrelation_wired_eq_plus_center G B (fun _ => K) u

set_option maxHeartbeats 1000000 in
theorem cubePlusMagnetization_eq_ising_plus {K : ℝ} (hK : 0<K) (r : ℕ) :
    cubePlusMagnetization K r =
      conditionalCenterMean (boxGraph (r+1)) (variableInterior (cubeBoundary (r+1))) (fun _ => K)
        ⟨cubeCenter (r+1),(mem_variableInterior _ _).mpr (cubeCenter_not_mem_boundary (by omega))⟩ 0 :=
  wired_sourceCorrelation_eq_plus (boxGraph (r+1)) (cubeBoundary (r+1)) hK
    ⟨cubeCenter (r+1),(mem_variableInterior _ _).mpr (cubeCenter_not_mem_boundary (by omega))⟩

private theorem eq_of_boundaryEq_interior {R : ℕ} {u v : BoxVertex R} (hv : v∉cubeBoundary R)
    (eq : boundaryVertex (·∈cubeBoundary R) u=boundaryVertex (·∈cubeBoundary R) v) : u=v := by
  rw [boundaryVertex_eq_free hv] at eq
  by_cases hu : u∈cubeBoundary R
  · rw [boundaryVertex_eq_wired hu] at eq
    cases eq
  · rw [boundaryVertex_eq_free hu] at eq
    exact congrArg Subtype.val (Sum.inr.inj eq)

private theorem cubeShellEmbedding_interior (R : ℕ) (u : BoxVertex R) :
    (cubeShellEmbedding R).vertex u∉cubeBoundary (R+1) := by
  apply (cubeBoundary_not_mem _).mpr
  intro j
  have := (u j).isLt
  change 0<(u j).val+1 ∧ (u j).val+1<2*(R+1)
  omega

private def cubeIntoWiredShell (R : ℕ) :
    (boxGraph R).Embedding ((boxGraph (R+1)).collapseBoundary (·∈cubeBoundary (R+1))) := by
  let j := cubeShellEmbedding R
  let read := boundaryVertex (·∈cubeBoundary (R+1))
  refine ⟨⟨read ∘ j.vertex,?_⟩,j.edge,?_ ,?_⟩
  · intro u v eq
    exact j.vertex.injective (eq_of_boundaryEq_interior (cubeShellEmbedding_interior R v) eq)
  · intro e
    exact congrArg read (j.src_eq e)
  · intro e
    exact congrArg read (j.dst_eq e)

private theorem cubeShell_covers_incident (R : ℕ) (e : BoxBond (R+2)) :
    let j := cubeShellEmbedding (R+1)
    (boxGraph (R+2)).src e∈(cubeInterior R).map j.vertex ∨ (boxGraph (R+2)).dst e∈(cubeInterior R).map j.vertex →
      e∈Set.range j.edge := by
  intro j ends
  let U := offsetCubeVertices (r:=R+1) (R:=R+2) (fun _ => 1) (fun _ => by omega)
  have read (u : BoxVertex (R+2)) (h : u∈(cubeInterior R).map j.vertex) (k : Axis) :
      2≤(u k).val ∧ (u k).val≤2*R+2 := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp h
    have near := (mem_cubeInterior a).mp ha k
    change 2≤(a k).val+1 ∧ (a k).val+1≤2*R+2
    omega
  have mem (u : BoxVertex (R+2)) : u∈U ↔ ∀ k, 1≤(u k).val ∧ (u k).val≤1+2*(R+1) :=
    mem_offsetCubeVertices (r:=R+1) (R:=R+2) (fun _ => 1) (fun _ => by omega) u
  have inside : (boxGraph (R+2)).src e∈U ∧ (boxGraph (R+2)).dst e∈U := by
    rw [mem,mem]
    rcases ends with hs | hd
    · constructor
      · intro k
        have near := read _ hs k
        omega
      · intro k
        have near := read _ hs k
        change 2≤(e.val.2 k).val ∧ (e.val.2 k).val≤2*R+2 at near
        rw [boxGraph_dst_val]
        split <;> omega
    · constructor
      · intro k
        have near := read _ hd k
        rw [boxGraph_dst_val] at near
        change 1≤(e.val.2 k).val ∧ (e.val.2 k).val≤1+2*(R+1)
        split at near <;> omega
      · intro k
        have near := read _ hd k
        omega
  have he : e∈internalEdges (boxGraph (R+2)) U := by
    simp only [internalEdges,Finset.mem_filter,Finset.mem_univ,true_and]
    exact inside
  rw [show internalEdges (boxGraph (R+2)) U=Finset.univ.map j.edge from
    internalEdges_offsetCube (r:=R+1) (R:=R+2) (fun _ => 1) (fun _ => by omega)] at he
  obtain ⟨b,_,eq⟩ := Finset.mem_map.mp he
  exact ⟨b,eq⟩

private theorem cubeWiredShell_covers_incident (R : ℕ) (e : BoxBond (R+2)) :
    let H := (boxGraph (R+2)).collapseBoundary (·∈cubeBoundary (R+2))
    let i := cubeIntoWiredShell (R+1)
    H.src e∈(cubeInterior R).map i.vertex ∨ H.dst e∈(cubeInterior R).map i.vertex →
      e∈Set.range i.edge := by
  intro H i ends
  let j := cubeShellEmbedding (R+1)
  apply cubeShell_covers_incident R e
  rcases ends with hs | hd
  · obtain ⟨u,hu,eq⟩ := Finset.mem_map.mp hs
    have read : boundaryVertex (·∈cubeBoundary (R+2)) (j.vertex u)=
        boundaryVertex (·∈cubeBoundary (R+2)) ((boxGraph (R+2)).src e) := eq
    exact .inl (Finset.mem_map.mpr ⟨u,hu,(eq_of_boundaryEq_interior
      (cubeShellEmbedding_interior (R+1) u) read.symm).symm⟩)
  · obtain ⟨u,hu,eq⟩ := Finset.mem_map.mp hd
    have read : boundaryVertex (·∈cubeBoundary (R+2)) (j.vertex u)=
        boundaryVertex (·∈cubeBoundary (R+2)) ((boxGraph (R+2)).dst e) := eq
    exact .inr (Finset.mem_map.mpr ⟨u,hu,(eq_of_boundaryEq_interior
      (cubeShellEmbedding_interior (R+1) u) read.symm).symm⟩)

private theorem wiredBoundaryCorrelation_le_exit_of_cut {V E : Type*} [Fintype V] [Fintype E]
    (G : Graph V E) (B : Finset V) (x : E → ℝ) (hx : ∀ e, 0≤x e ∧ x e≤1) (u : V)
    (S : Finset (BoundaryVertex (·∈B))) (root : boundaryVertex (·∈B) u∈S) (outside : (.inl ())∉S) :
    wiredBoundaryCorrelation G B x u≤
      ∑ e, exitWeight (G.collapseBoundary (·∈B)) x S (boundaryVertex (·∈B) u) e := by
  let H := G.collapseBoundary (·∈B)
  let a := boundaryVertex (·∈B) u
  let b : BoundaryVertex (·∈B) := .inl ()
  calc
    _ ≤ _ := sourceCorrelation_le_first_exit H x (fun e => (hx e).1) S root outside
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      change (if Crosses H S j.1 j.2.1 j.2.2 then
        x j.1*sourceCorrelationOn H x (internalEdges H S) a j.2.1*sourceCorrelation H x j.2.2 b else 0)
          ≤exitWeight H x S a j
      by_cases hit : Crosses H S j.1 j.2.1 j.2.2
      · simp only [exitWeight,hit,ite_true]
        exact mul_le_of_le_one_right
          (mul_nonneg (hx j.1).1 (sourceCorrelationOn_nonneg H x (fun e => (hx e).1) (internalEdges H S) a j.2.1))
          (sourceCorrelation_le_one H x hx j.2.2 b)
      · simp [exitWeight,hit]

private theorem wiredBoundaryCorrelation_le_sourceExit {V E W F : Type*}
    [Fintype V] [Fintype E] [Fintype W] [Fintype F] (G : Graph V E) (B : Finset V)
    (Q : Graph W F) (i : Q.Embedding (G.collapseBoundary (·∈B)))
    (x : E → ℝ) (hx : ∀ e, 0≤x e ∧ x e≤1) (u : V) (w : W) (S : Finset W)
    (rootEq : i.vertex w=boundaryVertex (·∈B) u) (root : w∈S)
    (outside : (.inl ())∉S.map i.vertex)
    (cover : ∀ e, (G.collapseBoundary (·∈B)).src e∈S.map i.vertex ∨
      (G.collapseBoundary (·∈B)).dst e∈S.map i.vertex → e∈Set.range i.edge) :
    wiredBoundaryCorrelation G B x u≤∑ j, exitWeight Q (x ∘ i.edge) S w j := by
  have bound := wiredBoundaryCorrelation_le_exit_of_cut G B x hx u (S.map i.vertex)
    (rootEq ▸ Finset.mem_map_of_mem i.vertex root) outside
  rw [← rootEq] at bound
  exact bound.trans_eq (i.sum_exitWeight_map x S w cover)

theorem cubePlusMagnetization_le_exitCoefficient {K : ℝ} (hK : 0<K) (R : ℕ) :
    cubePlusMagnetization K (R+1)≤cubeExitCoefficient (Real.tanh K) R := by
  let i := cubeIntoWiredShell (R+1)
  let x := Real.tanh K
  let a (_ : BoxBond (R+2)) := x
  have xn : 0≤x := (native_xi_positive_tanh hK).le
  have x₁ : x≤1 := (Real.tanh_lt_one K).le
  have rootMem : cubeCenter (R+1)∈cubeInterior R :=
    (mem_cubeInterior (cubeCenter (R+1))).mpr (fun k => by change 1≤R+1 ∧ R+1≤2*R+1; omega)
  have outside : (.inl ())∉(cubeInterior R).map i.vertex := by
    intro hit
    obtain ⟨u,_,eq⟩ := Finset.mem_map.mp hit
    change boundaryVertex (·∈cubeBoundary (R+2)) ((cubeShellEmbedding (R+1)).vertex u)=.inl () at eq
    rw [boundaryVertex_eq_free (cubeShellEmbedding_interior (R+1) u)] at eq
    cases eq
  have rootEq : i.vertex (cubeCenter (R+1))=boundaryVertex (·∈cubeBoundary (R+2)) (cubeCenter (R+2)) := by
    change boundaryVertex (·∈cubeBoundary (R+2)) ((cubeShellEmbedding (R+1)).vertex (cubeCenter (R+1)))=_
    rw [cubeShellEmbedding_center]
  have cut := wiredBoundaryCorrelation_le_sourceExit (boxGraph (R+2)) (cubeBoundary (R+2))
    (boxGraph (R+1)) i a (fun _ => ⟨xn,x₁⟩) (cubeCenter (R+2)) (cubeCenter (R+1))
    (cubeInterior R) rootEq rootMem outside (cubeWiredShell_covers_incident R)
  exact cut.trans_eq (cubeExitCoefficient_eq_exitWeight x R)

private theorem cubeVariableInterior_eq (R : ℕ) :
    variableInterior (cubeBoundary (R+1))=cubeInterior R := by
  ext u
  rw [mem_variableInterior,cubeBoundary_not_mem,mem_cubeInterior]
  constructor <;> intro h j <;> have := h j <;> omega

set_option maxHeartbeats 1000000 in
theorem cubePlusMagnetization_antitone_radius {K : ℝ} (hK : 0<K) :
    Antitone (cubePlusMagnetization K) := by
  apply antitone_nat_of_succ_le
  intro r
  let S := variableInterior (cubeBoundary (r+1))
  let T := variableInterior (cubeBoundary (r+2))
  let i := cubeShellEmbedding (r+1)
  let u : ↥S := ⟨cubeCenter (r+1),(mem_variableInterior _ _).mpr (cubeCenter_not_mem_boundary (by omega))⟩
  have sub : S.map i.vertex⊆T := by
    intro x hit
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hit
    apply (mem_variableInterior _ _).mpr
    exact cubeShellEmbedding_interior (r+1) v
  have incident (e : BoxBond (r+2)) :
      (boxGraph (r+2)).src e∈S.map i.vertex ∨ (boxGraph (r+2)).dst e∈S.map i.vertex → e∈Set.range i.edge := by
    have read : S=cubeInterior r := cubeVariableInterior_eq r
    rw [read]
    exact cubeShell_covers_incident r e
  have mean := conditionalCenterMean_allPlus_of_incident_embedding (boxGraph (r+1)) (boxGraph (r+2))
    S i.vertex i.edge (fun _ => K) (fun _ => K) (fun _ => rfl)
    (fun e => Or.inl ⟨i.src_eq e,i.dst_eq e⟩) incident u
  let a := mapInteriorVerts i.vertex S u
  have v : (⟨a.val,sub a.property⟩ : ↥T) =
      ⟨cubeCenter (r+2),(mem_variableInterior _ _).mpr (cubeCenter_not_mem_boundary (by omega))⟩ :=
    Subtype.ext (cubeShellEmbedding_center (r+1))
  have large := conditionalCenterMean_plus_le_of_subset (boxGraph (r+2)) (S.map i.vertex) T sub
     (fun _ => K) (fun _ => hK.le) a
  rw [v] at large
  rw [cubePlusMagnetization_eq_ising_plus hK (r+1),cubePlusMagnetization_eq_ising_plus hK r]
  exact large.trans_eq mean

theorem cubePlusMagnetization_tendsto_inf {K : ℝ} (hK : 0<K) :
    Filter.Tendsto (cubePlusMagnetization K) Filter.atTop (𝓝 (⨅ r : ℕ, cubePlusMagnetization K r)) := by
  apply tendsto_atTop_ciInf (cubePlusMagnetization_antitone_radius hK)
  refine ⟨0,?_⟩
  rintro _ ⟨r,rfl⟩
  exact cubePlusMagnetization_nonneg hK r

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreeWiredCut

-- P1 SOURCE PaperA.RelayChamberThreeWitness block
/-
module

public import PaperA.RelayChamberThreePinched
public import PaperA.RelayChamberWindTags
public import PaperA.RelayFKFiniteEnergy
public import PaperA.IsingStaticClosingBond

/-! The three-dimensional pinched chamber witness and both fixed-source
tag weights, conditional on free rectangle port-to-port probabilities. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.Ising PaperA.Ising.StaticWinding
open PaperA.Relay.Tube (PinchedIndex pinchedChamberCount pinchedNext pinchedLast pinchedFirst pinchedNext_last)

variable {L R : ℕ}

def chamberIntoPinched (d : Axis) (port : BoxVertex R) (j : PinchedIndex L R) :
    (rectangleGraph (chamberTop d j)).Embedding (pinchedGraph3 (L:=L) d port) where
  vertex := ⟨fun x => ⟨j,x⟩,fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩
  edge := ⟨fun b => .inr ⟨j,b⟩,fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2⟩
  src_eq _ := rfl
  dst_eq _ := rfl

def pinchedWitness3 (d : Axis) (port : BoxVertex R)
    (ω : Finset (PinchedBond3 (L:=L) (R:=R) d)) : Prop :=
  (∀ j : PinchedIndex L R, Reach (rectangleGraph (chamberTop d j))
    ((chamberIntoPinched d port j).restrict ω) (chamberPort d port j false) (chamberPort d port j true)) ∧
  (∀ j, Sum.inl j ∈ ω)

theorem pinchedWitness3_mono {d : Axis} {port : BoxVertex R} {A B : Finset (PinchedBond3 (L:=L) (R:=R) d)}
    (incl : A ⊆ B) (h : pinchedWitness3 d port A) : pinchedWitness3 d port B := by
  refine ⟨fun j => ?_,fun j => incl (h.2 j)⟩
  exact reach_mono _ (fun b hb => (Graph.Embedding.mem_restrict _ _ _).mpr
    (incl ((Graph.Embedding.mem_restrict _ _ _).mp hb))) (h.1 j)

def closingCut3 (d : Axis) (hn : 0 < pinchedChamberCount L R) : PinchedBond3 (L:=L) (R:=R) d :=
  .inl (pinchedLast hn)

def pinchedWind3 (d : Axis) (port : BoxVertex R) (hn : 0 < pinchedChamberCount L R) :
    cycles (pinchedGraph3 (L:=L) d port) Finset.univ →ₗ[Bit] Bit :=
  (LinearMap.proj (R:=Bit) (φ:=fun _ : PinchedBond3 (L:=L) (R:=R) d => Bit)
    (closingCut3 d hn)).comp (cycles (pinchedGraph3 d port) Finset.univ).subtype

theorem pinchedWitness3_reach_before_close {d : Axis} {port : BoxVertex R}
    (hn : 0 < pinchedChamberCount L R) {ω : Finset (PinchedBond3 (L:=L) (R:=R) d)}
    (W : pinchedWitness3 d port ω) :
    let G := pinchedGraph3 (L:=L) d port
    let e := closingCut3 d hn
    Reach G (ω.erase e) (G.dst e) (G.src e) := by
  intro G e
  let S := ω.erase e
  have localRoute (j : PinchedIndex L R) :
      Reach G S ⟨j,chamberPort d port j false⟩ ⟨j,chamberPort d port j true⟩ := by
    let f := chamberIntoPinched d port j
    apply reach_restrict_image f S
    apply reach_mono _ _ (W.1 j)
    intro b hb
    exact (f.mem_restrict _ _).mpr (Finset.mem_erase.mpr
      ⟨by change Sum.inr _ ≠ Sum.inl _; simp, (f.mem_restrict _ _).mp hb⟩)
  have route (k : ℕ) (hk : k < pinchedChamberCount L R) :
      Reach G S ⟨pinchedFirst hn,chamberPort d port (pinchedFirst hn) false⟩
        ⟨⟨k,hk⟩,chamberPort d port ⟨k,hk⟩ false⟩ := by
    induction k with
    | zero => exact .refl
    | succ k ih =>
      let j : PinchedIndex L R := ⟨k,by omega⟩
      let a : PinchedBond3 (L:=L) (R:=R) d := .inl j
      have next : pinchedNext j = ⟨k+1,hk⟩ := by simp [pinchedNext,j,hk]
      have different : a ≠ e := by
        intro same
        have atLast := congrArg Fin.val (Sum.inl.inj same)
        change k = pinchedChamberCount L R-1 at atLast
        omega
      refine ((ih j.isLt).trans (localRoute j)).tail
        ⟨a,Finset.mem_erase.mpr ⟨different,W.2 j⟩,Or.inl ⟨rfl,?_⟩⟩
      change (⟨pinchedNext j,chamberPort d port (pinchedNext j) false⟩ :
        PinchedVertex3 (L:=L) (R:=R) d) = _
      rw [next]
  change Reach G S ⟨pinchedNext (pinchedLast hn),chamberPort d port (pinchedNext (pinchedLast hn)) false⟩
    ⟨pinchedLast hn,chamberPort d port (pinchedLast hn) true⟩
  rw [pinchedNext_last]
  exact (route (pinchedLast hn).val (pinchedLast hn).isLt).trans (localRoute _)

theorem pinchedWitness3_supplies_odd_cycle {d : Axis} {port : BoxVertex R}
    (hn : 0 < pinchedChamberCount L R) {ω : Finset (PinchedBond3 (L:=L) (R:=R) d)}
    (W : pinchedWitness3 d port ω) :
    ∃ s : cycles (pinchedGraph3 (L:=L) d port) Finset.univ,
      s.val ∈ openSpace ω ∧ pinchedWind3 d port hn s = 1 := by
  let G := pinchedGraph3 (L:=L) d port
  let e := closingCut3 d hn
  obtain ⟨P,S,hP,path⟩ := (pinchedWitness3_reach_before_close hn W).exists_simplePath
  have fresh : e ∉ P := fun on => Finset.notMem_erase e ω (hP on)
  have edgeSum : edgeBits (insert e P) = edgeBits ({e} : Finset _) + edgeBits P := by
    funext a
    by_cases same : a=e
    · subst a
      simp [edgeBits,fresh]
    · simp [edgeBits,same]
  have cyclic : (incident G).mulVecLin (edgeBits (insert e P)) = 0 := by
    rw [edgeSum,map_add,boundary_singleton,path.boundary]
    have same : twoSource (G.src e) (G.dst e) = twoSource (G.dst e) (G.src e) := by
      unfold twoSource
      exact add_comm _ _
    rw [same,ZModModule.add_self]
  let C : cycles G Finset.univ := ⟨edgeBits (insert e P),cyclic,fun a off => (off (Finset.mem_univ _)).elim⟩
  have incl : insert e P ⊆ ω := Finset.insert_subset (W.2 (pinchedLast hn)) (hP.trans (Finset.erase_subset _ _))
  refine ⟨C,fun a off => ?_,?_⟩
  · simp [C,edgeBits,show a ∉ insert e P from fun on => off (incl on)]
  · change edgeBits (insert e P) e = 1
    simp [edgeBits]

theorem pinchedWitness3_fk_ge_of_floors (d : Axis) (port : BoxVertex R) {x : ℝ}
    (q : PinchedIndex L R → ℝ)
    (hx : 0 ≤ x) (hx₁ : x ≤ 1) (hq : ∀ j, 0 ≤ q j)
    (ports : ∀ j : PinchedIndex L R, q j ≤ graphEvent (rectangleGraph (chamberTop d j))
      (bondFromActivity (fun _ => x)) (fun ω => Reach (rectangleGraph (chamberTop d j)) ω
        (chamberPort d port j false) (chamberPort d port j true))) :
    (∏ j, q j)*x^(pinchedChamberCount L R) ≤
      graphEvent (pinchedGraph3 (L:=L) d port) (bondFromActivity (fun _ => x)) (pinchedWitness3 d port) := by
  let G := pinchedGraph3 (L:=L) d port
  let p : PinchedBond3 (L:=L) (R:=R) d → ℝ := bondFromActivity (fun _ => x)
  have hp := bondFromActivity_mem (fun _ : PinchedBond3 (L:=L) (R:=R) d => x) (fun _ => ⟨hx,hx₁⟩)
  let A (t : PinchedIndex L R ⊕ PinchedIndex L R) (ω : Finset (PinchedBond3 (L:=L) (R:=R) d)) : Prop :=
    match t with
    | .inl j => Reach (rectangleGraph (chamberTop d j)) ((chamberIntoPinched d port j).restrict ω)
        (chamberPort d port j false) (chamberPort d port j true)
    | .inr j => Sum.inl j ∈ ω
  let lower (t : PinchedIndex L R ⊕ PinchedIndex L R) : ℝ := t.elim q (fun _ => x)
  have localMass (j : PinchedIndex L R) : q j ≤ graphEvent G p (A (.inl j)) := by
    have read := graphEvent_restrict_ge (chamberIntoPinched d port j) hp
      (fun ω => Reach (rectangleGraph (chamberTop d j)) ω (chamberPort d port j false) (chamberPort d port j true))
      (fun ω η sub => reach_mono _ sub)
    exact (ports j).trans read
  have cutMass (j : PinchedIndex L R) : x ≤ graphEvent G p (A (.inr j)) := by
    have cap := graphEvent_occupied_ge_two_vertex G hp (.inl j)
    have eq : p (.inl j)/(2-p (.inl j)) = x := by
      have positive : 0 < 2-p (.inl j) := by linarith [(hp (.inl j)).2]
      apply (div_eq_iff positive.ne').mpr
      change 2*x/(1+x)=x*(2-2*x/(1+x))
      field_simp
      ring
    rwa [eq] at cap
  have every (t : PinchedIndex L R ⊕ PinchedIndex L R) : lower t ≤ graphEvent G p (A t) := by
    cases t with
    | inl j => exact localMass j
    | inr j => exact cutMass j
  have growing (t) (ω η : Finset (PinchedBond3 (L:=L) (R:=R) d)) (h : ω ⊆ η) : A t ω → A t η := by
    cases t with
    | inl j =>
      let f := chamberIntoPinched d port j
      exact reach_mono _ (fun b hb => (f.mem_restrict _ _).mpr (h ((f.mem_restrict _ _).mp hb)))
    | inr j => exact fun hm => h hm
  have product : (∏ t, lower t) = (∏ j, q j)*x^(pinchedChamberCount L R) := by
    simp [lower,Fintype.prod_sum_type]
  have event : (fun ω => ∀ t ∈ Finset.univ, A t ω) = pinchedWitness3 d port := by
    funext ω
    apply propext
    simp [A,pinchedWitness3,Sum.forall]
  rw [← product,← event]
  have nonneg (t) : 0 ≤ lower t := by
    cases t with
    | inl j => exact hq j
    | inr j => exact hx
  exact (Finset.prod_le_prod₀ (fun t _ => nonneg t) (fun t _ => every t)).trans
    (graphEvent_all_ge_prod G hp Finset.univ A growing)

theorem pinchedWitness3_fk_ge (d : Axis) (port : BoxVertex R) {x q : ℝ}
    (hx : 0 ≤ x) (hx₁ : x ≤ 1) (hq : 0 ≤ q)
    (ports : ∀ j : PinchedIndex L R, q ≤ graphEvent (rectangleGraph (chamberTop d j))
      (bondFromActivity (fun _ => x)) (fun ω => Reach (rectangleGraph (chamberTop d j)) ω
        (chamberPort d port j false) (chamberPort d port j true))) :
    q^(pinchedChamberCount L R)*x^(pinchedChamberCount L R) ≤
      graphEvent (pinchedGraph3 (L:=L) d port) (bondFromActivity (fun _ => x)) (pinchedWitness3 d port) := by
  simpa using pinchedWitness3_fk_ge_of_floors d port (fun _ => q) hx hx₁ (fun _ => hq) ports

theorem pinchedWitness3_fixedSource_tags (d : Axis) (port : BoxVertex R)
    (hn : 0 < pinchedChamberCount L R) {w q : ℝ} (hw : 0 < w) (hq : 0 < q)
    (ports : ∀ j : PinchedIndex L R, q ≤ graphEvent (rectangleGraph (chamberTop d j))
      (bondFromActivity (fun _ => Real.exp (-w))) (fun ω => Reach (rectangleGraph (chamberTop d j)) ω
        (chamberPort d port j false) (chamberPort d port j true)))
    (b : Bits (PinchedBond3 (L:=L) (R:=R) d)) (t : Bit) :
    let G := pinchedGraph3 (L:=L) d port
    let pStar := q^(pinchedChamberCount L R)*(Real.exp (-w))^(pinchedChamberCount L R)
    let tag := chamberSourceEventMass G b w (fun s _ => pinchedWind3 d port hn s = t)
    let joint := chamberSourceEventMass G b w (fun s ω => pinchedWitness3 d port ω ∧ pinchedWind3 d port hn s = t)
    pStar/2 ≤ tag ∧ pStar/2 ≤ joint/tag := by
  have hx := Real.exp_pos (-w)
  exact chamberSource_tag_and_conditional_witness_ge (pinchedGraph3 d port) b hw (pinchedWind3 d port hn)
    (pinchedWitness3 d port) (fun _ _ => pinchedWitness3_mono)
    (fun _ => pinchedWitness3_supplies_odd_cycle hn)
    (mul_pos (pow_pos hq _) (pow_pos hx _))
    (pinchedWitness3_fk_ge d port hx.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le)) hq.le ports) t

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreeWitness

-- P1 SOURCE PaperA.RelayChamberThreeWitnessBridge block
/-
module

public import PaperA.RelayChamberThreeTubeDraw
public import PaperA.RelayChamberThreeBridgeEnergy

/-! The two witness-conditioned tube draws are the input to the native
plaquette bridge energy estimate. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical BigOperators Fin.NatCast
open PaperA.Cubical PaperA.FK PaperA.Ising PaperA.Relay.Tube PaperA.Relay.Current PaperA.Relay

variable {L R : ℕ} [NeZero L] {d : Axis}

structure AdjacentBridge3 (L R : ℕ) (d : Axis) where
  station : Axis
  transverse : station≠d
  gap : ℕ
  separated : 2*R<gap
  spacing : gap+2*R ≤ 10*R+1
  room : 10*R+2<L
  positive : 0 < R
  port : BoxVertex R
  count : 0 < pinchedChamberCount L R

namespace AdjacentBridge3

variable (A : AdjacentBridge3 L R d)

def pair : PinchedPair3 L R d :=
  PinchedPair3.adjacent d A.station (by have := A.room; omega) A.port A.port A.transverse A.gap
    (by have := A.room; have := A.spacing; omega) A.separated

def cylinder : Axis → Arc L :=
  adjacentCylinderBox3 (R:=R) A.station A.gap (by have := A.spacing; have := A.room; omega)

theorem cylinder_width (i : Axis) : (A.cylinder i).width ≤ 10*R+1 := by
  change (if i=A.station then A.gap+2*R else 2*R) ≤ _
  split
  · exact A.spacing
  · omega

def occupiedWitness (ω : Finset (Bond L)) : Prop :=
  pinchedWitness3 d A.port (A.pair.leftTube.embed.restrict ω) ∧
    pinchedWitness3 d A.port (A.pair.rightTube.embed.restrict ω)

def supports : Finset (Finset (Bond L)) :=
  Finset.univ.filter A.occupiedWitness

theorem mem_supports (ω : Finset (Bond L)) : ω ∈ A.supports ↔ A.occupiedWitness ω := by
  exact ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩

theorem restrict_image_sub {V E : Type*} [Fintype E] {G : Graph V E}
    (j : G.Embedding (graph L)) (ω : Finset (Bond L)) :
    (j.restrict ω).map j.edge ⊆ ω := by
  intro e h
  obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp h
  exact (Graph.Embedding.mem_restrict _ _ _).mp hb

theorem leftEdge_eq :
    A.pair.leftTube.embed.edge = (pinchedEmbedding3 d (by have := A.room; omega) A.port).edge := by
  apply Function.Embedding.ext
  intro e
  change translateBond3 0 (pinchedBond3 d _ A.port e)=pinchedBond3 d _ A.port e
  refine Prod.ext ?_ ?_
  · rfl
  · funext i
    exact add_zero _

theorem rightEdge_eq :
    A.pair.rightTube.embed.edge = (pinchedEmbedding3 d (by have := A.room; omega) A.port).edge.trans
      (translateBond3 (Pi.single A.station (A.gap : Fin L))) := rfl

def walkWitness (ω : Finset (Bond L)) (h : ω ∈ A.supports) :
    CylinderBridgeWalkWitness3 d A.cylinder R ω
      ((A.pair.leftTube.embed.restrict ω).map A.pair.leftTube.embed.edge)
      ((A.pair.rightTube.embed.restrict ω).map A.pair.rightTube.embed.edge) := by
  obtain ⟨h₀,h₁⟩ := (A.mem_supports ω).mp h
  let j₀ := A.pair.leftTube.embed
  let j₁ := A.pair.rightTube.embed
  have open₀ := restrict_image_sub j₀ ω
  have open₁ := restrict_image_sub j₁ ω
  change CylinderBridgeWalkWitness3 d A.cylinder R ω ((j₀.restrict ω).map j₀.edge)
    ((j₁.restrict ω).map j₁.edge)
  have eq₀ : (j₀.restrict ω).map j₀.edge =
      (j₀.restrict ω).map (pinchedEmbedding3 d (by have := A.room; omega) A.port).edge :=
    congrArg (fun e => (j₀.restrict ω).map e) A.leftEdge_eq
  have eq₁ : (j₁.restrict ω).map j₁.edge =
      ((j₁.restrict ω).map (pinchedEmbedding3 d (by have := A.room; omega) A.port).edge).map
        (translateBond3 (Pi.single A.station (A.gap : Fin L))) :=
    (congrArg (fun e => (j₁.restrict ω).map e) A.rightEdge_eq).trans (Finset.map_map _ _ _).symm
  rw [eq₀] at open₀
  rw [eq₁] at open₁
  rw [eq₀,eq₁]
  exact Classical.choice (nativePinchedBridge_between3_with_walks d A.station A.gap A.room A.positive
    A.spacing A.port A.count h₀ h₁ ω open₀ open₁)

def bridge (ω : Finset (Bond L)) (h : ω ∈ A.supports) :
    Σ E : Finset (Bond L), CylinderBridgeWord d A.cylinder R ω E :=
  let W := A.walkWitness ω h
  ⟨pairWalkMask W.leftWalk W.rightWalk,W.render⟩

def word (ω : Finset (Bond L)) : List (Plaquette L) :=
  globalBridgeWord3 A.supports A.bridge ω

theorem word_mask (ω : Finset (Bond L)) (h : ω ∈ A.supports) :
    let W := A.walkWitness ω h
    plaquetteMask3 (A.word ω)=pairWalkMask W.leftWalk W.rightWalk := by
  intro W
  rw [word,globalBridgeWord3,dite_eq_left h]
  exact W.render.fills

def inputs : Finset (Syndrome L × Finset (Bond L)) :=
  Finset.univ.filter fun p => p.2 ∈ A.supports

theorem inputs_valid {p : Syndrome L × Finset (Bond L)} (h : p∈A.inputs) : p.2∈A.supports :=
  (Finset.mem_filter.mp h).2

def draw (w : ℝ) (s : Syndrome L) (ω : Finset (Bond L)) : ℝ :=
  A.pair.draw A.count (Real.exp (-w)) s ω

omit [NeZero L] in
theorem free_witness_ge_of_ports {w q : ℝ} (hw : 0 < w) (hq : 0 < q)
    (ports : ∀ j : PinchedIndex L R, q ≤ graphEvent (rectangleGraph (chamberTop d j))
      (bondFromActivity (fun _ => Real.exp (-w))) (fun ω => Reach (rectangleGraph (chamberTop d j)) ω
        (chamberPort d A.port j false) (chamberPort d A.port j true))) :
    q^(pinchedChamberCount L R)*(Real.exp (-w))^(pinchedChamberCount L R) ≤
      graphEvent (pinchedGraph3 (L:=L) d A.port) (parameter (fun _ => w)) (pinchedWitness3 d A.port) := by
  have hx := Real.exp_pos (-w)
  exact pinchedWitness3_fk_ge d A.port hx.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le)) hq.le ports

theorem draw_sum {w pStar : ℝ} (hw : 0 < w) (positive : 0 < pStar)
    (free : pStar ≤ graphEvent (pinchedGraph3 (L:=L) d A.port) (parameter (fun _ => w))
      (pinchedWitness3 d A.port)) :
    (∑ p : Syndrome L × Finset (Bond L), A.draw w p.1 p.2)=1 := by
  have half : 0 < pStar/2 := div_pos positive (by norm_num)
  exact A.pair.draw_sum A.count (Real.exp_pos _)
    (fun k => half.trans_le (A.pair.leftTube.rowWitnessProbability_ge A.count hw positive free _))
    (fun k => half.trans_le (A.pair.rightTube.rowWitnessProbability_ge A.count hw positive free _))

theorem draw_zero_off_inputs {w pStar : ℝ} (hw : 0 < w) (positive : 0 < pStar)
    (free : pStar ≤ graphEvent (pinchedGraph3 (L:=L) d A.port) (parameter (fun _ => w))
      (pinchedWitness3 d A.port))
    {p : Syndrome L × Finset (Bond L)} (no : p ∉ A.inputs) : A.draw w p.1 p.2=0 := by
  have bounds := A.pair.draw_density A.count hw positive free free p.1 p.2
  apply le_antisymm _ bounds.1
  apply le_of_not_gt
  intro pos
  have half : 0 < pStar/2 := div_pos positive (by norm_num)
  have ws := A.pair.draw_positive_witness A.count (Real.exp_pos (-w))
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le)) p.1 p.2
    (half.trans_le (A.pair.leftTube.rowWitnessProbability_ge A.count hw positive free _))
    (half.trans_le (A.pair.rightTube.rowWitnessProbability_ge A.count hw positive free _)) pos
  exact no (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(A.mem_supports _).mpr ⟨ws.1,ws.2.1⟩⟩)

theorem draw_energy {w g pStar : ℝ} (hw : 0 < w) (hg : 0 < g) (positive : 0 < pStar)
    (free : pStar ≤ graphEvent (pinchedGraph3 (L:=L) d A.port) (parameter (fun _ => w))
      (pinchedWitness3 d A.port))
    (base : FillingSection L) (χ : SecondHomology L →ₗ[Bit] Bit)
    (rate : Syndrome L → Plaquette L → ℝ) (floor : ∀ s a, g ≤ rate s a)
    (balance : ∀ s a, syndromeMass w (jump s a)*rate (jump s a) a = syndromeMass w s*rate s a)
    (f : Syndrome L → ℝ) :
    let M := signedSystem base χ w rate (fun s a => hg.le.trans (floor s a)) balance
    let N : ℕ := 135*L^8
    let H : ℝ := (2/pStar)^2
    let cost := (bridgeRecordBound3 L R : ℝ)*(H/(Real.exp (-w))^(45*bridgeContainerBound R))
    (∑ p : Syndrome L × Finset (Bond L),
      A.draw w p.1 p.2 * (f p.1 - scanSign base χ p.1 (A.word p.2)*f (runPlaquettes p.1 (A.word p.2)))^2) ≤
      (2*(N:ℝ)^2*cost/g)*M.energy f := by
  intro M N H cost
  rw [← Finset.sum_subset (Finset.subset_univ A.inputs)]
  · exact cylinderBridge_energy A.room (fun i _ => A.cylinder_width i) hw.le hg base χ rate floor balance
      A.supports A.bridge A.inputs (fun _ => A.inputs_valid) (fun p => A.draw w p.1 p.2)
      (fun p _ => (A.pair.draw_density A.count hw positive free free p.1 p.2).1) H (sq_nonneg _)
      (fun p _ => (A.pair.draw_density A.count hw positive free free p.1 p.2).2) f
  · intro p _ none
    rw [A.draw_zero_off_inputs hw positive free none,zero_mul]

end AdjacentBridge3

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreeWitnessBridge

-- P1 SOURCE PaperA.RelayChamberThreeWitnessComparison block
/-
module

public import PaperA.RelayChamberThreeWitnessKeyLaw
public import PaperA.RelayChamberThreeBridgeScaling
public import PaperA.RelayChamberThreePortCosts

/-! Replace the two sampled endpoint values by the conditional label
readout, using the native syndrome law for both error terms. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus.AdjacentBridge3

noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.Ising PaperA.ThermalFrame PaperA.Relay.Tube PaperA.Relay

variable {L R : ℕ} [NeZero L] {d : Axis}
variable (A : AdjacentBridge3 L R d)

private theorem syndromeJoint_test (w : ℝ) (F : Syndrome L → ℝ) :
    (∑ p : Syndrome L × Finset (Bond L), syndromeJoint (Real.exp (-w)) p.1 p.2 * F p.1) =
      ∑ s : Syndrome L, syndromeMass w s * F s := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro s _
  dsimp only
  rw [← Finset.sum_mul,syndromeJoint_firstMarginal]

theorem draw_test_le {w pStar : ℝ} (hw : 0 < w) (positive : 0 < pStar)
    (free : pStar ≤ graphEvent (pinchedGraph3 (L:=L) d A.port) (parameter (fun _ => w))
      (pinchedWitness3 d A.port)) (F : Syndrome L → ℝ) (nonneg : ∀ s, 0≤F s) :
    (∑ p : Syndrome L × Finset (Bond L), A.draw w p.1 p.2 * F p.1) ≤
      (2/pStar)^2 * ∑ s, syndromeMass w s * F s := by
  calc
    _ ≤ ∑ p : Syndrome L × Finset (Bond L), ((2/pStar)^2 * syndromeJoint (Real.exp (-w)) p.1 p.2)*F p.1 :=
      Finset.sum_le_sum fun p _ =>
        mul_le_mul_of_nonneg_right (A.pair.draw_density A.count hw positive free free p.1 p.2).2 (nonneg _)
    _ = _ := by
      simp only [mul_assoc,← Finset.mul_sum]
      rw [syndromeJoint_test]

theorem output_test_le {w pStar : ℝ} (hw : 0 < w) (positive : 0 < pStar)
    (free : pStar ≤ graphEvent (pinchedGraph3 (L:=L) d A.port) (parameter (fun _ => w))
      (pinchedWitness3 d A.port)) (F : Syndrome L → ℝ) (nonneg : ∀ s, 0≤F s) :
    (∑ p : Syndrome L × Finset (Bond L), A.draw w p.1 p.2 * F (runPlaquettes p.1 (A.word p.2))) ≤
      (2/pStar)^2 * ∑ s, syndromeMass w s * F s := by
  have move (p : Syndrome L × Finset (Bond L)) : (A.endTransport p).1=runPlaquettes p.1 (A.word p.2) :=
    congrArg Prod.fst (A.endTransport_native p.1 p.2)
  calc
    _ = ∑ p : Syndrome L × Finset (Bond L), A.outputDraw w p * F p.1 := by
      rw [← Equiv.sum_comp A.endTransport (fun p => A.outputDraw w p*F p.1)]
      apply Finset.sum_congr rfl
      intro p _
      change _ = A.draw w (A.endTransport.symm (A.endTransport p)).1
        (A.endTransport.symm (A.endTransport p)).2 * F (A.endTransport p).1
      rw [Equiv.symm_apply_apply,move]
    _ ≤ ∑ p : Syndrome L × Finset (Bond L), ((2/pStar)^2 * syndromeJoint (Real.exp (-w)) p.1 p.2)*F p.1 :=
      Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (A.outputDraw_density hw positive free p).2 (nonneg _)
    _ = _ := by
      simp only [mul_assoc,← Finset.mul_sum]
      rw [syndromeJoint_test]

theorem bridgeDifference_replace_endpoints {w pStar : ℝ} (hw : 0 < w) (positive : 0 < pStar)
    (free : pStar ≤ graphEvent (pinchedGraph3 (L:=L) d A.port) (parameter (fun _ => w))
      (pinchedWitness3 d A.port))
    (base : FillingSection L) (χ : SecondHomology L →ₗ[Bit] Bit) (F f : Syndrome L → ℝ) :
    A.bridgeDifference w base χ F ≤ 3*A.bridgeDifference w base χ f +
      6*(2/pStar)^2 * ∑ s, syndromeMass w s * (F s-f s)^2 := by
  let T := Syndrome L × Finset (Bond L)
  let H := (2/pStar)^2
  let μ (p : T) := A.draw w p.1 p.2
  let finish (p : T) := runPlaquettes p.1 (A.word p.2)
  let sign (p : T) := scanSign base χ p.1 (A.word p.2)
  let err (s : Syndrome L) := (F s-f s)^2
  let V := ∑ s, syndromeMass w s * err s
  have first : (∑ p, μ p*err p.1) ≤ H*V := A.draw_test_le hw positive free err (fun _ => sq_nonneg _)
  have last : (∑ p, μ p*err (finish p)) ≤ H*V := A.output_test_le hw positive free err (fun _ => sq_nonneg _)
  have step (p : T) :
      (F p.1-sign p*F (finish p))^2 ≤
        3*(err p.1+(f p.1-sign p*f (finish p))^2+err (finish p)) := by
    have unit : (sign p)^2=1 := by
      unfold sign
      rw [scanSign_eq_character]
      exact spinSign_sq_one _
    have reverse : (f (finish p)-F (finish p))^2=err (finish p) := by
      unfold err
      ring
    rw [← reverse]
    exact signed_bridge_mean_square_le _ _ _ _ _ unit
  calc
    _ ≤ ∑ p, μ p*(3*(err p.1+(f p.1-sign p*f (finish p))^2+err (finish p))) :=
      Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (step p)
        (A.pair.draw_density A.count hw positive free free p.1 p.2).1
    _ = 3*(∑ p, μ p*err p.1)+3*A.bridgeDifference w base χ f+
        3*(∑ p, μ p*err (finish p)) := by
      have term (p : T) :
          μ p*(3*(err p.1+(f p.1-sign p*f (finish p))^2+err (finish p))) =
            3*(μ p*err p.1)+3*(μ p*(f p.1-sign p*f (finish p))^2)+3*(μ p*err (finish p)) := by ring
      simp only [term,Finset.sum_add_distrib,← Finset.mul_sum]
      rfl
    _ ≤ _ := by
      change _ ≤ 3*A.bridgeDifference w base χ f+6*H*V
      linarith only [first,last]

theorem labelDifference_le_energy {w g pStar : ℝ} (hw : 0 < w) (hg : 0 < g) (positive : 0 < pStar)
    (free : pStar ≤ graphEvent (pinchedGraph3 (L:=L) d A.port) (parameter (fun _ => w))
      (pinchedWitness3 d A.port))
    (base : FillingSection L) (χ : SecondHomology L →ₗ[Bit] Bit)
    (rate : Syndrome L → Plaquette L → ℝ) (floor : ∀ s a, g ≤ rate s a)
    (balance : ∀ s a, syndromeMass w (jump s a)*rate (jump s a) a = syndromeMass w s*rate s a)
    (F ε : A.Label → ℝ) (f : Syndrome L → ℝ)
    (phase : ∀ s ω, ω ∈ A.supports → scanSign base χ s (A.word ω)=ε (A.pair.key A.count s)) :
    let M := signedSystem base χ w rate (fun s a => hg.le.trans (floor s a)) balance
    let H : ℝ := (2/pStar)^2
    let C : ℝ := 36450*(L:ℝ)^61*(2:ℝ)^(14475*R)*Real.exp (3330*(R:ℝ)*w)
    (∑ s : Syndrome L, syndromeMass w s *
      (F (A.pair.key A.count s)-ε (A.pair.key A.count s)*F (A.flipLabel (A.pair.key A.count s)))^2) ≤
      3*(C*(H/g))*M.energy f + 6*H*∑ s, syndromeMass w s*(F (A.pair.key A.count s)-f s)^2 := by
  intro M H C
  rw [← A.bridgeDifference_eq_labels hw positive free base χ F ε phase]
  refine (A.bridgeDifference_replace_endpoints hw positive free base χ (fun s => F (A.pair.key A.count s)) f).trans ?_
  have drawBound := A.draw_energy hw hg positive free base χ rate floor balance f
  have numBound := cylinderBridge_energy_coefficient_scaling L R A.positive (sq_nonneg (2/pStar)) hw.le hg
  dsimp only at drawBound numBound
  have energyBound : A.bridgeDifference w base χ f ≤ (C*(H/g))*M.energy f :=
    drawBound.trans (mul_le_mul_of_nonneg_right numBound (M.energy_nonneg f))
  have limit : 3*A.bridgeDifference w base χ f ≤ 3*(C*(H/g))*M.energy f := by
    calc
      _ ≤ 3*((C*(H/g))*M.energy f) :=
        mul_le_mul_of_nonneg_left energyBound (by norm_num)
      _ = _ := (mul_assoc _ _ _).symm
  exact add_le_add limit (le_refl _)

omit [NeZero L] in
theorem free_witness_ge_of_cubeArms {w q : ℝ} (hw : 0 < w) (hq : 0 < q)
    (arms : ∀ side : Bool, q ≤ sourceCorrelation (boxGraph R) (fun _ => Real.exp (-w))
      (cubeCenter R) (cubePort d A.port side)) :
    q^(2*pinchedChamberCount L R)*(Real.exp (-w))^(pinchedChamberCount L R+pinchedRemainder L R) ≤
      graphEvent (pinchedGraph3 (L:=L) d A.port) (parameter (fun _ => w)) (pinchedWitness3 d A.port) :=
  pinchedWitness3_fk_ge_of_cubeArms d A.port A.count (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le)) hq.le arms

end
end PaperA.Relay.ThreeTorus.AdjacentBridge3

-/
-- P1 END PaperA.RelayChamberThreeWitnessComparison

-- P1 SOURCE PaperA.RelayChamberThreeWitnessCost block
/-
module

public import PaperA.RelayChamberThreePortCosts

/-! The three-dimensional two-arm witness has the logarithmic cost
used in O.1, conditional on the displayed single-arm logarithmic bound. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open PaperA.Relay.Tube

def cubeArmWitnessFloor3 (L R : ℕ) (w q : ℝ) : ℝ :=
  q^(2*pinchedChamberCount L R)*(Real.exp (-w))^(pinchedChamberCount L R+pinchedRemainder L R)

theorem cubeArmWitnessFloor3_pos (L R : ℕ) (w : ℝ) {q : ℝ} (hq : 0 < q) :
    0 < cubeArmWitnessFloor3 L R w q :=
  mul_pos (pow_pos hq _) (pow_pos (Real.exp_pos _) _)

theorem cubeArmWitness_log_cost {L R : ℕ} (hR : 0 < R)
    {w W q D mass : ℝ} (hw : 0 ≤ w) (hW : w ≤ W) (hq : 0 < q) (hD : 0 ≤ D) (hm : 0 ≤ mass)
    (armLog : -Real.log q ≤ D*Real.log ((R : ℝ)+1)+mass*((R : ℝ)+1)) :
    Real.log (2/cubeArmWitnessFloor3 L R w q) ≤
      (1+D+2*W)*((R : ℝ)+ ((L : ℝ)/R)*Real.log ((R : ℝ)+1)) + 2*mass*(L : ℝ) := by
  let n := pinchedChamberCount L R
  let ρ := pinchedRemainder L R
  let a := Real.log ((R : ℝ)+1)
  have wnonneg : 0 ≤ W := hw.trans hW
  have rone : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have rpos : (0 : ℝ) < R := by linarith
  have nnonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have rhoNonneg : (0 : ℝ) ≤ ρ := Nat.cast_nonneg _
  have rhoLe : (ρ : ℝ) ≤ 2*(R : ℝ) := by
    have short := Nat.mod_lt L (show 0 < 2*R+1 by omega)
    exact_mod_cast (show ρ ≤ 2*R by unfold ρ pinchedRemainder; omega)
  have len : (n : ℝ)*(2*(R : ℝ)+1)+(ρ : ℝ)=L := by exact_mod_cast pinched_length L R
  have atLeastHalf : (1/2 : ℝ) ≤ a := by
    have low := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (2 : ℝ)⁻¹ by positivity)
    rw [Real.log_inv] at low
    have compare : Real.log 2 ≤ a := Real.log_le_log (by norm_num) (by linarith)
    norm_num at low
    linarith only [low,compare]
  have an : 0 ≤ a := by linarith
  have ratio : 2*(n : ℝ) ≤ (L : ℝ)/R :=
    (le_div_iff₀ rpos).mpr (by nlinarith only [len,rhoNonneg,nnonneg])
  have edges₁ : (n : ℝ)*w ≤ W*(((L : ℝ)/R)*a) := by
    calc
      _ ≤ (n : ℝ)*W := mul_le_mul_of_nonneg_left hW nnonneg
      _ ≤ W*(2*(n : ℝ)*a) := by nlinarith only [mul_nonneg wnonneg (mul_nonneg nnonneg (show 0 ≤ 2*a-1 by linarith))]
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ratio an) wnonneg
  have edges₂ : (ρ : ℝ)*w ≤ 2*W*(R : ℝ) := by
    have h := (mul_le_mul_of_nonneg_right rhoLe hw).trans
      (mul_le_mul_of_nonneg_left hW (by positivity : 0 ≤ 2*(R : ℝ)))
    linarith only [h]
  have ports :
      (2*(n : ℝ)) * (-Real.log q) ≤ D*(((L : ℝ)/R)*a) + 2*mass*(L : ℝ) := by
    have axial : (n : ℝ)*((R : ℝ)+1) ≤ L := by
      nlinarith only [len,rhoNonneg,mul_nonneg nnonneg rpos.le]
    have scaled := mul_le_mul_of_nonneg_left axial (show 0 ≤ 2*mass by positivity)
    have transverse := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ratio an) hD
    have bound := mul_le_mul_of_nonneg_left armLog (show 0 ≤ 2*(n : ℝ) by positivity)
    change _ ≤ (2*(n : ℝ)) * (D*a+mass*((R : ℝ)+1)) at bound
    linarith only [bound,scaled,transverse]
  have log2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have midNonneg := mul_nonneg (div_nonneg (Nat.cast_nonneg L) rpos.le) an
  have radiusCost := mul_le_mul_of_nonneg_right (show 1+2*W ≤ 1+D+2*W by linarith) rpos.le
  have middleCost := mul_le_mul_of_nonneg_right (show D+W ≤ 1+D+2*W by linarith) midNonneg
  rw [Real.log_div (by norm_num) (cubeArmWitnessFloor3_pos L R w hq).ne']
  change Real.log 2 - Real.log (q^(2*n)*(Real.exp (-w))^(n+ρ)) ≤
    (1+D+2*W)*((R : ℝ)+((L : ℝ)/R)*a)+2*mass*(L : ℝ)
  rw [Real.log_mul (pow_pos hq _).ne' (pow_pos (Real.exp_pos _) _).ne',
    Real.log_pow,Real.log_pow,Real.log_exp]
  push_cast
  linarith only [log2,rone,ports,edges₁,edges₂,radiusCost,middleCost]

theorem cubeArmWitness_density_cost {L R : ℕ} (hR : 0 < R)
    {w W q D mass : ℝ} (hw : 0 ≤ w) (hW : w ≤ W) (hq : 0 < q) (hD : 0 ≤ D) (hm : 0 ≤ mass)
    (armLog : -Real.log q ≤ D*Real.log ((R : ℝ)+1)+mass*((R : ℝ)+1)) :
    (2/cubeArmWitnessFloor3 L R w q)^2 ≤ Real.exp
      (2*((1+D+2*W)*((R : ℝ)+ ((L : ℝ)/R)*Real.log ((R : ℝ)+1)) + 2*mass*(L : ℝ))) := by
  have hB : 0 < 2/cubeArmWitnessFloor3 L R w q := div_pos (by norm_num) (cubeArmWitnessFloor3_pos L R w hq)
  rw [← Real.exp_log hB,← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (cubeArmWitness_log_cost hR hw hW hq hD hm armLog) (by norm_num))

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreeWitnessCost

-- P1 SOURCE PaperA.RelayChamberThreeWitnessEndpoint block
/-
module

public import PaperA.RelayChamberThreeWitnessBridge
public import PaperA.RelayChamberThreeReferenceMembrane

/-! The selected bridge flips the two native cut tags, preserves the
exterior, and transports the initial density bound to its endpoint. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical BigOperators symmDiff
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.Ising PaperA.Ising.StaticWinding PaperA.Relay.Tube PaperA.Relay.Current

variable {L R : ℕ} [NeZero L] {d : Axis}

theorem chartExtend_restrict_of_supported {V E : Type*} [Fintype E] {G : Graph V E}
    (j : G.Embedding (graph L)) (s : Bits (Bond L)) (off : ∀ e ∉ chartEdges j, s e=0) :
    chartExtend j (chartRestrict j s)=s := by
  funext e
  by_cases inside : e ∈ chartEdges j
  · obtain ⟨b,rfl⟩ := (chartEdges_mem _ _).mp inside
    exact chartExtend_restrict_image j s b
  · rw [chartExtend_off _ _ inside,off e inside]

private theorem walkBits_winding (word : List (DirectedBond L)) (i : Axis) :
    windingBits L (walkBits (word.map Prod.fst)) i = ((word.map (axialCutIncrement i)).sum : Bit) := by
  have one (b : Bond L) : chainFromBits L (edgeBits {b})=atom b := by
    ext e
    rw [chainFromBits_value]
    by_cases h : e=b <;> simp [h,edgeBits,atom]
  have chain : bondChain L (chainFromBits L (walkBits (word.map Prod.fst))) = directedWalkChain3 word := by
    induction word with
    | nil =>
      change bondChain L (chainFromBits L 0)=0
      rw [map_zero,map_zero]
    | cons b tail ih =>
      rw [List.map_cons,walkBits_cons,map_add,map_add,one,ih]
      change bondChain L (atom b.1)+directedWalkChain3 tail=_
      rw [bondChain,recode_atom]
      rfl
  change winding L (bondChain L (chainFromBits L (walkBits (word.map Prod.fst)))) i=_
  rw [chain]
  exact (axialCutSum_modTwo i word).symm

theorem PinchedTubeChart3.supported_walk_tag (C : PinchedTubeChart3 L R d)
    (hn : 0 < pinchedChamberCount L R) (word : List (DirectedBond L))
    (inside : ∀ e ∈ word.map Prod.fst, e ∈ C.edges)
    (wind : (word.map (axialCutIncrement d)).sum=1) :
    chartRestrict C.embed (walkBits (word.map Prod.fst)) (closingCut3 d hn)=1 := by
  let s := walkBits (word.map Prod.fst)
  have extend := chartExtend_restrict_of_supported C.embed s
    (fun e h => walkBits_eq_zero_of_notMem (fun on => h (inside e on)))
  have read := C.extend_winding hn (chartRestrict C.embed s) d
  rw [extend,ite_eq_left rfl,walkBits_winding,wind,Int.cast_one] at read
  exact read.symm

namespace AdjacentBridge3

variable (A : AdjacentBridge3 L R d)

def endMask (ω : Finset (Bond L)) : Finset (Bond L) := plaquetteMask3 (A.word ω)

theorem endMask_open (ω : Finset (Bond L)) : A.endMask ω ⊆ ω := by
  by_cases h : ω ∈ A.supports
  · let W := A.walkWitness ω h
    change plaquetteMask3 (A.word ω) ⊆ ω
    rw [A.word_mask ω h]
    refine pairWalkMask_subset W.leftWalk W.rightWalk ω ?_ ?_
    · intro e he
      obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp (W.leftSupported e he)
      exact (Graph.Embedding.mem_restrict _ _ _).mp hb
    · intro e he
      obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp (W.rightSupported e he)
      exact (Graph.Embedding.mem_restrict _ _ _).mp hb
  · rw [endMask,word,globalBridgeWord3,dite_eq_right h]
    simp [plaquetteMask3,plaquetteTrace]

def endTransport : Equiv.Perm (Syndrome L × Finset (Bond L)) :=
  Function.Involutive.toPerm (fun p => (bridgeSyndromeToggle (A.endMask p.2) p.1,p.2)) (by
    intro p
    have allowed := plaquetteMask3_syndrome (A.word p.2)
    have involutive : bridgeSyndromeToggle (A.endMask p.2) (bridgeSyndromeToggle (A.endMask p.2) p.1)=p.1 := by
      change bridgeSyndromeToggle (A.endMask p.2) (bridgeSyndromeToggle (A.endMask p.2) p.1)=p.1
      unfold endMask
      simp only [bridgeSyndromeToggle,dite_eq_left allowed]
      apply Subtype.ext
      change p.1.val+bondMask (plaquetteMask3 (A.word p.2))+bondMask (plaquetteMask3 (A.word p.2))=p.1.val
      rw [add_assoc,ZModModule.add_self,add_zero]
    exact Prod.ext involutive rfl)

theorem endTransport_native (s : Syndrome L) (ω : Finset (Bond L)) :
    A.endTransport (s,ω)=(runPlaquettes s (A.word ω),ω) := by
  change (bridgeSyndromeToggle (A.endMask ω) s,ω)=(runPlaquettes s (A.word ω),ω)
  exact Prod.ext (bridgeSyndromeToggle_native s (A.word ω)) rfl

theorem endTransport_joint (x : ℝ) (p : Syndrome L × Finset (Bond L)) :
    syndromeJoint x (A.endTransport p).1 (A.endTransport p).2=syndromeJoint x p.1 p.2 := by
  change syndromeJoint x (bridgeSyndromeToggle (A.endMask p.2) p.1) p.2=syndromeJoint x p.1 p.2
  have support := bridgeSyndromeToggle_support (A.endMask p.2) p.1 (plaquetteMask3_syndrome (A.word p.2))
  have opened := A.endMask_open p.2
  have equiv : syndromeSupport (bridgeSyndromeToggle (A.endMask p.2) p.1) ⊆ p.2 ↔ syndromeSupport p.1 ⊆ p.2 := by
    rw [support]
    constructor
    · intro before e he
      by_cases hm : e ∈ A.endMask p.2
      · exact opened hm
      · exact before (Finset.mem_symmDiff.mpr (.inl ⟨he,hm⟩))
    · intro before e he
      exact (Finset.mem_symmDiff.mp he).elim (fun h => before h.1) (fun h => opened h.1)
  unfold syndromeJoint affineJoint coveringWeight
  by_cases covered : syndromeSupport p.1 ⊆ p.2
  · rw [ite_eq_left (equiv.mpr covered),ite_eq_left covered]
  · have off : ¬syndromeSupport (bridgeSyndromeToggle (A.endMask p.2) p.1) ⊆ p.2 :=
      fun h => covered (equiv.mp h)
    rw [ite_eq_right off,ite_eq_right covered]

def outputDraw (w : ℝ) (p : Syndrome L × Finset (Bond L)) : ℝ :=
  let q := A.endTransport.symm p
  A.draw w q.1 q.2

theorem outputDraw_density {w pStar : ℝ} (hw : 0 < w) (positive : 0 < pStar)
    (free : pStar ≤ graphEvent (pinchedGraph3 (L:=L) d A.port) (parameter (fun _ => w))
      (pinchedWitness3 d A.port)) (p : Syndrome L × Finset (Bond L)) :
    0 ≤ A.outputDraw w p ∧ A.outputDraw w p ≤ (2/pStar)^2 * syndromeJoint (Real.exp (-w)) p.1 p.2 := by
  let q := A.endTransport.symm p
  have same := A.endTransport_joint (Real.exp (-w)) q
  change syndromeJoint (Real.exp (-w)) (A.endTransport (A.endTransport.symm p)).1
    (A.endTransport (A.endTransport.symm p)).2=syndromeJoint (Real.exp (-w)) q.1 q.2 at same
  rw [Equiv.apply_symm_apply] at same
  rw [same]
  exact A.pair.draw_density A.count hw positive free free q.1 q.2

theorem endpoint_key (s : Syndrome L) (ω : Finset (Bond L)) (h : ω ∈ A.supports) :
    A.pair.key A.count (runPlaquettes s (A.word ω)) =
      ((A.pair.key A.count s).1,(A.pair.key A.count s).2.1+1,(A.pair.key A.count s).2.2+1) := by
  let W := A.walkWitness ω h
  let P := A.pair
  let u := walkBits (W.leftWalk.map Prod.fst)
  let v := walkBits (W.rightWalk.map Prod.fst)
  have leftChart (e : Bond L) (he : e ∈ W.leftWalk.map Prod.fst) : e∈P.leftTube.edges := by
    obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp (W.leftSupported e he)
    exact chartEdges_image _ _
  have rightChart (e : Bond L) (he : e ∈ W.rightWalk.map Prod.fst) : e∈P.rightTube.edges := by
    obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp (W.rightSupported e he)
    exact chartEdges_image _ _
  have leftTag := P.leftTube.supported_walk_tag A.count W.leftWalk leftChart (by simpa using W.leftWinding d)
  have rightTag := P.rightTube.supported_walk_tag A.count W.rightWalk rightChart (by simpa using W.rightWinding d)
  have mask : A.endMask ω=pairWalkMask W.leftWalk W.rightWalk := A.word_mask ω h
  have bits : syndromeBits (runPlaquettes s (A.word ω))=syndromeBits s+u+v := by
    rw [← bridgeSyndromeToggle_native,bridgeSyndromeToggle,dite_eq_left (plaquetteMask3_syndrome (A.word ω))]
    funext e
    change s.val e+bondMask (A.endMask ω) e=(s.val e+u e)+v e
    rw [mask,bondMask_apply,pairWalkMask,edgeBits_edgeSupport,Pi.add_apply,add_assoc]
  apply Prod.ext
  · funext e
    obtain ⟨noLeft,noRight⟩ := (chamberExteriorEdges_mem P.leftTube.edges P.rightTube.edges e.val).mp e.property
    have uZero : u e.val=0 := walkBits_eq_zero_of_notMem (fun he => noLeft (leftChart _ he))
    have vZero : v e.val=0 := walkBits_eq_zero_of_notMem (fun he => noRight (rightChart _ he))
    change syndromeBits (runPlaquettes s (A.word ω)) e.val=syndromeBits s e.val
    rw [bits]
    simp only [Pi.add_apply,uZero,vZero,add_zero]
  · apply Prod.ext
    · have off : v (P.leftTube.embed.edge (closingCut3 d A.count))=0 := by
        apply walkBits_eq_zero_of_notMem
        intro he
        exact Finset.disjoint_left.mp P.edgeApart (chartEdges_image _ _) (rightChart _ he)
      change chartRestrict P.leftTube.embed (syndromeBits (runPlaquettes s (A.word ω))) (closingCut3 d A.count) =
        chartRestrict P.leftTube.embed (syndromeBits s) (closingCut3 d A.count)+1
      rw [bits,chartRestrict_add,chartRestrict_add,Pi.add_apply,Pi.add_apply,leftTag]
      rw [show chartRestrict P.leftTube.embed v (closingCut3 d A.count)=0 from off,add_zero]
    · have off : u (P.rightTube.embed.edge (closingCut3 d A.count))=0 := by
        apply walkBits_eq_zero_of_notMem
        intro he
        exact Finset.disjoint_left.mp P.edgeApart (leftChart _ he) (chartEdges_image _ _)
      change chartRestrict P.rightTube.embed (syndromeBits (runPlaquettes s (A.word ω))) (closingCut3 d A.count) =
        chartRestrict P.rightTube.embed (syndromeBits s) (closingCut3 d A.count)+1
      rw [bits,chartRestrict_add,chartRestrict_add,Pi.add_apply,Pi.add_apply,rightTag]
      rw [show chartRestrict P.rightTube.embed u (closingCut3 d A.count)=0 from off,add_zero]

end AdjacentBridge3

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreeWitnessEndpoint

-- P1 SOURCE PaperA.RelayChamberThreeWitnessGauge block
/-
module

public import PaperA.RelayChamberThreeWitnessComparison
public import PaperA.RelayChamberThreeBridgeSign

/-! A gauge anchored at a representative of each realized pair key gives
an actual key-dependent bridge phase for that pair. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus.AdjacentBridge3

noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.Ising PaperA.Relay.Tube

variable {L R : ℕ} [NeZero L] {d : Axis}
variable (A : AdjacentBridge3 L R d)

theorem chartEdges_in_cylinder (e : Bond L) (on : e∈A.pair.leftTube.edges ∨ e∈A.pair.rightTube.edges) :
    e∈pairCylinderBonds d A.cylinder := by
  have fit : A.gap+2*R<L := by have := A.room; have := A.spacing; omega
  have short : 2*R+1<L := by have := A.room; omega
  rcases on with hl | hr
  · obtain ⟨b,rfl⟩ := (chartEdges_mem _ _).mp hl
    have contents (v : PinchedVertex3 (L:=L) (R:=R) d) :
        A.pair.leftTube.embed.vertex v ∈ pairCylinder d A.cylinder := by
      have atOrigin : A.pair.leftTube.embed.vertex v=pinchedVertex3 d short v := by
        funext i
        change pinchedVertex3 d short v i+0=_
        exact add_zero _
      rw [atOrigin]
      exact adjacentCylinderBox3_left d A.station A.gap fit short v
    exact mem_pairCylinderBonds.mpr ⟨(A.pair.leftTube.embed.src_eq b).symm ▸ contents _,
      (A.pair.leftTube.embed.dst_eq b).symm ▸ contents _⟩
  · obtain ⟨b,rfl⟩ := (chartEdges_mem _ _).mp hr
    have contents (v : PinchedVertex3 (L:=L) (R:=R) d) :
        A.pair.rightTube.embed.vertex v ∈ pairCylinder d A.cylinder :=
      adjacentCylinderBox3_right d A.station A.gap fit short v
    exact mem_pairCylinderBonds.mpr ⟨(A.pair.rightTube.embed.src_eq b).symm ▸ contents _,
      (A.pair.rightTube.embed.dst_eq b).symm ▸ contents _⟩

theorem difference_chain_in_cylinder (s t : Syndrome L)
    (exterior : ∀ e : ↥A.pair.exterior, syndromeBits s e.val=syndromeBits t e.val) :
    bondChain L (s.val+t.val) ∈ productChains (pairCylinderProduct d A.cylinder) 1 := by
  intro z hz
  change z ∈ ((s.val+t.val).mapDomain bondWord).support at hz
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hz)
  have on : e∈A.pair.leftTube.edges ∨ e∈A.pair.rightTube.edges := by
    by_contra! no
    have extMem : e∈A.pair.exterior := (chamberExteriorEdges_mem _ _ _).mpr no
    have same : s.val e=t.val e := exterior ⟨e,extMem⟩
    have zero := Finsupp.mem_support_iff.mp he
    rw [Finsupp.add_apply,same,ZModModule.add_self] at zero
    exact zero rfl
  have room (i : Axis) (_ : i≠d) : (A.cylinder i).width+1<L := by
    have := A.cylinder_width i
    have := A.room
    omega
  exact ⟨pairCylinderBond_is_local room e (A.chartEdges_in_cylinder e on),bondWord_degree e⟩

def anchor (s : Syndrome L) : Syndrome L :=
  A.pair.keyBase A.count (A.pair.realizedKey A.count s)

theorem anchor_spec (s : Syndrome L) : A.pair.key A.count (A.anchor s)=A.pair.key A.count s :=
  A.pair.keyBase_spec A.count _

theorem anchor_eq_of_key {s t : Syndrome L} (same : A.pair.key A.count s=A.pair.key A.count t) :
    A.anchor s=A.anchor t :=
  congrArg (A.pair.keyBase A.count) (Subtype.ext same)

theorem correction_exists (s : Syndrome L) :
    ∃ c ∈ productChains (pairCylinderProduct d A.cylinder) 2,
      Grid.d 3 c=bondChain L (s.val+(A.anchor s).val) := by
  have represent (t : Syndrome L) : ∃ c ∈ grade (L:=L) (n:=3) 2, Grid.d 3 c=bondChain L t.val :=
    (mem_syndromeSpace_iff_fillable t.val).mp t.property
  obtain ⟨u,_,hu⟩ := represent s
  obtain ⟨v,_,hv⟩ := represent (A.anchor s)
  apply cylinderClosedEdges_bound d A.cylinder
  · exact A.difference_chain_in_cylinder s (A.anchor s)
      (A.pair.key_exterior_eq A.count (A.anchor_spec s).symm)
  · rw [map_add,← hu,← hv,← map_add]
    exact LinearMap.congr_fun (d_squared 3) _
  · have h₀ : winding L (bondChain L s.val)=0 := s.property.2
    have h₁ : winding L (bondChain L (A.anchor s).val)=0 := (A.anchor s).property.2
    rw [map_add,map_add,h₀,h₁,add_zero]

def correction (s : Syndrome L) : Chain (Word L 3) := (A.correction_exists s).choose

theorem correction_spec (s : Syndrome L) :
    A.correction s ∈ productChains (pairCylinderProduct d A.cylinder) 2 ∧
      Grid.d 3 (A.correction s)=bondChain L (s.val+(A.anchor s).val) :=
  (A.correction_exists s).choose_spec

def anchoredSection (base : FillingSection L) : FillingSection L := fun s => by
  let c := (base (A.anchor s)).val.val+A.correction s
  refine ⟨⟨c,Submodule.add_mem _ (base (A.anchor s)).val.property
    (fun z hz => ((A.correction_spec s).1 hz).2)⟩,?_⟩
  change Grid.d 3 ((base (A.anchor s)).val.val+A.correction s)=bondChain L s.val
  rw [map_add,(base (A.anchor s)).property,(A.correction_spec s).2,← map_add]
  congr 1
  rw [add_left_comm,ZModModule.add_self,add_zero]

theorem anchoredSection_local (base : FillingSection L) {s t : Syndrome L}
    (same : A.pair.key A.count s=A.pair.key A.count t) :
    (A.anchoredSection base s).val.val+(A.anchoredSection base t).val.val ∈
      productChains (pairCylinderProduct d A.cylinder) 2 := by
  change ((base (A.anchor s)).val.val+A.correction s)+((base (A.anchor t)).val.val+A.correction t) ∈ _
  rw [A.anchor_eq_of_key same]
  have cancel :
      ((base (A.anchor t)).val.val+A.correction s)+((base (A.anchor t)).val.val+A.correction t) =
        A.correction s+A.correction t := by
    calc
      _ = (A.correction s+A.correction t)+((base (A.anchor t)).val.val+(base (A.anchor t)).val.val) := by abel
      _ = _ := by rw [ZModModule.add_self,add_zero]
  rw [cancel]
  exact Submodule.add_mem _ (A.correction_spec s).1 (A.correction_spec t).1

theorem word_confined (ω : Finset (Bond L)) (h : ω∈A.supports) :
    ∀ a ∈ A.word ω, insideProduct (pairCylinderProduct d A.cylinder) (plaquetteWord a) := by
  rw [word,globalBridgeWord3,dite_eq_left h]
  exact (A.walkWitness ω h).render.confined

theorem anchoredBridgeSign_eq_of_key (base : FillingSection L) (χ : SecondHomology L →ₗ[Bit] Bit)
    {s t : Syndrome L} (same : A.pair.key A.count s=A.pair.key A.count t)
    {ω η : Finset (Bond L)} (hω : ω∈A.supports) (hη : η∈A.supports) :
    scanSign (A.anchoredSection base) χ s (A.word ω) =
      scanSign (A.anchoredSection base) χ t (A.word η) := by
  let S := A.anchoredSection base
  let left := scanSurface S s (A.word ω)
  let right := scanSurface S t (A.word η)
  have endKey : A.pair.key A.count (runPlaquettes s (A.word ω))=
      A.pair.key A.count (runPlaquettes t (A.word η)) := by
    rw [A.endpoint_key s ω hω,A.endpoint_key t η hη,same]
  have fromLocal := A.anchoredSection_local base same
  have toLocal := A.anchoredSection_local base endKey
  have bridgeLocal := Submodule.add_mem (productChains (pairCylinderProduct d A.cylinder) 2)
    (plaquetteWordChain_inCylinder d A.cylinder (A.word ω) (A.word_confined ω hω))
    (plaquetteWordChain_inCylinder d A.cylinder (A.word η) (A.word_confined η hη))
  have inCylinder : (left+right).val ∈ productChains (pairCylinderProduct d A.cylinder) 2 := by
    have combine :
        (left+right).val = ((S s).val.val+(S t).val.val) +
          (plaquetteWordChain (A.word ω)+plaquetteWordChain (A.word η)) +
          ((S (runPlaquettes s (A.word ω))).val.val+(S (runPlaquettes t (A.word η))).val.val) := by
      change ((S s).val.val+plaquetteWordChain (A.word ω)+(S (runPlaquettes s (A.word ω))).val.val)+
        ((S t).val.val+plaquetteWordChain (A.word η)+(S (runPlaquettes t (A.word η))).val.val)=_
      abel
    rw [combine]
    exact Submodule.add_mem _ (Submodule.add_mem _ fromLocal bridgeLocal) toLocal
  have sameClass := cylinder_cycleClass_eq_reference _ d (pairCylinderProduct_periodic d A.cylinder)
    left right inCylinder
  rw [scanSign_eq_character,scanSign_eq_character]
  exact congrArg (fun c => spinSign (χ c)) sameClass

theorem anchoredBridge_phase (base : FillingSection L) (χ : SecondHomology L →ₗ[Bit] Bit) :
    ∃ ε : A.Label → ℝ, ∀ s ω, ω∈A.supports →
      scanSign (A.anchoredSection base) χ s (A.word ω)=ε (A.pair.key A.count s) := by
  by_cases h : A.supports.Nonempty
  · obtain ⟨η,hη⟩ := h
    let ε (k : A.Label) : ℝ := if hk : k ∈ Set.range (A.pair.key A.count) then
      scanSign (A.anchoredSection base) χ (A.pair.keyBase A.count ⟨k,hk⟩) (A.word η) else 1
    refine ⟨ε,fun s ω hω => ?_⟩
    have realized : A.pair.key A.count s ∈ Set.range (A.pair.key A.count) := ⟨s,rfl⟩
    simp only [ε,dite_eq_left realized]
    exact A.anchoredBridgeSign_eq_of_key base χ (A.anchor_spec s).symm hω hη
  · exact ⟨fun _ => 1, fun _ ω hω => (h ⟨ω,hω⟩).elim⟩

theorem cubeArm_label_energy {w g q : ℝ} (hw : 0 < w) (hg : 0 < g) (hq : 0 < q)
    (arms : ∀ side : Bool, q ≤ sourceCorrelation (boxGraph R) (fun _ => Real.exp (-w))
      (cubeCenter R) (cubePort d A.port side))
    (base : FillingSection L) (χ : SecondHomology L →ₗ[Bit] Bit)
    (rate : Syndrome L → Plaquette L → ℝ) (floor : ∀ s a, g ≤ rate s a)
    (balance : ∀ s a, syndromeMass w (jump s a)*rate (jump s a) a = syndromeMass w s*rate s a) :
    let M := signedSystem (A.anchoredSection base) χ w rate (fun s a => hg.le.trans (floor s a)) balance
    let pStar := q^(2*pinchedChamberCount L R)*(Real.exp (-w))^(pinchedChamberCount L R+pinchedRemainder L R)
    let H : ℝ := (2/pStar)^2
    let C : ℝ := 36450*(L:ℝ)^61*(2:ℝ)^(14475*R)*Real.exp (3330*(R:ℝ)*w)
    ∃ ε : A.Label → ℝ, ∀ (F : A.Label → ℝ) (f : Syndrome L → ℝ),
      (∑ s : Syndrome L, syndromeMass w s *
        (F (A.pair.key A.count s)-ε (A.pair.key A.count s)*F (A.flipLabel (A.pair.key A.count s)))^2) ≤
        3*(C*(H/g))*M.energy f + 6*H*∑ s, syndromeMass w s*(F (A.pair.key A.count s)-f s)^2 := by
  intro M pStar H C
  have positive : 0 < pStar := mul_pos (pow_pos hq _) (pow_pos (Real.exp_pos _) _)
  have free := A.free_witness_ge_of_cubeArms hw hq arms
  obtain ⟨ε,phase⟩ := A.anchoredBridge_phase base χ
  exact ⟨ε,fun F f => A.labelDifference_le_energy hw hg positive free (A.anchoredSection base)
    χ rate floor balance F ε f phase⟩

end
end PaperA.Relay.ThreeTorus.AdjacentBridge3

-/
-- P1 END PaperA.RelayChamberThreeWitnessGauge

-- P1 SOURCE PaperA.RelayChamberThreeWitnessKeyLaw block
/-
module

public import PaperA.RelayChamberThreeWitnessEndpoint
public import PaperA.RelayChamberGapReadout

/-! The projected input has its original exterior-and-tag law. A
key-dependent bridge sign then gives an exact signed label comparison. -/

@[expose] public section
namespace PaperA.Relay.ThreeTorus

noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.Ising PaperA.Relay.Tube PaperA.Relay.Current PaperA.Relay

variable {L R : ℕ} [NeZero L] {d : Axis}

namespace PinchedPair3

variable (P : PinchedPair3 L R d) (hn : 0 < pinchedChamberCount L R)

theorem draw_key_expectation {x : ℝ} (hx : 0 < x)
    (hl : ∀ k : P.RealizedKey hn, 0 < witnessProbability hn P.leftTube x (P.keyBase hn k))
    (hr : ∀ k : P.RealizedKey hn, 0 < witnessProbability hn P.rightTube x (P.keyBase hn k))
    (test : P.RealizedKey hn → ℝ) :
    (∑ p : Syndrome L × Finset (Bond L), P.draw hn x p.1 p.2 * test (P.realizedKey hn p.1)) =
      ∑ p : Syndrome L × Finset (Bond L), syndromeJoint x p.1 p.2 * test (P.realizedKey hn p.1) := by
  let e := P.disintegrate hn
  rw [← Equiv.sum_comp e.symm,← Equiv.sum_comp e.symm,Fintype.sum_sigma,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro k _
  have key (p : P.Fiber hn (P.keyBase hn k) × Finset (Bond L)) : P.realizedKey hn p.1.val=k :=
    (P.keyBase_match hn k p.1.val).mp p.1.property
  change (∑ p : P.Fiber hn (P.keyBase hn k) × Finset (Bond L), P.draw hn x p.1.val p.2 *
    test (P.realizedKey hn p.1.val)) =
    ∑ p : P.Fiber hn (P.keyBase hn k) × Finset (Bond L), syndromeJoint x p.1.val p.2 *
      test (P.realizedKey hn p.1.val)
  simp_rw [key,← Finset.sum_mul]
  rw [P.draw_preserves_key_mass hn hx k (hl k) (hr k)]
  rfl

end PinchedPair3

namespace AdjacentBridge3

variable (A : AdjacentBridge3 L R d)

abbrev Label := Bits ↥A.pair.exterior × Bit × Bit

def flipLabel (k : A.Label) : A.Label := (k.1,k.2.1+1,k.2.2+1)

theorem draw_label_expectation {w pStar : ℝ} (hw : 0 < w) (positive : 0 < pStar)
    (free : pStar ≤ graphEvent (pinchedGraph3 (L:=L) d A.port) (parameter (fun _ => w))
      (pinchedWitness3 d A.port)) (test : A.Label → ℝ) :
    (∑ p : Syndrome L × Finset (Bond L), A.draw w p.1 p.2 * test (A.pair.key A.count p.1)) =
      ∑ s : Syndrome L, syndromeMass w s * test (A.pair.key A.count s) := by
  have half : 0 < pStar/2 := div_pos positive (by norm_num)
  calc
    _ = ∑ p : Syndrome L × Finset (Bond L),
        syndromeJoint (Real.exp (-w)) p.1 p.2 * test (A.pair.key A.count p.1) :=
      A.pair.draw_key_expectation A.count (Real.exp_pos _)
        (fun k => half.trans_le (A.pair.leftTube.rowWitnessProbability_ge A.count hw positive free _))
        (fun k => half.trans_le (A.pair.rightTube.rowWitnessProbability_ge A.count hw positive free _))
        (fun k => test k.val)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro s _
      dsimp only
      rw [← Finset.sum_mul,syndromeJoint_firstMarginal]

theorem output_label_expectation {w pStar : ℝ} (hw : 0 < w) (positive : 0 < pStar)
    (free : pStar ≤ graphEvent (pinchedGraph3 (L:=L) d A.port) (parameter (fun _ => w))
      (pinchedWitness3 d A.port)) (test : A.Label → ℝ) :
    (∑ p : Syndrome L × Finset (Bond L), A.outputDraw w p * test (A.pair.key A.count p.1)) =
      ∑ s : Syndrome L, syndromeMass w s * test (A.flipLabel (A.pair.key A.count s)) := by
  rw [← A.draw_label_expectation hw positive free (fun k => test (A.flipLabel k)),← Equiv.sum_comp A.endTransport]
  apply Finset.sum_congr rfl
  intro p _
  have transport : A.endTransport.symm (A.endTransport p)=p := A.endTransport.symm_apply_apply p
  unfold outputDraw
  dsimp only
  rw [transport]
  by_cases occupied : p.2 ∈ A.supports
  · have native : A.endTransport p=(runPlaquettes p.1 (A.word p.2),p.2) := A.endTransport_native p.1 p.2
    rw [native,A.endpoint_key p.1 p.2 occupied]
    rfl
  · have off : p ∉ A.inputs := fun h => occupied (A.inputs_valid h)
    rw [A.draw_zero_off_inputs hw positive free off,zero_mul,zero_mul]

def bridgeDifference (w : ℝ) (base : FillingSection L) (χ : SecondHomology L →ₗ[Bit] Bit)
    (f : Syndrome L → ℝ) : ℝ :=
  ∑ p : Syndrome L × Finset (Bond L),
    A.draw w p.1 p.2 * (f p.1 - scanSign base χ p.1 (A.word p.2)*f (runPlaquettes p.1 (A.word p.2)))^2

theorem bridgeDifference_eq_labels {w pStar : ℝ} (hw : 0 < w) (positive : 0 < pStar)
    (free : pStar ≤ graphEvent (pinchedGraph3 (L:=L) d A.port) (parameter (fun _ => w))
      (pinchedWitness3 d A.port))
    (base : FillingSection L) (χ : SecondHomology L →ₗ[Bit] Bit)
    (F ε : A.Label → ℝ)
    (phase : ∀ s ω, ω ∈ A.supports → scanSign base χ s (A.word ω)=ε (A.pair.key A.count s)) :
    A.bridgeDifference w base χ (fun s => F (A.pair.key A.count s)) =
      ∑ s : Syndrome L, syndromeMass w s *
        (F (A.pair.key A.count s)-ε (A.pair.key A.count s)*F (A.flipLabel (A.pair.key A.count s)))^2 := by
  rw [← A.draw_label_expectation hw positive free (fun k => (F k-ε k*F (A.flipLabel k))^2)]
  unfold bridgeDifference
  apply Finset.sum_congr rfl
  intro p _
  by_cases occupied : p.2 ∈ A.supports
  · simp only [phase _ _ occupied,A.endpoint_key _ _ occupied,flipLabel]
  · have off : p ∉ A.inputs := fun h => occupied (A.inputs_valid h)
    rw [A.draw_zero_off_inputs hw positive free off,zero_mul,zero_mul]

end AdjacentBridge3

end
end PaperA.Relay.ThreeTorus

-/
-- P1 END PaperA.RelayChamberThreeWitnessKeyLaw

-- P1 SOURCE PaperA.NativeCriticalWindowGeneralRates block
/-
module

public import PaperA.NativeCriticalEncodingRowClosure
public import PaperA.NativeMemoryThreshold

/-! Theorem O.1 in four dimensions for the complete single-face bath with an
arbitrary rate table above a fixed floor, on the whole cold window. -/

@[expose] public section
namespace PaperA.LowTemperature
noncomputable section

open scoped ENNReal Topology Matrix
open Filter PaperA.Targets PaperA.Ising PaperA.Ising.Xi PaperA.Ising.FreeLatticeBox
open PaperA.GibbsRegional PaperA.CompletePauliLift PaperA.LogicalFiber
open PaperA.ThermalFrameBridge PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.PauliQuotient PaperA.NativeDavies PaperA.PauliSlabScan PaperA.NativeCriticalEncoding
open PaperA.PairChainSurvival PaperA.Relay PaperA.Relay.Tube

/-- The four-dimensional case of Theorem O.1 for every complete single-face
bath whose rates obey the homogeneous floor `g`, not only the reference heat
bath: for all sufficiently large periods and every penalty in the cold window
`w_c ≤ w ≤ w_c + c/(L log L)`, the Dirichlet form of the actual rates
dominates `g' exp(-C √(L log L))` times the weighted norm on every centered
observable, hence on each of the 4095 nontrivial logical characters. -/
theorem native_four_dimensional_general_rate_gap_in_cold_window {g : ℝ} (hg : 0 < g) :
    ∃ c > (0 : ℝ), ∃ g' > (0 : ℝ), ∃ exponent > (0 : ℝ),
      ∀ᶠ n : ℕ in atTop, ∀ hN : 5 ≤ n, ∀ [NeZero n],
        ∀ w ∈ Set.Icc plusCriticalPenalty (plusCriticalPenalty+c/((n : ℝ)*Real.log n)),
        ∀ F : NativeLowTemperatureData hN, NativeHomogeneousBathFloor hN F w g →
        ∀ f : PauliClass n → ℝ, logicalAverage hN f = 0 →
          g'*Real.exp (-(exponent*Real.sqrt ((n : ℝ)*Real.log n))) *
              weightedNormSq hN (fun _ => w) (fun _ => w) f ≤
            dirichletForm hN (fun _ => w) (fun _ => w) F.rates.rate f := by
  obtain ⟨c, hc, g', hg', exponent, hexp, window⟩ :=
    native_four_dimensional_fiber_gap_in_cold_window hg
  refine ⟨c, hc, g', hg', exponent, hexp, ?_⟩
  filter_upwards [window] with n gap hN hNe w hw F floor f hf
  have compare (x : PauliClass n) (a : SingleFaceLabel n) :
      g ≤ CompletePauliLift.rate hN (fun _ => w) (fun _ => w) F.rates.rate x a *
        (1 + Real.exp (-bohrDrop hN (fun _ => w) (fun _ => w) a (syndrome hN x))) := by
    have atFloor := floor a (syndrome hN x)
    refine atFloor.trans (le_mul_of_one_le_right (hg.le.trans atFloor) ?_)
    linarith only [Real.exp_pos (-bohrDrop hN (fun _ => w) (fun _ => w) a (syndrome hN x))]
  exact (native_fiber_lower_mul_normSq_le hN w g _ hg.le (gap hN w hw) f hf).trans
    (attemptScaledHeatBathForm_le hN w g F.rates.rate compare f)

end
end PaperA.LowTemperature
-/
-- P1 END PaperA.NativeCriticalWindowGeneralRates
