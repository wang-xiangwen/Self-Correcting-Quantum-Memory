module

public import PaperA.NativeProtectionPaperFirstExit

/-!
# J.2 · Native protection at the static rate

Paper label: sr:thm:protection.

Checked Lean declarations:
- `PaperA.Ising.StaticWinding.native_paper_static_rate_protection_capped`
- `PaperA.Ising.StaticWinding.native_paper_static_rate_protection`

The following Lean source blocks belong to this result. The build restores each
block to its original module so that shared imports and private declarations
retain their original scope.
-/

-- P1 SOURCE PaperA.FKHalfSpaceSpinLimit block
/-
module

public import PaperA.FKFreeSurfaceFromWired
public import PaperA.FKHalfBoxExhaustion
public import PaperA.IsingBondOccupation
public import Mathlib.Analysis.Analytic.Uniqueness

/-! The contact response reduces to two half-space spin limits.
Analyticity and high-field agreement imply agreement at all positive
surface fields by the identity theorem. -/

@[expose] public section
namespace PaperA.FK.LocalArmDensity

noncomputable section
open scoped Classical Topology
open Filter PaperA.Ising PaperA.Ising.FreeLatticeBox Set

def isingBondIntens (β : ℝ) : ℝ := 1 - Real.exp (-2*β)

theorem isingBondIntens_mem {β : ℝ} (hβ : 0 < β) :
    0 < isingBondIntens β ∧ isingBondIntens β < 1 := by
  unfold isingBondIntens
  have up : Real.exp (-2*β) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have lo : 0 < Real.exp (-2*β) := Real.exp_pos _
  constructor <;> linarith

def halfBoxCouplings (k : ℕ) (β h : ℝ) : HalfBoxBond k → ℝ :=
  markedParameter (halfBoxFaceBonds k) (fun _ => β) (β*h)

/-- Aligned spin correlation across the contact bond, with the collapsed
boundary class acting as the reference spin. -/
def halfBoxContactSpin (full : Bool) (n : ℕ) (β h : ℝ) : ℝ :=
  let k := n+1
  let e := halfBoxContact (Nat.succ_pos n)
  let K := halfBoxCouplings k β h
  if full then
    isingCorrelation (halfBoxWiredGraph k) K ((halfBoxWiredGraph k).src e) ((halfBoxWiredGraph k).dst e)
  else
    isingCorrelation (halfBoxMixedGraph k) K ((halfBoxMixedGraph k).src e) ((halfBoxMixedGraph k).dst e)

/-- Occupation of the contact bond with the selected local boundary law. -/
def halfBoxContactOpenProbability (full : Bool) (n : ℕ) (p t : ℝ) : ℝ :=
  let k := n+1
  let e := halfBoxContact (Nat.succ_pos n)
  let q := halfBoxParameter k p t
  if full then graphEvent (halfBoxWiredGraph k) q (fun ω => e ∈ ω)
  else graphEvent (halfBoxMixedGraph k) q (fun ω => e ∈ ω)

theorem halfBoxContactOpenProbability_eq_spin (full : Bool) (n : ℕ) {β h : ℝ}
    (hβ : 0 ≤ β) (hh : 0 ≤ h) :
    halfBoxContactOpenProbability full n (isingBondIntens β) (isingBondIntens (β*h)) =
      isingBondIntens (β*h)*((1+halfBoxContactSpin full n β h)/2) := by
  let k := n+1
  let e := halfBoxContact (Nat.succ_pos n)
  let K := halfBoxCouplings k β h
  let p := isingBondIntens β
  let t := isingBondIntens (β*h)
  have K_nonneg (a : HalfBoxBond k) : 0 ≤ K a := by
    by_cases ha : a ∈ halfBoxFaceBonds k
    · simpa only [K,halfBoxCouplings,markedParameter,ha,ite_true] using mul_nonneg hβ hh
    · simpa only [K,halfBoxCouplings,markedParameter,ha,ite_false] using hβ
  have hp : (fun a => 1 - Real.exp (-2*K a)) = halfBoxParameter k p t := by
    funext a
    by_cases ha : a ∈ halfBoxFaceBonds k <;>
      simp only [K,p,t,halfBoxCouplings,halfBoxParameter,markedParameter,ha,ite_true,ite_false,isingBondIntens]
  have contact : halfBoxParameter k p t e = t := ite_eq_left (halfBoxContact_marked (Nat.succ_pos n))
  have bond : 1 - Real.exp (-2*K e) = t := (congrFun hp e).trans contact
  cases full with
  | false =>
    have free := graphEvent_occupied_eq_isingCorrelation (halfBoxMixedGraph k) K K_nonneg e
    dsimp only at free
    rw [hp,bond] at free
    exact free
  | true =>
    have wired := graphEvent_occupied_eq_isingCorrelation (halfBoxWiredGraph k) K K_nonneg e
    dsimp only at wired
    rw [hp,bond] at wired
    exact wired

theorem halfBoxOccupationGap_eq_contactSpin (n : ℕ) {β h : ℝ} (hβ : 0 ≤ β) (hh : 0 ≤ h) :
    halfBoxOccupationGap n (isingBondIntens β) (isingBondIntens (β*h)) =
      isingBondIntens (β*h)/2 * (halfBoxContactSpin true n β h - halfBoxContactSpin false n β h) := by
  let p := isingBondIntens β
  let t := isingBondIntens (β*h)
  change halfBoxContactOpenProbability true n p t - halfBoxContactOpenProbability false n p t = _
  rw [halfBoxContactOpenProbability_eq_spin true n hβ hh,
    halfBoxContactOpenProbability_eq_spin false n hβ hh]
  ring

/-- The two half-space spin limits selected by the nested FK marginals. -/
def halfBoxContactSpinLimit (full : Bool) (β h : ℝ) : ℝ :=
  let p := isingBondIntens β
  let t := isingBondIntens (β*h)
  let observe (n : ℕ) := halfBoxContactOpenProbability full n p t
  let marginal := if full then (⨅ n, observe n) else (⨆ n, observe n)
  2*marginal/t-1

set_option maxHeartbeats 1700000 in
theorem tendsto_halfBoxContactSpin (full : Bool) {β h : ℝ} (hβ : 0 < β) (hh : 0 < h) :
    Tendsto (fun n => halfBoxContactSpin full n β h) atTop (𝓝 (halfBoxContactSpinLimit full β h)) := by
  let p := isingBondIntens β
  let t := isingBondIntens (β*h)
  let q (n : ℕ) := halfBoxContactOpenProbability full n p t
  let m := if full then (⨅ n, q n) else (⨆ n, q n)
  have ht := isingBondIntens_mem (mul_pos hβ hh)
  have limits := tendsto_halfBox_contact_marginals (isingBondIntens_mem hβ) ht
  have occupation : Tendsto q atTop (𝓝 m) := by
    change Tendsto (fun n => halfBoxContactOpenProbability full n p t) atTop
      (𝓝 (if full then (⨅ n, halfBoxContactOpenProbability full n p t)
        else (⨆ n, halfBoxContactOpenProbability full n p t)))
    cases full
    · simpa only [halfBoxContactOpenProbability,Bool.false_eq_true,ite_false] using limits.1
    · simpa only [halfBoxContactOpenProbability,ite_true] using limits.2
  have read (n : ℕ) : 2*q n/t-1 = halfBoxContactSpin full n β h := by
    change 2*halfBoxContactOpenProbability full n p t/t-1 = _
    rw [halfBoxContactOpenProbability_eq_spin full n hβ.le hh.le]
    change 2*(t*((1+_)/2))/t-1 = _
    have ne : t ≠ 0 := ht.1.ne'
    field_simp
    ring
  have affine : Tendsto (fun n => 2*q n/t-1) atTop (𝓝 (2*m/t-1)) :=
    (((tendsto_const_nhds (x := (2:ℝ))).mul occupation).div_const t).sub_const 1
  have observe : (fun n => 2*q n/t-1) = fun n => halfBoxContactSpin full n β h := funext read
  change Tendsto (fun n => halfBoxContactSpin full n β h) atTop (𝓝 (2*m/t-1))
  rwa [observe] at affine

/-- Severo's half-space contact comparison follows from the limiting
spin profiles for the specified exhaustions, once they are analytic
and their high-field limits agree. -/
theorem halfSpaceContactMixing_of_analytic_spinLimits {β : ℝ} (hβ : 0 < β)
    (mFree mWired : ℝ → ℝ)
    (aFree : AnalyticOnNhd ℝ mFree (Ioi 0)) (aWired : AnalyticOnNhd ℝ mWired (Ioi 0))
    (limFree : ∀ h > 0, Tendsto (fun n => halfBoxContactSpin false n β h) atTop (𝓝 (mFree h)))
    (limWired : ∀ h > 0, Tendsto (fun n => halfBoxContactSpin true n β h) atTop (𝓝 (mWired h)))
    (high : ∀ h ≥ 1, mWired h = mFree h) :
    HalfSpaceContactMixing (isingBondIntens β) := by
  have local_eq : mWired =ᶠ[𝓝 (2:ℝ)] mFree :=
    Filter.eventually_of_mem (Ioi_mem_nhds (show (1:ℝ) < 2 by norm_num))
      (fun h hh => high h (le_of_lt hh))
  have equal := aWired.eqOn_of_preconnected_of_eventuallyEq aFree
    (convex_Ioi (0:ℝ)).isPreconnected (show (2:ℝ) ∈ Ioi 0 by norm_num) local_eq
  intro t ht
  have t₁ : t < 1 := ht.2.trans_lt (isingBondIntens_mem hβ).2
  have residue : 0 < 1-t := sub_pos.mpr t₁
  let h := -Real.log (1-t)/(2*β)
  have hp : 0 < h := by
    dsimp [h]
    apply div_pos _ (by positivity)
    exact neg_pos.mpr (Real.log_neg residue (by linarith [ht.1]))
  have bond : isingBondIntens (β*h) = t := by
    unfold isingBondIntens
    have pow : -2*(β*h) = Real.log (1-t) := by
      dsimp [h]
      field_simp [hβ.ne']
    rw [pow,Real.exp_log residue]
    ring
  have gap (n : ℕ) : halfBoxOccupationGap n (isingBondIntens β) t =
      t/2 * (halfBoxContactSpin true n β h - halfBoxContactSpin false n β h) := by
    simpa only [bond] using halfBoxOccupationGap_eq_contactSpin n hβ.le hp.le
  simp_rw [gap]
  have delta := (limWired h hp).sub (limFree h hp)
  rw [equal hp,sub_self] at delta
  simpa only [mul_zero] using (tendsto_const_nhds (x := t/2)).mul delta

/-- For the concrete half-space limits, only positive-field analyticity
and high-field agreement remain hypotheses. -/
theorem halfSpaceContactMixing_of_analytic_limits {β : ℝ} (hβ : 0 < β)
    (aFree : AnalyticOnNhd ℝ (halfBoxContactSpinLimit false β) (Ioi 0))
    (aWired : AnalyticOnNhd ℝ (halfBoxContactSpinLimit true β) (Ioi 0))
    (high : ∀ h ≥ 1, halfBoxContactSpinLimit true β h = halfBoxContactSpinLimit false β h) :
    HalfSpaceContactMixing (isingBondIntens β) :=
  halfSpaceContactMixing_of_analytic_spinLimits hβ _ _ aFree aWired
    (fun _ hh => tendsto_halfBoxContactSpin false hβ hh)
    (fun _ hh => tendsto_halfBoxContactSpin true hβ hh) high

end
end PaperA.FK.LocalArmDensity

namespace PaperA.FK.SlabEnlargement

open PaperA.FK.LocalArmDensity Set

/-- D.1 from the wired disconnection exponent and the two half-space
analytic inputs for the concrete spin limits. -/
theorem exists_admissibleTriple_of_wired_and_analytic_halfSpace {β q b : ℝ} (hβ : 0 < β)
    (below : isingBondIntens β < q) (hq : q < 1) (hb : 0 < b)
    (wired : WiredSurfaceOrder (isingBondIntens β) b)
    (aFree : AnalyticOnNhd ℝ (halfBoxContactSpinLimit false β) (Ioi 0))
    (aWired : AnalyticOnNhd ℝ (halfBoxContactSpinLimit true β) (Ioi 0))
    (high : ∀ h ≥ 1, halfBoxContactSpinLimit true β h = halfBoxContactSpinLimit false β h) :
    ∃ k c r₀, AdmissibleTriple q k c r₀ :=
  exists_admissibleTriple_of_wired_and_halfBoxMixing (isingBondIntens_mem hβ) below hq hb wired
    (halfSpaceContactMixing_of_analytic_limits hβ aFree aWired high)

end PaperA.FK.SlabEnlargement
-/
-- P1 END PaperA.FKHalfSpaceSpinLimit

-- P1 SOURCE PaperA.FKSurfaceBulkPlusLimit block
/-
module

public import PaperA.FKSurfaceBulkConnection
public import PaperA.RelayPlusMagnetizationLimit
public import PaperA.RelayLatticePlusSharpness

/-! The wired cube probabilities are the existing plus-magnetization
exhaustion. Its positive limit supplies the surface-order input. -/

@[expose] public section
namespace PaperA.Ising.FreeLatticeBox

noncomputable section
open scoped Classical BigOperators Topology NNReal
open Filter PaperA.FK PaperA.FK.LocalArmDensity PaperA.Ising.Xi PaperA.CompletePauliLift
private theorem wiredConnection_eq_plus_center {V E : Type*} [Fintype V] [Fintype E]
    (G : Graph V E) (B : Finset V) (K : E → ℝ) (u : ↥(variableInterior B)) :
    let J := G.collapseBoundary (· ∈ B)
    graphEvent J (fun e => isingBondIntens (K e)) (fun ω =>
      Reach J ω (.inl ()) (boundaryVertex (· ∈ B) u.val)) =
        PaperA.Ising.StaticWinding.conditionalCenterMean G (variableInterior B) K u 0 := by
  let J := G.collapseBoundary (· ∈ B)
  let a := boundaryVertex (· ∈ B) u.val
  let g : BoundaryVertex (· ∈ B) := .inl ()
  have mean := isingCorrelation_wired_eq_plus_center G B K u
  rw [isingCorrelation_eq_spinBond,spinCorrelation_eq_fk_connected] at mean
  have p_eq : (bondFromActivity fun e => Real.tanh (K e)) =
      fun e => isingBondIntens (K e) := funext (fk_parameter_tanh K)
  rw [p_eq] at mean
  have events : (fun ω => Reach J ω g a) = (fun ω => Reach J ω a g) := by
    funext ω
    apply propext
    exact ⟨fun h => (componentOf_eq_iff_reach J ω a g).mp
      ((componentOf_eq_iff_reach J ω g a).mpr h).symm,
      fun h => (componentOf_eq_iff_reach J ω g a).mp
        ((componentOf_eq_iff_reach J ω a g).mpr h).symm⟩
  change graphEvent J (fun e => isingBondIntens (K e)) (fun ω => Reach J ω g a) = _
  rw [events]
  exact mean

/-- Finite Edwards–Sokal identification with the existing Ising
plus-boundary exhaustion, including its indexing convention. -/
theorem wiredCubeConnection_eq_latticeBoxPlus (K : ℝ≥0) (r : ℕ) :
    wiredCubeConnection (r+1) (isingBondIntens K) = latticeBoxPlus K r := by
  have h := wiredConnection_eq_plus_center (boxGraph (r+1)) (boxOuterBoundary (r+1))
    (fun _ => (K:ℝ)) (boxArmCenter r)
  exact h.trans (latticeBoxPlus_eq_small_box K r).symm

/-- The limit of these wired FK arm probabilities is the same as the
existing thermodynamic limit of plus-boundary center magnetizations. -/
theorem tendsto_wiredCubeConnection (K : ℝ≥0) :
    Tendsto (fun r : ℕ => wiredCubeConnection (r+1) (isingBondIntens K)) atTop
      (𝓝 (⨅ r : ℕ, latticeBoxPlus K r)) := by
  simpa only [wiredCubeConnection_eq_latticeBoxPlus] using latticeBoxPlus_tendsto_inf K

private theorem isingBondIntens_strictMono : StrictMono isingBondIntens := by
  intro a b hab
  unfold isingBondIntens
  exact sub_lt_sub_left (Real.exp_lt_exp.mpr (by linarith)) 1

private theorem isingBondIntens_inv {p : ℝ} (hp : p < 1) :
    isingBondIntens (-Real.log (1-p)/2) = p := by
  unfold isingBondIntens
  rw [show -2 * (-Real.log (1-p)/2) = Real.log (1-p) by ring,
    Real.exp_log (sub_pos.mpr hp)]
  ring

private theorem wiredCube_admissible (K : ℝ≥0) :
    0 ≤ isingBondIntens K ∧ isingBondIntens K ≤ 1 := by
  unfold isingBondIntens
  have hK := K.property
  refine ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)),?_⟩
  linarith [Real.exp_pos (-2*(K:ℝ))]

private theorem latticeBoxPlus_mono_coupling (r : ℕ) : Monotone (fun K : ℝ≥0 => latticeBoxPlus K r) := by
  intro a b hab
  change latticeBoxPlus a r ≤ latticeBoxPlus b r
  rw [← wiredCubeConnection_eq_latticeBoxPlus a r,← wiredCubeConnection_eq_latticeBoxPlus b r]
  unfold wiredCubeConnection
  apply fk_monotone _ (fun _ => wiredCube_admissible a) (fun _ => wiredCube_admissible b)
  · exact fun _ => isingBondIntens_strictMono.monotone hab
  · exact fun _ _ h path => reach_mono _ h path

private theorem latticeBoxPlus_bddBelow (K : ℝ≥0) : BddBelow (Set.range (latticeBoxPlus K)) := by
  refine ⟨0,?_⟩
  rintro _ ⟨r,rfl⟩
  rw [← wiredCubeConnection_eq_latticeBoxPlus K r]
  unfold wiredCubeConnection graphEvent
  apply Finset.sum_nonneg
  intro ω _
  split
  · exact graphLaw_nonneg _ (fun _ => wiredCube_admissible K) ω
  · exact le_rfl

/-- Positive spontaneous plus magnetization supplies a single lower bound
for every site of every centered rectangle. -/
theorem latticePlusInf_le_surfaceWiredConnection {K : ℝ≥0} (hK : 0 < (K : ℝ))
    {L d : ℕ} (hpos : 0 < d) (hd : d ≤ L) (v : SurfaceVertex L L d) :
    (⨅ r : ℕ, latticeBoxPlus K r) ≤ surfaceWiredConnection L L d (isingBondIntens K) v := by
  have hp := isingBondIntens_mem hK
  have compare := wiredCubeConnection_le_surfaceWiredConnection le_rfl hd (hpos.trans_le hd) hpos v hp
  rw [wiredCubeConnection_eq_latticeBoxPlus K (2*L)] at compare
  exact (ciInf_le (latticeBoxPlus_bddBelow K) (2*L)).trans compare

/-- A coupling strictly above the formalized plus critical coupling
admits a positive bulk lower bound below it. The ordered phase is given
by nonemptiness of the set defining that critical coupling. -/
theorem exists_positive_latticePlusInf_below {β : ℝ} (above : plusCriticalCoupling < β)
    (inhabited : positivePlusCouplings.Nonempty) :
    ∃ K : ℝ≥0, 0 < (K : ℝ) ∧ (K : ℝ) < β ∧ 0 < ⨅ r : ℕ, latticeBoxPlus K r := by
  obtain ⟨a,ha,hab⟩ := exists_lt_of_csInf_lt inhabited above
  obtain ⟨ha0,positive⟩ := ha
  have lo : 0 < (a+β)/2 := by linarith
  let K : ℝ≥0 := ⟨(a+β)/2,lo.le⟩
  refine ⟨K,lo,by change (a+β)/2 < β; linarith,positive.trans_le ?_⟩
  apply le_ciInf
  intro r
  exact (ciInf_le (latticeBoxPlus_bddBelow (⟨a,ha0⟩ : ℝ≥0)) r).trans
    (latticeBoxPlus_mono_coupling r (show (⟨a,ha0⟩ : ℝ≥0) ≤ K from by
      change a ≤ (a+β)/2
      linarith))

def positiveWiredCubeParameters : Set ℝ :=
  {p : ℝ | p ∈ Set.Ico (0:ℝ) 1 ∧ 0 < ⨅ r : ℕ, wiredCubeConnection (r+1) p}

/-- The FK critical probability defined from the wired cube exhaustion,
including the all-open endpoint. -/
def wiredCubeCriticalProbability : ℝ :=
  sInf (insert 1 positiveWiredCubeParameters)

private theorem positiveWiredCubeParameters_eq :
    positiveWiredCubeParameters = isingBondIntens '' positivePlusCouplings := by
    ext p
    constructor
    · rintro ⟨interval,positive⟩
      let a := -Real.log (1-p)/2
      have ha : 0 ≤ a := by
        have h := Real.log_nonpos (sub_nonneg.mpr interval.2.le)
          (by linarith [interval.1] : 1-p ≤ 1)
        dsimp only [a]
        linarith
      have map : isingBondIntens a = p := isingBondIntens_inv interval.2
      refine ⟨a,⟨ha,?_⟩,map⟩
      have changeParameter : 0 < ⨅ r : ℕ, wiredCubeConnection (r+1) (isingBondIntens a) := by
        rwa [map]
      have cubes := funext (wiredCubeConnection_eq_latticeBoxPlus (⟨a,ha⟩ : ℝ≥0))
      exact congrArg iInf cubes ▸ changeParameter
    · rintro ⟨a,⟨ha,positive⟩,rfl⟩
      have below : isingBondIntens a < 1 := by
        unfold isingBondIntens
        linarith [Real.exp_pos (-2*a)]
      refine ⟨⟨(wiredCube_admissible ⟨a,ha⟩).1,below⟩,?_⟩
      have cubes := funext (wiredCubeConnection_eq_latticeBoxPlus (⟨a,ha⟩ : ℝ≥0))
      exact (congrArg iInf cubes).symm ▸ positive
/-- The finite-exhaustion FK threshold and the existing Ising threshold
are related by the Edwards–Sokal parameter transformation. -/
theorem wiredCubeCriticalProbability_eq_isingBondIntens
    (inhabited : positivePlusCouplings.Nonempty) :
    wiredCubeCriticalProbability = isingBondIntens plusCriticalCoupling := by
  have bounded : BddBelow positivePlusCouplings := ⟨0,fun _ h => h.choose⟩
  have lowerBound := isingBondIntens_strictMono.monotone.map_bddBelow bounded
  have nonempty : (isingBondIntens '' positivePlusCouplings).Nonempty :=
    inhabited.image isingBondIntens
  have inf_le_one : sInf (isingBondIntens '' positivePlusCouplings) ≤ 1 := by
    obtain ⟨a,ha⟩ := inhabited
    have lea : isingBondIntens a ≤ 1 := by unfold isingBondIntens; linarith [Real.exp_pos (-2*a)]
    exact (csInf_le lowerBound (Set.mem_image_of_mem isingBondIntens ha)).trans lea
  have continuous : Continuous isingBondIntens := by unfold isingBondIntens; fun_prop
  rw [wiredCubeCriticalProbability,positiveWiredCubeParameters_eq,csInf_insert lowerBound nonempty,
    inf_eq_right.mpr inf_le_one,plusCriticalCoupling]
  exact (Monotone.map_csInf_of_continuousAt continuous.continuousAt
    isingBondIntens_strictMono.monotone inhabited bounded).symm

end
end PaperA.Ising.FreeLatticeBox

namespace PaperA.FK.SlabEnlargement

noncomputable section
open scoped Classical NNReal
open PaperA.Ising.FreeLatticeBox PaperA.Ising.Xi PaperA.FK.LocalArmDensity PaperA.CompletePauliLift Set

/-- The slab network bound from a positive bulk plus magnetization at
an earlier coupling and the two half-space inputs. -/
theorem exists_admissibleTriple_of_positive_latticePlusInf {β q : ℝ} {K : ℝ≥0}
    (hK : 0 < (K : ℝ)) (span : (K : ℝ) < β) (below : isingBondIntens β < q) (hq : q < 1)
    (positive : 0 < ⨅ r : ℕ, latticeBoxPlus K r)
    (aFree : AnalyticOnNhd ℝ (halfBoxContactSpinLimit false β) (Ioi 0))
    (aWired : AnalyticOnNhd ℝ (halfBoxContactSpinLimit true β) (Ioi 0))
    (high : ∀ h ≥ 1, halfBoxContactSpinLimit true β h = halfBoxContactSpinLimit false β h) :
    ∃ k c r₀, AdmissibleTriple q k c r₀ :=
  exists_admissibleTriple_of_uniform_incident_magnetization hK.le span below hq positive
    (uniformIncidentMagnetization_of_wired_connection hK.le
      (fun _ _ hpos hd v => latticePlusInf_le_surfaceWiredConnection hK hpos hd v)) aFree aWired high

/-- The slab network bound with a coupling above the plus-magnetization
critical point and with the analytic half-space assumptions. -/
theorem exists_admissibleTriple_of_lt_plusCriticalCoupling {β q : ℝ}
    (above : plusCriticalCoupling < β) (below : isingBondIntens β < q) (hq : q < 1)
    (inhabited : positivePlusCouplings.Nonempty)
    (aFree : AnalyticOnNhd ℝ (halfBoxContactSpinLimit false β) (Ioi 0))
    (aWired : AnalyticOnNhd ℝ (halfBoxContactSpinLimit true β) (Ioi 0))
    (high : ∀ h ≥ 1, halfBoxContactSpinLimit true β h = halfBoxContactSpinLimit false β h) :
    ∃ k c r₀, AdmissibleTriple q k c r₀ := by
  obtain ⟨K,hK,span,positive⟩ := exists_positive_latticePlusInf_below above inhabited
  exact exists_admissibleTriple_of_positive_latticePlusInf hK span below hq positive aFree aWired high

/-- The slab network bound above the FK wired-exhaustion critical
probability, given the half-space input below the target intensity. -/
theorem exists_admissibleTriple_of_wiredCubeCriticalProbability_lt {q : ℝ}
    (hq₀ : 0 < q) (hq₁ : q < 1) (above : wiredCubeCriticalProbability < q)
    (aFree : ∀ β, 0 < β → isingBondIntens β < q →
      AnalyticOnNhd ℝ (halfBoxContactSpinLimit false β) (Ioi 0))
    (aWired : ∀ β, 0 < β → isingBondIntens β < q →
      AnalyticOnNhd ℝ (halfBoxContactSpinLimit true β) (Ioi 0))
    (high : ∀ β, 0 < β → isingBondIntens β < q →
      ∀ h ≥ 1, halfBoxContactSpinLimit true β h = halfBoxContactSpinLimit false β h) :
    ∃ k c r₀, AdmissibleTriple q k c r₀ := by
  have inhabited : positivePlusCouplings.Nonempty := by
    have h : sInf (insert 1 (isingBondIntens '' positivePlusCouplings)) < q := by
      simpa only [wiredCubeCriticalProbability,positiveWiredCubeParameters_eq] using above
    obtain ⟨p,hp,pq⟩ := exists_lt_of_csInf_lt (Set.insert_nonempty _ _) h
    rcases Set.mem_insert_iff.mp hp with heq | ⟨a,ha,_⟩
    · linarith
    · exact ⟨a,ha⟩
  let cap := -Real.log (1-q)/2
  have cap_pos : 0 < cap := by
    have h := Real.log_neg (sub_pos.mpr hq₁) (by linarith : 1-q < 1)
    dsimp only [cap]
    linarith
  have cap_eq : isingBondIntens cap = q := isingBondIntens_inv hq₁
  have crit_lt : plusCriticalCoupling < cap := by
    apply isingBondIntens_strictMono.lt_iff_lt.mp
    rwa [wiredCubeCriticalProbability_eq_isingBondIntens inhabited,← cap_eq] at above
  let floor := max 0 plusCriticalCoupling
  let β := (floor+cap)/2
  have lt_cap : floor < cap := max_lt cap_pos crit_lt
  have floor_le : 0 ≤ floor := le_max_left _ _
  have hβ : 0 < β := by dsimp only [β]; linarith
  have aboveβ : plusCriticalCoupling < β :=
    (le_max_right 0 plusCriticalCoupling).trans_lt (by dsimp only [β]; linarith)
  have below : isingBondIntens β < q := by
    rw [← cap_eq]
    apply isingBondIntens_strictMono
    dsimp only [β]
    linarith
  exact exists_admissibleTriple_of_lt_plusCriticalCoupling aboveβ below hq₁ inhabited
    (aFree β hβ below) (aWired β hβ below) (high β hβ below)

end
end PaperA.FK.SlabEnlargement
-/
-- P1 END PaperA.FKSurfaceBulkPlusLimit

-- P1 SOURCE PaperA.FKSurfaceFaceBonds block
/-
module

public import PaperA.FKFreeBoxArmCover
public import PaperA.FKSurfaceLateralCount

/-! The induced surface-tension rectangle and its actual face-incident bonds. -/

@[expose] public section
namespace PaperA.Ising.FreeLatticeBox

noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.FK PaperA.Ising PaperA.FK.LocalArmDensity PaperA.NativeCellGap

def surfaceInRectangle (T L d : ℕ) (v : BoxVertex T) : Prop :=
  ∀ j, nearPort (if j = Fin.last 3 then d else L) T (CubeCoord v j)

abbrev SurfaceVertex (T L d : ℕ) := {v : BoxVertex T // surfaceInRectangle T L d v}

abbrev SurfaceBond (T L d : ℕ) := {e : BoxBond T //
  surfaceInRectangle T L d ((boxGraph T).src e) ∧ surfaceInRectangle T L d ((boxGraph T).dst e)}

def surfaceRectangleGraph (T L d : ℕ) : Graph (SurfaceVertex T L d) (SurfaceBond T L d) where
  src e := ⟨(boxGraph T).src e.val,e.property.1⟩
  dst e := ⟨(boxGraph T).dst e.val,e.property.2⟩

def surfaceRectangleEmbedding (T L d : ℕ) :
    (surfaceRectangleGraph T L d).Embedding (boxGraph T) where
  vertex := Function.Embedding.subtype _
  edge := Function.Embedding.subtype _
  src_eq _ := rfl
  dst_eq _ := rfl

def surfaceNormalFace (T d : ℕ) (upper : Bool) (v : BoxVertex T) : Prop :=
  (v (Fin.last 3)).val = if upper then T+d else T-d

def surfaceRectangleCrossing (T L d : ℕ) (ω : Finset (SurfaceBond T L d)) : Prop :=
  ∃ u v : SurfaceVertex T L d, surfaceNormalFace T d false u.val ∧
    surfaceNormalFace T d true v.val ∧ Reach (surfaceRectangleGraph T L d) ω u v

theorem surfaceRectangleCrossing.mono {T L d : ℕ} {a b : Finset (SurfaceBond T L d)}
    (hab : a ⊆ b) : surfaceRectangleCrossing T L d a → surfaceRectangleCrossing T L d b := by
  rintro ⟨u,v,lower,upper,path⟩
  exact ⟨u,v,lower,upper,reach_mono _ hab path⟩

private theorem surfaceReach_iff {T L d : ℕ} (ω : Finset (BoxBond T))
    (u v : SurfaceVertex T L d) :
    Reach (surfaceRectangleGraph T L d) ((surfaceRectangleEmbedding T L d).restrict ω) u v ↔
      Relation.ReflTransGen (fun x y => Step (boxGraph T) ω x y ∧
        surfaceInRectangle T L d x ∧ surfaceInRectangle T L d y) u.val v.val := by
  let e := surfaceRectangleEmbedding T L d
  constructor
  · intro path
    apply Relation.ReflTransGen.lift Subtype.val _ u v path
    rintro a b ⟨f,hf,ends⟩
    refine ⟨⟨f.val,(e.mem_restrict _ _).mp hf,?_⟩,a.property,b.property⟩
    exact ends.elim (fun h => Or.inl ⟨congrArg Subtype.val h.1, congrArg Subtype.val h.2⟩)
      (fun h => Or.inr ⟨congrArg Subtype.val h.1, congrArg Subtype.val h.2⟩)
  · have step_inside (a b : SurfaceVertex T L d) (link : Step (boxGraph T) ω a.val b.val) :
        Step (surfaceRectangleGraph T L d) (e.restrict ω) a b := by
      obtain ⟨f,hf,ends⟩ := link
      have inside : surfaceInRectangle T L d ((boxGraph T).src f) ∧
          surfaceInRectangle T L d ((boxGraph T).dst f) := by
        rcases ends with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
        · rw [h₁,h₂]
          exact ⟨a.property,b.property⟩
        · rw [h₁,h₂]
          exact ⟨b.property,a.property⟩
      refine ⟨⟨f,inside⟩,(e.mem_restrict ω ⟨f,inside⟩).2 hf,?_⟩
      exact ends.elim (fun h => Or.inl ⟨Subtype.ext h.1,Subtype.ext h.2⟩)
        (fun h => Or.inr ⟨Subtype.ext h.1,Subtype.ext h.2⟩)
    have liftPath {a b : BoxVertex T}
        (path : Relation.ReflTransGen (fun x y => Step (boxGraph T) ω x y ∧
          surfaceInRectangle T L d x ∧ surfaceInRectangle T L d y) a b) :
        ∀ ha hb, Reach (surfaceRectangleGraph T L d) (e.restrict ω) ⟨a,ha⟩ ⟨b,hb⟩ := by
      induction path with
      | refl => intro ha hb; exact .refl
      | tail _ link ih =>
        intro ha hb
        exact (ih ha link.2.1).tail (step_inside ⟨_,link.2.1⟩ ⟨_,hb⟩ link.1)
    exact fun path => liftPath path u.property v.property

/-- The induced graph sees exactly the original internal crossing event. -/
theorem freeTransverseCrossing_iff_surfaceRectangle {T L d : ℕ} (hd : d ≤ T)
    (ω : Finset (BoxBond T)) :
    FreeTransverseCrossing T L d ω ↔
      surfaceRectangleCrossing T L d ((surfaceRectangleEmbedding T L d).restrict ω) := by
  constructor
  · rintro ⟨u,v,hu,hv,lower,upper,path⟩
    have low : (u (Fin.last 3)).val = T-d := by
      change (u (Fin.last 3)).val+d = T at lower
      omega
    exact ⟨⟨u,hu⟩,⟨v,hv⟩,low,upper,(surfaceReach_iff ω ⟨u,hu⟩ ⟨v,hv⟩).2 path⟩
  · rintro ⟨u,v,lower,upper,path⟩
    have low : (u.val (Fin.last 3)).val+d = T := by
      change (u.val (Fin.last 3)).val = T-d at lower
      omega
    exact ⟨u.val,v.val,u.property,v.property,low,upper,(surfaceReach_iff ω u v).1 path⟩

/-- Opening the exterior cube bonds increases the probability of an
internal crossing, so the free rectangle controls failure in the cube. -/
theorem freeTransverseFailure_le_surfaceRectangle {T L d : ℕ} (hd : d ≤ T) {p : ℝ}
    (hp : 0 ≤ p ∧ p ≤ 1) :
    graphEvent (boxGraph T) (fun _ => p) (fun ω => ¬ FreeTransverseCrossing T L d ω) ≤
      graphEvent (surfaceRectangleGraph T L d) (fun _ => p) (fun ω => ¬ surfaceRectangleCrossing T L d ω) := by
  let e := surfaceRectangleEmbedding T L d
  have inclusion := graphEvent_restrict_ge e (fun _ => hp) (surfaceRectangleCrossing T L d)
    (fun _ _ h => surfaceRectangleCrossing.mono h)
  have event_eq : surfaceRectangleCrossing T L d ∘ e.restrict = FreeTransverseCrossing T L d := by
    funext ω
    exact propext (freeTransverseCrossing_iff_surfaceRectangle hd ω).symm
  rw [event_eq] at inclusion
  rw [graphEvent_compl _ (fun _ => hp),graphEvent_compl _ (fun _ => hp)]
  exact sub_le_sub_left inclusion 1

/-- A vertex of either normal face in at least one lateral strip. -/
def surfaceEndRim (T L d w : ℕ) (v : BoxVertex T) : Prop :=
  (surfaceNormalFace T d false v ∨ surfaceNormalFace T d true v) ∧
    ∃ k, surfaceLateralStrip T L d w k v

private theorem surfaceEndRim_card_le {T L d : ℕ} (hL : L ≤ T) (w : ℕ) :
    Fintype.card {v : BoxVertex T // surfaceEndRim T L d w v} ≤ 12*(w+1)*(2*L+1)^2 := by
  let S := {v : BoxVertex T // surfaceEndRim T L d w v}
  let C := {v : BoxVertex T // ∃ k, surfaceLateralStrip T L 0 w k v}
  let flatten (v : BoxVertex T) : BoxVertex T :=
    Fin.lastCases ⟨T,by omega⟩ (fun j => v j.castSucc)
  let code (v : S) : Bool × C :=
    (decide (surfaceNormalFace T d true v.val), ⟨flatten v.val, by
      obtain ⟨k,strip⟩ := v.property.2
      refine ⟨k,?_,?_,?_⟩
      · simpa only [flatten,Fin.lastCases_castSucc] using strip.1
      · have height : flatten v.val (Fin.last 3) = ⟨T,by omega⟩ := Fin.lastCases_last
        change T-0 ≤ (flatten v.val (Fin.last 3)).val ∧ (flatten v.val (Fin.last 3)).val ≤ T+0
        rw [height]
        simp
      · simpa only [flatten,Fin.lastCases_castSucc] using strip.2.2⟩)
  have injective : Function.Injective code := by
    intro a b eq
    apply Subtype.ext
    funext j
    induction j using Fin.lastCases with
    | cast j =>
      have h := congrArg (fun x : Bool × C => x.2.val j.castSucc) eq
      simpa only [code,flatten,Fin.lastCases_castSucc] using h
    | last =>
      have same : surfaceNormalFace T d true a.val ↔ surfaceNormalFace T d true b.val :=
        decide_eq_decide.mp (congrArg Prod.fst eq)
      apply Fin.ext
      by_cases upper : surfaceNormalFace T d true a.val
      · exact upper.trans (same.mp upper).symm
      · exact (a.property.1.resolve_right upper).trans
          (b.property.1.resolve_right (mt same.mpr upper)).symm
  have base : Fintype.card C ≤ 6*(w+1)*(2*L+1)^2 := by
    simpa [C] using surfaceLateralRim_card_le hL (Nat.zero_le T) w
  calc
    _ ≤ Fintype.card (Bool × C) := Fintype.card_le_of_injective code injective
    _ = 2*Fintype.card C := by simp
    _ ≤ 2*(6*(w+1)*(2*L+1)^2) := Nat.mul_le_mul_left 2 base
    _ = _ := by ring

/-- An internal rectangle bond with an endpoint on one of the two normal faces. -/
def surfaceFaceIncident {T L d : ℕ} (e : SurfaceBond T L d) : Prop :=
  ∃ upper, surfaceNormalFace T d upper ((boxGraph T).src e.val) ∨
    surfaceNormalFace T d upper ((boxGraph T).dst e.val)

/-- An internal rectangle bond with a normal-face endpoint close to a lateral face. -/
def surfaceEndRimIncident {T L d : ℕ} (w : ℕ) (e : SurfaceBond T L d) : Prop :=
  surfaceEndRim T L d w ((boxGraph T).src e.val) ∨ surfaceEndRim T L d w ((boxGraph T).dst e.val)

theorem surfaceEndRimIncident_face {T L d w : ℕ} {e : SurfaceBond T L d}
    (h : surfaceEndRimIncident w e) : surfaceFaceIncident e := by
  rcases h with hs | hd
  · exact hs.1.elim (fun q => ⟨false,Or.inl q⟩) (fun q => ⟨true,Or.inl q⟩)
  · exact hd.1.elim (fun q => ⟨false,Or.inr q⟩) (fun q => ⟨true,Or.inr q⟩)

private theorem boxBond_eq_of_axis_dst {T : ℕ} {a b : BoxBond T}
    (direction : a.val.1 = b.val.1) (dst : (boxGraph T).dst a = (boxGraph T).dst b) : a = b := by
  apply Subtype.ext
  refine Prod.ext direction ?_
  funext j
  apply Fin.ext
  have h := congrArg (fun v : BoxVertex T => (v j).val) dst
  rw [boxGraph_dst_val,boxGraph_dst_val,direction] at h
  exact Nat.add_right_cancel h

/-- A face vertex has at most eight incident box bonds. Counting only
vertices of the end-face strips removes the factor of the normal width. -/
theorem surfaceEndRimIncident_card_le {T L d : ℕ} (hL : L ≤ T) (w : ℕ) :
    Fintype.card {e : SurfaceBond T L d // surfaceEndRimIncident w e} ≤
      96*(w+1)*(2*L+1)^2 := by
  let S := {e : SurfaceBond T L d // surfaceEndRimIncident w e}
  let R := {v : BoxVertex T // surfaceEndRim T L d w v}
  let C := Axis × Bool × R
  let code (e : S) : C := (e.val.val.val.1,
    if h : surfaceEndRim T L d w ((boxGraph T).src e.val.val) then
      (true,⟨_,h⟩) else (false,⟨_,e.property.resolve_left h⟩))
  have injective : Function.Injective code := by
    intro a b eq
    have axis : a.val.val.val.1 = b.val.val.val.1 := congrArg (fun c : C => c.1) eq
    have sameSide := congrArg (fun c : C => c.2.1) eq
    have sameEnd := congrArg (fun c : C => c.2.2.val) eq
    apply Subtype.ext
    apply Subtype.ext
    by_cases ha : surfaceEndRim T L d w ((boxGraph T).src a.val.val) <;>
      by_cases hb : surfaceEndRim T L d w ((boxGraph T).src b.val.val)
    · have src : (boxGraph T).src a.val.val = (boxGraph T).src b.val.val := by
        simpa [code,ha,hb] using sameEnd
      exact Subtype.ext (Prod.ext axis src)
    · simp [code,ha,hb] at sameSide
    · simp [code,ha,hb] at sameSide
    · exact boxBond_eq_of_axis_dst axis (by simpa [code,ha,hb] using sameEnd)
  calc
    _ ≤ Fintype.card C := Fintype.card_le_of_injective code injective
    _ = 8*Fintype.card R := by simp [C]; omega
    _ ≤ 8*(12*(w+1)*(2*L+1)^2) := Nat.mul_le_mul_left 8 (surfaceEndRim_card_le hL w)
    _ = _ := by ring

/-- The marked bond set for varying the normal-face parameters. -/
def surfaceFaceBonds (T L d : ℕ) : Finset (SurfaceBond T L d) :=
  Finset.univ.filter surfaceFaceIncident

/-- The subset of marked bonds whose face endpoint is in a lateral strip. -/
def surfaceEndRimBonds (T L d w : ℕ) : Finset (SurfaceBond T L d) :=
  Finset.univ.filter (surfaceEndRimIncident w)

theorem surfaceEndRimBonds_subset (T L d w : ℕ) :
    surfaceEndRimBonds T L d w ⊆ surfaceFaceBonds T L d := by
  intro e he
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,surfaceEndRimIncident_face (Finset.mem_filter.mp he).2⟩

theorem surfaceEndRimBonds_card_le {T L d : ℕ} (hL : L ≤ T) (w : ℕ) :
    (surfaceEndRimBonds T L d w).card ≤ 96*(w+1)*(2*L+1)^2 := by
  simpa only [surfaceEndRimBonds,Fintype.card_subtype] using surfaceEndRimIncident_card_le hL w

end
end PaperA.Ising.FreeLatticeBox
-/
-- P1 END PaperA.FKSurfaceFaceBonds

-- P1 SOURCE PaperA.FKSurfaceWiredTransfer block
/-
module

public import PaperA.FKSurfaceWiredRectangle

/-! Apply the wired-to-free response bound to the actual inner crossing event. -/

@[expose] public section
namespace PaperA.Ising.FreeLatticeBox

noncomputable section
open scoped Classical
open PaperA.FK PaperA.Ising PaperA.FK.LocalArmDensity
open MeasureTheory Set

/-- Failure of a crossing inside normal radius `r`, read from the
physical bond labels of the enclosing rectangle of radius `d`. -/
def surfaceInnerFailure (T L : ℕ) {r d : ℕ} (h : r ≤ d)
    (ω : Finset (SurfaceBond T L d)) : Prop :=
  ¬ surfaceRectangleCrossing T L r ((surfaceNestedEmbedding T L h).restrict ω)

theorem surfaceInnerFailure.antitone {T L r d : ℕ} (h : r ≤ d) {a b : Finset (SurfaceBond T L d)}
    (sub : a ⊆ b) : surfaceInnerFailure T L h b → surfaceInnerFailure T L h a :=
  fun nope path => nope (surfaceRectangleCrossing.mono
    ((surfaceNestedEmbedding T L h).restrict_mono sub) path)

private theorem reach_empty_eq {V E : Type*} (G : Graph V E) {u v : V}
    (path : Reach G ∅ u v) : u = v := by
  induction path with
  | refl => rfl
  | tail _ link _ =>
    obtain ⟨e,he,_⟩ := link
    exact (Finset.notMem_empty e he).elim

theorem surfaceInnerFailure_empty {T L r d : ℕ} (h : r ≤ d) (_rT : r ≤ T) (hr : 0 < r) :
    surfaceInnerFailure T L h ∅ := by
  have empty : (surfaceNestedEmbedding T L h).restrict ∅ = ∅ := by
    ext e
    simp
  unfold surfaceInnerFailure
  rw [empty]
  rintro ⟨a,b,lower,upper,path⟩
  rw [reach_empty_eq _ path] at lower
  change (b.val (Fin.last 3)).val = T-r at lower
  change (b.val (Fin.last 3)).val = T+r at upper
  omega

theorem surfaceInnerFailure_closedFaces_eq {T L r d : ℕ} (hd : d ≤ T) (hrd : r < d) (p : ℝ) :
    graphEvent (surfaceMixedGraph T L d) (markedParameter (surfaceFaceBonds T L d) (fun _ => p) 0)
      (surfaceInnerFailure T L hrd.le) =
    graphEvent (surfaceRectangleGraph T L (d-1)) (fun _ => p)
      (surfaceInnerFailure T L (by omega : r ≤ d-1)) := by
  let e := surfaceMixedInnerEmbedding T L d hd (by omega)
  let i := surfaceNestedEmbedding T L (by omega : r ≤ d-1)
  let j := surfaceNestedEmbedding T L hrd.le
  have read (ω : Finset (SurfaceBond T L d)) :
      i.restrict (e.restrict ω) = j.restrict ω := by
    ext a
    rw [Graph.Embedding.mem_restrict,Graph.Embedding.mem_restrict,Graph.Embedding.mem_restrict]
    rfl
  have event_eq : surfaceInnerFailure T L hrd.le =
      fun ω => surfaceInnerFailure T L (by omega : r ≤ d-1) (e.restrict ω) := by
    funext ω
    change (¬ surfaceRectangleCrossing T L r (j.restrict ω)) =
      (¬ surfaceRectangleCrossing T L r (i.restrict (e.restrict ω)))
    rw [read]
  rw [event_eq]
  exact surfaceMixed_closedFaces_eq hd (by omega) p _

/-- The free outer cube sees no larger inner failure probability
than the mixed rectangle after closing its marked face bonds. -/
theorem freeTransverseFailure_le_closedFaces {T L r d : ℕ} (hd : d ≤ T) (hrd : r < d) {p : ℝ}
    (hp : 0 ≤ p ∧ p ≤ 1) :
    graphEvent (boxGraph T) (fun _ => p) (fun ω => ¬ FreeTransverseCrossing T L r ω) ≤
    graphEvent (surfaceMixedGraph T L d) (markedParameter (surfaceFaceBonds T L d) (fun _ => p) 0)
      (surfaceInnerFailure T L hrd.le) := by
  let e := surfaceRectangleEmbedding T L (d-1)
  let i := surfaceNestedEmbedding T L (by omega : r ≤ d-1)
  let j := surfaceRectangleEmbedding T L r
  let C (ω : Finset (SurfaceBond T L (d-1))) := surfaceRectangleCrossing T L r (i.restrict ω)
  have read (ω : Finset (BoxBond T)) :
      i.restrict (e.restrict ω) = j.restrict ω := by
    ext a
    rw [Graph.Embedding.mem_restrict,Graph.Embedding.mem_restrict,Graph.Embedding.mem_restrict]
    rfl
  have eq : C ∘ e.restrict = FreeTransverseCrossing T L r := by
    funext ω
    change surfaceRectangleCrossing T L r (i.restrict (e.restrict ω)) =
      FreeTransverseCrossing T L r ω
    rw [read]
    exact propext (freeTransverseCrossing_iff_surfaceRectangle (by omega) ω).symm
  have compare := graphEvent_restrict_ge e (fun _ => hp) C (fun _ _ h =>
    surfaceRectangleCrossing.mono (i.restrict_mono h))
  rw [eq] at compare
  rw [surfaceInnerFailure_closedFaces_eq hd hrd,graphEvent_compl (boxGraph T) (fun _ => hp)]
  change 1 - graphEvent (boxGraph T) (fun _ => p) _ ≤
    graphEvent (surfaceRectangleGraph T L (d-1)) (fun _ => p) (fun ω => ¬ C ω)
  rw [graphEvent_compl _ (fun _ => hp)]
  exact sub_le_sub_left compare 1

/-- The marked face bonds outside the lateral rim. -/
def surfaceFarFaceBonds (T L d w : ℕ) : Finset (SurfaceBond T L d) :=
  @SDiff.sdiff _ (@Finset.instSDiff _ (fun a b => Classical.propDecidable (a = b)))
    (surfaceFaceBonds T L d) (surfaceEndRimBonds T L d w)

/-- Actual rectangular version of the wired-to-free inequality. The
remaining far-bond input is a bound on occupation drops in the mixed law. -/
theorem freeTransverseFailure_le_exp_of_wiredRectangle {T L r d : ℕ} (hd : d ≤ T)
    (hrd : r < d) (hr : 0 < r) (w : ℕ) {p : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    (g : ℝ → ℝ) (integrable : IntervalIntegrable (fun t => g t/(t*(1-t))) volume 0 p)
    (gap : ∀ t ∈ Ioo (0:ℝ) p, ∀ e ∈ surfaceFarFaceBonds T L d w,
      occupationDrop (surfaceMixedGraph T L d)
        (markedParameter (surfaceFaceBonds T L d) (fun _ => p) t)
        (surfaceInnerFailure T L hrd.le) e ≤ g t)
    (exponent : ℝ)
    (wired : graphEvent (surfaceWiredGraph T L d) (Sum.elim (fun _ => p) (fun _ => 1))
      (fun ω => surfaceInnerFailure T L hrd.le ω.toLeft) ≤ Real.exp exponent) :
    graphEvent (boxGraph T) (fun _ => p) (fun ω => ¬ FreeTransverseCrossing T L r ω) ≤
      Real.exp (exponent + (Fintype.card (SurfaceLateralWire T L d) : ℝ)*Real.log 2 +
        ((surfaceEndRimBonds T L d w).card : ℝ)*p/(1-p) +
        ((surfaceFarFaceBonds T L d w).card : ℝ)*
          (∫ t in (0:ℝ)..p, g t/(t*(1-t)))) := by
  let B := surfaceFaceBonds T L d
  let S := surfaceEndRimBonds T L d w
  let D := surfaceInnerFailure T L hrd.le
  have full : markedParameter B (fun _ => p) p = (fun _ => p) := by
    funext e
    simp [markedParameter]
  have hWired : graphEvent ((surfaceMixedGraph T L d).addWires (surfaceLateralWires T L d))
      (Sum.elim (markedParameter B (fun _ => p) p) (fun _ => 1))
      (fun ω => D ω.toLeft) ≤ Real.exp exponent := by
    rw [full]
    exact wired
  have response := graphEvent_marked_zero_le_exp_of_wired (surfaceMixedGraph T L d)
    (surfaceLateralWires T L d) B S (surfaceEndRimBonds_subset T L d w) (fun _ => p)
    (fun _ => ⟨hp.le,hp₁⟩) D (fun _ _ h => surfaceInnerFailure.antitone hrd.le h)
    (surfaceInnerFailure_empty hrd.le (by omega) hr) hp hp₁ g integrable gap exponent hWired
  exact (freeTransverseFailure_le_closedFaces hd hrd ⟨hp.le,hp₁.le⟩).trans response

end
end PaperA.Ising.FreeLatticeBox
-/
-- P1 END PaperA.FKSurfaceWiredTransfer

-- P1 SOURCE PaperA.IsingStaticBallBoundaryResponse block
/-
module

public import PaperA.IsingStaticBoundaryFieldSupport
public import PaperA.IsingStaticFieldOrder

/-! The boundary response of a small torus ball consumes explicit
finite GHS and free interior two-point decay inputs. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus
open PaperA.Relay.Exchange

/-- The nonnegative-field concavity consequence of the finite GHS inequality. -/
def NonnegativeFieldMagnetizationConcavity : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (K : E → ℝ) (b : V → ℝ),
    (∀ e, 0 ≤ K e) → (∀ z, 0 ≤ b z) → ∀ u,
      ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fieldIsingMagnetization G K b u)

def BallInteriorCorrelationDecay (w A m : ℝ) : Prop :=
  ∀ (L : ℕ) [NeZero L] (center : Vertex L) (R : ℕ), 5 ≤ L → 2*(R+1) < L →
    ∀ (S : Finset (Bond L)) (u v : ↥(finiteGraphBall center R)),
      isingCorrelation (interiorGraph (graph L) (finiteGraphBall center R))
        (fun e => cavityIsingCoupling S w e.val) u v ≤
      A*Real.exp (-(m*(distance u.val v.val : ℝ)))

def ballBoundaryResponseBound (w A m : ℝ) (R : ℕ) : ℝ :=
  (2*(R : ℝ)+1)^4 * (8*Real.artanh (Real.exp (-w))) * (A*Real.exp (-(m*((R : ℝ)-1))))

theorem cavityIsingCoupling_nonneg {E : Type*} (S : Finset E) (w : ℝ) (e : E) :
    0 ≤ cavityIsingCoupling S w e := by
  unfold cavityIsingCoupling
  split
  · exact Real.artanh_nonneg (Real.exp_nonneg _)
  · exact le_rfl

theorem cavityIsingCoupling_le {E : Type*} (S : Finset E) (w : ℝ) (e : E) :
    cavityIsingCoupling S w e ≤ Real.artanh (Real.exp (-w)) := by
  unfold cavityIsingCoupling
  split
  · exact le_rfl
  · exact Real.artanh_nonneg (Real.exp_nonneg _)

theorem native_ball_boundary_response {L : ℕ} [NeZero L] (hL : 5 ≤ L)
    {w A m : ℝ} (hA : 0 ≤ A) (hm : 0 ≤ m) (hGHS : NonnegativeFieldMagnetizationConcavity)
    (hDecay : BallInteriorCorrelationDecay w A m) (center : Vertex L) {R : ℕ}
    (hR : 2*(R+1) < L) (S : Finset (Bond L)) (u : ↥(finiteGraphBall center R))
    (hu : distance center u.val ≤ 1) :
    fieldIsingMagnetization (interiorGraph (graph L) (finiteGraphBall center R))
      (fun e => cavityIsingCoupling S w e.val)
      (exteriorSpinField (graph L) (finiteGraphBall center R) (cavityIsingCoupling S w) 0) u 1 ≤
    ballBoundaryResponseBound w A m R := by
  let B := finiteGraphBall center R
  let K := cavityIsingCoupling S w
  let H := 8*Real.artanh (Real.exp (-w))
  let g := A*Real.exp (-(m*((R : ℝ)-1)))
  let b := exteriorSpinField (graph L) B K 0
  let Bdry := interiorBoundarySites (graph L) B
  have hK (e : Bond L) : 0 ≤ K e := cavityIsingCoupling_nonneg S w e
  have hb (v : ↥B) : 0 ≤ b v := exteriorSpinField_all_plus_nonneg (graph L) B K hK v
  have hc := hGHS (interiorGraph (graph L) B) (fun e => K e.val)
    b (fun e => hK e.val) hb u
  have hSupport : ∀ v ∉ Bdry, b v=0 := fun v hv =>
    exteriorSpinField_all_plus_outside_boundary _ _ _ v hv
  have hMax : 0 ≤ Real.artanh (Real.exp (-w)) := Real.artanh_nonneg (Real.exp_nonneg _)
  have hbnd : ∀ v ∈ Bdry, 0 ≤ b v ∧ b v ≤ H := fun v _ => ⟨hb v,torus_all_plus_field_le_eight
    hL B K hMax (cavityIsingCoupling_le S w) v⟩
  have hPair (v : ↥B) (hv : v ∈ Bdry) :
      isingCorrelation (interiorGraph (graph L) B) (fun e => K e.val) u v ≤ g := by
    apply (hDecay L center R hL hR S u v).trans
    have hdist := finiteGraphBall_boundary_site_distance hL center R v hv
    have ht := distance_triangle center u.val v.val
    have hgap : (R : ℝ) - 1 ≤ (distance u.val v.val : ℝ) := by
      have hNat : R ≤ distance u.val v.val + 1 := by omega
      have hr : (R : ℝ) ≤ (distance u.val v.val : ℝ)+1 := by exact_mod_cast hNat
      linarith
    apply mul_le_mul_of_nonneg_left _ hA
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (mul_le_mul_of_nonneg_left hgap hm)
  have h := fieldIsingMagnetization_boundary_bound (interiorGraph (graph L) B) (fun e => K e.val)
    b u Bdry (show 0 ≤ g by unfold g; positivity) hc hSupport hbnd hPair
  have hCard : (Bdry.card : ℝ) ≤ (2*(R : ℝ)+1)^4 := by
    exact_mod_cast interiorBoundarySites_card_le_ball center (by omega : 2*R < L)
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hCard (show 0 ≤ H by unfold H; positivity))
    (show 0 ≤ g by unfold g; positivity))

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticBallBoundaryResponse

-- P1 SOURCE PaperA.IsingStaticCoverBallPlus block
/-
module

public import PaperA.IsingStaticCoverBallRelabel
public import PaperA.IsingStaticFieldRelabel
public import PaperA.IsingStaticBoundaryMixtureCoupling

/-! Matched deletion patterns give one common all-plus endpoint law.
The common field includes exactly the paired exterior crossing bonds. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus
open PaperA.Relay.Exchange

variable {L : ℕ} [NeZero L] [NeZero (2*L)]

theorem boundaryBondAt_hits (G : Graph V E) (B : Finset V) (z : ↥B) (e : E)
    (he : hasBoundaryBondAt G B z e) : Hits G (↑B : Set V) e := by
  rcases he with h | h
  · exact .inl (h.1.symm ▸ z.property)
  · exact .inr (h.1.symm ▸ z.property)

theorem graphBall_coe (u : Vertex L) (R : ℕ) :
    (↑(finiteGraphBall u R) : Set (Vertex L)) = graphBall u R := by
  ext v
  exact mem_finiteGraphBall u v R

def coverBallBoundaryBondEquiv (hL : 5 ≤ L) (u : Vertex (2*L)) {R : ℕ} (hR : 2*(R+1) < L)
    (z : ↥(finiteGraphBall u R)) :
    ↥(boundaryBondsAt (graph (2*L)) (finiteGraphBall u R) z) ≃
      ↥(boundaryBondsAt (graph L) (finiteGraphBall (coverBase u) R)
        ((coverBallInteriorRelabel hL u hR).vertex z)) := by
  let baseZ := (coverBallInteriorRelabel hL u hR).vertex z
  let B := finiteGraphBall u R
  let B₀ := finiteGraphBall (coverBase u) R
  let p := coverBondBase hL
  have hB := cover_ball_incident_bijective hL u hR
  have hInc (e : ↥(boundaryBondsAt (graph (2*L)) B z)) :
      Hits (graph (2*L)) (graphBall u R) e.val := by
    rw [← graphBall_coe]
    exact boundaryBondAt_hits _ _ _ _ (Finset.mem_filter.mp e.property).2
  refine Equiv.ofBijective (fun e => ⟨p e.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (cover_incident_boundary_at_iff hL u hR z e.val (hInc e)).mpr (Finset.mem_filter.mp e.property).2⟩⟩) ⟨?_,?_⟩
  · intro e f hef
    exact Subtype.ext (hB.injOn (hInc e) (hInc f) (congrArg Subtype.val hef))
  · intro e
    have hEdge : hasBoundaryBondAt (graph L) B₀ baseZ e.val := (Finset.mem_filter.mp e.property).2
    have hBaseInc : Hits (graph L) (graphBall (coverBase u) R) e.val := by
      rw [← graphBall_coe]
      exact boundaryBondAt_hits _ _ _ _ hEdge
    obtain ⟨f,hIncF,hProj⟩ := hB.surjOn hBaseInc
    have hCoverEdge := (cover_incident_boundary_at_iff hL u hR z f hIncF).mp
      (hProj.symm ▸ hEdge)
    exact ⟨⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hCoverEdge⟩⟩,Subtype.ext hProj⟩

@[simp] theorem coverBallBoundaryBondEquiv_val (hL : 5 ≤ L) (u : Vertex (2*L)) {R : ℕ}
    (hR : 2*(R+1) < L) (z : ↥(finiteGraphBall u R))
    (f : ↥(boundaryBondsAt (graph (2*L)) (finiteGraphBall u R) z)) :
    (coverBallBoundaryBondEquiv hL u hR z f).val = coverBondBase hL f.val := rfl

theorem coverBall_allPlus_field_eq (hL : 5 ≤ L) (u : Vertex (2*L)) {R : ℕ} (hR : 2*(R+1) < L)
    (K₀ : Bond L → ℝ) (K₂ : Bond (2*L) → ℝ)
    (hK : ∀ f, Hits (graph (2*L)) (graphBall u R) f → K₀ (coverBondBase hL f)=K₂ f)
    (z : ↥(finiteGraphBall u R)) :
    exteriorSpinField (graph L) (finiteGraphBall (coverBase u) R) K₀ 0
      ((coverBallInteriorRelabel hL u hR).vertex z) =
    exteriorSpinField (graph (2*L)) (finiteGraphBall u R) K₂ 0 z := by
  rw [exteriorSpinField_all_plus_eq_boundary_sum,exteriorSpinField_all_plus_eq_boundary_sum]
  let A := boundaryBondsAt (graph L) (finiteGraphBall (coverBase u) R)
    ((coverBallInteriorRelabel hL u hR).vertex z)
  let B := boundaryBondsAt (graph (2*L)) (finiteGraphBall u R) z
  calc
    _ = ∑ f : ↥A, K₀ f.val := (A.sum_coe_sort K₀).symm
    _ = ∑ f : ↥B, K₂ f.val := by
      rw [← Equiv.sum_comp (coverBallBoundaryBondEquiv hL u hR z) (fun f : ↥A => K₀ f.val)]
      apply Finset.sum_congr rfl
      intro f _
      simp only [coverBallBoundaryBondEquiv_val]
      apply hK
      rw [← graphBall_coe]
      exact boundaryBondAt_hits _ _ _ _ (Finset.mem_filter.mp f.property).2
    _ = _ := B.sum_coe_sort K₂

theorem allPlusInteriorBondMarginal_eq_of_relabel {V W E F : Type*}
    [Fintype V] [Fintype W] [Fintype E] [Fintype F]
    (G : Graph V E) (J : Graph W F) (B : Finset V) (D : Finset W)
    (f : GraphRelabel (interiorGraph G B) (interiorGraph J D))
    (K : E → ℝ) (K' : F → ℝ)
    (hK : ∀ g, K' (f.edge g).val = K g.val)
    (hb : ∀ z, exteriorSpinField J D K' 0 (f.vertex z) = exteriorSpinField G B K 0 z)
    (a b : ↥B) :
    allPlusInteriorBondMarginal J D K' (f.vertex a) (f.vertex b) =
      allPlusInteriorBondMarginal G B K a b := by
  unfold allPlusInteriorBondMarginal
  exact fieldIsingBondMarginal_relabel (G := interiorGraph G B) (J := interiorGraph J D) f
    (fun g => K g.val) (fun g => K' g.val) _ _ hK hb 1 a b

theorem coverBall_allPlus_bondMarginal_eq (hL : 5 ≤ L) (u : Vertex (2*L)) {R : ℕ}
    (hR : 2*(R+1) < L) (K₀ : Bond L → ℝ) (K₂ : Bond (2*L) → ℝ)
    (hK : ∀ f, Hits (graph (2*L)) (graphBall u R) f → K₀ (coverBondBase hL f)=K₂ f)
    (a b : ↥(finiteGraphBall u R)) :
    allPlusInteriorBondMarginal (graph L) (finiteGraphBall (coverBase u) R) K₀
      ((coverBallInteriorRelabel hL u hR).vertex a) ((coverBallInteriorRelabel hL u hR).vertex b) =
    allPlusInteriorBondMarginal (graph (2*L)) (finiteGraphBall u R) K₂ a b := by
  refine allPlusInteriorBondMarginal_eq_of_relabel (graph (2*L)) (graph L) (finiteGraphBall u R)
    (finiteGraphBall (coverBase u) R) (coverBallInteriorRelabel hL u hR) K₂ K₀ ?_
    (coverBall_allPlus_field_eq hL u hR K₀ K₂ hK) a b
  intro g
  change K₀ (coverBallInteriorBondEquiv hL u hR g).val = K₂ g.val
  rw [coverBallInteriorBondEquiv_val]
  exact hK g.val (.inl ((mem_finiteGraphBall u _ R).mp g.property.1))

theorem matched_cavityIsingCoupling_at_incident (hL : 5 ≤ L) {R : ℕ} (w : ℝ)
    (T : Finset (Bond (2*L))) (e : Bond (2*L)) (h : PairedBondNeighborhood hL R T e)
    (u : Vertex (2*L)) (hu : Hits (graph (2*L)) {u} e) (f : Bond (2*L))
    (hf : Hits (graph (2*L)) (graphBall u R) f) :
    cavityIsingCoupling (Finset.univ \ T.image (coverBondBase hL)) w (coverBondBase hL f) =
      cavityIsingCoupling (Finset.univ \ T) w f := by
  have hmem := (h u hu).2.2 f hf
  unfold cavityIsingCoupling
  by_cases hf' : f ∈ T
  · simp [hf',hmem.mp hf']
  · have hNo : coverBondBase hL f ∉ T.image (coverBondBase hL) := fun he => hf' (hmem.mpr he)
    rw [ite_eq_left (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hNo⟩),
      ite_eq_left (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hf'⟩)]

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticCoverBallPlus

-- P1 SOURCE PaperA.IsingStaticCoverBallRelabel block
/-
module

public import PaperA.IsingStaticBoundaryFieldSupport
public import PaperA.IsingGraphRelabel

/-! Projection is an isomorphism of the two induced interior graphs.
The same projection pairs the incident crossing bonds at each vertex. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus
open PaperA.Relay.Exchange

variable {L : ℕ} [NeZero L] [NeZero (2*L)]

def coverBallVertexEquiv (hL : 5 ≤ L) (u : Vertex (2*L)) {R : ℕ} (hR : 2*R < L) :
    ↥(finiteGraphBall u R) ≃ ↥(finiteGraphBall (coverBase u) R) :=
  let hb := cover_ball_bijective hL u hR
  Equiv.ofBijective
    (fun z => ⟨coverBase z.val,(mem_finiteGraphBall _ _ _).mpr
      (hb.mapsTo ((mem_finiteGraphBall _ _ _).mp z.property))⟩)
    ⟨fun a b he => Subtype.ext (hb.injOn ((mem_finiteGraphBall _ _ _).mp a.property)
        ((mem_finiteGraphBall _ _ _).mp b.property) (congrArg Subtype.val he)), by
      intro z
      obtain ⟨v,hv,hp⟩ := hb.surjOn ((mem_finiteGraphBall _ _ _).mp z.property)
      exact ⟨⟨v,(mem_finiteGraphBall _ _ _).mpr hv⟩,Subtype.ext hp⟩⟩

@[simp] theorem coverBallVertexEquiv_val (hL : 5 ≤ L) (u : Vertex (2*L)) {R : ℕ}
    (hR : 2*R < L) (z : ↥(finiteGraphBall u R)) :
    (coverBallVertexEquiv hL u hR z).val = coverBase z.val := rfl

theorem cover_incident_endpoint_mem_ball_iff (hL : 5 ≤ L) (u : Vertex (2*L))
    {R : ℕ} (hR : 2*(R+1) < L) (e : Bond (2*L))
    (he : Hits (graph (2*L)) (graphBall u R) e)
    {z : Vertex (2*L)} (hz : Hits (graph (2*L)) {z} e) :
    z ∈ finiteGraphBall u R ↔ coverBase z ∈ finiteGraphBall (coverBase u) R := by
  have hsmall := cover_ball_bijective hL u (R := R) (by omega)
  have hlarge := cover_ball_bijective hL u hR
  constructor
  · intro hm
    exact (mem_finiteGraphBall _ _ _).mpr (hsmall.mapsTo ((mem_finiteGraphBall _ _ _).mp hm))
  · intro hm
    obtain ⟨v,hv,hp⟩ := hsmall.surjOn ((mem_finiteGraphBall _ _ _).mp hm)
    obtain ⟨w,hw,hwe⟩ : ∃ w ∈ graphBall u R, Hits (graph (2*L)) {w} e :=
      he.elim (fun h => ⟨_,h,.inl rfl⟩) (fun h => ⟨_,h,.inr rfl⟩)
    have hzw := bond_endpoints_distance_le (by omega : 5 ≤ 2*L) e hwe hz
    have hzlarge : z ∈ graphBall u (R+1) :=
      (distance_triangle _ _ _).trans (Nat.add_le_add (show distance u w ≤ R from hw) hzw)
    have hvlarge : v ∈ graphBall u (R+1) :=
      (show distance u v ≤ R from hv).trans (Nat.le_succ _)
    exact (mem_finiteGraphBall _ _ _).mpr ((hlarge.injOn hvlarge hzlarge hp) ▸ hv)

theorem cover_incident_interior_bond_iff (hL : 5 ≤ L) (u : Vertex (2*L))
    {R : ℕ} (hR : 2*(R+1) < L) (e : Bond (2*L))
    (he : Hits (graph (2*L)) (graphBall u R) e) :
    ((graph L).src (coverBondBase hL e) ∈ finiteGraphBall (coverBase u) R ∧
      (graph L).dst (coverBondBase hL e) ∈ finiteGraphBall (coverBase u) R) ↔
    ((graph (2*L)).src e ∈ finiteGraphBall u R ∧ (graph (2*L)).dst e ∈ finiteGraphBall u R) := by
  have hs := cover_incident_endpoint_mem_ball_iff hL u hR e he
    (show Hits (graph (2*L)) {((graph (2*L)).src e)} e from .inl rfl)
  have ht := cover_incident_endpoint_mem_ball_iff hL u hR e he
    (show Hits (graph (2*L)) {((graph (2*L)).dst e)} e from .inr rfl)
  have hp := coverBond_oriented_projection hL e ((graph (2*L)).src e) ((graph (2*L)).dst e) (.inl ⟨rfl,rfl⟩)
  rcases hp with h | h
  · simpa only [h.1,h.2] using and_congr hs.symm ht.symm
  · simpa only [h.1,h.2,and_comm] using and_congr ht.symm hs.symm

def coverBallInteriorBondEquiv (hL : 5 ≤ L) (u : Vertex (2*L))
    {R : ℕ} (hR : 2*(R+1) < L) :
    InteriorBond (graph (2*L)) (finiteGraphBall u R) ≃
      InteriorBond (graph L) (finiteGraphBall (coverBase u) R) := by
  have hB := cover_ball_incident_bijective hL u hR
  have hIn (e : InteriorBond (graph (2*L)) (finiteGraphBall u R)) :
      Hits (graph (2*L)) (graphBall u R) e.val :=
    .inl ((mem_finiteGraphBall _ _ _).mp e.property.1)
  refine Equiv.ofBijective (fun e => ⟨coverBondBase hL e.val,
    (cover_incident_interior_bond_iff hL u hR e.val (hIn e)).mpr e.property⟩) ⟨?_,?_⟩
  · intro e f hef
    exact Subtype.ext (hB.injOn (hIn e) (hIn f) (congrArg Subtype.val hef))
  · intro e
    obtain ⟨f,hf,hp⟩ := hB.surjOn
      (show Hits (graph L) (graphBall (coverBase u) R) e.val from
        .inl ((mem_finiteGraphBall _ _ _).mp e.property.1))
    have hf' := (cover_incident_interior_bond_iff hL u hR f hf).mp (hp.symm ▸ e.property)
    exact ⟨⟨f,hf'⟩,Subtype.ext hp⟩

@[simp] theorem coverBallInteriorBondEquiv_val (hL : 5 ≤ L) (u : Vertex (2*L))
    {R : ℕ} (hR : 2*(R+1) < L) (e : InteriorBond (graph (2*L)) (finiteGraphBall u R)) :
    (coverBallInteriorBondEquiv hL u hR e).val = coverBondBase hL e.val := rfl

def coverBallInteriorRelabel (hL : 5 ≤ L) (u : Vertex (2*L))
    {R : ℕ} (hR : 2*(R+1) < L) :
    GraphRelabel (interiorGraph (graph (2*L)) (finiteGraphBall u R))
      (interiorGraph (graph L) (finiteGraphBall (coverBase u) R)) where
  vertex := coverBallVertexEquiv hL u (by omega)
  edge := coverBallInteriorBondEquiv hL u hR
  ends e := by
    have h := coverBond_oriented_projection hL e.val ((graph (2*L)).src e.val)
      ((graph (2*L)).dst e.val) (.inl ⟨rfl,rfl⟩)
    rcases h with h | h
    · exact .inl ⟨Subtype.ext h.1,Subtype.ext h.2⟩
    · exact .inr ⟨Subtype.ext h.1,Subtype.ext h.2⟩

theorem cover_incident_boundary_at_iff (hL : 5 ≤ L) (u : Vertex (2*L))
    {R : ℕ} (hR : 2*(R+1) < L) (z : ↥(finiteGraphBall u R)) (e : Bond (2*L))
    (he : Hits (graph (2*L)) (graphBall u R) e) :
    hasBoundaryBondAt (graph L) (finiteGraphBall (coverBase u) R)
      (coverBallVertexEquiv hL u (by omega) z) (coverBondBase hL e) ↔
    hasBoundaryBondAt (graph (2*L)) (finiteGraphBall u R) z e := by
  have hsmall := cover_ball_bijective hL u (R := R) (by omega)
  have memIff {v : Vertex (2*L)} (hv : Hits (graph (2*L)) {v} e) :=
    cover_incident_endpoint_mem_ball_iff hL u hR e he hv
  have equalIff {v : Vertex (2*L)} (hv : Hits (graph (2*L)) {v} e) :
      coverBase v = coverBase z.val ↔ v = z.val := by
    refine ⟨fun hvz => ?_,congrArg (coverBase (L := L))⟩
    have hbase : coverBase v ∈ finiteGraphBall (coverBase u) R :=
      hvz.symm ▸ (coverBallVertexEquiv hL u (by omega) z).property
    exact hsmall.injOn ((mem_finiteGraphBall _ _ _).mp ((memIff hv).mpr hbase))
      ((mem_finiteGraphBall _ _ _).mp z.property) hvz
  have hsrc : Hits (graph (2*L)) {((graph (2*L)).src e)} e := .inl rfl
  have hdst : Hits (graph (2*L)) {((graph (2*L)).dst e)} e := .inr rfl
  have ho := coverBond_oriented_projection hL e ((graph (2*L)).src e) ((graph (2*L)).dst e) (.inl ⟨rfl,rfl⟩)
  unfold hasBoundaryBondAt
  simp only [coverBallVertexEquiv_val]
  rcases ho with h | h
  · rw [h.1,h.2,equalIff hsrc,equalIff hdst,← memIff hsrc,← memIff hdst]
  · rw [h.1,h.2,equalIff hsrc,equalIff hdst,← memIff hsrc,← memIff hdst,or_comm]

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticCoverBallRelabel

-- P1 SOURCE PaperA.IsingStaticFieldRelabel block
/-
module

public import PaperA.IsingStaticBoundaryMarginals
public import PaperA.IsingGraphRelabel

/-! Relabeling a patch and its boundary fields preserves the exact
two-endpoint Gibbs law. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.Ising

variable {V W E F : Type*} [Fintype V] [Fintype W] [Fintype E] [Fintype F]
variable {G : Graph V E} {J : Graph W F}

def spinConfigurationRelabel (f : V ≃ W) : Bits V ≃ Bits W where
  toFun s := s ∘ f.symm
  invFun s := s ∘ f
  left_inv s := by funext u; simp
  right_inv s := by funext u; simp

@[simp] theorem spinConfigurationRelabel_apply (f : V ≃ W) (s : Bits V) (u : V) :
    spinConfigurationRelabel f s (f u) = s u := by simp [spinConfigurationRelabel]

theorem isingWeight_relabel (f : GraphRelabel G J) (K : E → ℝ) (K' : F → ℝ)
    (hK : ∀ e, K' (f.edge e) = K e) (s : Bits V) :
    isingWeight J K' (spinConfigurationRelabel f.vertex s) = isingWeight G K s := by
  unfold isingWeight
  congr 1
  rw [← Equiv.sum_comp f.edge]
  apply Finset.sum_congr rfl
  intro e _
  rcases f.ends e with h | h <;> simp only [h.1,h.2,spinConfigurationRelabel_apply,hK,add_comm]

theorem fieldIsingWeight_relabel (f : GraphRelabel G J) (K : E → ℝ) (K' : F → ℝ)
    (b : V → ℝ) (b' : W → ℝ) (hK : ∀ e, K' (f.edge e) = K e)
    (hb : ∀ u, b' (f.vertex u) = b u) (t : ℝ) (s : Bits V) :
    fieldIsingWeight J K' b' t (spinConfigurationRelabel f.vertex s) =
      fieldIsingWeight G K b t s := by
  unfold fieldIsingWeight
  rw [isingWeight_relabel f K K' hK]
  have h : fieldSpinScore b' (spinConfigurationRelabel f.vertex s) = fieldSpinScore b s := by
    unfold fieldSpinScore
    rw [← Equiv.sum_comp f.vertex]
    apply Finset.sum_congr rfl
    intro u _
    rw [hb u,spinConfigurationRelabel_apply]
  rw [h]

theorem fieldIsingBondMarginal_relabel (f : GraphRelabel G J) (K : E → ℝ) (K' : F → ℝ)
    (b : V → ℝ) (b' : W → ℝ) (hK : ∀ e, K' (f.edge e) = K e)
    (hb : ∀ u, b' (f.vertex u) = b u) (t : ℝ) (u v : V) :
    fieldIsingBondMarginal J K' b' t (f.vertex u) (f.vertex v) =
      fieldIsingBondMarginal G K b t u v := by
  let ψ := spinConfigurationRelabel f.vertex
  have hz : fieldIsingPartition J K' b' t = fieldIsingPartition G K b t := by
    unfold fieldIsingPartition
    rw [← Equiv.sum_comp ψ]
    exact Finset.sum_congr rfl fun s _ => fieldIsingWeight_relabel f K K' b b' hK hb t s
  funext p
  unfold fieldIsingBondMarginal
  rw [← Equiv.sum_comp ψ]
  apply Finset.sum_congr rfl
  intro s _
  change (if (ψ s (f.vertex u),ψ s (f.vertex v))=p then fieldIsingSpinMass J K' b' t (ψ s) else 0) =
    (if (s u,s v)=p then fieldIsingSpinMass G K b t s else 0)
  have hm : fieldIsingSpinMass J K' b' t (ψ s) = fieldIsingSpinMass G K b t s := by
    unfold fieldIsingSpinMass
    rw [fieldIsingWeight_relabel f K K' b b' hK hb t s,hz]
  simp only [ψ,spinConfigurationRelabel_apply,hm]

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticFieldRelabel

-- P1 SOURCE PaperA.IsingStaticRateCorollaries block
/-
module

public import PaperA.IsingStaticNativeCollisionMass
public import PaperA.IsingStaticSharpRate
public import PaperA.IsingXiFiniteCriterion

/-! State the native static rate in mass units, with the equivalent finite
cube criterion and a separate interface for the sharp tilted tail. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Topology
open Filter PaperA.Ising.Xi PaperA.Cubical

theorem windingRatioAtSize_eventually_pos {w : ℝ} (hw : 0 < w) (axis : Axis) :
    ∀ᶠ L in atTop, 0 < windingRatioAtSize w axis L := by
  let x := Real.exp (-w)
  have hx : 0 < x := Real.exp_pos _
  have hx1 : x ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le)
  filter_upwards [eventually_ge_atTop (5 : ℕ)] with L hL
  have hn : L ≠ 0 := by omega
  letI : NeZero L := ⟨hn⟩
  rw [windingRatioAtSize,dite_eq_right hn]
  have hBox : 0 < axisBoxConnection x axis 1 1 :=
    (pow_pos hx 1).trans_le (axisBoxConnection_ge_power hx.le hx1 axis 1 1)
  have hs := cylinder_connection_stitch (L := L) hL w hw.le axis 1 1 Nat.one_pos (by omega)
  have hp : 0 < cylinderConnection (L := L) w axis :=
    (mul_pos (pow_pos hx _) (pow_pos hBox _)).trans_le hs
  have hc : 0 < (2 * x / (1 + x)) / 16 := by positivity
  exact (mul_pos hc hp).trans_le (native_winding_ratio_ge_cylinder hL w hw.le axis)

theorem native_winding_rate_eq_mass_of_free_decay {w : ℝ} (hw : 0 < w)
    (hDecay : FreeLimitSubcriticalDecay (Real.exp (-w))) :
    let m := nativeAxialMass (Real.exp_pos (-w)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le))
    Tendsto (fun L : ℕ => -Real.log (windingRatioAtSize w 0 L) / (L : ℝ)) atTop (𝓝 m) ∧ 0 < m := by
  let hx := Real.exp_pos (-w)
  let hx1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le)
  have hm : nativeAxialMass hx hx1 = sInf (finiteBoxCosts (axisBoxConnection (Real.exp (-w)) 0)) :=
    axialMass_eq_inf_finite_box_cost (nativeFreeAxialData hx hx1)
  change Tendsto _ atTop (𝓝 (nativeAxialMass hx hx1)) ∧ 0 < nativeAxialMass hx hx1
  rw [hm]
  exact native_winding_rate_of_free_decay hw hDecay

theorem native_winding_rate_eq_mass_of_cube_contraction {w : ℝ} (hw : 0 < w)
    (r : ℕ) (hα : cubeCoefficient (Real.exp (-w)) r < 1) :
    let m := nativeAxialMass (Real.exp_pos (-w)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le))
    Tendsto (fun L : ℕ => -Real.log (windingRatioAtSize w 0 L) / (L : ℝ)) atTop (𝓝 m) ∧ 0 < m :=
  native_winding_rate_eq_mass_of_free_decay hw
    (freeLimitSubcriticalDecay_of_cube_contraction (Real.exp_pos _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le)) r hα)

theorem native_sharp_winding_eta_of_finite_cap {w : ℝ} (hw : 0 < w)
    (hSmall : Real.exp (-w) ≤ 1/8)
    (hCap : ∀ᶠ L in atTop, windingRatioAtSize w 0 L ≤ allHomologyWindingCap (Real.exp (-w)) L) :
    let m := nativeAxialMass (Real.exp_pos (-w)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le))
    sharpWindingEta (Real.exp (-w)) ≤ 2*m := by
  have hd := freeLimitSubcriticalDecay_of_seven_activity_lt_one (Real.exp_pos (-w)) (by linarith)
  exact sharp_winding_eta_le_twice_rate_of_all_homologies _ _ _ (Real.exp_pos _)
    (windingRatioAtSize_eventually_pos hw 0)
    (native_winding_rate_eq_mass_of_free_decay hw hd).1 hCap

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticRateCorollaries

-- P1 SOURCE PaperA.IsingStaticSharpRate block
/-
module

public import PaperA.IsingStaticRateOnTorus
public import Mathlib.Analysis.SpecialFunctions.Arcosh

/-! The deep-cold comparison in Appendix T from the finite all-homology
bound of Appendix N, retaining its exact floor and constants. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Topology
open Filter

def windingTilt : ℝ := Real.arcosh (13 / 9)

def windingTiltFactor : ℝ := 4093 / 4096

def sharpWindingEta (x : ℝ) : ℝ :=
  2 * windingTilt - (1 / 2) * Real.log windingTiltFactor - 2 * Real.log (8*x)

def allHomologyWindingCap (x : ℝ) (L : ℕ) : ℝ :=
  2^16 * (L : ℝ)^4 * (8*x)^L * Real.exp (-(windingTilt * (L : ℝ))) *
    windingTiltFactor^((L-1)/4)

theorem sharp_winding_eta_le_twice_rate_of_all_homologies
    (R : ℕ → ℝ) (x m : ℝ) (hx : 0 < x)
    (hR : ∀ᶠ L in atTop, 0 < R L)
    (hRate : Tendsto (fun L : ℕ => -Real.log (R L) / (L : ℝ)) atTop (𝓝 m))
    (hAllHomologies : ∀ᶠ L in atTop, R L ≤ allHomologyWindingCap x L) :
    sharpWindingEta x ≤ 2*m := by
  let c := Real.log ((2 : ℝ)^16) - Real.log windingTiltFactor
  let f (L : ℕ) := sharpWindingEta x / 2 -
    (c / (L : ℝ) + 4 * (Real.log (L : ℝ) / (L : ℝ)))
  have hcast : Tendsto (fun L : ℕ => (L : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hc : Tendsto (fun L : ℕ => c / (L : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hcast
  have hlog : Tendsto (fun v : ℝ => Real.log v / v) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
  have hlog' := (hlog.comp hcast).const_mul (4 : ℝ)
  have hf : Tendsto f atTop (𝓝 (sharpWindingEta x / 2)) := by
    simpa only [f, Function.comp_apply, mul_zero, add_zero, sub_zero] using
      tendsto_const_nhds.sub (hc.add hlog')
  have hle : ∀ᶠ L in atTop, f L ≤ -Real.log (R L) / (L : ℝ) := by
    filter_upwards [hR, hAllHomologies, eventually_ge_atTop (1 : ℕ)] with L hR hCap hL
    have hL' : (0 : ℝ) < L := by exact_mod_cast (show 0 < L from hL)
    have hq : 0 < windingTiltFactor := by norm_num [windingTiltFactor]
    have hq' : windingTiltFactor ≤ 1 := by norm_num [windingTiltFactor]
    have h8 : 0 < 8*x := by positivity
    have hlogCap := Real.log_le_log hR hCap
    unfold allHomologyWindingCap at hlogCap
    rw [Real.log_mul (by positivity) (pow_pos hq _).ne',
      Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by positivity) (pow_pos h8 _).ne',
      Real.log_mul (by positivity) (pow_pos hL' _).ne',
      Real.log_pow (n := 4), Real.log_pow (n := L), Real.log_pow (n := (L-1)/4),
      Real.log_exp] at hlogCap
    have hFloor : (L : ℝ)/4 - 1 ≤ (((L-1)/4 : ℕ) : ℝ) := by
      have h : (L : ℝ) ≤ 4 * (((L-1)/4 : ℕ) : ℝ) + 4 := by
        exact_mod_cast (show L ≤ 4*((L-1)/4)+4 by omega)
      linarith
    have hp := mul_le_mul_of_nonpos_right hFloor (Real.log_nonpos hq.le hq')
    apply (le_div_iff₀ hL').mpr
    have he : f L * L =
        -(Real.log ((2 : ℝ)^16) + 4*Real.log (L : ℝ) + (L : ℝ)*Real.log (8*x) -
          windingTilt * (L : ℝ) + ((L : ℝ)/4-1)*Real.log windingTiltFactor) := by
      dsimp only [f, c, sharpWindingEta]
      field_simp
      ring
    rw [he]
    linarith only [hlogCap, hp]
  have := le_of_tendsto_of_tendsto hf hRate hle
  linarith

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticSharpRate

-- P1 SOURCE PaperA.IsingStaticSliceBoundary block
/-
module

public import PaperA.IsingStaticSliceCoordinates
public import PaperA.IsingStaticSliceTransfer

/-! Every physical chain is uniquely a cyclic list of outgoing cut
patterns and transverse chains. Its boundary is the slice constraint. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.FK.Torus
open PaperA.FK.Torus.IsingGeometry PaperA.Ising.Torus PaperA.Relay.Current

variable {L : ℕ} [NeZero L]

abbrev SliceLongitudinal (L : ℕ) (i : Axis) := Fin L → Bits (SliceSite L i)
abbrev SliceTransverse (L : ℕ) (i : Axis) := Fin L → Finset (SliceBond L i)

def sliceLongitudinal (hL : 5 ≤ L) (i : Axis) (s : Bits (Bond L)) : SliceLongitudinal L i :=
  fun r u => s (longitudinalSliceBond hL i r u)

def sliceTransverse (hL : 5 ≤ L) (i : Axis) (s : Bits (Bond L)) : SliceTransverse L i :=
  fun r => edgeSupport (fun e => s (transverseSliceBond hL i r e))

def assembleSlices (hL : 5 ≤ L) (i : Axis) (a : SliceLongitudinal L i)
    (t : SliceTransverse L i) : Bits (Bond L) :=
  fun e =>
    let c := (sliceBondEquiv hL i).symm e
    c.2.elim (a c.1) (edgeBits (t c.1))

@[simp] theorem assembleSlices_longitudinal (hL : 5 ≤ L) (i : Axis) (a : SliceLongitudinal L i)
    (t : SliceTransverse L i) (r : Fin L) (u : SliceSite L i) :
    assembleSlices hL i a t (longitudinalSliceBond hL i r u) = a r u := by
  simp [assembleSlices,longitudinalSliceBond]

@[simp] theorem assembleSlices_transverse (hL : 5 ≤ L) (i : Axis) (a : SliceLongitudinal L i)
    (t : SliceTransverse L i) (r : Fin L) (e : SliceBond L i) :
    assembleSlices hL i a t (transverseSliceBond hL i r e) = edgeBits (t r) e := by
  simp [assembleSlices,transverseSliceBond]

def sliceChainEquiv (hL : 5 ≤ L) (i : Axis) :
    Bits (Bond L) ≃ SliceLongitudinal L i × SliceTransverse L i where
  toFun s := (sliceLongitudinal hL i s,sliceTransverse hL i s)
  invFun p := assembleSlices hL i p.1 p.2
  left_inv s := by
    funext e
    obtain ⟨⟨r,u | d⟩,rfl⟩ := (sliceBondEquiv hL i).surjective e
    · change assembleSlices hL i (sliceLongitudinal hL i s) (sliceTransverse hL i s)
        (longitudinalSliceBond hL i r u) = _
      rw [assembleSlices_longitudinal]
      rfl
    · change assembleSlices hL i (sliceLongitudinal hL i s) (sliceTransverse hL i s)
        (transverseSliceBond hL i r d) = _
      rw [assembleSlices_transverse,sliceTransverse,edgeBits_edgeSupport]
      rfl
  right_inv p := by
    apply Prod.ext
    · funext r u
      exact assembleSlices_longitudinal hL i p.1 p.2 r u
    · funext r
      have hbits : (fun e => assembleSlices hL i p.1 p.2 (transverseSliceBond hL i r e)) =
          edgeBits (p.2 r) := funext (assembleSlices_transverse hL i p.1 p.2 r)
      change edgeSupport (fun e => assembleSlices hL i p.1 p.2 (transverseSliceBond hL i r e)) = _
      rw [hbits,edgeSupport_edgeBits]

private theorem incident_of_orientedEnds {U E : Type*} (G : Graph U E)
    (e : E) (u v z : U) (h : OrientedEnds G e u v) :
    incident G z e = (if z = u then 1 else 0) + (if z = v then 1 else 0) := by
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;>
    by_cases h₃ : z = u <;> by_cases h₄ : z = v <;> simp [incident,h₁,h₂,h₃,h₄,add_comm]

private theorem bit_indicator_congr {P Q : Prop} (dP : Decidable P) (dQ : Decidable Q) (h : P ↔ Q) :
    @ite Bit P dP 1 0 = @ite Bit Q dQ 1 0 := by
  by_cases hq : Q
  · rw [ite_eq_left (h.mpr hq),ite_eq_left hq]
  · rw [ite_eq_right (fun hp => hq (h.mp hp)),ite_eq_right hq]

private theorem longitudinal_incident_slice (hL : 5 ≤ L) (i : Axis) (r q : Fin L)
    (u v : SliceSite L i) :
    incident (graph L) (sliceVertexEquiv L i (r,u)) (longitudinalSliceBond hL i q v) =
      (if q=r ∧ v=u then 1 else 0) + (if q=r-1 ∧ v=u then 1 else 0) := by
  rw [incident_of_orientedEnds _ _ _ _ _ (longitudinalSliceBond_ends hL i q v)]
  have h₁ : sliceVertexEquiv L i (r,u) = sliceVertexEquiv L i (q,v) ↔ q=r ∧ v=u := by
    rw [(sliceVertexEquiv L i).injective.eq_iff,Prod.mk.injEq]
    exact and_congr eq_comm eq_comm
  have h₂ : sliceVertexEquiv L i (r,u) = sliceVertexEquiv L i (q+1,v) ↔ q=r-1 ∧ v=u := by
    rw [(sliceVertexEquiv L i).injective.eq_iff,Prod.mk.injEq]
    exact and_congr (eq_comm.trans eq_sub_iff_add_eq.symm) eq_comm
  exact congrArg₂ (· + ·) (bit_indicator_congr _ _ h₁) (bit_indicator_congr _ _ h₂)

private theorem transverse_incident_slice (hL : 5 ≤ L) (i : Axis) (r q : Fin L)
    (u : SliceSite L i) (e : SliceBond L i) :
    incident (graph L) (sliceVertexEquiv L i (r,u)) (transverseSliceBond hL i q e) =
      if q=r then incident (transverseSliceGraph L i) u e else 0 := by
  rw [incident_of_orientedEnds _ _ _ _ _ (transverseSliceBond_ends hL i q e)]
  have hEq (v : SliceSite L i) :
      sliceVertexEquiv L i (r,u) = sliceVertexEquiv L i (q,v) ↔ q=r ∧ u=v := by
    rw [(sliceVertexEquiv L i).injective.eq_iff,Prod.mk.injEq]
    exact and_congr eq_comm Iff.rfl
  by_cases hr : q=r
  · rw [ite_eq_left hr]
    unfold incident transverseSliceGraph
    exact congrArg₂ (· + ·) (bit_indicator_congr _ _ ((hEq _).trans (and_iff_right hr)))
      (bit_indicator_congr _ _ ((hEq _).trans (and_iff_right hr)))
  · rw [ite_eq_right hr,ite_eq_right (fun h => hr ((hEq e.2).mp h).1),
      ite_eq_right (fun h => hr ((hEq (sliceForward i e.1 e.2)).mp h).1),add_zero]

theorem slice_boundary_apply (hL : 5 ≤ L) (i : Axis) (s : Bits (Bond L)) (r : Fin L)
    (u : SliceSite L i) :
    (incident (graph L)).mulVecLin s (sliceVertexEquiv L i (r,u)) =
      (incident (transverseSliceGraph L i)).mulVecLin (edgeBits (sliceTransverse hL i s r)) u +
        (sliceLongitudinal hL i s (r-1) u + sliceLongitudinal hL i s r u) := by
  let a := sliceLongitudinal hL i s
  let T (q : Fin L) (e : SliceBond L i) := s (transverseSliceBond hL i q e)
  change (∑ e : Bond L, incident (graph L) (sliceVertexEquiv L i (r,u)) e * s e) =
    (∑ e : SliceBond L i, incident (transverseSliceGraph L i) u e * edgeBits (sliceTransverse hL i s r) e) +
      (a (r-1) u + a r u)
  rw [← Equiv.sum_comp (sliceBondEquiv hL i),Fintype.sum_prod_type]
  simp_rw [Fintype.sum_sum_type]
  change (∑ q : Fin L,
    ((∑ v : SliceSite L i, incident (graph L) (sliceVertexEquiv L i (r,u))
      (longitudinalSliceBond hL i q v) * a q v) +
      ∑ e : SliceBond L i, incident (graph L) (sliceVertexEquiv L i (r,u))
        (transverseSliceBond hL i q e) * T q e)) = _
  simp_rw [longitudinal_incident_slice hL,transverse_incident_slice hL,add_mul,Finset.sum_add_distrib]
  have hLong (z : Fin L) :
      (∑ q : Fin L, ∑ v : SliceSite L i, (if q=z ∧ v=u then (1 : Bit) else 0)*a q v) = a z u := by
    simp [ite_and,ite_mul]
  have hTrans :
      (∑ q : Fin L, ∑ e : SliceBond L i,
        (if q=r then incident (transverseSliceGraph L i) u e else 0)*T q e) =
      ∑ e : SliceBond L i, incident (transverseSliceGraph L i) u e * edgeBits (sliceTransverse hL i s r) e := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    simp [ite_mul,T,sliceTransverse,edgeBits_edgeSupport]
  rw [hLong,hLong,hTrans]
  abel

theorem slice_even_iff (hL : 5 ≤ L) (i : Axis) (s : Bits (Bond L)) :
    even (graph L) s ↔
      ∀ r : Fin L, (incident (transverseSliceGraph L i)).mulVecLin (edgeBits (sliceTransverse hL i s r)) =
        sliceLongitudinal hL i s (r-1)+sliceLongitudinal hL i s r := by
  constructor
  · intro h r
    funext u
    have hu := slice_boundary_apply hL i s r u
    rw [show (incident (graph L)).mulVecLin s = 0 from h] at hu
    let c := sliceLongitudinal hL i s (r-1) u + sliceLongitudinal hL i s r u
    have he := congrArg (fun z : Bit => z+c) hu.symm
    change (incident (transverseSliceGraph L i)).mulVecLin (edgeBits (sliceTransverse hL i s r)) u = c
    change ((incident (transverseSliceGraph L i)).mulVecLin (edgeBits (sliceTransverse hL i s r)) u + c)
      + c = 0 + c at he
    rwa [add_assoc,ZModModule.add_self,add_zero,zero_add] at he
  · intro h
    unfold even
    funext v
    obtain ⟨⟨r,u⟩,rfl⟩ := (sliceVertexEquiv L i).surjective v
    rw [slice_boundary_apply hL i s r u,congrFun (h r) u]
    exact ZModModule.add_self _

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticSliceBoundary

-- P1 SOURCE PaperA.IsingStaticSliceCoordinates block
/-
module

public import PaperA.IsingStaticCoverCut
public import PaperA.IsingStaticAxialFourier

/-! Slice coordinates for the actual periodic bond set. Longitudinal
bonds are indexed by their outgoing layer and transverse site. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.FK.Torus
open PaperA.FK.Torus.IsingGeometry PaperA.Ising.Torus PaperA.Relay.Tube

abbrev TransverseAxis (i : Axis) := {j : Axis // j ≠ i}
abbrev SliceSite (L : ℕ) (i : Axis) := TransverseAxis i → Fin L
abbrev SliceBond (L : ℕ) (i : Axis) := TransverseAxis i × SliceSite L i

def sliceVertexEquiv (L : ℕ) (i : Axis) : (Fin L × SliceSite L i) ≃ Vertex L where
  toFun p j := if h : j = i then p.1 else p.2 ⟨j,h⟩
  invFun v := (v i,fun j => v j.val)
  left_inv p := by
    apply Prod.ext
    · simp
    · funext j
      simp [j.property]
  right_inv v := by
    funext j
    by_cases h : j = i
    · subst j
      simp
    · simp [h]

variable {L : ℕ} [NeZero L]

def sliceForward (i : Axis) (j : TransverseAxis i) (u : SliceSite L i) : SliceSite L i :=
  Function.update u j (u j+1)

def transverseSliceGraph (L : ℕ) [NeZero L] (i : Axis) : Graph (SliceSite L i) (SliceBond L i) where
  src e := e.2
  dst e := sliceForward i e.1 e.2

def sliceAnchorEquiv (L : ℕ) (i : Axis) :
    (Fin L × (SliceSite L i ⊕ SliceBond L i)) ≃ Axis × Vertex L where
  toFun p := p.2.elim (fun u => (i,sliceVertexEquiv L i (p.1,u)))
    (fun e => (e.1.val,sliceVertexEquiv L i (p.1,e.2)))
  invFun p :=
    let v := (sliceVertexEquiv L i).symm p.2
    (v.1,if h : p.1 = i then .inl v.2 else .inr (⟨p.1,h⟩,v.2))
  left_inv p := by
    rcases p with ⟨r,u | e⟩
    · simp
    · simp [e.1.property]
  right_inv p := by
    rcases p with ⟨d,v⟩
    by_cases h : d = i
    · subst d
      simp
    · simp [h]

def sliceBondEquiv (hL : 5 ≤ L) (i : Axis) :
    (Fin L × (SliceSite L i ⊕ SliceBond L i)) ≃ Bond L :=
  (sliceAnchorEquiv L i).trans (bondAnchorEquiv hL).symm

def longitudinalSliceBond (hL : 5 ≤ L) (i : Axis) (r : Fin L) (u : SliceSite L i) : Bond L :=
  sliceBondEquiv hL i (r,.inl u)

def transverseSliceBond (hL : 5 ≤ L) (i : Axis) (r : Fin L) (e : SliceBond L i) : Bond L :=
  sliceBondEquiv hL i (r,.inr e)

theorem longitudinalSliceBond_eq (hL : 5 ≤ L) (i : Axis) (r : Fin L) (u : SliceSite L i) :
    longitudinalSliceBond hL i r u = bondOfAnchor hL i (sliceVertexEquiv L i (r,u)) := rfl

theorem transverseSliceBond_eq (hL : 5 ≤ L) (i : Axis) (r : Fin L) (e : SliceBond L i) :
    transverseSliceBond hL i r e = bondOfAnchor hL e.1.val (sliceVertexEquiv L i (r,e.2)) := rfl

theorem sliceVertexEquiv_at (i : Axis) (r : Fin L) (u : SliceSite L i) :
    sliceVertexEquiv L i (r,u) i = r := by simp [sliceVertexEquiv]

theorem sliceVertexEquiv_off (i : Axis) (r : Fin L) (u : SliceSite L i) (j : TransverseAxis i) :
    sliceVertexEquiv L i (r,u) j.val = u j := by simp [sliceVertexEquiv,j.property]

theorem forwardVertex_slice_longitudinal (i : Axis) (r : Fin L) (u : SliceSite L i) :
    forwardVertex i (sliceVertexEquiv L i (r,u)) = sliceVertexEquiv L i (r+1,u) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [forwardVertex,sliceVertexEquiv]
  · simp [forwardVertex,sliceVertexEquiv,h]

theorem forwardVertex_slice_transverse (i : Axis) (r : Fin L) (u : SliceSite L i)
    (j : TransverseAxis i) :
    forwardVertex j.val (sliceVertexEquiv L i (r,u)) = sliceVertexEquiv L i (r,sliceForward i j u) := by
  funext d
  by_cases h : d = i
  · subst d
    simp [forwardVertex,sliceVertexEquiv,j.property.symm]
  · by_cases hd : d = j.val
    · subst d
      simp [forwardVertex,sliceVertexEquiv,sliceForward,j.property]
    · have hsub : (⟨d,h⟩ : TransverseAxis i) ≠ j := fun e => hd (congrArg Subtype.val e)
      simp [forwardVertex,sliceVertexEquiv,sliceForward,h,hd,hsub]

theorem longitudinalSliceBond_ends (hL : 5 ≤ L) (i : Axis) (r : Fin L) (u : SliceSite L i) :
    OrientedEnds (graph L) (longitudinalSliceBond hL i r u)
      (sliceVertexEquiv L i (r,u)) (sliceVertexEquiv L i (r+1,u)) := by
  rw [longitudinalSliceBond_eq,← forwardVertex_slice_longitudinal]
  exact anchoredBond_ends hL _ _

theorem transverseSliceBond_ends (hL : 5 ≤ L) (i : Axis) (r : Fin L) (e : SliceBond L i) :
    OrientedEnds (graph L) (transverseSliceBond hL i r e)
      (sliceVertexEquiv L i (r,e.2)) (sliceVertexEquiv L i (r,sliceForward i e.1 e.2)) := by
  rw [transverseSliceBond_eq,← forwardVertex_slice_transverse]
  exact anchoredBond_ends hL _ _

def transverseSeam (i : Axis) (e : SliceBond L i) : TransverseBits i :=
  fun j => if e.1 = j ∧ e.2 j = -1 then 1 else 0

theorem transverseSliceBond_seam (hL : 5 ≤ L) (i : Axis) (r : Fin L)
    (e : SliceBond L i) (j : TransverseAxis i) :
    cutValue j.val (transverseSliceBond hL i r e).val = transverseSeam i e j := by
  rw [cutValue_eq_anchor hL,transverseSliceBond_eq]
  have he : e.1.val = j.val ↔ e.1 = j := Subtype.ext_iff.symm
  simp [crossesLayer,bondAnchor_bondOfAnchor,sliceVertexEquiv_off,transverseSeam,he]

theorem longitudinalSliceBond_other_seam (hL : 5 ≤ L) (i : Axis) (r : Fin L)
    (u : SliceSite L i) (j : TransverseAxis i) :
    cutValue j.val (longitudinalSliceBond hL i r u).val = 0 := by
  rw [cutValue_eq_anchor hL,longitudinalSliceBond_eq]
  simp [crossesLayer,bondAnchor_bondOfAnchor,j.property.symm]

theorem transverseSliceBond_longitudinal_seam (hL : 5 ≤ L) (i : Axis) (r : Fin L)
    (e : SliceBond L i) : cutValue i (transverseSliceBond hL i r e).val = 0 := by
  rw [cutValue_eq_anchor hL,transverseSliceBond_eq]
  simp [crossesLayer,bondAnchor_bondOfAnchor,e.1.property]

theorem longitudinalSliceBond_own_seam (hL : 5 ≤ L) (i : Axis) (r : Fin L)
    (u : SliceSite L i) : cutValue i (longitudinalSliceBond hL i r u).val =
      if r = -1 then 1 else 0 := by
  rw [cutValue_eq_anchor hL,longitudinalSliceBond_eq]
  simp [crossesLayer,bondAnchor_bondOfAnchor,sliceVertexEquiv_at]

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticSliceCoordinates

-- P1 SOURCE PaperA.IsingStaticSliceTraceWeights block
/-
module

public import PaperA.IsingStaticSliceTransfer
public import PaperA.IsingStaticCyclicTrace

/-! In a cyclic trace each cut amplitude appears twice, once from
each neighboring slice, giving the full longitudinal bond weight. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.Ising PaperA.Relay.Current

variable {U E : Type*} [Fintype U] [Fintype E]

def signedLayerWeight (G : Graph U E) (x : ℝ) (χ : E → Bit) (a b : Bits U)
    (t : Finset E) : ℝ :=
  if (incident G).mulVecLin (edgeBits t) = a+b then
    x^(edgeSupport b).card * sourceWeight (signedSliceActivity x χ) t else 0

theorem sum_signedLayerWeight (G : Graph U E) (x : ℝ) (χ : E → Bit) (a b : Bits U) :
    (∑ t : Finset E, signedLayerWeight G x χ a b t) =
      x^(edgeSupport b).card * sourceSum G (signedSliceActivity x χ) (a+b) := by
  unfold signedLayerWeight sourceSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  split <;> simp_all

theorem signedSliceTransfer_trace_eq_layer_sum (G : Graph U E) {x : ℝ} (hx : 0 ≤ x)
    (χ : E → Bit) (p : Bit) (L : ℕ) [NeZero L] :
    signedSliceTrace G x χ p L =
      ∑ a : Fin L → CutParityState U p, ∑ t : Fin L → Finset E,
        ∏ r : Fin L, signedLayerWeight G x χ (a (r-1)).val (a r).val (t r) := by
  rw [signedSliceTrace,trace_pow_eq_cyclic_predecessor (signedSliceTransfer G x χ p) L]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Fintype.prod_sum]
  simp_rw [sum_signedLayerWeight,signedSliceTransfer_apply]
  let D (r : Fin L) := sliceAmplitude x (a r).val
  let Q (r : Fin L) := sourceSum G (signedSliceActivity x χ) ((a (r-1)).val+(a r).val)
  have hShift : (∏ r : Fin L, D (r-1)) = ∏ r : Fin L, D r := by
    have h := Equiv.prod_comp (Equiv.addRight (-1 : Fin L)) D
    change (∏ r : Fin L, D (r + -1)) = _ at h
    simpa only [sub_eq_add_neg] using h
  have hD (r : Fin L) : D r * D r = x^(edgeSupport (a r).val).card := by
    unfold D sliceAmplitude
    rw [← pow_two,Real.sq_sqrt (pow_nonneg hx _)]
  have hPow : (∏ r : Fin L, x^(edgeSupport (a r).val).card) =
      (∏ r : Fin L, D r)*(∏ r : Fin L, D r) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun r _ => (hD r).symm
  change (∏ r : Fin L, D (r-1)*Q r*D r) =
    ∏ r : Fin L, x^(edgeSupport (a r).val).card * Q r
  simp only [Finset.prod_mul_distrib,hShift,hPow]
  ring

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticSliceTraceWeights

-- P1 SOURCE PaperA.NativeProtectionGhostBoundary block
/-
module

public import PaperA.IsingStaticBallBoundaryResponse
public import PaperA.IsingCertificateEmbedding
public import PaperA.IsingFiniteGraphGKS
public import PaperA.IsingFiniteSet

/-! First-exit switching on a graph with one ghost site bounds the
nonnegative-field boundary magnetization by free interior correlations. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section

open scoped BigOperators Classical
open PaperA.FK PaperA.Ising

variable {V E : Type*} [Fintype V] [Fintype E]

def fieldGhostGraph (G : Graph V E) : Graph (Option V) (E ⊕ V) where
  src := Sum.elim (fun e => some (G.src e)) some
  dst := Sum.elim (fun e => some (G.dst e)) (fun _ => none)

def internalSiteEmbedding : V ↪ Option V := ⟨some, Option.some_injective V⟩

private def fieldInterior (V : Type*) [Fintype V] : Finset (Option V) :=
  Finset.univ.map internalSiteEmbedding

private theorem field_interior_mem (a : Option V) : a ∈ fieldInterior V ↔ a.isSome = true := by
  cases a <;> simp [fieldInterior,internalSiteEmbedding]

def ghostSpinEquiv (V : Type*) : (Bit × Bits V) ≃ Bits (Option V) where
  toFun p
    | none => p.1
    | some v => p.2 v + p.1
  invFun x := (x none, fun v => x (some v) + x none)
  left_inv p := by
    apply Prod.ext
    · rfl
    funext v
    change p.2 v + p.1 + p.1 = p.2 v
    rw [add_assoc,ZModModule.add_self,add_zero]
  right_inv x := by
    funext o
    cases o with
    | none => rfl
    | some v =>
      change x (some v) + x none + x none = x (some v)
      rw [add_assoc,ZModModule.add_self,add_zero]

theorem ghost_weight (G : Graph V E) (K : E → ℝ) (b : V → ℝ) (p : Bit × Bits V) :
    isingWeight (fieldGhostGraph G) (Sum.elim K b) (ghostSpinEquiv V p) =
      fieldIsingWeight G K b 1 p.2 := by
  unfold fieldIsingWeight fieldSpinScore isingWeight
  rw [Fintype.sum_sum_type, ← Real.exp_add, one_mul]
  congr 1
  congr 1
  · apply Finset.sum_congr rfl
    intro e _
    change K e * spinSign (p.2 (G.src e) + p.1 + (p.2 (G.dst e) + p.1)) = _
    rw [show p.2 (G.src e) + p.1 + (p.2 (G.dst e) + p.1) =
      (p.2 (G.src e) + p.2 (G.dst e)) + (p.1+p.1) by abel,
      ZModModule.add_self,add_zero]
  · apply Finset.sum_congr rfl
    intro v _
    change b v * spinSign (p.2 v+p.1+p.1) = _
    rw [add_assoc,ZModModule.add_self,add_zero]

theorem magnetization_eq_ghost (G : Graph V E) (K : E → ℝ) (b : V → ℝ) (u : V) :
    fieldIsingMagnetization G K b u 1 =
      isingCorrelation (fieldGhostGraph G) (Sum.elim K b) (some u) none := by
  let _ : DecidableEq (Option V) := Classical.decEq _
  let J := fieldGhostGraph G
  let K' := Sum.elim K b
  let W := fieldIsingWeight G K b 1
  have twist (p : Bit × Bits V) : spinSign (ghostSpinEquiv V p (some u) + ghostSpinEquiv V p none) =
      spinSign (p.2 u) := by
    change spinSign (p.2 u+p.1+p.1) = spinSign (p.2 u)
    rw [add_assoc,ZModModule.add_self,add_zero]
  have den : (∑ x : Bits (Option V), isingWeight J K' x) =
      (Fintype.card Bit : ℝ) * ∑ s : Bits V, W s := by
    rw [← Equiv.sum_comp (ghostSpinEquiv V) (isingWeight J K'), Fintype.sum_prod_type]
    simp only [J,K',ghost_weight, W, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have num : (∑ x : Bits (Option V), spinSign (x (some u)+x none) * isingWeight J K' x) =
      (Fintype.card Bit : ℝ) * ∑ s : Bits V, spinSign (s u) * W s := by
    rw [← Equiv.sum_comp (ghostSpinEquiv V)
      (fun x => spinSign (x (some u)+x none) * isingWeight J K' x), Fintype.sum_prod_type]
    simp only [J,K',ghost_weight,twist,W,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  unfold fieldIsingMagnetization fieldIsingPartition isingCorrelation
  change _ = (∑ x : Bits (Option V), spinSign (x (some u)+x none) * isingWeight J K' x) /
    ∑ x : Bits (Option V), isingWeight J K' x
  rw [num,den,mul_div_mul_left _ _ (by positivity : (Fintype.card Bit : ℝ) ≠ 0)]

private def ghostInteriorEmbedding (G : Graph V E) : G.Embedding (fieldGhostGraph G) where
  vertex := internalSiteEmbedding
  edge := ⟨Sum.inl,Sum.inl_injective⟩
  src_eq _ := rfl
  dst_eq _ := rfl

private theorem ghost_internal_edges (G : Graph V E) :
    internalEdges (fieldGhostGraph G) (fieldInterior V) =
      Finset.univ.map (ghostInteriorEmbedding G).edge := by
  ext e
  cases e <;> simp [internalEdges, field_interior_mem, fieldGhostGraph, ghostInteriorEmbedding]

omit [Fintype E] in
private theorem ghost_no_original_exit (G : Graph V E) (e : E) (a c : Option V) :
    ¬ Crosses (fieldGhostGraph G) (fieldInterior V) (.inl e) a c := by
  intro h
  have hout := h.2.1
  rcases h.2.2 with ⟨_,he⟩ | ⟨he,_⟩ <;>
    exact hout (he ▸ (field_interior_mem _).mpr rfl)

omit [Fintype E] in
private theorem ghost_edge_exit (G : Graph V E) (v : V) (a c : Option V) :
    Crosses (fieldGhostGraph G) (fieldInterior V) (.inr v) a c ↔ a = some v ∧ c = none := by
  cases a <;> cases c <;> simp [Crosses, field_interior_mem, fieldGhostGraph, eq_comm]

private theorem tanh_nonnegative {t : ℝ} (ht : 0 ≤ t) : 0 ≤ Real.tanh t := by
  rw [Real.tanh_eq]
  exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) (by positivity)

/-- Nonnegative field magnetization is monotone under a graph embedding
and under increases in both the couplings and the field. -/
theorem field_magnetization_le_of_embedding {W F : Type*} [Fintype W] [Fintype F]
    {G : Graph V E} {H : Graph W F} (i : G.Embedding H)
    {K : E → ℝ} {J : F → ℝ} {b : V → ℝ} {c : W → ℝ}
    (hK : ∀ e, 0 ≤ K e) (hJ : ∀ e, 0 ≤ J e) (hb : ∀ v, 0 ≤ b v) (hc : ∀ w, 0 ≤ c w)
    (hBond : ∀ e, K e ≤ J (i.edge e)) (hField : ∀ v, b v ≤ c (i.vertex v)) (u : V) :
    fieldIsingMagnetization G K b u 1 ≤ fieldIsingMagnetization H J c (i.vertex u) 1 := by
  let vertex : Option V ↪ Option W :=
    ⟨Option.map i.vertex, by
      intro a z h
      cases a <;> cases z <;> simp_all [i.vertex.injective.eq_iff]⟩
  let edge : E ⊕ V ↪ F ⊕ W :=
    ⟨Sum.map i.edge i.vertex, by
      intro a z h
      cases a <;> cases z <;> simp_all [i.edge.injective.eq_iff,i.vertex.injective.eq_iff]⟩
  let j : (fieldGhostGraph G).Embedding (fieldGhostGraph H) :=
    { vertex := vertex
      edge := edge
      src_eq := fun e => by
        cases e with
        | inl e => exact congrArg some (i.src_eq e)
        | inr v => rfl
      dst_eq := fun e => by
        cases e with
        | inl e => exact congrArg some (i.dst_eq e)
        | inr v => rfl }
  let x (e : E ⊕ V) := Real.tanh (Sum.elim K b e)
  let y (e : F ⊕ W) := Real.tanh (Sum.elim J c e)
  have smallNonneg (e : E ⊕ V) : 0 ≤ Sum.elim K b e := by cases e; exact hK _; exact hb _
  have bigNonneg (e : F ⊕ W) : 0 ≤ Sum.elim J c e := by cases e; exact hJ _; exact hc _
  have le (e : E ⊕ V) : Sum.elim K b e ≤ Sum.elim J c (j.edge e) := by
    cases e
    · exact hBond _
    · exact hField _
  have monotoneTanh : Monotone Real.tanh := by
    intro a z h
    apply (Real.artanh_le_artanh_iff ⟨Real.neg_one_lt_tanh _,Real.tanh_lt_one _⟩
      ⟨Real.neg_one_lt_tanh _,Real.tanh_lt_one _⟩).mp
    simpa only [Real.artanh_tanh] using h
  have internal := sourceCorrelationOn_mono (fieldGhostGraph G) (y := y ∘ j.edge) Finset.univ
    (fun e => tanh_nonnegative (smallNonneg e)) (fun e => (Real.tanh_lt_one _).le)
    (fun e => monotoneTanh (le e)) (some u) none
  rw [sourceCorrelationOn_univ,sourceCorrelationOn_univ] at internal
  rw [magnetization_eq_ghost,magnetization_eq_ghost,
    isingCorrelation_eq_source _ _ smallNonneg,isingCorrelation_eq_source _ _ bigNonneg]
  exact internal.trans (sourceCorrelation_le_embedding j y
    (fun e => ⟨tanh_nonnegative (bigNonneg e),(Real.tanh_lt_one _).le⟩) (some u) none)

set_option maxHeartbeats 1300000 in
/-- In a nonnegative field, the finite first-exit coefficient itself
bounds magnetization. Each ghost bond carries activity tanh(b). -/
theorem field_magnetization_le_first_exit (G : Graph V E) (K : E → ℝ) (b : V → ℝ)
    (hK : ∀ e, 0 ≤ K e) (hb : ∀ v, 0 ≤ b v) (u : V) :
    fieldIsingMagnetization G K b u 1 ≤ ∑ v, Real.tanh (b v) * isingCorrelation G K u v := by
  let _ : DecidableEq (Option V) := Classical.decEq _
  let J := fieldGhostGraph G
  let K' := Sum.elim K b
  let x (e : E ⊕ V) := Real.tanh (K' e)
  let S := fieldInterior V
  have K0 (e : E ⊕ V) : 0 ≤ K' e := by cases e with
    | inl e => exact hK e
    | inr v => exact hb v
  have x0 (e : E ⊕ V) : 0 ≤ x e := tanh_nonnegative (K0 e)
  have x1 (e : E ⊕ V) : x e ≤ 1 := (Real.tanh_lt_one _).le
  have hi : some u ∈ S := (field_interior_mem _).mpr rfl
  have hg : (none : Option V) ∉ S := fun h => by
    have := (field_interior_mem _).mp h
    contradiction
  have bound := sourceCorrelation_le_first_exit J x x0 S hi hg
  rw [magnetization_eq_ghost, isingCorrelation_eq_source J K' K0]
  refine bound.trans_eq ?_
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
  have nonePart (e : E) :
      (∑ z : Option V × Option V, if Crosses J S (.inl e) z.1 z.2 then
        x (.inl e) * sourceCorrelationOn J x (internalEdges J S) (some u) z.1 *
          sourceCorrelation J x z.2 none else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro z _
    rw [ite_eq_right (ghost_no_original_exit G e z.1 z.2)]
  have ghostPart (v : V) :
      (∑ z : Option V × Option V, if Crosses J S (.inr v) z.1 z.2 then
        x (.inr v) * sourceCorrelationOn J x (internalEdges J S) (some u) z.1 *
          sourceCorrelation J x z.2 none else 0) =
        Real.tanh (b v) * isingCorrelation G K u v := by
    rw [Finset.sum_eq_single (some v,none)]
    · rw [ite_eq_left ((ghost_edge_exit G v _ _).mpr ⟨rfl,rfl⟩), sourceCorrelation_self J x x0, mul_one]
      have internal := (ghostInteriorEmbedding G).sourceCorrelationOn_map x Finset.univ u v
      change sourceCorrelationOn J x (Finset.univ.map (ghostInteriorEmbedding G).edge)
        (some u) (some v) = sourceCorrelationOn G (fun e => Real.tanh (K e)) Finset.univ u v at internal
      rw [sourceCorrelationOn_univ] at internal
      rw [ghost_internal_edges G, internal, isingCorrelation_eq_source G K hK]
      rfl
    · intro z _ hne
      rw [ite_eq_right (fun h => hne (Prod.ext ((ghost_edge_exit G v _ _).mp h).1
        ((ghost_edge_exit G v _ _).mp h).2))]
    · simp
  simp only [nonePart, ghostPart, Finset.sum_const_zero, zero_add]

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.NativeProtectionGhostBoundary

-- P1 SOURCE PaperA.NativeProtectionIncidentRemainder block
/-
module

public import PaperA.NativeProtectionIncidentRestriction
public import PaperA.NativeProtectionIntegerCommonChart
public import PaperA.RelayFillingOddTrails
public import PaperA.LocalAgreement

/-! The off-boundary graph and its odd-vertex charge are the same in
the two incident physical configurations. Its charge is supported on
the actual corners of the flipped primal or shifted-dual face. -/

@[expose] public section
namespace PaperA.CompletePauliLift
noncomputable section
open scoped Classical symmDiff BigOperators
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.StaticWinding
open PaperA.LocalAgreement PaperA.NativeChecks
open PaperA.NativePauli PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.Relay

variable {L : ℕ} [NeZero L]

def incidentSelectedBonds (hL : 5 ≤ L) (a : SingleFaceLabel L) (s : Syndrome (L := L)) :
    Finset (Bond L) :=
  readBondSupport (faceIncidentRawChain (selectedRawSyndrome a.kind s) (selectedPhysicalFace hL a).val).support

def selectedFaceBoundaryBonds (hL : 5 ≤ L) (a : SingleFaceLabel L) : Finset (Bond L) :=
  readBondSupport (boundaryFace (selectedPhysicalFace hL a).val).support

theorem incidentSelectedBonds_update (hL : 5 ≤ L) (a : SingleFaceLabel L) (s : Syndrome (L := L)) :
    incidentSelectedBonds hL a (updateSyndrome hL a s) =
      incidentSelectedBonds hL a s ∆ selectedFaceBoundaryBonds hL a := by
  unfold incidentSelectedBonds selectedFaceBoundaryBonds
  rw [selectedRawSyndrome_update,faceIncidentRawChain_update,support_add_symmDiff]
  ext e
  simp only [mem_readBondSupport,Finset.mem_symmDiff]

def incidentFaceRemainder (hL : 5 ≤ L) (a : SingleFaceLabel L) (s : Syndrome (L := L)) :
    Finset (Bond L) :=
  incidentSelectedBonds hL a s \ selectedFaceBoundaryBonds hL a

def occupiedIncidentFaceEdges (hL : 5 ≤ L) (a : SingleFaceLabel L) (s : Syndrome (L := L)) :
    Finset (Bond L) :=
  incidentSelectedBonds hL a s ∩ selectedFaceBoundaryBonds hL a

theorem incidentFaceRemainder_update (hL : 5 ≤ L) (a : SingleFaceLabel L) (s : Syndrome (L := L)) :
    incidentFaceRemainder hL a (updateSyndrome hL a s) = incidentFaceRemainder hL a s := by
  unfold incidentFaceRemainder
  rw [incidentSelectedBonds_update]
  ext e
  simp only [Finset.mem_sdiff,Finset.mem_symmDiff]
  tauto

theorem incidentSelectedBonds_split (hL : 5 ≤ L) (a : SingleFaceLabel L) (s : Syndrome (L := L)) :
    incidentSelectedBonds hL a s = incidentFaceRemainder hL a s ∪ occupiedIncidentFaceEdges hL a s := by
  ext e
  simp only [incidentFaceRemainder,occupiedIncidentFaceEdges,Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter]
  tauto

theorem incidentSelectedBonds_update_split (hL : 5 ≤ L) (a : SingleFaceLabel L) (s : Syndrome (L := L)) :
    incidentSelectedBonds hL a (updateSyndrome hL a s) =
      incidentFaceRemainder hL a s ∪ (selectedFaceBoundaryBonds hL a \ occupiedIncidentFaceEdges hL a s) := by
  rw [incidentSelectedBonds_update]
  ext e
  simp only [incidentFaceRemainder,occupiedIncidentFaceEdges,Finset.mem_union,Finset.mem_sdiff,
    Finset.mem_inter,Finset.mem_symmDiff]
  tauto

theorem incidentFaceRemainder_boundary (hL : 5 ≤ L) (a : SingleFaceLabel L) (s : Syndrome (L := L))
    (valid : NativeIncidentLiftable hL a s) :
    (incident (graph L)).mulVecLin (edgeBits (incidentFaceRemainder hL a s)) =
      (incident (graph L)).mulVecLin (edgeBits (occupiedIncidentFaceEdges hL a s)) := by
  let f := selectedPhysicalFace hL a
  let u := selectedRawSyndrome a.kind s
  let G := graph L
  let R := incidentFaceRemainder hL a s
  let A := occupiedIncidentFaceEdges hL a s
  have split : edgeBits (incidentSelectedBonds hL a s) = edgeBits R + edgeBits A := by
    funext e
    by_cases h : e ∈ incidentSelectedBonds hL a s <;>
      by_cases d : e ∈ selectedFaceBoundaryBonds hL a <;>
      simp [edgeBits,R,A,incidentFaceRemainder,occupiedIncidentFaceEdges,h,d]
  have hEven : even G (edgeBits (incidentSelectedBonds hL a s)) :=
    readBondSupport_even (faceIncidentRawChain u f.val)
      (faceIncidentRawChain_fillable hL u (selectedRawSyndrome_fillable _ _) f.val valid)
  change (incident G).mulVecLin (edgeBits (incidentSelectedBonds hL a s)) = 0 at hEven
  rw [split,map_add] at hEven
  exact (add_eq_zero_iff_eq_neg.mp hEven).trans (ZModModule.neg_eq_self _)

theorem incidentFaceRemainder_charge_zero_off_corners (hL : 5 ≤ L)
    (a : SingleFaceLabel L) (s : Syndrome (L := L)) (valid : NativeIncidentLiftable hL a s)
    (v : Vertex L) (outside : ¬ corner (selectedPhysicalFace hL a).val.shape v) :
    (incident (graph L)).mulVecLin (edgeBits (incidentFaceRemainder hL a s)) v = 0 := by
  rw [incidentFaceRemainder_boundary hL a s valid,incident_edgeBits_apply_eq_sum]
  apply Finset.sum_eq_zero
  intro e he
  have faceEdge : e.val ∈ (boundaryFace (selectedPhysicalFace hL a).val).support :=
    (mem_readBondSupport _ _).mp (Finset.mem_inter.mp he).2
  have notSrc : (graph L).src e ≠ v := by
    intro eq
    exact outside (boundary_corners _ faceEdge _ ((bond_corner_iff e v).mpr (.inl eq)))
  have notDst : (graph L).dst e ≠ v := by
    intro eq
    exact outside (boundary_corners _ faceEdge _ ((bond_corner_iff e v).mpr (.inr eq)))
  simp [incident,Ne.symm notSrc,Ne.symm notDst]

private def faceCornerAt (f : Face (Fin L)) (b : Bool × Bool) : Vertex L :=
  fun i => if i = f.first then (if b.1 then (f.shape i).2 else (f.shape i).1)
    else if i = f.second then (if b.2 then (f.shape i).2 else (f.shape i).1) else (f.shape i).1

private theorem faceCorner_covered (f : PhysicalFace (L := L)) (v : Vertex L) (hv : corner f.val.shape v) :
    v ∈ (Finset.univ : Finset (Bool × Bool)).image (faceCornerAt f.val) := by
  let b₁ := decide (v f.val.first = (f.val.shape f.val.first).2)
  let b₂ := decide (v f.val.second = (f.val.shape f.val.second).2)
  have pick (i : Axis) :
      (if decide (v i = (f.val.shape i).2) then (f.val.shape i).2 else (f.val.shape i).1) = v i := by
    by_cases h : v i = (f.val.shape i).2
    · simp [h]
    · simpa only [decide_eq_false h,Bool.false_eq_true,ite_false] using ((hv i).resolve_right h).symm
  refine Finset.mem_image.mpr ⟨(b₁,b₂),Finset.mem_univ _,?_⟩
  funext i
  by_cases first : i = f.val.first
  · subst i
    simpa [faceCornerAt,b₁] using pick f.val.first
  by_cases second : i = f.val.second
  · subst i
    simpa [faceCornerAt,first,b₂] using pick f.val.second
  · simp only [faceCornerAt,ite_eq_right first,ite_eq_right second]
    have ordered := (f.property i).2.2 (by simp [first,second])
    exact (hv i).elim Eq.symm (fun h => ordered.trans h.symm)

def faceRemainderOddVertices (hL : 5 ≤ L) (a : SingleFaceLabel L) (s : Syndrome (L := L)) :
    Finset (Vertex L) :=
  Finset.univ.filter fun v => (incident (graph L)).mulVecLin (edgeBits (incidentFaceRemainder hL a s)) v ≠ 0

private theorem sum_incidence_charge_zero (A : Finset (Bond L)) :
    (∑ v : Vertex L, (incident (graph L)).mulVecLin (edgeBits A) v) = 0 := by
  simp_rw [incident_edgeBits_apply_eq_sum]
  rw [Finset.sum_comm (f := fun (v : Vertex L) (e : Bond L) => incident (graph L) v e)]
  apply Finset.sum_eq_zero
  intro e he
  let : DecidableEq (Vertex L) := Classical.decEq _
  have one (x : Vertex L) : (∑ v : Vertex L, if v = x then (1 : Bit) else 0) = 1 := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro v hv hne
      simp [hne]
    · simp
  simp only [incident,Finset.sum_add_distrib,one]
  exact ZModModule.add_self (1 : Bit)

theorem faceRemainderOddVertices_card_cases (hL : 5 ≤ L) (a : SingleFaceLabel L)
    (s : Syndrome (L := L)) (valid : NativeIncidentLiftable hL a s) :
    let n := (faceRemainderOddVertices hL a s).card
    n = 0 ∨ n = 2 ∨ n = 4 := by
  let q := (incident (graph L)).mulVecLin (edgeBits (incidentFaceRemainder hL a s))
  let V := faceRemainderOddVertices hL a s
  let f := selectedPhysicalFace hL a
  have within : V ⊆ (Finset.univ : Finset (Bool × Bool)).image (faceCornerAt f.val) := by
    intro v hv
    apply faceCorner_covered f v
    exact not_not.mp (fun hn => (Finset.mem_filter.mp hv).2
      (incidentFaceRemainder_charge_zero_off_corners hL a s valid v hn))
  have card : V.card ≤ 4 := by
    exact (Finset.card_le_card within).trans ((Finset.card_image_le).trans (by decide))
  have cast : (V.card : Bit) = 0 := by
    calc
      (V.card : Bit) = ∑ v ∈ V, (1 : Bit) := by simp
      _ = ∑ v ∈ V, q v :=
        Finset.sum_congr rfl fun v hv => (zmod_two_eq_one_of_ne_zero _ (Finset.mem_filter.mp hv).2).symm
      _ = ∑ v : Vertex L, q v :=
        Finset.sum_subset (Finset.subset_univ V) (fun v _ hv => by
          by_contra hn
          exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩))
      _ = 0 := sum_incidence_charge_zero (incidentFaceRemainder hL a s)
  change V.card = 0 ∨ V.card = 2 ∨ V.card = 4
  obtain ⟨k,hk⟩ := ZMod.natCast_eq_zero_iff_even.mp cast
  omega
private theorem faceRemainderCharge_eq_sum (hL : 5 ≤ L) (a : SingleFaceLabel L) (s : Syndrome (L := L)) :
    (incident (graph L)).mulVecLin (edgeBits (incidentFaceRemainder hL a s)) =
      ∑ v ∈ faceRemainderOddVertices hL a s,
        @Pi.single (Vertex L) (fun _ => Bit) (fun _ => inferInstance) (Classical.decEq _) v 1 := by
  let : DecidableEq (Vertex L) := Classical.decEq _
  let V := faceRemainderOddVertices hL a s
  let q := (incident (graph L)).mulVecLin (edgeBits (incidentFaceRemainder hL a s))
  funext x
  change q x = (∑ v ∈ V, Pi.single v (1 : Bit)) x
  rw [Finset.sum_apply]
  by_cases hx : x ∈ V
  · have hOne : q x = 1 := zmod_two_eq_one_of_ne_zero _ (Finset.mem_filter.mp hx).2
    rw [hOne,
      Finset.sum_eq_single x (fun y _ hne => by simp [Ne.symm hne])
        (fun hn => (hn hx).elim)]
    simp
  · have hz : q x = 0 := by
      by_contra hn
      exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
    rw [hz]
    symm
    apply Finset.sum_eq_zero
    intro v hv
    have ne : v ≠ x := fun h => hx (h ▸ hv)
    simp [Ne.symm ne]

theorem incidentFaceRemainder_split_if_two_odd (hL : 5 ≤ L) (a : SingleFaceLabel L)
    (s : Syndrome (L := L)) (card : (faceRemainderOddVertices hL a s).card = 2) :
    letI : DecidableEq (Bond L) := Classical.decEq _
    ∃ (u v : Vertex L) (P : Finset (Bond L)) (verts : Finset (Vertex L)),
      u ≠ v ∧ faceRemainderOddVertices hL a s = {u,v} ∧ P ⊆ incidentFaceRemainder hL a s ∧
        SimplePath (graph L) u v P verts ∧
          even (graph L) (edgeBits (incidentFaceRemainder hL a s \ P)) := by
  obtain ⟨u,v,hne,hSet⟩ := Finset.card_eq_two.mp card
  have q : (incident (graph L)).mulVecLin (edgeBits (incidentFaceRemainder hL a s)) = twoSource u v := by
    rw [faceRemainderCharge_eq_sum,hSet,Finset.sum_pair hne,twoSource]
  obtain ⟨P,verts,sub,path,residual⟩ :=
    two_odd_vertices_trail_and_closed_residual (graph L) (incidentFaceRemainder hL a s) u v q
  exact ⟨u,v,P,verts,hne,hSet,sub,path,residual⟩

theorem incidentFaceRemainder_split_if_four_odd (hL : 5 ≤ L) (a : SingleFaceLabel L)
    (s : Syndrome (L := L)) (card : (faceRemainderOddVertices hL a s).card = 4) :
    let H := incidentFaceRemainder hL a s
    ∃ u v w z : Vertex L, faceRemainderOddVertices hL a s = {u,v,w,z} ∧
      (twoDisjointTrailsAndClosedResidual (graph L) H u v w z ∨
        twoDisjointTrailsAndClosedResidual (graph L) H u w v z ∨
        twoDisjointTrailsAndClosedResidual (graph L) H u z v w) := by
  obtain ⟨u,v,w,z,huv,huw,huz,hvw,hvz,hwz,hSet⟩ := Finset.card_eq_four.mp card
  have q : (incident (graph L)).mulVecLin (edgeBits (incidentFaceRemainder hL a s)) =
      twoSource u v + twoSource w z := by
    rw [faceRemainderCharge_eq_sum,hSet,Finset.sum_insert (by simp [huv,huw,huz]),
      Finset.sum_insert (by simp [hvw,hvz]),Finset.sum_pair hwz]
    simp [twoSource,add_assoc]
  exact ⟨u,v,w,z,hSet,
    four_odd_vertices_two_trails_and_closed_residual (graph L) (incidentFaceRemainder hL a s) u v w z q⟩
theorem incidentFaceRemainder_even_of_zero_odd (hL : 5 ≤ L) (a : SingleFaceLabel L) (s : Syndrome (L := L))
    (card : (faceRemainderOddVertices hL a s).card = 0) :
    even (graph L) (edgeBits (incidentFaceRemainder hL a s)) := by
  change (incident (graph L)).mulVecLin (edgeBits (incidentFaceRemainder hL a s)) = 0
  rw [faceRemainderCharge_eq_sum,Finset.card_eq_zero.mp card,Finset.sum_empty]
end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.NativeProtectionIncidentRemainder

-- P1 SOURCE PaperA.NativeProtectionMatchedFirstExit block
/-
module

public import PaperA.NativeProtectionGhostBoundary
public import PaperA.IsingStaticBallDecayDeepCold

/-! The doubled-cover comparison uses a common all-plus endpoint law.
First-exit switching supplies its small bias on the matched ball. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section

open scoped BigOperators Classical
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus
open PaperA.Relay.Exchange PaperA.Ising.Xi

private theorem native_ball_plus_first_exit {L : ℕ} [NeZero L] (hL : 5 ≤ L)
    {w A m : ℝ} (hA : 0 ≤ A) (hm : 0 ≤ m)
    (hDecay : BallInteriorCorrelationDecay w A m) (center : Vertex L) {R : ℕ}
    (hR : 2*(R+1) < L) (S : Finset (Bond L)) (u : ↥(finiteGraphBall center R))
    (hu : distance center u.val ≤ 1) :
    fieldIsingMagnetization (interiorGraph (graph L) (finiteGraphBall center R))
      (fun e => cavityIsingCoupling S w e.val)
      (exteriorSpinField (graph L) (finiteGraphBall center R) (cavityIsingCoupling S w) 0) u 1 ≤
    (2*(R : ℝ)+1)^4 * (A*Real.exp (-(m*((R : ℝ)-1)))) := by
  let B := finiteGraphBall center R
  let K := cavityIsingCoupling S w
  let I := interiorGraph (graph L) B
  let b := exteriorSpinField (graph L) B K 0
  let D := interiorBoundarySites (graph L) B
  let g := A*Real.exp (-(m*((R : ℝ)-1)))
  have hK (e : Bond L) : 0 ≤ K e := cavityIsingCoupling_nonneg S w e
  have hb (v : ↥B) : 0 ≤ b v := exteriorSpinField_all_plus_nonneg _ _ _ hK v
  have hg : 0 ≤ g := by dsimp [g]; positivity
  have hPair (v : ↥B) (hv : v ∈ D) :
      isingCorrelation I (fun e => K e.val) u v ≤ g := by
    apply (hDecay L center R hL hR S u v).trans
    have hdist := finiteGraphBall_boundary_site_distance hL center R v hv
    have ht := distance_triangle center u.val v.val
    have hgap : (R : ℝ) - 1 ≤ (distance u.val v.val : ℝ) := by
      have hNat : R ≤ distance u.val v.val + 1 := by omega
      have hr : (R : ℝ) ≤ (distance u.val v.val : ℝ)+1 := by exact_mod_cast hNat
      linarith
    apply mul_le_mul_of_nonneg_left _ hA
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (mul_le_mul_of_nonneg_left hgap hm)
  let W (v : ↥B) := Real.tanh (b v) * isingCorrelation I (fun e => K e.val) u v
  have outside : ∑ v ∈ D, W v = ∑ v, W v := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro v _ hv
    have zero := exteriorSpinField_all_plus_outside_boundary (graph L) B K v hv
    simp [W,b,zero]
  have hCard : (D.card : ℝ) ≤ (2*(R : ℝ)+1)^4 := by
    exact_mod_cast interiorBoundarySites_card_le_ball center (by omega : 2*R < L)
  calc
    _ ≤ ∑ v, W v := field_magnetization_le_first_exit I _ b (fun e => hK e.val) hb u
    _ = ∑ v ∈ D, W v := outside.symm
    _ ≤ ∑ _v ∈ D, g := by
      apply Finset.sum_le_sum
      intro v hv
      have h0 : 0 ≤ Real.tanh (b v) := by
        rw [Real.tanh_eq]
        exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith [hb v]))) (by positivity)
      exact (mul_le_mul_of_nonneg_left (hPair v hv) h0).trans
        (mul_le_of_le_one_left hg (Real.tanh_lt_one _).le)
    _ = (D.card : ℝ) * g := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hCard hg

private def canonicalFieldMean {V E : Type*} [Finite V] [Finite E]
    (G : Graph V E) (K : E → ℝ) (b : V → ℝ) (z : V) (t : ℝ) : ℝ :=
  @fieldIsingMagnetization V E (Fintype.ofFinite V) (Fintype.ofFinite E) G K b z t

private theorem field_mean_fintype_irrel {V E : Type*} [iv : Fintype V] [ie : Fintype E]
    (G : Graph V E) (K : E → ℝ) (b : V → ℝ) (z : V) (t : ℝ) :
    fieldIsingMagnetization G K b z t = canonicalFieldMean G K b z t :=
  congrArg₂ (fun v e => @fieldIsingMagnetization V E v e G K b z t)
    (Subsingleton.elim iv (Fintype.ofFinite V)) (Subsingleton.elim ie (Fintype.ofFinite E))

private theorem all_plus_ordered_endpoint {V E : Type*} [Fintype V] [Fintype E]
    (G : Graph V E) (B : Finset V) (K : E → ℝ) (hK : ∀ e, 0 ≤ K e) (u v : ↥B) :
    ∃ joint, UpperBondCoupling (isingBondMarginal G K u.val v.val)
      (allPlusInteriorBondMarginal G B K u v) joint :=
  isingBondMarginal_ordered_below_all_plus G B K hK u v
    (fieldOrderedBondCouplings_of_nonneg (interiorGraph G B) (fun e => K e.val) (fun e => hK e.val))

set_option maxHeartbeats 1300000 in
private theorem native_matched_bond_plus_first_exit {L : ℕ} [NeZero L] [NeZero (2*L)] (hL : 5 ≤ L)
    {w A m : ℝ} (hA : 0 ≤ A) (hm : 0 ≤ m)
    (hDecay : BallInteriorCorrelationDecay w A m) {R : ℕ} (hR : 2*(R+1) < L) (hR₁ : 1 ≤ R) :
    MatchedBondPlusInput hL R w
      (4 * ((2*(R : ℝ)+1)^4 * (A*Real.exp (-(m*((R : ℝ)-1)))))) := by
  intro T e _ hMatch
  let u := (graph (2*L)).src e
  let v := (graph (2*L)).dst e
  let B := finiteGraphBall u R
  let B₀ := finiteGraphBall (coverBase u) R
  let K := cavityIsingCoupling (Finset.univ \ T) w
  let K₀ := cavityIsingCoupling (Finset.univ \ T.image (coverBondBase hL)) w
  have hu : distance u u = 0 := by simp [distance]
  have hv : distance u v ≤ 1 := bond_endpoints_distance_le (by omega) e (.inl rfl) (.inr rfl)
  let a : ↥B := ⟨u,(mem_finiteGraphBall _ _ _).mpr (by rw [hu]; omega)⟩
  let b : ↥B := ⟨v,(mem_finiteGraphBall _ _ _).mpr (hv.trans hR₁)⟩
  let f := coverBallInteriorRelabel hL u hR
  let ν := allPlusInteriorBondMarginal (graph (2*L)) B K a b
  have hK (e : Bond (2*L)) : 0 ≤ K e := cavityIsingCoupling_nonneg _ _ _
  have hK₀ (e : Bond L) : 0 ≤ K₀ e := cavityIsingCoupling_nonneg _ _ _
  have hMatchK (g : Bond (2*L)) (hg : Hits (graph (2*L)) (graphBall u R) g) :
      K₀ (coverBondBase hL g) = K g :=
    matched_cavityIsingCoupling_at_incident hL w T e hMatch u (.inl rfl) g hg
  have hPlus : allPlusInteriorBondMarginal (graph L) B₀ K₀ (f.vertex a) (f.vertex b) = ν :=
    coverBall_allPlus_bondMarginal_eq hL u hR K₀ K hMatchK a b
  obtain ⟨left,hleft⟩ := all_plus_ordered_endpoint (graph L) B₀ K₀ hK₀ (f.vertex a) (f.vertex b)
  obtain ⟨right,hright⟩ := all_plus_ordered_endpoint (graph (2*L)) B K hK a b
  rw [hPlus] at hleft
  refine ⟨ν,left,right,hleft,hright,?_⟩
  have hMa := native_ball_plus_first_exit (L := 2*L) (by omega) hA hm hDecay u
    (by omega : 2*(R+1) < 2*L) (Finset.univ \ T) a (by change distance u u ≤ 1; omega)
  have hMb := native_ball_plus_first_exit (L := 2*L) (by omega) hA hm hDecay u
    (by omega : 2*(R+1) < 2*L) (Finset.univ \ T) b hv
  simp only [ν,allPlusInteriorBondMarginal,fieldIsingBondMarginal_first_mean,fieldIsingBondMarginal_second_mean]
  dsimp only [B,K]
  simp only [field_mean_fintype_irrel] at hMa hMb ⊢
  linarith only [hMa,hMb]

/-- Supply the common all-plus endpoint input using only the ordinary
subcritical free Ising decay and finite first exit. -/
theorem native_protection_matched_plus_of_first_exit {w : ℝ} (hw : 0 < w)
    (decay : FreeLimitSubcriticalDecay (Real.exp (-w))) :
    ∃ C > 0, ∃ c > 0, ProtectionMatchedPlus w C c := by
  obtain ⟨A,hA,m,hm,hBall⟩ := ballInteriorCorrelationDecay_of_free_limit hw decay
  have x : Real.exp (-w) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hw)⟩
  let K := Real.artanh (Real.exp (-w))
  have hK : 0 < K := Real.artanh_pos x
  let A' := A/(8*K)
  have hA' : 0 ≤ A' := by dsimp [A']; positivity
  let D := ballLocalityConstant w A' m
  let C := 4*D+1
  let c := m/2
  have hD : 0 ≤ D := ballLocalityConstant_nonneg hA'
  refine ⟨C,by dsimp [C]; positivity,c,by dsimp [c]; positivity,?_⟩
  intro L hL hMin hMax
  let _ : NeZero L := ⟨by omega⟩
  let _ : NeZero (2*L) := ⟨by omega⟩
  let R := protectionRadius L/4
  have hR : 2*(R+1) < L := by dsimp [R]; omega
  have hr : 1 ≤ R := by dsimp [R]; omega
  have hPlus := native_matched_bond_plus_first_exit hL hA.le hm.le hBall hR hr
  intro T e he hNear
  obtain ⟨ν,left,right,hl,hr',hδ⟩ := hPlus T e he hNear
  refine ⟨ν,left,right,hl,hr',hδ.trans ?_⟩
  have rescale : 4 * ((2*(R : ℝ)+1)^4 * (A*Real.exp (-(m*((R : ℝ)-1))))) =
      4*ballBoundaryResponseBound w A' m R := by
    unfold ballBoundaryResponseBound
    change _ = 4*((2*(R : ℝ)+1)^4 * (8*K) * (A'*Real.exp (-(m*((R : ℝ)-1)))))
    dsimp [A']
    field_simp [hK.ne']
  rw [rescale]
  apply (ballBoundaryResponse_exp_bound hA' hm hr).trans
  exact mul_le_mul_of_nonneg_right (show D ≤ C/4 by dsimp [C]; linarith) (Real.exp_nonneg _)

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.NativeProtectionMatchedFirstExit

-- P1 SOURCE PaperA.NativeProtectionPaperFirstExit block
/-
module

public import PaperA.NativeProtectionMatchedFirstExit
public import PaperA.NativeStaticRateOrdered
public import PaperA.NativeOrderedPaper

/-! Appendix T's lifetime lower rate for the original complete native
heat bath, in units of the independent axial winding rate. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section

open scoped ENNReal Topology
open Filter PaperA.Ising.Xi PaperA.Targets PaperA.CompletePauliLift PaperA.LowTemperature
open PaperA.LogicalFiber PaperA.ThermalFrameBridge

/-- The actual native generator only uses a common upper cap on the
KMS rates. This bound applies to each of the two allowed readouts. -/
theorem native_capped_error_eventually_of_free_decay (F : NativeLowTemperatureFamily)
    {w γ : ℝ} (hw : 0 < w) (decay : FreeLimitSubcriticalDecay (Real.exp (-w)))
    (cap : ∀ (L : ℕ) [NeZero L] (hL : 5 ≤ L), (F w L hL).rates.gamma0 = γ) :
    ∃ A > 0, ∃ a > 0, ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] (hL : 5 ≤ L)
      (X : Readout) (t : ℝ), 0 ≤ t → nativeLowTemperatureError hL (F w L hL) w X t ≤
        min 2 (4*nativeMismatchEnvelope A a L + 48*γ*(L : ℝ)^4*t*nativeProtectionResidual w L) := by
  obtain ⟨A,hA,a,ha,tail⟩ := native_filling_mismatch_eventually_of_free_limit hw decay
  refine ⟨A,hA,a,ha,?_⟩
  filter_upwards [tail] with L hTail
  intro _ hL X t ht
  let D := F w L hL
  let R := canonicalR1BFullData hL
  let K := nativeIntegerFilling hL
  have compatible := nativeIntegerFilling_compatibility_of_oddTrails hL (nativeOddTrailComparison_proved hL)
  have finite := native_prescribed_error_le_nativeResidual hL w D.rates
    D.lambShift D.lambShift_allowed D.lambShift_selfAdjoint R D.basis D.basis_isometry D.basis_code
    K compatible t ht
  have mismatch := hTail hL R K (nativeIntegerFilling_mismatch_support hL)
  have capEq : D.rates.gamma0 = γ := cap L hL
  rw [capEq] at finite
  refine (native_low_temperature_error_le_prescribed hL D w X t).trans
    (finite.trans (min_le_min le_rfl ?_))
  exact add_le_add_left (mul_le_mul_of_nonneg_left mismatch (by norm_num)) _
set_option maxHeartbeats 1300000 in
/-- The order-two exponent holds for both native readouts. The endpoint
comparison uses finite first exit on the ghost-augmented graph. -/
theorem native_paper_static_rate_protection_capped (F : NativeLowTemperatureFamily)
    {w γ ε : ℝ} (cold : plusCriticalPenalty < w) (hγ : 0 < γ) (hε : admissible ε)
    (cap : ∀ (L : ℕ) [NeZero L] (hL : 5 ≤ L), (F w L hL).rates.gamma0 = γ)
    (X : Readout) :
    let hw := (paper_ordered_coupling cold).1
    let decay := ordered_coupling_free_decay hw (paper_ordered_coupling cold).2
    let ξ := nativeCorrelationLength hw decay
    (↑(2*ξ⁻¹ : ℝ) : EReal) ≤ liminf (protectionLogRate (fun L => ENNReal.ofReal γ *
      nativeLowTemperatureLife F w ε X L)) atTop := by
  intro hw decay ξ
  let m := nativeAxialMass (Real.exp_pos (-w)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le))
  have hm : m = ξ⁻¹ := (native_static_winding_rate_ordered hw (paper_ordered_coupling cold).2).2.2.1
  change (↑(2*ξ⁻¹ : ℝ) : EReal) ≤ liminf (protectionLogRate (fun L => ENNReal.ofReal γ *
    nativeLowTemperatureLife F w ε X L)) atTop
  rw [← hm]
  obtain ⟨C,hC,c,hc,plus⟩ := native_protection_matched_plus_of_first_exit hw decay
  have cmp := native_protection_residual_eventually_of_locality hw hC.le decay
    (protectionBondLocality_of_matched_plus hw plus)
  obtain ⟨A,_,a,ha,errors⟩ := native_capped_error_eventually_of_free_decay F hw decay cap
  apply protection_liminf_of_exponential_prefix
  intro δ hδ
  let T (L : ℕ) := Real.exp ((2*m-δ)*(L : ℝ)) / γ
  have hδ₂ : 0 < δ/2 := by positivity
  have residual := static_protection_envelope_rate w m hC.le hc (δ/2) hδ₂
  have polynomial : Tendsto (fun L : ℕ => (L : ℝ)^4*Real.exp (-(δ/2)*(L : ℝ))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (4 : ℝ) (δ/2) hδ₂).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    change Tendsto (fun L : ℕ => (L : ℝ)^((4 : ℕ) : ℝ)*Real.exp (-(δ/2)*(L : ℝ))) atTop (𝓝 0) at h
    simpa only [Real.rpow_natCast] using h
  have small : Tendsto (fun L => 4*nativeMismatchEnvelope A a L +
      48*((L : ℝ)^4*Real.exp (-(δ/2)*(L : ℝ)))) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using
      ((nativeMismatchEnvelope_tendsto (C := A) ha).const_mul 4).add (polynomial.const_mul 48)
  filter_upwards [eventually_ge_atTop (5 : ℕ),cmp,residual,errors,
    (tendsto_order.mp small).2 ε hε.1] with L hL hN hrate hE hεL
  let _ : NeZero L := ⟨by omega⟩
  have hT : 0 ≤ T L := (div_pos (Real.exp_pos _) hγ).le
  have lifeLower : ENNReal.ofReal (T L) ≤ nativeLowTemperatureLife F w ε X L := by
    rw [nativeLowTemperatureLife,dite_eq_left hL]
    apply PaperA.GibbsRegional.lifetime_lower_of_interval_bound _ _ _ hT
    intro t ht
    refine ((hE hL X t ht.1).trans (min_le_right _ _)).trans ?_
    have hcoef : 0 ≤ 48*γ*(L : ℝ)^4 := by positivity
    have hBound : 48*γ*(L : ℝ)^4*t*nativeProtectionResidual w L ≤
        48*γ*(L : ℝ)^4*T L*Real.exp (-(2*m-δ/2)*(L : ℝ)) :=
      (mul_le_mul_of_nonneg_left (hN.trans hrate) (mul_nonneg hcoef ht.1)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 hcoef) (Real.exp_nonneg _))
    have cancel : 48*γ*(L : ℝ)^4*T L*Real.exp (-(2*m-δ/2)*(L : ℝ)) =
        48*((L : ℝ)^4*Real.exp (-(δ/2)*(L : ℝ))) := by
      calc
        _ = 48*((L : ℝ)^4*(Real.exp ((2*m-δ)*(L : ℝ))*Real.exp (-(2*m-δ/2)*(L : ℝ)))) := by
          unfold T
          field_simp
        _ = _ := by
          rw [← Real.exp_add,show (2*m-δ)*(L : ℝ)+ -(2*m-δ/2)*(L : ℝ) = -(δ/2)*(L : ℝ) by ring]
    rw [cancel] at hBound
    exact (add_le_add_right hBound _).trans hεL.le
  have scaled : ENNReal.ofReal γ * ENNReal.ofReal (T L) ≤
      ENNReal.ofReal γ * nativeLowTemperatureLife F w ε X L := by gcongr
  rw [← ENNReal.ofReal_mul hγ.le] at scaled
  have γT : γ*T L = Real.exp ((2*m-δ)*(L : ℝ)) := by unfold T; field_simp
  simpa only [γT] using scaled

set_option maxHeartbeats 1300000 in
/-- The fixed-clock reference heat bath is a specialization of the
protection theorem for complete rate-capped KMS baths. -/
theorem native_paper_static_rate_protection (input : NativeR1BPhysicalInputFamily)
    {w γ ε : ℝ} (cold : plusCriticalPenalty < w) (hγ : 0 < γ) (hε : admissible ε) (X : Readout) :
    let hw := (paper_ordered_coupling cold).1
    let decay := ordered_coupling_free_decay hw (paper_ordered_coupling cold).2
    let ξ := nativeCorrelationLength hw decay
    (↑(2*ξ⁻¹ : ℝ) : EReal) ≤ liminf (protectionLogRate (fun L => ENNReal.ofReal γ *
      nativeReferenceLife (canonicalR1BIntegerFamily input) w hγ ε X L)) atTop := by
  let F : NativeLowTemperatureFamily := by
    intro _ L _ hL
    let D := input L hL
    exact {
      rates := PaperA.Relay.referenceRelayRates γ hγ
      lambShift := D.lambShift
      lambShift_allowed := D.lambShift_allowed
      lambShift_selfAdjoint := D.lambShift_selfAdjoint
      basis := D.basis
      basis_isometry := D.basis_isometry
      basis_code := D.basis_code
    }
  have eq : nativeLowTemperatureLife F w ε X = nativeReferenceLife (canonicalR1BIntegerFamily input) w hγ ε X := by
    funext L
    unfold nativeLowTemperatureLife nativeReferenceLife
    split
    · cases X <;> rfl
    · rfl
  simpa only [eq] using native_paper_static_rate_protection_capped F cold hγ hε (fun _ _ _ => rfl) X

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.NativeProtectionPaperFirstExit

-- P1 SOURCE PaperA.NativeStaticProtectionAssembled block
/-
module

public import PaperA.NativeProtectionIntegerMixedFace
public import PaperA.RelayNativeFourTrailMatching

/-! The mixed-face geometry for the actual filling section is internal
to the static-rate protection estimate. -/

@[expose] public section
namespace PaperA.CompletePauliLift
noncomputable section

open scoped Classical ENNReal Topology
open Filter PaperA.Ising.StaticWinding PaperA.Ising.Xi PaperA.Targets

theorem canonical_r1b_integer_physical_protection_of_free_decay
    (input : NativeR1BPhysicalInputFamily)
    {w γ ε : ℝ} (hw : 0 < w) (hγ : 0 < γ) (hε : 0 < ε)
    (hDecay : FreeLimitSubcriticalDecay (Real.exp (-w)))
    (hGHS : NonnegativeFieldMagnetizationConcavity) (X : Readout) :
    (↑(2*nativeAxialMass (Real.exp_pos (-w))
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le))) : EReal) ≤
      liminf (protectionLogRate (fun L => ENNReal.ofReal γ *
        nativeReferenceLife (canonicalR1BIntegerFamily input) w hγ ε X L)) atTop := by
  apply canonical_r1b_integer_physical_protection_of_oddTrails input hw hγ hε hDecay hGHS _ X
  exact Eventually.of_forall fun _ _ hL => nativeOddTrailComparison_proved hL

theorem canonical_r1b_integer_physical_protection_deepCold_of_GHS
    (input : NativeR1BPhysicalInputFamily)
    {w γ ε : ℝ} (hSmall : 7*Real.exp (-w) < 1) (hγ : 0 < γ) (hε : 0 < ε)
    (hGHS : NonnegativeFieldMagnetizationConcavity) (X : Readout) :
    (↑(2*nativeAxialMass (Real.exp_pos (-w)) (by linarith [Real.exp_pos (-w)])) : EReal) ≤
      liminf (protectionLogRate (fun L => ENNReal.ofReal γ *
        nativeReferenceLife (canonicalR1BIntegerFamily input) w hγ ε X L)) atTop := by
  apply canonical_r1b_integer_physical_protection_deepCold_of_oddTrails input hSmall hγ hε hGHS _ X
  exact Eventually.of_forall fun _ _ hL => nativeOddTrailComparison_proved hL

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.NativeStaticProtectionAssembled

-- P1 SOURCE PaperA.NativeStaticRateOrdered block
/-
module

public import PaperA.IsingStaticRateCorollaries
public import PaperA.IsingXiNativeMemory
public import PaperA.NativeStaticProtectionAssembled
public import PaperA.RelayLatticePlusSharpness

/-! Feed the proven lattice sharpness theorem to the all-integer static
rate and its native thermal-frame protection consequence. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section

open scoped ENNReal Topology
open Filter PaperA.Ising.Xi PaperA.Cubical PaperA.Targets PaperA.CompletePauliLift

theorem ordered_coupling_free_decay {w : ℝ} (hw : 0 < w)
    (cold : Real.artanh (Real.exp (-w)) < plusCriticalCoupling) :
    FreeLimitSubcriticalDecay (Real.exp (-w)) :=
  freeLimitSubcriticalDecay_of_paper_sharpness hw
    (latticeSharpnessInput_of_strict_cold_coupling hw cold)

/-- The all-integer torus partition-ratio limit, in the same normalization
as the free axial correlation length and the free rectangular FK costs. -/
theorem native_static_winding_rate_ordered {w : ℝ} (hw : 0 < w)
    (cold : Real.artanh (Real.exp (-w)) < plusCriticalCoupling) :
    let ξ := nativeCorrelationLength hw (ordered_coupling_free_decay hw cold)
    let m := nativeAxialMass (Real.exp_pos (-w)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le))
    Tendsto (fun L : ℕ => -Real.log (windingRatioAtSize w 0 L)/(L : ℝ)) atTop (𝓝 m) ∧
      0 < m ∧ m = ξ⁻¹ ∧ m = sInf (finiteBoxCosts (axisBoxConnection (Real.exp (-w)) 0)) := by
  let decay := ordered_coupling_free_decay hw cold
  let hx := Real.exp_pos (-w)
  let hx1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le)
  obtain ⟨limit,pos⟩ := native_winding_rate_eq_mass_of_free_decay hw decay
  exact ⟨limit,pos,nativeAxialMass_eq_free_inverse_length hx hx1 decay,
    axialMass_eq_inf_finite_box_cost (nativeFreeAxialData hx hx1)⟩

theorem native_static_winding_sharp_constant_of_finite_cap {w : ℝ} (hw : 0 < w)
    (activity : Real.exp (-w) ≤ 1/8)
    (finiteCap : ∀ᶠ L : ℕ in atTop,
      windingRatioAtSize w 0 L ≤ allHomologyWindingCap (Real.exp (-w)) L) :
    sharpWindingEta (Real.exp (-w)) ≤
      2*nativeAxialMass (Real.exp_pos (-w)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le)) :=
  native_sharp_winding_eta_of_finite_cap hw activity finiteCap

theorem native_static_rate_physical_protection_of_GHS
    (input : NativeR1BPhysicalInputFamily)
    {w γ ε : ℝ} (hw : 0 < w) (cold : Real.artanh (Real.exp (-w)) < plusCriticalCoupling)
    (hγ : 0 < γ) (hε : admissible ε) (hGHS : NonnegativeFieldMagnetizationConcavity)
    (X : Readout) :
    let ξ := nativeCorrelationLength hw (ordered_coupling_free_decay hw cold)
    (↑(2*ξ⁻¹ : ℝ) : EReal) ≤ liminf (protectionLogRate (fun L => ENNReal.ofReal γ *
      nativeReferenceLife (canonicalR1BIntegerFamily input) w hγ ε X L)) atTop := by
  intro ξ
  have decay := ordered_coupling_free_decay hw cold
  have protection := canonical_r1b_integer_physical_protection_of_free_decay
    input hw hγ hε.1 decay hGHS X
  rw [(native_static_winding_rate_ordered hw cold).2.2.1] at protection
  exact protection

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.NativeStaticRateOrdered

-- P1 SOURCE PaperA.RelayFreeLimitDecay block
/-
module

public import PaperA.IsingXiExplicitDecay
public import PaperA.RelayCavityTails

/-! The free-lattice exit certificate transfers axial infinite-volume
decay to a uniform finite-torus two-point estimate, including deletions. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical
open PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus PaperA.Ising.Xi
open PaperA.Ising.FreeLatticeBox PaperA.Cubical PaperA.Relay.Current

theorem deleted_torus_two_point_of_free_limit {x : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1)
    (freeDecay : FreeLimitSubcriticalDecay x) :
    ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ y : Bond L → ℝ, (∀ e, 0 ≤ y e) → (∀ e, y e ≤ x) →
        ∀ u v : Vertex L, sourceCorrelation (graph L) y u v ≤ C * Real.exp (-c * supDistance u v) := by
  obtain ⟨cross⟩ := canonical_cube_first_crossing hx le_rfl hx₁ freeDecay
  let R := radiusParameter cross.radius
  let α := cubeCoefficient x cross.radius
  have hR : 0 < R := by unfold R radiusParameter; omega
  have hα : 0 < α := (by positivity : 0 < x / 2).trans_le cross.alpha_low
  have hα₁ : α < 1 := cross.alpha_high.trans_lt (by norm_num)
  let c := GibbsRegional.isingDecay α R
  have cp : 0 < c := by
    change 0 < -Real.log α / (R : ℝ)
    exact div_pos (neg_pos.mpr (Real.log_neg hα hα₁)) (Nat.cast_pos.mpr hR)
  refine ⟨α⁻¹,inv_pos.mpr hα,c,cp,max 5 (4 * R + 4),?_⟩
  intro L _ size y hy hdom u v
  have hL : 5 ≤ L := (le_max_left _ _).trans size
  have room : 4 * R + 4 ≤ L := (le_max_right _ _).trans size
  have bound := (torus_source_correlation_of_free_certificate hL room
    (cubeFreeCertificate x cross.radius) hR hα hα₁ hx₁ y hy hdom u v).2
  exact bound.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr (supDistance_le_distance u v)) (neg_nonpos.mpr cp.le)))
    (inv_nonneg.mpr hα.le))

theorem deleted_torus_two_point_of_seven_activity_lt_one {x : ℝ}
    (hx : 0 < x) (small : 7 * x < 1) :
    ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ y : Bond L → ℝ, (∀ e, 0 ≤ y e) → (∀ e, y e ≤ x) →
        ∀ u v : Vertex L, sourceCorrelation (graph L) y u v ≤ C * Real.exp (-c * supDistance u v) :=
  deleted_torus_two_point_of_free_limit hx (by linarith)
    (freeLimitSubcriticalDecay_of_seven_activity_lt_one hx small)

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayFreeLimitDecay

-- P1 SOURCE PaperA.RelayIntegerFillingClass block
/-
module

public import PaperA.RelayAlignedFillingBoxes

/-! The projected filling of a connected even support is independent of
its chosen lift, the enclosing finite period, and its finite primitive. -/

@[expose] public section
namespace PaperA.Relay
noncomputable section
open scoped Classical Fin.NatCast BigOperators
open PaperA.Cubical PaperA.Cubical.Grid Tile PaperA.FK PaperA.FK.Torus
open PaperA.FK.Torus.IsingGeometry PaperA.Ising PaperA.Ising.Torus PaperA.Ising.StaticWinding
open PaperA.PauliQuotient PaperA.Relay.Scan

variable {L P Q : ℕ} [NeZero L]

theorem consistentLift_anchor_difference (hL : 5 ≤ L) {A : Finset (Bond L)}
    {sheets other : Vertex L → Axis → ℤ}
    (liftA : ConsistentBondLift A sheets) (liftB : ConsistentBondLift A other)
    (e : Bond L) (he : e ∈ A) (i : Axis) :
    let diff := fun v => liftCoordinate sheets v i - liftCoordinate other v i
    diff ((graph L).src e) = diff (bondAnchor e).2 ∧
      diff ((graph L).dst e) = diff (bondAnchor e).2 := by
  let diff := fun v => liftCoordinate sheets v i - liftCoordinate other v i
  have ha := liftA e he i
  have hb := liftB e he i
  have hc : diff (forwardVertex (bondAnchor e).1 (bondAnchor e).2) = diff (bondAnchor e).2 := by
    unfold diff
    omega
  have ends := anchoredBond_ends hL (bondAnchor e).1 (bondAnchor e).2
  rw [show bondOfAnchor hL (bondAnchor e).1 (bondAnchor e).2 = e from bondOfAnchor_bondAnchor hL e] at ends
  change diff ((graph L).src e) = _ ∧ diff ((graph L).dst e) = _
  rcases ends with ⟨hl,hr⟩ | ⟨hl,hr⟩
  · rw [hl,hr]
    exact ⟨rfl,hc⟩
  · rw [hl,hr]
    exact ⟨hc,rfl⟩

theorem consistentLift_difference_of_reach (hL : 5 ≤ L) {A : Finset (Bond L)}
    {sheets other : Vertex L → Axis → ℤ}
    (liftA : ConsistentBondLift A sheets) (liftB : ConsistentBondLift A other)
    {r v : Vertex L} (reach : Reach (graph L) A r v) (i : Axis) :
    liftCoordinate sheets v i - liftCoordinate other v i =
      liftCoordinate sheets r i - liftCoordinate other r i := by
  let diff := fun x => liftCoordinate sheets x i - liftCoordinate other x i
  change diff v = diff r
  induction reach with
  | refl => rfl
  | @tail x y pref step ih =>
    obtain ⟨e,he,hEnds⟩ := step
    obtain ⟨hs,hd⟩ := consistentLift_anchor_difference hL liftA liftB e he i
    have hEq : diff ((graph L).src e) = diff ((graph L).dst e) := hs.trans hd.symm
    rcases hEnds with ⟨hl,hr⟩ | ⟨hl,hr⟩
    · rw [hl,hr] at hEq
      exact hEq.symm.trans ih
    · rw [hl,hr] at hEq
      exact hEq.trans ih

theorem consistentLift_difference_of_anchor_root (hL : 5 ≤ L) {A : Finset (Bond L)}
    {sheets other : Vertex L → Axis → ℤ}
    (liftA : ConsistentBondLift A sheets) (liftB : ConsistentBondLift A other)
    (r : Vertex L) (reach : ∀ e ∈ A, Reach (graph L) A r ((graph L).src e))
    (e : Bond L) (he : e ∈ A) (i : Axis) :
    liftCoordinate sheets (bondAnchor e).2 i - liftCoordinate other (bondAnchor e).2 i =
      liftCoordinate sheets r i - liftCoordinate other r i := by
  have ha := (consistentLift_anchor_difference hL liftA liftB e he i).1
  exact ha.symm.trans (consistentLift_difference_of_reach hL liftA liftB (reach e he) i)

def integerLiftRootShift {sheets : Vertex L → Axis → ℤ} (chart : IntegerLiftChart sheets P)
    (r : Vertex L) (i : Axis) : ℕ :=
  L * (sheets r i + chart.shift).toNat

theorem integerLiftRootShift_value (hL : 5 ≤ L)
    {sheets : Vertex L → Axis → ℤ} (chart : IntegerLiftChart sheets P)
    (r : Vertex L) (i : Axis) :
    (integerLiftRootShift chart r i : ℤ) = (L : ℤ)*(sheets r i + chart.shift) := by
  have hn : 0 ≤ sheets r i + chart.shift := by
    by_contra neg
    have hlt : sheets r i + chart.shift ≤ -1 := by omega
    have hprod := mul_le_mul_of_nonneg_left hlt (by positivity : (0 : ℤ) ≤ L)
    have hres : ((r i).val : ℤ) < L := by exact_mod_cast (r i).isLt
    have hnon := chart.nonneg r i
    unfold liftCoordinate at hnon
    rw [mul_add] at hprod
    nlinarith
  unfold integerLiftRootShift
  rw [Nat.cast_mul,Int.toNat_of_nonneg hn]

theorem integerLiftRootShift_cast {sheets : Vertex L → Axis → ℤ}
    (chart : IntegerLiftChart sheets P) (r : Vertex L) (i : Axis) :
    (integerLiftRootShift chart r i : Fin L) = 0 := by
  unfold integerLiftRootShift
  apply Fin.ext
  rw [Fin.val_natCast,Nat.mul_mod_right]
  rfl

variable [NeZero P] [NeZero Q]

/-- Every local primitive of either lifted copy gives the same projected
class, for any two lifting choices on a rooted occupied support. -/
theorem integerLiftPrimitives_class_eq_of_root (hL : 5 ≤ L) (hP : 5 ≤ P) (hQ : 5 ≤ Q)
    (p : L ∣ P) (q : L ∣ Q)
    {A : Finset (Bond L)} {sheets other : Vertex L → Axis → ℤ}
    (chart : IntegerLiftChart sheets P) (chart' : IntegerLiftChart other Q)
    (liftA : ConsistentBondLift A sheets) (liftB : ConsistentBondLift A other)
    (r : Vertex L) (reach : ∀ e ∈ A, Reach (graph L) A r ((graph L).src e))
    (F : TwoChain P) (H : TwoChain Q)
    (inF : F.val ∈ localChains (integerLiftBox hP) 2)
    (inH : H.val ∈ localChains (integerLiftBox hQ) 2)
    (dF : d 4 F.val = integerLiftedChain chart A)
    (dH : d 4 H.val = integerLiftedChain chart' A) :
    sectorClass (reduceTwoChain (L := L) F) = sectorClass (reduceTwoChain H) := by
  apply projected_box_fillings_eq_of_bond_offsets hL p q _ _ F H inF inH A
    (integerLiftVertex chart) (integerLiftVertex chart') dF dH
    (integerLiftRootShift chart' r) (integerLiftRootShift chart r)
  · intro i
    rw [integerLiftRootShift_cast]
    rfl
  · intro i
    rw [integerLiftRootShift_cast]
    rfl
  · intro e he i
    change integerLiftRootShift chart' r i + (integerLiftVertex chart (bondAnchor e).2 i-0).val =
      integerLiftRootShift chart r i + (integerLiftVertex chart' (bondAnchor e).2 i-0).val
    rw [sub_zero,sub_zero]
    apply Int.ofNat_inj.mp
    push_cast
    rw [integerLiftRootShift_value hL,integerLiftRootShift_value hL,
      integerLiftVertex_value,integerLiftVertex_value]
    have h := consistentLift_difference_of_anchor_root hL liftA liftB r reach e he i
    simp only [liftCoordinate] at h ⊢
    linarith

theorem integerLiftFilling_class_eq_of_root (hL : 5 ≤ L) (hP : 5 ≤ P) (hQ : 5 ≤ Q)
    (p : L ∣ P) (q : L ∣ Q)
    {A : Finset (Bond L)} {sheets other : Vertex L → Axis → ℤ}
    (chart : IntegerLiftChart sheets P) (chart' : IntegerLiftChart other Q)
    (liftA : ConsistentBondLift A sheets) (liftB : ConsistentBondLift A other)
    (r : Vertex L) (reach : ∀ e ∈ A, Reach (graph L) A r ((graph L).src e))
    (evenA : even (graph L) (edgeBits A)) :
    sectorClass (reduceTwoChain (L := L) (integerLiftFilling hL hP chart liftA evenA)) =
      sectorClass (reduceTwoChain (integerLiftFilling hL hQ chart' liftB evenA)) := by
  obtain ⟨hf,df⟩ := integerLiftFilling_spec hL hP chart liftA evenA
  obtain ⟨hh,dh⟩ := integerLiftFilling_spec hL hQ chart' liftB evenA
  exact integerLiftPrimitives_class_eq_of_root hL hP hQ p q chart chart' liftA liftB r reach
    _ _ hf hh df dh

end
end PaperA.Relay
-/
-- P1 END PaperA.RelayIntegerFillingClass

-- P1 SOURCE PaperA.RelayTubeWholeMark block
/-
module

public import PaperA.RelayPairCatalogueProduct
public import PaperA.RelayDeletionAssociation

/-! The unconditioned probability of a specified even component is
controlled by its contribution to the zero-class winding weight. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Cubical PaperA.FiniteBadEvents
open PaperA.Relay.Current PaperA.Relay.Marked PaperA.Relay.Exchange

section Finite
variable {V E : Type*} [Fintype V] [Fintype E]

theorem nullPartition_zero_windingMap (G : Graph V E) (x : E → ℝ) :
    nullPartition G x (0 : Bits E →ₗ[Bit] Bits (Fin 4)) = sourceSum G x 0 := by
  unfold nullPartition
  simp only [nullPoint,LinearMap.zero_apply,ite_true,sum_sourcePoint]

theorem even_whole_component_mass (G : Graph V E) (x : E → ℝ) {A : Finset E}
    (even : (incident G).mulVecLin (edgeBits A) = 0) (whole : Whole G A A) :
    eventMass (nullSubgraphLaw G x (0 : Bits E →ₗ[Bit] Bits (Fin 4))) (fun X => Whole G X A) =
      sourceWeight x A * sourceSum G (cavityActivity (cavity G A) x) 0 / sourceSum G x 0 := by
  let W : Bits E →ₗ[Bit] Bits (Fin 4) := 0
  let marks : Finset (Finset E) := {A}
  have mark : markUnion marks = A := by
    ext e
    simp [marks,mem_markUnion]
  have pred (X : Finset E) : HasMarks G marks X ↔ Whole G X A := by
    simp [HasMarks,marks]
  have null : NullSubgraph G W (markUnion marks) := by
    rw [mark]
    exact ⟨even,rfl⟩
  have m := marked_raw_mass_factor G W marks null
    ((pred _).mpr (mark.symm ▸ whole)) x (fun _ => True)
  have val : eventMass (nullPoint G x W) (HasMarks G marks) =
      sourceWeight x (markUnion marks) *
        nullPartition G (cavityActivity (cavity G (markUnion marks)) x) W := by
    simpa only [eventMass,and_true,ite_true,nullPartition] using m
  have shape : HasMarks G marks = (fun X => Whole G X A) := funext fun X => propext (pred X)
  change eventMass (fun X => nullPoint G x W X / nullPartition G x W) (fun X => Whole G X A) = _
  rw [eventMass_div,← shape,val,mark]
  simp only [W,nullPartition_zero_windingMap]

theorem even_whole_mass_le_winding_summand (G : Graph V E) (x : E → ℝ)
    (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1) (W : Bits E →ₗ[Bit] Bits (Fin 4)) {A : Finset E}
    (even : (incident G).mulVecLin (edgeBits A) = 0) (whole : Whole G A A) :
    eventMass (nullSubgraphLaw G x (0 : Bits E →ₗ[Bit] Bits (Fin 4))) (fun X => Whole G X A) ≤
      16 * oneMarkSummand G x W A := by
  rw [even_whole_component_mass G x even whole]
  let y := cavityActivity (cavity G A) x
  have hy := cavityActivity_unit G hx A
  have hn := nullPartition_lower G y hy W
  have hd := nullPartition_le_sourceSum G (fun e => (hx e).1) W
  have hz := nullPartition_pos G (fun e => (hx e).1) W
  have nonneg : 0 ≤ sourceWeight x A := Finset.prod_nonneg fun e _ => (hx e).1
  have hy₀ : 0 ≤ sourceSum G y 0 := (sourceSum_zero_pos G y (fun e => (hy e).1)).le
  calc
    _ ≤ sourceWeight x A * sourceSum G y 0 / nullPartition G x W :=
      div_le_div_of_nonneg_left (mul_nonneg nonneg hy₀) hz hd
    _ ≤ sourceWeight x A * (16 * nullPartition G y W) / nullPartition G x W :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [hn]) nonneg) hz.le
    _ = _ := by unfold oneMarkSummand y; ring

end Finite

variable {L : ℕ} [NeZero L]

def tubeHasWinding (i : Axis) (r : ℕ) (a : Vertex L) (X : Finset (Bond L)) : Prop :=
  ∃ A ∈ windingCatalogue (tube i r a) (Pi.single i 1), Whole (graph L) X A

theorem even_tube_winding_mass_le (x : ℝ) (hx : 0 ≤ x) (hx₁ : x ≤ 1)
    (i : Axis) (r : ℕ) (a : Vertex L) :
    eventMass (nullSubgraphLaw (graph L) (fun _ => x) (0 : Bits (Bond L) →ₗ[Bit] Bits (Fin 4)))
        (tubeHasWinding i r a) ≤ 16 * windingWeight x (tube i r a) (Pi.single i 1) := by
  let μ := nullSubgraphLaw (graph L) (fun _ : Bond L => x) (0 : Bits (Bond L) →ₗ[Bit] Bits (Fin 4))
  let marks := windingCatalogue (tube i r a) (Pi.single i 1)
  have hμ : ∀ X, 0 ≤ μ X := nullSubgraphLaw_nonneg _ _ (fun _ => hx) _
  calc
    _ ≤ ∑ A ∈ marks, eventMass μ (fun X => Whole (graph L) X A) :=
      eventMass_le_sum hμ marks (tubeHasWinding i r a) _ (fun _ h => h)
    _ ≤ ∑ A ∈ marks, 16 * oneMarkSummand (graph L) (fun _ => x) h A := by
      apply Finset.sum_le_sum
      intro A mem
      have fields := mem_windingCatalogue.mp mem
      exact even_whole_mass_le_winding_summand (graph L) _ (fun _ => ⟨hx,hx₁⟩) h fields.2.2.1 fields.1
    _ = _ := by unfold windingWeight; rw [Finset.mul_sum]

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayTubeWholeMark
