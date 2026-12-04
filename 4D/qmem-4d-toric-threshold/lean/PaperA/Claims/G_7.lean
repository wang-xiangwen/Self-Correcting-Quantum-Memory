module

public import PaperA.LocalAgreement

/-!
# G.7 · Local agreement criterion

Paper label: ae:lem:agree.

Checked Lean declarations:
- `PaperA.LocalAgreement.localAgreementCriterion`
- `PaperA.LocalAgreement.agrees_congr`

The following Lean source blocks belong to this result. The build restores each
block to its original module so that shared imports and private declarations
retain their original scope.
-/

-- P1 SOURCE PaperA.LocalAgreement block
/-
module

public import PaperA.NativeCheckAlgebra
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.SymmDiff

/-! Lemma G.7, `ae:lem:agree`. The local criterion for the physical
syndrome-difference pair chain with homogeneous heat-bath rates. -/

@[expose] public section
namespace PaperA.LocalAgreement
noncomputable section

open scoped Classical symmDiff
open PaperA.Cubical PaperA.Cubical.Grid PaperA.ThermalFrame
open PaperA.ThermalDynamics PaperA.NativeCheckAlgebra

variable {L : ℕ} [NeZero L]

theorem card_symmDiff_add_inter {α : Type*} [DecidableEq α] (s t : Finset α) :
    (s ∆ t).card + 2 * (s ∩ t).card = s.card + t.card := by
  have h : Disjoint (s \ t) (t \ s) := by
    simp only [Finset.disjoint_left, Finset.mem_sdiff]
    tauto
  have hs := Finset.card_sdiff_add_card_inter s t
  have ht := Finset.card_sdiff_add_card_inter t s
  rw [Finset.inter_comm t s] at ht
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint h]
  omega

theorem support_add_symmDiff {α : Type*} (u v : Chain α) :
    (u + v).support = u.support ∆ v.support := by
  ext e
  simp only [Finset.mem_symmDiff, Finsupp.mem_support_iff, Finsupp.add_apply]
  rcases eq_or_ne (u e) 0 with hu | hu <;>
    rcases eq_or_ne (v e) 0 with hv | hv
  · simp [hu, hv]
  · simp [hu, hv]
  · simp [hu, hv]
  · rw [PaperA.NativeChecks.zmod_two_eq_one_of_ne_zero _ hu,
        PaperA.NativeChecks.zmod_two_eq_one_of_ne_zero _ hv]
    decide

/-- The violated checks of the two sectors, kept disjoint. -/
def syndromeChecks (s : Syndrome (L := L)) : Finset (Check (L := L)) :=
  s.val.1.support.disjSum s.val.2.support

/-- The physical checks anticommuting with the coupling label. -/
def couplingChecks (hL : 5 ≤ L) (a : SingleFaceLabel L) : Finset (Check (L := L)) :=
  Finset.univ.filter fun c => nativeCheckCouplingFlip hL a c = true

/-- The sum of two fillable syndromes, denoted by ⊕ in the manuscript. -/
def addSyndromes (s δ : Syndrome (L := L)) : Syndrome (L := L) := by
  refine ⟨s.val + δ.val, ?_⟩
  have addSector {u v : EC L} (hu : FillableSector u) (hv : FillableSector v) :
      FillableSector (u + v) := by
    obtain ⟨p, hp, hpbd⟩ := hu
    obtain ⟨q, hq, hqbd⟩ := hv
    refine ⟨p + q, ?_, by rw [map_add, hpbd, hqbd]⟩
    intro f hf
    rcases Finset.mem_union.mp (Finsupp.support_add hf) with h | h
    · exact hp _ h
    · exact hq _ h
  exact ⟨addSector s.property.1 δ.property.1, addSector s.property.2 δ.property.2⟩

theorem syndromeChecks_add (s δ : Syndrome (L := L)) :
    syndromeChecks (addSyndromes s δ) = syndromeChecks s ∆ syndromeChecks δ := by
  ext c
  cases c <;> simp [syndromeChecks, addSyndromes, support_add_symmDiff, Finset.mem_symmDiff]

private theorem couplingChecks_eq_delta (hL : 5 ≤ L) (a : SingleFaceLabel L) :
    couplingChecks hL a =
      (singleFaceSyndromeDelta hL a).1.support.disjSum
        (singleFaceSyndromeDelta hL a).2.support := by
  ext c
  cases c <;> simp [couplingChecks, nativeCheckCouplingFlip_eq_singleFaceDeltaBit,
    singleFaceDeltaBit, decide_coeff_one_iff_mem_support]

theorem syndromeChecks_update (hL : 5 ≤ L) (a : SingleFaceLabel L)
    (s : Syndrome (L := L)) :
    syndromeChecks (updateSyndrome hL a s) = syndromeChecks s ∆ couplingChecks hL a := by
  rw [couplingChecks_eq_delta]
  ext c
  cases c <;> simp [syndromeChecks, updateSyndrome, support_add_symmDiff, Finset.mem_symmDiff]

private theorem boundaryFace_card (p : Face (Fin L)) (hp : legalFace p) :
    (boundaryFace p).support.card = 4 := by
  let a : Edge (Fin L) := ⟨p.second, slice p.shape p.first (p.shape p.first).1⟩
  let b : Edge (Fin L) := ⟨p.second, slice p.shape p.first (p.shape p.first).2⟩
  let c : Edge (Fin L) := ⟨p.first, slice p.shape p.second (p.shape p.second).1⟩
  let d : Edge (Fin L) := ⟨p.first, slice p.shape p.second (p.shape p.second).2⟩
  have hab : a ≠ b := by
    intro h
    have hv := congrArg (fun e : Edge (Fin L) => (e.shape p.first).1) h
    exact ((hp p.first).2.1 (Or.inl rfl)).1 (by simpa [a, b, slice] using hv)
  have hcd : c ≠ d := by
    intro h
    have hv := congrArg (fun e : Edge (Fin L) => (e.shape p.second).1) h
    exact ((hp p.second).2.1 (Or.inr rfl)).1 (by simpa [c, d, slice] using hv)
  have hdis : Disjoint ({a, b} : Finset (Edge (Fin L))) {c, d} := by
    apply Finset.disjoint_left.mpr
    intro e he hf
    have hi : e.axis = p.second := by
      rcases Finset.mem_insert.mp he with rfl | h
      · rfl
      · rw [Finset.mem_singleton.mp h]
    have hj : e.axis = p.first := by
      rcases Finset.mem_insert.mp hf with rfl | h
      · rfl
      · rw [Finset.mem_singleton.mp h]
    exact p.ordered.ne (hj.symm.trans hi)
  change ((atom a + atom b) + (atom c + atom d)).support.card = 4
  simp only [support_add_symmDiff, atom, Finsupp.support_single _ one_ne_zero]
  have pair {e f : Edge (Fin L)} (hne : e ≠ f) :
      ({e} : Finset (Edge (Fin L))) ∆ {f} = {e, f} := by
    rw [Finset.symmDiff_eq_union (by simpa using hne)]
    simp
  rw [pair hab, pair hcd, Finset.symmDiff_eq_union hdis, Finset.card_union_of_disjoint hdis]
  simp [Finset.card_pair hab, Finset.card_pair hcd]

theorem couplingChecks_card (hL : 5 ≤ L) (a : SingleFaceLabel L) :
    (couplingChecks hL a).card = 4 := by
  rw [couplingChecks_eq_delta, Finset.card_disjSum]
  cases hk : a.kind with
  | z => simpa [singleFaceSyndromeDelta, hk] using boundaryFace_card a.face a.legal
  | x =>
      let f := (dualToPhysicalFace hL).symm ⟨a.face, a.legal⟩
      simpa [singleFaceSyndromeDelta, hk, f] using boundaryFace_card f.val f.property

/-- The manuscript's j_a(s). -/
def localCount (hL : 5 ≤ L) (a : SingleFaceLabel L) (s : Syndrome (L := L)) : ℕ :=
  (syndromeChecks s ∩ couplingChecks hL a).card

theorem homogeneousEnergy (w : ℝ) (s : Syndrome (L := L)) :
    syndromeEnergy (fun _ => w) (fun _ => w) s = (syndromeChecks s).card * w := by
  simp [syndromeEnergy, syndromeChecks, nsmul_eq_mul, add_mul]

theorem bohrDrop_eq_localCount (hL : 5 ≤ L) (a : SingleFaceLabel L)
    (w : ℝ) (s : Syndrome (L := L)) :
    bohrDrop hL (fun _ => w) (fun _ => w) a s = w * (2 * (localCount hL a s : ℝ) - 4) := by
  have hc := card_symmDiff_add_inter (syndromeChecks s) (couplingChecks hL a)
  rw [← syndromeChecks_update hL a s, couplingChecks_card hL a, ← localCount] at hc
  have hcR : ((syndromeChecks (updateSyndrome hL a s)).card : ℝ) +
      2 * (localCount hL a s : ℝ) = (syndromeChecks s).card + 4 := by
    exact_mod_cast hc
  rw [bohrDrop, homogeneousEnergy, homogeneousEnergy]
  linear_combination -w * hcR

/-- The homogeneous heat-bath rates c_j in the physical time scale γ. -/
def heatBathRate (w γ : ℝ) (j : ℕ) : ℝ := γ / (1 + Real.exp (w * (4 - 2 * (j : ℝ))))

/-- k_w as defined in Appendix G. -/
def kw (w γ : ℝ) : ℝ := (heatBathRate w γ 0 + heatBathRate w γ 1) / (2 * γ)

theorem nativeHeatBath_eq_localRate (hL : 5 ≤ L) (a : SingleFaceLabel L)
    (w γ : ℝ) (s : Syndrome (L := L)) :
    γ / (1 + Real.exp (-bohrDrop hL (fun _ => w) (fun _ => w) a s)) =
      heatBathRate w γ (localCount hL a s) := by
  rw [bohrDrop_eq_localCount, heatBathRate]
  congr 3
  ring

private theorem heatBath_strictMono (w γ : ℝ) (hw : 0 < w) (hγ : 0 < γ) :
    StrictMono (heatBathRate w γ) := by
  intro i j hij
  have hR : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
  unfold heatBathRate
  apply div_lt_div_of_pos_left hγ (by positivity)
  have h := Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left
    (show 4 - 2 * (j : ℝ) < 4 - 2 * (i : ℝ) by linarith) hw)
  linarith

theorem heatBath_mean_ge_kw (w γ : ℝ) (hw : 0 < w) (hγ : 0 < γ)
    {i j : ℕ} (hne : i ≠ j) :
    kw w γ * γ ≤ (heatBathRate w γ i + heatBathRate w γ j) / 2 := by
  have hm := (heatBath_strictMono w γ hw hγ).monotone
  have hkw : kw w γ * γ = (heatBathRate w γ 0 + heatBathRate w γ 1) / 2 := by
    unfold kw
    field_simp [ne_of_gt hγ]
  rw [hkw]
  rcases lt_or_gt_of_ne hne with h | h
  · have h0 := hm (Nat.zero_le i)
    have h1 := hm (show 1 ≤ j by omega)
    linarith
  · have h0 := hm (Nat.zero_le j)
    have h1 := hm (show 1 ≤ i by omega)
    linarith

/-- Membership in the actual agreement set Agr_δ(s). -/
def agrees (hL : 5 ≤ L) (w : ℝ) (a : SingleFaceLabel L)
    (s δ : Syndrome (L := L)) : Prop :=
  bohrDrop hL (fun _ => w) (fun _ => w) a s =
    bohrDrop hL (fun _ => w) (fun _ => w) a (addSyndromes s δ)

private theorem agrees_iff_count (hL : 5 ≤ L) (w : ℝ) (hw : 0 < w)
    (a : SingleFaceLabel L) (s δ : Syndrome (L := L)) :
    agrees hL w a s δ ↔ localCount hL a s = localCount hL a (addSyndromes s δ) := by
  unfold agrees
  rw [bohrDrop_eq_localCount, bohrDrop_eq_localCount]
  constructor
  · intro h
    have hz := mul_left_cancel₀ (ne_of_gt hw) h
    have hn : (localCount hL a s : ℝ) = (localCount hL a (addSyndromes s δ) : ℝ) := by
      linarith
    exact_mod_cast hn
  · intro h
    rw [h]

private theorem agrees_iff_overlap (hL : 5 ≤ L) (w : ℝ) (hw : 0 < w)
    (a : SingleFaceLabel L) (s δ : Syndrome (L := L)) :
    agrees hL w a s δ ↔
      (syndromeChecks δ ∩ couplingChecks hL a).card =
        2 * ((syndromeChecks s ∩ syndromeChecks δ) ∩ couplingChecks hL a).card := by
  rw [agrees_iff_count hL w hw, localCount, localCount, syndromeChecks_add]
  rw [inf_symmDiff_distrib_right]
  have h := card_symmDiff_add_inter (syndromeChecks s ∩ couplingChecks hL a)
    (syndromeChecks δ ∩ couplingChecks hL a)
  have hs : (syndromeChecks s ∩ couplingChecks hL a) ∩
      (syndromeChecks δ ∩ couplingChecks hL a) =
        (syndromeChecks s ∩ syndromeChecks δ) ∩ couplingChecks hL a := by
    ext c
    simp only [Finset.mem_inter]
    tauto
  rw [hs] at h
  omega

/-- Agreement is determined by the two restrictions to the coupling checks. -/
theorem agrees_congr (hL : 5 ≤ L) (w : ℝ) (hw : 0 < w) (a : SingleFaceLabel L)
    (s δ s' δ' : Syndrome (L := L))
    (hs : syndromeChecks s ∩ couplingChecks hL a = syndromeChecks s' ∩ couplingChecks hL a)
    (hδ : syndromeChecks δ ∩ couplingChecks hL a = syndromeChecks δ' ∩ couplingChecks hL a) :
    agrees hL w a s δ ↔ agrees hL w a s' δ' := by
  rw [agrees_iff_overlap hL w hw, agrees_iff_overlap hL w hw]
  have eqn (u v D : Finset (Check (L := L))) :
      (u ∩ v) ∩ D = (u ∩ D) ∩ (v ∩ D) := by
    ext c
    simp only [Finset.mem_inter]
    tauto
  rw [eqn (syndromeChecks s) (syndromeChecks δ) (couplingChecks hL a),
    eqn (syndromeChecks s') (syndromeChecks δ') (couplingChecks hL a), hs, hδ]

/-- P1 Lemma G.7, `ae:lem:agree`, all three parts for the native code. -/
theorem localAgreementCriterion (hL : 5 ≤ L) (w γ : ℝ) (hw : 0 < w) (hγ : 0 < γ)
    (a : SingleFaceLabel L) (s δ : Syndrome (L := L)) :
    (agrees hL w a s δ ↔
      (syndromeChecks δ ∩ couplingChecks hL a).card =
        2 * ((syndromeChecks s ∩ syndromeChecks δ) ∩ couplingChecks hL a).card) ∧
    (Odd (syndromeChecks δ ∩ couplingChecks hL a).card → ¬ agrees hL w a s δ) ∧
    (¬ agrees hL w a s δ →
      kw w γ * γ ≤ (heatBathRate w γ (localCount hL a s) +
        heatBathRate w γ (localCount hL a (addSyndromes s δ))) / 2) ∧
    (∀ (s' : Syndrome (L := L)) (χ : Check (L := L)),
      χ ∈ syndromeChecks δ ∩ couplingChecks hL a → agrees hL w a s δ →
      syndromeChecks s' ∩ couplingChecks hL a =
        (syndromeChecks s ∩ couplingChecks hL a) ∆ {χ} → ¬ agrees hL w a s' δ) := by
  have ha := agrees_iff_overlap hL w hw a s δ
  refine ⟨ha, ?_, ?_, ?_⟩
  · rintro ⟨k, hk⟩ hagree
    have he := ha.mp hagree
    omega
  · intro hdis
    have hn := fun he => hdis ((agrees_iff_count hL w hw a s δ).mpr he)
    exact heatBath_mean_ge_kw w γ hw hγ hn
  · intro s' χ hχ hagree hflip hagree'
    have ho := ha.mp hagree
    have hn := (agrees_iff_overlap hL w hw a s' δ).mp hagree'
    let D := couplingChecks hL a
    have eqn (u : Syndrome (L := L)) :
        ((syndromeChecks u ∩ syndromeChecks δ) ∩ D) =
          (syndromeChecks u ∩ D) ∩ syndromeChecks δ := by
      ext c
      simp only [Finset.mem_inter]
      tauto
    change ((syndromeChecks δ ∩ D).card = _) at ho hn
    rw [eqn] at ho hn
    have hχδ : χ ∈ syndromeChecks δ := (Finset.mem_inter.mp hχ).1
    have hh := congrArg (fun F : Finset (Check (L := L)) => F ∩ syndromeChecks δ) hflip
    change (syndromeChecks s' ∩ D) ∩ syndromeChecks δ =
      (((syndromeChecks s ∩ D) ∆ {χ}) ⊓ syndromeChecks δ) at hh
    rw [inf_symmDiff_distrib_right] at hh
    have hz : ({χ} : Finset (Check (L := L))) ∩ syndromeChecks δ = {χ} :=
      Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hχδ)
    rw [hz] at hh
    have hc := card_symmDiff_add_inter ((syndromeChecks s ∩ D) ∩ syndromeChecks δ) {χ}
    rw [← hh, Finset.card_singleton] at hc
    omega

end
end PaperA.LocalAgreement
-/
-- P1 END PaperA.LocalAgreement

-- P1 SOURCE PaperA.NativeCheckAlgebra block
/-
module
public import PaperA.NativeIncidence
public import PaperA.NativePauliProducts
public import PaperA.ThermalDynamics

/-!
# R8: Hermitian stabilizer checks and the physical syndrome-flip rule

This module derives check self-adjointness and involutivity from the native
single-face Pauli matrices, and identifies the anticommutation bit of a
physical X_f/Z_f coupling with the corresponding coefficient in
`singleFaceSyndromeDelta`.

The listed-check map includes the identity factors on malformed edge labels.
-/

@[expose] public section

namespace PaperA.NativeCheckAlgebra

noncomputable section

open scoped BigOperators Classical
open PaperA.Cubical
open PaperA.Cubical.Grid
open PaperA.NativePauli
open PaperA.NativeChecks
open PaperA.NativeIncidence
open PaperA.NativePauliProducts
open PaperA.ThermalDynamics
open PaperA.ThermalFrame

variable {L : ℕ} [NeZero L]

/-- A single factor commutes with a finite product whenever it commutes
with every factor in that product. -/
theorem matrix_factor_commutes_finset_product
    {α : Type*} [DecidableEq α]
    (S : Finset α)
    (U : α → Matrix (PhysicalConfig (L := L)) (PhysicalConfig (L := L)) ℂ)
    (a : α)
    (hcomm : ∀ b ∈ S, U a * U b = U b * U a) :
    U a * (S.toList.map U).prod = (S.toList.map U).prod * U a := by
  apply (Commute.list_prod_right _ _ ?_).eq
  intro V hV
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hV
  exact hcomm b (Finset.mem_toList.mp hb)

/-- A finite product of pairwise commuting self-adjoint matrices is
self-adjoint. The commutation hypothesis is essential because adjoints
reverse the product order. -/
theorem finsetProduct_selfAdjoint_of_pairwise_commute
    {α : Type*} [DecidableEq α]
    (S : Finset α)
    (U : α → Matrix (PhysicalConfig (L := L)) (PhysicalConfig (L := L)) ℂ)
    (hself : ∀ a ∈ S, Matrix.conjTranspose (U a) = U a)
    (hcomm : ∀ a ∈ S, ∀ b ∈ S, U a * U b = U b * U a) :
    Matrix.conjTranspose (S.toList.map U).prod = (S.toList.map U).prod := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
      have hselfS : ∀ b ∈ S, Matrix.conjTranspose (U b) = U b := by
        intro b hb
        exact hself b (Finset.mem_insert_of_mem hb)
      have hcommS : ∀ b ∈ S, ∀ c ∈ S, U b * U c = U c * U b := by
        intro b hb c hc
        exact hcomm b (Finset.mem_insert_of_mem hb) c (Finset.mem_insert_of_mem hc)
      have hmove : U a * (S.toList.map U).prod = (S.toList.map U).prod * U a :=
        matrix_factor_commutes_finset_product S U a
          (fun b hb => hcomm a (Finset.mem_insert_self a S) b
            (Finset.mem_insert_of_mem hb))
      rw [finsetListProduct_insert U a S ha hcomm, Matrix.conjTranspose_mul,
        ih hselfS hcommS, hself a (Finset.mem_insert_self a S)]
      exact hmove.symm

/-- The X product on any finite physical-face set is self-adjoint. -/
theorem xProduct_selfAdjoint (A : Finset (PhysicalFace (L := L))) :
    Matrix.conjTranspose (xProduct A) = xProduct A := by
  unfold xProduct
  apply finsetProduct_selfAdjoint_of_pairwise_commute
  · intro f hf
    exact pauliX_selfAdjoint f
  · intro f hf g hg
    exact pauliX_commute f g

/-- The Z product on any finite physical-face set is self-adjoint. -/
theorem zProduct_selfAdjoint (A : Finset (PhysicalFace (L := L))) :
    Matrix.conjTranspose (zProduct A) = zProduct A := by
  unfold zProduct
  apply finsetProduct_selfAdjoint_of_pairwise_commute
  · intro f hf
    exact pauliZ_selfAdjoint f
  · intro f hf g hg
    exact pauliZ_commute f g

/-- Every finite X product squares to the identity. -/
theorem xProduct_mul_self (A : Finset (PhysicalFace (L := L))) :
    xProduct A * xProduct A = 1 := by
  have hunit : Matrix.conjTranspose (xProduct A) * xProduct A = 1 := by
    unfold xProduct
    apply finsetProduct_unitary
    intro f hf
    simp [pauliX_selfAdjoint, pauliX_mul_self]
  rw [xProduct_selfAdjoint] at hunit
  exact hunit

/-- Every finite Z product squares to the identity. -/
theorem zProduct_mul_self (A : Finset (PhysicalFace (L := L))) :
    zProduct A * zProduct A = 1 := by
  have hunit : Matrix.conjTranspose (zProduct A) * zProduct A = 1 := by
    unfold zProduct
    apply finsetProduct_unitary
    intro f hf
    simp [pauliZ_selfAdjoint, pauliZ_mul_self]
  rw [zProduct_selfAdjoint] at hunit
  exact hunit

/-- The primal-edge X check is self-adjoint. -/
theorem primalEdgeXCheck_selfAdjoint (e : Edge (Fin L)) :
    Matrix.conjTranspose (primalEdgeXCheck e) = primalEdgeXCheck e := by
  simpa [primalEdgeXCheck, xProduct] using
    xProduct_selfAdjoint (primalEdgeXSupport e)

/-- The shifted-dual Z check is self-adjoint. -/
theorem dualEdgeZCheck_selfAdjoint (e : Edge (Fin L)) :
    Matrix.conjTranspose (dualEdgeZCheck e) = dualEdgeZCheck e := by
  simpa [dualEdgeZCheck, zProduct] using
    zProduct_selfAdjoint (dualEdgeZSupport e)

/-- The primal-edge X check is an involution. -/
theorem primalEdgeXCheck_mul_self (e : Edge (Fin L)) :
    primalEdgeXCheck e * primalEdgeXCheck e = 1 := by
  simpa [primalEdgeXCheck, xProduct] using
    xProduct_mul_self (primalEdgeXSupport e)

/-- The shifted-dual Z check is an involution. -/
theorem dualEdgeZCheck_mul_self (e : Edge (Fin L)) :
    dualEdgeZCheck e * dualEdgeZCheck e = 1 := by
  simpa [dualEdgeZCheck, zProduct] using
    zProduct_mul_self (dualEdgeZSupport e)

/-- Every listed native stabilizer check is self-adjoint. -/
theorem nativeStabilizerCheck_selfAdjoint (hL : 5 ≤ L)
    (c : Check (L := L)) :
    Matrix.conjTranspose (nativeStabilizerCheck hL c) = nativeStabilizerCheck hL c := by
  cases c with
  | inl e =>
    by_cases he : legalEdge e <;> simp [nativeStabilizerCheck, he, primalEdgeXCheck_selfAdjoint]
  | inr e =>
    by_cases he : legalEdge e <;> simp [nativeStabilizerCheck, he, dualEdgeZCheck_selfAdjoint]

/-- Every listed native stabilizer check squares to the identity. -/
theorem nativeStabilizerCheck_mul_self (hL : 5 ≤ L)
    (c : Check (L := L)) :
    nativeStabilizerCheck hL c * nativeStabilizerCheck hL c = 1 := by
  cases c with
  | inl e =>
    by_cases he : legalEdge e <;> simp [nativeStabilizerCheck, he, primalEdgeXCheck_mul_self]
  | inr e =>
    by_cases he : legalEdge e <;> simp [nativeStabilizerCheck, he, dualEdgeZCheck_mul_self]

/-- Legal listed-check labels are the edge records for which the paper's
physical incidence maps are defined. -/
def LegalCheck : Check (L := L) → Prop
  | .inl e => legalEdge e
  | .inr e => legalEdge e

/-- Pairwise commutation of all legal listed checks, repackaged with one
legality predicate instead of four separate branch hypotheses. -/
theorem nativeStabilizerCheck_pairwise_commute_of_legal
    (hL : 5 ≤ L) (c d : Check (L := L))
    (_hc : LegalCheck c) (_hd : LegalCheck d) :
    nativeStabilizerCheck hL c * nativeStabilizerCheck hL d =
      nativeStabilizerCheck hL d * nativeStabilizerCheck hL c :=
  nativeStabilizerCheck_pairwise_commute hL c d

/-- In `ZMod 2`, a coefficient is one exactly when its cell is in the
Finsupp support. -/
theorem decide_coeff_one_iff_mem_support
    {A : Type*} (c : Chain A) (a : A) :
    decide (c a = 1) = decide (a ∈ c.support) := by
  classical
  by_cases h : a ∈ c.support
  · have hne : c a ≠ 0 := Finsupp.mem_support_iff.mp h
    have hone : c a = 1 := zmod_two_eq_one_of_ne_zero (c a) hne
    simp [h, hone]
  · have hzero : c a = 0 := by
      by_contra hn
      exact h (Finsupp.mem_support_iff.mpr hn)
    simp [h, hzero]

/-- Boolean readout of the syndrome increment at one listed check. -/
def singleFaceDeltaBit (hL : 5 ≤ L) (a : SingleFaceLabel L) :
    Check (L := L) → Bool
  | .inl e => decide ((singleFaceSyndromeDelta hL a).1 e = 1)
  | .inr e => decide ((singleFaceSyndromeDelta hL a).2 e = 1)

/-- Adding a `ZMod 2` coefficient toggles its violated-check bit by Boolean
exclusive-or. -/
theorem zmod2_decide_add_eq_one (x y : ZMod 2)
    [Decidable (x + y = 1)] [Decidable (x = 1)] [Decidable (y = 1)] :
    decide (x + y = 1) = Bool.xor (decide (x = 1)) (decide (y = 1)) := by
  rcases eq_or_ne x 0 with hx | hx
  · simp [hx]
  · have hx' := zmod_two_eq_one_of_ne_zero x hx
    rcases eq_or_ne y 0 with hy | hy
    · simp [hx', hy]
    · have hy' := zmod_two_eq_one_of_ne_zero y hy
      have hsum : (1 : ZMod 2) + 1 = 0 := by decide
      simp [hx', hy', hsum]

/-- The actual syndrome bit after a physical single-face update is the old
bit XOR the corresponding coefficient of `singleFaceSyndromeDelta`. -/
theorem syndromeBit_update_xor (hL : 5 ≤ L)
    (a : SingleFaceLabel L) (s : Syndrome (L := L))
    (c : Check (L := L)) :
    syndromeBit (updateSyndrome hL a s) c =
      Bool.xor (syndromeBit s c) (singleFaceDeltaBit hL a c) := by
  cases c with
  | inl e =>
      change decide ((s.val.1 + (singleFaceSyndromeDelta hL a).1) e = 1) =
        Bool.xor (decide (s.val.1 e = 1))
          (decide ((singleFaceSyndromeDelta hL a).1 e = 1))
      simp only [Finsupp.add_apply]
      apply zmod2_decide_add_eq_one
  | inr e =>
      change decide ((s.val.2 + (singleFaceSyndromeDelta hL a).2) e = 1) =
        Bool.xor (decide (s.val.2 e = 1))
          (decide ((singleFaceSyndromeDelta hL a).2 e = 1))
      simp only [Finsupp.add_apply]
      apply zmod2_decide_add_eq_one

/-- The anticommutation bit of a native physical coupling with a native
listed check.  It is defined by actual check-support membership. -/
def nativeCheckCouplingFlip (_hL : 5 ≤ L) (a : SingleFaceLabel L) :
    Check (L := L) → Bool
  | .inl e =>
      match a.kind with
      | .x => false
      | .z => if legalEdge e then
          decide ((⟨a.face, a.legal⟩ : PhysicalFace (L := L)) ∈ primalEdgeXSupport e)
        else false
  | .inr e =>
      match a.kind with
      | .x => if legalEdge e then
          decide ((⟨a.face, a.legal⟩ : PhysicalFace (L := L)) ∈ dualEdgeZSupport e)
        else false
      | .z => false

/-- The support membership sign is exactly the syndrome coefficient
prescribed by the model's `singleFaceSyndromeDelta`. -/
theorem nativeCheckCouplingFlip_eq_singleFaceDeltaBit
    (hL : 5 ≤ L) (a : SingleFaceLabel L) (c : Check (L := L)) :
    nativeCheckCouplingFlip hL a c = singleFaceDeltaBit hL a c := by
  cases c with
  | inl e =>
      cases hk : a.kind with
      | x => simp [nativeCheckCouplingFlip, singleFaceDeltaBit, singleFaceSyndromeDelta, hk]
      | z =>
          by_cases he : legalEdge e
          · simp [nativeCheckCouplingFlip, singleFaceDeltaBit, singleFaceSyndromeDelta, hk, he,
              decide_coeff_one_iff_mem_support, primalEdgeXSupport]
          · have hnot : e ∉ (boundaryFace a.face).support :=
              fun hm => he (boundary_legal a.legal e hm)
            simp [nativeCheckCouplingFlip, singleFaceDeltaBit, singleFaceSyndromeDelta, hk, he,
              decide_coeff_one_iff_mem_support, hnot]
  | inr e =>
      cases hk : a.kind with
      | x =>
          let p : PhysicalFace (L := L) := ⟨a.face, a.legal⟩
          let q := (dualToPhysicalFace hL).symm p
          by_cases he : legalEdge e
          · simp only [nativeCheckCouplingFlip, singleFaceDeltaBit, singleFaceSyndromeDelta,
              hk, ite_true, he, decide_coeff_one_iff_mem_support]
            exact decide_eq_decide.mpr (mem_dualEdgeZSupport_iff hL e he p)
          · have hnot : e ∉ (boundaryFace q.val).support :=
              fun hm => he (boundary_legal q.property e hm)
            have hz : (boundaryFace q.val) e = 0 := Finsupp.notMem_support_iff.mp hnot
            simp [nativeCheckCouplingFlip, singleFaceDeltaBit, singleFaceSyndromeDelta,
              hk, he, show (boundaryFace ((dualToPhysicalFace hL).symm ⟨a.face, a.legal⟩).val) e = 0 from hz]
      | z => simp [nativeCheckCouplingFlip, singleFaceDeltaBit, singleFaceSyndromeDelta, hk]

/-- The violated-check bit toggles exactly when the corresponding native
check anticommutes with the physical single-face Pauli. -/
theorem syndromeBit_update_xor_nativeCheckCouplingFlip
    (hL : 5 ≤ L) (a : SingleFaceLabel L) (s : Syndrome (L := L))
    (c : Check (L := L)) :
    syndromeBit (updateSyndrome hL a s) c =
      Bool.xor (syndromeBit s c) (nativeCheckCouplingFlip hL a c) := by
  rw [syndromeBit_update_xor, nativeCheckCouplingFlip_eq_singleFaceDeltaBit hL a c]

/-- Reverse the direction of a scalar commutation relation when the scalar
is an involution. -/
theorem reverse_scalar_commutation
    (X Y : Matrix (PhysicalConfig (L := L)) (PhysicalConfig (L := L)) ℂ)
    (χ : ℂ) (hχ : χ * χ = 1)
    (h : X * Y = χ • (Y * X)) :
    Y * X = χ • (X * Y) := by
  calc
    Y * X = (χ * χ) • (Y * X) := by rw [hχ]; simp
    _ = χ • (χ • (Y * X)) := by simp [smul_smul]
    _ = χ • (X * Y) := by rw [← h]

/-- A native coupling Pauli commutes with a listed check up to the sign
specified by the actual physical syndrome increment.  The equation is
written with the check on the left; the X-on-dual/Z-on-primal cases use the
reverse of the same finite-product commutator. -/
theorem nativeCheck_coupling_commutation
    (hL : 5 ≤ L) (a : SingleFaceLabel L) (c : Check (L := L)) :
    nativeStabilizerCheck hL c * nativeCouplingPauli a =
      pauliSign (nativeCheckCouplingFlip hL a c) •
        (nativeCouplingPauli a * nativeStabilizerCheck hL c) := by
  cases c with
  | inl e =>
      by_cases he : legalEdge e
      · cases hk : a.kind with
        | x =>
          have h := pauliX_mul_xProduct_commute
            (⟨a.face, a.legal⟩ : PhysicalFace (L := L)) (primalEdgeXSupport e)
          simpa [nativeStabilizerCheck, he, nativeCouplingPauli, hk, primalEdgeXCheck,
            xProduct, nativeCheckCouplingFlip, pauliSign] using h.symm
        | z =>
          let p : PhysicalFace (L := L) := ⟨a.face, a.legal⟩
          have h := xProduct_mul_zProduct (primalEdgeXSupport e) {p}
          rw [pauliCommutationSign_singleton_right, zProduct_singleton] at h
          simpa [nativeStabilizerCheck, he, nativeCouplingPauli, hk, primalEdgeXCheck,
            xProduct, nativeCheckCouplingFlip, p] using h
      · cases hk : a.kind <;>
          simp [nativeStabilizerCheck, nativeCheckCouplingFlip, he, hk, pauliSign]
  | inr e =>
      by_cases he : legalEdge e
      · cases hk : a.kind with
        | x =>
          let p : PhysicalFace (L := L) := ⟨a.face, a.legal⟩
          have h := xProduct_mul_zProduct {p} (dualEdgeZSupport e)
          rw [pauliCommutationSign_singleton_left, xProduct_singleton] at h
          have hrev := reverse_scalar_commutation _ _ _ (pauliSign_sq _) h
          simpa [nativeStabilizerCheck, he, nativeCouplingPauli, hk, dualEdgeZCheck,
            zProduct, nativeCheckCouplingFlip, p] using hrev
        | z =>
          have h := pauliZ_mul_zProduct_commute
            (⟨a.face, a.legal⟩ : PhysicalFace (L := L)) (dualEdgeZSupport e)
          simpa [nativeStabilizerCheck, he, nativeCouplingPauli, hk, dualEdgeZCheck,
            zProduct, nativeCheckCouplingFlip, pauliSign] using h.symm
      · cases hk : a.kind <;>
          simp [nativeStabilizerCheck, nativeCheckCouplingFlip, he, hk, pauliSign]

/-- A physical single-face Pauli is a Hermitian involution. -/
theorem nativeCouplingPauli_mul_self (a : SingleFaceLabel L) :
    nativeCouplingPauli a * nativeCouplingPauli a = 1 := by
  have h := nativeCouplingPauli_unitary a
  rw [nativeCouplingPauli_selfAdjoint] at h
  exact h

/-- Conjugating a native stabilizer check by the physical coupling changes
its sign exactly when the corresponding syndrome bit is toggled. -/
theorem nativeCoupling_conjugates_check
    (hL : 5 ≤ L) (a : SingleFaceLabel L) (c : Check (L := L)) :
    nativeCouplingPauli a * nativeStabilizerCheck hL c * nativeCouplingPauli a =
      pauliSign (nativeCheckCouplingFlip hL a c) • nativeStabilizerCheck hL c := by
  have hcomm := nativeCheck_coupling_commutation hL a c
  calc
    nativeCouplingPauli a * nativeStabilizerCheck hL c * nativeCouplingPauli a =
        nativeCouplingPauli a *
          (nativeStabilizerCheck hL c * nativeCouplingPauli a) := by
            rw [Matrix.mul_assoc]
    _ = nativeCouplingPauli a *
          (pauliSign (nativeCheckCouplingFlip hL a c) •
            (nativeCouplingPauli a * nativeStabilizerCheck hL c)) := by
            rw [hcomm]
    _ = pauliSign (nativeCheckCouplingFlip hL a c) •
          (nativeCouplingPauli a *
            (nativeCouplingPauli a * nativeStabilizerCheck hL c)) := by
            rw [Matrix.mul_smul]
    _ = pauliSign (nativeCheckCouplingFlip hL a c) •
          ((nativeCouplingPauli a * nativeCouplingPauli a) *
            nativeStabilizerCheck hL c) := by
            congr 1
            rw [Matrix.mul_assoc]
    _ = pauliSign (nativeCheckCouplingFlip hL a c) •
          nativeStabilizerCheck hL c := by
            rw [nativeCouplingPauli_mul_self]
            simp

/-- The listed-check product for an actual fillable syndrome. -/
def nativeSyndromeProjector (hL : 5 ≤ L) (s : Syndrome (L := L)) :
    Matrix (PhysicalConfig (L := L)) (PhysicalConfig (L := L)) ℂ :=
  stabilizerProjector (nativeStabilizerCheck hL) syndromeBit s

private theorem pauliSign_xor (b d : Bool) :
    pauliSign (Bool.xor b d) = pauliSign b * pauliSign d := by
  cases b <;> cases d <;> simp [pauliSign]

private theorem stabilizerFactor_as_pauliSign {H : Type*} [DecidableEq H]
    (G : Matrix H H ℂ) (b : Bool) :
    stabilizerFactor G b = (1 / 2 : ℂ) • (1 + pauliSign b • G) := rfl

private theorem nativeFactor_mul_coupling (hL : 5 ≤ L) (a : SingleFaceLabel L)
    (s : Syndrome (L := L)) (c : Check (L := L)) :
    stabilizerFactor (nativeStabilizerCheck hL c) (syndromeBit s c) * nativeCouplingPauli a =
      nativeCouplingPauli a *
        stabilizerFactor (nativeStabilizerCheck hL c) (syndromeBit (updateSyndrome hL a s) c) := by
  simp only [stabilizerFactor_as_pauliSign, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
  rw [nativeCheck_coupling_commutation, smul_smul, ← pauliSign_xor,
    ← syndromeBit_update_xor_nativeCheckCouplingFlip hL a s c]

/-- A single-face Pauli transports the entire listed-check projector to
the syndrome given by the native single-face update. -/
theorem nativeSyndromeProjector_mul_coupling (hL : 5 ≤ L) (a : SingleFaceLabel L)
    (s : Syndrome (L := L)) :
    nativeSyndromeProjector hL s * nativeCouplingPauli a =
      nativeCouplingPauli a * nativeSyndromeProjector hL (updateSyndrome hL a s) := by
  let F := fun t c => stabilizerFactor (nativeStabilizerCheck hL c) (syndromeBit t c)
  let U := nativeCouplingPauli a
  have h (xs : List (Check (L := L))) :
      (xs.map (F s)).prod * U = U * (xs.map (F (updateSyndrome hL a s))).prod := by
    induction xs with
    | nil => simp
    | cons c cs ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [Matrix.mul_assoc, ih, ← Matrix.mul_assoc, nativeFactor_mul_coupling hL a s c,
        Matrix.mul_assoc]
  exact h (Finset.univ : Finset (Check (L := L))).toList

/-- Conjugation by a physical face Pauli gives the projector of the updated
syndrome. -/
theorem nativeCoupling_conjugates_syndromeProjector (hL : 5 ≤ L) (a : SingleFaceLabel L)
    (s : Syndrome (L := L)) :
    nativeCouplingPauli a * nativeSyndromeProjector hL s * nativeCouplingPauli a =
      nativeSyndromeProjector hL (updateSyndrome hL a s) := by
  rw [Matrix.mul_assoc, nativeSyndromeProjector_mul_coupling, ← Matrix.mul_assoc,
    nativeCouplingPauli_mul_self, Matrix.one_mul]

/-- A finite physical Pauli word carries the syndrome through its ordered
list of single-face updates. -/
theorem nativeSyndromeProjector_mul_couplingWord (hL : 5 ≤ L) (xs : List (SingleFaceLabel L))
    (s : Syndrome (L := L)) :
    nativeSyndromeProjector hL s * (xs.map nativeCouplingPauli).prod =
      (xs.map nativeCouplingPauli).prod *
        nativeSyndromeProjector hL (xs.foldl (fun t a => updateSyndrome hL a t) s) := by
  induction xs generalizing s with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.prod_cons, List.foldl_cons]
    rw [← Matrix.mul_assoc, nativeSyndromeProjector_mul_coupling, Matrix.mul_assoc,
      ih, ← Matrix.mul_assoc]

private theorem zmod2_eq_of_one_iff (x y : ZMod 2) (h : x = 1 ↔ y = 1) : x = y := by
  by_cases hx : x = 0
  · by_cases hy : y = 0
    · exact hx.trans hy.symm
    · have hx' := h.mpr (zmod_two_eq_one_of_ne_zero y hy)
      simp [hx] at hx'
  · have hx' := zmod_two_eq_one_of_ne_zero x hx
    exact hx'.trans (h.mp hx').symm

/-- The violated-check bits uniquely determine a legal syndrome. -/
theorem syndromeBit_injective : Function.Injective (syndromeBit (L := L)) := by
  intro s t h
  apply Subtype.ext
  apply Prod.ext
  · apply Finsupp.ext
    intro e
    exact zmod2_eq_of_one_iff _ _ (decide_eq_decide.mp (congrFun h (Sum.inl e)))
  · apply Finsupp.ext
    intro e
    exact zmod2_eq_of_one_iff _ _ (decide_eq_decide.mp (congrFun h (Sum.inr e)))

/-- Spectral factors of native commuting checks commute for any choice of bits. -/
theorem nativeFactors_commute (hL : 5 ≤ L) (c d : Check (L := L)) (b b' : Bool) :
    Commute (stabilizerFactor (nativeStabilizerCheck hL c) b)
      (stabilizerFactor (nativeStabilizerCheck hL d) b') := by
  have h : Commute (nativeStabilizerCheck hL c) (nativeStabilizerCheck hL d) :=
    nativeStabilizerCheck_pairwise_commute hL c d
  have hleft : Commute (stabilizerFactor (nativeStabilizerCheck hL c) b)
      (nativeStabilizerCheck hL d) := by
    unfold stabilizerFactor
    exact (Commute.add_left (Commute.one_left _) (h.smul_left _)).smul_left _
  unfold stabilizerFactor
  exact (Commute.add_right (Commute.one_right _) (hleft.smul_right _)).smul_right _

private theorem stabilizerFactor_mul_opposite {H : Type*} [Fintype H] [DecidableEq H]
    (G : Matrix H H ℂ) (hG : G * G = 1) {b b' : Bool} (hne : b ≠ b') :
    stabilizerFactor G b * stabilizerFactor G b' = 0 := by
  cases b <;> cases b' <;> try contradiction
  all_goals
    simp only [stabilizerFactor, Bool.false_eq_true, ite_false, ite_true,
      one_smul, neg_one_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.one_mul, Matrix.mul_one, hG]
  · simp [add_comm G 1]
  · rw [← smul_add, show (1 : Matrix H H ℂ) + -G + (G + -1) = 0 by abel,
      smul_zero, smul_zero]

/-- Any listed check factor can be placed first in the syndrome projector. -/
theorem nativeSyndromeProjector_split (hL : 5 ≤ L)
    (s : Syndrome (L := L)) (c : Check (L := L)) :
    nativeSyndromeProjector hL s =
      stabilizerFactor (nativeStabilizerCheck hL c) (syndromeBit s c) *
        ((Finset.univ.erase c).toList.map
          (fun d => stabilizerFactor (nativeStabilizerCheck hL d) (syndromeBit s d))).prod := by
  have h := finsetListProduct_insert
    (fun d => stabilizerFactor (nativeStabilizerCheck hL d) (syndromeBit s d))
    c (Finset.univ.erase c) (Finset.notMem_erase _ _)
    (fun d _ e _ => nativeFactors_commute hL d e _ _)
  rw [Finset.insert_erase (Finset.mem_univ c)] at h
  exact h

/-- Distinct legal syndromes have mutually orthogonal physical projectors. -/
theorem nativeSyndromeProjector_orthogonal (hL : 5 ≤ L) (s t : Syndrome (L := L))
    (hne : s ≠ t) : nativeSyndromeProjector hL s * nativeSyndromeProjector hL t = 0 := by
  obtain ⟨c, hc⟩ : ∃ c, syndromeBit s c ≠ syndromeBit t c := by
    by_contra! h
    exact hne (syndromeBit_injective (funext h))
  rw [nativeSyndromeProjector_split hL s c, nativeSyndromeProjector_split hL t c]
  let F := fun u d => stabilizerFactor (nativeStabilizerCheck hL d) (syndromeBit u d)
  let R := fun u => ((Finset.univ.erase c).toList.map (F u)).prod
  change (F s c * R s) * (F t c * R t) = 0
  have hcomm : Commute (R s) (F t c) := by
    apply Commute.list_prod_left
    intro G hG
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hG
    exact nativeFactors_commute hL d c _ _
  have hzero : F s c * F t c = 0 :=
    stabilizerFactor_mul_opposite _ (nativeStabilizerCheck_mul_self hL c) hc
  rw [hcomm.mul_mul_mul_comm, hzero, Matrix.zero_mul]

private theorem stabilizerFactor_add_not {H : Type*} [DecidableEq H]
    (G : Matrix H H ℂ) (b : Bool) :
    stabilizerFactor G b + stabilizerFactor G (!b) = 1 := by
  have h : stabilizerFactor G false + stabilizerFactor G true = 1 := by
    simp only [stabilizerFactor, Bool.false_eq_true, ite_false, ite_true,
      one_smul, neg_one_smul]
    rw [← smul_add, show (1 : Matrix H H ℂ) + G + (1 + -G) = 1 + 1 by abel,
      smul_add, ← add_smul, show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num, one_smul]
  cases b
  · exact h
  · exact (add_comm _ _).trans h

private theorem stabilizerFactor_mul_self {H : Type*} [Fintype H] [DecidableEq H]
    (G : Matrix H H ℂ) (hG : G * G = 1) (b : Bool) :
    stabilizerFactor G b * stabilizerFactor G b = stabilizerFactor G b := by
  have hne : b ≠ !b := by cases b <;> decide
  calc
    stabilizerFactor G b * stabilizerFactor G b =
        stabilizerFactor G b * (stabilizerFactor G b + stabilizerFactor G (!b)) := by
      rw [Matrix.mul_add, stabilizerFactor_mul_opposite G hG hne, add_zero]
    _ = stabilizerFactor G b := by rw [stabilizerFactor_add_not, Matrix.mul_one]

/-- Each native syndrome product is idempotent. -/
theorem nativeSyndromeProjector_mul_self (hL : 5 ≤ L) (s : Syndrome (L := L)) :
    nativeSyndromeProjector hL s * nativeSyndromeProjector hL s = nativeSyndromeProjector hL s := by
  let F := fun c => stabilizerFactor (nativeStabilizerCheck hL c) (syndromeBit s c)
  have h (xs : List (Check (L := L))) : (xs.map F).prod * (xs.map F).prod = (xs.map F).prod := by
    induction xs with
    | nil => simp
    | cons c cs ih =>
      have hc : Commute (cs.map F).prod (F c) := by
        apply Commute.list_prod_left
        intro G hG
        obtain ⟨d, _, rfl⟩ := List.mem_map.mp hG
        exact nativeFactors_commute hL d c _ _
      have hc' : F c * F c = F c :=
        stabilizerFactor_mul_self _ (nativeStabilizerCheck_mul_self hL c) _
      simp only [List.map_cons, List.prod_cons]
      rw [hc.mul_mul_mul_comm, hc', ih]
  exact h (Finset.univ : Finset (Check (L := L))).toList

/-- The native syndrome projectors are self-adjoint. -/
theorem nativeSyndromeProjector_selfAdjoint (hL : 5 ≤ L) (s : Syndrome (L := L)) :
    (nativeSyndromeProjector hL s).conjTranspose = nativeSyndromeProjector hL s := by
  unfold nativeSyndromeProjector stabilizerProjector
  apply finsetProduct_selfAdjoint_of_pairwise_commute
  · intro c _
    cases syndromeBit s c <;>
      simp [stabilizerFactor, Matrix.conjTranspose_smul, nativeStabilizerCheck_selfAdjoint]
  · intro c _ d _
    exact (nativeFactors_commute hL c d _ _).eq

end
end PaperA.NativeCheckAlgebra
-/
-- P1 END PaperA.NativeCheckAlgebra

-- P1 SOURCE PaperA.NativeChecks block
/-
module
public import PaperA.NativePauli
public import PaperA.ProjectionSafety
public import PaperA.DualSafety

/-!
# R5: native stabilizer-check incidence layer

A dual edge determines a primal three-cell by the shifted cubical duality.
The decoded physical three-boundary is the Z-check support. A primal edge X-check is the set
of physical faces whose boundary contains that edge.
The key theorem below connects the physical cube boundary to the word-level
chain differential and proves its edge incidence parity is zero.

The incidence parity is the input to the matrix commutation proof.
-/

@[expose] public section

namespace PaperA.NativeChecks

noncomputable section

open scoped BigOperators Classical
open PaperA.Cubical
open PaperA.Cubical.Grid
open PaperA.NativePauli
open PaperA.ThermalFrame

variable {L : ℕ} [NeZero L]

/-- The primal three-cell of a dual edge, using the shifted dual-to-physical
map of Appendix A. -/
def dualEdgeCubeWord (e : Edge (Fin L)) : Word L 4 :=
  tileMap dualTile (edgeKey e)

/-- The physical face chain on the boundary of the three-cell dual to `e`. -/
def dualEdgeCubeBoundary (e : Edge (Fin L)) : FC L :=
  physicalBoundary₃ (atom (dualEdgeCubeWord e))

/-- A legal edge word has degree one. -/
theorem edgeKey_degree_one (hL : 5 ≤ L) (e : Edge (Fin L))
    (he : legalEdge e) : degree (edgeKey e) = 1 := by
  have hs := word_shape hL {e.axis} e.shape (by
    simpa [legal, legalEdge] using he)
  rw [degree_dirs, edgeKey, hs.1]
  simp

/-- The primal cell dual to an edge is a genuine three-cell, including at
the periodic seam. -/
theorem dualEdgeCubeWord_degree (hL : 5 ≤ L) (e : Edge (Fin L))
    (he : legalEdge e) : degree (dualEdgeCubeWord e) = 3 := by
  have h := dual_degree (edgeKey e)
  rw [edgeKey_degree_one hL e he] at h
  unfold dualEdgeCubeWord
  omega

/-- Pulling the physical cube back into the dual coordinates recovers its edge. -/
theorem undoChain_dualEdgeCubeWord (e : Edge (Fin L)) :
    undoChain 4 (atom (dualEdgeCubeWord e)) = atom (edgeKey e) := by
  simp [undoChain, dualEdgeCubeWord, undo_word]

/-- The physical three-boundary of every actual dual edge is a legal face
chain. -/
theorem dualEdgeCubeBoundary_valid (e : Edge (Fin L)) :
    ∀ p ∈ (dualEdgeCubeBoundary e).support, legalFace p := by
  exact physicalBoundary₃_valid (atom (dualEdgeCubeWord e))

theorem recode_dualEdgeCubeBoundary (hL : 5 ≤ L) (e : Edge (Fin L))
    (he : legalEdge e) :
    recode faceKey (dualEdgeCubeBoundary e) = d 4 (atom (dualEdgeCubeWord e)) := by
  have hw := dualEdgeCubeWord_degree hL e he
  apply face_roundtrip hL
  intro q hq
  have h := d_support_degree (dualEdgeCubeWord e) q hq
  omega

/-- Boundary of the physical three-cell dual to an edge is a two-cycle. -/
theorem dualEdgeCubeBoundary_cycle (hL : 5 ≤ L) (e : Edge (Fin L))
    (he : legalEdge e) : boundary₂ (dualEdgeCubeBoundary e) = 0 := by
  let c := dualEdgeCubeBoundary e
  have hvalid : ∀ p ∈ c.support, legalFace p := dualEdgeCubeBoundary_valid e
  have hmap : recode edgeKey (boundary₂ c) = 0 := by
    rw [← d_faces c hvalid, recode_dualEdgeCubeBoundary hL e he]
    exact LinearMap.congr_fun (d_squared (L := L) 4) _
  refine Finsupp.mapDomain_injOn {e | legalEdge e}
    (fun _ he _ hg h => key_injective hL he hg h)
    (boundary₂_valid_of_faces hvalid) ?_ ?_
  · simp
  · change Finsupp.mapDomain edgeKey (boundary₂ c) = 0 at hmap
    simpa using hmap

/-- The chain of physical cube faces, pulled back into the dual word complex,
is the coboundary of the original dual edge. -/
theorem dualEdgeCubeBoundary_dualized (hL : 5 ≤ L) (e : Edge (Fin L))
    (he : legalEdge e) :
    undoChain 4 (recode faceKey (dualEdgeCubeBoundary e)) =
      coboundary 4 (atom (edgeKey e)) := by
  rw [recode_dualEdgeCubeBoundary hL e he, undo_boundary, undoChain_dualEdgeCubeWord]

/-- Coefficient-level incidence reciprocity for a legal face. -/
theorem coboundary_edge_face_coefficient (e : Edge (Fin L))
    (p : Face (Fin L)) (hp : legalFace p) :
    (coboundary 4 (atom (edgeKey e))) (faceKey p) =
      (recode edgeKey (boundaryFace p)) (edgeKey e) := by
  rw [coboundary_coefficient, d_faceKey hp]

/-- The overlap parity of a primal edge `e` with the physical face chain `c`.
It is the number of faces of `c` whose four-edge boundary contains `e`,
computed in `F₂`. -/
def edgeFaceIncidenceParity (e : Edge (Fin L)) (c : FC L) : ZMod 2 :=
  ∑ p ∈ c.support,
    if e ∈ (boundaryFace p).support then 1 else 0

/-- In `ZMod 2`, every nonzero coefficient is one. -/
theorem zmod_two_eq_one_of_ne_zero (z : ZMod 2) (hz : z ≠ 0) : z = 1 := by
  apply (ZMod.val_eq_one (by decide) _).mp
  have hpos : z.val ≠ 0 := fun h => hz ((ZMod.val_eq_zero z).mp h)
  have hlt := ZMod.val_lt z
  omega

omit [NeZero L] in
/-- Evaluating the physical boundary map at one edge is precisely the
incidence parity of the faces in the chain. -/
theorem edgeFaceIncidenceParity_eq_boundaryCoefficient
    (e : Edge (Fin L)) (c : FC L) :
    edgeFaceIncidenceParity e c = (boundary₂ c) e := by
  unfold edgeFaceIncidenceParity
  have hcoeff : (boundary₂ c) e =
      ∑ p ∈ c.support, c p * (boundaryFace p) e := by
    rw [boundary₂, Finsupp.linearCombination_apply, Finsupp.sum_apply]
    simp only [Finsupp.sum, Finsupp.smul_apply, smul_eq_mul]
  rw [hcoeff]
  apply Finset.sum_congr rfl
  intro p hp
  have hcp : c p = 1 :=
    zmod_two_eq_one_of_ne_zero (c p) (Finsupp.mem_support_iff.mp hp)
  by_cases h : e ∈ (boundaryFace p).support
  · have hbp : (boundaryFace p) e = 1 :=
      zmod_two_eq_one_of_ne_zero _ (Finsupp.mem_support_iff.mp h)
    simp [h, hcp, hbp]
  · have hbp : (boundaryFace p) e = 0 := by
      by_contra hn
      exact h (Finsupp.mem_support_iff.mpr hn)
    simp [h, hcp, hbp]

/-- Every primal-edge/cube overlap is even.  This is the exact F₂ incidence
statement that later becomes commutation of the corresponding X- and
Z-check Pauli products. -/
theorem dualEdgeCube_overlap_even (hL : 5 ≤ L)
    (xEdge cubeDualEdge : Edge (Fin L))
    (hdual : legalEdge cubeDualEdge) :
    edgeFaceIncidenceParity xEdge (dualEdgeCubeBoundary cubeDualEdge) = 0 := by
  rw [edgeFaceIncidenceParity_eq_boundaryCoefficient]
  simp [dualEdgeCubeBoundary_cycle hL cubeDualEdge hdual]

/-- The X-check support at a primal edge: all legal physical faces whose
boundary contains that edge. -/
def primalEdgeXSupport (e : Edge (Fin L)) : Finset (PhysicalFace (L := L)) :=
  Finset.univ.filter fun p => e ∈ (boundaryFace p.1).support

/-- The Z-check support at a dual edge is the physical-face support of the
boundary of its shifted-dual primal three-cell.  The exact cardinality-six
proof is a separate finite incidence lemma. -/
def dualEdgeZSupport (e : Edge (Fin L)) : Finset (PhysicalFace (L := L)) :=
  Finset.univ.filter fun p => p.1 ∈ (dualEdgeCubeBoundary e).support

/-- A physical face is in the native Z-check precisely when its dual face
has the check's edge in its boundary. -/
theorem mem_dualEdgeZSupport_iff (hL : 5 ≤ L) (e : Edge (Fin L))
    (he : legalEdge e) (p : PhysicalFace (L := L)) :
    p ∈ dualEdgeZSupport e ↔
      e ∈ (boundaryFace ((PaperA.ThermalDynamics.dualToPhysicalFace hL).symm p).val).support := by
  let q := (PaperA.ThermalDynamics.dualToPhysicalFace hL).symm p
  have hface : dualFace hL q.val = p.val :=
    congrArg Subtype.val ((PaperA.ThermalDynamics.dualToPhysicalFace hL).apply_symm_apply p)
  have hkey : tileMap undoTile (faceKey p.val) = faceKey q.val := by
    rw [← hface, (dualFace_spec hL q.property).2, undo_word]
  have hundo : Function.Injective (tileMap (L := L) undoTile (n := 4)) := by
    intro a b hab
    simpa only [dual_undo_word] using congrArg (tileMap dualTile) hab
  have hcoeff := congrArg (fun c : Chain (Word L 4) => c (faceKey q.val))
    (dualEdgeCubeBoundary_dualized hL e he)
  change Finsupp.mapDomain (tileMap undoTile)
      (Finsupp.mapDomain faceKey (dualEdgeCubeBoundary e)) (faceKey q.val) =
    (coboundary 4 (atom (edgeKey e))) (faceKey q.val) at hcoeff
  have hcoeff' := (congrArg (fun k => Finsupp.mapDomain (tileMap undoTile)
      (Finsupp.mapDomain faceKey (dualEdgeCubeBoundary e)) k) hkey).trans hcoeff
  rw [Finsupp.mapDomain_apply_of_injective hundo,
    coboundary_edge_face_coefficient e q.val q.property] at hcoeff'
  change Finsupp.mapDomain faceKey (dualEdgeCubeBoundary e) (faceKey p.val) =
    Finsupp.mapDomain edgeKey (boundaryFace q.val) (edgeKey e) at hcoeff'
  rw [Finsupp.mapDomain_apply' {f | legalFace f} _ (dualEdgeCubeBoundary_valid e)
      (fun _ ha _ hb hab => faceKey_injective hL ha hb hab) p.property,
    Finsupp.mapDomain_apply' {a | legalEdge a} _ (fun _ ha => boundary_legal q.property _ ha)
      (fun _ ha _ hb hab => key_injective hL ha hb hab) he] at hcoeff'
  simp only [dualEdgeZSupport, Finset.mem_filter, Finset.mem_univ, true_and,
    Finsupp.mem_support_iff]
  rw [hcoeff']

/-- Native X-check matrix: product of X on every physical face containing the
specified primal edge. -/
def primalEdgeXCheck (e : Edge (Fin L)) :
    Matrix (PhysicalConfig (L := L)) (PhysicalConfig (L := L)) ℂ :=
  ((primalEdgeXSupport e).toList.map pauliX).prod

/-- Native Z-check matrix: product of Z on the physical boundary faces of
the primal cube dual to the specified dual edge. -/
def dualEdgeZCheck (e : Edge (Fin L)) :
    Matrix (PhysicalConfig (L := L)) (PhysicalConfig (L := L)) ℂ :=
  ((dualEdgeZSupport e).toList.map pauliZ).prod

/-- The native listed-check matrix for the model's `Check = X-edge ⊕ Z-dual-edge`
indexing. -/
def nativeStabilizerCheck (_hL : 5 ≤ L) : Check (L := L) →
    Matrix (PhysicalConfig (L := L)) (PhysicalConfig (L := L)) ℂ
  | .inl e => if legalEdge e then primalEdgeXCheck e else 1
  | .inr e => if legalEdge e then dualEdgeZCheck e else 1

/-- The Z-check support is legal by construction from the decoded physical
three-boundary. -/
theorem dualEdgeZSupport_legal (e : Edge (Fin L)) :
    ∀ p ∈ dualEdgeZSupport e, legalFace p.1 := by
  intro p hp
  exact p.2

/-- The chain-level incidence theorem needed for X/Z commutation.  The
remaining matrix step is to prove that the Pauli product commutator is the
sign `(-1)^(overlap cardinality)` and then use this even-parity identity. -/
theorem nativeCheck_incidence_parity (hL : 5 ≤ L)
    (xEdge cubeDualEdge : Edge (Fin L))
    (hdual : legalEdge cubeDualEdge) :
    edgeFaceIncidenceParity xEdge (dualEdgeCubeBoundary cubeDualEdge) = 0 :=
  dualEdgeCube_overlap_even hL xEdge cubeDualEdge hdual

end
end PaperA.NativeChecks
-/
-- P1 END PaperA.NativeChecks

-- P1 SOURCE PaperA.NativePauliProducts block
/-
module
public import PaperA.NativeIncidence
public import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-!
# R6: finite Pauli-product commutation

The single-face X/Z algebra is in `NativePauli`.  This module lifts it to
arbitrary finite face supports.  The only geometric input needed to make an
X-check commute with a Z-check is even cardinality of their support
intersection; R5 supplies the corresponding F₂ incidence parity.
-/

@[expose] public section

namespace PaperA.NativePauliProducts

noncomputable section

open scoped BigOperators Classical
open PaperA.Cubical
open PaperA.Cubical.Grid
open PaperA.NativePauli
open PaperA.NativeChecks
open PaperA.NativeIncidence
open PaperA.ThermalFrame

variable {L : ℕ} [NeZero L]

/-- Ordered finite product of X operators on a face set. -/
def xProduct (A : Finset (PhysicalFace (L := L))) :
    Matrix (PhysicalConfig (L := L)) (PhysicalConfig (L := L)) ℂ :=
  (A.toList.map pauliX).prod

/-- Ordered finite product of Z operators on a face set. -/
def zProduct (B : Finset (PhysicalFace (L := L))) :
    Matrix (PhysicalConfig (L := L)) (PhysicalConfig (L := L)) ℂ :=
  (B.toList.map pauliZ).prod

/-- Moving a fresh factor to the front preserves a product of commuting factors. -/
theorem finsetListProduct_insert {α M : Type*} [DecidableEq α] [Monoid M]
    (U : α → M) (a : α) (S : Finset α) (ha : a ∉ S)
    (hcomm : ∀ x ∈ insert a S, ∀ y ∈ insert a S, Commute (U x) (U y)) :
    (((insert a S).toList).map U).prod = U a * (S.toList.map U).prod := by
  have hpair : (((insert a S).toList).map U).Pairwise Commute := by
    apply List.pairwise_of_forall_mem_list
    intro x hx y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
    exact hcomm i (Finset.mem_toList.mp hi) j (Finset.mem_toList.mp hj)
  exact ((Finset.toList_insert ha).map U).prod_eq' hpair

@[simp] theorem xProduct_empty : xProduct (∅ : Finset (PhysicalFace (L := L))) = 1 := by
  simp [xProduct]

@[simp] theorem zProduct_empty : zProduct (∅ : Finset (PhysicalFace (L := L))) = 1 := by
  simp [zProduct]

theorem xProduct_insert (a : PhysicalFace (L := L))
    (S : Finset (PhysicalFace (L := L))) (ha : a ∉ S) :
    xProduct (insert a S) = pauliX a * xProduct S :=
  finsetListProduct_insert pauliX a S ha (fun x _ y _ => pauliX_commute x y)

theorem zProduct_insert (a : PhysicalFace (L := L))
    (S : Finset (PhysicalFace (L := L))) (ha : a ∉ S) :
    zProduct (insert a S) = pauliZ a * zProduct S :=
  finsetListProduct_insert pauliZ a S ha (fun x _ y _ => pauliZ_commute x y)

@[simp] theorem xProduct_singleton (a : PhysicalFace (L := L)) : xProduct {a} = pauliX a := by
  simp [xProduct]

@[simp] theorem zProduct_singleton (a : PhysicalFace (L := L)) : zProduct {a} = pauliZ a := by
  simp [zProduct]

/-- The commutation sign is one factor `-1` for each face in the support
intersection. -/
def pauliCommutationSign (A B : Finset (PhysicalFace (L := L))) : ℂ :=
  (-1 : ℂ) ^ (A.filter (fun f => f ∈ B)).card

theorem pauliCommutationSign_insert
    (a : PhysicalFace (L := L)) (A B : Finset (PhysicalFace (L := L)))
    (ha : a ∉ A) :
    pauliCommutationSign (insert a A) B =
      (if a ∈ B then (-1 : ℂ) else 1) * pauliCommutationSign A B := by
  classical
  by_cases hab : a ∈ B <;>
    simp [pauliCommutationSign, Finset.filter_insert, hab, ha, pow_succ]

theorem pauliCommutationSign_eq_one_of_even
    (A B : Finset (PhysicalFace (L := L)))
    (hEven : Even (A ∩ B).card) : pauliCommutationSign A B = 1 := by
  classical
  have hfilter : A.filter (fun f => f ∈ B) = A ∩ B := by
    ext f
    simp
  rw [pauliCommutationSign, hfilter]
  rcases hEven with ⟨k, hk⟩
  rw [hk, ← two_mul, pow_mul]
  simp

/-- Moving one X factor through a finite product of Z factors contributes
exactly one minus sign iff the face belongs to the Z support. -/
theorem pauliX_mul_zProduct
    (f : PhysicalFace (L := L)) (B : Finset (PhysicalFace (L := L))) :
    pauliX f * zProduct B =
      (if f ∈ B then (-1 : ℂ) else 1) • (zProduct B * pauliX f) := by
  classical
  induction B using Finset.induction_on with
  | empty => simp [zProduct]
  | @insert g B hg ih =>
      by_cases hfg : f = g
      · subst g
        have hnot : f ∉ B := by simpa using hg
        rw [zProduct_insert f B hg]
        calc
          pauliX f * (pauliZ f * zProduct B) =
              (pauliX f * pauliZ f) * zProduct B := by rw [Matrix.mul_assoc]
          _ = (-(pauliZ f * pauliX f)) * zProduct B := by
                rw [pauliX_pauliZ_anticommute]
          _ = -(pauliZ f * (pauliX f * zProduct B)) := by
                simp [Matrix.mul_assoc]
          _ = -(pauliZ f * (zProduct B * pauliX f)) := by
                rw [ih]
                simp [hnot]
          _ = -((pauliZ f * zProduct B) * pauliX f) := by
                rw [Matrix.mul_assoc]
          _ = (if f ∈ insert f B then (-1 : ℂ) else 1) •
                ((pauliZ f * zProduct B) * pauliX f) := by
                simp [hnot]
      · rw [zProduct_insert g B hg]
        calc
          pauliX f * (pauliZ g * zProduct B) =
              (pauliX f * pauliZ g) * zProduct B := by rw [Matrix.mul_assoc]
          _ = (pauliZ g * pauliX f) * zProduct B := by
                rw [pauliX_pauliZ_commute_of_ne f g hfg]
          _ = pauliZ g * (pauliX f * zProduct B) := by
                rw [Matrix.mul_assoc]
          _ = pauliZ g *
                ((if f ∈ B then (-1 : ℂ) else 1) • (zProduct B * pauliX f)) := by
                rw [ih]
          _ = (if f ∈ B then (-1 : ℂ) else 1) •
                (pauliZ g * (zProduct B * pauliX f)) := by
                rw [Matrix.mul_smul]
          _ = (if f ∈ B then (-1 : ℂ) else 1) •
                ((pauliZ g * zProduct B) * pauliX f) := by
                congr 1
                rw [Matrix.mul_assoc]
          _ = (if f ∈ insert g B then (-1 : ℂ) else 1) •
                ((pauliZ g * zProduct B) * pauliX f) := by
                simp [hfg]

theorem xProduct_mul_zProduct
    (A B : Finset (PhysicalFace (L := L))) :
    xProduct A * zProduct B =
      pauliCommutationSign A B • (zProduct B * xProduct A) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [xProduct, zProduct, pauliCommutationSign]
  | @insert a A ha ih =>
      rw [xProduct_insert a A ha]
      calc
        (pauliX a * xProduct A) * zProduct B =
            pauliX a * (xProduct A * zProduct B) := by rw [Matrix.mul_assoc]
        _ = pauliX a *
              (pauliCommutationSign A B • (zProduct B * xProduct A)) := by rw [ih]
        _ = pauliCommutationSign A B •
              (pauliX a * (zProduct B * xProduct A)) := by
              rw [Matrix.mul_smul]
        _ = pauliCommutationSign A B •
              ((pauliX a * zProduct B) * xProduct A) := by
              congr 1
              rw [Matrix.mul_assoc]
        _ = pauliCommutationSign A B •
              (((if a ∈ B then (-1 : ℂ) else 1) • (zProduct B * pauliX a)) *
                xProduct A) := by rw [pauliX_mul_zProduct]
        _ = ((if a ∈ B then (-1 : ℂ) else 1) * pauliCommutationSign A B) •
              ((zProduct B * pauliX a) * xProduct A) := by
              rw [Matrix.smul_mul, smul_smul, mul_comm (pauliCommutationSign A B)]
        _ = pauliCommutationSign (insert a A) B •
              (zProduct B * (pauliX a * xProduct A)) := by
              rw [pauliCommutationSign_insert a A B ha]
              congr 1
              rw [Matrix.mul_assoc]

/-- The finite X and Z products commute whenever their support intersection
has even cardinality. -/
theorem xProduct_commute_zProduct_of_even
    (A B : Finset (PhysicalFace (L := L)))
    (hEven : Even (A ∩ B).card) :
    xProduct A * zProduct B = zProduct B * xProduct A := by
  rw [xProduct_mul_zProduct, pauliCommutationSign_eq_one_of_even A B hEven]
  simp

/-- Native edge/cube check commutation, with the remaining geometric input
made explicit as even intersection cardinality. -/
theorem nativeXCheck_commutes_nativeZCheck_of_even
    (e d : Edge (Fin L))
    (hEven : Even ((primalEdgeXSupport e) ∩ (dualEdgeZSupport d)).card) :
    primalEdgeXCheck e * dualEdgeZCheck d =
      dualEdgeZCheck d * primalEdgeXCheck e := by
  simpa [primalEdgeXCheck, dualEdgeZCheck, xProduct, zProduct] using
    xProduct_commute_zProduct_of_even
      (primalEdgeXSupport e) (dualEdgeZSupport d) hEven


/-- X on one face commutes with every finite X product. -/
theorem pauliX_mul_xProduct_commute
    (f : PhysicalFace (L := L)) (A : Finset (PhysicalFace (L := L))) :
    pauliX f * xProduct A = xProduct A * pauliX f := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [xProduct]
  | @insert g A hg ih =>
      rw [xProduct_insert g A hg]
      calc
        pauliX f * (pauliX g * xProduct A) =
            (pauliX f * pauliX g) * xProduct A := by rw [Matrix.mul_assoc]
        _ = (pauliX g * pauliX f) * xProduct A := by rw [pauliX_commute]
        _ = pauliX g * (pauliX f * xProduct A) := by rw [Matrix.mul_assoc]
        _ = pauliX g * (xProduct A * pauliX f) := by rw [ih]
        _ = (pauliX g * xProduct A) * pauliX f := by rw [Matrix.mul_assoc]

/-- Z on one face commutes with every finite Z product. -/
theorem pauliZ_mul_zProduct_commute
    (f : PhysicalFace (L := L)) (A : Finset (PhysicalFace (L := L))) :
    pauliZ f * zProduct A = zProduct A * pauliZ f := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [zProduct]
  | @insert g A hg ih =>
      rw [zProduct_insert g A hg]
      calc
        pauliZ f * (pauliZ g * zProduct A) =
            (pauliZ f * pauliZ g) * zProduct A := by rw [Matrix.mul_assoc]
        _ = (pauliZ g * pauliZ f) * zProduct A := by rw [pauliZ_commute]
        _ = pauliZ g * (pauliZ f * zProduct A) := by rw [Matrix.mul_assoc]
        _ = pauliZ g * (zProduct A * pauliZ f) := by rw [ih]
        _ = (pauliZ g * zProduct A) * pauliZ f := by rw [Matrix.mul_assoc]

/-- Two finite X products commute, since all single-face X operators do. -/
theorem xProduct_commute_xProduct
    (A B : Finset (PhysicalFace (L := L))) :
    xProduct A * xProduct B = xProduct B * xProduct A := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [xProduct]
  | @insert a A ha ih =>
      rw [xProduct_insert a A ha]
      calc
        (pauliX a * xProduct A) * xProduct B =
            pauliX a * (xProduct A * xProduct B) := by rw [Matrix.mul_assoc]
        _ = pauliX a * (xProduct B * xProduct A) := by rw [ih]
        _ = (pauliX a * xProduct B) * xProduct A := by rw [Matrix.mul_assoc]
        _ = (xProduct B * pauliX a) * xProduct A := by
              rw [pauliX_mul_xProduct_commute]
        _ = xProduct B * (pauliX a * xProduct A) := by rw [Matrix.mul_assoc]

/-- Two finite Z products commute, since all single-face Z operators do. -/
theorem zProduct_commute_zProduct
    (A B : Finset (PhysicalFace (L := L))) :
    zProduct A * zProduct B = zProduct B * zProduct A := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [zProduct]
  | @insert a A ha ih =>
      rw [zProduct_insert a A ha]
      calc
        (pauliZ a * zProduct A) * zProduct B =
            pauliZ a * (zProduct A * zProduct B) := by rw [Matrix.mul_assoc]
        _ = pauliZ a * (zProduct B * zProduct A) := by rw [ih]
        _ = (pauliZ a * zProduct B) * zProduct A := by rw [Matrix.mul_assoc]
        _ = (zProduct B * pauliZ a) * zProduct A := by
              rw [pauliZ_mul_zProduct_commute]
        _ = zProduct B * (pauliZ a * zProduct A) := by rw [Matrix.mul_assoc]

/-- The actual X-edge and shifted-dual Z-edge checks commute: the even
intersection is now supplied by the physical incidence theorem, not as an
external hypothesis. -/
theorem nativeXCheck_commutes_nativeZCheck
    (hL : 5 ≤ L) (e d : Edge (Fin L)) (hd : legalEdge d) :
    primalEdgeXCheck e * dualEdgeZCheck d =
      dualEdgeZCheck d * primalEdgeXCheck e := by
  exact nativeXCheck_commutes_nativeZCheck_of_even e d
    (nativeCheck_support_intersection_even hL e d hd)

/-- All listed native checks commute. The total check map uses the identity
matrix on malformed edge records. -/
theorem nativeStabilizerCheck_pairwise_commute
    (hL : 5 ≤ L) (c d : Check (L := L)) :
    nativeStabilizerCheck hL c * nativeStabilizerCheck hL d =
      nativeStabilizerCheck hL d * nativeStabilizerCheck hL c := by
  rcases c with e | e <;> rcases d with f | f <;>
    by_cases he : legalEdge e <;> by_cases hf : legalEdge f <;>
    simp [nativeStabilizerCheck, he, hf]
  · exact xProduct_commute_xProduct (primalEdgeXSupport e) (primalEdgeXSupport f)
  · exact nativeXCheck_commutes_nativeZCheck hL e f hf
  · exact (nativeXCheck_commutes_nativeZCheck hL f e he).symm
  · exact zProduct_commute_zProduct (dualEdgeZSupport e) (dualEdgeZSupport f)

/-- The finite commutation sign against a singleton Z support. -/
theorem pauliCommutationSign_singleton_right
    (A : Finset (PhysicalFace (L := L))) (f : PhysicalFace (L := L)) :
    pauliCommutationSign A {f} = pauliSign (decide (f ∈ A)) := by
  have hs : A.filter (fun a => a ∈ ({f} : Finset (PhysicalFace (L := L)))) =
      if f ∈ A then {f} else ∅ := by
    ext a
    by_cases ha : a = f
    · subst a
      by_cases h : f ∈ A <;> simp [h]
    · by_cases h : f ∈ A <;> simp [h, ha]
  rw [pauliCommutationSign, hs]
  by_cases h : f ∈ A <;> simp [pauliSign, h]

/-- The finite commutation sign from a singleton X support. -/
theorem pauliCommutationSign_singleton_left
    (f : PhysicalFace (L := L)) (B : Finset (PhysicalFace (L := L))) :
    pauliCommutationSign {f} B = pauliSign (decide (f ∈ B)) := by
  by_cases h : f ∈ B <;> simp [pauliCommutationSign, Finset.filter_singleton, pauliSign, h]

end
end PaperA.NativePauliProducts
-/
-- P1 END PaperA.NativePauliProducts
