module

public import PaperA.NativeStrictHotFiberGap

/-!
# VI.4 · Logical-fiber constant for heat-bath rates

Paper label: ae:cor:fiber-gap.

Checked Lean declarations:
- `PaperA.NativeCellGap.native_strict_hot_heat_bath_fiber_gap`

The following Lean source blocks belong to this result. The build restores each
block to its original module so that shared imports and private declarations
retain their original scope.
-/

-- P1 SOURCE PaperA.FKAnnularHalvingProbability block
/-
module

public import PaperA.FKAnnularHalvingCut

/-! Conditional union bound for one eight-level step of Appendix I. -/

@[expose] public section
namespace PaperA.FK.AnnularHalving

noncomputable section
open scoped Classical BigOperators
open PaperA.FiniteBadEvents PaperA.Ising PaperA.Ising.FreeLatticeBox PaperA.FK.LocalArmDensity

private theorem cubeSeedClasses_card_le {T b r : ℕ} {base stage : Finset (BoxBond T)}
    (h : base ⊆ stage) : (cubeSeedClasses b r h).card ≤ (boundarySeeds T b base).card :=
  Finset.card_image_le.trans (Finset.card_le_card Finset.inter_subset_right)

set_option maxHeartbeats 2400000 in
/-- Fix the stage graph and select one band before exposing the new edges.
The history mass can be zero. The binomial count uses only original seeds,
since the chosen side never includes the temporary label. -/
theorem halvingFailure_mass_le {T b R m d : ℕ} {base stage : Finset (BoxBond T)}
    (h : base ⊆ stage) (hm : 0 < m) (hR : R ≤ T) (hb : b ≤ R) (dense : BaseDense T R m base)
    (radius : ℕ → ℕ) (nest : Antitone radius) (houter : radius 0 ≤ b)
    (width : ∀ k < 8, radius k - radius (k+1) = d)
    (fresh : BoxBond T → Prop) (hFresh : ∀ e, annulusBond T (radius 8) (radius 0) e → fresh e)
    (σ : ℝ) (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (history : Finset {e // ¬fresh e} → Prop) :
    letI : DecidableEq (BoxBond T) := Classical.decEq _
    let lift : {e // fresh e} ↪ BoxBond T := ⟨Subtype.val, Subtype.val_injective⟩
    let later (ω : Finset (BoxBond T)) := stage ∪ (restrictTo fresh ω).map lift
    let n := (boundarySeeds T b base).card
    eventMass (bernoulliMass σ) (fun ω : Finset (BoxBond T) =>
      (max 1 ((cubeSeedClasses b (radius 0) h).card / 2) <
        (cubeSeedClasses b (radius 8) (h.trans (show stage ⊆ later ω from
          Finset.subset_union_left))).card) ∧
      history (restrictTo (fun e => ¬fresh e) ω)) ≤
      (↑(n.choose 1 + n.choose 2 + n.choose 3) : ℝ) *
        Real.exp (-(((d/(10*m) : ℕ) : ℝ)) * σ ^ (16*m)) * eventMass (bernoulliMass σ) history := by
  letI : DecidableEq (BoxBond T) := Classical.decEq _
  let lift : {e // fresh e} ↪ BoxBond T := ⟨Subtype.val, Subtype.val_injective⟩
  let later (ω : Finset (BoxBond T)) := stage ∪ (restrictTo fresh ω).map lift
  have hLater (ω : Finset (BoxBond T)) : stage ⊆ later ω := Finset.subset_union_left
  let failed (ω : Finset (BoxBond T)) := max 1 ((cubeSeedClasses b (radius 0) h).card / 2) <
    (cubeSeedClasses b (radius 8) (h.trans (hLater ω))).card
  let onHistory (ω : Finset (BoxBond T)) := history (restrictTo (fun e => ¬fresh e) ω)
  let active (k : ℕ) := cubeSeedClasses b (radius k) h
  have activeNest : Antitone active := fun _ _ hk => cubeSeedClasses_mono h (nest hk)
  obtain ⟨j, smallBand⟩ := exists_band_card_mul_four_le active activeNest
  let inner := radius (2*j.val+2)
  let mid := radius (2*j.val+1)
  let outer := radius (2*j.val)
  let deep := cubeSeedClasses b inner h
  let lost := cubeSeedClasses b outer h \ deep
  let useOuter : Prop := ∃ q ∈ lost, q ∈ cubeSeedClasses b mid h
  let lo := if useOuter then mid else inner
  let hi := if useOuter then outer else mid
  let complement (picked : Finset (Component (boxGraph T) stage)) :=
    if useOuter then (deep \ picked) ∪ lost else deep \ picked
  let small := deep.powerset.filter fun S => 1 ≤ S.card ∧ S.card ≤ 3
  let tests := small.filter fun S => (deep \ S).Nonempty
  let cutFails (picked : Finset (Component (boxGraph T) stage)) (ω : Finset (BoxBond T)) :=
    (¬∃ x ∈ seedSide b base picked, ∃ y ∈ seedSide b base (complement picked),
      Reach (boxGraph T) (later ω) x y) ∧ onHistory ω
  have align {a c : ℕ} {picked right : Finset (Component (boxGraph T) stage)}
      (band : (useOuter ∧ a = mid ∧ c = outer ∧ right = (deep \ picked) ∪ lost) ∨
        (¬useOuter ∧ a = inner ∧ c = mid ∧ right = deep \ picked)) :
      a = lo ∧ c = hi ∧ right = complement picked := by
    rcases band with ⟨ho, ha, hc, hr⟩ | ⟨ho, ha, hc, hr⟩
    · simpa only [lo, hi, complement, ite_eq_left ho] using And.intro ha (And.intro hc hr)
    · simpa only [lo, hi, complement, ite_eq_right ho] using And.intro ha (And.intro hc hr)
  have covered (ω : Finset (BoxBond T)) (hω : failed ω ∧ onHistory ω) :
      ∃ picked ∈ tests, cutFails picked ω := by
    obtain ⟨picked, right, a, c, hp, hpos, hsmall, hrest, band, _, hcut⟩ :=
      exists_disconnected_cut_in_selected_band h (hLater ω) hm hR hb dense
        radius nest houter j smallBand hω.1
    obtain ⟨_, _, hright⟩ := align band
    rw [hright] at hcut
    exact ⟨picked, Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hp,hpos,hsmall⟩,hrest⟩, hcut,hω.2⟩
  have him : inner ≤ mid := nest (show 2*j.val+1 ≤ 2*j.val+2 by omega)
  have hmo : mid ≤ outer := nest (show 2*j.val ≤ 2*j.val+1 by omega)
  have ho : outer ≤ b := (nest (Nat.zero_le (2*j.val))).trans houter
  have hbounds : radius 8 ≤ lo ∧ hi ≤ outer ∧ hi - lo = d := by
    have h₁ : 2*j.val+1 < 8 := by have := j.isLt; omega
    have h₂ : 2*j.val < 8 := by omega
    have hi₀ : radius 8 ≤ inner := nest (show 2*j.val+2 ≤ 8 by omega)
    by_cases hu : useOuter
    · simpa only [lo, hi, ite_eq_left hu] using And.intro (hi₀.trans him) (And.intro le_rfl (width _ h₂))
    · simpa only [lo, hi, ite_eq_right hu] using And.intro hi₀ (And.intro hmo (width _ h₁))
  have freshBand (e : BoxBond T) (he : annulusBond T lo hi e) : fresh e :=
    hFresh e (annulusBond_mono hbounds.1
      (hbounds.2.1.trans (nest (Nat.zero_le (2*j.val)))) he)
  let risk := Real.exp (-(((d/(10*m) : ℕ) : ℝ)) * σ ^ (16*m))
  let past := eventMass (bernoulliMass σ) history
  have perCut (picked : Finset (Component (boxGraph T) stage)) (hp : picked ∈ tests) :
      eventMass (bernoulliMass σ) (cutFails picked) ≤ risk * past := by
    obtain ⟨hp', hrest⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpow, hpos, _⟩ := Finset.mem_filter.mp hp'
    obtain ⟨a, c, right, band, shells⟩ := halfBand_shell_coverage h hm hR hb him hmo ho dense
      picked (Finset.mem_powerset.mp hpow) (Finset.card_pos.mp hpos) hrest
    obtain ⟨rfl, rfl, rfl⟩ := align band
    have localBound := fresh_cut_failure_le_of_shell_coverage hm
      (hbounds.2.1.trans (ho.trans (hb.trans hR)))
      (seedSide b base picked) (seedSide b base (complement picked))
      (fun i => shells _ (trialRadius_margin hm i)) fresh freshBand stage σ hσ₀ hσ₁ history
    simpa only [risk, past, ← hbounds.2.2] using localBound
  let n := (boundarySeeds T b base).card
  have hcard : tests.card ≤ n.choose 1 + n.choose 2 + n.choose 3 := by
    have hdeep : deep.card ≤ n := cubeSeedClasses_card_le h
    exact (Finset.card_filter_le _ _).trans ((small_test_family_card_le deep).trans
      (Nat.add_le_add (Nat.add_le_add (Nat.choose_le_choose 1 hdeep) (Nat.choose_le_choose 2 hdeep))
        (Nat.choose_le_choose 3 hdeep)))
  have past_nonneg : 0 ≤ past := by
    unfold past eventMass
    exact Finset.sum_nonneg fun ω _ => by
      split
      · exact bernoulliMass_nonneg hσ₀ hσ₁ ω
      · exact le_rfl
  change eventMass (bernoulliMass σ) (fun ω => failed ω ∧ onHistory ω) ≤
    (↑(n.choose 1 + n.choose 2 + n.choose 3) : ℝ) * risk * past
  calc
    _ ≤ ∑ picked ∈ tests, eventMass (bernoulliMass σ) (cutFails picked) :=
      eventMass_le_sum (bernoulliMass_nonneg hσ₀ hσ₁) tests _ cutFails covered
    _ ≤ ∑ _ ∈ tests, risk * past := Finset.sum_le_sum perCut
    _ = (tests.card : ℝ) * risk * past := by
      simp [mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.exp_nonneg _)) past_nonneg

end
end PaperA.FK.AnnularHalving
-/
-- P1 END PaperA.FKAnnularHalvingProbability

-- P1 SOURCE PaperA.FKAnnularSuitableUniqueness block
/-
module

public import PaperA.FKAnnularIterationScale

/-! The two errors in the suitable-scale local uniqueness estimate. -/

@[expose] public section
namespace PaperA.FK.AnnularHalving

noncomputable section
open scoped Classical BigOperators Topology
open Filter
open PaperA.FiniteBadEvents PaperA.Ising.FreeLatticeBox PaperA.FK.LocalArmDensity

universe u

private theorem product_localUniqueness_failure_le {T R m : ℕ} {X : Type*} [Fintype X]
    (μ : X → ℝ) (nonneg : ∀ x, 0 ≤ μ x) (total : ∑ x, μ x = 1)
    (base : X → Finset (BoxBond T)) {σ ε : ℝ} (hσ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (hε : 0 ≤ ε)
    (small : ∀ x, BaseDense T R m (base x) →
      eventMass (bernoulliMass σ) (fun γ => ¬ LocalUniqueness T R (base x) γ) ≤ ε) :
    eventMass (fun x : X × Finset (BoxBond T) => μ x.1 * bernoulliMass σ x.2)
      (fun x => ¬ LocalUniqueness T R (base x.1) x.2) ≤
      eventMass μ (fun x => ¬ BaseDense T R m (base x)) + ε := by
  have full : eventMass (bernoulliMass σ) (fun _ : Finset (BoxBond T) => True) = 1 := by
    simp only [eventMass, ite_true, bernoulliMass_sum]
  have perBase (x : X) :
      eventMass (bernoulliMass σ) (fun γ => ¬ LocalUniqueness T R (base x) γ) ≤
        (if ¬ BaseDense T R m (base x) then 1 else 0) + ε := by
    by_cases h : BaseDense T R m (base x)
    · simpa [h] using small x h
    · have hmass : eventMass (bernoulliMass σ) (fun γ => ¬ LocalUniqueness T R (base x) γ) ≤ 1 := by
        rw [← full]
        exact eventMass_mono (bernoulliMass_nonneg hσ hσ₁) (fun _ _ => trivial)
      simp only [h, not_false_eq_true, ite_true]
      linarith
  calc
    _ = ∑ x, μ x * eventMass (bernoulliMass σ) (fun γ => ¬ LocalUniqueness T R (base x) γ) := by
      simp only [eventMass, Fintype.sum_prod_type, Finset.mul_sum, mul_ite, mul_zero]
    _ ≤ ∑ x, μ x * ((if ¬ BaseDense T R m (base x) then 1 else 0) + ε) :=
      Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (perBase x) (nonneg x))
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, total, one_mul]
      congr 1
      unfold eventMass
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : BaseDense T R m (base x) <;> simp [h]

def suitableUniquenessBound (C : ℝ) (T : ℕ) : ℝ :=
  81 / ((T : ℝ)^2 * (densitySpacing C T : ℝ)^4) + localUniquenessSprinklingBound T

/-- Local uniqueness under an actual induced halo base law and an independent
Bernoulli field on the lattice cube. The lattice embedding reads real bonds. -/
def inducedHaloUniquenessFailure {T : ℕ} {W F X Y : Type*} [Fintype Y]
    {H : Graph W F} {K : Graph X Y} (halo : K.Embedding H) (host : (boxGraph T).Embedding H)
    (R : ℕ) (p σ : ℝ) (outside : Finset F) : ℝ :=
  let inside := (· ∈ Set.range halo.edge)
  letI : Fintype {f // inside f} := Set.fintypeRange halo.edge
  let lift : {f // inside f} ↪ F := ⟨Subtype.val, Subtype.val_injective⟩
  let μ := graphLaw (inducedHaloGraph H inside outside) (fun _ => p)
  eventMass (fun z : Finset {f // inside f} × Finset (BoxBond T) => μ z.1 * bernoulliMass σ z.2)
    (fun z => ¬ LocalUniqueness T R (host.restrict (z.1.map lift)) z.2)

set_option maxHeartbeats 1500000 in
/-- The two-term uniform bound on the doubled suitable cube. The only arm
input is the free-cube probability on the original radius. -/
theorem eventually_suitableUniqueness_inducedHalo_le
    {a C σ : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (hC : 0 < C) (hlarge : 6 ≤ a*C^3)
    (hσ : 0 < σ) (hσ₁ : σ ≤ 1) :
    ∀ᶠ t : ℕ in atTop,
      let T := 2*t
      let R := ⌊(a/8)*(T : ℝ)⌋₊
      let m := densitySpacing C T
      ∀ {W F X Y : Type u} [Fintype W] [Fintype F] [Fintype Y]
        {H : Graph W F} {K : Graph X Y} (halo : K.Embedding H) (host : (boxGraph T).Embedding H)
        (hinside : ∀ e, host.edge e ∈ Set.range halo.edge)
        {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1)
        (free : 1 - Real.exp (-(a*(m : ℝ)^3)) ≤ graphEvent (boxGraph t) (fun _ => p)
          (FreeArm t m ⌊a * (t : ℝ)⌋₊))
        (outside : Finset F),
        inducedHaloUniquenessFailure halo host R p σ outside ≤ suitableUniquenessBound C T := by
  have doubleTop : Tendsto (fun t : ℕ => 2*t) atTop atTop :=
    tendsto_atTop_mono (f := fun t : ℕ => t) (by intro t; omega) tendsto_id
  filter_upwards [doubleTop.eventually (eventually_localUniqueness_failure_le ha ha₁ hC hσ hσ₁),
    doubleTop.eventually (eventually_densitySpacing_le_eighth ha hC), eventually_ge_atTop (1 : ℕ)]
    with t sprinkling mesh ht
  dsimp only
  intro W F X Y _ _ _ H K halo host hins p hp free outside
  let T := 2*t
  let R := ⌊(a/8)*(T : ℝ)⌋₊
  let m := densitySpacing C T
  let inside := (· ∈ Set.range halo.edge)
  letI : Fintype {f // inside f} := Set.fintypeRange halo.edge
  let lift : {f // inside f} ↪ F := ⟨Subtype.val, Subtype.val_injective⟩
  let G := inducedHaloGraph H inside outside
  let μ := graphLaw G (fun _ => p)
  let base (ω : Finset {f // inside f}) := host.restrict (ω.map lift)
  have sizes := doubledCube_radius_geometry ha.le ha₁ t
  have hfit : R+t ≤ T := sizes.1
  have hfar : 2*R ≤ ⌊a*(t : ℝ)⌋₊ := by
    have h : 3*R ≤ ⌊a*(t : ℝ)⌋₊ := sizes.2
    omega
  have hm : m ≤ R := mesh.2.trans (Nat.div_le_self _ _)
  have ht' : 1 ≤ T := by dsimp [T]; omega
  have exponent := six_log_le_arm_exponent ha.le hC.le hlarge ht'
  have bd := (graphEvent_not_baseDense_inducedHalo_le hfit hm hfar halo host hins hp _ free outside).trans
    (fourDimensional_density_error_le mesh.1 hm (by omega) exponent)
  have product := product_localUniqueness_failure_le μ (graphLaw_nonneg G (fun _ => hp))
    (graphLaw_sum G (fun _ => hp)) base hσ.le hσ₁ (by unfold localUniquenessSprinklingBound; positivity)
    (fun ω hd => sprinkling (base ω) hd)
  exact product.trans (add_le_add bd le_rfl)

set_option maxHeartbeats 1000000 in
theorem tendsto_suitableUniquenessBound_zero {C : ℝ} (hC : 0 < C) :
    Tendsto (suitableUniquenessBound C) atTop (𝓝 0) := by
  have natTop := tendsto_natCast_atTop_atTop (R := ℝ)
  have squareTop : Tendsto (fun T : ℕ => (T : ℝ)^2) atTop atTop := by
    have powerTop := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (2 : ℝ))).comp natTop
    convert powerTop using 1
    funext T
    exact (Real.rpow_natCast (T : ℝ) 2).symm
  have upper : Tendsto (fun T : ℕ => (81 : ℝ) / (T : ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop squareTop
  have density : Tendsto (fun T : ℕ => 81 / ((T : ℝ)^2 * (densitySpacing C T : ℝ)^4)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
      (Eventually.of_forall (fun _ => by positivity)) ?_
    filter_upwards [eventually_densitySpacing_le_eighth (a := 1) zero_lt_one hC,
      eventually_ge_atTop (1 : ℕ)] with T hm hT
    have hT' : 0 < (T : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm' : (1 : ℝ) ≤ (densitySpacing C T : ℝ) := by exact_mod_cast hm.1
    apply div_le_div_of_nonneg_left (by norm_num) (pow_pos hT' _)
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hm')
  let root (T : ℕ) := (T : ℝ)^(1/4 : ℝ)
  have rootTop : Tendsto root atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/4)).comp natTop
  have e := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (38 : ℝ) 1 zero_lt_one).comp rootTop
  have scaled := (tendsto_const_nhds (x := (3*80^3 : ℝ))).mul e
  have sprinkling : Tendsto localUniquenessSprinklingBound atTop (𝓝 0) := by
    rw [mul_zero] at scaled
    refine scaled.congr' (Eventually.of_forall fun T => ?_)
    have power : (root T)^(38 : ℝ) = (T : ℝ)^(19/2 : ℝ) := by
      unfold root
      rw [← Real.rpow_mul (Nat.cast_nonneg T)]
      norm_num
    change (3*80^3 : ℝ) * ((root T)^(38 : ℝ) * Real.exp (-(1 : ℝ) * root T)) =
      localUniquenessSprinklingBound T
    rw [power, neg_mul, one_mul, ← mul_assoc]
    rfl
  unfold suitableUniquenessBound
  simpa only [add_zero] using density.add sprinkling

set_option maxHeartbeats 1300000 in
/-- The scale can be selected before the enclosing graph, embedding, and
exterior configuration are specified. The free-arm input is required along
an unbounded set of suitable radii. -/
theorem exists_uniform_suitableUniqueness_scale {a C p σ ε : ℝ}
    (ha : 0 < a) (ha₁ : a ≤ 1) (hC : 0 < C) (hlarge : 6 ≤ a*C^3)
    (hσ : 0 < σ) (hσ₁ : σ ≤ 1) (hp : 0 ≤ p ∧ p ≤ 1) (hε : 0 < ε)
    (suitable : ∀ t₀ : ℕ, ∃ t ≥ t₀,
      let m := densitySpacing C (2*t)
      1 - Real.exp (-(a*(m : ℝ)^3)) ≤ graphEvent (boxGraph t) (fun _ => p)
        (FreeArm t m ⌊a * (t : ℝ)⌋₊)) :
    ∃ t : ℕ,
      let T := 2*t
      let R := ⌊(a/8)*(T : ℝ)⌋₊
      ∀ {W F X Y : Type u} [Fintype W] [Fintype F] [Fintype Y]
        {H : Graph W F} {K : Graph X Y} (halo : K.Embedding H) (host : (boxGraph T).Embedding H)
        (hinside : ∀ e, host.edge e ∈ Set.range halo.edge) (outside : Finset F),
        inducedHaloUniquenessFailure halo host R p σ outside ≤ ε := by
  have doubleTop : Tendsto (fun t : ℕ => 2*t) atTop atTop :=
    tendsto_atTop_mono (f := fun t : ℕ => t) (by intro t; omega) tendsto_id
  have small : ∀ᶠ t : ℕ in atTop, suitableUniquenessBound C (2*t) < ε :=
    ((tendsto_suitableUniquenessBound_zero hC).comp doubleTop).eventually (gt_mem_nhds hε)
  have estimate := eventually_suitableUniqueness_inducedHalo_le.{u} ha ha₁ hC hlarge hσ hσ₁
  obtain ⟨t₀, recent⟩ := eventually_atTop.mp (estimate.and small)
  obtain ⟨t, ht, arm⟩ := suitable t₀
  obtain ⟨bound, error⟩ := recent t ht
  refine ⟨t, ?_⟩
  dsimp only
  intro W F X Y _ _ _ H K halo host hins outside
  exact (bound halo host hins hp arm outside).trans error.le

end
end PaperA.FK.AnnularHalving
-/
-- P1 END PaperA.FKAnnularSuitableUniqueness

-- P1 SOURCE PaperA.FKFreeSurfaceThreshold block
/-
module

public import PaperA.FKFreeBoxArmScale
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup

/-! The free surface threshold in the finite-box formulation of
Severo's theorem, and its implication for the slab-network lemma. -/

@[expose] public section
namespace PaperA.FK.LocalArmDensity

noncomputable section
open scoped Classical
open Filter PaperA.Ising PaperA.Ising.FreeLatticeBox

/-- The logarithmic rate along the cube radii used in the definition
of free surface tension. A positive limsup may also be infinite. -/
def freeSurfaceLogRate (p C α : ℝ) (L : ℕ) : EReal :=
  let T := ⌊C*(L : ℝ)⌋₊
  let d := ⌊α*(L : ℝ)⌋₊
  ((-(Real.log (graphEvent (boxGraph T) (fun _ => p)
      (fun ω => ¬ FreeTransverseCrossing T L d ω))) / (L : ℝ)^3 : ℝ) : EReal)

private theorem freeTransverseFailure_pos {p : ℝ} (hp : 0 ≤ p) (hp₁ : p < 1)
    {T L d : ℕ} (hd : 0 < d) :
    0 < graphEvent (boxGraph T) (fun _ => p) (fun ω => ¬ FreeTransverseCrossing T L d ω) := by
  have closed : ¬ FreeTransverseCrossing T L d ∅ := by
    rintro ⟨u,v,_,_,bottom,top,path⟩
    have eq : u = v := by
      induction path with
      | refl => rfl
      | tail _ step _ =>
        obtain ⟨e,he,_⟩ := step.1
        exact (Finset.notMem_empty e he).elim
    rw [eq] at bottom
    omega
  have weight_pos : 0 < weight (boxGraph T) (fun _ => p) ∅ := by
    unfold weight
    apply mul_pos (by positivity)
    apply Finset.prod_pos
    intro e _
    simpa [bondFactor] using sub_pos.mpr hp₁
  unfold graphEvent
  apply Finset.sum_pos'
  · intro ω _
    split
    · exact graphLaw_nonneg _ (fun _ => ⟨hp,hp₁.le⟩) ω
    · exact le_rfl
  · refine ⟨∅,Finset.mem_univ _,?_⟩
    rw [ite_eq_left closed]
    exact div_pos weight_pos (partition_pos _ (fun _ => ⟨hp,hp₁.le⟩))

private theorem eventually_freeSurface_depth_pos {α : ℝ} (hα : 0 < α) :
    ∀ᶠ L : ℕ in atTop, 0 < L ∧ 0 < ⌊α*(L : ℝ)⌋₊ := by
  filter_upwards [eventually_ge_atTop (⌈1/α⌉₊+1)] with L hL
  refine ⟨by omega,?_⟩
  apply (Nat.one_le_floor_iff _).mpr
  have realL : (1:ℝ)/α ≤ (L : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
  rw [mul_comm]
  exact (div_le_iff₀ hα).mp realL

private theorem le_freeSurfaceLogRate_iff_bound {p C α b : ℝ} (hp : 0 ≤ p) (hp₁ : p < 1)
    {L : ℕ} (hL : 0 < L) (hd : 0 < ⌊α*(L : ℝ)⌋₊) :
    (b : EReal) ≤ freeSurfaceLogRate p C α L ↔
      graphEvent (boxGraph ⌊C*(L : ℝ)⌋₊) (fun _ => p)
        (fun ω => ¬ FreeTransverseCrossing ⌊C*(L : ℝ)⌋₊ L ⌊α*(L : ℝ)⌋₊ ω) ≤
      Real.exp (-(b*(L : ℝ)^3)) := by
  unfold freeSurfaceLogRate
  rw [EReal.coe_le_coe_iff, le_div_iff₀ (by positivity), ← Real.log_le_iff_le_exp
    (freeTransverseFailure_pos hp hp₁ hd)]
  constructor <;> intro h <;> linarith

/-- For interior parameters the unbounded finite estimates are equivalent
to positivity of the logarithmic limsup in the free surface definition. -/
theorem freeSurfaceOrder_iff_positive_limsup {p : ℝ} (hp : 0 ≤ p) (hp₁ : p < 1) :
    FreeSurfaceOrder p ↔
      ∃ C : ℝ, 1 ≤ C ∧ ∃ α > 0, 0 < limsup (freeSurfaceLogRate p C α) atTop := by
  constructor
  · rintro ⟨C,hC,α,hα,b,hb,estimate⟩
    refine ⟨C,hC,α,hα,?_⟩
    have bounded : ∃ᶠ L : ℕ in atTop,
        graphEvent (boxGraph ⌊C*(L : ℝ)⌋₊) (fun _ => p)
          (fun ω => ¬ FreeTransverseCrossing ⌊C*(L : ℝ)⌋₊ L ⌊α*(L : ℝ)⌋₊ ω) ≤
        Real.exp (-(b*(L : ℝ)^3)) := frequently_atTop.mpr estimate
    have positive : ∃ᶠ L in atTop, (b : EReal) ≤ freeSurfaceLogRate p C α L :=
      (bounded.and_eventually (eventually_freeSurface_depth_pos hα)).mono
        (fun _ h => (le_freeSurfaceLogRate_iff_bound hp hp₁ h.2.1 h.2.2).mpr h.1)
    exact (show (0 : EReal) < (b : EReal) by exact_mod_cast hb).trans_le
      (le_limsup_of_frequently_le positive)
  · rintro ⟨C,hC,α,hα,positive⟩
    obtain ⟨b,hb,hb'⟩ := EReal.exists_between_coe_real positive
    refine ⟨C,hC,α,hα,b,by exact_mod_cast hb,?_⟩
    apply frequently_atTop.mp
    exact ((frequently_lt_of_lt_limsup (h := hb')).and_eventually (eventually_freeSurface_depth_pos hα)).mono
      (fun _ h => (le_freeSurfaceLogRate_iff_bound hp hp₁ h.2.1 h.2.2).mp h.1.le)

/-- The threshold uses the positive finite surface rates on `[0,1)`.
The endpoint `1` is included to account for the all-open law. -/
def freeSurfaceThreshold : ℝ :=
  sInf (insert 1 {p : ℝ | 0 ≤ p ∧ p < 1 ∧ FreeSurfaceOrder p})

theorem freeSurfaceThreshold_lt_iff {q : ℝ} (hq : q < 1) :
    freeSurfaceThreshold < q ↔ ∃ p : ℝ, 0 < p ∧ p < q ∧ FreeSurfaceOrder p := by
  let S := insert (1 : ℝ) {p : ℝ | 0 ≤ p ∧ p < 1 ∧ FreeSurfaceOrder p}
  have nonempty : S.Nonempty := ⟨1, Set.mem_insert _ _⟩
  have bounded : BddBelow S := by
    refine ⟨0,fun p hp => ?_⟩
    rcases Set.mem_insert_iff.mp hp with rfl | h
    · norm_num
    · exact h.1
  change sInf S < q ↔ _
  constructor
  · intro h
    obtain ⟨p,hpS,hpq⟩ := exists_lt_of_csInf_lt nonempty h
    rcases Set.mem_insert_iff.mp hpS with rfl | ⟨hp,hp₁,surface⟩
    · linarith
    · let middle := (p+q)/2
      have hmiddle : middle ≤ 1 := by dsimp [middle]; linarith
      exact ⟨middle,by dsimp [middle]; linarith, by dsimp [middle]; linarith,
        surface.mono hp hmiddle (by dsimp [middle]; linarith)⟩
  · rintro ⟨p,hp,hpq,surface⟩
    exact (csInf_le bounded (Set.mem_insert_of_mem _ ⟨hp.le,hpq.trans hq,surface⟩)).trans_lt hpq

end
end PaperA.FK.LocalArmDensity

namespace PaperA.FK.SlabEnlargement

open PaperA.FK.LocalArmDensity

/-- The original Appendix I conclusion at any parameter above the free
surface threshold. Identifying that threshold with the critical FK
parameter is the remaining infinite-volume input. -/
theorem exists_admissibleTriple_of_freeSurfaceThreshold_lt {q : ℝ}
    (above : freeSurfaceThreshold < q) (hq : q < 1) :
    ∃ k c r₀, AdmissibleTriple q k c r₀ := by
  obtain ⟨p,hp,hpq,surface⟩ := (freeSurfaceThreshold_lt_iff hq).mp above
  exact exists_admissibleTriple_of_free_surfaceOrder hp hpq hq surface

end PaperA.FK.SlabEnlargement
end
-/
-- P1 END PaperA.FKFreeSurfaceThreshold

-- P1 SOURCE PaperA.FKHalfBoxAnalyticLimit block
/-
module

public import PaperA.FKHalfBoxComplexContact
public import PaperA.IsingHalfPlaneAnalyticLimit
public import PaperA.FKWiredInfiniteLaw

/-! The half-space spin limits are analytic for every positive field.
The remaining input for the free-surface threshold is the high-field agreement. -/

@[expose] public section
namespace PaperA.FK.LocalArmDensity

noncomputable section
open scoped Classical Topology NNReal
open Filter Set PaperA.Ising.LeeYang
open PaperA.Ising.FreeLatticeBox PaperA.Ising.Xi PaperA.CompletePauliLift

/-- Analyticity of the limiting contact magnetization for each of the
two actual half-box exhaustions. -/
theorem halfBoxContactSpinLimit_analytic (full : Bool) {β : ℝ} (hβ : 0 < β) :
    AnalyticOnNhd ℝ (halfBoxContactSpinLimit full β) (Ioi 0) := by
  apply analyticOnNhd_realLimit_of_rightHalfPlane (fun n => halfBoxContactComplex full n β)
  · exact fun n _ h => halfBoxContactComplex_analyticAt full n hβ h
  · intro d hd
    let r := Real.exp (-2*β*d)
    have hr : r < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by linarith) hd)
    exact ⟨(1+r)/(1-r), div_nonneg (by dsimp [r]; positivity) (sub_nonneg.mpr hr.le),
      fun n _ hh => halfBoxContactComplex_norm_le full n hβ hd hh⟩
  · intro h hh
    simpa only [halfBoxContactComplex_ofReal, Complex.ofReal_re] using tendsto_halfBoxContactSpin full hβ hh

theorem halfSpaceContactMixing_of_high_field {β : ℝ} (hβ : 0 < β)
    (high : ∀ h ≥ 1, halfBoxContactSpinLimit true β h = halfBoxContactSpinLimit false β h) :
    HalfSpaceContactMixing (isingBondIntens β) :=
  halfSpaceContactMixing_of_analytic_limits hβ (halfBoxContactSpinLimit_analytic false hβ)
    (halfBoxContactSpinLimit_analytic true hβ) high

private theorem isingBondIntens_log_inverse {p : ℝ} (hp : p < 1) :
    isingBondIntens (-Real.log (1-p)/2) = p := by
  unfold isingBondIntens
  rw [show -2 * (-Real.log (1-p)/2) = Real.log (1-p) by ring, Real.exp_log (sub_pos.mpr hp)]
  ring

/-- The surface threshold needed by F.3 is a consequence of the
positive-field half-space agreement on the interval of high fields. -/
theorem freeSurfaceThreshold_le_wired_of_high_field
    (high : ∀ β > 0, ∀ h ≥ 1, halfBoxContactSpinLimit true β h = halfBoxContactSpinLimit false β h) :
    freeSurfaceThreshold ≤ wiredInfiniteCriticalProbability := by
  let S := insert (1:ℝ) {p : ℝ | 0 ≤ p ∧ p < 1 ∧ FreeSurfaceOrder p}
  have lowerBound : BddBelow S := by
    refine ⟨0,fun _ hp => ?_⟩
    rcases Set.mem_insert_iff.mp hp with rfl | ⟨hp,_,_⟩
    · norm_num
    · exact hp
  have free_le_one : freeSurfaceThreshold ≤ 1 :=
    csInf_le lowerBound (Set.mem_insert _ _)
  rw [wiredInfiniteCriticalProbability_eq_wiredCubeCriticalProbability, wiredCubeCriticalProbability]
  apply le_csInf (Set.insert_nonempty _ _)
  intro p hp
  rcases Set.mem_insert_iff.mp hp with rfl | ⟨⟨hp₀,hp₁⟩,hpPos⟩
  · exact free_le_one
  by_contra! hpf
  let q := (p+freeSurfaceThreshold)/2
  have hq₀ : 0 < q := by dsimp [q]; linarith
  have hq₁ : q < 1 := by dsimp [q]; linarith
  have hpq : p < q := by dsimp [q]; linarith
  let a := -Real.log (1-p)/2
  let β := -Real.log (1-q)/2
  have ha : 0 ≤ a := by
    have hc := Real.log_nonpos (sub_nonneg.mpr hp₁.le) (by linarith)
    dsimp [a]
    linarith
  have hβ : 0 < β := by
    have hc := Real.log_neg (sub_pos.mpr hq₁) (by linarith)
    dsimp [β]
    linarith
  have ap : isingBondIntens a = p := isingBondIntens_log_inverse hp₁
  have βq : isingBondIntens β = q := isingBondIntens_log_inverse hq₁
  have a_lt : a < β := by
    by_contra! h
    have mono : isingBondIntens β ≤ isingBondIntens a := by
      unfold isingBondIntens
      exact sub_le_sub_left (Real.exp_le_exp.mpr (by linarith)) _
    rw [ap,βq] at mono
    linarith
  have positiveA : a ∈ positivePlusCouplings := by
    refine ⟨ha,?_⟩
    have collapse (r : ℕ) : wiredCubeConnection (r+1) p = latticeBoxPlus (⟨a,ha⟩ : ℝ≥0) r := by
      calc
        wiredCubeConnection (r+1) p = wiredCubeConnection (r+1) (isingBondIntens a) :=
          congrArg (wiredCubeConnection (r+1)) ap.symm
        _ = latticeBoxPlus (⟨a,ha⟩ : ℝ≥0) r :=
          wiredCubeConnection_eq_latticeBoxPlus ⟨a,ha⟩ r
    simp_rw [collapse] at hpPos
    exact hpPos
  have plusBelow : plusCriticalCoupling < β :=
    (csInf_le (show BddBelow positivePlusCouplings from ⟨0,fun _ ha => ha.choose⟩) positiveA).trans_lt a_lt
  obtain ⟨K,hK,span,positive⟩ := exists_positive_latticePlusInf_below plusBelow ⟨a,positiveA⟩
  let m := ⨅ r : ℕ, latticeBoxPlus K r
  let b := 2*m^2*(β-(K:ℝ))
  have hb : 0 < b := mul_pos (by have hm : 0 < m := positive; positivity) (sub_pos.mpr span)
  have lower : UniformIncidentMagnetization (K:ℝ) β m :=
    uniformIncidentMagnetization_of_wired_connection hK.le
      (fun _ _ hpos hd v => latticePlusInf_le_surfaceWiredConnection hK hpos hd v)
  have ratio := splitIsingSurfaceOrder_of_incident hβ.le
    (incident_surface_exponent_of_uniform_magnetization hK.le span.le positive lower)
  have surface := freeSurfaceOrder_of_splitIsing_and_halfBoxMixing hβ hb ratio
    (halfSpaceContactMixing_of_high_field hβ (high β hβ))
  rw [βq] at surface
  have fq : freeSurfaceThreshold ≤ q := csInf_le lowerBound
    (Set.mem_insert_of_mem _ ⟨hq₀.le,hq₁,surface⟩)
  dsimp only [q] at fq
  linarith

end
end PaperA.FK.LocalArmDensity

-/
-- P1 END PaperA.FKHalfBoxAnalyticLimit

-- P1 SOURCE PaperA.FKHaloJointBad block
/-
module

public import PaperA.FKInducedHaloPair

/-! Iterate the local estimate by conditioning on each exposed exterior
in the whole two-field experiment. The tests need only be measurable in
their own halos. -/

@[expose] public section
namespace PaperA.FK

noncomputable section
open scoped BigOperators Classical
open PaperA.FiniteBadEvents

variable {W F : Type*} [Fintype F] {H : Graph W F}

private def exteriorEdges (inside : F → Prop) (ω : Finset F) : Finset F :=
  ω.filter fun f => ¬inside f

omit [Fintype F] in
private theorem mem_exteriorEdges (inside : F → Prop) (ω : Finset F) (f : F) :
    f ∈ exteriorEdges inside ω ↔ f ∈ ω ∧ ¬inside f := Finset.mem_filter

omit [Fintype F] in
private theorem restrict_exterior_map (inside : F → Prop) (ω : Finset F) :
    (restrictTo (fun f => ¬inside f) ω).map ⟨Subtype.val, Subtype.val_injective⟩ = exteriorEdges inside ω := by
  ext f
  simp only [exteriorEdges, Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨⟨a, ha⟩, h, rfl⟩
    exact ⟨(mem_restrictTo _ _ _).mp h, ha⟩
  · rintro ⟨h, hf⟩
    exact ⟨⟨f, hf⟩, (mem_restrictTo _ _ _).mpr h, rfl⟩

omit [Fintype F] in
private theorem exteriorEdges_eq_iff {V E : Type*} {G : Graph V E} (i : G.Embedding H)
    (ω fixed : Finset F) (hfixed : ∀ f ∈ fixed, f ∉ Set.range i.edge) :
    exteriorEdges (· ∈ Set.range i.edge) ω = fixed ↔ i.agreesOutside fixed ω := by
  constructor
  · intro h f hf
    have he := Finset.ext_iff.mp h f
    simpa only [mem_exteriorEdges, hf, not_false_eq_true, and_true] using he
  · intro h
    ext f
    by_cases hf : f ∈ Set.range i.edge
    · have hnot : f ∉ fixed := fun hm => hfixed f hm hf
      simp only [mem_exteriorEdges, hf, not_true_eq_false, and_false, hnot]
    · simpa only [mem_exteriorEdges, hf, not_false_eq_true, and_true] using h f hf

variable {Site : Type*} [Fintype Site]
variable {V E : Site → Type*} [∀ u, Fintype (E u)]
variable {G : ∀ u, Graph (V u) (E u)}

set_option maxHeartbeats 1000000 in
/-- A uniform bad-halo bound for every induced exterior partition implies
the joint bad-site estimate for the actual FK/sprinkling pair. -/
theorem paired_joint_bad_le_of_induced_halos (i : ∀ u, (G u).Embedding H)
    {p : F → ℝ} (hp : ∀ f, 0 < p f ∧ p f < 1) (σ : ℝ) (hσ : 0 ≤ σ ∧ σ ≤ 1)
    (fails : ∀ u, Finset {f // f ∈ Set.range (i u).edge} → Finset {f // f ∈ Set.range (i u).edge} → Prop)
    (near : Site → Finset Site) (D : ℕ) (b : ℝ) (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1)
    (hself : ∀ u, u ∈ near u) (hsymm : ∀ u v, u ∈ near v → v ∈ near u)
    (hD : ∀ u, (near u).card ≤ D)
    (hsep : ∀ u v, v ∉ near u → Disjoint (Set.range (i u).edge) (Set.range (i v).edge))
    (hLocal : ∀ u (fixed : Finset F), let inside := (· ∈ Set.range (i u).edge)
      eventMass (fun x : Finset {f // inside f} × Finset {f // inside f} =>
        graphLaw (inducedHaloGraph H inside fixed) (p ∘ Subtype.val) x.1 * bernoulliMass σ x.2)
        (fun x => fails u x.1 x.2) ≤ b ^ D)
    (A : Finset Site) :
    let μ (x : Finset F × Finset F) := graphLaw H p x.1 * bernoulliMass σ x.2
    let bad (u : Site) (x : Finset F × Finset F) :=
      let inside := (· ∈ Set.range (i u).edge)
      fails u (restrictTo inside x.1) (restrictTo inside x.2)
    eventMass μ (allBad bad A) ≤ b ^ A.card := by
  let inside (u : Site) := (· ∈ Set.range (i u).edge)
  let μ (x : Finset F × Finset F) := graphLaw H p x.1 * bernoulliMass σ x.2
  let bad (u : Site) (x : Finset F × Finset F) := fails u (restrictTo (inside u) x.1) (restrictTo (inside u) x.2)
  let exterior (u : Site) (x : Finset F × Finset F) :=
    (exteriorEdges (inside u) x.1, exteriorEdges (inside u) x.2)
  have hpₐ : admissible p := fun f => ⟨(hp f).1.le, (hp f).2.le⟩
  have hμ (x : Finset F × Finset F) : 0 ≤ μ x :=
    mul_nonneg (graphLaw_nonneg H hpₐ _) (bernoulliMass_nonneg hσ.1 hσ.2 _)
  have hm : ∑ x, μ x = 1 := by
    simp only [μ, Fintype.sum_prod_type, ← Finset.mul_sum, bernoulliMass_sum, mul_one, graphLaw_sum H hpₐ]
  change eventMass μ (allBad bad A) ≤ b ^ A.card
  apply allBad_le_base_pow μ hμ hm bad exterior near D b hb₀ hb₁ hself hsymm hD _ _ A
  · intro u fixed
    by_cases hfixed : ∀ f ∈ fixed.1, f ∉ Set.range (i u).edge
    · let C (t : Finset {f // ¬inside u f}) := t.map ⟨Subtype.val, Subtype.val_injective⟩ = fixed.2
      have he (x : Finset F × Finset F) : exterior u x = fixed ↔
          (i u).agreesOutside fixed.1 x.1 ∧ C (restrictTo (fun f => ¬inside u f) x.2) := by
        rw [show (exterior u x = fixed) ↔ exteriorEdges (inside u) x.1 = fixed.1 ∧
            exteriorEdges (inside u) x.2 = fixed.2 from Prod.ext_iff]
        rw [exteriorEdges_eq_iff (i u) x.1 fixed.1 hfixed]
        simp only [C, restrict_exterior_map]
      have hext : (fun x => exterior u x = fixed) = _ := funext fun x => propext (he x)
      have hbad : (fun x => bad u x ∧ exterior u x = fixed) =
          fun x => (i u).agreesOutside fixed.1 x.1 ∧ C (restrictTo (fun f => ¬inside u f) x.2) ∧
            fails u (restrictTo (inside u) x.1) (restrictTo (inside u) x.2) := by
        funext x
        rw [he x]
        exact propext (by unfold bad; tauto)
      rw [hbad, hext]
      exact paired_inducedHalo_exterior_le (i u) hp σ hσ fixed.1 C (fails u) _ (hLocal u fixed.1)
    · have hne (x : Finset F × Finset F) : exterior u x ≠ fixed := by
        intro he
        apply hfixed
        intro f hf
        have hmem : f ∈ (exterior u x).1 := (congrArg Prod.fst he).symm ▸ hf
        exact (mem_exteriorEdges _ _ _).mp hmem |>.2
      simp [eventMass, hne]
  · intro u v huv
    have hkeep (ω : Finset F) : restrictTo (inside v) (exteriorEdges (inside u) ω) = restrictTo (inside v) ω := by
      ext f
      have hn : ¬ inside u f.val := fun h => Set.disjoint_left.mp (hsep u v huv) h f.property
      simp only [mem_restrictTo, mem_exteriorEdges, hn, not_false_eq_true, and_true]
    exact ⟨bad v, fun x => by simp only [bad, exterior, hkeep]⟩

end
end PaperA.FK
-/
-- P1 END PaperA.FKHaloJointBad

-- P1 SOURCE PaperA.FKNetworkTail block
/-
module

public import PaperA.FKSlabEnlargement
public import PaperA.FKFiniteSprinkling
public import PaperA.RectangularBadCrossing
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Finite parts of Appendix I's network estimate: gluing connected
junctions, summing the rectangle tails, and transferring to the upper FK law. -/

@[expose] public section
namespace PaperA.FK.SlabEnlargement

noncomputable section
open scoped BigOperators Classical
open PaperA.Cubical.Grid Tile PaperA.SlabNetworkFilms PaperA.SlabNetworkFilms.ScanMesh
open PaperA.FiniteBadEvents

variable {L k n : ℕ} [NeZero L]

def openBondStep (ω : Finset (Edge L k)) (x y : Vertex L k) : Prop :=
  ∃ a ∈ ω, ((slabGraph L k).src a = x ∧ (slabGraph L k).dst a = y) ∨
    ((slabGraph L k).dst a = x ∧ (slabGraph L k).src a = y)

/-- Connectivity in the graph induced by a set of actual slab vertices. -/
def ConnectedIn (ω : Finset (Edge L k)) (S : Set (Vertex L k)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, Relation.ReflTransGen
    (fun a b => a ∈ S ∧ b ∈ S ∧ openBondStep ω a b) x y

variable [NeZero n]

omit [NeZero n] in
private theorem zone_inside_start_tube (m : ScanMesh L n) (e : CoarseEdge n)
    {x : Fin 2 → Fin L} (hx : inZone m (edgeStart e) x) : inTube m e x := by
  cases e with
  | inl v => exact ⟨vertexArc_inside_start m v.1 (vertex (x 0)) hx.1, hx.2⟩
  | inr v => exact ⟨hx.1, vertexArc_inside_start m v.2 (vertex (x 1)) hx.2⟩

private theorem zone_inside_end_tube (m : ScanMesh L n) (e : CoarseEdge n)
    {x : Fin 2 → Fin L} (hx : inZone m (edgeEnd e) x) : inTube m e x := by
  cases e with
  | inl v => exact ⟨vertexArc_inside_end m v.1 (vertex (x 0)) hx.1, hx.2⟩
  | inr v => exact ⟨hx.1, vertexArc_inside_end m v.2 (vertex (x 1)) hx.2⟩

omit [NeZero n] in
private theorem ConnectedIn.to_tube (m : ScanMesh L n) (e : CoarseEdge n)
    {ω : Finset (Edge L k)} {S : Set (Vertex L k)} (conn : ConnectedIn ω S)
    (hS : ∀ x ∈ S, inTube m e x.1) {a b : Vertex L k} (ha : a ∈ S) (hb : b ∈ S) :
    Relation.ReflTransGen (tubeStep m e ω) a b := by
  apply Relation.ReflTransGen.mono _ _ _ (conn a ha b hb)
  intro x y h
  exact ⟨hS x h.1, hS y h.2.1, h.2.2⟩

/-- Connected junctions in the zones and connected corridors in the tubes
give the same chosen endpoint at all edges incident to a coarse vertex. -/
theorem goodNetwork_of_connected_junctions (m : ScanMesh L n) (ω : Finset (Edge L k))
    (J : CoarseVertex n → Set (Vertex L k)) (C : CoarseEdge n → Set (Vertex L k))
    (hJ₀ : ∀ v, (J v).Nonempty) (hJ : ∀ v, ConnectedIn ω (J v))
    (hzone : ∀ v x, x ∈ J v → inZone m v x.1)
    (hC : ∀ e, ConnectedIn ω (C e)) (htube : ∀ e x, x ∈ C e → inTube m e x.1)
    (hstart : ∀ e, (J (edgeStart e) ∩ C e).Nonempty)
    (hfinish : ∀ e, (J (edgeEnd e) ∩ C e).Nonempty) :
    goodNetwork m ω := by
  choose x hx using hJ₀
  refine ⟨x, fun v => hzone v (x v) (hx v), fun e => ?_⟩
  obtain ⟨a, haJ, haC⟩ := hstart e
  obtain ⟨b, hbJ, hbC⟩ := hfinish e
  have first := (hJ (edgeStart e)).to_tube m e
    (fun v hv => zone_inside_start_tube m e (hzone _ v hv)) (hx _) haJ
  have mid := (hC e).to_tube m e (htube e) haC hbC
  have last := (hJ (edgeEnd e)).to_tube m e
    (fun v hv => zone_inside_end_tube m e (hzone _ v hv)) hbJ (hx _)
  exact first.trans (mid.trans last)

omit [NeZero n] in
/-- Independent base FK and Bernoulli point mass on the slab. -/
def slabPairMass (L k : ℕ) [NeZero L] (p σ : ℝ)
    (pair : Finset (Edge L k) × Finset (Edge L k)) : ℝ :=
  graphLaw (slabGraph L k) (fun _ => p) pair.1 * bernoulliMass σ pair.2

omit [NeZero n] in
theorem slabPairMass_nonneg (L k : ℕ) [NeZero L] {p σ : ℝ}
    (hp : 0 ≤ p ∧ p ≤ 1) (hσ : 0 ≤ σ ∧ σ ≤ 1)
    (pair : Finset (Edge L k) × Finset (Edge L k)) : 0 ≤ slabPairMass L k p σ pair := by
  unfold slabPairMass
  apply mul_nonneg (graphLaw_nonneg _ (fun _ => hp) _)
  rw [bernoulliMass_eq_pow]
  exact mul_nonneg (pow_nonneg hσ.1 _) (pow_nonneg (sub_nonneg.mpr hσ.2) _)

omit [NeZero n] in
theorem slabPairMass_sum (L k : ℕ) [NeZero L] {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (σ : ℝ) :
    ∑ ω, slabPairMass L k p σ ω = 1 := by
  have hs : ∑ γ : Finset (Edge L k), bernoulliMass σ γ = 1 := by
    simp [bernoulliMass, sum_selected]
  simp only [Fintype.sum_prod_type, slabPairMass, ← Finset.mul_sum, hs, mul_one]
  exact graphLaw_sum (slabGraph L k) (fun _ => hp)

omit [NeZero n] in
/-- Fixed-size rectangle inputs to the last part of the proof of
sharp:lem:network. The failure bounds can be supplied by the bad-star-path lemma. -/
structure NetworkRectangleData (L k r h : ℕ) [NeZero L]
    (hr : 0 < r) (hmesh : 6 * r < L) (p σ : ℝ) where
  failure : Fin (4 * (L / r) ^ 2) → Finset (Edge L k) × Finset (Edge L k) → Prop
  width : Fin (4 * (L / r) ^ 2) → ℕ
  height : Fin (4 * (L / r) ^ 2) → ℕ
  width_le (i : Fin (4 * (L / r) ^ 2)) : (width i : ℝ) ≤ 5 * r / h
  height_ge (i : Fin (4 * (L / r) ^ 2)) : (r : ℝ) / (50 * h) ≤ height i
  crossing_tail (i : Fin (4 * (L / r) ^ 2)) :
    eventMass (slabPairMass L k p σ) (failure i) ≤ (width i : ℝ) * (1 / 4 : ℝ) ^ height i
  cover (ω γ : Finset (Edge L k)) :
    ¬ meshGoodNetwork L k r hr hmesh (ω ∪ γ) → ∃ i, failure i (ω, γ)

omit [NeZero n] in
theorem badNetworkMass_le_of_rectangles (L k r h : ℕ) [NeZero L]
    (hr : 0 < r) (hmesh : 6 * r < L) (hh : 0 < h) {p q σ : ℝ}
    (hp : 0 < p) (hq : q < 1) (hσ : 0 < σ) (hgap : 2 * σ ≤ q - p)
    (data : NetworkRectangleData L k r h hr hmesh p σ) :
    badNetworkMass q L k r hr hmesh ≤
      20 * (L : ℝ) ^ 2 * Real.exp (-(Real.log 4 / (50 * h)) * r) := by
  let c : ℝ := Real.log 4 / (50 * h)
  let G := slabGraph L k
  let good := meshGoodNetwork L k r hr hmesh
  let pairMass := slabPairMass L k p σ
  have hp₁ : p ≤ 1 := by linarith
  have hσ₁ : σ ≤ 1 := by linarith
  have hμ : ∀ ω, 0 ≤ pairMass ω := slabPairMass_nonneg L k ⟨hp.le, hp₁⟩ ⟨hσ.le, hσ₁⟩
  have hb : ∀ a b, a ⊆ b → good a → good b := by
    let : NeZero (L / r) := ⟨(Nat.div_pos (by omega) hr).ne'⟩
    intro a b hab ha
    exact goodNetwork_mono (ScanMesh.atSpacing L r hr hmesh) hab ha
  have hfs := finite_sprinkling_bad_event G hp hq hσ hgap good hb
  have hpair : sprinkledEvent G p σ (fun ω => ¬ good ω) =
      eventMass pairMass (fun pair => ¬ good (pair.1 ∪ pair.2)) := by
    rw [sprinkledEvent_eq_independent]
    simp only [eventMass, Fintype.sum_prod_type, pairMass, slabPairMass, G]
  have hlog : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hpow (i : Fin (4 * (L / r) ^ 2)) :
      (1 / 4 : ℝ) ^ data.height i ≤ Real.exp (-c * r) := by
    calc
      _ = Real.exp (-Real.log 4 * (data.height i : ℝ)) := by
        rw [mul_comm, Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
        norm_num
      _ ≤ _ := Real.exp_le_exp.mpr (by
        have h := mul_le_mul_of_nonpos_left (data.height_ge i) (neg_nonpos.mpr hlog)
        convert h using 1
        dsimp [c]
        ring)
  have hrect (i : Fin (4 * (L / r) ^ 2)) :
      eventMass pairMass (data.failure i) ≤ (5 * r / h) * Real.exp (-c * r) :=
    (data.crossing_tail i).trans (mul_le_mul (data.width_le i) (hpow i) (by positivity) (by positivity))
  have hdiv : ((L / r : ℕ) : ℝ) * r ≤ L := by
    exact_mod_cast Nat.div_mul_le_self L r
  have hr₁ : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hh₁ : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hc : ((L / r : ℕ) : ℝ) ^ 2 * ((r : ℝ) / h) ≤ (L : ℝ) ^ 2 := by
    calc
      _ ≤ ((L / r : ℕ) : ℝ) ^ 2 * r := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hh₁)).mpr
        simpa using mul_le_mul_of_nonneg_left hh₁ (Nat.cast_nonneg r : (0 : ℝ) ≤ r)
      _ ≤ (((L / r : ℕ) : ℝ) * r) ^ 2 := by
        rw [mul_pow]
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        nlinarith only [mul_le_mul_of_nonneg_right hr₁ (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hdiv 2
  calc
    badNetworkMass q L k r hr hmesh ≤ eventMass pairMass (fun pair => ¬ good (pair.1 ∪ pair.2)) :=
      hpair ▸ hfs
    _ ≤ ∑ i, eventMass pairMass (data.failure i) :=
      eventMass_le_sum hμ Finset.univ _ _ (fun pair hp' => by
        obtain ⟨i, hi⟩ := data.cover pair.1 pair.2 hp'
        exact ⟨i, Finset.mem_univ _, hi⟩)
    _ ≤ ∑ _i : Fin (4 * (L / r) ^ 2), (5 * (r : ℝ) / h) * Real.exp (-c * r) :=
      Finset.sum_le_sum (fun i _ => hrect i)
    _ = (20 * (((L / r : ℕ) : ℝ) ^ 2 * ((r : ℝ) / h))) * Real.exp (-c * r) := by
      simp [Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num)) (by positivity)

omit [NeZero L] [NeZero n] in
/-- Sharp:lem:network given a fixed microscopic scale and rectangle certificates
at all the stated finite sizes. The conditional form exposes the remaining
construction of the marks, the local uniqueness input, and the planar geometry. -/
theorem admissibleTriple_of_fixed_scale_rectangles (k h r₀ : ℕ)
    (hk : 2 ≤ k) (hh : 0 < h) (hr₀ : 20 ≤ r₀) {p q σ : ℝ}
    (hp : 0 < p) (hq : q < 1) (hσ : 0 < σ) (hgap : 2 * σ ≤ q - p)
    (rectangles : ∀ (L r : ℕ) [NeZero L] (hr : 0 < r) (hmesh : 6 * r < L),
      r₀ ≤ r → Nonempty (NetworkRectangleData L k r h hr hmesh p σ)) :
    AdmissibleTriple q k (Real.log 4 / (50 * h)) r₀ := by
  have hlog : 0 < Real.log 4 := Real.log_pos (by norm_num)
  refine ⟨hk, by positivity, hr₀, fun L r hr hmesh hmin => ?_⟩
  let : NeZero L := ⟨(by omega : 0 < L).ne'⟩
  obtain ⟨data⟩ := rectangles L r hr hmesh hmin
  exact badNetworkMass_le_of_rectangles L k r h hr hmesh hh hp hq hσ hgap data

omit [NeZero n] in
/-- The local geometric inputs at one finite size. Each rectangle estimate
is derived from its conditional local bound and the planar alternative. -/
structure NetworkPlanarData (L k r h : ℕ) [NeZero L]
    (hr : 0 < r) (hmesh : 6 * r < L) (p σ : ℝ) where
  failure : Fin (4 * (L / r) ^ 2) → Finset (Edge L k) × Finset (Edge L k) → Prop
  width : Fin (4 * (L / r) ^ 2) → ℕ
  height : Fin (4 * (L / r) ^ 2) → ℕ
  width_le (i : Fin (4 * (L / r) ^ 2)) : (width i : ℝ) ≤ 5 * r / h
  height_ge (i : Fin (4 * (L / r) ^ 2)) : (r : ℝ) / (50 * h) ≤ height i
  localInput (i : Fin (4 * (L / r) ^ 2)) :
    LocalRectangleInput (slabPairMass L k p σ) (width i) (height i) (failure i)
  cover (ω γ : Finset (Edge L k)) :
    ¬ meshGoodNetwork L k r hr hmesh (ω ∪ γ) → ∃ i, failure i (ω, γ)

omit [NeZero L] [NeZero n] in
/-- The conditional network theorem in terms of actual local bad-site
probabilities, without assuming the rectangle probabilities. -/
theorem admissibleTriple_of_microscopic_planar_data (k h r₀ : ℕ)
    (hk : 2 ≤ k) (hh : 0 < h) (hr₀ : 20 ≤ r₀) {p q σ : ℝ}
    (hp : 0 < p) (hq : q < 1) (hσ : 0 < σ) (hgap : 2 * σ ≤ q - p)
    (rectangles : ∀ (L r : ℕ) [NeZero L] (hr : 0 < r) (hmesh : 6 * r < L),
      r₀ ≤ r → Nonempty (NetworkPlanarData L k r h hr hmesh p σ)) :
    AdmissibleTriple q k (Real.log 4 / (50 * h)) r₀ := by
  apply admissibleTriple_of_fixed_scale_rectangles k h r₀ hk hh hr₀ hp hq hσ hgap
  intro L r _ hr hmesh hmin
  obtain ⟨data⟩ := rectangles L r hr hmesh hmin
  have hp' : 0 ≤ p ∧ p ≤ 1 := ⟨hp.le, by linarith⟩
  have hσ' : 0 ≤ σ ∧ σ ≤ 1 := ⟨hσ.le, by linarith⟩
  refine ⟨⟨data.failure, data.width, data.height, data.width_le, data.height_ge, ?_, data.cover⟩⟩
  intro i
  exact (data.localInput i).failure_tail (slabPairMass_nonneg L k hp' hσ') (slabPairMass_sum L k hp' σ)

end
end PaperA.FK.SlabEnlargement
-/
-- P1 END PaperA.FKNetworkTail

-- P1 SOURCE PaperA.FKRectHalfBoxComparison block
/-
module

public import PaperA.FKRectHalfBoxContact

/-! Compare the actual half-space contact limits to the finite
incident-bond models with mixed or fully wired exterior conditions. -/

@[expose] public section
namespace PaperA.Ising.FreeLatticeBox

noncomputable section
open scoped Classical Topology
open Filter PaperA.Cubical PaperA.FK PaperA.Ising PaperA.FK.LocalArmDensity

variable {top : Axis → ℕ} {u : RectVertex top} {k : ℕ}

def rectIncidentIntoMixed (u : RectVertex top) {k : ℕ} (size : ∀ j, top j + 3 ≤ k) :
    (rectIncidentMixed top).Embedding (halfBoxMixedGraph k) :=
  (rectIncidentIntoHalfBox u size).collapseBoundary rectIncidentBase (halfBoxBase k)
    (rectIncidentIntoHalfBox_base u size)

private def halfBoxWiredRead (k : ℕ) (v : HalfBoxVertex k) : BoundaryVertex (halfBoxBoundary k) :=
  boundaryVertex (halfBoxBoundary k) (boundaryVertex (halfBoxBase k) v)

private theorem halfBoxWiredRead_free {v : HalfBoxVertex k} (hn : ¬ halfBoxBase k v)
    (hc : halfBoxCore k v) {w : HalfBoxVertex k} (eq : halfBoxWiredRead k w = halfBoxWiredRead k v) :
    w = v := by
  unfold halfBoxWiredRead at eq
  rw [boundaryVertex_eq_free hn,
    boundaryVertex_eq_free (show ¬ halfBoxBoundary k (.inr ⟨v,hn⟩) from not_not_intro hc)] at eq
  by_cases hw : halfBoxBase k w
  · rw [boundaryVertex_eq_wired hw,
      boundaryVertex_eq_wired (show halfBoxBoundary k (.inl ()) from trivial)] at eq
    cases eq
  · rw [boundaryVertex_eq_free hw] at eq
    by_cases cw : halfBoxCore k w
    · rw [boundaryVertex_eq_free (show ¬ halfBoxBoundary k (.inr ⟨w,hw⟩) from not_not_intro cw)] at eq
      exact congrArg Subtype.val (Sum.inr.inj (congrArg Subtype.val (Sum.inr.inj eq)))
    · rw [boundaryVertex_eq_wired (show halfBoxBoundary k (.inr ⟨w,hw⟩) from cw)] at eq
      cases eq

def rectIncidentIntoWired (u : RectVertex top) {k : ℕ} (size : ∀ j, top j + 3 ≤ k) :
    (rectIncidentMixed top).Embedding (halfBoxWiredGraph k) := by
  let i := rectIncidentIntoMixed u size
  have free (v : {v : RectVertex top ⊕ RectIncidentLeaf top // ¬ rectIncidentBase v}) :
      ¬ halfBoxBoundary k (i.vertex (.inr v)) := by
    change ¬ ¬ halfBoxCore k ((rectPaddedIntoHalfBox u size).vertex (rectIncidentVertex top v.val))
    exact not_not_intro (rectPaddedIntoHalfBox_core u size _)
  have hub : halfBoxBoundary k (i.vertex (.inl ())) := trivial
  refine ⟨⟨boundaryVertex (halfBoxBoundary k) ∘ i.vertex,?_⟩,i.edge,?_,?_⟩
  · intro a b eq
    change boundaryVertex (halfBoxBoundary k) (i.vertex a) =
      boundaryVertex (halfBoxBoundary k) (i.vertex b) at eq
    rcases a with a | a <;> rcases b with b | b
    · cases a
      cases b
      rfl
    · cases a
      rw [boundaryVertex_eq_wired hub,boundaryVertex_eq_free (free b)] at eq
      cases eq
    · cases b
      rw [boundaryVertex_eq_free (free a),boundaryVertex_eq_wired hub] at eq
      cases eq
    · rw [boundaryVertex_eq_free (free a),boundaryVertex_eq_free (free b)] at eq
      exact i.vertex.injective (congrArg Subtype.val (Sum.inr.inj eq))
  · intro e
    exact congrArg (boundaryVertex (halfBoxBoundary k)) (i.src_eq e)
  · intro e
    exact congrArg (boundaryVertex (halfBoxBoundary k)) (i.dst_eq e)

private def rectHalfBoxExposed (u : RectVertex top) (size : ∀ j, top j + 3 ≤ k)
    (w : BoundaryVertex (halfBoxBoundary k)) : Prop :=
  ¬ ∃ x, (rectIncidentIntoWired u size).vertex x = w ∧ ¬ rectIncidentBoundary x

private theorem rectHalfBoxExposed_compatible (u : RectVertex top) (size : ∀ j, top j + 3 ≤ k)
    (v : BoundaryVertex (rectIncidentBase (top := top))) :
    rectHalfBoxExposed u size ((rectIncidentIntoWired u size).vertex v) ↔ rectIncidentBoundary v := by
  let i := rectIncidentIntoWired u size
  constructor
  · intro h
    by_contra hb
    exact h ⟨v,rfl,hb⟩
  · intro hv
    rintro ⟨x,eq,hn⟩
    exact hn (i.vertex.injective eq ▸ hv)

private theorem rectHalfBoxExposed_edges (u : RectVertex top) (size : ∀ j, top j + 3 ≤ k)
    (e : HalfBoxBond k) (outside : e ∉ Set.range (rectIncidentIntoWired u size).edge) :
    rectHalfBoxExposed u size ((halfBoxWiredGraph k).src e) ∧
      rectHalfBoxExposed u size ((halfBoxWiredGraph k).dst e) := by
  let i := rectIncidentIntoWired u size
  have raw (w : HalfBoxVertex k) (hit : ∃ v, i.vertex v = halfBoxWiredRead k w ∧ ¬rectIncidentBoundary v) :
      ∃ x : RectVertex top, (rectIncidentIntoHalfBox u size).vertex (.inl x) = w := by
    obtain ⟨v,eq,hv⟩ := hit
    rcases v with v | ⟨x,hx⟩
    · exact (hv trivial).elim
    rcases x with x | a
    · let y := (rectIncidentIntoHalfBox u size).vertex (.inl x)
      have hn : ¬ halfBoxBase k y :=
        fun h => (rectIncidentIntoHalfBox_base u size (.inl x)).mp h
      have hc : halfBoxCore k y := rectPaddedIntoHalfBox_core u size _
      have form : i.vertex (.inr ⟨.inl x,hx⟩) = halfBoxWiredRead k y := by
        change boundaryVertex (halfBoxBoundary k) (.inr ⟨y,hn⟩) = _
        unfold halfBoxWiredRead
        rw [boundaryVertex_eq_free hn]
      rw [form] at eq
      exact ⟨x,(halfBoxWiredRead_free hn hc eq.symm).symm⟩
    · exact (hv trivial).elim
  constructor
  · intro hs
    obtain ⟨x,eq⟩ := raw ((halfBoxGraph k).src e) hs
    exact outside (rectIncidentIntoHalfBox_range_of_endpoint u size e x (Or.inl eq))
  · intro hd
    obtain ⟨x,eq⟩ := raw ((halfBoxGraph k).dst e) hd
    exact outside (rectIncidentIntoHalfBox_range_of_endpoint u size e x (Or.inr eq))

private theorem rectIncident_parameter (u : RectVertex top) (size : ∀ j, top j + 3 ≤ k)
    (β h : ℝ) :
    halfBoxParameter k (isingBondIntens β) (isingBondIntens (β*h)) ∘ (rectIncidentIntoHalfBox u size).edge =
      fun e => isingBondIntens (rectIncidentCouplings true β h e) := by
  let i := rectIncidentIntoHalfBox u size
  funext e
  have mark : i.edge e ∈ halfBoxFaceBonds k ↔
      rectIncidentBase ((rectIncidentGraph top).src e) ∨ rectIncidentBase ((rectIncidentGraph top).dst e) := by
    simp only [halfBoxFaceBonds,Finset.mem_filter,Finset.mem_univ,true_and,i.src_eq,i.dst_eq]
    exact or_congr (rectIncidentIntoHalfBox_base u size _) (rectIncidentIntoHalfBox_base u size _)
  change markedParameter (halfBoxFaceBonds k) (fun _ => isingBondIntens β) (isingBondIntens (β*h)) (i.edge e) = _
  simp only [markedParameter,mark]
  rcases e with e | a
  · simp [rectIncidentGraph,Graph.attachLeaves,rectIncidentBase,rectIncidentCouplings]
  · by_cases bot : rectBottomLeaf a <;> cases hl : a.lower <;>
      simp [rectIncidentGraph,Graph.attachLeaves,rectIncidentBase,rectIncidentCouplings,hl,bot]

private theorem rectIncidentCouplings_nonneg (full : Bool) {β h : ℝ} (hβ : 0 ≤ β) (hh : 0 ≤ h)
    (e : RectBond top ⊕ RectIncidentLeaf top) : 0 ≤ rectIncidentCouplings full β h e := by
  rcases e with e | a
  · exact hβ
  · by_cases bot : rectBottomLeaf a <;> cases full <;>
      simp [rectIncidentCouplings,bot,hβ,mul_nonneg hβ hh]

private theorem rectIncidentCouplings_le {β h : ℝ} (hβ : 0 ≤ β) (e : RectBond top ⊕ RectIncidentLeaf top) :
    rectIncidentCouplings false β h e ≤ rectIncidentCouplings true β h e := by
  rcases e with e | a
  · exact le_rfl
  · by_cases bottom : rectBottomLeaf a <;> simp [rectIncidentCouplings,bottom,hβ]

private theorem isingBondIntens_mono : Monotone isingBondIntens := by
  intro a b h
  unfold isingBondIntens
  exact sub_le_sub_left (Real.exp_le_exp.mpr (by linarith)) _

private theorem isingBondIntens_admissible {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ isingBondIntens x ∧ isingBondIntens x ≤ 1 := by
  unfold isingBondIntens
  exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)),sub_le_self _ (Real.exp_pos _).le⟩

/-- An arbitrary bottom contact in the free-sided rectangle is dominated by
the canonical contact in a large enough mixed half-box. -/
theorem rectIncidentMixed_contactOpen_le_halfBox (u : RectVertex top) (hu : (u (Fin.last 3)).val = 0)
    (size : ∀ j, top j + 3 ≤ k) (hk : 0 < k) {β h : ℝ} (hβ : 0 < β) (hh : 0 < h) :
    graphEvent (rectIncidentMixed top) (fun e => isingBondIntens (rectIncidentCouplings false β h e))
        (fun ω => rectBottomContact u hu ∈ ω) ≤
      graphEvent (halfBoxMixedGraph k) (halfBoxParameter k (isingBondIntens β) (isingBondIntens (β*h)))
        (fun ω => halfBoxContact hk ∈ ω) := by
  let e := rectBottomContact u hu
  let B (ω : Finset (RectBond top ⊕ RectIncidentLeaf top)) := e ∈ ω
  let p := halfBoxParameter k (isingBondIntens β) (isingBondIntens (β*h))
  let i := rectIncidentIntoMixed u size
  have hp : admissible p := markedParameter_admissible (halfBoxFaceBonds k)
    (fun _ => isingBondIntens_admissible hβ.le) (isingBondIntens_admissible (mul_nonneg hβ.le hh.le))
  have restricted := graphEvent_restrict_ge i hp B (fun _ _ h hw => h hw)
  have q : p ∘ i.edge = fun e => isingBondIntens (rectIncidentCouplings true β h e) :=
    rectIncident_parameter u size β h
  have ev : B ∘ i.restrict = (fun ω => halfBoxContact hk ∈ ω) := by
    funext ω
    change (e ∈ i.restrict ω) = _
    rw [i.mem_restrict]
    change ((rectIncidentIntoHalfBox u size).edge (rectBottomContact u hu) ∈ ω) = _
    rw [rectIncidentIntoHalfBox_contact u hu size hk]
  rw [q,ev] at restricted
  refine (fk_monotone (rectIncidentMixed top) ?_ ?_ ?_ B (fun _ _ h hx => h hx)).trans restricted
  · exact fun a => isingBondIntens_admissible (rectIncidentCouplings_nonneg false hβ.le hh.le a)
  · exact fun a => isingBondIntens_admissible (rectIncidentCouplings_nonneg true hβ.le hh.le a)
  · exact fun a => isingBondIntens_mono (rectIncidentCouplings_le hβ.le a)

/-- Conditioning the ambient exterior gives the opposite inequality after
all exterior neighbors of the rectangle are wired together. -/
theorem halfBoxWired_contactOpen_le_rectIncident (u : RectVertex top) (hu : (u (Fin.last 3)).val = 0)
    (size : ∀ j, top j + 3 ≤ k) (hk : 0 < k) {β h : ℝ} (hβ : 0 < β) (hh : 0 < h) :
    graphEvent (halfBoxWiredGraph k) (halfBoxParameter k (isingBondIntens β) (isingBondIntens (β*h)))
        (fun ω => halfBoxContact hk ∈ ω) ≤
      graphEvent (rectIncidentWired top) (fun e => isingBondIntens (rectIncidentCouplings true β h e))
        (fun ω => rectBottomContact u hu ∈ ω) := by
  let e := rectBottomContact u hu
  let B (ω : Finset (RectBond top ⊕ RectIncidentLeaf top)) := e ∈ ω
  let p := halfBoxParameter k (isingBondIntens β) (isingBondIntens (β*h))
  let i := rectIncidentIntoWired u size
  let P := rectHalfBoxExposed u size
  have hp (f : HalfBoxBond k) : 0 < p f ∧ p f < 1 := by
    by_cases on : f ∈ halfBoxFaceBonds k
    · simpa only [p,halfBoxParameter,markedParameter,on,ite_true] using isingBondIntens_mem (mul_pos hβ hh)
    · simpa only [p,halfBoxParameter,markedParameter,on,ite_false] using isingBondIntens_mem hβ
  have restricted := graphEvent_restrict_le_wired i hp rectIncidentBoundary P
    (rectHalfBoxExposed_compatible u size) (i.vertex (.inl ()))
    ((rectHalfBoxExposed_compatible u size _).mpr trivial) (rectHalfBoxExposed_edges u size)
    B (fun _ _ h hw => h hw)
  have q : p ∘ i.edge = fun e => isingBondIntens (rectIncidentCouplings true β h e) :=
    rectIncident_parameter u size β h
  have ev : B ∘ i.restrict = (fun ω => halfBoxContact hk ∈ ω) := by
    funext ω
    change (e ∈ i.restrict ω) = _
    rw [i.mem_restrict]
    change ((rectIncidentIntoHalfBox u size).edge (rectBottomContact u hu) ∈ ω) = _
    rw [rectIncidentIntoHalfBox_contact u hu size hk]
  rw [q,ev] at restricted
  exact restricted

end
end PaperA.Ising.FreeLatticeBox
-/
-- P1 END PaperA.FKRectHalfBoxComparison

-- P1 SOURCE PaperA.FKSlabCoarseEndpoints block
/-
module

public import PaperA.FKSlabCoarseRectangles

/-! Identification of the endpoint junction windows in the actual lifted corridor. -/

@[expose] public section
namespace PaperA.FK.SlabEnlargement

noncomputable section
open scoped Fin.NatCast
open PaperA.SlabNetworkFilms
variable {L h r : ℕ}

theorem fineFirst_period (hh : 0 < h) (hL : h ≤ L) (a : ℕ) :
    fineFirst L hh (a+L) = fineFirst L hh a + L/h := by
  let i := fineFirst L hh (a+L)
  have past : L/h ≤ i := by
    by_contra! less
    have e : fineLift L h (L/h) = L := by
      simpa [fineLift] using fineLift_period hh hL 0
    have span := (fineLift_span hh hL i (L/h-i)).1
    rw [Nat.add_sub_of_le less.le, e] at span
    have pos := Nat.mul_pos (Nat.sub_pos_of_lt less) hh
    have hit : a+L ≤ fineLift L h i := (fineFirst_bracket hh hL _).1
    omega
  apply Nat.le_antisymm
  · apply (fineFirst_le_iff hh hL ..).mpr
    rw [fineLift_period hh hL]
    exact Nat.add_le_add_right (fineFirst_bracket hh hL a).1 _
  · have eq : i-L/h+L/h = i := Nat.sub_add_cancel past
    have hit : a+L ≤ fineLift L h i := (fineFirst_bracket hh hL _).1
    rw [← eq, fineLift_period hh hL] at hit
    have le := (fineFirst_le_iff hh hL a (i-L/h)).mpr (by omega)
    change _ ≤ i
    omega

theorem fineCount_period (hh : 0 < h) (hL : h ≤ L) (a b : ℕ) :
    fineCount L hh (a+L) (b+L) = fineCount L hh a b := by
  unfold fineCount
  rw [show b+L+1 = (b+1)+L by omega, fineFirst_period hh hL, fineFirst_period hh hL]
  omega

/-- The extra circuit is needed exactly on the closing coarse edge. -/
def coarseTurn (L r : ℕ) (i : Fin (L/r)) : ℕ := if i.val+1 < L/r then 0 else 1

theorem coarse_endpoint_lift [NeZero (L/r)] (hr : 0 < r) (mesh : 6*r < L) (i : Fin (L/r)) :
    i.val*r + coarseFineGap L r hr mesh i =
      (i+1).val*r + coarseTurn L r i * L := by
  have hn : 1 < L/r := (Nat.le_div_iff_mul_le hr).mpr (by omega : 2*r ≤ L)
  have before : i.val*r ≤ L := (Nat.mul_le_mul_right r i.isLt.le).trans (Nat.div_mul_le_self L r)
  change i.val*r + ((if i.val+1 < L/r then (i.val+1)*r else L) -
    (if i.val < L/r then i.val*r else L)) = _
  rw [ite_eq_left i.isLt]
  by_cases next : i.val+1 < L/r
  · simp [next, coarseTurn, Fin.val_add_one_of_lt' next, Nat.add_mul]
  · have last : i.val+1 = L/r := by have := i.isLt; omega
    have one : (1 : Fin (L/r)).val = 1 := Fin.val_cast_of_lt hn
    have wrap : (i+1).val = 0 := by rw [Fin.val_add, one, last, Nat.mod_self]
    simp [next, coarseTurn, wrap, Nat.add_sub_of_le before]

/-- End junction starts at its canonical first index, plus exactly one fine
period on a closing edge; its count is unchanged there. -/
theorem coarse_endpoint_window [NeZero (L/r)] (hh : 0 < h) (hr : 0 < r) (hL : h ≤ L)
    (mesh : 6*r < L) (i : Fin (L/r)) :
    let gap := coarseFineGap L r hr mesh i
    let a := coarseFineLeft L r i + gap
    let b := coarseFineRight L r i gap
    fineFirst L hh a = fineFirst L hh (coarseFineLeft L r (i+1)) + coarseTurn L r i * (L/h) ∧
      fineCount L hh a b = coarseFineCount L r hh (i+1) 0 := by
  have eq := coarse_endpoint_lift hr mesh i
  have room : (r/10)/2 ≤ L := by omega
  dsimp only
  unfold coarseFineCount
  have lo : coarseFineLeft L r i + coarseFineGap L r hr mesh i =
      coarseFineLeft L r (i+1) + coarseTurn L r i * L := by
    unfold coarseFineLeft
    omega
  have hi : coarseFineRight L r i (coarseFineGap L r hr mesh i) =
      coarseFineRight L r (i+1) 0 + coarseTurn L r i * L := by
    unfold coarseFineRight
    omega
  rw [lo, hi]
  by_cases next : i.val+1 < L/r
  · simp [coarseTurn, next]
  · simp [coarseTurn, next, fineFirst_period hh hL, fineCount_period hh hL]

/-- The offset columns of the terminal junction embed in the full corridor.
All columns agree modulo the fine period with the neighboring junction. -/
theorem coarse_endpoint_columns [NeZero (L/r)] [NeZero (L/h)]
    (hh : 0 < h) (hr : 0 < r) (hL : h ≤ L) (mesh : 6*r < L) (i : Fin (L/r)) :
    let gap := coarseFineGap L r hr mesh i
    let a := coarseFineLeft L r i
    let offset := fineFirst L hh (a+gap) - fineFirst L hh a
    offset + coarseFineCount L r hh (i+1) 0 = coarseFineCount L r hh i gap ∧
      ∀ j : Fin (coarseFineCount L r hh (i+1) 0),
        ((fineFirst L hh a + offset + j.val : ℕ) : Fin (L/h)) =
          ((fineFirst L hh (coarseFineLeft L r (i+1)) + j.val : ℕ) : Fin (L/h)) := by
  let a := coarseFineLeft L r i
  let gap := coarseFineGap L r hr mesh i
  let b := coarseFineRight L r i gap
  have left : a+gap ≤ b := by dsimp [a,b,gap,coarseFineLeft,coarseFineRight]; omega
  have mono : fineFirst L hh a ≤ fineFirst L hh (a+gap) :=
    (fineFirst_le_iff hh hL ..).mpr ((Nat.le_add_right a gap).trans (fineFirst_bracket hh hL _).1)
  have en := coarse_endpoint_window hh hr hL mesh i
  change fineFirst L hh (a+gap) = _ ∧ fineCount L hh (a+gap) b = _ at en
  have e₁ := fineFirst_add_count hh hL (show a ≤ b+1 by omega)
  have e₂ := fineFirst_add_count hh hL (show a+gap ≤ b+1 by omega)
  dsimp only
  change (fineFirst L hh (a+gap)-fineFirst L hh a) + _ = fineCount L hh a b ∧ _
  constructor
  · omega
  · intro j
    have sum : fineFirst L hh a + (fineFirst L hh (a+gap)-fineFirst L hh a) + j.val =
        (fineFirst L hh (coarseFineLeft L r (i+1)) + j.val) + coarseTurn L r i * (L/h) := by omega
    change ((_ : ℕ) : Fin (L/h)) = _
    apply Fin.ext
    change (fineFirst L hh a + (fineFirst L hh (a+gap)-fineFirst L hh a) + j.val) % (L/h) = _
    rw [sum, Nat.add_mul_mod_self_right]
    rfl

end
end PaperA.FK.SlabEnlargement
-/
-- P1 END PaperA.FKSlabCoarseEndpoints

-- P1 SOURCE PaperA.FKSlabCoarseRectangles block
/-
module

public import PaperA.FKSlabFineIntervals

/-! Actual fine rectangles around coarse vertices and along coarse edges. -/

@[expose] public section
namespace PaperA.FK.SlabEnlargement

noncomputable section
open scoped Fin.NatCast
open PaperA.SlabNetworkFilms PaperA.FiniteBadEvents

variable {L h r : ℕ}

theorem fineCount_metric_bounds (hh : 0 < h) (hL : h ≤ L) {a b : ℕ} (hab : a ≤ b) :
    let N := fineCount L hh a b
    b + 1 ≤ a + 2*h + 2*(N*h) ∧ a + N*h ≤ b + 1 + 2*h := by
  let i := fineFirst L hh a
  let N := fineCount L hh a b
  have sp := fineLift_span hh hL i N
  have endeq : i+N = fineFirst L hh (b+1) := fineFirst_add_count hh hL (by omega)
  rw [endeq] at sp
  have l := fineFirst_bracket hh hL a
  have u := fineFirst_bracket hh hL (b+1)
  change a ≤ fineLift L h i ∧ _ at l
  change _ ∧ fineLift L h i < a+2*h at l
  have mul : N*(2*h) = 2*(N*h) := by ring
  dsimp only
  change b+1 ≤ a+2*h+2*(N*h) ∧ a+N*h ≤ b+1+2*h
  omega

/-- A junction uses gap zero; a corridor uses the actual forward coarse gap.
The extra period in the origin keeps both sides of the seam in natural coordinates. -/
def coarseFineLeft (L r : ℕ) {n : ℕ} (i : Fin n) : ℕ := L + i.val*r - (r/10)/2
def coarseFineRight (L r : ℕ) {n : ℕ} (i : Fin n) (gap : ℕ) : ℕ :=
  L + i.val*r + gap + (r/10)/2

def coarseFineGap (L r : ℕ) (hr : 0 < r) (mesh : 6*r < L) (i : Fin (L/r)) : ℕ :=
  (CirclePartition.atSpacing L r (Nat.div_pos (by omega) hr)).width i

def coarseFineCount (L r : ℕ) (hh : 0 < h) {n : ℕ} (i : Fin n) (gap : ℕ) : ℕ :=
  fineCount L hh (coarseFineLeft L r i) (coarseFineRight L r i gap)

/-- Paper constants for both axes, including the long periodic closing coarse edge. -/
theorem coarseFineCount_bounds (hh : 0 < h) (sizes : 100*h ≤ r) (mesh : 6*r < L)
    {n : ℕ} (i : Fin n) {gap : ℕ} (hg : gap < 2*r) :
    let N := coarseFineCount L r hh i gap
    0 < N ∧ N ≤ L/h ∧ r ≤ 50*(N*h) ∧ N*h ≤ 5*r := by
  let a := coarseFineLeft L r i
  let b := coarseFineRight L r i gap
  let N := fineCount L hh a b
  have len : b + 0 = a + gap + 2*((r/10)/2) := by
    dsimp [a,b,coarseFineLeft,coarseFineRight]
    omega
  have hab : a ≤ b := by omega
  have bounds := fineCount_metric_bounds hh (by omega : h ≤ L) hab
  change b+1 ≤ a+2*h+2*(N*h) ∧ a+N*h ≤ b+1+2*h at bounds
  have lower : r ≤ 50*(N*h) := by omega
  have pos : 0 < N := by
    by_contra! hz
    have eq : N = 0 := by omega
    rw [eq, Nat.zero_mul] at lower
    omega
  change 0 < N ∧ N ≤ L/h ∧ r ≤ 50*(N*h) ∧ N*h ≤ 5*r
  exact ⟨pos, fineCount_le_period hh (by omega) (by omega), lower, by omega⟩

theorem coarseFineGap_lt (hr : 0 < r) (mesh : 6*r < L) (i : Fin (L/r)) :
    coarseFineGap L r hr mesh i < 2*r :=
  (CirclePartition.atSpacing_width_bounds L r hr (Nat.div_pos (by omega) hr) i).2

/-- The rectangle is indexed by the two actual closed coordinate intervals.
Use two zero gaps for a junction, or one forward gap for a corridor. -/
def coarseFineRectangle [NeZero L] [NeZero (L/h)]
    (hh : 0 < h) (sizes : 100*h ≤ r) (mesh : 6*r < L)
    (u v : Fin (L/r)) {gx gy : ℕ} (hx : gx < 2*r) (hy : gy < 2*r) :
    RectangleSite (coarseFineCount L r hh u gx) (coarseFineCount L r hh v gy) ↪ SlabFineSite L h :=
  slabFineRectangle ((fineFirst L hh (coarseFineLeft L r u) : Fin (L/h)),
                     (fineFirst L hh (coarseFineLeft L r v) : Fin (L/h)))
    (coarseFineCount_bounds hh sizes mesh u hx).2.1
    (coarseFineCount_bounds hh sizes mesh v hy).2.1

theorem coarseFine_lift_mem (hh : 0 < h) (hL : h ≤ L) {n : ℕ}
    (i : Fin n) (gap : ℕ) (j : Fin (coarseFineCount L r hh i gap)) :
    let a := coarseFineLeft L r i
    let b := coarseFineRight L r i gap
    a ≤ fineLift L h (fineFirst L hh a + j.val) ∧ fineLift L h (fineFirst L hh a + j.val) ≤ b := by
  let a := coarseFineLeft L r i
  let b := coarseFineRight L r i gap
  have hab : a ≤ b+1 := by dsimp [a,b,coarseFineLeft,coarseFineRight]; omega
  apply (fineInterval_index_iff hh hL hab _).mp
  exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j.isLt _⟩

end
end PaperA.FK.SlabEnlargement
-/
-- P1 END PaperA.FKSlabCoarseRectangles

-- P1 SOURCE PaperA.FKSlabFineCharts block
/-
module

public import PaperA.FKSlabFineRectangle

/-! Compatible lattice coordinates for neighboring fine cubes, including at the seam. -/

@[expose] public section
namespace PaperA.FK.SlabEnlargement

noncomputable section
open scoped Classical Fin.NatCast
open PaperA.Cubical PaperA.Ising.FreeLatticeBox PaperA.FK.LocalArmDensity
open PaperA.NativeCellGap

variable {L h s : ℕ} [NeZero L]

def slabFineNearest [NeZero (L/h)] (u v : SlabFineSite L h) : Prop :=
  (u.1 = v.1 ∧ (u.2+1 = v.2 ∨ v.2+1 = u.2)) ∨
  (u.2 = v.2 ∧ (u.1+1 = v.1 ∨ v.1+1 = u.1))

/-- In the lattice chart centered at `d`, the point `q` represents
the other cube center `c`. Both normal coordinates remain centered. -/
def SlabCenterInChart (s : ℕ) (c d : Fin 2 → Fin L) (q : LiftedVertex) : Prop :=
  (∀ i, q (normalCoord i) = s) ∧
    ∀ i, c i + (s : Fin L) = d i + (q (tangentCoord i) : Fin L)

private theorem fineCenter_successor_offset [NeZero (L/h)] {i j : Fin (L/h)}
    (hh : 0 < h) (hL : h ≤ L) (hm : 1 < L/h) (next : i+1 = j) :
    ∃ d : ℕ, h ≤ d ∧ d < 2*h ∧
      ((h*j.val : ℕ) : Fin L) = ((h*i.val : ℕ) : Fin L) + (d : Fin L) := by
  by_cases inside : i.val+1 < L/h
  · have jval : j.val = i.val+1 := by rw [← next, Fin.val_add_one_of_lt' inside]
    refine ⟨h,le_rfl,by omega,?_⟩
    rw [jval, Nat.mul_add, Nat.mul_one, Nat.cast_add]
  · have last : i.val+1 = L/h := by have := i.isLt; omega
    have one : (1 : Fin (L/h)).val = 1 := Fin.val_cast_of_lt hm
    have jzero : j.val = 0 := by rw [← next, Fin.val_add, one, last, Nat.mod_self]
    let d := L-(L/h-1)*h
    have hd := slabFine_closingGap hh hL
    refine ⟨d,hd.1,hd.2,?_⟩
    have before : h*i.val ≤ L := calc
      _ ≤ h*(L/h) := Nat.mul_le_mul_left _ i.isLt.le
      _ ≤ _ := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self ..
    have finish : h*i.val+d = L := by
      have ii : i.val = L/h-1 := by omega
      have same : h*i.val = (L/h-1)*h := by rw [ii,Nat.mul_comm]
      dsimp [d]
      omega
    rw [jzero,Nat.mul_zero,Nat.cast_zero,← Nat.cast_add,finish,Fin.natCast_self]

set_option maxHeartbeats 1300000 in
/-- The actual neighboring centers can be lifted to a common chart with
distance at most `2h`, including for the closing fine-grid gap. -/
theorem slabFineNearest_has_chart [NeZero (L/h)] {u v : SlabFineSite L h}
    (fit : 2*s+1 < L) (hh : 0 < h) (hscale : 2*h ≤ s) (near : slabFineNearest u v) :
    ∃ q : LiftedVertex, SlabCenterInChart s (slabFineCenter u) (slabFineCenter v) q ∧
      fineCube q (2*h) (fun _ => s) := by
  have hL : h ≤ L := by omega
  have hm : 1 < L/h := (Nat.le_div_iff_mul_le hh).mpr (by omega : 2*h ≤ L)
  have indices (i : Fin 2) : slabFineIndex u i = slabFineIndex v i ∨
      slabFineIndex u i + 1 = slabFineIndex v i ∨ slabFineIndex v i+1 = slabFineIndex u i := by
    fin_cases i <;>
      rcases near with ⟨eq,step⟩ | ⟨eq,step⟩
    · exact Or.inl eq
    · exact Or.inr step
    · exact Or.inr step
    · exact Or.inl eq
  have axis (i : Fin 2) :
      ∃ q : ℕ, nearPort (2*h) q s ∧
        slabFineCenter u i + (s : Fin L) = slabFineCenter v i + (q : Fin L) := by
    rcases indices i with eq | uv | vu
    · refine ⟨s,⟨by omega,by omega⟩,?_⟩
      simp only [slabFineCenter,eq]
    · obtain ⟨d,_,hd,step⟩ := fineCenter_successor_offset hh hL hm uv
      change slabFineCenter v i = slabFineCenter u i+(d : Fin L) at step
      refine ⟨s-d,⟨by omega,by omega⟩,?_⟩
      rw [step,add_assoc,← Nat.cast_add,show d+(s-d) = s by omega]
    · obtain ⟨d,_,hd,step⟩ := fineCenter_successor_offset hh hL hm vu
      change slabFineCenter u i = slabFineCenter v i+(d : Fin L) at step
      refine ⟨d+s,⟨by omega,by omega⟩,?_⟩
      rw [step,add_assoc,← Nat.cast_add]
  choose q close shifts using axis
  let chart (a : Axis) := (slabAxisCode a).elim q (fun _ => s)
  refine ⟨chart, ⟨?_,?_⟩,?_⟩
  · intro i
    simp only [chart,normalCoord,Equiv.apply_symm_apply,Sum.elim_inr]
  · intro i
    simpa only [chart,tangentCoord,Equiv.apply_symm_apply,Sum.elim_inl] using shifts i
  · intro a
    cases e : slabAxisCode a with
    | inl i => simpa only [chart,e,Sum.elim_inl] using close i
    | inr i =>
      change nearPort (2*h) (chart a) s
      simp only [chart,e,Sum.elim_inr]
      exact ⟨by omega,by omega⟩

/-- Recenter a vertex in the other local cube. On the overlap, the
coordinate formula below needs neither truncation nor reduction. -/
def recenterSlabBox (q : LiftedVertex) (x : BoxVertex s) : BoxVertex s :=
  fun a => ⟨((x a).val+s-q a) % (2*s+1), Nat.mod_lt _ (by omega)⟩

theorem recenterSlabBox_val_add {q : LiftedVertex} {r : ℕ} {x : BoxVertex s}
    (hr : r ≤ s) (hx : fineCube q r (CubeCoord x)) (a : Axis) :
    (recenterSlabBox q x a).val + q a = (x a).val+s := by
  obtain ⟨lo,hi⟩ := hx a
  change (x a).val ≤ q a+r at lo
  change q a ≤ (x a).val+r at hi
  change ((x a).val+s-q a) % (2*s+1) +q a = (x a).val+s
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem recenterSlabBox_near {q : LiftedVertex} {r : ℕ} {x : BoxVertex s}
    (hr : r ≤ s) (hx : fineCube q r (CubeCoord x)) :
    fineCube (fun _ => s) r (CubeCoord (recenterSlabBox q x)) := by
  intro a
  have eq := recenterSlabBox_val_add hr hx a
  obtain ⟨lo,hi⟩ := hx a
  change (x a).val ≤ q a+r at lo
  change q a ≤ (x a).val+r at hi
  change (recenterSlabBox q x a).val ≤ s+r ∧ s ≤ (recenterSlabBox q x a).val+r
  omega

theorem recenterSlabBox_boundary {q : LiftedVertex} {r : ℕ} {x : BoxVertex s}
    (hr : r ≤ s) (hx : fineCubeBoundary q r (CubeCoord x)) :
    fineCubeBoundary (fun _ => s) r (CubeCoord (recenterSlabBox q x)) := by
  obtain ⟨a,side⟩ := hx.2
  have eq := recenterSlabBox_val_add hr hx.1 a
  change (x a).val = q a+r ∨ q a = (x a).val+r at side
  exact ⟨recenterSlabBox_near hr hx.1,a,by
    change (recenterSlabBox q x a).val = s+r ∨ s = (recenterSlabBox q x a).val+r
    omega⟩

private theorem castLE_eq_val_cast {m : ℕ} {z : Fin m} (fit : m ≤ L) :
    Fin.castLE fit z = (z.val : Fin L) := by
  apply Fin.ext
  rw [Fin.val_castLE, Fin.val_cast_of_lt (z.isLt.trans_le fit)]

set_option maxHeartbeats 1100000 in
/-- Recentered coordinates in the two local charts name the same actual
slab vertex, also when the tangent coordinate wraps. -/
theorem slabSamplingVertex_recenter (fit : 2*s+1 ≤ L) {c d : Fin 2 → Fin L}
    {q : LiftedVertex} (chart : SlabCenterInChart s c d q) {r : ℕ} (hr : r ≤ s)
    {x : BoxVertex s} (hx : fineCube q r (CubeCoord x)) :
    slabSamplingVertex fit c (recenterSlabBox q x) = slabSamplingVertex fit d x := by
  apply Prod.ext
  · funext i
    let a := tangentCoord i
    let u := (recenterSlabBox q x a).val
    let v := (x a).val
    change c i-(s : Fin L)+Fin.castLE fit (recenterSlabBox q x a) =
      d i-(s : Fin L)+Fin.castLE fit (x a)
    rw [castLE_eq_val_cast,castLE_eq_val_cast]
    change c i-(s : Fin L)+(u : Fin L) = d i-(s : Fin L)+(v : Fin L)
    have offset : (u : Fin L)+(q a : Fin L) = (v : Fin L)+(s : Fin L) := by
      rw [← Nat.cast_add, ← Nat.cast_add, recenterSlabBox_val_add hr hx a]
    apply add_right_cancel (b := (s : Fin L)+(s : Fin L))
    calc
      _ = (c i+(s : Fin L))+(u : Fin L) := by abel
      _ = (d i+(q a : Fin L))+(u : Fin L) := congrArg (· + (u : Fin L)) (chart.2 i)
      _ = d i+((u : Fin L)+(q a : Fin L)) := by abel
      _ = d i+((v : Fin L)+(s : Fin L)) := congrArg (d i + ·) offset
      _ = _ := by abel
  · funext i
    apply Fin.ext
    change (recenterSlabBox q x (normalCoord i)).val+1 = (x (normalCoord i)).val+1
    have eq := recenterSlabBox_val_add hr hx (normalCoord i)
    rw [chart.1 i] at eq
    omega

end
end PaperA.FK.SlabEnlargement
-/
-- P1 END PaperA.FKSlabFineCharts

-- P1 SOURCE PaperA.IsingRectIncidentSpin block
/-
module

public import PaperA.FKRectHalfBoxComparison
public import PaperA.IsingLayeredWettingFields

/-! The rectangular FK laws evaluated at a bottom bond agree with the
one-site field representation of the rectangle's spin model. -/

@[expose] public section
namespace PaperA.Ising.FreeLatticeBox

noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.Ising PaperA.Ising.StaticWinding PaperA.FK.LocalArmDensity

variable {top : Axis → ℕ}

abbrev RectIncidentBond (top : Axis → ℕ) := RectBond top ⊕ RectIncidentLeaf top

/-- Identify every exterior neighbor with one reference spin. -/
def rectRootGraph (top : Axis → ℕ) : Graph (Unit ⊕ RectVertex top) (RectIncidentBond top) where
  src
    | .inl e => .inr ((rectGraph top).src e)
    | .inr l => if l.lower then .inl () else .inr l.inside
  dst
    | .inl e => .inr ((rectGraph top).dst e)
    | .inr l => if l.lower then .inr l.inside else .inl ()

abbrev RectKeptBond (top : Axis → ℕ) := {e : RectIncidentBond top //
  match e with | .inl _ => True | .inr l => rectBottomLeaf l}

def rectRootKeptGraph (top : Axis → ℕ) : Graph (Unit ⊕ RectVertex top) (RectKeptBond top) :=
  ⟨fun e => (rectRootGraph top).src e.val, fun e => (rectRootGraph top).dst e.val⟩

private def rectKeptIntoRoot (top : Axis → ℕ) : (rectRootKeptGraph top).Embedding (rectRootGraph top) :=
  ⟨Function.Embedding.refl _,Function.Embedding.subtype _,fun _ => rfl,fun _ => rfl⟩

private def rectKeptIntoMixed (top : Axis → ℕ) :
    (rectRootKeptGraph top).Embedding (rectIncidentMixed top) := by
  let V : Unit ⊕ RectVertex top → BoundaryVertex (rectIncidentBase (top := top)) :=
    Sum.elim Sum.inl (fun u => .inr ⟨.inl u,by exact id⟩)
  have injective : Function.Injective V := by
    intro a b eq
    rcases a with a | a <;> rcases b with b | b
    · exact congrArg Sum.inl (Subsingleton.elim _ _)
    · cases eq
    · cases eq
    · exact congrArg Sum.inr (Sum.inl.inj (congrArg Subtype.val (Sum.inr.inj eq)))
  refine ⟨⟨V,injective⟩,Function.Embedding.subtype _,?_,?_⟩
  · rintro ⟨e,he⟩
    rcases e with e | l
    · change boundaryVertex rectIncidentBase (.inl ((rectGraph top).src e)) =
        V (.inr ((rectGraph top).src e))
      rw [boundaryVertex_eq_free (show ¬ rectIncidentBase (.inl ((rectGraph top).src e)) from id)]
      rfl
    · have h : rectBottomLeaf l := he
      change boundaryVertex rectIncidentBase ((rectIncidentGraph top).src (.inr l)) =
        V ((rectRootGraph top).src (.inr l))
      have form : (rectIncidentGraph top).src (.inr l) = .inr l := by
        simp [rectIncidentGraph,Graph.attachLeaves,h.2]
      rw [form,boundaryVertex_eq_wired (show rectIncidentBase (.inr l) from h)]
      simp only [rectRootGraph,h.2,ite_true,V,Sum.elim_inl]
  · rintro ⟨e,he⟩
    rcases e with e | l
    · change boundaryVertex rectIncidentBase (.inl ((rectGraph top).dst e)) =
        V (.inr ((rectGraph top).dst e))
      rw [boundaryVertex_eq_free (show ¬ rectIncidentBase (.inl ((rectGraph top).dst e)) from id)]
      rfl
    · have h : rectBottomLeaf l := he
      change boundaryVertex rectIncidentBase ((rectIncidentGraph top).dst (.inr l)) =
        V ((rectRootGraph top).dst (.inr l))
      have form : (rectIncidentGraph top).dst (.inr l) = .inl l.inside := by
        simp [rectIncidentGraph,Graph.attachLeaves,h.2]
      rw [form,boundaryVertex_eq_free (show ¬ rectIncidentBase (.inl l.inside) from id)]
      simp only [rectRootGraph,h.2,ite_true,V,Sum.elim_inr]

private def rectWiredVertexEquiv (top : Axis → ℕ) :
    (Unit ⊕ RectVertex top) ≃ BoundaryVertex (rectIncidentBoundary (top := top)) where
  toFun := Sum.elim Sum.inl (fun u => .inr ⟨.inr ⟨.inl u,by exact id⟩,by exact id⟩)
  invFun
    | .inl a => .inl a
    | .inr ⟨.inl _,h⟩ => False.elim (h trivial)
    | .inr ⟨.inr ⟨.inl u,_⟩,_⟩ => .inr u
    | .inr ⟨.inr ⟨.inr _,_⟩,h⟩ => False.elim (h trivial)
  left_inv := by rintro (a | u) <;> rfl
  right_inv := by
    rintro (a | ⟨v,hv⟩)
    · rfl
    rcases v with v | ⟨v,hv'⟩
    · exact (hv trivial).elim
    rcases v with u | l
    · rfl
    · exact (hv trivial).elim

private theorem rectWiredVertexRead (v : RectVertex top ⊕ RectIncidentLeaf top) :
    boundaryVertex rectIncidentBoundary (boundaryVertex rectIncidentBase v) =
      rectWiredVertexEquiv top (v.elim Sum.inr (fun _ => .inl ())) := by
  rcases v with v | l
  · rw [boundaryVertex_eq_free (show ¬ rectIncidentBase (.inl v) from id)]
    rw [boundaryVertex_eq_free (show ¬ rectIncidentBoundary (.inr _) from id)]
    rfl
  · by_cases bot : rectBottomLeaf l
    · rw [boundaryVertex_eq_wired (show rectIncidentBase (.inr l) from bot)]
      rw [boundaryVertex_eq_wired (show rectIncidentBoundary (.inl () : BoundaryVertex (rectIncidentBase (top := top))) from trivial)]
      rfl
    · rw [boundaryVertex_eq_free (show ¬ rectIncidentBase (.inr l) from bot)]
      rw [boundaryVertex_eq_wired (show rectIncidentBoundary (.inr ⟨.inr l,bot⟩) from trivial)]
      rfl

private def rectRootWiredRelabel (top : Axis → ℕ) :
    GraphRelabel (rectRootGraph top) (rectIncidentWired top) :=
  ⟨rectWiredVertexEquiv top,Equiv.refl _,fun e => Or.inl (by
    rcases e with e | l
    · exact ⟨rectWiredVertexRead (.inl ((rectGraph top).src e)),
        rectWiredVertexRead (.inl ((rectGraph top).dst e))⟩
    · cases hl : l.lower <;>
        simp only [rectIncidentWired,rectIncidentMixed,Graph.collapseBoundary,rectIncidentGraph,
          Graph.attachLeaves,rectWiredVertexRead,rectRootGraph,Equiv.refl_apply,
          hl,Bool.false_eq_true,ite_true,ite_false,Sum.elim_inl,Sum.elim_inr,and_self])⟩

def rectRootSpin (full : Bool) (u : RectVertex top) (β h : ℝ) : ℝ :=
  isingCorrelation (rectRootGraph top) (rectIncidentCouplings full β h) (.inl ()) (.inr u)

private theorem rectIncidentCouplings_nonneg_root (full : Bool) {β h : ℝ} (hβ : 0 ≤ β) (hh : 0 ≤ h)
    (e : RectIncidentBond top) : 0 ≤ rectIncidentCouplings full β h e := by
  rcases e with e | a
  · exact hβ
  · by_cases h : rectBottomLeaf a <;> cases full <;>
      simp [rectIncidentCouplings,h,hβ,mul_nonneg hβ hh]

private theorem rectRootContact_open (full : Bool) (u : RectVertex top)
    (hu : (u (Fin.last 3)).val = 0) {β h : ℝ} (hβ : 0 ≤ β) (hh : 0 ≤ h) :
    graphEvent (rectRootGraph top) (fun e => isingBondIntens (rectIncidentCouplings full β h e))
        (fun ω => rectBottomContact u hu ∈ ω) =
      isingBondIntens (β*h) * ((1+rectRootSpin full u β h)/2) := by
  have eq := graphEvent_occupied_eq_isingCorrelation (rectRootGraph top)
    (rectIncidentCouplings full β h) (rectIncidentCouplings_nonneg_root full hβ hh)
    (rectBottomContact u hu)
  change _ = _ at eq
  have mark : rectBottomLeaf (⟨Fin.last 3,true,u,by exact hu⟩ : RectIncidentLeaf top) := ⟨rfl,rfl⟩
  simpa only [isingBondIntens,rectBottomContact,rectIncidentCouplings,ite_eq_left mark,
    rectRootGraph,ite_true,rectRootSpin] using eq

theorem rectIncidentWired_contactOpen_eq_rootSpin (u : RectVertex top)
    (hu : (u (Fin.last 3)).val = 0) {β h : ℝ} (hβ : 0 ≤ β) (hh : 0 ≤ h) :
    graphEvent (rectIncidentWired top) (fun e => isingBondIntens (rectIncidentCouplings true β h e))
        (fun ω => rectBottomContact u hu ∈ ω) =
      isingBondIntens (β*h) * ((1+rectRootSpin true u β h)/2) := by
  exact ((rectRootWiredRelabel top).graphEvent_occupied_map _ (rectBottomContact u hu)).trans
    (rectRootContact_open true u hu hβ hh)

private theorem rectKept_restrict_parameter (u : RectVertex top) (hu : (u (Fin.last 3)).val = 0)
    (β h : ℝ) :
    graphEvent (rectIncidentMixed top) (fun e => isingBondIntens (rectIncidentCouplings false β h e))
        (fun ω => rectBottomContact u hu ∈ ω) =
      graphEvent (rectRootGraph top) (fun e => isingBondIntens (rectIncidentCouplings false β h e))
        (fun ω => rectBottomContact u hu ∈ ω) := by
  let e : RectKeptBond top := ⟨rectBottomContact u hu,rfl,rfl⟩
  let A (ω : Finset (RectKeptBond top)) := e ∈ ω
  let p (f : RectIncidentBond top) := isingBondIntens (rectIncidentCouplings false β h f)
  let i := rectKeptIntoMixed top
  let j := rectKeptIntoRoot top
  have outside (f : RectIncidentBond top) (h : f ∉ Set.range (Function.Embedding.subtype
      (fun a : RectIncidentBond top => match a with | .inl _ => True | .inr l => rectBottomLeaf l))) : p f = 0 := by
    rcases f with f | l
    · exact (h ⟨⟨.inl f,trivial⟩,rfl⟩).elim
    · have hbot : ¬ rectBottomLeaf l := fun yes => h ⟨⟨.inr l,yes⟩,rfl⟩
      simp [p,rectIncidentCouplings,hbot,isingBondIntens]
  have pi : i.closedParameter p = p := by
    funext f
    by_cases inR : f ∈ Set.range i.edge
    · simp [Graph.Embedding.closedParameter,inR]
    · simpa only [Graph.Embedding.closedParameter,inR,ite_false] using (outside f inR).symm
  have pj : j.closedParameter p = p := pi
  have lhs := graphEvent_closed_restrict i p A
  have rhs := graphEvent_closed_restrict j p A
  rw [pi] at lhs
  rw [pj] at rhs
  have ei : A ∘ i.restrict = (fun ω => rectBottomContact u hu ∈ ω) := by
    funext ω
    exact propext (i.mem_restrict _ _)
  have ej : A ∘ j.restrict = (fun ω => rectBottomContact u hu ∈ ω) := by
    funext ω
    exact propext (j.mem_restrict _ _)
  rw [ei] at lhs
  rw [ej] at rhs
  exact lhs.trans rhs.symm

theorem rectIncidentMixed_contactOpen_eq_rootSpin (u : RectVertex top)
    (hu : (u (Fin.last 3)).val = 0) {β h : ℝ} (hβ : 0 ≤ β) (hh : 0 ≤ h) :
    graphEvent (rectIncidentMixed top) (fun e => isingBondIntens (rectIncidentCouplings false β h e))
        (fun ω => rectBottomContact u hu ∈ ω) =
      isingBondIntens (β*h) * ((1+rectRootSpin false u β h)/2) :=
  (rectKept_restrict_parameter u hu β h).trans (rectRootContact_open false u hu hβ hh)

end
end PaperA.Ising.FreeLatticeBox
-/
-- P1 END PaperA.IsingRectIncidentSpin

-- P1 SOURCE PaperA.IsingTwoFaceAffineResponse block
/-
module

public import PaperA.IsingTwoFaceGinibre
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The response of the two-face partition ratio to a field supported on
selected bonds, with all other interactions held fixed. -/

@[expose] public section
namespace PaperA.Ising

noncomputable section
open scoped BigOperators Classical
open PaperA.FK

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Fixed couplings together with a linear field profile on the edges. -/
def isingAffineCouplings (K J : E → ℝ) (h : ℝ) : E → ℝ :=
  fun e => K e + h * J e

/-- Aligned over opposite fixed-boundary log-partition ratio. -/
def isingTwoFaceLogRatio (G : Graph V E) (K : E → ℝ) (u v : V) : ℝ :=
  Real.log (isingTwoFacePartition G K u v 0 0) -
    Real.log (isingTwoFacePartition G K u v 0 1)

omit [Fintype V] in
theorem isingWeight_affine (G : Graph V E) (K J : E → ℝ) (h : ℝ) (s : Bits V) :
    isingWeight G (isingAffineCouplings K J h) s =
      isingWeight G K s *
        Real.exp (h * ∑ e, J e * spinSign (s (G.src e) + s (G.dst e))) := by
  simp only [isingWeight, isingAffineCouplings, Finset.mul_sum, add_mul, mul_assoc,
    Finset.sum_add_distrib, Real.exp_add]

private theorem hasDerivAt_log_isingTwoFacePartition_affine (G : Graph V E) (K J : E → ℝ)
    {u v : V} (hne : u ≠ v) (b : Bit) (h : ℝ) :
    HasDerivAt (fun t => Real.log (isingTwoFacePartition G (isingAffineCouplings K J t) u v 0 b))
      (∑ e, J e * isingTwoFaceEdgeExpectation G (isingAffineCouplings K J h) u v 0 b e) h := by
  let W (t : ℝ) (s : Bits V) := isingWeight G (isingAffineCouplings K J t) s
  let score (s : Bits V) := ∑ e, J e * spinSign (s (G.src e) + s (G.dst e))
  let Z (t : ℝ) := isingTwoFacePartition G (isingAffineCouplings K J t) u v 0 b
  let dZ := ∑ s : Bits V, if s u = 0 ∧ s v = b then W h s * score s else 0
  have derivative (s : Bits V) : HasDerivAt (fun t => W t s) (W h s * score s) h := by
    have eq (t : ℝ) : W t s = isingWeight G K s * Real.exp (t * score s) :=
      isingWeight_affine G K J t s
    simp only [eq]
    have expDeriv := ((hasDerivAt_id h).mul_const (score s)).exp
    convert expDeriv.const_mul (isingWeight G K s) using 1 <;> simp only [id_eq, one_mul] <;> ring
  have total : HasDerivAt Z dZ h := by
    apply HasDerivAt.fun_sum
    intro s _
    by_cases hs : s u = 0 ∧ s v = b
    · simpa only [ite_eq_left hs] using derivative s
    · simpa only [ite_eq_right hs] using hasDerivAt_const h (0 : ℝ)
  have terms (s : Bits V) :
      (if s u = 0 ∧ s v = b then W h s * score s else 0) =
        ∑ e, J e * (if s u = 0 ∧ s v = b then
          spinSign (s (G.src e) + s (G.dst e)) * W h s else 0) := by
    by_cases hs : s u = 0 ∧ s v = b
    · simp only [ite_eq_left hs, score, Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ => by ring
    · simp [hs]
  have ratio : dZ / Z h =
      ∑ e, J e * isingTwoFaceEdgeExpectation G (isingAffineCouplings K J h) u v 0 b e := by
    unfold dZ
    simp_rw [terms]
    rw [Finset.sum_comm, Finset.sum_div]
    simp only [← Finset.mul_sum, isingTwoFaceEdgeExpectation, W, Z, mul_div_assoc]
  have deriv := total.log (isingTwoFacePartition_pos G _ hne 0 b).ne'
  rwa [ratio] at deriv

theorem hasDerivAt_isingTwoFaceLogRatio_affine (G : Graph V E) (K J : E → ℝ)
    {u v : V} (hne : u ≠ v) (h : ℝ) :
    HasDerivAt (fun t => isingTwoFaceLogRatio G (isingAffineCouplings K J t) u v)
      (∑ e, J e *
        (isingTwoFaceEdgeExpectation G (isingAffineCouplings K J h) u v 0 0 e -
          isingTwoFaceEdgeExpectation G (isingAffineCouplings K J h) u v 0 1 e)) h := by
  have d := (hasDerivAt_log_isingTwoFacePartition_affine G K J hne 0 h).sub
    (hasDerivAt_log_isingTwoFacePartition_affine G K J hne 1 h)
  simp only [← Finset.sum_sub_distrib, ← mul_sub] at d
  exact d

theorem isingTwoFaceLogRatio_affine_monotoneOn (G : Graph V E) (K J : E → ℝ)
    {u v : V} (hne : u ≠ v) (hK : ∀ e, 0 ≤ K e) (hJ : ∀ e, 0 ≤ J e) :
    MonotoneOn (fun h => isingTwoFaceLogRatio G (isingAffineCouplings K J h) u v)
      (Set.Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
  · exact fun h _ => (hasDerivAt_isingTwoFaceLogRatio_affine G K J hne h).continuousAt.continuousWithinAt
  · exact fun h _ => (hasDerivAt_isingTwoFaceLogRatio_affine G K J hne h).differentiableAt.differentiableWithinAt
  · intro h hh
    have h₀ : 0 ≤ h := interior_subset hh
    have coupling (e : E) : 0 ≤ isingAffineCouplings K J h e :=
      add_nonneg (hK e) (mul_nonneg h₀ (hJ e))
    rw [(hasDerivAt_isingTwoFaceLogRatio_affine G K J hne h).deriv]
    apply Finset.sum_nonneg
    intro e _
    exact mul_nonneg (hJ e) (sub_nonneg.mpr
      (isingTwoFaceEdgeExpectation_opposite_le_aligned G _ coupling hne e))

end
end PaperA.Ising
-/
-- P1 END PaperA.IsingTwoFaceAffineResponse

-- P1 SOURCE PaperA.IsingTwoFacePinning block
/-
module

public import PaperA.IsingTwoFaceAffineResponse
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Order.Filter.AtTopBot.Field
public import Mathlib.Topology.Order.OrderClosed

/-! Sending nonnegative bonds to infinite strength pins their endpoint spins
to agreement. The common diverging factor cancels in the boundary ratio. -/

@[expose] public section
namespace PaperA.Ising

noncomputable section
open scoped BigOperators Classical Topology
open Filter PaperA.FK

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Every edge carrying a positive field has aligned endpoints. -/
def isingAlignedOnField (G : Graph V E) (J : E → ℝ) (s : Bits V) : Prop :=
  ∀ e, 0 < J e → s (G.src e) = s (G.dst e)

/-- Partition function after the field-carrying bonds are pinned. The
remaining weight uses only the original couplings. -/
def isingTwoFacePinnedPartition (G : Graph V E) (K J : E → ℝ) (u v : V) (b : Bit) : ℝ :=
  ∑ s : Bits V, if (s u = 0 ∧ s v = b) ∧ isingAlignedOnField G J s then isingWeight G K s else 0

theorem isingTwoFacePinnedPartition_pos (G : Graph V E) (K J : E → ℝ) (u v : V) (b : Bit)
    (witness : ∃ s : Bits V, (s u = 0 ∧ s v = b) ∧ isingAlignedOnField G J s) :
    0 < isingTwoFacePinnedPartition G K J u v b := by
  obtain ⟨s,hs⟩ := witness
  apply Finset.sum_pos'
  · intro t _
    split
    · exact (Real.exp_pos _).le
    · exact le_rfl
  · exact ⟨s,Finset.mem_univ _,by rw [ite_eq_left hs]; exact Real.exp_pos _⟩

private def fieldDeficit (G : Graph V E) (J : E → ℝ) (s : Bits V) : ℝ :=
  ∑ e, if s (G.src e) = s (G.dst e) then 0 else 2 * J e

omit [Fintype V] in
private theorem normalized_isingWeight_affine (G : Graph V E) (K J : E → ℝ) (h : ℝ) (s : Bits V) :
    Real.exp (-h * ∑ e, J e) * isingWeight G (isingAffineCouplings K J h) s =
      isingWeight G K s * Real.exp (-(h * fieldDeficit G J s)) := by
  rw [isingWeight_affine, mul_left_comm, ← Real.exp_add]
  congr 2
  have score : (∑ e, J e * spinSign (s (G.src e) + s (G.dst e))) -
      (∑ e, J e) = -(fieldDeficit G J s) := by
    unfold fieldDeficit
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro e _
    let a := s (G.src e)
    let b := s (G.dst e)
    change J e * spinSign (a+b) - J e = -(if a = b then 0 else 2*J e)
    rcases StaticWinding.bit_eq_zero_or_one a with ha | ha <;>
      rcases StaticWinding.bit_eq_zero_or_one b with hb | hb <;>
      simp [ha,hb,ZModModule.add_self] <;> ring
  calc
    -h * (∑ e, J e) + h * ∑ e, J e * spinSign (s (G.src e) + s (G.dst e)) =
        h * ((∑ e, J e * spinSign (s (G.src e) + s (G.dst e))) - ∑ e, J e) := by ring
    _ = _ := by rw [score]; ring

omit [Fintype V] in
private theorem fieldDeficit_eq_zero_of_aligned (G : Graph V E) (J : E → ℝ)
    (hJ : ∀ e, 0 ≤ J e) {s : Bits V} (hs : isingAlignedOnField G J s) :
    fieldDeficit G J s = 0 := by
  unfold fieldDeficit
  apply Finset.sum_eq_zero
  intro e _
  by_cases h : s (G.src e) = s (G.dst e)
  · simp [h]
  · have eq : J e = 0 := le_antisymm (le_of_not_gt (fun hp => h (hs e hp))) (hJ e)
    simp [h,eq]

omit [Fintype V] in
private theorem fieldDeficit_pos_of_not_aligned (G : Graph V E) (J : E → ℝ)
    (hJ : ∀ e, 0 ≤ J e) {s : Bits V} (hs : ¬isingAlignedOnField G J s) :
    0 < fieldDeficit G J s := by
  unfold isingAlignedOnField at hs
  push Not at hs
  obtain ⟨e,he,hne⟩ := hs
  apply Finset.sum_pos'
  · intro i _
    exact ite_nonneg le_rfl (mul_nonneg (by norm_num) (hJ i))
  · exact ⟨e, Finset.mem_univ _, by rw [ite_eq_right hne]; positivity⟩

theorem tendsto_isingTwoFacePartition_normalized_affine (G : Graph V E) (K J : E → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (u v : V) (b : Bit) :
    Tendsto (fun h => Real.exp (-h * ∑ e, J e) *
      isingTwoFacePartition G (isingAffineCouplings K J h) u v 0 b) atTop
      (𝓝 (isingTwoFacePinnedPartition G K J u v b)) := by
  have term (s : Bits V) :
      Tendsto (fun h : ℝ => if s u = 0 ∧ s v = b then
        isingWeight G K s * Real.exp (-(h * fieldDeficit G J s)) else 0) atTop
        (𝓝 (if (s u = 0 ∧ s v = b) ∧ isingAlignedOnField G J s then isingWeight G K s else 0)) := by
    by_cases hface : s u = 0 ∧ s v = b
    · by_cases hs : isingAlignedOnField G J s
      · simpa only [hface, hs, and_self, ite_true, fieldDeficit_eq_zero_of_aligned G J hJ hs,
          mul_zero, neg_zero, Real.exp_zero, mul_one] using tendsto_const_nhds
      · have d : 0 < fieldDeficit G J s := fieldDeficit_pos_of_not_aligned G J hJ hs
        have decay := Real.tendsto_exp_neg_atTop_nhds_zero.comp
          ((tendsto_mul_const_atTop_of_pos d).2 (tendsto_id (α := ℝ)))
        simpa only [hface, hs, true_and, ite_true, ite_false, mul_zero, Function.comp_apply,
          id_eq] using (tendsto_const_nhds.mul decay :
            Tendsto (fun h => isingWeight G K s * Real.exp (-(h * fieldDeficit G J s)))
              atTop (𝓝 (isingWeight G K s * 0)))
    · simpa only [hface, false_and, ite_false] using tendsto_const_nhds
  have normalize (h : ℝ) : Real.exp (-h * ∑ e, J e) *
      isingTwoFacePartition G (isingAffineCouplings K J h) u v 0 b =
      ∑ s : Bits V, if s u = 0 ∧ s v = b then
        isingWeight G K s * Real.exp (-(h * fieldDeficit G J s)) else 0 := by
    rw [isingTwoFacePartition, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    by_cases hs : s u = 0 ∧ s v = b
    · simp only [ite_eq_left hs, normalized_isingWeight_affine]
    · simp only [ite_eq_right hs, mul_zero]
  simp_rw [normalize, isingTwoFacePinnedPartition]
  exact tendsto_finsetSum _ (fun s _ => term s)

/-- After the common normalization cancels, the boundary log ratio
converges to the same ratio in the pinned model. -/
theorem tendsto_isingTwoFaceLogRatio_affine (G : Graph V E) (K J : E → ℝ) (hJ : ∀ e, 0 ≤ J e)
    {u v : V} (hne : u ≠ v)
    (witness : ∀ b : Bit, ∃ s : Bits V, (s u = 0 ∧ s v = b) ∧ isingAlignedOnField G J s) :
    Tendsto (fun h => isingTwoFaceLogRatio G (isingAffineCouplings K J h) u v) atTop
      (𝓝 (Real.log (isingTwoFacePinnedPartition G K J u v 0) -
        Real.log (isingTwoFacePinnedPartition G K J u v 1))) := by
  have one (b : Bit) := (tendsto_isingTwoFacePartition_normalized_affine G K J hJ u v b).log
    (isingTwoFacePinnedPartition_pos G K J u v b (witness b)).ne'
  convert (one 0).sub (one 1) using 1
  funext h
  simp only [isingTwoFaceLogRatio, Real.log_mul (Real.exp_ne_zero _)
    (isingTwoFacePartition_pos G _ hne 0 _).ne']
  ring

theorem isingTwoFaceLogRatio_affine_le_pinned (G : Graph V E) (K J : E → ℝ)
    {u v : V} (hne : u ≠ v) (hK : ∀ e, 0 ≤ K e) (hJ : ∀ e, 0 ≤ J e)
    (witness : ∀ b : Bit, ∃ s : Bits V, (s u = 0 ∧ s v = b) ∧ isingAlignedOnField G J s)
    {h : ℝ} (hh : 0 ≤ h) :
    isingTwoFaceLogRatio G (isingAffineCouplings K J h) u v ≤
      Real.log (isingTwoFacePinnedPartition G K J u v 0) -
        Real.log (isingTwoFacePinnedPartition G K J u v 1) := by
  apply ge_of_tendsto (tendsto_isingTwoFaceLogRatio_affine G K J hJ hne witness)
  filter_upwards [eventually_ge_atTop h] with t ht
  exact isingTwoFaceLogRatio_affine_monotoneOn G K J hne hK hJ hh (hh.trans ht) ht

end
end PaperA.Ising
-/
-- P1 END PaperA.IsingTwoFacePinning

-- P1 SOURCE PaperA.NativeStrictHotFiberGap block
/-
module

public import PaperA.SlabFineStrictHotVerified
public import PaperA.PauliSlabKilledBridge
public import PaperA.NativeAllDecoder
public import PaperA.RelayNativeSystem

/-! The strict-hot logical-fiber constant and its operational consequence
for the canonical thermal encoder (VI.4). -/

@[expose] public section
namespace PaperA.NativeCellGap

noncomputable section
open scoped ENNReal Matrix
open PaperA.FK.SlabEnlargement PaperA.Ising.Xi PaperA.LogicalFiber
open PaperA.PauliSlabScan PaperA.PauliCommonDeadline PaperA.PauliQuotient
open PaperA.CompletePauliLift PaperA.Relay PaperA.NativePauli PaperA.NativeCheckAlgebra PaperA.NativeDavies
open PaperA.ThermalFrame PaperA.ThermalFrameBridge PaperA.AllDecoderConverse PaperA.Targets

/-- The network triple and cell size give the paper's (A_K) and (r_K)
before the period, attempt rate, coherent part, and tolerance are chosen. -/
theorem native_strict_hot_heat_bath_fiber_gap {w : ℝ} (hw : 0 < w)
    (hot : w < plusCriticalPenalty) :
    ∃ (k ell rMin : ℕ) (c : ℝ),
      AdmissibleTriple (2 * Real.exp (-w) / (1 + Real.exp (-w))) k c rMin ∧
      ∃ L₀ : ℕ,
        let A := 2 * filmGammaConstant k w / cellCoercivityConstant w (4 * (ell+1)^2 * k^2)
        let r := filmGammaExponent k w c
        0 < A ∧ 0 ≤ r ∧
        ∀ L ≥ L₀, ∀ [NeZero L], ∃ hL : 5 ≤ L,
          ∀ γ (hγ : 0 < γ),
            (∀ f : PauliClass L → ℝ, logicalAverage hL f = 0 →
              polynomialFiberGap L γ A r * weightedNormSq hL (fun _ => w) (fun _ => w) f ≤
                dirichletForm hL (fun _ => w) (fun _ => w) (referenceRelayRates γ hγ).rate f) ∧
            (∀ (HLS : NativeOperator L), HLS ∈ nativeStabilizerAlgebra hL → HLSᴴ = HLS →
              ∀ (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ), Vᴴ * V = 1 →
                nativeSyndromeProjector hL zeroSyndrome * V = V →
                ∀ ε, admissible ε →
                  lifetime (fun t => optimalDecoderError 64
                    (encodedEvolution hL (fun _ => w) (fun _ => w) (referenceRelayRates γ hγ).rate HLS
                      (canonicalR1BFullData hL) V t)) ε ≤
                    ENNReal.ofReal ((2*A/γ) * (L : ℝ)^r *
                      Real.log (Real.sqrt 4095 / (replacementThreshold - ε)))) := by
  obtain ⟨k, ell, rMin, c, hk, triple, L₀, killed⟩ := exists_strictHot_killed hw hot
  let A := 2 * filmGammaConstant k w / cellCoercivityConstant w (4 * (ell+1)^2 * k^2)
  let r := filmGammaExponent k w c
  have constants : 0 < A ∧ 0 ≤ r := by
    let L := L₀ + 5
    let : NeZero L := ⟨by dsimp [L]; omega⟩
    obtain ⟨_, _, _, _, hA, hr, _⟩ := killed L (by dsimp [L]; omega)
    exact ⟨hA, hr⟩
  refine ⟨k, ell, rMin, c, triple, L₀, constants.1, constants.2, ?_⟩
  intro L above inst
  obtain ⟨g, hL, hkL, _, _, _, kill⟩ := killed L above
  refine ⟨hL, ?_⟩
  intro γ hγ
  let rateTable := referenceRelayRates (L := L) γ hγ
  let gap := polynomialFiberGap L γ A r
  have hSize : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hPower : 0 < (L : ℝ)^r := Real.rpow_pos_of_pos hSize _
  have hGapPos : 0 < gap := by dsimp [gap, polynomialFiberGap]; positivity [constants.1]
  have hGap (f : PauliClass L → ℝ) (hf : logicalAverage hL f = 0) :
      gap * weightedNormSq hL (fun _ => w) (fun _ => w) f ≤
        dirichletForm hL (fun _ => w) (fun _ => w) rateTable.rate f := by
    change gap * PaperA.PauliGibbs.pauliWeightedNormSq hL w f ≤
      PaperA.PauliFiberDecay.pauliDirichletForm hL w γ f
    have bound := pauliFiberGap_of_physicalKilled hL hk hkL _ g.mesh_pos g.mesh_short w γ
      (γ / (A * (L : ℝ)^r)) hw.le hγ.le (fun j f => kill j γ hγ.le f) f hf
    have half : gap = (γ / (A * (L : ℝ)^r)) / 2 := by
      dsimp [gap, polynomialFiberGap]
      rw [div_div]
      ring
    simpa only [half] using bound
  refine ⟨hGap, ?_⟩
  intro HLS ha hs V hV hCode ε hε
  have bound := native_optimalLifetime_le_of_fiberGap hL (fun _ => w) (fun _ => w) rateTable.rate
    rateTable.rate_nonneg rateTable.kms HLS ha hs (canonicalR1BFullData hL) V hV hCode
    gap hGapPos hGap ε hε.1 hε.2
  refine bound.trans_eq (congrArg ENNReal.ofReal ?_)
  let logFactor := Real.log (Real.sqrt 4095 / (replacementThreshold - ε))
  change logFactor / gap = (2*A/γ) * (L : ℝ)^r * logFactor
  dsimp only [gap, polynomialFiberGap]
  field_simp [hγ.ne', constants.1.ne', hPower.ne']

end
end PaperA.NativeCellGap
-/
-- P1 END PaperA.NativeStrictHotFiberGap

-- P1 SOURCE PaperA.SlabCellHotMesh block
/-
module

public import PaperA.SlabCellPartition
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The integer logarithmic mesh of Appendix U and the resulting
killed-form comparison from a projected bound in each physical slab. -/

@[expose] public section
namespace PaperA.NativeCellGap

noncomputable section
open Filter PaperA.PauliSlabPotential PaperA.PauliSlabScan PaperA.PauliKilledReduction
open PaperA.ThermalFrame PaperA.ThermalDynamics

/-- The logarithmic mesh obeys all mesh-size restrictions for every large
integer, including the minimum scale of the chosen network triple. -/
theorem exists_logarithmicMesh_sizes (c : ℝ) (hc : 0 < c) (r₀ : ℕ) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀,
      max 20 r₀ ≤ ⌈(4 / c) * Real.log (L : ℝ)⌉₊ ∧
        6 * ⌈(4 / c) * Real.log (L : ℝ)⌉₊ < L := by
  let a : ℝ := 4 / c
  have ha : 0 < a := by dsimp [a]; positivity
  have hcast : Tendsto (fun L : ℕ => (L : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun L : ℕ => Real.log (L : ℝ)) atTop atTop := Real.tendsto_log_atTop.comp hcast
  have hlarge : ∀ᶠ L : ℕ in atTop, (↑(max 20 r₀) : ℝ) ≤ a * Real.log (L : ℝ) :=
    (hlog.const_mul_atTop ha).eventually_ge_atTop _
  have hsmall := (Real.isLittleO_log_id_atTop.comp_tendsto hcast).bound
    (show 0 < 1 / (12 * a) by positivity)
  apply eventually_atTop.1
  filter_upwards [hlarge, hsmall, eventually_ge_atTop (13 : ℕ)] with L hmin hmax hL
  have hL' : (13 : ℝ) ≤ L := by exact_mod_cast hL
  have hlog₀ : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by linarith)
  constructor
  · have h := hmin.trans (Nat.le_ceil (a * Real.log (L : ℝ)))
    exact_mod_cast h
  · have hceil := Nat.ceil_lt_add_one (mul_nonneg ha.le hlog₀)
    change ‖Real.log (L : ℝ)‖ ≤ (1 / (12 * a)) * ‖(L : ℝ)‖ at hmax
    rw [Real.norm_of_nonneg hlog₀, Real.norm_of_nonneg (by positivity : 0 ≤ (L : ℝ)),
      div_mul_eq_mul_div, one_mul] at hmax
    have hlogL := (le_div_iff₀ (by positivity : 0 < 12 * a)).1 hmax
    have hlogL' : 12 * (a * Real.log (L : ℝ)) ≤ (L : ℝ) := by
      convert hlogL using 1
      ring
    have hlt : 6 * (↑⌈a * Real.log (L : ℝ)⌉₊ : ℝ) < (L : ℝ) := by linarith
    exact_mod_cast hlt

/-- With the paper's mesh, a lower bound for each slab conditional
expectation suffices for the stated polynomial native killed form. -/
theorem syndromeKilled_polynomial_of_slabProjectedPotential_logMesh
    {L k ell : ℕ} [NeZero L] (hL : 5 ≤ L) (hk : 2 ≤ k) (hwidth : 2 * k ≤ L)
    (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L)
    (w c γ ρ : ℝ) (hw : 0 ≤ w) (hc : 0 < c) (hγ : 0 ≤ γ) (hρ₀ : (1 / 2 : ℝ) ≤ ρ) (hρ₁ : ρ ≤ 1)
    (hmesh : 6 * ⌈(4 / c) * Real.log (L : ℝ)⌉₊ < L)
    (hr : 20 ≤ ⌈(4 / c) * Real.log (L : ℝ)⌉₊)
    (j : SlabDirection) (g : Syndrome (L := L) → ℝ)
    (hslab : let r := ⌈(4 / c) * Real.log (L : ℝ)⌉₊
      ∀ B s, ρ ≤ gridOrbitMean hL j (by omega : 0 < k) (by omega : k < L) hℓ hsize w
        (physicalSlabPotential hL (by omega : 0 < k) (by omega : k < L) r
          (by dsimp [r]; omega : 0 < r) hmesh w j B) s) :
    let r := ⌈(4 / c) * Real.log (L : ℝ)⌉₊
    let A := 2 * filmGammaConstant k w / cellCoercivityConstant w (4 * (ell + 1)^2 * k^2)
    (γ / (A * (L : ℝ) ^ filmGammaExponent k w c)) * syndromeWeightedNormSq w g ≤
      syndromeDirichletForm hL w γ g + filmGamma L k r w γ * syndromePotentialForm w
        (physicalAveragedSlabPotential hL (by omega : 0 < k) (by omega : k < L) r
          (by dsimp [r]; omega : 0 < r) hmesh w j) g := by
  have hlog : 0 ≤ (4 / c) * Real.log (L : ℝ) :=
    mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ L by omega)))
  apply syndromeKilled_polynomial_of_gridProjectedPotential hL hk hwidth hℓ hsize _ hr hmesh
    w c γ ρ hw hγ hρ₀ hρ₁ (Nat.ceil_lt_add_one hlog).le j g
  exact gridOrbitMean_averagedSlabPotential_ge hL j (by omega) (by omega) hℓ hsize _ (by omega) hmesh w ρ hslab

end
end PaperA.NativeCellGap
-/
-- P1 END PaperA.SlabCellHotMesh

-- P1 SOURCE PaperA.SlabCellSprinkling block
/-
module

public import PaperA.SlabCellReference
public import PaperA.FiniteEdgeSprinkling

/-! Appendix U's reserved Bernoulli field on the actual balanced grid,
independent of the first-stage cell samples. -/

@[expose] public section
namespace PaperA.NativeCellGap

noncomputable section
open scoped BigOperators Classical
open PaperA.Cubical PaperA.ThermalFrame PaperA.PauliSlabPotential PaperA.PauliSlabScan
open PaperA.LocalAgreement PaperA.ContractibleCell PaperA.FK PaperA.FiniteBadEvents

variable {L k ell : ℕ} [NeZero L]
variable (hL : 5 ≤ L) (j : SlabDirection) (hk : 0 < k) (hproper : k < L)
  (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L)

local notation "Grid" => GridCell L k ell
local notation "Edges" => gridEdgePart j hk hproper hℓ hsize
local notation "Partition" => gridCheckPartition hL j hk hproper hℓ hsize
local instance reservedIndexDecidableEq : DecidableEq (Option Grid) := Classical.decEq _

/-- Within a cell the first-stage union has the law of free FK with an
independent Bernoulli enlargement. Exterior edges are empty at this stage. -/
def gridFirstStageMass (p₀ σ : ℝ) : (i : Option Grid) → Finset (Edges i) → ℝ
  | none => emptyEdgeMass
  | some i => sprinkledPoint (boxGraph hL (slabKind j) (gridCellArcs j hk hproper hℓ hsize i)) p₀ σ

/-- Sample the first stages independently in the cells and add one fresh
Bernoulli field on the whole physical edge set. Restricting the event to a
slab gives the same reserved field on all of that slab's edges. -/
def gridReservedSprinklingEvent (w p₀ p₁ : ℝ) (P : Finset (Check (L := L)) → Prop) : ℝ :=
  letI : DecidableEq (Check (L := L)) := Classical.decEq _
  let u := Real.exp (-w)
  let pStar := 2 * u / (1 + u)
  let σ := (p₁ - p₀) / 2
  let ζ := min ((pStar - p₁) / 2) (u / 2)
  ∑ x : ∀ i, Finset (Edges i), (∏ i, gridFirstStageMass hL j hk hproper hℓ hsize p₀ σ i (x i)) *
    eventMass (bernoulliMass ζ) (fun η => P (assembleEdges Partition x ∪ η))

/-- The specific two-stage field of Appendix U transfers every increasing
event to the independent-cell reference law with the original densities. -/
theorem gridReservedSprinklingEvent_le_reference (w p₀ p₁ : ℝ) (hw : 0 < w)
    (hp₀ : 0 < p₀) (h₁ : p₀ < p₁) (h₂ : p₁ < 2 * Real.exp (-w) / (1 + Real.exp (-w)))
    (P : Finset (Check (L := L)) → Prop) (hP : ∀ a b, a ⊆ b → P a → P b) :
    gridReservedSprinklingEvent hL j hk hproper hℓ hsize w p₀ p₁ P ≤
      gridReferenceEvent hL j hk hproper hℓ hsize w P := by
  let u := Real.exp (-w)
  let q := 2 * u / (1 + u)
  let σ := (p₁ - p₀) / 2
  let ζ := min ((q - p₁) / 2) (u / 2)
  let m := gridFirstStageMass hL j hk hproper hℓ hsize p₀ σ
  have hu : 0 < u := Real.exp_pos _
  have hu' : u < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hw)
  have hq : q < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  change p₁ < q at h₂
  have hσ : 0 < σ := by dsimp [σ]; linarith
  have hσ' : σ ≤ 1 := by dsimp [σ]; linarith
  have hζ : 0 < ζ := lt_min (by linarith) (by linarith)
  have hζu : ζ ≤ u := (min_le_right _ _).trans (by linarith)
  have hμ (i : Option Grid) (ω : Finset (Edges i)) : 0 ≤ m i ω := by
    cases i with
    | none =>
      change 0 ≤ emptyEdgeMass ω
      unfold emptyEdgeMass
      split <;> norm_num
    | some i =>
      exact bernoulliEnlargedMass_nonneg hσ.le hσ'
        (graphLaw_nonneg _ (fun _ => ⟨hp₀.le, by linarith⟩)) ω
  change (∑ x : ∀ i, Finset (Edges i), (∏ i, m i (x i)) *
    eventMass (bernoulliMass ζ) (fun γ => P
      (@Max.max _ (@Finset.instMax _ (Classical.decEq _)) (assembleEdges Partition x) γ))) ≤ _
  rw [productEvent_bernoulliEnlarged Partition ζ m P, gridReferenceEvent]
  apply productEvent_mono (X := fun i => Finset (Edges i))
    (fun i => bernoulliEnlargedMass ζ (m i)) (gridReferenceFieldMass hL j hk hproper hℓ hsize w)
    (fun i => bernoulliEnlargedMass_nonneg hζ.le (hζu.trans hu'.le) (hμ i))
    (gridReferenceFieldMass_nonneg hL j hk hproper hℓ hsize w hw.le)
  · intro i A hA
    cases i with
    | none =>
      change eventMass (bernoulliEnlargedMass ζ emptyEdgeMass) A ≤ eventMass (bernoulliMass u) A
      rw [show (bernoulliEnlargedMass ζ emptyEdgeMass : Finset (Edges none) → ℝ) = bernoulliMass ζ from
        funext (bernoulliEnlargedMass_empty ζ)]
      exact bernoulliEvent_mono hζ.le hζu hu'.le A hA
    | some i =>
      have hgap : 2 * ζ ≤ q - p₁ := by
        have h := min_le_left ((q - p₁) / 2) (u / 2)
        change ζ ≤ _ at h
        linarith
      exact twoSprinkledEvent_le (boxGraph hL (slabKind j) (gridCellArcs j hk hproper hℓ hsize i))
        hp₀ hq hσ (by dsimp [σ]; linarith) hζ hgap A hA
  · intro a b hab
    exact hP _ _ (assembleEdges_mono Partition hab)

/-- The reserved-field comparison for the very same physical network event
as in the killed-form theorem. -/
theorem gridReservedSlabGoodMass_le_reference (B : SlabBlock L k) (r : ℕ) (hr : 0 < r)
    (hmesh : 6 * r < L) (w p₀ p₁ : ℝ) (hw : 0 < w) (hp₀ : 0 < p₀) (h₁ : p₀ < p₁)
    (h₂ : p₁ < 2 * Real.exp (-w) / (1 + Real.exp (-w))) :
    gridReservedSprinklingEvent hL j hk hproper hℓ hsize w p₀ p₁
        (slabNetworkOnChecks hL j hk hproper B r hr hmesh) ≤
      gridReferenceSlabGoodMass hL j hk hproper hℓ hsize B r hr hmesh w :=
  gridReservedSprinklingEvent_le_reference hL j hk hproper hℓ hsize w p₀ p₁ hw hp₀ h₁ h₂ _
    (fun _ _ hab ha => physicalSlabGraphGood_mono hL j B hk hproper r hr hmesh
      (restrictEdges_mono (slabEdgeEmbedding j B) hab) ha)

end
end PaperA.NativeCellGap
-/
-- P1 END PaperA.SlabCellSprinkling

-- P1 SOURCE PaperA.SlabFineBoundaryRate block
/-
module

public import PaperA.SlabFineBoundarySites
public import PaperA.SlabFineHaloGeometry
public import PaperA.SlabFineBoundaryMark
public import PaperA.SlabCellFirstStage

/-! Interpret the boundary event on the actual fine array as a good-cell
test of the first-stage pair. Its rate uses the original balanced widths. -/

@[expose] public section
namespace PaperA.NativeCellGap

noncomputable section
open scoped Classical
open PaperA.FK PaperA.FiniteBadEvents PaperA.SlabNetworkFilms
open PaperA.PauliSlabPotential PaperA.PauliSlabScan

variable {L ell k s h : ℕ} [NeZero L]
variable (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k) (v : CoarseVertex (L / ell))
variable (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L) (hk : 0 < k) (hproper : k < L)

local notation "Cols" => finePortRowCount (balancedCellWidth L ell (Prod.fst v)) s h
local notation "Rows" => finePortRowCount (balancedCellWidth L ell (Prod.snd v)) s h
local notation "colsPos" => Nat.succ_pos ((balancedCellWidth L ell (Prod.fst v) - 2 * s - 3) / h)
local notation "rowsPos" => Nat.succ_pos ((balancedCellWidth L ell (Prod.snd v) - 2 * s - 3) / h)
local notation "Site" => GridFineSite L ell s h v
local notation "Pair" => GridFirstStagePair j hk hproper hℓ hsize

theorem gridFineSideCounts (hh : 0 < h) (hN₀ : 2 ≤ finePortRowCount ell s h) :
    2 ≤ min Cols Rows ∧ Cols ≤ Rows + 1 ∧ Rows ≤ Cols + 1 := by
  have hlo₀ := finePortRowCount_mono s h (balancedCellWidth_bounds v.1).1
  have hlo₁ := finePortRowCount_mono s h (balancedCellWidth_bounds v.2).1
  have hhi₀ := (finePortRowCount_mono s h (balancedCellWidth_bounds v.1).2).trans (finePortRowCount_succ_le ell s h hh)
  have hhi₁ := (finePortRowCount_mono s h (balancedCellWidth_bounds v.2).2).trans (finePortRowCount_succ_le ell s h hh)
  omega

set_option maxHeartbeats 650000 in
/-- The boundary estimate on the actual free-FK/sprinkling cell law.
The good-cell test may accept every sample supplying a reached component. -/
theorem gridGoodCellRate_ge_of_boundary_component
    (hh : 0 < h) (hN₀ : 2 ≤ finePortRowCount ell s h) (p₀ σ δ : ℝ)
    (hp : 0 ≤ p₀ ∧ p₀ ≤ 1) (hσ : 0 ≤ σ ∧ σ ≤ 1)
    (hδ : 2 * (1 / 2 : ℝ) ^ (10 * finePortRowCount ell s h) ≤ δ)
    (bad : Site → Pair (some (B, v)) → Prop)
    (joint : ∀ A, eventMass (gridFirstStagePairMass hL j hk hproper hℓ hsize p₀ σ (some (B, v)))
      (allBad bad A) ≤ (1 / (2 : ℝ)^512) ^ A.card)
    (separator : fineBoundarySeparator colsPos rowsPos bad)
    (good : (i : Option (GridCell L k ell)) → Pair i → Bool)
    (accepts : ∀ a, goodBoundary rectangleNearest bad
      (fineSide colsPos rowsPos) (min Cols Rows) a →
        good (some (B, v)) a = true) :
    1 - δ ≤ gridGoodCellRate hL j hk hproper hℓ hsize p₀ σ good (some (B, v)) := by
  let μ := gridFirstStagePairMass hL j hk hproper hℓ hsize p₀ σ (some (B, v))
  have hμ : ∀ a, 0 ≤ μ a := gridFirstStagePairMass_nonneg hL j hk hproper hℓ hsize p₀ σ hp hσ _
  have hm : ∑ a, μ a = 1 := gridFirstStagePairMass_sum hL j hk hproper hℓ hsize p₀ σ hp _
  obtain ⟨hN, hxy, hyx⟩ := gridFineSideCounts (s := s) v hh hN₀
  have hcount : finePortRowCount ell s h ≤ min Cols Rows :=
    le_min (finePortRowCount_mono s h (balancedCellWidth_bounds v.1).1)
      (finePortRowCount_mono s h (balancedCellWidth_bounds v.2).1)
  have herr := (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
    (by norm_num) (Nat.mul_le_mul_left 10 hcount)) (by norm_num : (0 : ℝ) ≤ 2)).trans hδ
  have hbound := fineRectangle_goodBoundary_mass μ hμ hm _ _ hN hxy hyx bad joint separator
  exact (sub_le_sub_left herr 1).trans (hbound.trans (eventMass_mono hμ (fun a ha => accepts a ha)))

end
end PaperA.NativeCellGap
-/
-- P1 END PaperA.SlabFineBoundaryRate

-- P1 SOURCE PaperA.SlabFineLatticeCoordinates block
/-
module

public import PaperA.SlabFineLatticeDensity
public import PaperA.SlabFineMicroscopic

/-! The seam-free lattice coordinates of the physical fine-site cube. -/

@[expose] public section
namespace PaperA.NativeCellGap

noncomputable section
open scoped Classical Fin.NatCast
open PaperA.Cubical PaperA.FK.Slab PaperA.Ising.FreeLatticeBox PaperA.FK.LocalArmDensity
open PaperA.ContractibleCell PaperA.FK.Torus.IsingGeometry
open PaperA.PauliSlabPotential PaperA.PauliSlabAuxiliary PaperA.PauliSlabScan PaperA.SlabNetworkFilms
open MacroScanGeometry

variable {L ell k s h : ℕ} [NeZero L]
variable (j : SlabDirection) (B : SlabBlock L k) (v : CoarseVertex (L / ell))
variable (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L) (hk : 0 < k) (hproper : k < L)
variable (hwidth : 2 * s + 3 ≤ ell) (hthick : 2 * s + 3 ≤ k)
variable (z : GridFineSite L ell s h v)

local notation "c" => gridFineCenter B v z

/-- The vertex of the slab underlying each vertex of the translated
lattice box, in the same frame used by the physical cell. -/
def fineLatticeSlabVertex (u : BoxVertex s) : SlabVertex j B := by
  refine ⟨(fineLatticeVertex j B v hℓ hsize hk hproper hwidth hthick z u).val, ?_⟩
  apply projectLiftedVertex_inBlock j B (slabAxisFrame j) (slabAxisFrame_transverse j)
  intro t
  obtain ⟨lower, upper⟩ := (fineLatticeLift_bounds j B v hℓ hsize hk hproper hwidth hthick z u
    (Fin.natAdd 2 t)).1
  rw [Nat.add_mul, Nat.one_mul]
  fin_cases t
  · change (B 0).val * k + k / 2 ≤ _ at upper
    change _ ≤ (B 0).val * k + k / 2 + s at lower
    change (B 0).val * k ≤ _ ∧ _ < (B 0).val * k + k
    omega
  · change (B 1).val * k + k / 2 ≤ _ at upper
    change _ ≤ (B 1).val * k + k / 2 + s at lower
    change (B 1).val * k ≤ _ ∧ _ < (B 1).val * k + k
    omega

local notation "φ" => fineLatticeSlabVertex j B v hℓ hsize hk hproper hwidth hthick z

theorem fineLatticeSlabVertex_coord (u : BoxVertex s) (a : Axis) :
    slabFineCoord (φ u) a = c a - s + CubeCoord u a :=
  fineLatticeVertex_coord j B v hℓ hsize hk hproper hwidth hthick z u a

theorem fineLatticeSlabVertex_injective : Function.Injective φ := by
  intro u w huv
  funext a
  apply Fin.ext
  have eq := congrArg (fun x : SlabVertex j B => slabFineCoord x a) huv
  rw [fineLatticeSlabVertex_coord, fineLatticeSlabVertex_coord] at eq
  exact Nat.add_left_cancel eq

omit [NeZero L] in
include j hℓ hsize hk hproper hwidth hthick in
private theorem fineCenter_ge_radius (a : Axis) : s ≤ c a := by
  have margin := (gridFineCenter_margin j B v hℓ hsize hk hproper hwidth hthick z a).1
  omega

/-- Every physical slab vertex of the central cube comes from the same
translated lattice box, including its boundary vertices. -/
theorem exists_fineLatticeSlabVertex_of_fineCube (x : SlabVertex j B)
    (hx : fineCube c s (slabFineCoord x)) :
    ∃ u : BoxVertex s, φ u = x := by
  let u : BoxVertex s := fun a => ⟨slabFineCoord x a + s - c a, by
    obtain ⟨upper, _⟩ := hx a
    omega⟩
  refine ⟨u, Subtype.ext ?_⟩
  funext d
  obtain ⟨a, rfl⟩ := (slabAxisFrame j).surjective d
  apply Fin.ext
  change slabFineCoord (φ u) a = slabFineCoord x a
  rw [fineLatticeSlabVertex_coord]
  obtain ⟨_, lower⟩ := hx a
  have hc := fineCenter_ge_radius j B v hℓ hsize hk hproper hwidth hthick z a
  change c a - s + (slabFineCoord x a + s - c a) = slabFineCoord x a
  omega

theorem fineCube_fineLatticeSlabVertex_iff (u : BoxVertex s) (R : ℕ) :
    fineCube c R (slabFineCoord (φ u)) ↔ fineCube (fun _ => s) R (CubeCoord u) := by
  unfold fineCube
  apply forall_congr'
  intro a
  rw [fineLatticeSlabVertex_coord]
  have hc := fineCenter_ge_radius j B v hℓ hsize hk hproper hwidth hthick z a
  change nearPort R (c a) (c a - s + CubeCoord u a) ↔ nearPort R s (CubeCoord u a)
  unfold nearPort
  omega

theorem fineCubeBoundary_fineLatticeSlabVertex_iff (u : BoxVertex s) (R : ℕ) :
    fineCubeBoundary c R (slabFineCoord (φ u)) ↔ fineCubeBoundary (fun _ => s) R (CubeCoord u) := by
  unfold fineCubeBoundary
  rw [fineCube_fineLatticeSlabVertex_iff]
  apply and_congr_right
  intro _
  apply exists_congr
  intro a
  rw [fineLatticeSlabVertex_coord]
  have hc := fineCenter_ge_radius j B v hℓ hsize hk hproper hwidth hthick z a
  change (c a - s + CubeCoord u a = c a + R ∨ c a = c a - s + CubeCoord u a + R) ↔
    (CubeCoord u a = s + R ∨ s = CubeCoord u a + R)
  omega

variable (hL : 5 ≤ L)
local notation "G" => slabGraph j B

include hL j hℓ hsize hk hproper hwidth hthick in
private theorem slabBond_of_source_in_fineCube (e : SlabInternalEdge k j B)
    (hs : fineCube c s (slabFineCoord ((G).src e))) :
    let b := edgeBond e
    let d := b.val.axis
    bondOfAnchor hL d ((G).src e).val = b ∧
      (((G).dst e).val d).val = (((G).src e).val d).val + 1 := by
  let b := edgeBond e
  let d := b.val.axis
  let x := (bondAnchor b).2
  have anchor : bondOfAnchor hL d x = b := bondOfAnchor_bondAnchor hL b
  have src : ((G).src e).val = Function.update x d (min (x d) (x d + 1)) := by
    change (FK.Torus.graph L).src b = _
    rw [← anchor, graph_src_bondOfAnchor]
  have dst : ((G).dst e).val = Function.update x d (max (x d) (x d + 1)) := by
    change (FK.Torus.graph L).dst b = _
    rw [← anchor, graph_dst_bondOfAnchor]
  obtain ⟨a, ha⟩ := (slabAxisFrame j).surjective d
  have pos : 0 < (((G).src e).val d).val := by
    have margin := (gridFineCenter_margin j B v hℓ hsize hk hproper hwidth hthick z a).1
    have near := (hs a).2
    change c a ≤ (((G).src e).val (slabAxisFrame j a)).val + s at near
    rw [ha] at near
    omega
  have next : (x d).val + 1 < L := by
    by_contra! wrap
    have last : (x d).val + 1 = L := by have := (x d).isLt; omega
    have zero : x d + 1 = 0 := by
      apply Fin.ext
      have one : (1 : Fin L).val = 1 := by
        change ((1 : ℕ) : Fin L).val = 1
        rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega : 1 < L)]
      rw [Fin.val_add, one, last, Nat.mod_self, Fin.val_zero]
    rw [src, Function.update_self, zero, min_eq_right (Fin.zero_le _), Fin.val_zero] at pos
    omega
  have step : (x d + 1).val = (x d).val + 1 := Fin.val_add_one_of_lt' next
  have le : x d ≤ x d + 1 := by
    change (x d).val ≤ (x d + 1).val
    omega
  have src_eq : ((G).src e).val = x := by
    rw [src, min_eq_left le, Function.update_eq_self]
  exact ⟨by rw [src_eq, anchor], by rw [dst, Function.update_self, max_eq_right le, step, src_eq]⟩

/-- All physical slab bonds internal to the sampling cube are the images
of lattice bonds with their original sector check labels. -/
theorem exists_fineLatticeBond_of_internal_slabEdge (e : SlabInternalEdge k j B)
    (hs : fineCube c s (slabFineCoord ((G).src e)))
    (ht : fineCube c s (slabFineCoord ((G).dst e))) :
    ∃ b : BoxBond s,
      (fineLatticeCheck hL j B v hℓ hsize hk hproper hwidth hthick z b).val = e.val := by
  obtain ⟨u, hu⟩ := exists_fineLatticeSlabVertex_of_fineCube j B v hℓ hsize hk hproper hwidth hthick z _ hs
  obtain ⟨anchor, step⟩ := slabBond_of_source_in_fineCube j B v hℓ hsize hk hproper hwidth hthick z hL e hs
  let a := (slabAxisFrame j).symm (edgeBond e).val.axis
  have ha : slabAxisFrame j a = (edgeBond e).val.axis := (slabAxisFrame j).apply_symm_apply _
  have coord := congrArg (fun x : SlabVertex j B => slabFineCoord x a) hu
  rw [fineLatticeSlabVertex_coord] at coord
  have upper := (ht a).1
  change (((G).dst e).val (slabAxisFrame j a)).val ≤ c a + s at upper
  rw [ha] at upper
  change c a - s + (u a).val = (((G).src e).val (slabAxisFrame j a)).val at coord
  rw [ha] at coord
  have hc := fineCenter_ge_radius j B v hℓ hsize hk hproper hwidth hthick z a
  let b : BoxBond s := ⟨(a, u), by dsimp only; omega⟩
  have hb : fineLatticeBond hL j B v hℓ hsize hk hproper hwidth hthick z b = edgeBond e := by
    change bondOfAnchor hL (slabAxisFrame j a) (φ u).val = _
    rw [ha, hu]
    exact anchor
  rw [← boxEdgeBond_fineLatticeCheck] at hb
  refine ⟨b, ?_⟩
  rw [← sectorCheck_boxEdge, hb]
  have kind := (Finset.mem_filter.mp e.property).2
  cases he : e.val <;> rw [he] at kind <;> simp [edgeBond, he, sectorCheck, kind.1]

open PaperA.FK

local notation "Cell" => gridCellArcs j hk hproper hℓ hsize (B,v)
local notation "latticeCheck" => fineLatticeCheck hL j B v hℓ hsize hk hproper hwidth hthick z

/-- This embedding retains the original physical check label of each
translated lattice bond. -/
def fineLatticeSlabEmbedding : (boxGraph s).Embedding G where
  vertex := ⟨φ, fineLatticeSlabVertex_injective j B v hℓ hsize hk hproper hwidth hthick z⟩
  edge := ⟨fun b => ⟨(latticeCheck b).val, by
    apply gridCellChecks_subset_slabChecks j hk hproper hℓ hsize (B,v)
    change (latticeCheck b).val ∈ cellChecks (slabKind j) Cell
    rw [← boxChecks_eq_cellChecks hL _ _ (gridCellArcs_proper hL j hk hproper hℓ hsize (B,v))]
    exact (latticeCheck b).property⟩, by
    intro b b' eq
    have same := congrArg (fun e : SlabInternalEdge k j B => e.val) eq
    exact (fineLatticeEmbedding hL j B v hℓ hsize hk hproper hwidth hthick z).edge.injective
      (Subtype.ext same)⟩
  src_eq b := by
    apply Subtype.ext
    change (FK.Torus.graph L).src (boxEdgeBond (latticeCheck b)) = (φ ((boxGraph s).src b)).val
    rw [boxEdgeBond_fineLatticeCheck]
    exact (fineLatticeBond_endpoints hL j B v hℓ hsize hk hproper hwidth hthick z b).1
  dst_eq b := by
    apply Subtype.ext
    change (FK.Torus.graph L).dst (boxEdgeBond (latticeCheck b)) = (φ ((boxGraph s).dst b)).val
    rw [boxEdgeBond_fineLatticeCheck]
    exact (fineLatticeBond_endpoints hL j B v hℓ hsize hk hproper hwidth hthick z b).2

end
end PaperA.NativeCellGap
-/
-- P1 END PaperA.SlabFineLatticeCoordinates

-- P1 SOURCE PaperA.SlabFineLocalResults block
/-
module

public import PaperA.SlabFineMicroscopicHalo
public import PaperA.SlabFineReference
public import PaperA.SlabLocalDeadline

/-! Fixed-scale conditional FK estimates on the actual fine halos suffice
for the killed form and the common deadline. -/

@[expose] public section
namespace PaperA.NativeCellGap.MacroScanGeometry

noncomputable section
open PaperA.ContractibleCell PaperA.FK PaperA.FK.Slab PaperA.FiniteBadEvents PaperA.SlabNetworkFilms
open PaperA.PauliKilledReduction PaperA.PauliSlabPotential PaperA.PauliSlabAuxiliary PaperA.PauliSlabScan PaperA.PauliCommonDeadline
open PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.NativePauli PaperA.NativeDavies PaperA.NativeCheckAlgebra
open PaperA.DiamondNorm PaperA.QuantumChannels PaperA.SyndromePreparation PaperA.DaviesComparison
open scoped Classical Matrix

variable {L ell k s R h r : ℕ} [NeZero L]

local notation "density₁[" p₀ "," p₁ "]" => (p₁ - p₀) / 2
local notation "threshold[" w "]" => 2 * Real.exp (-w) / (1 + Real.exp (-w))
local notation "density₂[" w "," p₁ "]" => min ((threshold[w] - p₁) / 2) (Real.exp (-w) / 2)

/-- Local failure under every exterior-induced FK partition of each
incident-edge halo of the actual first-stage pair. -/
def GridUniformFineHaloFailure (g : MacroScanGeometry L ell r)
    (hL : 5 ≤ L) (hk : 0 < k) (hproper : k < L) (j : SlabDirection)
    (s R h J : ℕ) (p₀ σ : ℝ) : Prop :=
  ∀ (i : GridCell L k ell) (z : GridFineSite L ell s h i.2) fixed,
    let C := gridCellArcs j hk hproper g.cell_pos g.cell_size i
    let H := gridFineHaloEmbedding hL j i.1 i.2 g.cell_pos g.cell_size hk hproper z
    let inside := (· ∈ Set.range H.edge)
    eventMass (fun x : Finset {f // inside f} × Finset {f // inside f} =>
      graphLaw (inducedHaloGraph (boxGraph hL (slabKind j) C) inside fixed) (fun _ => p₀) x.1 *
        bernoulliMass σ x.2)
      (fun x => g.fineSiteHaloFailure hk hproper i.2 hL z R x.1 x.2) ≤
      (1 / (2 : ℝ)^512) ^ ((2 * J + 1)^2)

variable [NeZero (L / ell)] [NeZero (L / r)]

set_option maxHeartbeats 1500000 in
/-- The Appendix U polynomial bound with the FK estimate stated at its
original conditional-halo input, for fixed admissible scales. -/
theorem syndromeKilled_polynomial_of_uniform_fine_halo (g : MacroScanGeometry L ell r)
    {j : SlabDirection} (hL : 5 ≤ L) (hL₇ : 7 ≤ L) (hk : 2 ≤ k) (hwidth : 2 * k ≤ L)
    (hthick : 2 * s + 3 ≤ k) (hwcell : 2 * s + 3 ≤ ell)
    (hh : 0 < h) (hR : R ≤ s) (hRh : 32 * h ≤ R)
    (J : ℕ) (hJ : 4 * s ≤ h * J) (hN₀ : 2 ≤ finePortRowCount ell s h)
    (htrim : 32 * finePortTrim s R h ≤ finePortRowCount ell s h)
    (hW : 2 * connectorBandWidth s R h < ell)
    (w p₀ p₁ δ c γ : ℝ) (hw : 0 < w) (hp₀ : 0 < p₀) (h₁ : p₀ < p₁) (h₂ : p₁ < threshold[w])
    (hδ₁ : δ ≤ ((160 : ℝ)⁻¹)^2) (hδ : seamBridgeFailure ell s R h (density₂[w,p₁]) ≤ δ)
    (hδboundary : 2 * (1 / 2 : ℝ) ^ (10 * finePortRowCount ell s h) ≤ δ)
    (hc : 0 < c) (hcs : c ≤ seamDecay ell) (hγ : 0 ≤ γ)
    (hr : r = ⌈(4 / c) * Real.log (L : ℝ)⌉₊) (hr₂₀ : 20 ≤ r)
    (localBound : g.GridUniformFineHaloFailure hL (by omega : 0 < k) (by omega : k < L) j s R h J p₀ (density₁[p₀,p₁]))
    (f : Syndrome (L := L) → ℝ) :
    let A := 2 * filmGammaConstant k w / cellCoercivityConstant w (4 * (ell + 1)^2 * k^2)
    (γ / (A * (L : ℝ) ^ filmGammaExponent k w c)) * syndromeWeightedNormSq w f ≤
      syndromeDirichletForm hL w γ f + filmGamma L k r w γ * syndromePotentialForm w
        (physicalAveragedSlabPotential hL (by omega : 0 < k) (by omega : k < L) r
          g.mesh_pos g.mesh_short w j) f := by
  have hk₀ : 0 < k := by omega
  have hproper : k < L := by omega
  have hu := Real.exp_pos (-w)
  have hu' := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hw)
  have hq : threshold[w] < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hp : 0 < p₀ ∧ p₀ < 1 := ⟨hp₀, by linarith⟩
  have hσ : 0 ≤ density₁[p₀,p₁] ∧ density₁[p₀,p₁] ≤ 1 := ⟨by linarith, by linarith⟩
  let bad : g.GridFineBadTests hk₀ hproper j s h := fun i z a => ¬g.fineSiteLocalGood hk₀ hproper i.2 a z R
  refine g.syndromeKilled_polynomial_of_fine_marks hL hL₇ hk hwidth hthick hwcell hh hR hRh hN₀ htrim hW
    w p₀ p₁ δ c γ hw hp₀ h₁ h₂ hδ₁ hδ hδboundary hc hcs hγ hr hr₂₀ bad ?_ ?_ f
  · intro i a
    exact (g.nonempty_fineCellMicroscopicMarks_of_localGood hk₀ hproper i.2 hL hwcell hthick hh hRh hR a).some
  · intro i A
    exact g.gridFineJointBad_of_microscopic_halo hk₀ hproper i.2 hL hwcell hthick J (by omega) hh hJ hR
      p₀ (density₁[p₀,p₁]) hp hσ (1 / (2 : ℝ)^512) (by positivity)
      ((div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))) (localBound i) A

set_option maxHeartbeats 1500000 in
/-- The G.12 bounds from the same fixed-scale local conditional estimate
in every slab direction. -/
theorem native_common_deadline_of_uniform_fine_halo (g : MacroScanGeometry L ell r)
    (hL : 5 ≤ L) (hL₇ : 7 ≤ L) (hk : 2 ≤ k) (hwidth : 2 * k ≤ L)
    (hthick : 2 * s + 3 ≤ k) (hwcell : 2 * s + 3 ≤ ell)
    (hh : 0 < h) (hR : R ≤ s) (hRh : 32 * h ≤ R)
    (J : ℕ) (hJ : 4 * s ≤ h * J) (hN₀ : 2 ≤ finePortRowCount ell s h)
    (htrim : 32 * finePortTrim s R h ≤ finePortRowCount ell s h)
    (hW : 2 * connectorBandWidth s R h < ell)
    (w p₀ p₁ δ c γ : ℝ) (hw : 0 < w) (hp₀ : 0 < p₀) (h₁ : p₀ < p₁) (h₂ : p₁ < threshold[w])
    (hδ₁ : δ ≤ ((160 : ℝ)⁻¹)^2) (hδ : seamBridgeFailure ell s R h (density₂[w,p₁]) ≤ δ)
    (hδboundary : 2 * (1 / 2 : ℝ) ^ (10 * finePortRowCount ell s h) ≤ δ)
    (hc : 0 < c) (hcs : c ≤ seamDecay ell) (hγ : 0 < γ)
    (hr : r = ⌈(4 / c) * Real.log (L : ℝ)⌉₊) (hr₂₀ : 20 ≤ r)
    (localBound : ∀ j, g.GridUniformFineHaloFailure hL (by omega : 0 < k) (by omega : k < L) j s R h J p₀ (density₁[p₀,p₁]))
    (HLS : NativeOperator L) (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS)
    (ε : ℝ) (hε₀ : 0 < ε) (hε₁ : ε < 1) (t : ℝ)
    (ht : commonDeadline L w γ (2 * filmGammaConstant k w / cellCoercivityConstant w (4 * (ell + 1)^2 * k^2))
      (filmGammaExponent k w c) ε ≤ t) :
    let A := 2 * filmGammaConstant k w / cellCoercivityConstant w (4 * (ell + 1)^2 * k^2)
    let p := filmGammaExponent k w c
    (diamondNorm (nativeEvolutionMap hL w γ HLS t - nativeComparisonMap hL w γ t) ≤ ε ∧
      ∀ (m : ℕ), 2 ≤ m → ∀ (E : Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] NativeOperator L), IsChannel E →
        ∀ (F : NativeOperator L →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ), IsChannel F →
          2 * (1 - (m : ℝ)⁻¹) - ε ≤
            diamondNorm (F.comp ((nativeEvolutionMap hL w γ HLS t).comp E) - LinearMap.id)) ∧
    commonDeadline L w γ A p ε ≤
      commonDeadlineConstant w A * γ⁻¹ * (L : ℝ) ^ p * ((L : ℝ) ^ 4 + Real.log (2 / ε)) := by
  let A := 2 * filmGammaConstant k w / cellCoercivityConstant w (4 * (ell + 1)^2 * k^2)
  let p := filmGammaExponent k w c
  have hK : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hA : 0 < A := by dsimp [A, filmGammaConstant, cellCoercivityConstant]; positivity
  have hp : 0 ≤ p := by dsimp [p, filmGammaExponent]; positivity
  refine native_common_deadline_of_physicalKilled (L := L) (k := k) hL (by omega) (by omega) r g.mesh_pos g.mesh_short
    w γ A p hw hγ hA hp ?_ HLS ha hs ε hε₀ hε₁ t ht
  intro j f
  exact g.syndromeKilled_polynomial_of_uniform_fine_halo hL hL₇ hk hwidth hthick hwcell hh hR hRh J hJ hN₀ htrim hW
    w p₀ p₁ δ c γ hw hp₀ h₁ h₂ hδ₁ hδ hδboundary hc hcs hγ.le hr hr₂₀ (localBound j) f

end
end PaperA.NativeCellGap.MacroScanGeometry
-/
-- P1 END PaperA.SlabFineLocalResults

-- P1 SOURCE PaperA.SlabFineReference block
/-
module

public import PaperA.SlabFineStageMarks
public import PaperA.SlabMacroReferenceFromPorts

/-! Appendix U's killed form obtained from local first-stage marks and
the boundary estimate for the actual fine-grid bad events. -/

@[expose] public section
namespace PaperA.NativeCellGap.MacroScanGeometry

noncomputable section
open PaperA.FK PaperA.FK.Slab PaperA.FiniteBadEvents PaperA.SlabNetworkFilms
open PaperA.PauliKilledReduction PaperA.PauliSlabPotential PaperA.PauliSlabScan
open PaperA.ThermalFrame PaperA.ThermalDynamics

variable {L ell k s R h r : ℕ} [NeZero L] [NeZero (L / ell)] [NeZero (L / r)]
variable {j : SlabDirection}

local notation "density₁[" p₀ "," p₁ "]" => (p₁ - p₀) / 2
local notation "threshold[" w "]" => 2 * Real.exp (-w) / (1 + Real.exp (-w))
local notation "density₂[" w "," p₁ "]" => min ((threshold[w] - p₁) / 2) (Real.exp (-w) / 2)

set_option maxHeartbeats 1300000 in
/-- The thinning test and the marked ports are computed from the same
first-stage sample. The microscopic mark and boundary hypotheses are
stated in terms of the individual fine cells. -/
theorem syndromeKilled_polynomial_of_fine_marks (g : MacroScanGeometry L ell r)
    (hL : 5 ≤ L) (hL₇ : 7 ≤ L) (hk : 2 ≤ k) (hwidth : 2 * k ≤ L)
    (hthick : 2 * s + 3 ≤ k) (hwcell : 2 * s + 3 ≤ ell)
    (hh : 0 < h) (hR : R ≤ s) (hRh : 32 * h ≤ R)
    (hN₀ : 2 ≤ finePortRowCount ell s h)
    (htrim : 32 * finePortTrim s R h ≤ finePortRowCount ell s h)
    (hW : 2 * connectorBandWidth s R h < ell)
    (w p₀ p₁ δ c γ : ℝ) (hw : 0 < w) (hp₀ : 0 < p₀) (h₁ : p₀ < p₁) (h₂ : p₁ < threshold[w])
    (hδ₁ : δ ≤ ((160 : ℝ)⁻¹)^2) (hδ : seamBridgeFailure ell s R h (density₂[w,p₁]) ≤ δ)
    (hδboundary : 2 * (1 / 2 : ℝ) ^ (10 * finePortRowCount ell s h) ≤ δ)
    (hc : 0 < c) (hcs : c ≤ seamDecay ell) (hγ : 0 ≤ γ)
    (hr : r = ⌈(4 / c) * Real.log (L : ℝ)⌉₊) (hr₂₀ : 20 ≤ r)
    (bad : g.GridFineBadTests (by omega : 0 < k) (by omega : k < L) j s h)
    (microscopic : ∀ (i : GridCell L k ell)
      (a : GridFirstStagePair j (by omega : 0 < k) (by omega : k < L) g.cell_pos g.cell_size (some i)),
        g.FineCellMicroscopicMarks (by omega : 0 < k) (by omega : k < L) i.2 a (bad i) R)
    (joint : ∀ (i : GridCell L k ell) A,
      eventMass (gridFirstStagePairMass hL j (by omega : 0 < k) (by omega : k < L)
        g.cell_pos g.cell_size p₀ (density₁[p₀,p₁]) (some i)) (allBad (bad i) A) ≤
          (1 / (2 : ℝ)^512) ^ A.card)
    (f : Syndrome (L := L) → ℝ) :
    let A := 2 * filmGammaConstant k w / cellCoercivityConstant w (4 * (ell + 1)^2 * k^2)
    (γ / (A * (L : ℝ) ^ filmGammaExponent k w c)) * syndromeWeightedNormSq w f ≤
      syndromeDirichletForm hL w γ f + filmGamma L k r w γ * syndromePotentialForm w
        (physicalAveragedSlabPotential hL (by omega : 0 < k) (by omega : k < L) r
          g.mesh_pos g.mesh_short w j) f := by
  have hk₀ : 0 < k := by omega
  have hproper : k < L := by omega
  have hu := Real.exp_pos (-w)
  have hu' := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hw)
  have hq : threshold[w] < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hp : 0 ≤ p₀ ∧ p₀ ≤ 1 := ⟨hp₀.le, by linarith⟩
  have hσ : 0 ≤ density₁[p₀,p₁] ∧ density₁[p₀,p₁] ≤ 1 := ⟨by linarith, by linarith⟩
  have hδ₀ : 0 ≤ δ := (by positivity : 0 ≤ 2 * (1 / 2 : ℝ) ^ (10 * finePortRowCount ell s h)).trans hδboundary
  let good := g.gridFineGoodCell hk₀ hproper j bad
  have hrate := g.gridFineGoodCellRate_ge hk₀ hproper j hL hh hN₀ p₀ (density₁[p₀,p₁]) δ
    hp hσ hδboundary bad joint
  have marks (B : SlabBlock L k) : g.GridReachedMarks hL hk₀ hproper B s R h good :=
    (g.nonempty_gridReachedMarks_of_microscopic hk₀ hproper j hL B hthick hwcell hR
      bad (fun v a => microscopic (B,v) a)).some
  exact g.syndromeKilled_polynomial_of_reached_marks hL hL₇ hk hwidth hwcell hh hR hRh htrim hW
    w p₀ p₁ δ c γ hw hp₀ h₁ h₂ hδ₀ hδ₁ hδ hc hcs hγ hr hr₂₀ good hrate marks f

end
end PaperA.NativeCellGap.MacroScanGeometry
-/
-- P1 END PaperA.SlabFineReference

-- P1 SOURCE PaperA.SlabFineStageMarks block
/-
module

public import PaperA.SlabFineCellMarks
public import PaperA.SlabFineBoundaryRate
public import PaperA.SlabFineBoundarySeparator

/-! Assemble the first-stage data using the same good-cell test for the
probability estimate and the reached ports. -/

@[expose] public section
namespace PaperA.NativeCellGap.MacroScanGeometry

noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.FK PaperA.FK.Slab PaperA.FiniteBadEvents PaperA.SlabNetworkFilms
open PaperA.PauliSlabPotential PaperA.PauliSlabScan PaperA.ThermalDynamics

variable {L ell k s R h r : ℕ} [NeZero L]
variable (g : MacroScanGeometry L ell r) (hk : 0 < k) (hproper : k < L) (j : SlabDirection)

local notation "Grid" => GridCell L k ell
local notation "Pair" => GridFirstStagePair j hk hproper g.cell_pos g.cell_size

abbrev GridFineBadTests (s h : ℕ) :=
  (i : Grid) → GridFineSite L ell s h i.2 → Pair (some i) → Prop

def gridFineGoodCell (bad : g.GridFineBadTests hk hproper j s h) : (i : Option Grid) → Pair i → Bool
  | none, _ => true
  | some i, a => decide (goodBoundary rectangleNearest (bad i)
      (fineSide (fineCellCount_pos L ell s h i.2.1) (fineCellCount_pos L ell s h i.2.2))
      (min (fineCellCount L ell s h i.2.1) (fineCellCount L ell s h i.2.2)) a)

theorem gridFineGoodCell_iff (bad : g.GridFineBadTests hk hproper j s h) (i : Grid) (a : Pair (some i)) :
    g.gridFineGoodCell hk hproper j bad (some i) a = true ↔ goodBoundary rectangleNearest (bad i)
      (fineSide (fineCellCount_pos L ell s h i.2.1) (fineCellCount_pos L ell s h i.2.2))
      (min (fineCellCount L ell s h i.2.1) (fineCellCount L ell s h i.2.2)) a := by
  simp [gridFineGoodCell]

set_option maxHeartbeats 850000 in
/-- The boundary estimate is for the same Boolean test used by the
site thinning in the two-stage reference construction. -/
theorem gridFineGoodCellRate_ge (hL : 5 ≤ L) (hh : 0 < h) (hN₀ : 2 ≤ finePortRowCount ell s h)
    (p₀ σ δ : ℝ) (hp : 0 ≤ p₀ ∧ p₀ ≤ 1) (hσ : 0 ≤ σ ∧ σ ≤ 1)
    (hδ : 2 * (1 / 2 : ℝ) ^ (10 * finePortRowCount ell s h) ≤ δ)
    (bad : g.GridFineBadTests hk hproper j s h)
    (joint : ∀ (i : Grid) A,
      eventMass (gridFirstStagePairMass hL j hk hproper g.cell_pos g.cell_size p₀ σ (some i))
        (allBad (bad i) A) ≤ (1 / (2 : ℝ)^512) ^ A.card)
    (i : Option Grid) :
    1 - δ ≤ gridGoodCellRate hL j hk hproper g.cell_pos g.cell_size p₀ σ (g.gridFineGoodCell hk hproper j bad) i := by
  cases i with
  | none =>
    have hd : 0 ≤ δ := (by positivity : 0 ≤ 2 * (1 / 2 : ℝ) ^ (10 * finePortRowCount ell s h)).trans hδ
    unfold gridGoodCellRate
    simp only [gridFineGoodCell, eventMass, ite_true, gridFirstStagePairMass_sum _ _ _ _ _ _ _ _ hp]
    linarith
  | some i =>
    rcases i with ⟨B, v⟩
    obtain ⟨hN, _, _⟩ := gridFineSideCounts (s := s) v hh hN₀
    exact gridGoodCellRate_ge_of_boundary_component hL j B v g.cell_pos g.cell_size hk hproper hh hN₀
      p₀ σ δ hp hσ hδ (bad (B,v)) (joint (B,v)) (fineBoundarySeparator_rect _ _ hN (bad (B,v)))
      (g.gridFineGoodCell hk hproper j bad)
      (fun a ha => (g.gridFineGoodCell_iff hk hproper j bad (B,v) a).mpr ha)

variable [NeZero (L / ell)]

include g in
private theorem reachedPorts_of_coarseEdge_sides {B : SlabBlock L k}
    (hthick : 2 * s + 3 ≤ k) (hR : R ≤ s) (e : CoarseEdge (L / ell))
    (left right : RootedSlabMark j B)
    (ml : FineCellSideMarks (edgeStart e) left s R h)
    (mr : FineCellSideMarks (edgeEnd e) right s R h) :
    ReachedPortsInMarks (s := s) (R := R) (h := h) (coarseEdgeSeamKey L ell e) left right := by
  let key := coarseEdgeSeamKey L ell e
  have hl : edgeStart e = seamCell key.1 key.2.1 key.2.2 := edgeStart_seamCell e
  have hr : edgeEnd e = seamCell key.1 (nextBalancedCell key.2.1) key.2.2 := edgeEnd_seamCell e
  change ReachedPortsInMarks (s := s) (R := R) (h := h) (key.1,key.2.1,key.2.2) left right
  exact reachedPortsInMarks_of_fineCellSides g.cell_pos g.cell_size hthick hR key.1 key.2.1 key.2.2 left right
    (hl ▸ ml) (hr ▸ mr)

set_option maxHeartbeats 1200000 in
/-- The cell and seam marks for each sample are chosen from the individual
cell samples and hence do not inspect the reserved Bernoulli field. -/
theorem nonempty_gridReachedMarks_of_microscopic (hL : 5 ≤ L) (B : SlabBlock L k)
    (hthick : 2 * s + 3 ≤ k) (hwidth : 2 * s + 3 ≤ ell) (hR : R ≤ s)
    (bad : g.GridFineBadTests hk hproper j s h)
    (microscopic : ∀ (v : CoarseVertex (L / ell)) (a : Pair (some (B,v))),
      g.FineCellMicroscopicMarks hk hproper v a (bad (B,v)) R) :
    Nonempty (g.GridReachedMarks hL hk hproper B s R h (g.gridFineGoodCell hk hproper j bad)) := by
  let good := g.gridFineGoodCell hk hproper j bad
  have hm (v : CoarseVertex (L / ell)) (a : Pair (some (B,v))) :
      ∃ C : RootedSlabMark j B, C.edges ⊆ g.fineCellOpenEdges hk hproper v a ∧
        vertexInBalancedCell g.cell_pos g.cell_size (slabAxisFrame j) C.root.val v ∧
        (good (some (B,v)) a = true → Nonempty (FineCellSideMarks v C s R h)) := by
    by_cases hgood : good (some (B,v)) a = true
    · obtain ⟨C, hC, hr, hside⟩ :=
        g.exists_fineCellSideMarks_of_goodBoundary hk hproper v a (bad (B,v)) (microscopic v a)
          hR hwidth hthick ((g.gridFineGoodCell_iff hk hproper j bad (B,v) a).mp hgood)
      exact ⟨C, hC, hr, fun _ => hside⟩
    · let z : GridFineSite L ell s h v :=
        (⟨0, fineCellCount_pos L ell s h v.1⟩, ⟨0, fineCellCount_pos L ell s h v.2⟩)
      refine ⟨⟨((microscopic v a).mark z).root, ∅⟩, Finset.empty_subset _, ?_, fun h => (hgood h).elim⟩
      exact FineCellMicroscopicMarks.rootInCell g hk hproper v (microscopic v a) hR hwidth hthick z
  choose C hC hroot hsides using hm
  let cellMark (a : g.GridStageSample hk hproper j) (v : CoarseVertex (L / ell)) := C v (a (some (B,v)))
  refine ⟨⟨cellMark, ?_, ?_, ?_, ?_⟩⟩
  · intro a v
    exact (hC v _).trans (g.fineCellOpenEdges_subset_firstStage hk hproper v hL a)
  · intro a v
    exact hroot v _
  · intro a v f hf z hz
    obtain ⟨hs, hd⟩ := g.fineCellOpenEdges_endpoints hk hproper v hL (a (some (B,v))) f (hC v _ hf)
    rcases hz with h | h <;> first | exact h ▸ hs | exact h ▸ hd
  · intro a e hl hr
    obtain ⟨left⟩ := hsides (edgeStart e) _ hl
    obtain ⟨right⟩ := hsides (edgeEnd e) _ hr
    exact reachedPorts_of_coarseEdge_sides g j hthick hR e (cellMark a (edgeStart e)) (cellMark a (edgeEnd e)) left right

end
end PaperA.NativeCellGap.MacroScanGeometry
-/
-- P1 END PaperA.SlabFineStageMarks

-- P1 SOURCE PaperA.SlabFineStrictHotVerified block
/-
module

public import PaperA.FKHalfBoxWettingClosure
public import PaperA.SlabFineStrictHot

/-! The strict-hot killed-form inequality for the native model of Appendix U. -/

@[expose] public section
namespace PaperA.NativeCellGap

noncomputable section
open PaperA.FK.SlabEnlargement PaperA.FK.LocalArmDensity
open PaperA.Ising.FreeLatticeBox PaperA.Ising.Xi
open PaperA.PauliKilledReduction PaperA.PauliSlabPotential PaperA.PauliSlabScan
open PaperA.ThermalFrame PaperA.ThermalDynamics

local notation "threshold[" w "]" => 2 * Real.exp (-w) / (1 + Real.exp (-w))

/-- F.3. All constants and the admissible triple are fixed before the period. -/
theorem exists_strictHot_killed {w : ℝ} (hw : 0 < w)
    (hot : w < plusCriticalPenalty) :
    ∃ (k ell rMin : ℕ) (c : ℝ) (hk : 0 < k), AdmissibleTriple threshold[w] k c rMin ∧
      ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ [NeZero L],
        let r := ⌈(4 / c) * Real.log (L : ℝ)⌉₊
        let A := 2 * filmGammaConstant k w / cellCoercivityConstant w (4 * (ell + 1)^2 * k^2)
        let p := filmGammaExponent k w c
        ∃ (g : MacroScanGeometry L ell r) (hL : 5 ≤ L) (hproper : k < L),
          rMin ≤ r ∧ 0 < A ∧ 0 ≤ p ∧ ∀ (j : SlabDirection) (γ : ℝ), 0 ≤ γ →
            ∀ f : Syndrome (L := L) → ℝ,
              (γ / (A * (L : ℝ) ^ p)) * syndromeWeightedNormSq w f ≤
                syndromeDirichletForm hL w γ f + filmGamma L k r w γ * syndromePotentialForm w
                  (physicalAveragedSlabPotential hL hk hproper
                    r g.mesh_pos g.mesh_short w j) f :=
  exists_strictHot_killed_of_surfaceThreshold_le_wired hw hot freeSurfaceThreshold_le_wired

/-- Lemma D.1 as stated, with no auxiliary hypothesis: for every FK
parameter strictly between the four-dimensional wired critical point
`p_c(2,4)` and one there is an admissible slab triple `(k, c, r₀)`, i.e.
`2 ≤ k`, `0 < c`, `20 ≤ r₀` and the network tail bound `20 L² e^{-c r}` for
every `r ≥ r₀` and `L > 6r`. The wetting comparison closes the free surface
threshold below the wired critical point. -/
theorem native_paper_finite_slab_network {q : ℝ}
    (above : wiredInfiniteCriticalProbability < q) (hq : q < 1) :
    ∃ k c r₀, AdmissibleTriple q k c r₀ :=
  exists_admissibleTriple_of_freeSurfaceThreshold_lt
    (freeSurfaceThreshold_le_wired.trans_lt above) hq

end
end PaperA.NativeCellGap
-/
-- P1 END PaperA.SlabFineStrictHotVerified

-- P1 SOURCE PaperA.SlabMacroRectangle block
/-
module

public import PaperA.RectangleSiteSeparation
public import PaperA.SlabMacroBadEvents

/-! The rectangular crossing estimate on an embedded box of the periodic
macro grid, followed by the sum over the original network's crossing tests. -/

@[expose] public section
namespace PaperA.FK

noncomputable section
open scoped BigOperators Classical Fin.NatCast
open PaperA.FiniteBadEvents PaperA.SlabNetworkFilms

variable {n : ℕ} [NeZero n]

/-- Lift a rectangle with extents at most the period into the macro torus.
The origin can be anywhere, including where the rectangle wraps. -/
def macroRectangleEmbedding (o : CoarseVertex n) {W H : ℕ} (hW : W ≤ n) (hH : H ≤ n) :
    RectangleSite W H ↪ CoarseVertex n where
  toFun a := (o.1 + (a.1.val : Fin n), o.2 + (a.2.val : Fin n))
  inj' := by
    intro a b he
    have hx : (a.1.val : Fin n) = (b.1.val : Fin n) := add_left_cancel (congrArg Prod.fst he)
    have hy : (a.2.val : Fin n) = (b.2.val : Fin n) := add_left_cancel (congrArg Prod.snd he)
    apply Prod.ext
    · apply Fin.ext
      have h := congrArg Fin.val hx
      rw [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt (a.1.isLt.trans_le hW),
        Nat.mod_eq_of_lt (b.1.isLt.trans_le hW)] at h
      exact h
    · apply Fin.ext
      have h := congrArg Fin.val hy
      rw [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt (a.2.isLt.trans_le hH),
        Nat.mod_eq_of_lt (b.2.isLt.trans_le hH)] at h
      exact h

theorem macroRectangle_nearest_edge (o : CoarseVertex n) {W H : ℕ} (hW : W ≤ n) (hH : H ≤ n)
    (a b : RectangleSite W H) (h : rectangleNearest a b) :
    let em := macroRectangleEmbedding o hW hH
    ∃ e : CoarseEdge n,
      (edgeStart e = em a ∧ edgeEnd e = em b) ∨ (edgeStart e = em b ∧ edgeEnd e = em a) := by
  let em := macroRectangleEmbedding o hW hH
  have hx (u v : RectangleSite W H) (hh : u.2.val = v.2.val) (hs : u.1.val + 1 = v.1.val) :
      stepX (em u) = em v := by
    apply Prod.ext
    · change o.1 + (u.1.val : Fin n) + 1 = o.1 + (v.1.val : Fin n)
      rw [← hs, Nat.cast_add, Nat.cast_one, add_assoc]
    · change o.2 + (u.2.val : Fin n) = o.2 + (v.2.val : Fin n)
      rw [hh]
  have hy (u v : RectangleSite W H) (hh : u.1.val = v.1.val) (hs : u.2.val + 1 = v.2.val) :
      stepY (em u) = em v := by
    apply Prod.ext
    · change o.1 + (u.1.val : Fin n) = o.1 + (v.1.val : Fin n)
      rw [hh]
    · change o.2 + (u.2.val : Fin n) + 1 = o.2 + (v.2.val : Fin n)
      rw [← hs, Nat.cast_add, Nat.cast_one, add_assoc]
  rcases h with ⟨he, hstep | hstep⟩ | ⟨he, hstep | hstep⟩
  · exact ⟨.inr (em a), Or.inl ⟨rfl, hy _ _ he hstep⟩⟩
  · exact ⟨.inr (em b), Or.inr ⟨rfl, hy _ _ he.symm hstep⟩⟩
  · exact ⟨.inl (em a), Or.inl ⟨rfl, hx _ _ he hstep⟩⟩
  · exact ⟨.inl (em b), Or.inr ⟨rfl, hx _ _ he.symm hstep⟩⟩

/-- A rectangle reads good macro sites directly from the field of failed
primitive sites and bonds. Its test is entirely in the lifted rectangle. -/
def macroRectangleCrossing {W H : ℕ} (em : RectangleSite W H ↪ CoarseVertex n)
    (bad : Finset (CoarseVertex n ⊕ CoarseEdge n)) : Prop :=
  hasGoodLeftRight (fun v => ¬∃ d, macroPrimitiveSlot (em v) d ∈ bad)

theorem macroRectangle_failure_le (δ : ℝ) (hδ₀ : 0 ≤ δ) (hδ : δ ≤ ((160 : ℝ)⁻¹)^2)
    {W H : ℕ} (hW : 0 < W) (hH : 0 < H) (em : RectangleSite W H ↪ CoarseVertex n) :
    eventMass (bernoulliMass δ) (fun bad => ¬macroRectangleCrossing em bad) ≤
      (W : ℝ) * (1 / 4 : ℝ) ^ H := by
  apply rectangle_good_crossing_failure_le _ (bernoulliMass_nonneg hδ₀ (hδ.trans (by norm_num))) W H hW hH
    (fun v bad => ∃ d, macroPrimitiveSlot (em v) d ∈ bad)
  intro A
  have he : allBad (fun v (bad : Finset (CoarseVertex n ⊕ CoarseEdge n)) =>
      ∃ d, macroPrimitiveSlot (em v) d ∈ bad) A =
      fun bad => ∀ s ∈ A.map em, ∃ d, macroPrimitiveSlot s d ∈ bad := by
    funext b
    apply propext
    constructor
    · intro h s hs
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hs
      exact h u hu
    · intro h u hu
      exact h (em u) (Finset.mem_map_of_mem em hu)
  rw [he]
  simpa only [Finset.card_map] using periodicMacro_all_bad_le (A.map em) δ hδ₀ hδ

/-- The two sides of the exponential in the final seam-tail budget. -/
def seamDecay (ell : ℕ) : ℝ := Real.log 4 / (200 * ell)

/-- Summing the `4 * floor(L/r)^2` required crossing tests gives Appendix
U's exact seam-tail bound. The remaining deterministic cover says a failed
network forces one of these particular rectangle tests to fail. -/
theorem macroRequiredCrossings_tail (L r ell : ℕ) (hr : 0 < r) (hell : 0 < ell)
    (hcutoff : Real.log 2 ≤ seamDecay ell * (r : ℝ))
    (δ : ℝ) (hδ₀ : 0 ≤ δ) (hδ : δ ≤ ((160 : ℝ)⁻¹)^2)
    (width height : Fin (4 * (L / r) ^ 2) → ℕ)
    (hpos : ∀ i, 0 < width i ∧ 0 < height i)
    (hw : ∀ i, (width i : ℝ) ≤ 10 * r / ell)
    (hh : ∀ i, (r : ℝ) / (100 * ell) ≤ height i)
    (em : ∀ i, RectangleSite (width i) (height i) ↪ CoarseVertex n)
    (failure : Finset (CoarseVertex n ⊕ CoarseEdge n) → Prop)
    (cover : ∀ bad, failure bad → ∃ i, ¬macroRectangleCrossing (em i) bad) :
    eventMass (bernoulliMass δ) failure ≤
      20 * (L : ℝ)^2 * Real.exp (-(seamDecay ell * r)) := by
  let c := seamDecay ell
  have hlog : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hpow (i : Fin (4 * (L / r) ^ 2)) : (1 / 4 : ℝ) ^ height i ≤ Real.exp (-(2 * c * r)) := by
    calc
      _ = Real.exp (-Real.log 4 * (height i : ℝ)) := by
        rw [mul_comm, Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
        norm_num
      _ ≤ _ := Real.exp_le_exp.mpr (by
        have h := mul_le_mul_of_nonpos_left (hh i) (neg_nonpos.mpr hlog)
        convert h using 1
        dsimp [c, seamDecay]
        ring)
  have hrect (i : Fin (4 * (L / r) ^ 2)) :
      eventMass (bernoulliMass δ) (fun bad => ¬macroRectangleCrossing (em i) bad) ≤
        (10 * (r : ℝ) / ell) * Real.exp (-(2 * c * r)) :=
    (macroRectangle_failure_le δ hδ₀ hδ (hpos i).1 (hpos i).2 (em i)).trans
      (mul_le_mul (hw i) (hpow i) (by positivity) (by positivity))
  have hd : ((L / r : ℕ) : ℝ) * r ≤ L := by exact_mod_cast Nat.div_mul_le_self L r
  have hr₁ : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hell₁ : (1 : ℝ) ≤ ell := by exact_mod_cast hell
  have hc : ((L / r : ℕ) : ℝ)^2 * ((r : ℝ) / ell) ≤ (L : ℝ)^2 := by
    calc
      _ ≤ ((L / r : ℕ) : ℝ)^2 * r := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hell₁)).mpr
        simpa using mul_le_mul_of_nonneg_left hell₁ (Nat.cast_nonneg r : (0 : ℝ) ≤ r)
      _ ≤ (((L / r : ℕ) : ℝ) * r)^2 := by
        rw [mul_pow]
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        nlinarith only [mul_le_mul_of_nonneg_right hr₁ (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hd 2
  have hhalf : Real.exp (-(c * r)) ≤ 1 / 2 := by
    calc
      _ ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (neg_le_neg hcutoff)
      _ = _ := by rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num
  have hexp : Real.exp (-(2 * c * r)) ≤ (1 / 2 : ℝ) * Real.exp (-(c * r)) := by
    rw [show -(2 * c * (r : ℝ)) = -(c * r) + -(c * r) by ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_right hhalf (by positivity)
  calc
    _ ≤ ∑ i, eventMass (bernoulliMass δ) (fun bad => ¬macroRectangleCrossing (em i) bad) := by
      exact eventMass_le_sum (bernoulliMass_nonneg hδ₀ (hδ.trans (by norm_num))) Finset.univ _ _ (by simpa using cover)
    _ ≤ ∑ _ : Fin (4 * (L / r) ^ 2), (10 * (r : ℝ) / ell) * Real.exp (-(2 * c * r)) :=
      Finset.sum_le_sum (fun i _ => hrect i)
    _ = (40 * (((L / r : ℕ) : ℝ)^2 * ((r : ℝ) / ell))) * Real.exp (-(2 * c * r)) := by
      simp [Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ (40 * (L : ℝ)^2) * Real.exp (-(2 * c * r)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num)) (by positivity)
    _ ≤ _ := by
      have he := mul_le_mul_of_nonneg_left hexp (show 0 ≤ 40 * (L : ℝ)^2 by positivity)
      convert he using 1
      dsimp [c]
      ring

end
end PaperA.FK
-/
-- P1 END PaperA.SlabMacroRectangle

-- P1 SOURCE PaperA.SlabMacroTubePaths block
/-
module

public import PaperA.SlabMacroMarkPaths

/-! Lift walks of intersecting macro marks to physical open paths. In the
last junction construction a single vertex is reused for every incident
coarse tube, as required by the original network event. -/

@[expose] public section
namespace PaperA.NativeCellGap

noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK.Slab PaperA.Ising PaperA.SlabNetworkFilms
open PaperA.ContractibleCell PaperA.PauliSlabFilling
open PaperA.PauliSlabPotential PaperA.PauliSlabAuxiliary PaperA.PauliSlabScan PaperA.ThermalDynamics

variable {L k : ℕ} [NeZero L]
variable {j : SlabDirection} {B : SlabBlock L k}

/-- Consecutive marks share a physical vertex and can be joined using
their own edges. Walks may use any prescribed finite family of marks. -/
theorem reach_of_intersecting_marks {I : Type*} (M : I → RootedSlabMark j B)
    (S : Finset I) {u v : I}
    (walk : Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧
      ∃ z, markContains (M a) z ∧ markContains (M b) z) u v) :
    Reach (slabGraph j B) (S.biUnion fun i => (M i).edges) (M u).root (M v).root := by
  induction walk with
  | refl => exact Relation.ReflTransGen.refl
  | @tail a b _ step ih =>
    obtain ⟨ha, hb, z, hza, hzb⟩ := step
    have hsub {i : I} (hi : i ∈ S) : (M i).edges ⊆ S.biUnion fun i => (M i).edges :=
      fun e he => Finset.mem_biUnion.mpr ⟨i, hi, he⟩
    exact ih.trans ((reach_mono _ (hsub ha) hza).trans
      (reach_mono _ (hsub hb) (mark_connected (M b) hzb Relation.ReflTransGen.refl)))

omit [NeZero L] in
private theorem insideWord_fin4_iff (U : Axis → Arc L) (w : Word L 4) :
    insideWord U w ↔ ∀ i, insideTile (U i) (tiles w i) := by
  constructor
  · rintro ⟨h₀, h₁, h₂, h₃, _⟩ i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃
  · intro h
    exact ⟨h 0, h 1, h 2, h 3, trivial⟩

/-- A short cubical tube containing the two endpoints of a legal slab edge
contains the edge itself, in the coordinates of the original network event. -/
theorem framedSlabEdge_insideWord_of_endpoints (hL : 5 ≤ L) (U : Axis → Arc L)
    (hU : ∀ i, (U i).width + 1 < L) (e : SlabInternalEdge k j B)
    (he : ∀ i : Axis,
      (U i).contains (((slabGraph j B).src e).val (slabAxisFrame j i)) ∧
      (U i).contains (((slabGraph j B).dst e).val (slabAxisFrame j i))) :
    insideWord U (framedEdgeCode hL j B e) := by
  let frame := slabAxisFrame j
  let C (i : Axis) := U (frame.symm i)
  let a := (edgeBond e).val
  have hshape : shapeInCell C a.shape := by
    intro i
    have hi := he (frame.symm i)
    change (C i).contains (((slabGraph j B).src e).val (frame (frame.symm i))) ∧
      (C i).contains (((slabGraph j B).dst e).val (frame (frame.symm i))) at hi
    rw [frame.apply_symm_apply] at hi
    exact hi
  have hlegal : legal (· ∈ ({a.axis} : Finset Axis)) a.shape := by
    simpa [legalEdge, a] using (edgeBond e).property
  have hword : insideProduct (boxProduct C) (edgeWord e) :=
    inside_word_of_shapeInCell hL C (fun i => hU (frame.symm i)) {a.axis} a.shape hlegal hshape
  have htiles : ∀ i, insideTile (C i) (tiles (edgeWord e) i) := by
    have ht := (insideProduct_four_iff (boxProduct C) (tiles (edgeWord e))).mp
      (by rwa [four_tiles])
    exact ht
  apply (insideWord_fin4_iff _ _).mpr
  intro i
  change insideTile (U i) (tiles ((axisWordEquiv frame).symm (edgeWord e)) i)
  rw [← axisWordEquiv_tiles frame ((axisWordEquiv frame).symm (edgeWord e)) i, Equiv.apply_symm_apply]
  simpa only [C, Equiv.symm_apply_apply] using htiles (frame i)

/-- The framed vertex word lies in the prescribed tube if its four
physical coordinates do. -/
theorem framedSlabVertex_insideWord_of_mem (hL : 5 ≤ L) (U : Axis → Arc L) (v : SlabVertex j B)
    (hv : ∀ i, (U i).contains (v.val (slabAxisFrame j i))) :
    insideWord U (framedVertexWord v) := by
  let frame := slabAxisFrame j
  apply (insideWord_fin4_iff _ _).mpr
  intro i
  change insideTile (U i) (tiles ((axisWordEquiv frame).symm (vertexWord v)) i)
  rw [← axisWordEquiv_tiles frame ((axisWordEquiv frame).symm (vertexWord v)) i, Equiv.apply_symm_apply]
  rw [vertexWord_eq_native hL, native, tiles_four]
  simpa only [Finset.notMem_empty, ite_false, insideTile] using hv i

/-- A physical path on edges contained in the tube is a valid
witness of the tube-restricted reachability event. -/
theorem slabTubeReach_of_reach (hL : 5 ≤ L) (U : Axis → Arc L)
    (ω A : Finset (SlabInternalEdge k j B)) (hω : A ⊆ ω)
    (hU : ∀ a ∈ A, insideWord U (framedEdgeCode hL j B a))
    {u v : SlabVertex j B} (h : Reach (slabGraph j B) A u v) :
    Relation.ReflTransGen (slabTubeStep hL j B U ω) u v := by
  apply Relation.ReflTransGen.mono _ _ _ h
  rintro p q ⟨e, he, hends⟩
  exact ⟨e, hω he, hU e he, hends.imp id And.symm⟩

/-- Assemble the original good-network event from joined junction and
corridor marks. The junction root is chosen once and shared by all four
incident paths. The placement and intersection premises are deterministic. -/
theorem physicalSlabGraphGood_of_joined_marks (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hproper : k < L) (r : ℕ) (hr : 0 < r) (hmesh : 6 * r < L)
    [NeZero (L / r)] (ω : Finset (SlabInternalEdge k j B))
    (A : CoarseVertex (L / r) → RootedSlabMark j B) (H : CoarseEdge (L / r) → RootedSlabMark j B)
    (hAopen : ∀ v, (A v).edges ⊆ ω) (hHopen : ∀ e, (H e).edges ⊆ ω)
    (hroot : ∀ v, insideWord ((ScanMesh.atSpacing L r hr hmesh).zone (slabScanArcs B hk hproper) v)
      (framedVertexWord (A v).root))
    (hA : ∀ v a, a ∈ (A v).edges →
      insideWord ((ScanMesh.atSpacing L r hr hmesh).zone (slabScanArcs B hk hproper) v) (framedEdgeCode hL j B a))
    (hH : ∀ e a, a ∈ (H e).edges →
      insideWord ((ScanMesh.atSpacing L r hr hmesh).tube (slabScanArcs B hk hproper) e) (framedEdgeCode hL j B a))
    (hstart : ∀ e, ∃ p, markContains (A (edgeStart e)) p ∧ markContains (H e) p)
    (hend : ∀ e, ∃ q, markContains (A (edgeEnd e)) q ∧ markContains (H e) q) :
    physicalSlabGraphGood hL j B hk hproper r hr hmesh ω := by
  let m := ScanMesh.atSpacing L r hr hmesh
  let T := slabScanArcs B hk hproper
  refine ⟨fun v => (A v).root, hroot, ?_⟩
  intro e
  obtain ⟨p, hpA, hpH⟩ := hstart e
  obtain ⟨q, hqA, hqH⟩ := hend e
  have hp := slabTubeReach_of_reach hL (m.tube T e) ω _ (hAopen (edgeStart e))
    (fun a ha => m.zone_start_inside_tube T e (hA (edgeStart e) a ha)) hpA
  have hpq := slabTubeReach_of_reach hL (m.tube T e) ω _ (hHopen e) (hH e) (mark_connected (H e) hpH hqH)
  have hq := slabTubeReach_of_reach hL (m.tube T e) ω _ (hAopen (edgeEnd e))
    (fun a ha => m.zone_end_inside_tube T e (hA (edgeEnd e) a ha))
    (mark_connected (A (edgeEnd e)) hqA Relation.ReflTransGen.refl)
  exact hp.trans (hpq.trans hq)

end
end PaperA.NativeCellGap
-/
-- P1 END PaperA.SlabMacroTubePaths
