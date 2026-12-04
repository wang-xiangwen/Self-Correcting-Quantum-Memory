module

public import PaperA.NativeColdExactLifetime
public import PaperA.NativeStaticSharpFreePaths
public import PaperA.NativeExponentBelowMembrane
public import PaperA.NativeNearCriticalAxialUpper
public import PaperA.NativeNearCriticalSusceptibilityLower
public import PaperA.NativeNearCriticalAxialLower
public import PaperA.NativeNearCriticalAxialExponent

/-!
# III.2 · Exact lifetime exponent for complete KMS rates

Paper label: le:thm:exact-exponent.

Checked Lean declarations:
- `PaperA.Ising.StaticWinding.native_paper_exact_lifetime_exponent`
- `PaperA.Ising.StaticWinding.native_cold_relay_lifetime_deadlines`
- `PaperA.Ising.StaticWinding.native_paper_static_rate_complete`
- `PaperA.Ising.StaticWinding.nativeAxialMass_lt_penalty`
- `PaperA.Ising.StaticWinding.native_exact_exponent_lt_membrane`
- `PaperA.Ising.StaticWinding.native_exact_exponent_vanishing_rate` (takes the
  correlation-length law as a hypothesis. The appended modules prove it.)
- `PaperA.Ising.Xi.native_freeCertificate_of_small_exit_cut`
- `PaperA.Ising.Xi.native_axialMass_ge_of_small_exit_cut`
- `PaperA.Ising.Xi.native_nearCriticalSharpCut`
- `PaperA.Ising.Xi.couplingCorrelationLength_eq_inv_nativeAxialMass`
- `PaperA.Ising.Xi.native_nearCritical_axialCorrelationLength_upper`
- `PaperA.Ising.GaussianReflection.native_torusSusceptibility_deriv_le`
- `PaperA.Ising.GaussianReflection.native_eventually_torus_inverseSusceptibility_le_deficit`
- `PaperA.Ising.Xi.native_torusSusceptibility_le_ball_of_half_cut`
- `PaperA.Ising.Xi.native_nearCritical_deficit_mul_axial_scale_sq_ge`
- `PaperA.Ising.Xi.native_DCP25CorrelationLengthLaw`
- `PaperA.Ising.Xi.native_exact_exponent_vanishing_rate_unconditional`

The axial correlation-length law used in P1 and its penalty-variable
consequence are derived by the appended modules.

The following Lean source blocks belong to this result. The build restores each
block to its original module so that shared imports and private declarations
retain their original scope.
-/

-- P1 SOURCE PaperA.BadStarPaths block
/-
module

public import PaperA.FiniteBadEvents

/-! Counting simple blocking paths in a finite site field from a code for
the eight star directions. The planar crossing alternative is a separate input. -/

@[expose] public section
namespace PaperA.FiniteBadEvents

noncomputable section
open scoped BigOperators Classical

variable {S Ω : Type*}

/-- The visited sites of a path with n steps and a specified first site. -/
inductive SiteWalk (rel : S → S → Prop) : S → ℕ → Finset S → Prop where
  | nil (u : S) : SiteWalk rel u 0 {u}
  | cons {u v : S} {n : ℕ} {A : Finset S} (link : rel u v) (tail : SiteWalk rel v n A) :
      SiteWalk rel u (n + 1) (insert u A)

def walkedSites (step : S → Fin 8 → S) : (n : ℕ) → S → (Fin n → Fin 8) → Finset S
  | 0, u, _ => {u}
  | n + 1, u, code => insert u (walkedSites step n (step u (code 0)) (Fin.tail code))

theorem SiteWalk.exists_code {rel : S → S → Prop} (step : S → Fin 8 → S)
    (hstep : ∀ u v, rel u v → ∃ d, step u d = v)
    {u : S} {n : ℕ} {A : Finset S} (walk : SiteWalk rel u n A) :
    ∃ code : Fin n → Fin 8, walkedSites step n u code = A := by
  induction walk with
  | nil u => exact ⟨Fin.elim0, rfl⟩
  | @cons u v n A huv _ ih =>
    obtain ⟨d, hd⟩ := hstep u v huv
    obtain ⟨code, hc⟩ := ih
    refine ⟨Fin.cons d code, ?_⟩
    simp [walkedSites, hd, hc]

/-- Distinct supports of coded walks of t vertices with no repeated sites. -/
def codedPathSets (step : S → Fin 8 → S) (starts : Finset S) (t : ℕ) : Finset (Finset S) :=
  ((starts ×ˢ (Finset.univ : Finset (Fin (t - 1) → Fin 8))).image
    (fun p => walkedSites step (t - 1) p.1 p.2)).filter (fun A => A.card = t)

theorem codedPathSets_card (step : S → Fin 8 → S) (starts : Finset S) (t : ℕ) :
    (codedPathSets step starts t).card ≤ starts.card * 8 ^ (t - 1) := by
  rw [codedPathSets]
  refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
  simp

theorem SiteWalk.mem_codedPathSets {rel : S → S → Prop} (step : S → Fin 8 → S)
    (hstep : ∀ u v, rel u v → ∃ d, step u d = v) (starts : Finset S)
    {u : S} {t : ℕ} {A : Finset S} (hu : u ∈ starts) (hA : A.card = t)
    (walk : SiteWalk rel u (t - 1) A) : A ∈ codedPathSets step starts t := by
  obtain ⟨code, hcode⟩ := walk.exists_code step hstep
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_image.mpr ⟨(u, code), by simp [hu], hcode⟩, hA⟩

variable [Fintype Ω] [Fintype S]

/-- Equation sharp:eq:rectangle-crossing, conditional on the planar
alternative supplying a self-avoiding bad star blocker. The count of
possible supports and the summation over lengths are proved here. -/
theorem crossing_failure_le_of_bad_star_path (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    (bad : S → Ω → Prop) (joint : ∀ A, eventMass μ (allBad bad A) ≤ (1 / 32 : ℝ) ^ A.card)
    (star : S → S → Prop) (step : S → Fin 8 → S)
    (hstep : ∀ u v, star u v → ∃ d, step u d = v)
    (starts : Finset S) (W H : ℕ) (hW : starts.card ≤ W) (hH : 0 < H)
    (failure : Ω → Prop)
    (blocker : ∀ ω, failure ω → ∃ (t : ℕ) (u : S) (A : Finset S),
      H ≤ t ∧ u ∈ starts ∧ A.card = t ∧ SiteWalk star u (t - 1) A ∧ allBad bad A ω) :
    eventMass μ failure ≤ (W : ℝ) * (1 / 4 : ℝ) ^ H := by
  let M := Fintype.card S + 1
  let sets j := codedPathSets step starts (H + j)
  have size (j : ℕ) (A : Finset S) (ha : A ∈ sets j) : A.card = H + j :=
    (Finset.mem_filter.mp ha).2
  have cover (ω : Ω) (hω : failure ω) :
      ∃ j ∈ Finset.range M, ∃ A ∈ sets j, allBad bad A ω := by
    obtain ⟨t, u, A, ht, hu, hA, hw, hbad⟩ := blocker ω hω
    have hcard : t ≤ Fintype.card S := hA ▸ Finset.card_le_univ A
    have he : H + (t - H) = t := Nat.add_sub_of_le ht
    refine ⟨t - H, Finset.mem_range.mpr (by unfold M; omega), A, ?_, hbad⟩
    change A ∈ codedPathSets step starts (H + (t - H))
    rw [he]
    exact hw.mem_codedPathSets step hstep starts hu hA
  have hcount (j : ℕ) : ((sets j).card : ℝ) ≤ (W : ℝ) * 8 ^ (H + j - 1) := by
    exact_mod_cast (codedPathSets_card step starts (H + j)).trans
      (Nat.mul_le_mul_right _ hW)
  have term (j : ℕ) : (W : ℝ) * 8 ^ (H + j - 1) * (1 / 32 : ℝ) ^ (H + j) =
      (W * (1 / 4 : ℝ) ^ H / 8) * (1 / 4 : ℝ) ^ j := by
    have hsub : H + j - 1 + 1 = H + j := by omega
    have hpow : (8 : ℝ) ^ (H + j - 1) * 8 = 8 ^ (H + j) := by rw [← pow_succ, hsub]
    have hprod : (8 : ℝ) ^ (H + j) * (1 / 32 : ℝ) ^ (H + j) =
        (1 / 4 : ℝ) ^ (H + j) := by rw [← mul_pow]; norm_num
    calc
      _ = (W : ℝ) / 8 * (8 ^ (H + j) * (1 / 32 : ℝ) ^ (H + j)) := by
        rw [← hpow]
        ring
      _ = _ := by rw [hprod, pow_add]; ring
  calc
    _ ≤ ∑ j ∈ Finset.range M, ((sets j).card : ℝ) * (1 / 32 : ℝ) ^ (H + j) :=
      eventMass_le_counted_bad_sets hμ bad failure joint H M sets size cover
    _ ≤ ∑ j ∈ Finset.range M, (W * (1 / 4 : ℝ) ^ H / 8) * (1 / 4 : ℝ) ^ j := by
      apply Finset.sum_le_sum
      intro j _
      rw [← term]
      exact mul_le_mul_of_nonneg_right (hcount j) (by positivity)
    _ = (W * (1 / 4 : ℝ) ^ H / 8) * ∑ j ∈ Finset.range M, (1 / 4 : ℝ) ^ j :=
      (Finset.mul_sum ..).symm
    _ ≤ (W * (1 / 4 : ℝ) ^ H / 8) * 2 :=
      mul_le_mul_of_nonneg_left (finite_geometric_le_two (by norm_num) (by norm_num) M) (by positivity)
    _ ≤ _ := by linarith only [show 0 ≤ (W : ℝ) * (1 / 4 : ℝ) ^ H by positivity]

end
end PaperA.FiniteBadEvents
-/
-- P1 END PaperA.BadStarPaths

-- P1 SOURCE PaperA.FKFreeSurfaceFromWired block
/-
module

public import PaperA.FKSurfaceHalfBoxGap
public import PaperA.FKFreeSurfaceThreshold

/-! The finite and dominated-convergence parts of the wired-to-free
surface-order argument. Its external hypotheses are a wired surface-order
estimate and decay of the normalized half-space contact gap. -/

@[expose] public section
namespace PaperA.FK.LocalArmDensity

noncomputable section
open scoped Classical Topology
open PaperA.Ising.FreeLatticeBox
open Filter MeasureTheory Set

/-- A uniform wired exponent on aspect ratios up to the supplied cutoff,
along unbounded scales for each ratio. -/
def WiredSurfaceOrderBelow (p b cutoff : ℝ) : Prop :=
  ∀ δ ∈ Ioc (0:ℝ) cutoff, ∀ L₀ : ℕ, ∃ L ≥ L₀,
    let d := ⌊δ*(L : ℝ)⌋₊
    graphEvent (surfaceWiredGraph L L d) (Sum.elim (fun _ => p) (fun _ => 1))
      (fun ω => ¬ surfaceRectangleCrossing L L d ω.toLeft) ≤ Real.exp (-(b*(L : ℝ)^3))

/-- Wired surface-order disconnection for all positive aspect ratios up to one. -/
def WiredSurfaceOrder (p b : ℝ) : Prop := WiredSurfaceOrderBelow p b 1

/-- The upper and lower local laws have the same limiting contact
occupation for each strictly positive base-bond parameter. -/
def HalfSpaceContactMixing (p : ℝ) : Prop :=
  ∀ t ∈ Ioc (0:ℝ) p, Tendsto (fun n => halfBoxOccupationGap n p t) atTop (𝓝 0)

private theorem endRim_cost_le {L d k : ℕ} (hL : 1 ≤ L) {p b : ℝ}
    (hp : 0 < p ∧ p < 1)
    (large : 864*((k : ℝ)+2)*p/(1-p) ≤ (b/4)*(L : ℝ)) :
    ((surfaceEndRimBonds L L d (k+1)).card : ℝ)*p/(1-p) ≤ (b/4)*(L : ℝ)^3 := by
  have count : ((surfaceEndRimBonds L L d (k+1)).card : ℝ) ≤
      96*((k : ℝ)+2)*(2*(L : ℝ)+1)^2 := by
    exact_mod_cast surfaceEndRimBonds_card_le (T := L) (d := d) le_rfl (k+1)
  have L₁ : (1:ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have count' : ((surfaceEndRimBonds L L d (k+1)).card : ℝ) ≤
      864*((k : ℝ)+2)*(L : ℝ)^2 := by
    calc
      _ ≤ 96*((k : ℝ)+2)*(2*(L : ℝ)+1)^2 := count
      _ ≤ 96*((k : ℝ)+2)*(3*(L : ℝ))^2 := by
        gcongr
        linarith
      _ = _ := by ring
  calc
    _ ≤ (864*((k : ℝ)+2)*(L : ℝ)^2)*p/(1-p) := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right count' hp.1.le)
        (sub_nonneg.mpr hp.2.le)
    _ = (864*((k : ℝ)+2)*p/(1-p))*(L : ℝ)^2 := by ring
    _ ≤ ((b/4)*(L : ℝ))*(L : ℝ)^2 := mul_le_mul_of_nonneg_right large (by positivity)
    _ = _ := by ring

private theorem farFace_cost_le {L d k : ℕ} (hL : 1 ≤ L) {a b : ℝ} (hb : 0 < b)
    (small : a ≤ b/1728) :
    ((surfaceFarFaceBonds L L d (k+1)).card : ℝ)*a ≤ (b/4)*(L : ℝ)^3 := by
  have sub : surfaceFarFaceBonds L L d (k+1) ⊆ surfaceFaceBonds L L d := by
    intro e he
    have h : e ∈ surfaceFaceBonds L L d ∧ e ∉ surfaceEndRimBonds L L d (k+1) := by
      simpa only [surfaceFarFaceBonds,Finset.mem_sdiff] using he
    exact h.1
  have count : ((surfaceFarFaceBonds L L d (k+1)).card : ℝ) ≤ 16*(2*(L : ℝ)+1)^3 := by
    exact_mod_cast (Finset.card_le_card sub).trans (surfaceFaceBonds_card_le (d := d) le_rfl)
  have L₁ : (1:ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  calc
    _ ≤ ((surfaceFarFaceBonds L L d (k+1)).card : ℝ)*(b/1728) :=
      mul_le_mul_of_nonneg_left small (by positivity)
    _ ≤ (16*(2*(L : ℝ)+1)^3)*(b/1728) :=
      mul_le_mul_of_nonneg_right count (by positivity)
    _ ≤ (16*(3*(L : ℝ))^3)*(b/1728) := by
      gcongr
      linarith
    _ = _ := by ring

private theorem lateral_cost_le {δ b : ℝ} (hδ : 0 < δ) (small : δ ≤ b/648)
    {L d : ℕ} (hL : 1 ≤ L) (hd : d ≤ L) (scale : 1 ≤ δ*(L : ℝ))
    (aspect : (d : ℝ) ≤ δ*(L : ℝ)) :
    (Fintype.card (SurfaceLateralWire L L d) : ℝ)*Real.log 2 ≤ (b/4)*(L : ℝ)^3 := by
  have count := surfaceLateralWire_card_le_surfaceOrder le_rfl hd hL scale aspect
  have log_lo : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have log_hi : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  calc
    _ ≤ (162*δ*(L : ℝ)^3)*Real.log 2 := mul_le_mul_of_nonneg_right count log_lo
    _ ≤ (162*δ*(L : ℝ)^3)*1 := mul_le_mul_of_nonneg_left log_hi (by positivity)
    _ = (162*δ)*(L : ℝ)^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

set_option maxHeartbeats 4500000 in
/-- The wired exponent survives the two boundary comparisons. First choose
a thin rectangle and a fixed patch size. After that the near-rim cost is
only quadratic, while the other two costs consume a fixed part of the exponent. -/
theorem freeSurfaceOrder_of_wiredBelow_and_halfBoxMixing {p b cutoff : ℝ} (hp : 0 < p ∧ p < 1)
    (hb : 0 < b) (hcutoff : 0 < cutoff)
    (wired : WiredSurfaceOrderBelow p b cutoff) (mixing : HalfSpaceContactMixing p) :
    FreeSurfaceOrder p := by
  let δ : ℝ := min (min (1/2) (b/648)) cutoff
  have δpos : 0 < δ := lt_min (lt_min (by norm_num) (by positivity)) hcutoff
  have δthin : δ ≤ 1 := (min_le_left _ _).trans ((min_le_left _ _).trans (by norm_num))
  have δcost : δ ≤ b/648 := (min_le_left _ _).trans (min_le_right _ _)
  let a := δ/2
  have apos : 0 < a := by dsimp [a]; positivity
  let g (n : ℕ) := halfBoxOccupationGap n p
  have integrated := integral_occupationDifference_tendsto_zero hp.1 hp.2 g
    (halfBoxOccupationGap_measurable · p)
    (fun n t h => halfBoxOccupationGap_bounds n ⟨hp.1.le,hp.2.le⟩ ⟨h.1.le,(h.2.trans hp.2.le)⟩)
    mixing
  have eventually_small :
      ∀ᶠ n in atTop, (∫ t in (0:ℝ)..p, g n t/(t*(1-t))) < b/1728 := by
    apply (tendsto_order.1 integrated.2).2
    positivity
  obtain ⟨k,small⟩ := eventually_small.exists
  let c : ℝ := 864*((k : ℝ)+2)*p/(1-p)
  obtain ⟨M,hM⟩ := exists_nat_ge (max 1 (max (((k : ℝ)+4)/a) (c/(b/4))))
  refine ⟨1,le_rfl,a,apos,b/4,by positivity,?_⟩
  intro L₀
  obtain ⟨L,hL,estimate⟩ := wired δ ⟨δpos,min_le_right _ _⟩ (max L₀ M)
  have hML : M ≤ L := (le_max_right _ _).trans hL
  have hcut : max 1 (max (((k : ℝ)+4)/a) (c/(b/4))) ≤ (L : ℝ) :=
    hM.trans (by exact_mod_cast hML)
  have L₁ℝ : (1:ℝ) ≤ (L : ℝ) := (le_max_left _ _).trans hcut
  have L₁ : 1 ≤ L := by exact_mod_cast L₁ℝ
  have hmid : max (((k : ℝ)+4)/a) (c/(b/4)) ≤ (L : ℝ) := (le_max_right _ _).trans hcut
  have kL : (k : ℝ)+4 ≤ a*(L : ℝ) := by
    have h := (div_le_iff₀ apos).mp ((le_max_left _ _).trans hmid)
    simpa only [mul_comm] using h
  have cL : c ≤ (b/4)*(L : ℝ) := by
    have h := (div_le_iff₀ (by positivity : 0 < b/4)).mp ((le_max_right _ _).trans hmid)
    simpa only [mul_comm] using h
  let d := ⌊δ*(L : ℝ)⌋₊
  let r := ⌊a*(L : ℝ)⌋₊
  have dcast : (d : ℝ) ≤ δ*(L : ℝ) := Nat.floor_le (by positivity)
  have rcast : (r : ℝ) ≤ a*(L : ℝ) := Nat.floor_le (by positivity)
  have dnext : δ*(L : ℝ) < (d : ℝ)+1 := Nat.lt_floor_add_one _
  have rnext : a*(L : ℝ) < (r : ℝ)+1 := Nat.lt_floor_add_one _
  have hd : d ≤ L := by
    have h : (d : ℝ) ≤ (L : ℝ) := dcast.trans (by
      simpa using mul_le_mul_of_nonneg_right δthin (show 0 ≤ (L : ℝ) by positivity))
    exact_mod_cast h
  have hr : 0 < r := by
    by_contra! h
    have hz : r = 0 := by omega
    rw [hz,Nat.cast_zero] at rnext
    linarith [show 0 ≤ (k : ℝ) by positivity]
  have sep : r+(k+1) < d := by
    have h : (r : ℝ)+((k : ℝ)+1) < (d : ℝ) := by
      dsimp only [a] at kL rcast
      linarith
    exact_mod_cast h
  have scale : 1 ≤ δ*(L : ℝ) := by
    dsimp only [a] at kL
    linarith [show 0 ≤ (k : ℝ) by positivity]
  have outer := (surfaceWired_innerFailure_le_outer hd (by omega : r ≤ d) ⟨hp.1.le,hp.2.le⟩).trans estimate
  have transfer := freeTransverseFailure_le_exp_of_wiredRectangle hd (by omega : r < d) hr
    (k+1) hp.1 hp.2 (g k) (integrated.1 k)
    (fun t ht e he => surfaceFarFace_occupationDrop_le le_rfl hd hr sep hp ht he)
    (-(b*(L : ℝ)^3)) outer
  have lat := lateral_cost_le δpos δcost L₁ hd scale dcast
  have near := endRim_cost_le (d := d) L₁ hp cL
  have far := farFace_cost_le (d := d) (k := k) L₁ hb small.le
  have goal : graphEvent (boxGraph L) (fun _ => p) (fun ω => ¬ FreeTransverseCrossing L L r ω) ≤
      Real.exp (-(b/4*(L : ℝ)^3)) := transfer.trans (Real.exp_le_exp.mpr (by linarith))
  refine ⟨L,(le_max_left _ _).trans hL,?_⟩
  have radius : ⌊(1:ℝ)*(L : ℝ)⌋₊ = L := by simp
  let bound (T : ℕ) := graphEvent (boxGraph T) (fun _ => p)
    (fun ω => ¬ FreeTransverseCrossing T L r ω) ≤ Real.exp (-(b/4*(L : ℝ)^3))
  change bound ⌊(1:ℝ)*(L : ℝ)⌋₊
  exact Eq.mpr (congrArg bound radius) goal

theorem freeSurfaceOrder_of_wired_and_halfBoxMixing {p b : ℝ} (hp : 0 < p ∧ p < 1)
    (hb : 0 < b) (wired : WiredSurfaceOrder p b) (mixing : HalfSpaceContactMixing p) :
    FreeSurfaceOrder p :=
  freeSurfaceOrder_of_wiredBelow_and_halfBoxMixing hp hb zero_lt_one wired mixing

end
end PaperA.FK.LocalArmDensity

namespace PaperA.FK.SlabEnlargement

open PaperA.FK.LocalArmDensity

/-- Appendix D.1 from the two remaining infinite-volume inputs at an
intermediate random-cluster parameter below the slab parameter. -/
theorem exists_admissibleTriple_of_wired_and_halfBoxMixing {p q b : ℝ}
    (hp : 0 < p ∧ p < 1) (hpq : p < q) (hq : q < 1) (hb : 0 < b)
    (wired : WiredSurfaceOrder p b) (mixing : HalfSpaceContactMixing p) :
    ∃ k c r₀, AdmissibleTriple q k c r₀ :=
  exists_admissibleTriple_of_free_surfaceOrder hp.1 hpq hq
    (freeSurfaceOrder_of_wired_and_halfBoxMixing hp hb wired mixing)

end PaperA.FK.SlabEnlargement
-/
-- P1 END PaperA.FKFreeSurfaceFromWired

-- P1 SOURCE PaperA.IsingBondOccupation block
/-
module

public import PaperA.IsingBoltzmann

/-! The finite Edwards–Sokal relation for a single labelled bond,
including loops and edge-dependent couplings. -/

@[expose] public section
namespace PaperA.Ising

noncomputable section
open scoped Classical BigOperators
open PaperA.FK

variable {V E : Type*} [Fintype V] [Fintype E]

private def jointSpinBond (G : Graph V E) (p : E → ℝ) (η : Finset E) (s : Bits V) : ℝ :=
  if s ∈ spins G η then ∏ e, bondFactor p η e else 0

private theorem sum_jointSpinBond_spins (G : Graph V E) (p : E → ℝ) (η : Finset E) :
    (∑ s, jointSpinBond G p η s) = weight G p η := by
  simp only [jointSpinBond,← Finset.sum_filter]
  rw [← Finset.sum_attach]
  let eq : {s : Bits V // s ∈ (Finset.univ : Finset (Bits V)).filter (· ∈ spins G η)} ≃ spins G η :=
    Equiv.subtypeEquivRight (by simp)
  change (∑ s : {s : Bits V // s ∈ (Finset.univ : Finset (Bits V)).filter (· ∈ spins G η)},
    (fun _ : spins G η => ∏ e, bondFactor p η e) (eq s)) = _
  refine (Equiv.sum_comp eq (fun _ : spins G η => ∏ e, bondFactor p η e)).trans ?_
  have count : (Fintype.card (spins G η) : ℝ) = 2 ^ clusters G η := by
    have hc := Module.natCard_eq_pow_finrank (K := Bit) (V := spins G η)
    rw [Nat.card_zmod,spin_dimension,Nat.card_eq_fintype_card] at hc
    exact_mod_cast hc
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,count,weight]

omit [Fintype V] in
private theorem jointSpinBond_selected (G : Graph V E) (p : E → ℝ) (η : Finset E) (s : Bits V) :
    jointSpinBond G p η s = selected η
      (fun e => if s (G.src e) = s (G.dst e) then p e else 0) (fun e => 1-p e) := by
  by_cases hs : s ∈ spins G η
  · rw [jointSpinBond,ite_eq_left hs,selected]
    apply Finset.prod_congr rfl
    intro e _
    by_cases he : e ∈ η
    · simp [bondFactor,he,hs e he]
    · simp [bondFactor,he]
  · change ¬ ∀ e ∈ η, s (G.src e) = s (G.dst e) at hs
    push Not at hs
    obtain ⟨e,he,hne⟩ := hs
    have no : s ∉ spins G η := fun h => hne (h e he)
    rw [jointSpinBond,ite_eq_right no,selected]
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ e)
    simp [he,hne]

private theorem jointSpinBond_partition (G : Graph V E) (p : E → ℝ) :
    (∑ s : Bits V, spinBondWeight G p s) = partition G p := by
  have mass (s : Bits V) : spinBondWeight G p s = ∑ η, jointSpinBond G p η s := by
    simp_rw [jointSpinBond_selected,sum_selected,spinBondWeight,add_comm]
  simp_rw [mass]
  rw [Finset.sum_comm]
  simp only [sum_jointSpinBond_spins,partition]

omit [Fintype V] in
private theorem jointSpinBond_occupied (G : Graph V E) (p : E → ℝ) (e : E) (s : Bits V) :
    (∑ η, if e ∈ η then jointSpinBond G p η s else 0) =
      if s (G.src e) = s (G.dst e) then p e * spinBondWeight G p s else 0 := by
  let a (f : E) := if s (G.src f) = s (G.dst f) then p f else 0
  let b (f : E) := if f = e then 0 else 1-p f
  have point (η : Finset E) : (if e ∈ η then jointSpinBond G p η s else 0) = selected η a b := by
    by_cases he : e ∈ η
    · rw [ite_eq_left he,jointSpinBond_selected,selected,selected]
      apply Finset.prod_congr rfl
      intro f _
      by_cases h : f ∈ η
      · simp only [h,ite_true,a]
      · have diff : f ≠ e := fun eq => h (eq ▸ he)
        simp only [h,ite_false,b,diff]
    · rw [ite_eq_right he,selected]
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ e)
      simp [he,b]
  simp_rw [point]
  rw [sum_selected,← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e)]
  by_cases he : s (G.src e) = s (G.dst e)
  · rw [ite_eq_left he,spinBondWeight,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e)]
    have head : 1 - p e + (if s (G.src e) = s (G.dst e) then p e else 0) = 1 := by simp [he]
    rw [head,one_mul]
    simp only [a,b,he,ite_true,add_zero]
    apply congrArg (p e * ·)
    apply Finset.prod_congr rfl
    intro f hf
    rw [ite_eq_right (Finset.mem_erase.mp hf).1,add_comm]
  · simp [a,b,he]

/-- At fixed graph and couplings, open-bond probability is its edge
parameter times the probability of equal endpoint spins. -/
theorem graphEvent_occupied_eq_spinCorrelation (G : Graph V E) {p : E → ℝ}
    (hp : admissible p) (e : E) :
    graphEvent G p (fun η => e ∈ η) =
      p e * ((1+spinCorrelation G p (G.src e) (G.dst e))/2) := by
  let W := spinBondWeight G p
  let same (s : Bits V) := s (G.src e) = s (G.dst e)
  let m := ∑ s, if same s then W s else 0
  have numerator :
      (∑ η, if e ∈ η then weight G p η else 0) = p e * m := by
    have point (η : Finset E) : (if e ∈ η then weight G p η else 0) =
        ∑ s, if e ∈ η then jointSpinBond G p η s else 0 := by
      by_cases he : e ∈ η <;> simp [he,sum_jointSpinBond_spins]
    simp_rw [point]
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [jointSpinBond_occupied]
    by_cases h : same s <;> simp [same,W,h] at *
  have sign (s : Bits V) :
      W s + spinSign (s (G.src e)+s (G.dst e))*W s = 2*(if same s then W s else 0) := by
    by_cases hs : same s
    · have h : s (G.src e) = s (G.dst e) := hs
      simp only [hs,h,ZModModule.add_self,spinSign_zero,one_mul,ite_true]
      ring
    · have h : s (G.src e)+s (G.dst e) ≠ 0 := by
        intro hz
        exact hs (add_left_cancel (hz.trans (ZModModule.add_self _).symm)).symm
      simp [spinSign,h,hs]
  have moments : partition G p +
      (∑ s : Bits V, spinSign (s (G.src e)+s (G.dst e))*W s) = 2*m := by
    rw [← jointSpinBond_partition G p,← Finset.sum_add_distrib,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun s _ => sign s)
  have occupied : graphEvent G p (fun η => e ∈ η) =
      (∑ η, if e ∈ η then weight G p η else 0) / partition G p := by
    unfold graphEvent
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun η _ => by by_cases h : e ∈ η <;> simp [h,graphLaw])
  rw [occupied,numerator,spinCorrelation,jointSpinBond_partition G p]
  change p e * m / partition G p = p e * ((1+_)/2)
  have hZ := (partition_pos G hp).ne'
  field_simp
  linear_combination -(p e) * moments

/-- The same identity with the actual Ising couplings. -/
theorem graphEvent_occupied_eq_isingCorrelation (G : Graph V E) (K : E → ℝ)
    (hK : ∀ e, 0 ≤ K e) (e : E) :
    let p (f : E) := 1 - Real.exp (-2*K f)
    graphEvent G p (fun η => e ∈ η) =
      p e * ((1+isingCorrelation G K (G.src e) (G.dst e))/2) := by
  let p (f : E) := 1 - Real.exp (-2*K f)
  have pEq : bondFromActivity (fun f => Real.tanh (K f)) = p := funext (fk_parameter_tanh K)
  have hp : admissible p := by
    intro f
    change 0 ≤ 1 - Real.exp (-2*K f) ∧ 1 - Real.exp (-2*K f) ≤ 1
    have exp_le := Real.exp_le_one_iff.mpr (by linarith [hK f] : -2*K f ≤ 0)
    have exp_pos := Real.exp_pos (-2*K f)
    constructor <;> linarith
  rw [isingCorrelation_eq_spinBond,pEq]
  exact graphEvent_occupied_eq_spinCorrelation G hp e

end
end PaperA.Ising
-/
-- P1 END PaperA.IsingBondOccupation

-- P1 SOURCE PaperA.IsingStaticBallMatchedPlus block
/-
module

public import PaperA.IsingStaticBallBoundaryResponse
public import PaperA.IsingStaticCoverBallPlus

/-! Common all-plus endpoint laws consume the boundary response in a
small ball and the exact geometry of matched deletion patterns. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus
open PaperA.Relay.Exchange

variable {L : ℕ} [NeZero L] [NeZero (2*L)]

private theorem ordered_below_plus_of_nonneg {V E : Type*} [Fintype V] [Fintype E]
    (G : Graph V E) (B : Finset V) (K : E → ℝ) (hK : ∀ e, 0 ≤ K e) (u v : ↥B) :
    ∃ joint, UpperBondCoupling (isingBondMarginal G K u.val v.val)
      (allPlusInteriorBondMarginal G B K u v) joint := by
  exact isingBondMarginal_ordered_below_all_plus G B K hK u v
    (fieldOrderedBondCouplings_of_nonneg (interiorGraph G B) (fun e => K e.val) (fun e => hK e.val))

private def canonicalMagnetization {V E : Type*} [Finite V] [Finite E]
    (G : Graph V E) (K : E → ℝ) (b : V → ℝ) (z : V) (t : ℝ) : ℝ :=
  @fieldIsingMagnetization V E (Fintype.ofFinite V) (Fintype.ofFinite E) G K b z t

private theorem fieldIsingMagnetization_eq_canonical {V E : Type*} [iv : Fintype V] [ie : Fintype E]
    (G : Graph V E) (K : E → ℝ) (b : V → ℝ) (z : V) (t : ℝ) :
    fieldIsingMagnetization G K b z t = canonicalMagnetization G K b z t :=
  congrArg₂ (fun v e => @fieldIsingMagnetization V E v e G K b z t)
    (Subsingleton.elim iv (Fintype.ofFinite V)) (Subsingleton.elim ie (Fintype.ofFinite E))

set_option maxHeartbeats 450000 in
theorem matchedBondPlusInput_of_ball_field_inputs (hL : 5 ≤ L)
    {w A m : ℝ} (hA : 0 ≤ A) (hm : 0 ≤ m) (hGHS : NonnegativeFieldMagnetizationConcavity)
    (hDecay : BallInteriorCorrelationDecay w A m) {R : ℕ} (hR : 2*(R+1) < L) (hR₁ : 1 ≤ R) :
    MatchedBondPlusInput hL R w (4*ballBoundaryResponseBound w A m R) := by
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
  obtain ⟨left,hleft⟩ := ordered_below_plus_of_nonneg (graph L) B₀ K₀ hK₀ (f.vertex a) (f.vertex b)
  obtain ⟨right,hright⟩ := ordered_below_plus_of_nonneg (graph (2*L)) B K hK a b
  rw [hPlus] at hleft
  refine ⟨ν,left,right,hleft,hright,?_⟩
  have hMa := native_ball_boundary_response (L := 2*L) (by omega) hA hm hGHS hDecay u
    (by omega : 2*(R+1) < 2*L) (Finset.univ \ T) a (by change distance u u ≤ 1; omega)
  have hMb := native_ball_boundary_response (L := 2*L) (by omega) hA hm hGHS hDecay u
    (by omega : 2*(R+1) < 2*L) (Finset.univ \ T) b hv
  simp only [ν,allPlusInteriorBondMarginal,fieldIsingBondMarginal_first_mean,fieldIsingBondMarginal_second_mean]
  dsimp only [B,K]
  simp only [fieldIsingMagnetization_eq_canonical] at hMa hMb ⊢
  linarith only [hMa,hMb]

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticBallMatchedPlus

-- P1 SOURCE PaperA.IsingStaticBoundaryFieldSupport block
/-
module

public import PaperA.IsingStaticBoundaryGibbs
public import PaperA.IsingStaticCoverLocalDeletion

/-! The all-plus field is supported on the actual inner boundary.
On the four-torus each field is bounded by eight incident couplings. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.Ising PaperA.FK.Torus PaperA.Ising.Torus PaperA.Relay.Exchange

variable {V E : Type*} [Fintype V] [Fintype E]

def hasBoundaryBondAt (G : Graph V E) (B : Finset V) (u : ↥B) (e : E) : Prop :=
  (G.src e = u.val ∧ G.dst e ∉ B) ∨ (G.dst e = u.val ∧ G.src e ∉ B)

def boundaryBondsAt (G : Graph V E) (B : Finset V) (u : ↥B) : Finset E :=
  Finset.univ.filter (hasBoundaryBondAt G B u)

def interiorBoundarySites (G : Graph V E) (B : Finset V) : Finset (↥B) :=
  Finset.univ.filter fun u => (boundaryBondsAt G B u).Nonempty

theorem exteriorSpinField_all_plus_eq_boundary_sum (G : Graph V E) (B : Finset V) (K : E → ℝ)
    (u : ↥B) :
    exteriorSpinField G B K 0 u = ∑ e ∈ boundaryBondsAt G B u, K e := by
  unfold exteriorSpinField boundaryBondsAt
  rw [Finset.sum_apply,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hs : G.src e ∈ B <;> by_cases hd : G.dst e ∈ B
  · simp [crossingFieldContribution,hasBoundaryBondAt,hs,hd]
  · by_cases hu : G.src e = u.val
    · have he : (⟨G.src e,hs⟩ : ↥B) = u := Subtype.ext hu
      simp [crossingFieldContribution,hasBoundaryBondAt,hs,hd,hu,he]
    · have he : (⟨G.src e,hs⟩ : ↥B) ≠ u := fun h => hu (congrArg Subtype.val h)
      simp [crossingFieldContribution,hasBoundaryBondAt,hs,hd,hu,he,Ne.symm he]
  · by_cases hu : G.dst e = u.val
    · have he : (⟨G.dst e,hd⟩ : ↥B) = u := Subtype.ext hu
      simp [crossingFieldContribution,hasBoundaryBondAt,hs,hd,hu,he]
    · have he : (⟨G.dst e,hd⟩ : ↥B) ≠ u := fun h => hu (congrArg Subtype.val h)
      simp [crossingFieldContribution,hasBoundaryBondAt,hs,hd,hu,he,Ne.symm he]
  · have hs' : G.src e ≠ u.val := fun h => hs (h.symm ▸ u.property)
    have hd' : G.dst e ≠ u.val := fun h => hd (h.symm ▸ u.property)
    simp [crossingFieldContribution,hasBoundaryBondAt,hs,hd,hs',hd']

theorem exteriorSpinField_all_plus_outside_boundary (G : Graph V E) (B : Finset V) (K : E → ℝ)
    (u : ↥B) (hu : u ∉ interiorBoundarySites G B) :
    exteriorSpinField G B K 0 u = 0 := by
  rw [exteriorSpinField_all_plus_eq_boundary_sum]
  have h : ¬ (boundaryBondsAt G B u).Nonempty := fun h =>
    hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty]

theorem exteriorSpinField_all_plus_le_degree (G : Graph V E) (B : Finset V) (K : E → ℝ)
    {Kmax : ℝ} (hKmax : 0 ≤ Kmax) (hK : ∀ e, K e ≤ Kmax) (u : ↥B) :
    exteriorSpinField G B K 0 u ≤ ((incidentEdges G u.val).card : ℝ)*Kmax := by
  rw [exteriorSpinField_all_plus_eq_boundary_sum]
  have hsub : boundaryBondsAt G B u ⊆ incidentEdges G u.val := by
    intro e he
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rcases (Finset.mem_filter.mp he).2 with h | h
    · exact .inl h.1
    · exact .inr h.1
  calc
    _ ≤ ∑ _e ∈ boundaryBondsAt G B u, Kmax := Finset.sum_le_sum fun _ _ => hK _
    _ = ((boundaryBondsAt G B u).card : ℝ)*Kmax := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) hKmax

section Torus
variable {L : ℕ} [NeZero L]

def finiteGraphBall (u : Vertex L) (R : ℕ) : Finset (Vertex L) :=
  Finset.univ.filter fun v => distance u v ≤ R

@[simp] theorem mem_finiteGraphBall (u v : Vertex L) (R : ℕ) :
    v ∈ finiteGraphBall u R ↔ distance u v ≤ R := by simp [finiteGraphBall]

theorem finiteGraphBall_card_le (u : Vertex L) {R : ℕ} (hR : 2*R < L) :
    (finiteGraphBall u R).card ≤ (2*R+1)^4 := by
  have hsub : finiteGraphBall u R ⊆ supBall u R := by
    intro v hv
    apply mem_supBall.mpr
    intro j
    exact (Finset.single_le_sum (f := fun i => coordDistance (u i) (v i))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans ((mem_finiteGraphBall u v R).mp hv)
  exact (Finset.card_le_card hsub).trans_eq (supBall_card u hR)

theorem interiorBoundarySites_card_le_ball (center : Vertex L) {R : ℕ} (hR : 2*R < L) :
    (interiorBoundarySites (graph L) (finiteGraphBall center R)).card ≤ (2*R+1)^4 := by
  exact (by simpa only [Fintype.card_coe] using
    Finset.card_le_univ (interiorBoundarySites (graph L) (finiteGraphBall center R)) :
      (interiorBoundarySites (graph L) (finiteGraphBall center R)).card ≤
        (finiteGraphBall center R).card).trans (finiteGraphBall_card_le center hR)

theorem finiteGraphBall_boundary_site_distance (hL : 5 ≤ L) (center : Vertex L) (R : ℕ)
    (u : ↥(finiteGraphBall center R))
    (hu : u ∈ interiorBoundarySites (graph L) (finiteGraphBall center R)) :
    distance center u.val = R := by
  have hInside := (mem_finiteGraphBall center u.val R).mp u.property
  obtain ⟨e,he⟩ := (Finset.mem_filter.mp hu).2
  have hedge : hasBoundaryBondAt (graph L) (finiteGraphBall center R) u e := (Finset.mem_filter.mp he).2
  have hOutside : ∃ v, R < distance center v ∧ distance u.val v ≤ 1 := by
    rcases hedge with ⟨hs,hd⟩ | ⟨hd,hs⟩
    · exact ⟨(graph L).dst e,lt_of_not_ge (fun h => hd ((mem_finiteGraphBall _ _ _).mpr h)),
        bond_endpoints_distance_le hL e (.inl hs) (.inr rfl)⟩
    · exact ⟨(graph L).src e,lt_of_not_ge (fun h => hs ((mem_finiteGraphBall _ _ _).mpr h)),
        bond_endpoints_distance_le hL e (.inr hd) (.inl rfl)⟩
  obtain ⟨v,hv,hd⟩ := hOutside
  have ht := distance_triangle center u.val v
  omega

theorem torus_all_plus_field_le_eight (hL : 5 ≤ L) (B : Finset (Vertex L)) (K : Bond L → ℝ)
    {Kmax : ℝ} (hKmax : 0 ≤ Kmax) (hK : ∀ e, K e ≤ Kmax) (u : ↥B) :
    exteriorSpinField (graph L) B K 0 u ≤ 8*Kmax := by
  apply (exteriorSpinField_all_plus_le_degree (graph L) B K hKmax hK u).trans
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast torus_degree_le_eight hL u.val) hKmax

end Torus
end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticBoundaryFieldSupport

-- P1 SOURCE PaperA.IsingStaticCurrentNormalization block
/-
module

public import PaperA.IsingStaticWinding
public import PaperA.RelayCavityNullLaw

/-! Relate the exact homology partition ratio to a sourceless current
event, with the factor sixteen from the finite rank normalizer. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators ENNReal NNReal
open PaperA.FK PaperA.Ising PaperA.Relay.Current

variable {V E : Type*} [Fintype V] [Fintype E]

private theorem retain_support_weight (w : ℝ) (A : Finset E) :
    gibbsWeight (fun _ => w) (edgeBits A) = sourceWeight (fun _ => Real.exp (-w)) A := by
  rw [gibbsWeight_const_pow]
  change Real.exp (-w) ^ (edgeSupport (edgeBits A)).card = _
  simp [edgeSupport_edgeBits, sourceWeight]

private theorem parity_class_mass (G : Graph V E) (w : ℝ) (K : ℝ≥0)
    (hK : Real.tanh (K : ℝ) = Real.exp (-w))
    (H : Bits E →ₗ[Bit] Bits (Fin 4)) (b : Bits (Fin 4)) :
    currentEventMass G Finset.univ (fun _ => K) 0 (fun A => H (edgeBits A) = b) =
      coshFactor (Finset.univ : Finset E) (fun _ => K) *
        ENNReal.ofReal (classPartition G (fun _ => w) H b) := by
  rw [currentEventMass_eq_paritySubgraphMass]
  congr 1
  unfold classPartition paritySubgraphMass
  rw [← Equiv.sum_comp edgeBitsEquiv,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => by split <;> first | exact Finset.prod_nonneg (fun _ _ => by split <;> positivity) | rfl)]
  apply Finset.sum_congr rfl
  intro A _
  have hEquiv : edgeBitsEquiv A = edgeBits A := rfl
  simp only [hEquiv]
  have hv : maskedTanh (Finset.univ : Finset E) (fun _ => K) = fun _ => Real.exp (-w) := by
    funext e
    simp [maskedTanh, hK]
  rw [hv, retain_support_weight]
  by_cases h : even G (edgeBits A) ∧ H (edgeBits A) = b
  · have he : (incident G).mulVecLin (edgeBits A) = 0 := h.1
    simp [he, h]
  · have he : ¬((incident G).mulVecLin (edgeBits A) = 0 ∧ H (edgeBits A) = b) := h
    simp only [he, h, ite_false, ENNReal.ofReal_zero]

private theorem sourceless_partition_eq (G : Graph V E) (w : ℝ) (K : ℝ≥0)
    (hK : Real.tanh (K : ℝ) = Real.exp (-w)) :
    currentPartition G Finset.univ (fun _ => K) 0 =
      coshFactor (Finset.univ : Finset E) (fun _ => K) *
        ENNReal.ofReal (evenPartition G (fun _ => w)) := by
  let Z : Bits E →ₗ[Bit] Bits (Fin 4) := 0
  have hv := parity_class_mass G w K hK Z 0
  simpa [currentEventMass, currentPartition, classPartition, evenPartition, Z] using hv

theorem class_ratio_mul_currentPartition_le (G : Graph V E) (w : ℝ) (hw : 0 ≤ w)
    (K : ℝ≥0) (hK : Real.tanh (K : ℝ) = Real.exp (-w))
    (H : Bits E →ₗ[Bit] Bits (Fin 4)) (b : Bits (Fin 4))
    (event : (E → ℕ) → Prop)
    (hEvent : ∀ n : CurrentOn G Finset.univ 0, H (edgeBits (parity n.val)) = b → event n.val) :
    ENNReal.ofReal (classPartition G (fun _ => w) H b /
      classPartition G (fun _ => w) H 0) * currentPartition G Finset.univ (fun _ => K) 0 ≤
      16 * ∑' n : CurrentOn G Finset.univ 0, if event n.val then currentWeight (fun _ => K) n.val else 0 := by
  let Zb := classPartition G (fun _ => w) H b
  let Z0 := classPartition G (fun _ => w) H 0
  let Ze := evenPartition G (fun _ => w)
  let c := coshFactor (Finset.univ : Finset E) (fun _ => K)
  have hZe : 0 < Ze := by
    have h := even_partition_normalized G (fun _ => w) (fun _ => hw)
    exact pos_of_mul_pos_right (show 0 < prefactor G (parameter (fun _ => w)) * Ze by
      rw [show prefactor G (parameter (fun _ => w)) * Ze = 1 from h]; norm_num)
      (prefactor_pos G (parameter_mem (fun _ => hw))).le
  have hZ0 := zero_class_partition_ge_even_div_sixteen G (fun _ => w) (fun _ => hw) H
  have hz : 0 < Z0 := (div_pos hZe (by norm_num : (0 : ℝ) < 16)).trans_le hZ0
  have hb : 0 ≤ Zb := by
    apply Finset.sum_nonneg
    intro s _
    split
    · exact Finset.prod_nonneg fun _ _ => by split <;> positivity
    · rfl
  have hbound : (Zb / Z0) * Ze ≤ 16 * Zb := by
    have h16 : Ze / Z0 ≤ 16 := (div_le_iff₀ hz).mpr (by linarith)
    calc
      _ = Zb * (Ze / Z0) := by ring
      _ ≤ Zb * 16 := mul_le_mul_of_nonneg_left h16 hb
      _ = _ := mul_comm _ _
  have hCur : currentEventMass G Finset.univ (fun _ => K) 0 (fun A => H (edgeBits A) = b) ≤
      ∑' n : CurrentOn G Finset.univ 0, if event n.val then currentWeight (fun _ => K) n.val else 0 := by
    apply tsum_le_tsum
    intro n
    by_cases hn : H (edgeBits (parity n.val)) = b
    · simp [hn, hEvent n hn]
    · simp [hn]
  have hCur' : 16 * currentEventMass G Finset.univ (fun _ => K) 0 (fun A => H (edgeBits A) = b) ≤
      16 * ∑' n : CurrentOn G Finset.univ 0, if event n.val then currentWeight (fun _ => K) n.val else 0 := by
    gcongr
  apply le_trans _ hCur'
  rw [sourceless_partition_eq G w K hK, parity_class_mass G w K hK H b]
  change ENNReal.ofReal (Zb / Z0) * (c * ENNReal.ofReal Ze) ≤ 16 * (c * ENNReal.ofReal Zb)
  rw [mul_left_comm _ c, mul_left_comm (16 : ℝ≥0∞) c]
  have hs := ENNReal.ofReal_le_ofReal hbound
  rw [ENNReal.ofReal_mul (div_nonneg hb hz.le), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 16),
    ENNReal.ofReal_ofNat] at hs
  gcongr

theorem class_ratio_le_of_current_event_bound (G : Graph V E) (w : ℝ) (hw : 0 ≤ w)
    (K : ℝ≥0) (hK : Real.tanh (K : ℝ) = Real.exp (-w))
    (H : Bits E →ₗ[Bit] Bits (Fin 4)) (b : Bits (Fin 4))
    (event : (E → ℕ) → Prop)
    (hEvent : ∀ n : CurrentOn G Finset.univ 0, H (edgeBits (parity n.val)) = b → event n.val)
    (B : ℝ) (hB : 0 ≤ B)
    (hCollision : (∑' n : CurrentOn G Finset.univ 0,
      if event n.val then currentWeight (fun _ => K) n.val else 0) ≤
      ENNReal.ofReal B * currentPartition G Finset.univ (fun _ => K) 0) :
    classPartition G (fun _ => w) H b / classPartition G (fun _ => w) H 0 ≤ 16 * B := by
  let Z := currentPartition G Finset.univ (fun _ => K) 0
  have hZe : 0 < evenPartition G (fun _ => w) := by
    have h := even_partition_normalized G (fun _ => w) (fun _ => hw)
    exact pos_of_mul_pos_right (show 0 < prefactor G (parameter (fun _ => w)) *
      evenPartition G (fun _ => w) by rw [h]; norm_num)
      (prefactor_pos G (parameter_mem (fun _ => hw))).le
  have hZpos : Z ≠ 0 := by
    dsimp only [Z]
    rw [sourceless_partition_eq G w K hK]
    exact mul_ne_zero (coshFactor_ne_zero _ _) (ENNReal.ofReal_ne_zero_iff.mpr hZe)
  have hZfinite : Z ≠ ⊤ := by
    dsimp only [Z]
    rw [sourceless_partition_eq G w K hK]
    exact ENNReal.mul_ne_top (coshFactor_ne_top _ _) ENNReal.ofReal_ne_top
  have hs : ENNReal.ofReal (classPartition G (fun _ => w) H b /
      classPartition G (fun _ => w) H 0) * Z ≤ 16 * (ENNReal.ofReal B * Z) := by
    apply (class_ratio_mul_currentPartition_le G w hw K hK H b event hEvent).trans
    gcongr
  rw [← mul_assoc, ← ENNReal.ofReal_ofNat (n := 16), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 16)] at hs
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) hB)).mp
    ((ENNReal.mul_le_mul_iff_left hZpos hZfinite).mp hs)

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticCurrentNormalization

-- P1 SOURCE PaperA.IsingStaticMarkedPair block
/-
module

public import PaperA.IsingStaticWinding
public import PaperA.IsingFirstExit
public import PaperA.FKAffineJoint

/-! Switching the two even replicas in the marked-union law preserves the
union and symmetric difference. This is the finite algebra needed for
the charged part of the near-component estimate. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical symmDiff BigOperators
open PaperA.FK

variable {V E : Type*} [Fintype E]

abbrev EvenHomologyClass (G : Graph V E) (H : Bits E →ₗ[Bit] Bits (Fin 4))
    (b : Bits (Fin 4)) :=
  {S : Finset E // even G (edgeBits S) ∧ H (edgeBits S) = b}

abbrev MarkedEvenPair (G : Graph V E) (H : Bits E →ₗ[Bit] Bits (Fin 4))
    (a b : Bits (Fin 4)) :=
  {p : (EvenHomologyClass G H a × EvenHomologyClass G H b) × Finset E //
    p.1.1.val ∪ p.1.2.val ⊆ p.2}

def markedEvenPairWeight (G : Graph V E) (H : Bits E →ₗ[Bit] Bits (Fin 4))
    {a b : Bits (Fin 4)} (x : ℝ) (p : MarkedEvenPair G H a b) : ℝ :=
  x^p.val.1.1.val.card * x^p.val.1.2.val.card *
    bernoulliUnionMass (x^2) (p.val.1.1.val ∪ p.val.1.2.val) p.val.2

private theorem card_add_card_add_symmDiff (S T : Finset E) :
    S.card + T.card + (S ∆ T).card = 2*(S ∪ T).card := by
  have he : S ∆ T = (S ∪ T) \ (S ∩ T) := by
    ext e
    simp only [Finset.mem_symmDiff,Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter]
    tauto
  rw [he,Finset.card_sdiff_of_subset (show S ∩ T ⊆ S ∪ T from
    Finset.inter_subset_left.trans Finset.subset_union_left)]
  have hi := Finset.card_le_card (show S ∩ T ⊆ S ∪ T from
    Finset.inter_subset_left.trans Finset.subset_union_left)
  have hc := Finset.card_union_add_card_inter S T
  omega

theorem markedEvenPairWeight_mul_xor (G : Graph V E) (H : Bits E →ₗ[Bit] Bits (Fin 4))
    {a b : Bits (Fin 4)} (x : ℝ) (p : MarkedEvenPair G H a b) :
    markedEvenPairWeight G H x p * x^(p.val.1.1.val ∆ p.val.1.2.val).card =
      bernoulliMass (x^2) p.val.2 := by
  let S := p.val.1.1.val
  let T := p.val.1.2.val
  let U := p.val.2
  calc
    _ = x^(S.card+T.card+(S ∆ T).card) * bernoulliUnionMass (x^2) (S ∪ T) U := by
      simp only [markedEvenPairWeight, pow_add, S,T,U]
      ring
    _ = (x^2)^(S ∪ T).card * bernoulliUnionMass (x^2) (S ∪ T) U := by
      rw [card_add_card_add_symmDiff,pow_mul]
    _ = _ := by
      rw [← coveringWeight_eq_pow_mul_unionMass,coveringWeight,ite_eq_left p.property]

def chargedSubchain (G : Graph V E) (H : Bits E →ₗ[Bit] Bits (Fin 4))
    (h : Bits (Fin 4)) (U : Finset E) : Prop :=
  ∃ S : EvenHomologyClass G H h, S.val ⊆ U

theorem toggle_even_homology (G : Graph V E) (H : Bits E →ₗ[Bit] Bits (Fin 4))
    {a b : Bits (Fin 4)} (S : EvenHomologyClass G H a) (T : EvenHomologyClass G H b) :
    even G (edgeBits (S.val ∆ T.val)) ∧ H (edgeBits (S.val ∆ T.val)) = a+b := by
  rw [edgeBits_symmDiff,map_add,S.property.2,T.property.2]
  refine ⟨?_,rfl⟩
  have hS := S.property.1
  have hT := T.property.1
  unfold even at *
  rw [map_add,hS,hT,add_zero]

def toggleMarkedPair (G : Graph V E) (H : Bits E →ₗ[Bit] Bits (Fin 4))
    {a b c : Bits (Fin 4)} (p : MarkedEvenPair G H a b)
    (P : EvenHomologyClass G H c) (hP : P.val ⊆ p.val.2) : MarkedEvenPair G H (a+c) (b+c) :=
  ⟨((⟨p.val.1.1.val ∆ P.val,toggle_even_homology G H p.val.1.1 P⟩,
      ⟨p.val.1.2.val ∆ P.val,toggle_even_homology G H p.val.1.2 P⟩),p.val.2), by
    intro e he
    rcases Finset.mem_union.mp he with he | he
    · rcases Finset.mem_symmDiff.mp he with h | h
      · exact p.property (Finset.mem_union_left _ h.1)
      · exact hP h.1
    · rcases Finset.mem_symmDiff.mp he with h | h
      · exact p.property (Finset.mem_union_right _ h.1)
      · exact hP h.1⟩

theorem toggleMarkedPair_preserves_weight (G : Graph V E) (H : Bits E →ₗ[Bit] Bits (Fin 4))
    {a b c : Bits (Fin 4)} {x : ℝ} (hx : 0 < x) (p : MarkedEvenPair G H a b)
    (P : EvenHomologyClass G H c) (hP : P.val ⊆ p.val.2) :
    markedEvenPairWeight G H x (toggleMarkedPair G H p P hP) = markedEvenPairWeight G H x p := by
  have hSym : (p.val.1.1.val ∆ P.val) ∆ (p.val.1.2.val ∆ P.val) =
      p.val.1.1.val ∆ p.val.1.2.val := by
    ext e
    simp only [Finset.mem_symmDiff]
    tauto
  have h := markedEvenPairWeight_mul_xor G H x (toggleMarkedPair G H p P hP)
  change markedEvenPairWeight G H x (toggleMarkedPair G H p P hP) *
    x^((p.val.1.1.val ∆ P.val) ∆ (p.val.1.2.val ∆ P.val)).card = bernoulliMass (x^2) p.val.2 at h
  rw [hSym, ← markedEvenPairWeight_mul_xor G H x p] at h
  exact mul_right_cancel₀ (pow_ne_zero _ hx.ne') h

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticMarkedPair

-- P1 SOURCE PaperA.IsingStaticMatchedBoundaryDecay block
/-
module

public import PaperA.IsingStaticBallMatchedPlus
public import PaperA.IsingStaticNativeSliceTrace
public import Mathlib.Analysis.Complex.Exponential

/-! Absorb the finite inner-boundary volume into a uniformly
exponential bound on the common all-plus endpoint mean. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical Topology
open Filter

def ballLocalityConstant (w A m : ℝ) : ℝ :=
  4*(81*(2/m)^4*24)*(8*Real.artanh (Real.exp (-w)))*A*Real.exp m

theorem ballLocalityConstant_nonneg {w A m : ℝ} (hA : 0 ≤ A) : 0 ≤ ballLocalityConstant w A m := by
  have hK : 0 ≤ Real.artanh (Real.exp (-w)) := Real.artanh_nonneg (Real.exp_nonneg _)
  unfold ballLocalityConstant
  positivity

theorem ballBoundaryResponse_exp_bound {w A m : ℝ} (hA : 0 ≤ A) (hm : 0 < m)
    {R : ℕ} (hR : 1 ≤ R) :
    4*ballBoundaryResponseBound w A m R ≤ ballLocalityConstant w A m*Real.exp (-(m/2*(R : ℝ))) := by
  let r := (R : ℝ)
  let K := Real.artanh (Real.exp (-w))
  have hk : 0 ≤ K := Real.artanh_nonneg (Real.exp_nonneg _)
  have hr : 1 ≤ r := by unfold r; exact_mod_cast hR
  have hr₀ : 0 ≤ r := by unfold r; positivity
  have hTriangle : (2*r+1)^4 ≤ 81*r^4 := by
    calc
      _ ≤ (3*r)^4 := pow_le_pow_left₀ (by linarith) (by linarith) _
      _ = _ := by ring
  have hPower : r^4 ≤ (2/m)^4*(24*Real.exp (m/2*r)) := by
    have h := Real.pow_div_factorial_le_exp (m/2*r) (show 0 ≤ m/2*r by positivity) 4
    norm_num at h
    have h' : (m/2*r)^4 ≤ 24*Real.exp (m/2*r) := by linarith
    have he : (2/m)*(m/2*r) = r := by field_simp [hm.ne'] <;> ring
    calc
      _ = ((2/m)*(m/2*r))^4 := by rw [he]
      _ = (2/m)^4*(m/2*r)^4 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left h' (by positivity)
  have he : Real.exp (m/2*r)*Real.exp (-(m*(r-1))) = Real.exp m*Real.exp (-(m/2*r)) := by
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  calc
    _ = (4*(8*K)*A*Real.exp (-(m*(r-1))))*(2*r+1)^4 := by unfold ballBoundaryResponseBound r K; ring
    _ ≤ (4*(8*K)*A*Real.exp (-(m*(r-1))))*(81*r^4) :=
      mul_le_mul_of_nonneg_left hTriangle (by positivity)
    _ ≤ (4*(8*K)*A*Real.exp (-(m*(r-1))))*(81*((2/m)^4*(24*Real.exp (m/2*r)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPower (by norm_num)) (by positivity)
    _ = (4*(81*(2/m)^4*24)*(8*K)*A)*(Real.exp (m/2*r)*Real.exp (-(m*(r-1)))) := by ring
    _ = _ := by rw [he]; unfold ballLocalityConstant K r; ring

theorem protectionMatchedPlus_of_ball_field_inputs {w A m : ℝ} (hA : 0 ≤ A) (hm : 0 < m)
    (hGHS : NonnegativeFieldMagnetizationConcavity) (hDecay : BallInteriorCorrelationDecay w A m) :
    ∃ C > 0, ∃ c > 0, ProtectionMatchedPlus w C c := by
  let D := ballLocalityConstant w A m
  let C := 4*D+1
  let c := m/2
  have hD : 0 ≤ D := ballLocalityConstant_nonneg hA
  refine ⟨C,by unfold C; positivity,c,by unfold c; positivity,?_⟩
  intro L hL hMin hMax
  letI : NeZero L := ⟨by omega⟩
  letI : NeZero (2*L) := ⟨by omega⟩
  let R := protectionRadius L/4
  have hR : 2*(R+1) < L := by unfold R; omega
  have hr : 1 ≤ R := by unfold R; omega
  have hPlus := matchedBondPlusInput_of_ball_field_inputs hL hA hm.le hGHS hDecay hR hr
  intro T e he hNear
  obtain ⟨ν,left,right,hl,hr',hδ⟩ := hPlus T e he hNear
  refine ⟨ν,left,right,hl,hr',hδ.trans ?_⟩
  apply (ballBoundaryResponse_exp_bound hA hm hr).trans
  have hC : D ≤ C/4 := by unfold C; linarith
  exact mul_le_mul_of_nonneg_right hC (Real.exp_nonneg _)

theorem native_axial_residual_eventually_from_ball_field_inputs {w A m : ℝ}
    (hw : 0 < w) (hA : 0 ≤ A) (hm : 0 < m)
    (hGHS : NonnegativeFieldMagnetizationConcavity) (hDecay : BallInteriorCorrelationDecay w A m) :
    ∃ C > 0, ∃ c > 0, ∀ᶠ (L : ℕ) in atTop,
      nativeProtectionResidual w L ≤ nativeProtectionAxialEnvelope w C c L := by
  obtain ⟨C,hC,c,hc,hPlus⟩ := protectionMatchedPlus_of_ball_field_inputs hA hm hGHS hDecay
  exact ⟨C,hC,c,hc,native_axial_residual_eventually_of_matched_plus hw hC.le hPlus⟩

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticMatchedBoundaryDecay

-- P1 SOURCE PaperA.IsingStaticRateOnTorus block
/-
module

public import PaperA.IsingStaticCylinder
public import PaperA.IsingStaticRateLimits
public import PaperA.IsingStaticCurrentNormalization

/-! Conditional native all-integer static rate. The remaining graphical
inputs are the free-box stitching inequalities and the uniform bound on
the sourceless current support event. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical ENNReal NNReal Topology
open Filter PaperA.FK PaperA.FK.Torus PaperA.Cubical PaperA.Ising PaperA.Relay.Current

def cylinderConnectionAtSize (w : ℝ) (axis : Axis) (L : ℕ) : ℝ :=
  if h : L = 0 then 1 else
    letI : NeZero L := ⟨h⟩
    cylinderConnection (L := L) w axis

def currentSupport {L : ℕ} [NeZero L] (n : Bond L → ℕ) : Finset (Bond L) :=
  Finset.univ.filter fun e => 0 < n e

def hasAxialWindingSupport {L : ℕ} [NeZero L] (axis : Axis) (n : Bond L → ℕ) : Prop :=
  admissibleClass (graph L) h (Pi.single axis 1) (currentSupport n)

theorem parity_winding_implies_winding_support {L : ℕ} [NeZero L] (axis : Axis)
    (n : CurrentOn (graph L) Finset.univ 0)
    (hb : h (edgeBits (parity n.val)) = Pi.single axis 1) :
    hasAxialWindingSupport axis n.val := by
  have hEven : even (graph L) (edgeBits (parity n.val)) := by
    unfold even
    rw [boundary_parity, n.property.2]
  refine ⟨⟨edgeBits (parity n.val), hEven, ?_⟩, hb⟩
  intro e he
  have hNot : e ∉ parity n.val := by
    intro hp
    have hv := mem_parity.mp hp
    exact he (Finset.mem_filter.mpr ⟨Finset.mem_univ e, by omega⟩)
  simp [edgeBits, hNot]

def currentCollisionPrefactor (L : ℕ) : ℝ := windingPrefactor L / 16

def isingCoupling (w : ℝ) : ℝ≥0 :=
  ⟨Real.artanh (Real.exp (-w)), Real.artanh_nonneg (Real.exp_pos _).le⟩

theorem isingCoupling_activity {w : ℝ} (hw : 0 < w) :
    Real.tanh (isingCoupling w : ℝ) = Real.exp (-w) :=
  Real.tanh_artanh ⟨by linarith [Real.exp_pos (-w)], Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hw)⟩

/-- The required collision estimate, expressed on the physical torus before
any conditioning on homology. The event only asks that the support carry
the specified axial homology. -/
def CurrentCollisionInput (w m : ℝ) (axis : Axis) : Prop :=
  ∀ L : ℕ, ∀ hL : 5 ≤ L, letI : NeZero L := ⟨by omega⟩
    (∑' n : CurrentOn (graph L) Finset.univ 0,
      if hasAxialWindingSupport axis n.val then currentWeight (fun _ => isingCoupling w) n.val else 0) ≤
      ENNReal.ofReal (currentCollisionPrefactor L * Real.exp (-(m * (L : ℝ)))) *
        currentPartition (graph L) Finset.univ (fun _ => isingCoupling w) 0

theorem native_winding_reverse_of_collision {L : ℕ} [NeZero L] (hL : 5 ≤ L)
    {w m : ℝ} (hw : 0 < w) (axis : Axis) (hCollision : CurrentCollisionInput w m axis) :
    nativeWindingRatio (L := L) w axis ≤ windingPrefactor L * Real.exp (-(m * (L : ℝ))) := by
  let B := currentCollisionPrefactor L * Real.exp (-(m * (L : ℝ)))
  have hB : 0 ≤ B := by unfold B currentCollisionPrefactor windingPrefactor; positivity
  have hh := class_ratio_le_of_current_event_bound (graph L) w hw.le
    (isingCoupling w) (isingCoupling_activity hw) h (Pi.single axis 1)
    (hasAxialWindingSupport axis) (parity_winding_implies_winding_support axis) B hB (hCollision L hL)
  change nativeWindingRatio (L := L) w axis ≤ 16 * B at hh
  exact hh.trans_eq (by unfold B currentCollisionPrefactor; ring)

/-- Appendix T's limit and the finite-box infimum, conditional on the
named lattice comparisons and the current collision estimate. -/
theorem native_winding_rate_of_lattice_and_collision (D : FreeAxialData) {w : ℝ} (hw : 0 < w)
    (axis : Axis)
    (hDecay : ∃ ρ > 0, ∀ n : ℕ, D.g n ≤ Real.exp (-(ρ * n)))
    (hCylinderUpper : ∀ᶠ L in atTop, cylinderConnectionAtSize w axis L ≤ D.g (L - 1))
    (hBoxes : ∀ n m : ℕ, 0 < n → 0 < m → ∀ᶠ L in atTop,
      (Real.exp (-w))^(2*m + (L-1-2*m)%n) * (D.t n m)^((L-1-2*m)/n) ≤
        cylinderConnectionAtSize w axis L)
    (hCollision : CurrentCollisionInput w (axialMass D.g) axis) :
    Tendsto (fun L : ℕ => -Real.log (windingRatioAtSize w axis L) / (L : ℝ))
        atTop (𝓝 (sInf (finiteBoxCosts D.t))) ∧ 0 < sInf (finiteBoxCosts D.t) := by
  let q := cylinderConnectionAtSize w axis
  let c := (2 * Real.exp (-w) / (1 + Real.exp (-w))) / 16
  have hc : 0 < c := by unfold c; positivity
  have hp := Real.exp_pos (-w)
  have hq : ∀ᶠ L in atTop, 0 < q L :=
    (hBoxes 1 1 Nat.one_pos Nat.one_pos).mono fun _ ht =>
      (mul_pos (pow_pos hp _) (pow_pos (D.t_pos 1 1 Nat.one_pos Nat.one_pos) _)).trans_le ht
  have hqRate := channel_box_rate D q hp (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le)) hCylinderUpper hBoxes
  have hForward : ∀ᶠ L in atTop, c * q L ≤ windingRatioAtSize w axis L := by
    filter_upwards [eventually_ge_atTop (5 : ℕ)] with L hL
    have hne : L ≠ 0 := by omega
    letI : NeZero L := ⟨hne⟩
    simpa only [q, cylinderConnectionAtSize, windingRatioAtSize, dite_eq_right hne] using
      native_winding_ratio_ge_cylinder hL w hw.le axis
  have hReverse : ∀ᶠ L in atTop, windingRatioAtSize w axis L ≤
      windingPrefactor L * Real.exp (-(axialMass D.g * (L : ℝ))) := by
    filter_upwards [eventually_ge_atTop (5 : ℕ)] with L hL
    have hne : L ≠ 0 := by omega
    letI : NeZero L := ⟨hne⟩
    simpa only [windingRatioAtSize, dite_eq_right hne] using
      native_winding_reverse_of_collision hL hw axis hCollision
  have ht := native_winding_rate_of_finite_comparisons q w (axialMass D.g) c axis hc hq
    hqRate hForward hReverse
  obtain ⟨ρ, hρ, hd⟩ := hDecay
  rw [← axialMass_eq_inf_finite_box_cost D]
  exact ⟨ht, axialMass_pos_of_exponential D hρ hd⟩

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticRateOnTorus

-- P1 SOURCE PaperA.IsingStaticSliceWeights block
/-
module

public import PaperA.IsingStaticSliceBoundary

/-! Slicing preserves the homogeneous edge weight and the transverse
seam character. The parity of every outgoing cut is the axial homology. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.FK.Torus
open PaperA.FK.Torus.IsingGeometry PaperA.Ising.Torus PaperA.Ising
open PaperA.Relay.Current PaperA.Relay.Tube

variable {L : ℕ} [NeZero L]

theorem sliceLongitudinal_assemble (hL : 5 ≤ L) (i : Axis)
    (a : SliceLongitudinal L i) (t : SliceTransverse L i) :
    sliceLongitudinal hL i (assembleSlices hL i a t) = a :=
  congrArg Prod.fst ((sliceChainEquiv hL i).apply_symm_apply (a,t))

theorem sliceTransverse_assemble (hL : 5 ≤ L) (i : Axis)
    (a : SliceLongitudinal L i) (t : SliceTransverse L i) :
    sliceTransverse hL i (assembleSlices hL i a t) = t :=
  congrArg Prod.snd ((sliceChainEquiv hL i).apply_symm_apply (a,t))

theorem cutParity_sliceLongitudinal_eq_flux (hL : 5 ≤ L) (i : Axis) (s : Bits (Bond L)) (r : Fin L) :
    cutParity (sliceLongitudinal hL i s r) = layerFlux i r (edgeSupport s) := by
  unfold layerFlux edgeSupport
  rw [Finset.sum_filter,← Equiv.sum_comp (sliceBondEquiv hL i),Fintype.sum_prod_type]
  simp_rw [Fintype.sum_sum_type]
  have hLong (q : Fin L) (u : SliceSite L i) :
      (if s (longitudinalSliceBond hL i q u) ≠ 0 then
        if crossesLayer i r (longitudinalSliceBond hL i q u) then (1 : Bit) else 0 else 0) =
        if q=r then s (longitudinalSliceBond hL i q u) else 0 := by
    have hcross : crossesLayer i r (longitudinalSliceBond hL i q u) ↔ q=r := by
      simp [crossesLayer,longitudinalSliceBond_eq,bondAnchor_bondOfAnchor,sliceVertexEquiv_at]
    rw [show crossesLayer i r (longitudinalSliceBond hL i q u) = (q=r) from propext hcross]
    rcases bit_eq_zero_or_one (s (longitudinalSliceBond hL i q u)) with he | he <;> simp [he]
  have hTrans (q : Fin L) (e : SliceBond L i) :
      (if s (transverseSliceBond hL i q e) ≠ 0 then
        if crossesLayer i r (transverseSliceBond hL i q e) then (1 : Bit) else 0 else 0) = 0 := by
    have hcross : ¬crossesLayer i r (transverseSliceBond hL i q e) := by
      simp [crossesLayer,transverseSliceBond_eq,bondAnchor_bondOfAnchor,e.1.property]
    simp [hcross]
  change cutParity (sliceLongitudinal hL i s r) = ∑ q : Fin L,
    ((∑ u : SliceSite L i, if s (longitudinalSliceBond hL i q u) ≠ 0 then
      if crossesLayer i r (longitudinalSliceBond hL i q u) then (1 : Bit) else 0 else 0)
    + ∑ e : SliceBond L i, if s (transverseSliceBond hL i q e) ≠ 0 then
      if crossesLayer i r (transverseSliceBond hL i q e) then (1 : Bit) else 0 else 0)
  simp_rw [hLong,hTrans,Finset.sum_const_zero,add_zero]
  rw [Finset.sum_comm]
  unfold cutParity sliceLongitudinal
  simp

theorem cutParity_sliceLongitudinal_eq_homology (hL : 5 ≤ L) (i : Axis) (s : Bits (Bond L))
    (he : even (graph L) s) (r : Fin L) :
    cutParity (sliceLongitudinal hL i s r) = h s i := by
  have hFlux := winding_eq_layerFlux hL i (edgeSupport s)
  rw [edgeBits_edgeSupport] at hFlux
  rw [cutParity_sliceLongitudinal_eq_flux hL,hFlux]
  apply layerFlux_constant hL
  simpa only [edgeBits_edgeSupport,even] using he

def transverseChainSeam (i : Axis) (t : Finset (SliceBond L i)) : TransverseBits i :=
  ∑ e ∈ t, transverseSeam i e

theorem slice_transverse_homology (hL : 5 ≤ L) (i : Axis)
    (a : SliceLongitudinal L i) (t : SliceTransverse L i) :
    (fun j : TransverseAxis i => h (assembleSlices hL i a t) j.val) =
      ∑ r : Fin L, transverseChainSeam i (t r) := by
  funext j
  have hsum : h (assembleSlices hL i a t) j.val =
      ∑ e : Bond L, assembleSlices hL i a t e * cutValue j.val e.val := by
    simp [h,edgeEncoding,Fintype.linearCombination_apply,winding,atom,map_sum,smul_eq_mul]
  rw [hsum,← Equiv.sum_comp (sliceBondEquiv hL i),Fintype.sum_prod_type]
  simp_rw [Fintype.sum_sum_type]
  change (∑ r : Fin L, ((∑ u : SliceSite L i,
      assembleSlices hL i a t (longitudinalSliceBond hL i r u) *
        cutValue j.val (longitudinalSliceBond hL i r u).val) +
    ∑ e : SliceBond L i, assembleSlices hL i a t (transverseSliceBond hL i r e) *
      cutValue j.val (transverseSliceBond hL i r e).val)) = _
  simp only [longitudinalSliceBond_other_seam hL,transverseSliceBond_seam hL,
    assembleSlices_transverse,mul_zero,Finset.sum_const_zero,zero_add,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro r _
  unfold transverseChainSeam
  simp only [Finset.sum_apply]
  rw [← Finset.sum_subset (Finset.subset_univ (t r))
    (fun e _ he => show edgeBits (t r) e * transverseSeam i e j = 0 by simp [edgeBits,he])]
  apply Finset.sum_congr rfl
  intro e he
  simp [edgeBits,he]

private theorem product_of_bit_weights {E : Type*} [Fintype E] (s : Bits E) (x : ℝ) :
    (∏ e, if s e = 0 then 1 else x) = x^(edgeSupport s).card := by
  unfold edgeSupport
  rw [← Finset.prod_const,Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro e _
  by_cases he : s e = 0 <;> simp [he]

theorem slice_gibbsWeight (hL : 5 ≤ L) (i : Axis) (w : ℝ)
    (a : SliceLongitudinal L i) (t : SliceTransverse L i) :
    gibbsWeight (fun _ => w) (assembleSlices hL i a t) =
      ∏ r : Fin L, Real.exp (-w)^(edgeSupport (a r)).card * Real.exp (-w)^(t r).card := by
  unfold gibbsWeight
  rw [← Equiv.prod_comp (sliceBondEquiv hL i),Fintype.prod_prod_type]
  simp_rw [Fintype.prod_sum_type]
  apply Finset.prod_congr rfl
  intro r _
  change ((∏ u : SliceSite L i, if assembleSlices hL i a t (longitudinalSliceBond hL i r u) = 0
      then 1 else Real.exp (-w)) *
    (∏ e : SliceBond L i, if assembleSlices hL i a t (transverseSliceBond hL i r e) = 0
      then 1 else Real.exp (-w))) = _
  simp only [assembleSlices_longitudinal,assembleSlices_transverse,product_of_bit_weights,edgeSupport_edgeBits]

theorem spinSign_sum_finset {J : Type*} (A : Finset J) (c : J → Bit) :
    spinSign (∑ j ∈ A, c j) = ∏ j ∈ A, spinSign (c j) := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert j A hj ih => simp [hj,spinSign_add,ih]

theorem spinSign_dotProduct_sum {J I : Type*} [Fintype I] (χ : Bits I) (A : Finset J)
    (v : J → Bits I) :
    spinSign (dotProduct χ (∑ e ∈ A, v e)) = ∏ e ∈ A, spinSign (dotProduct χ (v e)) := by
  induction A using Finset.induction_on with
  | empty => simp [dotProduct]
  | insert e A he ih =>
    rw [Finset.sum_insert he,dotProduct_add,spinSign_add,ih,Finset.prod_insert he]

theorem signedSliceActivity_weight (i : Axis) (χ : TransverseBits i)
    (x : ℝ) (t : Finset (SliceBond L i)) :
    sourceWeight (signedSliceActivity x (fun e => dotProduct χ (transverseSeam i e))) t =
      x^t.card * spinSign (dotProduct χ (transverseChainSeam i t)) := by
  unfold sourceWeight signedSliceActivity transverseChainSeam
  rw [Finset.prod_mul_distrib,Finset.prod_const,spinSign_dotProduct_sum]

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticSliceWeights

-- P1 SOURCE PaperA.NativeColdExactLifetime block
/-
module

public import PaperA.NativeWarmSourceReadout
public import PaperA.GibbsRegionalChannelKraus
public import PaperA.RelayDecoderSignedResponse
public import PaperA.NativeWarmSourcePosterior
public import PaperA.NativeProtectionPaperFirstExit

section NativeWarmSourceOptimal

/-! The maximum-posterior rule attains the all-decoder optimum in H.1. -/

@[expose] public section
namespace PaperA.CompletePauliLift
noncomputable section

open scoped BigOperators Classical ComplexOrder Kronecker Matrix ENNReal
open Matrix PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.NativePauli PaperA.NativeDavies PaperA.PauliQuotient PaperA.LogicalFiber
open PaperA.NativeCheckAlgebra PaperA.NativeSyndromeResolution PaperA.SyndromePreparation
open PaperA.PauliBlockChannel PaperA.PauliDiamondNorm PaperA.DiagonalPauliComparison
open PaperA.DiamondNorm PaperA.DiamondBounds PaperA.EntanglementWitness PaperA.TraceNorm
open PaperA.QuantumChannels PaperA.AllDecoderConverse

variable {L : ℕ} [NeZero L]

private theorem sum_syndrome_fibers {A : Type*} [AddCommMonoid A]
    (hL : 5 ≤ L) (f : PauliClass L → A) :
    (∑ x, f x) = ∑ s, ∑ x : SyndromeFiber hL s, f x.val := by
  rw [← Finset.sum_fiberwise Finset.univ (syndrome hL) f]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_subtype (p := fun x => syndrome hL x = s)
    (F := inferInstanceAs (Fintype (SyndromeFiber hL s))) _ (by simp)]

private theorem blockChannel_fiber_sum (hL : 5 ≤ L)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : nativeSyndromeProjector hL zeroSyndrome * V = V)
    (s : Syndrome (L := L)) :
    (∑ x : SyndromeFiber hL s, blockChannel hL V x.val) =
      (4096 : ℂ) • replacer (I := Fin 64) (syndromeState hL s) := by
  rw [← Finset.sum_subtype (p := fun x => syndrome hL x = s)
    (F := inferInstanceAs (Fintype (SyndromeFiber hL s)))
    (Finset.univ.filter (fun x => syndrome hL x = s)) (by simp)]
  calc
    _ = (4096 : ℂ) • ((1 / 4096 : ℂ) • ∑ x ∈ Finset.univ.filter
        (fun x => syndrome hL x = s), blockChannel hL V x) := by rw [smul_smul]; norm_num
    _ = _ := by rw [twirl_blockChannel hL V hV hCode s]; rfl

private theorem bell_overlap_le_guessMass (hL : 5 ≤ L)
    (wX wZ : Edge (Fin L) → ℝ) (r : Rates L)
    (hkms : ∀ a ω, r a (-ω) = Real.exp (-ω) * r a ω)
    (HLS : NativeOperator L) (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS)
    (R : R1BData (L := L)) (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : nativeSyndromeProjector hL zeroSyndrome * V = V)
    (D : Decoder (PhysicalConfig (L := L)) 64) (t : ℝ) :
    (Matrix.trace (bellState 64 *
      amplify (Fin 64) (D.val.comp (encodedEvolution hL wX wZ r HLS R V t)) (bellState 64))).re ≤
      warmSourceGuessMass hL wX wZ r (correctionOrigin hL R) (syndrome_correctionOrigin hL R) t := by
  let P := bellState 64
  let U (x : PauliClass L) := amplify (Fin 64) (D.val.comp (blockChannel hL V x)) P
  let a (x : PauliClass L) := (Matrix.trace (P * U x)).re
  let origin := correctionOrigin hL R
  let ho := syndrome_correctionOrigin hL R
  let q := warmSourcePosterior hL wX wZ r origin t
  let j := warmSourceBestLabel hL wX wZ r origin ho t
  let π := syndromeGibbsWeight wX wZ
  let μ := warmLaw hL wX wZ r origin t
  have ha0 (x : PauliClass L) : 0 ≤ a x := by
    have hP : P.PosSemidef := pureState_posSemidef _ (bellVector_normalized 64 (by decide))
    have hU : (U x).PosSemidef := by
      unfold U
      rw [amplify_comp, LinearMap.comp_apply]
      exact D.property.2 _ _ ((blockChannel_isChannel hL V hV x).2 _ _ hP)
    have htr : Matrix.trace (P * U x * Pᴴ) = Matrix.trace (P * U x) := by
      rw [Matrix.trace_mul_comm (P * U x), ← Matrix.mul_assoc,
        show Pᴴ = P from pureState_selfAdjoint _,
        show P * P = P from pureState_idempotent _ (bellVector_normalized 64 (by decide))]
    unfold a
    rw [← htr, ← traceNorm_posSemidef (hU.mul_mul_conjTranspose_same P)]
    exact traceNorm_nonneg _
  have hus (s : Syndrome (L := L)) :
      (∑ x : SyndromeFiber hL s, U x.val) =
        (4096 : ℂ) • amplify (Fin 64) (replacer (I := Fin 64) (D.val (syndromeState hL s))) P := by
    calc
      _ = amplify (Fin 64) (D.val.comp (∑ x : SyndromeFiber hL s, blockChannel hL V x.val)) P := by
        simp_rw [U, amplify_comp, LinearMap.comp_apply]
        rw [amplify_sum_apply, map_sum]
      _ = _ := by
        rw [blockChannel_fiber_sum hL V hV hCode s, amplify_comp, LinearMap.comp_apply,
          amplify_smul_apply, map_smul, ← LinearMap.comp_apply, ← amplify_comp, comp_replacer]
  have hsum (s : Syndrome (L := L)) : (∑ x : SyndromeFiber hL s, a x.val) = 1 := by
    unfold a
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, hus,
      Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    change ((4096 : ℂ) * Matrix.trace
      (bellState 64 * amplify (Fin 64) (replacer (I := Fin 64) (D.val (syndromeState hL s))) (bellState 64))).re = 1
    rw [replacer_bell_overlap, D.property.1, syndromeState_trace]
    norm_num
  have hX :
      amplify (Fin 64) (D.val.comp (encodedEvolution hL wX wZ r HLS R V t)) P =
        ∑ x, (μ x : ℂ) • U x := by
    rw [encodedEvolution_eq_warmLaw hL wX wZ r HLS ha hs R V hCode, amplify_comp, LinearMap.comp_apply,
      amplify_sum_apply]
    simp only [amplify_smul_apply, map_sum, map_smul, U, amplify_comp, LinearMap.comp_apply, μ, origin]
  change (Matrix.trace (P * amplify (Fin 64)
    (D.val.comp (encodedEvolution hL wX wZ r HLS R V t)) P)).re ≤ _
  rw [hX, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  rw [sum_syndrome_fibers hL]
  change _ ≤ ∑ s, π s * q (j s).val
  apply Finset.sum_le_sum
  intro s _
  have hm (x : SyndromeFiber hL s) : μ x.val = π s * q x.val := by
    unfold μ
    rw [warmLaw_eq_syndromePosterior hL wX wZ r hkms origin ho, x.property]
  calc
    (∑ x : SyndromeFiber hL s, μ x.val * a x.val) ≤
        ∑ x : SyndromeFiber hL s, (π s * q (j s).val) * a x.val := by
      apply Finset.sum_le_sum
      intro x _
      rw [hm]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (warmSourceBestLabel_max hL wX wZ r origin ho t s x)
        ((syndromeGibbsLaw wX wZ).weight_nonneg s)) (ha0 _)
    _ = _ := by rw [← Finset.mul_sum, hsum, mul_one]

/-- Every terminal CPTP decoder obeys the Bell test bound from the posterior maximum. -/
theorem native_decoder_error_ge_warmSourceGuess (hL : 5 ≤ L)
    (wX wZ : Edge (Fin L) → ℝ) (r : Rates L)
    (hkms : ∀ a ω, r a (-ω) = Real.exp (-ω) * r a ω) (hr : ∀ a ω, 0 ≤ r a ω)
    (HLS : NativeOperator L) (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS)
    (R : R1BData (L := L)) (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : nativeSyndromeProjector hL zeroSyndrome * V = V)
    (D : Decoder (PhysicalConfig (L := L)) 64) (t : ℝ) (ht : 0 ≤ t) :
    2 * (1 - warmSourceGuessMass hL wX wZ r (correctionOrigin hL R) (syndrome_correctionOrigin hL R) t) ≤
      diamondNorm (D.val.comp (encodedEvolution hL wX wZ r HLS R V t) - LinearMap.id) := by
  let P := bellState 64
  let F := D.val.comp (encodedEvolution hL wX wZ r HLS R V t)
  let X := amplify (Fin 64) F P
  have hP := bellVector_normalized 64 (by decide)
  have htP : Matrix.trace P = 1 := pureState_trace _ hP
  have hΦ := encodedEvolution_isChannel hL wX wZ r hr HLS ha hs R V hV hCode t ht
  have htrace (Y : Matrix (Fin 64) (Fin 64) ℂ) : Matrix.trace (F Y) = Matrix.trace Y :=
    (D.property.1 _).trans (hΦ.1 Y)
  have htX : Matrix.trace X = 1 := (trace_amplify F htrace P).trans htP
  have lower := projection_test_lower_bound P X (pureState_selfAdjoint _) (pureState_idempotent _ hP) htP htX
  have hsame : traceNorm (P-X) = traceNorm (X-P) := by
    rw [show P-X = (-1 : ℂ) • (X-P) by simp [neg_sub], traceNorm_smul, norm_neg, norm_one, one_mul]
  have hAmpId : amplify (Fin 64) (LinearMap.id : Matrix (Fin 64) (Fin 64) ℂ →ₗ[ℂ]
      Matrix (Fin 64) (Fin 64) ℂ) P = P := by ext i j; rfl
  have hTest := test_le_diamondNorm (F-LinearMap.id) 64 P (bellState_traceNorm 64 (by decide)).le
  rw [amplify_sub, LinearMap.sub_apply, hAmpId] at hTest
  have hb := bell_overlap_le_guessMass hL wX wZ r hkms HLS ha hs R V hV hCode D t
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hb 1) (by norm_num)).trans
    ((lower.trans_eq hsame).trans hTest)

/-- The CPTP recovery inverts the embedding of the selected label on each syndrome block. -/
def nativeSyndromeLabelRecovery (hL : 5 ≤ L)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : nativeSyndromeProjector hL zeroSyndrome * V = V)
    (j : ∀ s, SyndromeFiber hL s) : Decoder (PhysicalConfig (L := L)) 64 := by
  let W (s : Syndrome (L := L)) := blockEmbedding hL V (j s).val
  refine ⟨∑ s, sandwich (W s)ᴴ, ?_⟩
  have complete : (∑ s, W s * (W s)ᴴ) = 1 := by
    have hrange (s : Syndrome (L := L)) : W s * (W s)ᴴ = nativeSyndromeProjector hL s := by
      unfold W
      rw [blockEmbedding_mul_adjoint hL V hV hCode, (j s).property]
    simp only [hrange, nativeSyndromeProjectors_complete]
  constructor
  · intro X
    simp only [LinearMap.sum_apply, Matrix.trace_sum]
    calc
      _ = ∑ s, Matrix.trace ((W s * (W s)ᴴ) * X) := by
        apply Finset.sum_congr rfl
        intro s _
        change Matrix.trace ((W s)ᴴ * X * ((W s)ᴴ)ᴴ) = _
        rw [Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm ((W s)ᴴ * X), ← Matrix.mul_assoc]
      _ = _ := by rw [← Matrix.trace_sum, ← Matrix.sum_mul, complete, Matrix.one_mul]
  · intro d Y hY
    rw [amplify_sum_apply]
    apply Matrix.posSemidef_sum
    intro s _
    rw [amplify_sandwich]
    exact hY.mul_mul_conjTranspose_same _

theorem nativeSyndromeLabelRecovery_comp_selected (hL : 5 ≤ L)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : nativeSyndromeProjector hL zeroSyndrome * V = V)
    (j : ∀ s, SyndromeFiber hL s) (s : Syndrome (L := L)) :
    (nativeSyndromeLabelRecovery hL V hV hCode j).val.comp (blockChannel hL V (j s).val) =
      LinearMap.id := by
  let W (s : Syndrome (L := L)) := blockEmbedding hL V (j s).val
  have support (u : Syndrome (L := L)) : nativeSyndromeProjector hL u * W u = W u := by
    have h := blockEmbedding_supported hL V hV hCode (j u).val
    rw [(j u).property] at h
    exact h
  have cross (u : Syndrome (L := L)) (hne : u ≠ s) : (W u)ᴴ * W s = 0 := by
    conv_lhs => rw [← support u, ← support s]
    rw [Matrix.conjTranspose_mul, nativeSyndromeProjector_selfAdjoint, Matrix.mul_assoc,
      ← Matrix.mul_assoc (nativeSyndromeProjector hL u),
      nativeSyndromeProjector_orthogonal hL u s hne, Matrix.zero_mul, Matrix.mul_zero]
  ext X : 1
  change (∑ u, sandwich (W u)ᴴ) (sandwich (W s) X) = X
  simp only [LinearMap.sum_apply]
  simp_rw [← LinearMap.comp_apply, sandwich_comp]
  rw [Finset.sum_eq_single s]
  · rw [show (W s)ᴴ * W s = 1 from blockEmbedding_isometry hL V hV (j s).val]
    change (1 : Matrix (Fin 64) (Fin 64) ℂ) * X * (1 : Matrix (Fin 64) (Fin 64) ℂ)ᴴ = X
    simp
  · intro u _ hne
    rw [cross u hne]
    simp [sandwich]
  · simp

private theorem native_selectedMass_eq_guessMass (hL : 5 ≤ L)
    (wX wZ : Edge (Fin L) → ℝ) (r : Rates L)
    (hkms : ∀ a ω, r a (-ω) = Real.exp (-ω) * r a ω)
    (origin : Syndrome (L := L) → PauliClass L) (ho : ∀ s, syndrome hL (origin s) = s) (t : ℝ) :
    (∑ x : PauliClass L, if x = (warmSourceBestLabel hL wX wZ r origin ho t (syndrome hL x)).val
      then warmLaw hL wX wZ r origin t x else 0) = warmSourceGuessMass hL wX wZ r origin ho t := by
  let j := warmSourceBestLabel hL wX wZ r origin ho t
  let μ := warmLaw hL wX wZ r origin t
  rw [sum_syndrome_fibers hL]
  unfold warmSourceGuessMass
  apply Finset.sum_congr rfl
  intro s _
  have depend (x : SyndromeFiber hL s) :
      (if x.val = (j (syndrome hL x.val)).val then μ x.val else 0) =
        if x = j s then μ x.val else 0 := by
    rw [x.property]
    by_cases h : x = j s
    · simp [h]
    · have hne : x.val ≠ (j s).val := fun he => h (Subtype.ext he)
      rw [ite_eq_right hne, ite_eq_right h]
  change (∑ x : SyndromeFiber hL s, if x.val = (j (syndrome hL x.val)).val then μ x.val else 0) = _
  simp_rw [depend]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  unfold μ
  rw [warmLaw_eq_syndromePosterior hL wX wZ r hkms origin ho, (j s).property]

/-- At every time the optimal final CPTP decoder achieves the exact maximum-posterior error. -/
theorem native_optimalDecoderError_eq_warmSourceGuess (hL : 5 ≤ L)
    (wX wZ : Edge (Fin L) → ℝ) (r : Rates L)
    (hkms : ∀ a ω, r a (-ω) = Real.exp (-ω) * r a ω) (hr : ∀ a ω, 0 ≤ r a ω)
    (HLS : NativeOperator L) (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS)
    (R : R1BData (L := L)) (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : nativeSyndromeProjector hL zeroSyndrome * V = V)
    (t : ℝ) (ht : 0 ≤ t) :
    optimalDecoderError 64 (encodedEvolution hL wX wZ r HLS R V t) =
      2 * (1 - warmSourceGuessMass hL wX wZ r (correctionOrigin hL R) (syndrome_correctionOrigin hL R) t) := by
  let origin := correctionOrigin hL R
  let ho := syndrome_correctionOrigin hL R
  let j := warmSourceBestLabel hL wX wZ r origin ho t
  let μ := warmLaw hL wX wZ r origin t
  let Φ := encodedEvolution hL wX wZ r HLS R V t
  let D := nativeSyndromeLabelRecovery hL V hV hCode j
  let B (x : PauliClass L) := D.val.comp (blockChannel hL V x) - LinearMap.id
  let _ : Nonempty (Decoder (PhysicalConfig (L := L)) 64) := ⟨D⟩
  apply le_antisymm
  · unfold optimalDecoderError
    apply (ciInf_le (show BddBelow (Set.range fun C : Decoder (PhysicalConfig (L := L)) 64 =>
      diamondNorm (C.val.comp Φ - LinearMap.id)) from
        ⟨0, by rintro _ ⟨C, rfl⟩; exact protectionDiamond_nonneg _⟩) D).trans
    have hμ := warmLaw_probability hL wX wZ r hr origin t ht
    have hμc : (∑ x, (μ x : ℂ)) = 1 := by rw [← Complex.ofReal_sum, hμ.2, Complex.ofReal_one]
    have hsum : D.val.comp Φ - LinearMap.id = ∑ x, (μ x : ℂ) • B x := by
      apply LinearMap.ext
      intro X
      unfold Φ
      rw [encodedEvolution_eq_warmLaw hL wX wZ r HLS ha hs R V hCode]
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
        LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, B, smul_sub,
        Finset.sum_sub_distrib, ← Finset.sum_smul]
      change _ - X = _ - (∑ x, (μ x : ℂ)) • X
      rw [hμc, one_smul]
    have hmiss :
        (∑ x : PauliClass L, if x = (j (syndrome hL x)).val then 0 else μ x) =
          1 - warmSourceGuessMass hL wX wZ r origin ho t := by
      have h := native_selectedMass_eq_guessMass hL wX wZ r hkms origin ho t
      have add_back :
          (∑ x : PauliClass L, if x = (j (syndrome hL x)).val then μ x else 0) +
            (∑ x : PauliClass L, if x = (j (syndrome hL x)).val then 0 else μ x) = 1 := by
        rw [← Finset.sum_add_distrib, ← hμ.2]
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : x = (j (syndrome hL x)).val <;> simp [hx, μ]
      change (∑ x : PauliClass L, if x = (j (syndrome hL x)).val then μ x else 0) = _ at h
      linarith
    change diamondNorm (D.val.comp Φ - LinearMap.id) ≤ _
    rw [hsum, ← hmiss, Finset.mul_sum]
    apply diamondNorm_le
    intro d Y hY
    rw [amplify_sum_apply]
    simp_rw [amplify_smul_apply]
    refine (traceNorm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    by_cases hx : x = (j (syndrome hL x)).val
    · have hid : D.val.comp (blockChannel hL V x) = LinearMap.id := by
        conv_lhs => arg 2; rw [hx]
        exact nativeSyndromeLabelRecovery_comp_selected hL V hV hCode j (syndrome hL x)
      have hB : B x = 0 := by unfold B; rw [hid, sub_self]
      have hzero : amplify (Fin d) (B x) Y = 0 := by rw [hB]; ext i k; rfl
      simp [ite_eq_left hx, hzero]
    · rw [ite_eq_right hx, traceNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hμ.1 x)]
      rw [mul_comm (2 : ℝ) (μ x)]
      apply mul_le_mul_of_nonneg_left _ (hμ.1 x)
      have hId : amplify (Fin d) (LinearMap.id : Matrix (Fin 64) (Fin 64) ℂ →ₗ[ℂ]
          Matrix (Fin 64) (Fin 64) ℂ) Y = Y := by ext i k; rfl
      unfold B
      rw [amplify_sub, LinearMap.sub_apply, hId, amplify_comp, LinearMap.comp_apply]
      let Z := amplify (Fin d) (blockChannel hL V x) Y
      have hD := PaperA.GibbsRegional.traceNorm_amplify_of_isChannel D.val D.property Z
      have hZ := PaperA.GibbsRegional.traceNorm_amplify_of_isChannel _
        (blockChannel_isChannel hL V hV x) Y
      have htri := traceNorm_add_le (amplify (Fin d) D.val Z) (-Y)
      rw [show -Y = (-1 : ℂ) • Y by simp, traceNorm_smul, norm_neg, norm_one, one_mul] at htri
      change traceNorm (amplify (Fin d) D.val Z - Y) ≤ 2
      have htri' : traceNorm (amplify (Fin d) D.val Z - Y) ≤
          traceNorm (amplify (Fin d) D.val Z) + traceNorm Y := by
        simpa only [neg_one_smul, sub_eq_add_neg] using htri
      exact htri'.trans (by linarith [hD.trans (hZ.trans hY)])
  · unfold optimalDecoderError
    exact le_ciInf fun D' => native_decoder_error_ge_warmSourceGuess hL wX wZ r hkms hr HLS ha hs R V hV hCode D' t ht

/-- The pointwise diamond-error comparison for the original physical channel. -/
theorem native_warmSource_error_bridge (hL : 5 ≤ L)
    (wX wZ : Edge (Fin L) → ℝ) (r : Rates L)
    (hkms : ∀ a ω, r a (-ω) = Real.exp (-ω) * r a ω) (hr : ∀ a ω, 0 ≤ r a ω)
    (HLS : NativeOperator L) (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS)
    (R : R1BData (L := L)) (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : nativeSyndromeProjector hL zeroSyndrome * V = V)
    (t : ℝ) (ht : 0 ≤ t) :
    let Φ := encodedEvolution hL wX wZ r HLS R V t
    let response := warmSourceResponse hL wX wZ r (correctionOrigin hL R)
    let fixed := diamondNorm ((nativePrescribedRecovery hL R V hV hCode).val.comp Φ - LinearMap.id)
    (4095/2048 : ℝ) * (1 - Real.sqrt (response (2*t))) ≤ optimalDecoderError 64 Φ ∧
      optimalDecoderError 64 Φ ≤ fixed ∧ fixed = (4095/2048 : ℝ) * (1 - response t) := by
  dsimp only
  have fixed_eq := native_prescribed_error_eq_warmSourceResponse hL wX wZ r hkms hr HLS ha hs R V hV hCode t ht
  have guess_eq := native_optimalDecoderError_eq_warmSourceGuess hL wX wZ r hkms hr HLS ha hs R V hV hCode t ht
  have hb := warmSourceGuessMass_bounds hL wX wZ r hkms (correctionOrigin hL R) (syndrome_correctionOrigin hL R) t
  refine ⟨?_, ?_, fixed_eq⟩
  · rw [guess_eq]
    linarith only [hb.2]
  · rw [guess_eq, fixed_eq]
    linarith only [hb.1]

/-- The two extended initial-interval lifetimes for the same initialized physical channel. -/
theorem native_warmSource_lifetime_bridge (hL : 5 ≤ L)
    (wX wZ : Edge (Fin L) → ℝ) (r : Rates L)
    (hkms : ∀ a ω, r a (-ω) = Real.exp (-ω) * r a ω) (hr : ∀ a ω, 0 ≤ r a ω)
    (HLS : NativeOperator L) (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS)
    (R : R1BData (L := L)) (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : nativeSyndromeProjector hL zeroSyndrome * V = V)
    (ε : ℝ) (hε : 0 < ε) (hεc : ε < 4095/2048) :
    let Φ := encodedEvolution hL wX wZ r HLS R V
    let fixed (t : ℝ) := diamondNorm ((nativePrescribedRecovery hL R V hV hCode).val.comp (Φ t) - LinearMap.id)
    let opt (t : ℝ) := optimalDecoderError 64 (Φ t)
    Targets.lifetime fixed ε ≤ Targets.lifetime opt ε ∧
      Targets.lifetime opt ε ≤ (1/2 : ℝ≥0∞) * Targets.lifetime fixed (2*ε - ε^2/(4095/2048)) := by
  dsimp only
  have hb t ht := native_warmSource_error_bridge hL wX wZ r hkms hr HLS ha hs R V hV hCode t ht
  refine warmSource_lifetime_compare (warmSourceResponse hL wX wZ r (correctionOrigin hL R)) _ _
    (4095/2048) ε hε hεc (fun t _ => warmSourceResponse_nonneg hL wX wZ r hkms (correctionOrigin hL R) t)
    (fun t ht => (hb t ht).2.2) (fun t ht => (hb t ht).2.1) (fun t ht => (hb t ht).1)

end
end PaperA.CompletePauliLift

end
end NativeWarmSourceOptimal

section RelayWarmSourceFourier

/-! Identify the signed decoder-gauge character average with the
physical initialized thermal source response. -/

@[expose] public section
namespace PaperA.Relay
noncomputable section
open scoped Classical BigOperators Matrix Matrix.Norms.Operator
open Matrix PaperA.FK PaperA.Ising PaperA.Ising.StaticWinding
open PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.ThermalFrameBridge
open PaperA.PauliQuotient PaperA.LogicalFiber PaperA.LogicalSignDecomposition
open PaperA.PauliSlabPotential PaperA.CompletePauliLift PaperA.FiniteChainEvolution

private theorem evolve_pullback {X S : Type*} [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S]
    (Q : Matrix X X ℝ) (A : Matrix S S ℝ) (sign : X → ℝ) (proj : X → S)
    (step : ∀ (f : S → ℝ) (x : X), (Q *ᵥ (fun u => sign u * f (proj u))) x =
      sign x * (A *ᵥ f) (proj x)) (t : ℝ) (f : S → ℝ) (x : X) :
    evolve Q t (fun u => sign u * f (proj u)) x = sign x * evolve A t f (proj x) := by
  have powers (n : ℕ) :
      (Q^n) *ᵥ (fun u => sign u * f (proj u)) = fun u => sign u * ((A^n) *ᵥ f) (proj u) := by
    induction n with
    | zero => simp only [pow_zero, one_mulVec]
    | succ n ih =>
      rw [pow_succ' Q, pow_succ' A, ← mulVec_mulVec, ← mulVec_mulVec, ih]
      funext u
      exact step ((A^n) *ᵥ f) u
  apply (action_hasSum Q t (fun u => sign u * f (proj u)) x).unique
  convert (action_hasSum A t f (proj x)).mul_left (sign x) using 1
  funext n
  rw [powers]
  ring

variable {L : ℕ} [NeZero L]

private def fiberResidue (hL : 5 ≤ L) (D : SyndromeSection hL) (x : PauliClass L) :
    logicalKernel hL :=
  ⟨x - (D (syndrome hL x)).val,
    (syndrome_eq_iff_sub_mem hL _ _).mp (D (syndrome hL x)).property.symm⟩

private theorem fiberResidue_move (hL : 5 ≤ L) (D : SyndromeSection hL)
    (x : PauliClass L) (a : SingleFaceLabel L) :
    fiberResidue hL D (move hL a x) = fiberResidue hL D x + sectionIncrement hL D (syndrome hL x) a := by
  apply Subtype.ext
  change move hL a x - (D (syndrome hL (move hL a x))).val =
    x - (D (syndrome hL x)).val +
      (move hL a (D (syndrome hL x)).val - (D (updateSyndrome hL a (syndrome hL x))).val)
  rw [syndrome_move]
  unfold move
  abel

private def liftCharacter (hL : 5 ≤ L) (D : SyndromeSection hL)
    (χ : logicalKernel hL →ₗ[Bit] Bit) (f : Syndrome (L := L) → ℝ) (x : PauliClass L) : ℝ :=
  spinSign (χ (fiberResidue hL D x)) * f (syndrome hL x)

private theorem evolve_liftCharacter (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (D : SyndromeSection hL) (R : SingleFaceKMSRates (L := L)) (χ : logicalKernel hL →ₗ[Bit] Bit)
    (t : ℝ) (f : Syndrome (L := L) → ℝ) (x : PauliClass L) :
    let M := nativeKMSSignedSystem hL wX wZ D χ R
    evolve (generator hL wX wZ R.rate) t (liftCharacter hL D χ f) x =
      liftCharacter hL D χ (evolve M.laplacian.toMatrix' (-t) f) x := by
  intro M
  have step (g : Syndrome (L := L) → ℝ) (u : PauliClass L) :
      (generator hL wX wZ R.rate *ᵥ liftCharacter hL D χ g) u =
        spinSign (χ (fiberResidue hL D u)) *
          ((- M.laplacian.toMatrix') *ᵥ g) (syndrome hL u) := by
    rw [CompletePauliLift.generator_mulVec, neg_mulVec, LinearMap.toMatrix'_mulVec, Pi.neg_apply,
      SignedSystem.laplacian_apply, ← Finset.sum_neg_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    simp only [liftCharacter, fiberResidue_move, map_add, spinSign_add, syndrome_move]
    change R.rate a (bohrDrop hL wX wZ a (syndrome hL u)) *
        (spinSign (χ (fiberResidue hL D u)) *
          spinSign (χ (sectionIncrement hL D (syndrome hL u) a)) *
          g (updateSyndrome hL a (syndrome hL u)) -
          spinSign (χ (fiberResidue hL D u)) * g (syndrome hL u)) =
      spinSign (χ (fiberResidue hL D u)) *
        (-(R.rate a (bohrDrop hL wX wZ a (syndrome hL u)) *
          (g (syndrome hL u) - spinSign (χ (sectionIncrement hL D (syndrome hL u) a)) *
            g (updateSyndrome hL a (syndrome hL u)))))
    ring
  have timeEq : evolve (-M.laplacian.toMatrix') t f = evolve M.laplacian.toMatrix' (-t) f := by
    unfold evolve
    rw [smul_neg, neg_smul]
  have transfer := evolve_pullback (generator hL wX wZ R.rate) (-M.laplacian.toMatrix')
    (fun u => spinSign (χ (fiberResidue hL D u))) (syndrome hL) step t f x
  rw [timeEq] at transfer
  exact transfer

private theorem sum_binary_sign {I : Type*} [Fintype I] (b : Bits I) :
    (∑ u : Bits I, spinSign (dotProduct u b)) =
      if b = 0 then (2 : ℝ)^Fintype.card I else 0 := by
  let delta (u : Bits I) : ℝ := if u = 0 then 1 else 0
  have one (u : Bits I) : binaryFourier delta u = 1 := by
    unfold binaryFourier delta
    rw [Finset.sum_eq_single (0 : Bits I)]
    · simp [spinSign]
    · intro a _ ha
      simp [ha]
    · simp
  simpa only [one, mul_one, delta, mul_ite, mul_zero] using binary_fourier_inversion delta b

private theorem sum_nonzero_basis_character_sign {I V : Type*} [Fintype I] [DecidableEq V]
    [AddCommMonoid V] [Module Bit V] [Fintype {χ : V →ₗ[Bit] Bit // χ ≠ 0}]
    (B : Module.Basis I Bit V) (k : V)
    {N : ℝ} (size : (2 : ℝ)^Fintype.card I = N) :
    (∑ χ : {χ : V →ₗ[Bit] Bit // χ ≠ 0}, spinSign (χ.val k)) =
      (if k = 0 then N else 0) - 1 := by
  let e : Bits I ≃ (V →ₗ[Bit] Bit) := (B.constr Bit).toEquiv
  let : Fintype (V →ₗ[Bit] Bit) := Fintype.ofEquiv _ e
  have eval (u : Bits I) : e u k = dotProduct u (B.equivFun k) := by
    change (B.constr Bit u) k = _
    rw [Module.Basis.constr_apply_fintype]
    unfold dotProduct
    apply Finset.sum_congr rfl
    intro i _
    change B.repr k i * u i = u i * B.repr k i
    exact mul_comm _ _
  have all : (∑ χ : V →ₗ[Bit] Bit, spinSign (χ k)) =
      if k = 0 then N else 0 := by
    rw [← Equiv.sum_comp e (fun χ => spinSign (χ k))]
    simp only [eval]
    have zero : B.equivFun k = 0 ↔ k = 0 := by
      rw [← map_zero B.equivFun, B.equivFun.injective.eq_iff]
    rw [sum_binary_sign (B.equivFun k), if_congr zero size rfl]
  rw [← Finset.sum_subtype (p := fun χ : V →ₗ[Bit] Bit => χ ≠ 0)
    (Finset.univ.erase 0) (by simp) (fun χ => spinSign (χ k))]
  rw [← all, ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : V →ₗ[Bit] Bit))]
  simp [spinSign]

private theorem sum_nonzero_character_sign (hL : 5 ≤ L) (k : logicalKernel hL) :
    let : Fintype (logicalKernel hL →ₗ[Bit] Bit) :=
      Fintype.ofEquiv _ ((logicalMembraneBasis hL).constr Bit).toEquiv
    (∑ χ : {χ : logicalKernel hL →ₗ[Bit] Bit // χ ≠ 0}, spinSign (χ.val k)) =
      (if k = 0 then 4096 else 0) - 1 := by
  intro inst
  have count : Fintype.card SlabDirection = 12 := by
    change Fintype.card (Grid.MembraneDirection ⊕ Grid.MembraneDirection) = 12
    rw [Fintype.card_sum, Grid.membraneDirection_card]
  have size : (2 : ℝ)^Fintype.card SlabDirection = 4096 :=
    (congrArg (fun n : ℕ => (2 : ℝ)^n) count).trans (by norm_num)
  exact @sum_nonzero_basis_character_sign SlabDirection (logicalKernel hL) _ _ _ _ _
    (logicalMembraneBasis hL) k 4096 size

private theorem centered_source_pair_eq_origin (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (D : SyndromeSection hL) (f : PauliClass L → ℝ) (centered : logicalAverage hL f = 0) :
    weightedPairing hL wX wZ (centeredWarmDensity hL (fun s => (D s).val)) f =
      ∑ s, syndromeGibbsWeight wX wZ s * f (D s).val := by
  unfold weightedPairing
  rw [← Finset.sum_fiberwise Finset.univ (syndrome hL)]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_subtype (p := fun x => syndrome hL x = s)
    (F := inferInstanceAs (Fintype (SyndromeFiber hL s))) _ (by simp)]
  let π := syndromeGibbsWeight wX wZ s
  have average := congrFun centered (D s).val
  rw [logicalAverage_eq_fiber_average, (D s).property] at average
  change (4096 : ℝ)⁻¹ * (∑ y : SyndromeFiber hL s, f y.val) = 0 at average
  have zero : (∑ y : SyndromeFiber hL s, f y.val) = 0 :=
    (mul_eq_zero.mp average).resolve_left (by norm_num)
  have term (y : SyndromeFiber hL s) :
      weight hL wX wZ y.val * centeredWarmDensity hL (fun u => (D u).val) y.val * f y.val =
        π * (if y = D s then f y.val else 0) - (π/4096) * f y.val := by
    have same : y.val = (D (syndrome hL y.val)).val ↔ y = D s := by
      rw [y.property]
      exact ⟨Subtype.ext, congrArg Subtype.val⟩
    rw [centeredWarmDensity, if_congr same rfl rfl, CompletePauliLift.weight, y.property]
    by_cases h : y = D s <;> simp only [h, ite_true, ite_false, π] <;> ring
  simp_rw [term]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, zero, mul_zero, sub_zero]
  simp [π]

/-- The decoder-gauge character average is exactly the source response
used by the canonical thermal encoder and the two readouts in H.1. -/
theorem native_decoder_signed_correlation_average_eq_warm_source_response
    (hL : 5 ≤ L) (w t : ℝ) (R : SingleFaceKMSRates (L := L)) :
    nativeDecoderSignedCorrelationAverage hL w t R =
      warmSourceResponse hL (fun _ => w) (fun _ => w) R.rate
        (correctionOrigin hL (canonicalR1BFullData hL)) t := by
  let : Fintype (logicalKernel hL →ₗ[Bit] Bit) :=
    Fintype.ofEquiv _ ((logicalMembraneBasis hL).constr Bit).toEquiv
  let Ξ := {χ : logicalKernel hL →ₗ[Bit] Bit // χ ≠ 0}
  let D := correctionRepresentative hL (canonicalR1BFullData hL)
  let source := centeredWarmDensity hL (fun s => (D s).val)
  let Q := generator hL (fun _ => w) (fun _ => w) R.rate
  let g := evolve Q t source
  have centered : logicalAverage hL g = 0 := by
    change logicalAverage hL (evolve (generator hL (fun _ => w) (fun _ => w) R.rate) t source) = 0
    rw [logicalAverage_evolve, logicalAverage_centeredWarmDensity hL _ (fun s => (D s).property),
      evolve, mulVec_zero]
  have expand : source = ∑ χ : Ξ, liftCharacter hL D χ.val (fun _ => 1) := by
    funext x
    simp only [Finset.sum_apply, liftCharacter, mul_one]
    rw [sum_nonzero_character_sign]
    have zero : fiberResidue hL D x = 0 ↔ x = (D (syndrome hL x)).val := by
      exact ⟨fun h => sub_eq_zero.mp (congrArg Subtype.val h),
        fun h => Subtype.ext (sub_eq_zero.mpr h)⟩
    simp only [source, centeredWarmDensity, zero]
  let M (χ : Ξ) := nativeKMSSignedSystem hL (fun _ => w) (fun _ => w) D χ.val R
  have read (χ : Ξ) (s : Syndrome (L := L)) :
      evolve Q t (liftCharacter hL D χ.val (fun _ => 1)) (D s).val =
        evolve (M χ).laplacian.toMatrix' (-t) (fun _ => 1) s := by
    have step := evolve_liftCharacter hL (fun _ => w) (fun _ => w) D R χ.val t
      (fun _ => 1) (D s).val
    change evolve Q t (liftCharacter hL D χ.val (fun _ => 1)) (D s).val =
      liftCharacter hL D χ.val (evolve (M χ).laplacian.toMatrix' (-t) (fun _ => 1)) (D s).val at step
    have origin : fiberResidue hL D (D s).val = 0 := by
      apply Subtype.ext
      change (D s).val - (D (syndrome hL (D s).val)).val = 0
      rw [(D s).property, sub_self]
    simpa [liftCharacter, origin, spinSign, (D s).property] using step
  have evolveSum : g = ∑ χ : Ξ, evolve Q t (liftCharacter hL D χ.val (fun _ => 1)) := by
    dsimp only [g]
    rw [expand]
    change (NormedSpace.exp (t • Q)).mulVecLin (∑ χ : Ξ, liftCharacter hL D χ.val (fun _ => 1)) = _
    rw [map_sum]
    rfl
  change (1/4095 : ℝ) * (∑ χ : Ξ, (M χ).dot (fun _ => 1)
      (evolve (M χ).laplacian.toMatrix' (-t) (fun _ => 1))) =
    weightedPairing hL (fun _ => w) (fun _ => w) source g / 4095
  rw [centered_source_pair_eq_origin hL _ _ D g centered]
  rw [evolveSum]
  have mass (χ : Ξ) (s : Syndrome (L := L)) :
      (M χ).π s = syndromeGibbsWeight (fun _ => w) (fun _ => w) s := rfl
  simp only [Finset.sum_apply, read, SignedSystem.dot, mul_one, mass]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum, div_eq_mul_inv, one_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  exact Finset.sum_congr rfl fun χ _ => mul_comm (4095 : ℝ)⁻¹ _

end
end PaperA.Relay

end
end RelayWarmSourceFourier

section NativeColdExactLifetime

/-! The matching upper exponent and the exact cold-phase lifetime
exponent for both readouts in III.2. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped ENNReal Topology
open Filter PaperA.Ising.Xi PaperA.Targets PaperA.LowTemperature
open PaperA.CompletePauliLift PaperA.Relay PaperA.ThermalFrameBridge

private theorem lifetime_le_of_failed_time {error : ℝ → ℝ} {ε T : ℝ}
    (hT : 0 ≤ T) (failure : ε < error T) : lifetime error ε ≤ ENNReal.ofReal T := by
  unfold lifetime
  refine iSup_le fun t => iSup_le fun _ => iSup_le fun good => ENNReal.ofReal_le_ofReal ?_
  by_contra! h
  exact failure.not_ge (good T ⟨hT, h.le⟩)

private theorem native_lifetimes_le_of_small_response {L : ℕ} [NeZero L]
    (hL : 5 ≤ L) (F : NativeLowTemperatureData hL) (w T : ℝ) {ε : ℝ}
    (hε : admissible ε) (hT : 0 ≤ T)
    (small : warmSourceResponse hL (fun _ => w) (fun _ => w) F.rates.rate
      (correctionOrigin hL (canonicalR1BFullData hL)) T < (1-ε/(4095/2048))^2) :
    lifetime (nativeLowTemperatureError hL F w .prescribed) ε ≤ ENNReal.ofReal T ∧
      lifetime (nativeLowTemperatureError hL F w .optimal) ε ≤ ENNReal.ofReal (T/2) := by
  let c : ℝ := 4095/2048
  let η := 1-ε/c
  let response := warmSourceResponse hL (fun _ => w) (fun _ => w) F.rates.rate
    (correctionOrigin hL (canonicalR1BFullData hL))
  have cpos : 0 < c := by norm_num [c]
  have hεc : ε < c := by
    have threshold : replacementThreshold = c := by norm_num [replacementThreshold, c]
    exact threshold ▸ hε.2
  have ηpos : 0 < η := sub_pos.mpr ((div_lt_one cpos).mpr hεc)
  have ηlt : η < 1 := sub_lt_self _ (div_pos hε.1 cpos)
  have ηeq : c * (1-η) = ε := by
    dsimp [η]
    field_simp [cpos.ne']
    ring
  have ηsq : η ^ 2 < η := by
    calc
      _ = η * η := pow_two _
      _ < η * 1 := mul_lt_mul_of_pos_left ηlt ηpos
      _ = _ := mul_one _
  have hhalf : 0 ≤ T/2 := by positivity
  have bridge (t : ℝ) (ht : 0 ≤ t) :
      c * (1 - Real.sqrt (response (2*t))) ≤ nativeLowTemperatureError hL F w .optimal t ∧
        nativeLowTemperatureError hL F w .prescribed t = c * (1 - response t) := by
    have h := native_warmSource_error_bridge hL (fun _ => w) (fun _ => w) F.rates.rate
      F.rates.kms F.rates.rate_nonneg F.lambShift F.lambShift_allowed F.lambShift_selfAdjoint
      (canonicalR1BFullData hL) F.basis F.basis_isometry F.basis_code t ht
    exact ⟨h.1, h.2.2⟩
  have fixedFail : ε < nativeLowTemperatureError hL F w .prescribed T := by
    rw [(bridge T hT).2, ← ηeq]
    exact mul_lt_mul_of_pos_left (sub_lt_sub_left (small.trans ηsq) 1) cpos
  have optimalFail : ε < nativeLowTemperatureError hL F w .optimal (T/2) := by
    have lower := (bridge (T/2) hhalf).1
    rw [show 2*(T/2) = T by ring] at lower
    have sqrtSmall : Real.sqrt (response T) < η := (Real.sqrt_lt' ηpos).mpr small
    rw [← ηeq]
    exact (mul_lt_mul_of_pos_left (sub_lt_sub_left sqrtSmall 1) cpos).trans_le lower
  exact ⟨lifetime_le_of_failed_time hT fixedFail, lifetime_le_of_failed_time hhalf optimalFail⟩

/-- At the relay time the prescribed readout has failed, and at its
half the optimal readout has already failed. -/
theorem native_cold_relay_lifetime_deadlines (F : NativeLowTemperatureFamily) {w γ g ε δ : ℝ}
    (cold : plusCriticalPenalty < w) (hγ : 0 < γ) (hg : 0 < g) (hε : admissible ε) (hδ : 0 < δ)
    (floor : ∀ L [NeZero L] (hL : 5 ≤ L), NativeHomogeneousBathFloor hL (F w L hL) w g) :
    let hw := (paper_ordered_coupling cold).1
    let μ := nativeAxialMass (Real.exp_pos (-w)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le))
    let T (L : ℕ) := (γ * Real.exp (-(2*μ+δ)*(L : ℝ)))⁻¹
    ∀ᶠ L : ℕ in atTop,
      nativeLowTemperatureLife F w ε .prescribed L ≤ ENNReal.ofReal (T L) ∧
      nativeLowTemperatureLife F w ε .optimal L ≤ ENNReal.ofReal (T L/2) := by
  intro hw μ T
  let c : ℝ := 4095/2048
  let η := 1-ε/c
  have cpos : 0 < c := by norm_num [c]
  have hεc : ε < c := by
    have threshold : replacementThreshold = c := by norm_num [replacementThreshold, c]
    exact threshold ▸ hε.2
  have ηpos : 0 < η := sub_pos.mpr ((div_lt_one cpos).mpr hεc)
  have limit := native_decoder_signed_correlation_average_tendsto_zero F cold hδ hγ hg floor
  have near := (tendsto_order.mp limit).2 (η^2) (pow_pos ηpos 2)
  filter_upwards [near, eventually_ge_atTop (5 : ℕ)] with L small hL
  let : NeZero L := ⟨by omega⟩
  rw [dite_eq_left hL, native_decoder_signed_correlation_average_eq_warm_source_response] at small
  have hT : 0 ≤ T L := by dsimp [T]; positivity
  simpa only [nativeLowTemperatureLife, dite_eq_left hL] using
    native_lifetimes_le_of_small_response hL (F w L hL) w (T L) hε hT small

private theorem protection_limsup_of_exponential_deadline (time : ℕ → ℝ≥0∞) (c : ℝ)
    (deadline : ∀ δ > 0, ∀ᶠ L : ℕ in atTop,
      time L ≤ ENNReal.ofReal (Real.exp ((c+δ)*(L : ℝ)))) :
    limsup (protectionLogRate time) atTop ≤ (c : EReal) := by
  by_contra! contrary
  obtain ⟨r, hr, below⟩ := EReal.lt_iff_exists_real_btwn.mp contrary
  have cr : c < r := by exact_mod_cast hr
  have upper : ∀ᶠ L : ℕ in atTop, protectionLogRate time L ≤ (r : EReal) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ), deadline (r-c) (sub_pos.mpr cr)] with L hL bound
    have pos : 0 < (L : ℝ) := by exact_mod_cast hL
    have logBound := ENNReal.log_monotone bound
    rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp] at logBound
    have scaled := mul_le_mul_of_nonneg_left logBound (EReal.coe_nonneg.mpr (inv_nonneg.mpr pos.le))
    have cancel : (L : ℝ)⁻¹ * ((c+(r-c))*(L : ℝ)) = r := by
      field_simp
      ring
    rw [← EReal.coe_mul, cancel] at scaled
    exact scaled
  exact below.not_ge (limsup_le_of_le (h := upper))

private theorem ennreal_log_toReal (x : ℝ≥0∞) : (ENNReal.log x).toReal = Real.log x.toReal := by
  by_cases zero : x = 0
  · simp [zero]
  by_cases top : x = ⊤
  · simp [top]
  rw [ENNReal.log_pos_real zero top]
  rfl

/-- The manuscript's exact real limit, with the original cap as the
common clock, for either fixed or optimal terminal recovery. -/
theorem native_paper_exact_lifetime_exponent (F : NativeLowTemperatureFamily)
    {w γ g ε : ℝ} (cold : plusCriticalPenalty < w) (hγ : 0 < γ) (hg : 0 < g) (hε : admissible ε)
    (cap : ∀ L [NeZero L] (hL : 5 ≤ L), (F w L hL).rates.gamma0 = γ)
    (floor : ∀ L [NeZero L] (hL : 5 ≤ L), NativeHomogeneousBathFloor hL (F w L hL) w g)
    (X : Readout) :
    let hw := (paper_ordered_coupling cold).1
    let decay := ordered_coupling_free_decay hw (paper_ordered_coupling cold).2
    let ξ := nativeCorrelationLength hw decay
    Tendsto (fun L : ℕ => Real.log (γ * (nativeLowTemperatureLife F w ε X L).toReal) / (L : ℝ))
      atTop (𝓝 (2*ξ⁻¹)) := by
  intro hw decay ξ
  let μ := nativeAxialMass (Real.exp_pos (-w)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le))
  let time (L : ℕ) := ENNReal.ofReal γ * nativeLowTemperatureLife F w ε X L
  have homRate : μ = ξ⁻¹ :=
    (native_static_winding_rate_ordered hw (paper_ordered_coupling cold).2).2.2.1
  have deadline (δ : ℝ) (positive : 0 < δ) :
      ∀ᶠ L : ℕ in atTop, time L ≤ ENNReal.ofReal (Real.exp ((2*μ+δ)*(L : ℝ))) := by
    let T (L : ℕ) := (γ * Real.exp (-(2*μ+δ)*(L : ℝ)))⁻¹
    filter_upwards [native_cold_relay_lifetime_deadlines F cold hγ hg hε positive floor] with L upper
    have Tpos : 0 < T L := by dsimp [T]; positivity
    have hLife : nativeLowTemperatureLife F w ε X L ≤ ENNReal.ofReal (T L) := by
      cases X
      · exact upper.1
      · exact upper.2.trans (ENNReal.ofReal_le_ofReal (by linarith))
    have scaled : time L ≤ ENNReal.ofReal γ * ENNReal.ofReal (T L) := by
      dsimp only [time]
      gcongr
    rw [← ENNReal.ofReal_mul hγ.le] at scaled
    have cancel : γ * T L = Real.exp ((2*μ+δ)*(L : ℝ)) := by
      dsimp [T]
      rw [neg_mul, mul_inv_rev, Real.exp_neg, inv_inv]
      field_simp [hγ.ne']
    simpa only [time, cancel] using scaled
  have lower : (↑(2*ξ⁻¹ : ℝ) : EReal) ≤ liminf (protectionLogRate time) atTop :=
    native_paper_static_rate_protection_capped F cold hγ hε cap X
  have upper : limsup (protectionLogRate time) atTop ≤ (↑(2*ξ⁻¹ : ℝ) : EReal) := by
    rw [← homRate]
    exact protection_limsup_of_exponential_deadline time (2*μ) deadline
  have extended := tendsto_of_le_liminf_of_limsup_le lower upper
  have realLimit := (EReal.tendsto_toReal (EReal.coe_ne_top (2*ξ⁻¹))
    (EReal.coe_ne_bot (2*ξ⁻¹))).comp extended
  change Tendsto (fun L => (protectionLogRate time L).toReal) atTop (𝓝 (2*ξ⁻¹)) at realLimit
  simpa only [protectionLogRate, EReal.toReal_mul, ← EReal.coe_inv, EReal.toReal_coe,
    ennreal_log_toReal, time, ENNReal.toReal_mul, ENNReal.toReal_ofReal hγ.le, div_eq_mul_inv, mul_comm]
    using realLimit

end
end PaperA.Ising.StaticWinding

end
end NativeColdExactLifetime
-/
-- P1 END PaperA.NativeColdExactLifetime

-- P1 SOURCE PaperA.NativeProtectionIncidentRestriction block
/-
module

public import PaperA.NativeProtectionIntegerIncrement
public import PaperA.NativeProtectionBondParts
public import PaperA.IsingStaticWholeComponents

/-! Restrict a face comparison to its incident raw components. Each
endpoint restriction is itself a physical sector if those parts lift. -/

@[expose] public section
namespace PaperA.CompletePauliLift
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.Components PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.ThermalFrameBridge
open PaperA.FK PaperA.FK.Torus PaperA.Ising.StaticWinding PaperA.Relay.Exchange PaperA.Relay.Scan
open PaperA.Relay PaperA.LogicalFiber

variable {L : ℕ} [NeZero L]

def faceIncidentRawChain (s : EC L) (f : Face (Fin L)) : EC L :=
  componentGroupChain (faceIncidentRawComponents s f)

theorem faceIncidentRawChain_parts (s : EC L) (f : Face (Fin L)) :
    allParts meet (faceIncidentRawChain s f).support = faceIncidentRawComponents s f :=
  componentGroupChain_parts (Finset.filter_subset _ _)

private theorem rawEdgeChain_support (A : Finset (Edge (Fin L))) : (edgeChain A).support = A := by
  ext e
  rw [Finsupp.mem_support_iff]
  have h : edgeChain A e = if e ∈ A then 1 else 0 := by
    rw [edgeChain,Finsupp.finsetSum_apply]
    simp only [atom,Finsupp.single_apply,Finset.sum_ite_eq']
  rw [h]
  split <;> simp_all

theorem faceIncidentRawChain_support (s : EC L) (f : Face (Fin L)) :
    (faceIncidentRawChain s f).support = (faceIncidentRawComponents s f).biUnion id := by
  have sub : faceIncidentRawComponents s f ⊆ allParts meet s.support := Finset.filter_subset _ _
  rw [faceIncidentRawChain,componentGroupChain_eq_union sub,rawEdgeChain_support]

theorem faceIncidentRawChain_support_subset (s : EC L) (f : Face (Fin L)) :
    (faceIncidentRawChain s f).support ⊆ s.support := by
  rw [faceIncidentRawChain_support]
  intro e he
  obtain ⟨C,hC,hEdge⟩ := Finset.mem_biUnion.mp he
  obtain ⟨a,ha,haC⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hC).1
  exact (Finset.mem_filter.mp (haC.symm ▸ hEdge)).1

theorem boundaryFace_subset_incidentChain (s : EC L) (f : Face (Fin L))
    (full : (boundaryFace f).support ⊆ s.support) :
    (boundaryFace f).support ⊆ (faceIncidentRawChain s f).support := by
  rw [faceIncidentRawChain_support]
  intro e he
  let C := part meet s.support e
  have hC : C ∈ allParts meet s.support := Finset.mem_image_of_mem _ (full he)
  have heC : e ∈ C := Finset.mem_filter.mpr ⟨full he,.refl _⟩
  let v : Vertex L := fun i => (e.shape i).1
  have hv : corner e.shape v := fun _ => .inl rfl
  have contact : contact f.shape e.shape := ⟨v,boundary_corners f he v hv,hv⟩
  exact Finset.mem_biUnion.mpr ⟨C,Finset.mem_filter.mpr ⟨hC,e,heC,contact⟩,heC⟩
theorem faceIncidentRawComponents_restricted (s : EC L) (f : Face (Fin L)) :
    faceIncidentRawComponents (faceIncidentRawChain s f) f = faceIncidentRawComponents s f := by
  unfold faceIncidentRawComponents
  rw [faceIncidentRawChain_parts]
  apply Finset.filter_eq_self.mpr
  intro C hc
  exact (Finset.mem_filter.mp hc).2

theorem faceIncidentRawChain_fillable (hL : 5 ≤ L) (s : EC L) (hs : FillableSector s) (f : Face (Fin L))
    (valid : ∀ C ∈ faceIncidentRawComponents s f, RawComponentLiftable C) :
    FillableSector (faceIncidentRawChain s f) := by
  have sub : faceIncidentRawComponents s f ⊆ allParts meet s.support := Finset.filter_subset _ _
  apply componentGroup_fillable hL s hs _ sub
  apply Finset.sum_eq_zero
  intro C hc
  have hLift := valid C hc
  have hZero := (raw_component_liftable_null_and_small_box hL s hs C (sub hc)
    hLift.choose hLift.choose_spec).1
  exact (componentWindingVector_eq_zero_iff C).mpr hZero

theorem faceIncidentRawChain_update (s : EC L) (f : Face (Fin L)) :
    faceIncidentRawChain (s+boundaryFace f) f = faceIncidentRawChain s f + boundaryFace f := by
  have split (t : EC L) :
      t = faceIncidentRawChain t f + componentGroupChain (faceExteriorRawComponents t f) := by
    calc
      t = componentGroupChain (allParts meet t.support) :=
        ((sum_parts meet t.support atom).trans (support_edgeChain t)).symm
      _ = _ := by
        unfold faceIncidentRawChain faceIncidentRawComponents faceExteriorRawComponents componentGroupChain
        exact (Finset.sum_filter_add_sum_filter_not _ (meetsFace f) edgeChain).symm
  have eq := split (s+boundaryFace f)
  rw [← faceExteriorRawComponents_invariant s f] at eq
  have hx := split s
  apply add_right_cancel (b := componentGroupChain (faceExteriorRawComponents s f))
  calc
    _ = s + boundaryFace f := eq.symm
    _ = (faceIncidentRawChain s f + componentGroupChain (faceExteriorRawComponents s f)) +
        boundaryFace f := congrArg (· + boundaryFace f) hx
    _ = _ := by ac_rfl

theorem consistentBondLift_of_all_raw_parts (hL : 5 ≤ L) (s : EC L) (hs : FillableSector s)
    (valid : ∀ C ∈ allParts meet s.support, RawComponentLiftable C) :
    ∃ sheets, ConsistentBondLift (readBondSupport s.support) sheets := by
  by_contra hn
  obtain ⟨r,hBad⟩ := exists_nonliftable_component hL (readBondSupport s.support) hn
  have whole := componentBondSet_whole (readBondSupport s.support) r (nonliftable_component_nonempty hBad)
  have hC := (mem_allParts_iff_whole _).mpr whole
  rw [← readBondSupport_component_image _ (fillable_sector_geometry hs).1] at hC
  obtain ⟨C,hPart,hEq⟩ := Finset.mem_image.mp hC
  exact hBad (hEq ▸ valid C hPart)

def selectedOnlySyndrome (kind : PauliKind) (u : EC L) (hu : FillableSector u) : Syndrome (L := L) := by
  have zero : FillableSector (0 : EC L) := ⟨0, by simp [fills]⟩
  cases kind with
  | z => exact ⟨(u,0),hu,zero⟩
  | x => exact ⟨(0,u),zero,hu⟩

theorem selectedRawSyndrome_selectedOnly (kind : PauliKind) (u : EC L) (hu : FillableSector u) :
    selectedRawSyndrome kind (selectedOnlySyndrome kind u hu) = u := by
  cases kind <;> rfl

theorem selectedRawSyndrome_fillable (kind : PauliKind) (s : Syndrome (L := L)) :
    FillableSector (selectedRawSyndrome kind s) := by
  cases kind with
  | z => exact s.property.1
  | x => exact s.property.2

def restrictSyndromeToFace (hL : 5 ≤ L) (a : SingleFaceLabel L) (s : Syndrome (L := L))
    (valid : NativeIncidentLiftable hL a s) : Syndrome (L := L) :=
  selectedOnlySyndrome a.kind
    (faceIncidentRawChain (selectedRawSyndrome a.kind s) (selectedPhysicalFace hL a).val)
    (faceIncidentRawChain_fillable hL _ (selectedRawSyndrome_fillable _ _) _ valid)

theorem selectedRawSyndrome_restrictSyndromeToFace (hL : 5 ≤ L) (a : SingleFaceLabel L)
    (s : Syndrome (L := L)) (valid : NativeIncidentLiftable hL a s) :
    selectedRawSyndrome a.kind (restrictSyndromeToFace hL a s valid) =
      faceIncidentRawChain (selectedRawSyndrome a.kind s) (selectedPhysicalFace hL a).val :=
  selectedRawSyndrome_selectedOnly ..

theorem selectedRawSyndrome_restricted_update (hL : 5 ≤ L) (a : SingleFaceLabel L)
    (s : Syndrome (L := L)) (valid : NativeIncidentLiftable hL a s) :
    selectedRawSyndrome a.kind (updateSyndrome hL a (restrictSyndromeToFace hL a s valid)) =
      faceIncidentRawChain (selectedRawSyndrome a.kind (updateSyndrome hL a s)) (selectedPhysicalFace hL a).val := by
  rw [selectedRawSyndrome_update hL (restrictSyndromeToFace hL a s valid) a,
    selectedRawSyndrome_restrictSyndromeToFace,selectedRawSyndrome_update hL s a,faceIncidentRawChain_update]

theorem nativeIntegerFilling_increment_eq_restricted (hL : 5 ≤ L)
    (s : Syndrome (L := L)) (a : SingleFaceLabel L)
    (old : NativeIncidentLiftable hL a s) (new : NativeIncidentLiftable hL a (updateSyndrome hL a s)) :
    sectionIncrement hL (nativeIntegerFilling hL) s a =
      sectionIncrement hL (nativeIntegerFilling hL) (restrictSyndromeToFace hL a s old) a := by
  let r := restrictSyndromeToFace hL a s old
  have hBefore : faceIncidentRawComponents (selectedRawSyndrome a.kind r) (selectedPhysicalFace hL a).val =
      faceIncidentRawComponents (selectedRawSyndrome a.kind s) (selectedPhysicalFace hL a).val := by
    rw [show selectedRawSyndrome a.kind r = _ from selectedRawSyndrome_restrictSyndromeToFace hL a s old,
      faceIncidentRawComponents_restricted]
  have hAfter : faceIncidentRawComponents (selectedRawSyndrome a.kind (updateSyndrome hL a r))
        (selectedPhysicalFace hL a).val =
      faceIncidentRawComponents (selectedRawSyndrome a.kind (updateSyndrome hL a s))
        (selectedPhysicalFace hL a).val := by
    rw [show selectedRawSyndrome a.kind (updateSyndrome hL a r) = _ from
      selectedRawSyndrome_restricted_update hL a s old,faceIncidentRawComponents_restricted]
  have rOld : NativeIncidentLiftable hL a r := by
    unfold NativeIncidentLiftable
    rw [hBefore]
    exact old
  have rNew : NativeIncidentLiftable hL a (updateSyndrome hL a r) := by
    unfold NativeIncidentLiftable
    rw [hAfter]
    exact new
  apply Subtype.ext
  rw [nativeIntegerFilling_increment_eq_incident_sum hL s a old new,
    nativeIntegerFilling_increment_eq_incident_sum hL r a rOld rNew]
  unfold nativeIncidentClass
  rw [hBefore,hAfter]

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.NativeProtectionIncidentRestriction

-- P1 SOURCE PaperA.RelayChamberCylinderExact block
/-
module

public import PaperA.RelayDoubleCutCoordinates
public import PaperA.PauliSlabFilling

/-! A native product with at most one periodic direction has no second
homology. The transverse arcs may cross the coordinate seam. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.Cubical.Grid Tile
open PaperA.PauliQuotient PaperA.PauliSlabFilling PaperA.Relay.Scan

variable {L : ℕ} [NeZero L]

def chamberProductShift (B : Axis → Option (Arc L)) : Vertex L :=
  fun i => (B i).elim 0 (fun A => -A.start)

omit [NeZero L] in
private theorem product_face_local_axis (B : Axis → Option (Arc L)) (axis : Axis)
    (periodic : ∀ i, B i = none → i = axis) {w : Grid.Word L 4} (degreeTwo : degree w = 2) :
    ∃ (i : Axis) (A : Arc L) (x : Fin L), B i = some A ∧ tiles w i = edge x := by
  have different : ∃ i ∈ dirs w, i ≠ axis := by
    by_contra! h
    have small : dirs w ⊆ {axis} := fun i hi => Finset.mem_singleton.mpr (h i hi)
    have bound := Finset.card_le_card small
    rw [← degree_dirs, degreeTwo, Finset.card_singleton] at bound
    omega
  obtain ⟨i,hi,ne⟩ := different
  have someArc : ∃ A, B i = some A := by
    cases h : B i with
    | none => exact (ne (periodic i h)).elim
    | some A => exact ⟨A,rfl⟩
  obtain ⟨A,hA⟩ := someArc
  cases h : tiles w i with
  | vertex x =>
    have active : activeTile (tiles w i) = true := (Finset.mem_filter.mp hi).2
    rw [h] at active
    cases active
  | edge x => exact ⟨i,A,x,hA,h⟩

theorem chamberProduct_shift_projection_zero (B : Axis → Option (Arc L)) (axis : Axis)
    (periodic : ∀ i, B i = none → i = axis) {C : Chain (Grid.Word L 4)}
    (localFace : C ∈ productChains B 2) :
    torusP 4 (recode (shiftWordEquiv (chamberProductShift B)) C) = 0 := by
  let shift := chamberProductShift B
  suffices onAtom : ∀ w ∈ C.support, torusP 4 (recode (shiftWordEquiv shift) (atom w)) = 0 from
    on_support ((torusP 4).comp (recode (shiftWordEquiv shift))) 0 C onAtom
  intro w hw
  obtain ⟨inside,degreeTwo⟩ := localFace hw
  obtain ⟨i,A,x,hA,ht⟩ := product_face_local_axis B axis periodic degreeTwo
  have loc : insideAxis (B i) (tiles w i) := by
    exact (insideProduct_four_iff B (tiles w)).mp (by rwa [four_tiles]) i
  have room : (x-A.start).val+1 ≤ A.width := by
    simpa only [hA, ht, insideAxis, insideTile] using loc
  have moved : tiles (shiftWordEquiv shift w) i = edge (x-A.start) := by
    rw [shiftWordEquiv_tiles, ht]
    simp [shift, chamberProductShift, hA, sub_eq_add_neg, shiftTile]
  have away : ¬usesClosingEdges (shiftWordEquiv shift w) := by
    intro wrap
    have seam := edge_closes_of_usesClosingEdges wrap moved
    have proper := A.width_lt
    omega
  rw [recode_atom, torusP_atom_eq_representative, ite_eq_right away]

/-- Every closed face chain in the actual one-periodic cylinder bounds
an elementary cube chain in that same cylinder. -/
theorem chamberProduct_closed_faces_bound (B : Axis → Option (Arc L)) (axis : Axis)
    (periodic : ∀ i, B i = none → i = axis) {C : Chain (Grid.Word L 4)}
    (localFace : C ∈ productChains B 2) (closed : d 4 C = 0) :
    ∃ G ∈ productChains B 3, d 4 G = C := by
  let shift := chamberProductShift B
  let D := recode (shiftWordEquiv shift) C
  have dg : D ∈ grade 2 := shift_native_grade shift (fun w hw => (localFace hw).2)
  have dc : d 4 D = 0 := by
    change d 4 (recode (shiftWordEquiv shift) C) = 0
    rw [← shiftWordEquiv_d, closed, map_zero]
  have dp : torusP 4 D = 0 := chamberProduct_shift_projection_zero B axis periodic localFace
  let F := torusH 4 D
  have fg : F ∈ grade 3 := torusH_grade dg
  have fd : d 4 F = D := by
    simpa only [F, dc, dp, map_zero, add_zero] using torus_homotopy 4 D
  let E := recode (shiftWordEquiv shift).symm F
  have eg : E ∈ grade 3 := by
    have inv : (shiftWordEquiv shift).symm = shiftWordEquiv (-shift) := by
      apply Equiv.ext
      intro w
      rfl
    change recode (shiftWordEquiv shift).symm F ∈ grade 3
    rw [inv]
    exact shift_native_grade _ fg
  have ed : d 4 E = C := by
    change d 4 (recode (shiftWordEquiv shift).symm F) = C
    rw [← shiftWordEquiv_inverse_d, fd]
    exact recode_shift_inverse shift C
  exact exists_product_filling B localFace eg ed

theorem chamberProduct_sectorClass_eq_zero (B : Axis → Option (Arc L)) (axis : Axis)
    (periodic : ∀ i, B i = none → i = axis) (C : TwoChain L)
    (localFace : C.val ∈ productChains B 2) (closed : d 4 C.val = 0) :
    sectorClass C = 0 := by
  obtain ⟨G, hg, boundary⟩ := chamberProduct_closed_faces_bound B axis periodic localFace closed
  let T : ↥(grade (L := L) (n := 4) 3) := ⟨G, fun w hw => (hg hw).2⟩
  have eq : C = (⟨d 4 T.val, d_grade T.property⟩ : TwoChain L) := Subtype.ext boundary.symm
  rw [eq]
  exact sectorClass_cube_boundary T

/-- A word closed by its two gauges can be replaced by any reference
strip whose difference is closed in the same cylinder. -/
theorem chamberProduct_gauged_class_eq_reference (B : Axis → Option (Arc L)) (axis : Axis)
    (periodic : ∀ i, B i = none → i = axis) (bridge ref : TwoChain L)
    (sameBoundary : d 4 bridge.val = d 4 ref.val)
    (support : (bridge + ref : TwoChain L).val ∈ productChains B 2) :
    sectorClass bridge = sectorClass ref := by
  have isClosed : d 4 (bridge + ref : TwoChain L).val = 0 := by
    change d 4 (bridge.val + ref.val) = 0
    rw [map_add, sameBoundary, ZModModule.add_self]
  have zero := chamberProduct_sectorClass_eq_zero B axis periodic (bridge + ref) support isClosed
  change (cubeBoundaries L).mkQ (bridge + ref) = 0 at zero
  rw [map_add, add_eq_zero_iff_eq_neg, ZModModule.neg_eq_self] at zero
  exact zero

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberCylinderExact

-- P1 SOURCE PaperA.RelayChamberGaugeDetect block
/-
module

public import PaperA.RelayChamberNativeRingSigns
public import PaperA.RelayTravelMembraneCoordinates
public import PaperA.PauliSlabAxisFrame

/-! Any nonzero four-dimensional logical character detects a coordinate
sheet usable by the chamber gauge. Its detection is translation invariant. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.Ising
open PaperA.PauliQuotient PaperA.LogicalFiber PaperA.LogicalSignDecomposition
open PaperA.ThermalDynamics PaperA.PauliSlabPotential PaperA.PauliSlabScan
open PaperA.Relay.Scan

variable {L : ℕ} [NeZero L]

private def chamberSheetFrame (j : SlabDirection) : Equiv.Perm Axis :=
  (Equiv.swap (1 : Axis) 3).trans (slabAxisFrame j)

private theorem chamberSheetFrame_direction (j : SlabDirection) :
    physicalTravelDirection (chamberSheetFrame j) = tangentDirection j := by
  apply Subtype.ext
  have move0 : Equiv.swap (1 : Axis) 3 0 = 0 := by decide
  have move3 : Equiv.swap (1 : Axis) 3 3 = 1 := by decide
  simp only [physicalTravelDirection,longitudinalTravelAxes,Finset.map_insert,Finset.map_singleton,
    Equiv.toEmbedding_apply,chamberSheetFrame,Equiv.trans_apply,move0,move3]
  apply Finset.eq_of_subset_of_card_le
  · intro i hit
    simp only [Finset.mem_insert,Finset.mem_singleton] at hit
    rcases hit with rfl | rfl
    · exact slabAxisFrame_tangent j (0 : Fin 2)
    · exact slabAxisFrame_tangent j (1 : Fin 2)
  · rw [(tangentDirection j).property,Finset.card_insert_of_notMem,Finset.card_singleton]
    simp [show slabAxisFrame j (0 : Axis) ≠ slabAxisFrame j 1 from
      fun h => (by decide : (0 : Axis) ≠ 1) ((slabAxisFrame j).injective h)]

private theorem chamberQuotKer_apply_mkQ {S T : Type*} [AddCommGroup S] [AddCommGroup T]
    [Module (ZMod 2) S] [Module (ZMod 2) T] (f : S →ₗ[ZMod 2] T) (onto : Function.Surjective f)
    {A : Submodule (ZMod 2) S} (eq : A = f.ker) (x : S) :
    (Eq.mpr (congrArg (fun U : Submodule (ZMod 2) S => (S ⧸ U) ≃ₗ[ZMod 2] T) eq)
      (f.quotKerEquivOfSurjective onto)) (A.mkQ x) = f x := by
  subst A
  exact f.quotKerEquivOfSurjective_apply_mk onto x

private theorem chamberSectorCoordinates_cycle (hL : 5 ≤ L) (c : torusTwoCycles L) :
    ((sectorKernelHomology hL).symm.trans (torusSecondHomologyCoordinates L))
      (cycleToSectorKernel hL c) = fun I => (torusP 4 c.val) (membraneRepresentative I.val) := by
  let q := (torusTwoBoundaries L).mkQ c
  have h : sectorKernelHomology hL q = cycleToSectorKernel hL c :=
    chamberQuotKer_apply_mkQ _ _ (cycleToSectorKernel_ker hL).symm c
  rw [← h,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  exact chamberQuotKer_apply_mkQ _ _ (membraneCoordinates_ker L).symm c

private theorem chamberRingLogicalSheet_eq_basis (hL : 5 ≤ L) (j : SlabDirection) (s : Vertex L) :
    chamberRingLogicalSheet hL (slabKind j) (chamberSheetFrame j) s = logicalMembraneBasis hL j := by
  let frame := chamberSheetFrame j
  let C := physicalTravelMembrane (L := L) frame s
  let c : torusTwoCycles L := ⟨C.val,C.property,physicalTravelMembrane_closed frame s⟩
  let q := cycleToSectorKernel hL c
  let E := (sectorKernelHomology hL).symm.trans (torusSecondHomologyCoordinates L)
  have read : E q = (Pi.basisFun (ZMod 2) MembraneDirection) (tangentDirection j) := by
    funext I
    have coeff := congrFun (chamberSectorCoordinates_cycle hL c) I
    change E q I = (torusP 4 C.val) (membraneRepresentative I.val) at coeff
    rw [coeff,physicalTravelMembrane_projection,chamberSheetFrame_direction,coordinateMembraneClass_coefficient]
    by_cases same : tangentDirection j = I <;> simp [Pi.basisFun_apply,same]
  apply (logicalKernelCoordinates hL).injective
  rw [logicalMembraneBasis,Module.Basis.map_apply,LinearEquiv.apply_symm_apply]
  cases j with
  | inl I =>
    apply Prod.ext
    · rw [Module.Basis.prod_apply_inl_fst]
      change E q = (Pi.basisFun (ZMod 2) MembraneDirection) I
      exact read
    · rw [Module.Basis.prod_apply_inl_snd]
      change E 0 = 0
      exact map_zero E
  | inr I =>
    apply Prod.ext
    · rw [Module.Basis.prod_apply_inr_fst]
      change E 0 = 0
      exact map_zero E
    · rw [Module.Basis.prod_apply_inr_snd]
      change E q = (Pi.basisFun (ZMod 2) MembraneDirection) I
      exact read

theorem exists_chamberRing_detected (hL : 5 ≤ L) (χ : logicalKernel hL →ₗ[Bit] Bit)
    (nonzero : χ ≠ 0) : ∃ (kind : PauliKind) (frame : Equiv.Perm Axis),
      ∀ s : Vertex L, χ (chamberRingLogicalSheet hL kind frame s) = 1 := by
  have one : ∃ j : SlabDirection, χ (logicalMembraneBasis hL j) = 1 := by
    by_contra! absent
    apply nonzero
    apply (logicalMembraneBasis hL).ext
    intro j
    rw [LinearMap.zero_apply]
    have binary (a : Bit) : a = 0 ∨ a = 1 := by
      fin_cases a
      · exact Or.inl rfl
      · exact Or.inr rfl
    exact (binary _).resolve_right (absent j)
  obtain ⟨j,detect⟩ := one
  exact ⟨slabKind j,chamberSheetFrame j,fun s => by rw [chamberRingLogicalSheet_eq_basis,detect]⟩

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberGaugeDetect

-- P1 SOURCE PaperA.RelayConcretePhaseCuts block
/-
module

public import PaperA.RelayLaneEndpointCutGeometry
public import PaperA.RelayLanePhaseCoefficients

/-! Choose actual cuts for the closed lane chain. The first travel
interval provides the odd coefficient and the opposite transverse cuts
provide the five vanishing coefficients. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical Fin.NatCast Topology
open Filter PaperA.Cubical PaperA.Cubical.Grid PaperA.FK.Torus
open PaperA.PauliQuotient PaperA.Relay.Tube

variable {L : ℕ} [NeZero L]

def phaseCutTarget (lane : Lane L) (q : ℕ) : Vertex L :=
  ![0, lane.a lane.f.park + ((L/2 : ℕ) : Fin L), lane.a lane.f.spectator + ((L/2 : ℕ) : Fin L),
    lane.a lane.f.travel + (q : Fin L)]

def lanePhaseTranslation (lane : Lane L) (τ : ℕ) : Vertex L :=
  fun i => closingCoordinate - phaseCutTarget lane (laneCutRadius lane τ+1) i

theorem concreteLanePhaseCutData (lane : Lane L) {τ B : ℕ} (fits : LaneSweepFits lane τ B)
    (travelRoom : 2*laneCutRadius lane τ+1 < firstTravelGap lane)
    (parkRoom : parkOffset lane + laneCutRadius lane τ < L/2) :
    LanePhaseCutData lane τ B fits (firstRelayStage lane)
      (laneCutRadius lane τ+1+(lane.rho+(τ+3))) (lanePhaseTranslation lane τ) := by
  let r := lane.rho+(τ+3)
  let R := laneCutRadius lane τ
  let q := R+1
  let s := lanePhaseTranslation lane τ
  have sizeR : R = r+2*τ := rfl
  have first : (firstRelayStage lane).val ≠ 0 := by change (1 : ℕ) ≠ 0; decide
  have last : (firstRelayStage lane).val ≠ lane.M+1 := by
    have pos := lane.stages_pos
    change (1 : ℕ) ≠ lane.M+1
    omega
  have g : firstTravelGap lane = stageCylinderGap lane (firstRelayStage lane) := firstTravelGap_eq_stage lane
  have rq : r < q := by omega
  have inside : q+R < firstTravelGap lane := by omega
  have sample (i : Axis) : closingCoordinate - s i = phaseCutTarget lane q i := by
    dsimp [s,lanePhaseTranslation,q,R]
    abel
  refine ⟨first,last,by omega,by omega,?_,?_,?_,?_,?_⟩
  · have openAt := (stageSweepBox_travel lane (firstRelayStage lane) fits).1
    have start : (stageSweepBox lane (firstRelayStage lane) τ (fits.room (firstRelayStage lane)) 2).start =
        lane.a lane.f.travel - (r : Fin L) := by
      have skip : ¬((firstRelayStage lane).val = 0 ∨ (firstRelayStage lane).val = lane.M+1) :=
        fun h => h.elim first last
      rw [ite_eq_right skip,show (firstRelayStage lane).val-1 = 0 from rfl,stationOffset_at_start,Nat.cast_zero,add_zero] at openAt
      exact openAt
    change closingCoordinate - (lane.a lane.f.travel + (q : Fin L)) =
      closingCoordinate - ((stageSweepBox lane (firstRelayStage lane) τ (fits.room (firstRelayStage lane)) 2).start +
        ((q+r : ℕ) : Fin L))
    rw [start,show ((q+r : ℕ) : Fin L) = (q : Fin L) + (r : Fin L) from Nat.cast_add q r]
    abel
  · intro i different
    rw [sample]
    exact stageSweepBox_other_travel_cut lane fits rq (by omega) i different
  · intro i
    rw [sample]
    exact stageSweepBox_park_cut lane fits (by omega) i
  · intro i
    rw [sample]
    exact stageSweepBox_spectator_cut lane fits (by omega) i
  · intro j v near
    rw [sample]
    fin_cases j
    · change v (stageCylinderFrame lane.f 1) ≠ lane.a lane.f.park + ((L/2 : ℕ) : Fin L)
      rw [(stageCylinderFrame_transverse lane.f).1]
      exact endpointNeighborhood_misses_park_cut lane τ parkRoom v near
    · change v (stageCylinderFrame lane.f 2) ≠ lane.a lane.f.spectator + ((L/2 : ℕ) : Fin L)
      rw [(stageCylinderFrame_transverse lane.f).2.1]
      exact endpointNeighborhood_misses_spectator_cut lane τ (by omega) v near
    · change v (stageCylinderFrame lane.f 3) ≠ lane.a lane.f.travel + (q : Fin L)
      rw [(stageCylinderFrame_transverse lane.f).2.2]
      exact endpointNeighborhood_misses_travel_cut lane τ (by omega) inside v near

omit [NeZero L] in
theorem eventually_lane_phase_cut_room (m : ℕ) {A : ℝ} (hA : 0 < A) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ (f : Directions) (a : Vertex L)
      (sizes : LaneSizes L (m+logRadius A L) (boxEdgeBound (logRadius A L)) (stationCount L) (logRadius A L)),
      let lane := laneOfSizes f a sizes
      let τ := logRadius A L-1
      2*laneCutRadius lane τ+1 < firstTravelGap lane ∧ parkOffset lane+laneCutRadius lane τ < L/2 := by
  filter_upwards [lane_dimension_estimate m hA,eventually_ge_atTop (9 : ℕ)] with L dim large
  intro _ f a sizes lane τ
  let h := logRadius A L
  let b := boxEdgeBound h
  let rho := m+h
  have hp : 0 < h := sizes.radius_pos
  have bg : 4*h+2 ≤ b := four_radius_add_two_le_boxEdgeBound h
  have r : laneCutRadius lane τ = rho+(h-1+3)+2*(h-1) := rfl
  have p : parkOffset lane = 2*rho+3*b+1 := rfl
  have st : 2*rho+3*b ≤ firstTravelGap lane := by
    rw [firstTravelGap_eq_stage]
    have pos := lane.stages_pos
    have middle : ¬((firstRelayStage lane).val = 0 ∨ (firstRelayStage lane).val = lane.M+1) := by
      change ¬(1 = 0 ∨ (1 : ℕ) = lane.M+1)
      omega
    rw [stageCylinderGap,ite_eq_right middle]
    have st := lane.step_gap
    change 2*rho+3*b ≤ L/lane.M at st
    exact st.trans (Nat.le_add_right _ _)
  refine ⟨by omega,?_⟩
  have bound : parkOffset lane+laneCutRadius lane τ ≤ 2*(2*rho+3*b+2) := by omega
  have dim' : ((2*rho+3*b+2 : ℕ) : ℝ) ≤ Real.sqrt L / 4 := by
    simpa [rho,b,h,Nat.cast_add,Nat.cast_mul] using dim
  have nr : (9 : ℝ) ≤ L := by exact_mod_cast large
  have sqrtSmall : Real.sqrt (L : ℝ) ≤ (L : ℝ)/2 := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    nlinarith only [nr,mul_nonneg (show (0 : ℝ) ≤ L by positivity) (show (0 : ℝ) ≤ L-4 by linarith)]
  have castBound : ((parkOffset lane+laneCutRadius lane τ : ℕ) : ℝ) ≤ (L : ℝ)/4 := by
    have h := (show ((parkOffset lane+laneCutRadius lane τ : ℕ) : ℝ) ≤ ((2*(2*rho+3*b+2) : ℕ) : ℝ) by exact_mod_cast bound)
    push_cast at h dim' ⊢
    linarith only [h,dim',sqrtSmall]
  have half : ((L : ℕ) : ℝ) ≤ 2*((L/2 : ℕ) : ℝ)+1 := by
    exact_mod_cast (show L ≤ 2*(L/2)+1 by omega)
  exact_mod_cast (show ((parkOffset lane+laneCutRadius lane τ : ℕ) : ℝ) < ((L/2 : ℕ) : ℝ) by
    linarith only [half,nr,castBound])

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayConcretePhaseCuts

-- P1 SOURCE PaperA.RelayFillingBoxTransport block
/-
module

public import PaperA.RelayIntegerLiftFilling

/-! Compare modulo-period fillings after embedding two finite cubical boxes
in a common chart by their integer offsets. -/

@[expose] public section
namespace PaperA.Relay
noncomputable section
open scoped Classical Fin.NatCast BigOperators
open PaperA.Cubical PaperA.Cubical.Grid Tile PaperA.FK PaperA.FK.Torus
open PaperA.PauliQuotient PaperA.Relay.Scan

variable {L P Q : ℕ} [NeZero L] [NeZero P] [NeZero Q]

def boxTransferCoordinate (B : Arc P) (C : Arc Q) (x : Fin P) : Fin Q :=
  C.start + ((x-B.start).val : Fin Q)

private theorem local_offset_succ (B : Arc P) {x : Fin P}
    (h : insideTile B (edge x)) :
    (x+1-B.start).val = (x-B.start).val+1 := by
  change (x-B.start).val+1 ≤ B.width at h
  have hw := B.width_lt
  rw [show x+1-B.start = (x-B.start)+1 by abel,
    Fin.val_add_one_of_lt' (by omega)]

def boxTransferTile (B : Arc P) (C : Arc Q) : Tile P → Tile Q
  | vertex x => vertex (boxTransferCoordinate B C x)
  | edge x => edge (boxTransferCoordinate B C x)

def boxTransferWord (B : Axis → Arc P) (C : Axis → Arc Q) (w : Word P 4) : Word Q 4 :=
  four (fun i => boxTransferTile (B i) (C i) (tiles w i))

theorem boxTransferWord_native (B : Axis → Arc P) (C : Axis → Arc Q)
    (I : Finset Axis) (v : Vertex P) :
    boxTransferWord B C (native I v) =
      native I (fun i => boxTransferCoordinate (B i) (C i) (v i)) := by
  unfold boxTransferWord
  rw [native,tiles_four]
  apply congrArg four
  funext i
  by_cases hi : i ∈ I <;> simp [hi,boxTransferTile]

private theorem boxTransferCoordinate_succ (B : Arc P) (C : Arc Q) (x : Fin P)
    (h : insideTile B (edge x)) :
    boxTransferCoordinate B C (x+1) = boxTransferCoordinate B C x + 1 := by
  unfold boxTransferCoordinate
  rw [local_offset_succ B h, Nat.cast_add, Nat.cast_one, add_assoc]

private theorem boxTransfer_endTerms (B : Axis → Arc P) (C : Axis → Arc Q)
    (t : Axis → Tile P) (i : Axis) (h : insideTile (B i) (t i)) :
    recode (boxTransferWord B C) (endTerms t i) =
      endTerms (fun j => boxTransferTile (B j) (C j) (t j)) i := by
  have hupdate (a : Tile P) :
      boxTransferWord B C (four (Function.update t i a)) =
        four (Function.update (fun j => boxTransferTile (B j) (C j) (t j)) i
          (boxTransferTile (B i) (C i) a)) := by
    unfold boxTransferWord
    rw [tiles_four]
    apply congrArg four
    funext j
    by_cases hj : j = i
    · subst j
      simp
    · simp [Function.update_of_ne hj]
  cases ht : t i with
  | vertex x => simp only [endTerms,ht,boxTransferTile,map_zero]
  | edge x =>
    rw [ht] at h
    simp only [endTerms,ht,map_add,recode_atom,hupdate,boxTransferTile,
      boxTransferCoordinate_succ _ _ _ h]

theorem boxTransfer_d {B : Axis → Arc P} (C : Axis → Arc Q)
    {q : ℕ} {a : Chain (Word P 4)} (ha : a ∈ localChains B q) :
    recode (boxTransferWord B C) (d 4 a) = d 4 (recode (boxTransferWord B C) a) := by
  apply on_support ((recode (boxTransferWord B C)).comp (d 4))
    ((d 4).comp (recode (boxTransferWord B C))) a
  intro w hw
  change recode (boxTransferWord B C) (d 4 (atom w)) =
    d 4 (recode (boxTransferWord B C) (atom w))
  have hi := (insideWord_fin4_iff_tiles B w).mp (ha hw).1
  obtain ⟨t,rfl⟩ : ∃ t, four t = w := ⟨tiles w,four_tiles w⟩
  rw [d_four,map_sum,recode_atom,boxTransferWord,tiles_four,d_four]
  exact Finset.sum_congr rfl fun i _ =>
    boxTransfer_endTerms B C t i (by simpa only [tiles_four] using hi i)

private theorem boxTransferTile_inside (B : Arc P) (C : Arc Q) (hWidth : B.width ≤ C.width)
    (t : Tile P) (h : insideTile B t) : insideTile C (boxTransferTile B C t) := by
  cases t with
  | vertex x =>
    change (x-B.start).val ≤ B.width at h
    change (C.start + ((x-B.start).val : Fin Q) - C.start).val ≤ C.width
    rw [add_sub_cancel_left,Fin.val_natCast,Nat.mod_eq_of_lt]
    · omega
    · have hq := C.width_lt
      omega
  | edge x =>
    change (x-B.start).val+1 ≤ B.width at h
    change (C.start + ((x-B.start).val : Fin Q) - C.start).val+1 ≤ C.width
    rw [add_sub_cancel_left,Fin.val_natCast,Nat.mod_eq_of_lt]
    · omega
    · have hq := C.width_lt
      omega

theorem boxTransferWord_degree (B : Axis → Arc P) (C : Axis → Arc Q) (w : Word P 4) :
    degree (boxTransferWord B C w) = degree w := by
  have h : dirs (boxTransferWord B C w) = dirs w := by
    ext i
    simp only [dirs,boxTransferWord,tiles_four,Finset.mem_filter,Finset.mem_univ,true_and]
    cases tiles w i <;> rfl
  rw [degree_dirs,h,← degree_dirs]

theorem boxTransfer_local {B : Axis → Arc P} {C : Axis → Arc Q}
    (hWidth : ∀ i, (B i).width ≤ (C i).width) {q : ℕ}
    {a : Chain (Word P 4)} (ha : a ∈ localChains B q) :
    recode (boxTransferWord B C) a ∈ localChains C q := by
  intro w hw
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
  have hi := (insideWord_fin4_iff_tiles B u).mp (ha hu).1
  refine ⟨(insideWord_fin4_iff_tiles C _).mpr ?_, (boxTransferWord_degree B C u).trans (ha hu).2⟩
  intro i
  simpa only [boxTransferWord,tiles_four] using
    boxTransferTile_inside (B i) (C i) (hWidth i) (tiles u i) (hi i)

theorem reduceCoordinate_natCast (period : L ∣ P) (n : ℕ) :
    reduceCoordinate (L := L) (n : Fin P) = (n : Fin L) := by
  apply Fin.ext
  simp only [reduceCoordinate,Fin.val_natCast,Nat.mod_mod_of_dvd _ period]

theorem reduceCoordinate_add (period : L ∣ P) (x y : Fin P) :
    reduceCoordinate (L := L) (x+y) = reduceCoordinate x + reduceCoordinate y := by
  apply Fin.ext
  simp only [reduceCoordinate,Fin.val_natCast,Fin.val_add,Nat.mod_mod_of_dvd _ period]
  exact Nat.add_mod x.val y.val L

theorem boxTransfer_reduces_coordinate (p : L ∣ P) (q : L ∣ Q)
    {B : Arc P} {C : Arc Q}
    (hBase : reduceCoordinate (L := L) C.start = reduceCoordinate B.start) (x : Fin P) :
    reduceCoordinate (L := L) (boxTransferCoordinate B C x) = reduceCoordinate x := by
  rw [boxTransferCoordinate,reduceCoordinate_add q,reduceCoordinate_natCast q,hBase,
    ← reduceCoordinate_natCast p,← reduceCoordinate_add p,Fin.cast_val_eq_self,add_sub_cancel]

theorem boxTransfer_reduces (p : L ∣ P) (q : L ∣ Q)
    {B : Axis → Arc P} {C : Axis → Arc Q}
    (hBase : ∀ i, reduceCoordinate (L := L) (C i).start = reduceCoordinate (B i).start)
    (a : Chain (Word P 4)) :
    recode (reduceWord (L := L)) (recode (boxTransferWord B C) a) = recode reduceWord a := by
  apply on_support ((recode (reduceWord (L := L))).comp (recode (boxTransferWord B C)))
    (recode reduceWord) a
  intro w _
  simp only [LinearMap.comp_apply,recode_atom]
  apply congrArg atom
  unfold reduceWord boxTransferWord
  rw [tiles_four]
  apply congrArg four
  funext i
  cases tiles w i <;> simp only [boxTransferTile,reduceTile,boxTransfer_reduces_coordinate p q (hBase i)]

def boxTransferTwoChain (B : Axis → Arc P) (C : Axis → Arc Q) (F : TwoChain P) : TwoChain Q :=
  ⟨recode (boxTransferWord B C) F.val, fun w hw => by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
    exact (boxTransferWord_degree B C u).trans (F.property hu)⟩

theorem boxTransfer_reduces_twoChain (p : L ∣ P) (q : L ∣ Q)
    {B : Axis → Arc P} {C : Axis → Arc Q}
    (hBase : ∀ i, reduceCoordinate (L := L) (C i).start = reduceCoordinate (B i).start)
    (F : TwoChain P) :
    reduceTwoChain (boxTransferTwoChain B C F) = reduceTwoChain (L := L) F := by
  apply Subtype.ext
  exact boxTransfer_reduces p q hBase F.val

end
end PaperA.Relay
-/
-- P1 END PaperA.RelayFillingBoxTransport

-- P1 SOURCE PaperA.RelayIntegerFillingInTorusBox block
/-
module

public import PaperA.RelayIntegerFillingClass

/-! Any original-torus box filling agrees with the finite integer lift
of the same rooted bond chain, even for an arc crossing the seam. -/

@[expose] public section
namespace PaperA.Relay
noncomputable section
open scoped Classical Fin.NatCast BigOperators
open PaperA.Cubical PaperA.Cubical.Grid Tile PaperA.FK PaperA.FK.Torus
open PaperA.FK.Torus.IsingGeometry PaperA.Ising PaperA.Ising.Torus PaperA.Ising.StaticWinding
open PaperA.PauliQuotient PaperA.Relay.Scan

variable {L P : ℕ} [NeZero L] [NeZero P]

theorem reduceCoordinate_same (v : Fin L) : reduceCoordinate (L := L) v = v :=
  Fin.cast_val_eq_self v

theorem reduceTwoChain_same (F : TwoChain L) : reduceTwoChain (L := L) F = F := by
  apply Subtype.ext
  change recode reduceWord F.val = F.val
  apply on_support (recode reduceWord) LinearMap.id F.val
  intro w _
  simp only [recode_atom,LinearMap.id_apply]
  apply congrArg atom
  conv_rhs => rw [← four_tiles w]
  unfold reduceWord
  apply congrArg four
  funext i
  cases tiles w i <;> simp only [reduceTile,reduceCoordinate_same]

theorem integerLiftFilling_class_eq_of_torus_box (hL : 5 ≤ L) (hP : 5 ≤ P)
    (period : L ∣ P) {A : Finset (Bond L)} {sheets : Vertex L → Axis → ℤ}
    (chart : IntegerLiftChart sheets P) (liftA : ConsistentBondLift A sheets)
    (r : Vertex L) (reach : ∀ e ∈ A, Reach (graph L) A r ((graph L).src e))
    (evenA : even (graph L) (edgeBits A)) (B : Axis → Arc L)
    (inA : bondMaskChain A ∈ localChains B 1)
    (F : TwoChain L) (inF : F.val ∈ localChains B 2) (dF : d 4 F.val = bondMaskChain A) :
    sectorClass (reduceTwoChain (L := L) (integerLiftFilling hL hP chart liftA evenA)) =
      sectorClass F := by
  let G := integerLiftFilling hL hP chart liftA evenA
  have gSpec := integerLiftFilling_spec hL hP chart liftA evenA
  let oG : Axis → ℕ := fun i => L*(boxLiftSheets B r i).toNat
  let oF : Axis → ℕ := fun i => (B i).start.val + integerLiftRootShift chart r i
  have dF' : d 4 F.val = ∑ e ∈ A, atom (native {(bondAnchor e).1} (bondAnchor e).2) := by
    rw [dF,bondMaskChain_eq_sum]
    simp only [edgeKey_bond_anchor hL]
  have hEq : sectorClass (reduceTwoChain (L := L) G) =
      sectorClass (reduceTwoChain (L := L) F) := by
    apply projected_box_fillings_eq_of_bond_offsets hL period (dvd_refl L)
      (integerLiftBox hP) B G F gSpec.1 inF A
      (integerLiftVertex chart) id gSpec.2 dF' oG oF
    · intro i
      unfold oG
      rw [show reduceCoordinate (L := L) (integerLiftBox hP i).start = 0 from rfl]
      apply Fin.ext
      rw [Fin.val_natCast,Nat.mul_mod_right]
      rfl
    · intro i
      simp only [oF,Nat.cast_add,integerLiftRootShift_cast,add_zero,Fin.cast_val_eq_self,
        reduceCoordinate_same]
    · intro e he i
      change oG i + (integerLiftVertex chart (bondAnchor e).2 i-0).val =
        (B i).start.val + integerLiftRootShift chart r i +
          ((bondAnchor e).2 i-(B i).start).val
      rw [sub_zero]
      apply Int.ofNat_inj.mp
      push_cast
      have hnon : 0 ≤ boxLiftSheets B r i := by unfold boxLiftSheets; split <;> omega
      dsimp only [oG]
      rw [Nat.cast_mul,Int.toNat_of_nonneg hnon,integerLiftRootShift_value hL,
        integerLiftVertex_value]
      have hDiff := consistentLift_difference_of_anchor_root hL liftA
        (boxLift_consistent hL B A inA) r reach e he i
      have hb := boxLift_coordinate B (bondAnchor e).2 i
      simp only [liftCoordinate] at hDiff hb ⊢
      linarith
  rw [reduceTwoChain_same] at hEq
  exact hEq

end
end PaperA.Relay
-/
-- P1 END PaperA.RelayIntegerFillingInTorusBox

-- P1 SOURCE PaperA.RelayNativeSlotNormalization block
/-
module

public import PaperA.RelayNativeSlotLaw

/-! The global-slot masses are normalized whenever the good schedule has
positive mass. The source law already assigns zero to illegal syndromes. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus
open PaperA.FiniteBadEvents PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.Relay.Tube PaperA.Relay.Current PaperA.Relay.Marked

variable {L : ℕ} [NeZero L]

theorem nativeGlobalSlotMass_nonneg (lane : Lane L) (hL : 5 ≤ L) {τ B : ℕ}
    (fits : LaneSweepFits lane τ B) {x : ℝ} (hx : 0 ≤ x)
    (kind : PauliKind) (k : ℕ) (s : Syndrome (L := L)) :
    0 ≤ nativeGlobalSlotMass lane hL fits x kind k s := by
  have event (A : LaneTuple lane × Finset (Bond L) → Prop) :
      0 ≤ eventMass (fun p => tupleLaw x p.1 * sectorLaw L x p.2) A := by
    unfold eventMass
    exact Finset.sum_nonneg fun p _ => by
      split
      · exact mul_nonneg (tupleLaw_nonneg hx p.1) (sectorLaw_nonneg L hx p.2)
      · exact le_rfl
  unfold nativeGlobalSlotMass
  exact div_nonneg (event _) (event _)

theorem nativeGlobalSlotMass_sum_one (lane : Lane L) (hL : 5 ≤ L) {τ B : ℕ}
    (fits : LaneSweepFits lane τ B) {x : ℝ} (hx : 0 ≤ x)
    (goodMass : 0 < eventMass (tupleLaw x) (lane.densityDomain τ))
    (kind : PauliKind) (k : ℕ) :
    ∑ s : Syndrome (L := L), nativeGlobalSlotMass lane hL fits x kind k s = 1 := by
  let μ := fun p : LaneTuple lane × Finset (Bond L) => tupleLaw x p.1 * sectorLaw L x p.2
  let P (p : LaneTuple lane × Finset (Bond L)) (s : Syndrome (L := L)) :=
    ∃ good : lane.densityDomain τ p.1, ∃ legal : physical (edgeBits p.2),
      endState hL (syndromeWithActiveMask kind ⟨edgeBits p.1.1,good.1.1⟩ ⟨edgeBits p.2,legal⟩)
        ((laneNativeWord lane hL fits p.1 kind).take k) = s
  let Q (p : LaneTuple lane × Finset (Bond L)) := lane.densityDomain τ p.1 ∧ True
  have den : eventMass μ Q = eventMass (tupleLaw x) (lane.densityDomain τ) := by
    change eventMass (fun p : LaneTuple lane × Finset (Bond L) => tupleLaw x p.1 * sectorLaw L x p.2)
      (fun p => lane.densityDomain τ p.1 ∧ True) = _
    rw [eventMass_product (tupleLaw x) (sectorLaw L x) (lane.densityDomain τ) (fun _ => True),
      eventMass_sector_unrestricted (L := L) x hx,mul_one]
  change (∑ s : Syndrome (L := L), eventMass μ (fun p => P p s) / eventMass μ Q) = 1
  rw [← Finset.sum_div]
  apply (div_eq_iff (by rw [den]; exact goodMass.ne')).mpr
  rw [one_mul]
  unfold eventMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  by_cases good : lane.densityDomain τ p.1
  · by_cases legal : physical (edgeBits p.2)
    · let z := endState hL (syndromeWithActiveMask kind ⟨edgeBits p.1.1,good.1.1⟩ ⟨edgeBits p.2,legal⟩)
        ((laneNativeWord lane hL fits p.1 kind).take k)
      have pred (s : Syndrome (L := L)) : P p s ↔ z = s := by
        constructor
        · rintro ⟨_,_,hs⟩
          exact hs
        · exact fun hs => ⟨good,legal,hs⟩
      simp only [pred,Q,good,and_self,ite_true,Finset.sum_ite_eq,Finset.mem_univ]
    · have hμ : μ p = 0 := by
        dsimp only [μ]
        rw [sectorLaw_zero_of_not_physical hL x p.2 legal,mul_zero]
      simp only [hμ,ite_self,Finset.sum_const_zero]
  · have no (s : Syndrome (L := L)) : ¬P p s := fun h => good h.choose
    simp [Q,good,no]

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayNativeSlotNormalization

-- P1 SOURCE PaperA.NativeExponentBelowMembrane block
/-
module

public import PaperA.NativeColdExactLifetime
public import PaperA.IsingFirstExit
public import PaperA.IsingSourcePaths
public import PaperA.IsingXiCanonicalFreeLimit
public import PaperA.IsingXiFreeVolume
public import PaperA.IsingXiBoxEmbedding
public import PaperA.IsingXiNativeMemory
public import PaperA.IsingStaticRateLimits
public import PaperA.IsingStaticFreeAxisBoxes
public import PaperA.IsingStaticNativeRate
public import PaperA.NativeStaticRateOrdered
public import PaperA.NativeOrderedPaper
public import PaperA.RelayChamberOpenVarianceWindowScale

/-! The exact lifetime exponent of Theorem III.2 lies strictly below the
membrane energy estimate `2w` throughout the ordered phase. Switching one
bond of a unit square shows that the free nearest-neighbour correlation is
strictly larger than `tanh K = e^{-w}`; the axial infimum formula then gives
`τ_hom ≤ -log g_K(e₁) < w`. -/

@[expose] public section
namespace PaperA.Ising.Xi
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.Cubical PaperA.Ising.FreeLatticeBox

section Switching

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Strict single-bond comparison: if the bond `e` lies in an even edge set
of positive weight and `0 < x e < 1`, the two-point function across `e`
exceeds `x e`. Switching `e` maps even sets onto sets with sources at the
ends of `e`. -/
theorem sourceCorrelation_gt_edge_of_even (G : Graph V E) (x : E → ℝ)
    (hx : ∀ a, 0 ≤ x a ∧ x a ≤ 1) {e : E} (he0 : 0 < x e) (he1 : x e < 1)
    {S : Finset E} (heS : e ∈ S) (hEven : (incident G).mulVecLin (edgeBits S) = 0)
    (hpos : 0 < sourceWeight x S) :
    x e < sourceCorrelation G x (G.src e) (G.dst e) := by
  have hZ := sourceSum_zero_pos G x (fun a => (hx a).1)
  have flipBits (A : Finset E) : (incident G).mulVecLin (edgeBits (symmDiff A {e})) =
      (incident G).mulVecLin (edgeBits A) + twoSource (G.src e) (G.dst e) := by
    rw [edgeBits_symmDiff, map_add, boundary_singleton]
  have flipWeight (A : Finset E) :
      x e * sourceWeight x A ≤ sourceWeight x (symmDiff A {e}) := by
    unfold sourceWeight
    by_cases hA : e ∈ A
    · have hEq : symmDiff A {e} = A.erase e := by
        ext f
        by_cases hf : f = e
        · subst hf
          simp [Finset.mem_symmDiff, hA]
        · simp [Finset.mem_symmDiff, hf]
      rw [hEq, ← Finset.mul_prod_erase A x hA]
      have hw : 0 ≤ ∏ a ∈ A.erase e, x a := Finset.prod_nonneg fun a _ => (hx a).1
      nlinarith [mul_nonneg (sub_nonneg.mpr he1.le) hw,
        mul_nonneg he0.le (mul_nonneg (sub_nonneg.mpr he1.le) hw)]
    · have hEq : symmDiff A {e} = insert e A := by
        ext f
        by_cases hf : f = e
        · subst hf
          simp [Finset.mem_symmDiff, hA]
        · simp [Finset.mem_symmDiff, hf]
      rw [hEq]
      exact le_of_eq (Finset.prod_insert hA).symm
  have strict : x e * sourceWeight x S < sourceWeight x (symmDiff S {e}) := by
    have hEq : symmDiff S {e} = S.erase e := by
      ext f
      by_cases hf : f = e
      · subst hf
        simp [Finset.mem_symmDiff, heS]
      · simp [Finset.mem_symmDiff, hf]
    have hsplit : sourceWeight x S = x e * ∏ a ∈ S.erase e, x a :=
      (Finset.mul_prod_erase S x heS).symm
    have hP : 0 < ∏ a ∈ S.erase e, x a := by
      rw [hsplit] at hpos
      by_contra hneg
      push_neg at hneg
      nlinarith
    rw [hEq, hsplit]
    unfold sourceWeight
    nlinarith [mul_pos (sub_pos.mpr he1) hP, mul_nonneg he0.le (mul_pos (sub_pos.mpr he1) hP).le]
  have reindex : (∑ A : Finset E, if (incident G).mulVecLin (edgeBits A) = 0
        then sourceWeight x (symmDiff A {e}) else 0) =
      sourceSum G x (twoSource (G.src e) (G.dst e)) := by
    unfold sourceSum
    refine Finset.sum_nbij' (fun A => symmDiff A {e}) (fun A => symmDiff A {e})
      (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
      (fun A _ => by simp) (fun A _ => by simp) (fun A _ => ?_)
    try dsimp only
    by_cases hA : (incident G).mulVecLin (edgeBits A) = 0
    · have hT : (incident G).mulVecLin (edgeBits (symmDiff A {e})) =
          twoSource (G.src e) (G.dst e) := by
        rw [flipBits, hA, zero_add]
      rw [if_pos hA, if_pos hT]
    · have hT : ¬ (incident G).mulVecLin (edgeBits (symmDiff A {e})) =
          twoSource (G.src e) (G.dst e) := fun h =>
        hA (add_right_cancel (((flipBits A).symm.trans h).trans (zero_add _).symm))
      rw [if_neg hA, if_neg hT]
  unfold sourceCorrelation
  rw [lt_div_iff₀ hZ, ← reindex]
  unfold sourceSum
  rw [Finset.mul_sum]
  apply Finset.sum_lt_sum
  · intro A _
    by_cases hA : (incident G).mulVecLin (edgeBits A) = 0
    · rw [if_pos hA, if_pos hA]
      exact flipWeight A
    · rw [ite_eq_right hA, ite_eq_right hA, mul_zero]
  · refine ⟨S, Finset.mem_univ _, ?_⟩
    rw [if_pos hEven, if_pos hEven]
    exact strict

/-- Four two-source vectors around a square cancel modulo two. -/
theorem twoSource_square (a b c d : V) :
    twoSource a b + twoSource a c + twoSource c d + twoSource b d = 0 := by
  let f (v : V) : Bits V := Pi.single v 1
  change (f a + f b) + (f a + f c) + (f c + f d) + (f b + f d) = 0
  have pair : (f a + f b) + (f a + f c) + (f c + f d) + (f b + f d) =
      (f a + f a) + (f b + f b) + ((f c + f c) + (f d + f d)) := by abel
  rw [pair]
  simp only [ZModModule.add_self]

def fourEdges (a b c d : E) : Finset E :=
  symmDiff (symmDiff (symmDiff {a} {b}) {c}) {d}

private theorem boundary_fourEdges (G : Graph V E) (a b c d : E) :
    (incident G).mulVecLin (edgeBits (fourEdges a b c d)) =
      twoSource (G.src a) (G.dst a) + twoSource (G.src b) (G.dst b) +
        twoSource (G.src c) (G.dst c) + twoSource (G.src d) (G.dst d) := by
  unfold fourEdges
  rw [edgeBits_symmDiff, edgeBits_symmDiff, edgeBits_symmDiff, map_add, map_add, map_add,
    boundary_singleton, boundary_singleton, boundary_singleton, boundary_singleton]

private theorem first_mem_fourEdges (a b c d : E) (hb : a ≠ b) (hc : a ≠ c) (hd : a ≠ d) :
    a ∈ fourEdges a b c d := by
  simp [fourEdges, Finset.mem_symmDiff, hb, hc, hd]

end Switching

/-- The axial bond `(0, centre)` of the radius-one free box. -/
def unitSquareBond₀ : BoxBond 1 := ⟨((0 : Axis), center 1), by change 1 < 2; omega⟩

/-- The bond `(1, centre)`. -/
def unitSquareBond₁ : BoxBond 1 := ⟨((1 : Axis), center 1), by change 1 < 2; omega⟩

/-- The bond in direction `0` leaving the far end of `unitSquareBond₁`. -/
def unitSquareBond₂ : BoxBond 1 := ⟨((0 : Axis), (boxGraph 1).dst unitSquareBond₁), by
  show ((boxGraph 1).dst unitSquareBond₁ 0).val < 2 * 1
  rw [boxGraph_dst_val]
  simp [unitSquareBond₁, center]⟩

/-- The bond in direction `1` leaving the far end of `unitSquareBond₀`. -/
def unitSquareBond₃ : BoxBond 1 := ⟨((1 : Axis), (boxGraph 1).dst unitSquareBond₀), by
  show ((boxGraph 1).dst unitSquareBond₀ 1).val < 2 * 1
  rw [boxGraph_dst_val]
  simp [unitSquareBond₀, center]⟩

theorem unitSquare_corner :
    (boxGraph 1).dst unitSquareBond₂ = (boxGraph 1).dst unitSquareBond₃ := by
  funext k
  fin_cases k <;> decide

/-- The unit square through `unitSquareBond₀`. -/
def unitSquare : Finset (BoxBond 1) :=
  fourEdges unitSquareBond₀ unitSquareBond₁ unitSquareBond₂ unitSquareBond₃

theorem unitSquare_even : (incident (boxGraph 1)).mulVecLin (edgeBits unitSquare) = 0 := by
  unfold unitSquare
  rw [boundary_fourEdges]
  have h₀ : (boxGraph 1).src unitSquareBond₀ = center 1 := rfl
  have h₁ : (boxGraph 1).src unitSquareBond₁ = center 1 := rfl
  have h₂ : (boxGraph 1).src unitSquareBond₂ = (boxGraph 1).dst unitSquareBond₁ := rfl
  have h₃ : (boxGraph 1).src unitSquareBond₃ = (boxGraph 1).dst unitSquareBond₀ := rfl
  rw [h₀, h₁, h₂, h₃, unitSquare_corner]
  exact twoSource_square _ _ _ _

theorem unitSquareBond₀_mem : unitSquareBond₀ ∈ unitSquare := by
  have h₁ : unitSquareBond₀ ≠ unitSquareBond₁ := fun h => by
    have := congrArg (fun b : BoxBond 1 => b.val.1) h
    simp [unitSquareBond₀, unitSquareBond₁] at this
  have h₂ : unitSquareBond₀ ≠ unitSquareBond₂ := fun h => by
    have := congrArg (fun b : BoxBond 1 => (b.val.2 1).val) h
    simp [unitSquareBond₀, unitSquareBond₁, unitSquareBond₂, boxGraph_dst_val, center] at this
  have h₃ : unitSquareBond₀ ≠ unitSquareBond₃ := fun h => by
    have := congrArg (fun b : BoxBond 1 => b.val.1) h
    simp [unitSquareBond₀, unitSquareBond₃] at this
  exact first_mem_fourEdges _ _ _ _ h₁ h₂ h₃

/-- The strict nearest-neighbour bound in the radius-one free box. -/
theorem cube_unit_correlation_gt {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    x < sourceCorrelation (boxGraph 1) (fun _ => x)
      ((boxGraph 1).src unitSquareBond₀) ((boxGraph 1).dst unitSquareBond₀) :=
  sourceCorrelation_gt_edge_of_even (boxGraph 1) (fun _ => x) (fun _ => ⟨hx.le, hx1.le⟩)
    (e := unitSquareBond₀) hx hx1 unitSquareBond₀_mem unitSquare_even
    (by unfold sourceWeight; exact Finset.prod_pos fun _ _ => hx)

/-- `g_K(e₁) > tanh K` for the infinite-volume free correlation at every
activity `0 < x < 1`. -/
theorem freeLimitCorrelation_axis_unit_gt {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    x < freeLimitCorrelation x (latticeAxisPoint (0 : Axis) 1) := by
  have he : cubeLatticePoint 1 ((boxGraph 1).dst unitSquareBond₀) =
      latticeAxisPoint (0 : Axis) 1 := by
    funext j
    by_cases h : j = 0
    · subst j
      simp [cubeLatticePoint, latticeAxisPoint, boxGraph_dst_val, center, unitSquareBond₀]
    · simp [cubeLatticePoint, latticeAxisPoint, boxGraph_dst_val, center, unitSquareBond₀, h]
  have hcorr := cubeCorrelation_le_freeLimitPair hx.le hx1.le 1 (center 1)
    ((boxGraph 1).dst unitSquareBond₀)
  rw [cubeLatticePoint_center, he] at hcorr
  exact (cube_unit_correlation_gt hx hx1).trans_le hcorr

end
end PaperA.Ising.Xi

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped ENNReal Topology
open Filter PaperA.Ising.Xi PaperA.Targets PaperA.LowTemperature

/-- `τ_hom(w) ≤ -log g_K(e₁) < w`: the axial mass is strictly below the
penalty at every positive penalty. -/
theorem nativeAxialMass_lt_penalty {w : ℝ} (hw : 0 < w) :
    nativeAxialMass (Real.exp_pos (-w)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le)) < w := by
  have hx : 0 < Real.exp (-w) := Real.exp_pos _
  have hx1 : Real.exp (-w) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hw)
  have hgt := Xi.freeLimitCorrelation_axis_unit_gt hx hx1
  have hg1 : Real.exp (-w) < (nativeFreeAxialData (Real.exp_pos (-w))
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le))).g 1 := by
    show Real.exp (-w) <
      Xi.freeLimitCorrelation (Real.exp (-w)) (Xi.latticeAxisPoint 0 ((1 : ℕ) : ℤ))
    rw [Nat.cast_one]
    exact hgt
  have hlog : -Real.log ((nativeFreeAxialData (Real.exp_pos (-w))
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le))).g 1) < w := by
    have h := Real.log_lt_log hx hg1
    rw [Real.log_exp] at h
    linarith
  have hcost := axialMass_le_cost (nativeFreeAxialData (Real.exp_pos (-w))
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le))) (n := 1) Nat.one_pos
  unfold nativeAxialMass
  refine hcost.trans_lt ?_
  simpa [axialCost] using hlog

/-- The exact lifetime exponent `2/ξ` of Theorem III.2 is strictly below the
membrane energy estimate `2w` at every penalty of the ordered phase. -/
theorem native_exact_exponent_lt_membrane {w : ℝ} (cold : plusCriticalPenalty < w) :
    2 * (nativeCorrelationLength (paper_ordered_coupling cold).1
      (ordered_coupling_free_decay (paper_ordered_coupling cold).1
        (paper_ordered_coupling cold).2))⁻¹ < 2 * w := by
  rw [← (native_static_winding_rate_ordered (paper_ordered_coupling cold).1
    (paper_ordered_coupling cold).2).2.2.1]
  linarith [nativeAxialMass_lt_penalty (paper_ordered_coupling cold).1]

/-! ### Vanishing rate of the exact exponent, conditional on DCP25

The paper quotes the four-dimensional correlation-length law
`ξ(K) = (K_c - K)^{-1/2+o(1)}` as `K ↑ K_c` from Duminil-Copin and Panis
(Theorem 1.6 of DCP25).  That theorem is not formalized here.  It enters
below only as the explicit hypothesis `DCP25CorrelationLengthLaw`; the
transfer from the coupling `K` to the penalty `w` is proved. -/

/-- The cold-phase free-limit correlation length `ξ(w)`, extended by `0`
outside the ordered phase. -/
def coldCorrelationLength (w : ℝ) : ℝ :=
  if cold : plusCriticalPenalty < w then
    nativeCorrelationLength (paper_ordered_coupling cold).1
      (ordered_coupling_free_decay (paper_ordered_coupling cold).1 (paper_ordered_coupling cold).2)
  else 0

/-- The same correlation length read as a function of the Ising coupling,
through `w = -log tanh K`. -/
def couplingCorrelationLength (K : ℝ) : ℝ :=
  coldCorrelationLength (-Real.log (Real.tanh K))

/-- External input (DCP25, Theorem 1.6), stated for the correlation length of
this development: `log ξ(K) / log (K_c - K) → -1/2` as `K ↑ K_c`.  Not proved
here; it is a hypothesis of `native_exact_exponent_vanishing_rate`. -/
def DCP25CorrelationLengthLaw : Prop :=
  Tendsto (fun K => Real.log (couplingCorrelationLength K) / Real.log (plusCriticalCoupling - K))
    (𝓝[<] plusCriticalCoupling) (𝓝 (-1 / 2))

theorem coldCorrelationLength_pos {w : ℝ} (cold : plusCriticalPenalty < w) :
    0 < coldCorrelationLength w := by
  obtain ⟨-, hm, hmξ, -⟩ := native_static_winding_rate_ordered (paper_ordered_coupling cold).1
    (paper_ordered_coupling cold).2
  rw [hmξ] at hm
  unfold coldCorrelationLength
  rw [dif_pos cold]
  exact inv_pos.mp hm

theorem couplingCorrelationLength_artanh {w : ℝ} (hw : 0 < w) :
    couplingCorrelationLength (Real.artanh (Real.exp (-w))) = coldCorrelationLength w := by
  unfold couplingCorrelationLength
  rw [Real.tanh_artanh ⟨by linarith [Real.exp_pos (-w)], Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hw)⟩,
    Real.log_exp, neg_neg]

/-- `artanh y - artanh x ≥ (y - x)/2` for `0 < x ≤ y < 1`. -/
theorem artanh_sub_artanh_ge {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y < 1) :
    (y - x) / 2 ≤ Real.artanh y - Real.artanh x := by
  have hxIcc : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hyIcc : y ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, hy.le⟩
  have plus : Real.log (1 + x) ≤ Real.log (1 + y) := Real.log_le_log (by linarith) (by linarith)
  have hq : (1 - y) / (1 - x) ≤ 1 - (y - x) := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 - x)]
    nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hxy)]
  have minus : y - x ≤ Real.log (1 - x) - Real.log (1 - y) := by
    have h := Real.log_le_sub_one_of_pos (div_pos (show (0 : ℝ) < 1 - y by linarith)
      (show (0 : ℝ) < 1 - x by linarith))
    rw [Real.log_div (show (0 : ℝ) < 1 - y by linarith).ne'
      (show (0 : ℝ) < 1 - x by linarith).ne'] at h
    linarith
  rw [Real.artanh_eq_half_log hxIcc, Real.artanh_eq_half_log hyIcc,
    Real.log_div (show (0 : ℝ) < 1 + y by linarith).ne' (show (0 : ℝ) < 1 - y by linarith).ne',
    Real.log_div (show (0 : ℝ) < 1 + x by linarith).ne' (show (0 : ℝ) < 1 - x by linarith).ne']
  linarith

theorem coupling_gap_pos {w : ℝ} (cold : plusCriticalPenalty < w) :
    0 < plusCriticalCoupling - Real.artanh (Real.exp (-w)) :=
  sub_pos.mpr (paper_ordered_coupling cold).2

/-- Upper comparison `K_c - K(w) ≤ (w - w_c)/(1 - tanh K_c)`. -/
theorem coupling_gap_upper {w : ℝ} (cold : plusCriticalPenalty < w) :
    plusCriticalCoupling - Real.artanh (Real.exp (-w)) ≤
      (w - plusCriticalPenalty) / (1 - Real.tanh plusCriticalCoupling) := by
  have hw : 0 < w := (paper_ordered_coupling cold).1
  have hx : Real.exp (-w) ∈ Set.Ioo (-1 : ℝ) 1 :=
    ⟨by linarith [Real.exp_pos (-w)], Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hw)⟩
  have zero : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by constructor <;> norm_num
  have hK : 0 < Real.artanh (Real.exp (-w)) := by
    simpa only [Real.artanh_zero] using
      (Real.artanh_lt_artanh_iff zero hx).mpr (Real.exp_pos (-w))
  have hpen : nativeXiPaperPenalty (Real.artanh (Real.exp (-w))) = w := by
    rw [nativeXiPaperPenalty, Real.tanh_artanh hx, Real.log_exp, neg_neg]
  have h := PaperA.Relay.Tube.couplingDifference_le_penaltyDifference hK
    (paper_ordered_coupling cold).2.le
  rw [hpen] at h
  exact h

/-- Lower comparison `K_c - K(w) ≥ e^{-w} (w - w_c)/2`. -/
theorem coupling_gap_lower {w : ℝ} (cold : plusCriticalPenalty < w) :
    Real.exp (-w) * (w - plusCriticalPenalty) / 2 ≤
      plusCriticalCoupling - Real.artanh (Real.exp (-w)) := by
  have hy : Real.exp (-plusCriticalPenalty) = Real.tanh plusCriticalCoupling :=
    nativeXiPaperPenalty_activity plusCriticalCoupling_pos
  have hKc : Real.artanh (Real.tanh plusCriticalCoupling) = plusCriticalCoupling :=
    Real.artanh_tanh _
  have hsplit : Real.exp (-plusCriticalPenalty) =
      Real.exp (-w) * Real.exp (w - plusCriticalPenalty) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hgrow : Real.exp (-w) * (w - plusCriticalPenalty) ≤
      Real.exp (-plusCriticalPenalty) - Real.exp (-w) := by
    rw [hsplit]
    have h := Real.add_one_le_exp (w - plusCriticalPenalty)
    nlinarith [Real.exp_pos (-w)]
  have hxy : Real.exp (-w) ≤ Real.exp (-plusCriticalPenalty) :=
    Real.exp_le_exp.mpr (by linarith)
  have hy1 : Real.exp (-plusCriticalPenalty) < 1 := by
    rw [hy]
    exact Real.tanh_lt_one _
  have key := artanh_sub_artanh_ge (Real.exp_pos (-w)) hxy hy1
  rw [hy, hKc] at key
  rw [hy] at hgrow
  linarith

/-- Conditional on DCP25, the exact lifetime exponent `2/ξ(w)` of
Theorem III.2 is `(w - w_c)^{1/2+o(1)}` as `w ↓ w_c`, in the form
`log (2/ξ(w)) / log (w - w_c) → 1/2`. -/
theorem native_exact_exponent_vanishing_rate (dcp : DCP25CorrelationLengthLaw) :
    Tendsto (fun w => Real.log (2 * (coldCorrelationLength w)⁻¹) /
        Real.log (w - plusCriticalPenalty))
      (𝓝[>] plusCriticalPenalty) (𝓝 (1 / 2)) := by
  have dcp' : Tendsto
      (fun K => Real.log (couplingCorrelationLength K) / Real.log (plusCriticalCoupling - K))
      (𝓝[<] plusCriticalCoupling) (𝓝 (-1 / 2)) := dcp
  have hden : 0 < 1 - Real.tanh plusCriticalCoupling := by
    linarith [Real.tanh_lt_one plusCriticalCoupling]
  have window : ∀ᶠ w in 𝓝[>] plusCriticalPenalty, plusCriticalPenalty < w ∧
      w < plusCriticalPenalty + min 1 (1 - Real.tanh plusCriticalCoupling) := by
    have hmin : 0 < min 1 (1 - Real.tanh plusCriticalCoupling) := lt_min one_pos hden
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds
      (show plusCriticalPenalty < plusCriticalPenalty + min 1 (1 - Real.tanh plusCriticalCoupling) by
        linarith))] with w hw1 hw2
    exact ⟨Set.mem_Ioi.mp hw1, Set.mem_Iio.mp hw2⟩
  -- `log (w - w_c) → -∞`
  have hu : Tendsto (fun w => Real.log (w - plusCriticalPenalty)) (𝓝[>] plusCriticalPenalty)
      atBot := by
    refine tendsto_atBot.mpr fun b => ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds
      (show plusCriticalPenalty < plusCriticalPenalty + Real.exp b by
        linarith [Real.exp_pos b]))] with w hw1 hw2
    have h1 : 0 < w - plusCriticalPenalty := sub_pos.mpr (Set.mem_Ioi.mp hw1)
    have h2 : w - plusCriticalPenalty ≤ Real.exp b := by linarith [Set.mem_Iio.mp hw2]
    simpa only [Real.log_exp] using Real.log_le_log h1 h2
  have hinv : Tendsto (fun w => (Real.log (w - plusCriticalPenalty))⁻¹)
      (𝓝[>] plusCriticalPenalty) (𝓝 0) := tendsto_inv_atBot_zero.comp hu
  -- `K(w) → K_c` from below
  have h0 : Tendsto (fun w => w - plusCriticalPenalty) (𝓝[>] plusCriticalPenalty) (𝓝 0) :=
    tendsto_sub_nhds_zero_iff.mpr (tendsto_id.mono_left nhdsWithin_le_nhds)
  have hK : Tendsto (fun w => Real.artanh (Real.exp (-w))) (𝓝[>] plusCriticalPenalty)
      (𝓝[<] plusCriticalCoupling) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hb : Tendsto (fun w => (w - plusCriticalPenalty) / (1 - Real.tanh plusCriticalCoupling))
          (𝓝[>] plusCriticalPenalty) (𝓝 0) := by
        simpa using h0.div_const (1 - Real.tanh plusCriticalCoupling)
      refine tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm' ?_ hb)
      filter_upwards [self_mem_nhdsWithin] with w hw
      have cold := Set.mem_Ioi.mp hw
      rw [Real.norm_eq_abs, abs_sub_comm, abs_of_pos (coupling_gap_pos cold)]
      exact coupling_gap_upper cold
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact Set.mem_Iio.mpr (paper_ordered_coupling (Set.mem_Ioi.mp hw)).2
  -- the DCP25 ratio along `K(w)`
  have hr : Tendsto (fun w => Real.log (coldCorrelationLength w) /
      Real.log (plusCriticalCoupling - Real.artanh (Real.exp (-w))))
      (𝓝[>] plusCriticalPenalty) (𝓝 (-1 / 2)) := by
    refine Tendsto.congr' ?_ (dcp'.comp hK)
    filter_upwards [self_mem_nhdsWithin] with w hw
    show Real.log (couplingCorrelationLength (Real.artanh (Real.exp (-w)))) /
        Real.log (plusCriticalCoupling - Real.artanh (Real.exp (-w))) =
      Real.log (coldCorrelationLength w) /
        Real.log (plusCriticalCoupling - Real.artanh (Real.exp (-w)))
    rw [couplingCorrelationLength_artanh (paper_ordered_coupling (Set.mem_Ioi.mp hw)).1]
  -- `log (K_c - K(w)) - log (w - w_c)` stays bounded
  obtain ⟨M, hvu⟩ : ∃ M : ℝ, ∀ᶠ w in 𝓝[>] plusCriticalPenalty,
      |Real.log (plusCriticalCoupling - Real.artanh (Real.exp (-w))) -
        Real.log (w - plusCriticalPenalty)| ≤ M := by
    refine ⟨|plusCriticalPenalty + 1 + Real.log 2| +
      |Real.log (1 - Real.tanh plusCriticalCoupling)|, ?_⟩
    filter_upwards [window] with w hw
    obtain ⟨cold, near⟩ := hw
    have hδ : 0 < w - plusCriticalPenalty := sub_pos.mpr cold
    have hexp : Real.exp (-(plusCriticalPenalty + 1)) ≤ Real.exp (-w) :=
      Real.exp_le_exp.mpr (by linarith [min_le_left 1 (1 - Real.tanh plusCriticalCoupling)])
    have low : Real.exp (-(plusCriticalPenalty + 1)) * (w - plusCriticalPenalty) / 2 ≤
        plusCriticalCoupling - Real.artanh (Real.exp (-w)) :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hexp hδ.le) (by norm_num)).trans
        (coupling_gap_lower cold)
    have hlow := Real.log_le_log (div_pos (mul_pos (Real.exp_pos _) hδ) two_pos) low
    rw [Real.log_div (mul_pos (Real.exp_pos _) hδ).ne' two_ne_zero,
      Real.log_mul (Real.exp_pos _).ne' hδ.ne', Real.log_exp] at hlow
    have hup := Real.log_le_log (coupling_gap_pos cold) (coupling_gap_upper cold)
    rw [Real.log_div hδ.ne' hden.ne'] at hup
    rw [abs_le]
    constructor
    · linarith [le_abs_self (plusCriticalPenalty + 1 + Real.log 2),
        abs_nonneg (Real.log (1 - Real.tanh plusCriticalCoupling))]
    · linarith [neg_le_abs (Real.log (1 - Real.tanh plusCriticalCoupling)),
        abs_nonneg (plusCriticalPenalty + 1 + Real.log 2)]
  have hε : Tendsto (fun w => (Real.log (plusCriticalCoupling - Real.artanh (Real.exp (-w))) -
      Real.log (w - plusCriticalPenalty)) * (Real.log (w - plusCriticalPenalty))⁻¹)
      (𝓝[>] plusCriticalPenalty) (𝓝 0) := by
    have hb : Tendsto (fun w => M * |(Real.log (w - plusCriticalPenalty))⁻¹|)
        (𝓝[>] plusCriticalPenalty) (𝓝 0) := by
      simpa using hinv.abs.const_mul M
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [hvu] with w hw
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right hw (abs_nonneg _)
  -- nonvanishing of both logarithms near `w_c`
  have logs : ∀ᶠ w in 𝓝[>] plusCriticalPenalty,
      Real.log (w - plusCriticalPenalty) ≠ 0 ∧
        Real.log (plusCriticalCoupling - Real.artanh (Real.exp (-w))) ≠ 0 ∧
          0 < coldCorrelationLength w := by
    filter_upwards [window] with w hw
    obtain ⟨cold, near⟩ := hw
    have hδ : 0 < w - plusCriticalPenalty := sub_pos.mpr cold
    refine ⟨(Real.log_neg hδ ?_).ne, (Real.log_neg (coupling_gap_pos cold) ?_).ne,
      coldCorrelationLength_pos cold⟩
    · linarith [min_le_left 1 (1 - Real.tanh plusCriticalCoupling)]
    · refine (coupling_gap_upper cold).trans_lt ((div_lt_one hden).mpr ?_)
      linarith [min_le_right 1 (1 - Real.tanh plusCriticalCoupling)]
  have hvu1 : Tendsto (fun w => Real.log (plusCriticalCoupling - Real.artanh (Real.exp (-w))) *
      (Real.log (w - plusCriticalPenalty))⁻¹) (𝓝[>] plusCriticalPenalty) (𝓝 (1 + 0)) := by
    refine Tendsto.congr' ?_ (hε.const_add 1)
    filter_upwards [logs] with w hw
    rw [sub_mul, mul_inv_cancel₀ hw.1]
    ring
  have key : Tendsto (fun w => Real.log (2 * (coldCorrelationLength w)⁻¹) /
        Real.log (w - plusCriticalPenalty))
      (𝓝[>] plusCriticalPenalty) (𝓝 (Real.log 2 * 0 - -1 / 2 * (1 + 0))) := by
    refine Tendsto.congr' ?_ (((tendsto_const_nhds : Tendsto (fun _ : ℝ => Real.log 2)
      (𝓝[>] plusCriticalPenalty) (𝓝 (Real.log 2))).mul hinv).sub (hr.mul hvu1))
    filter_upwards [logs] with w hw
    obtain ⟨hu0, hv0, hξ⟩ := hw
    rw [Real.log_mul two_ne_zero (inv_ne_zero hξ.ne'), Real.log_inv, ← mul_assoc,
      div_mul_cancel₀ _ hv0, div_eq_mul_inv]
    ring
  convert key using 2
  norm_num

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.NativeExponentBelowMembrane

-- P1 SOURCE PaperA.NativeNearCriticalAxialUpper block
/-
module

public import PaperA.NativeFourDimensionalInverseSusceptibility
public import PaperA.NativeExponentBelowMembrane

/-! A near-critical upper bound for the axial correlation length. The
scale comes from the internally proved susceptibility and reflected-current
estimates. The cut is an arbitrary finite set inside the stated box. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.Xi
noncomputable section
open scoped Classical Topology BigOperators
open Filter PaperA.FK PaperA.Ising.FreeLatticeBox PaperA.Ising.StaticWinding
open PaperA.Ising.GaussianReflection

/-- A small exit cut in a box of radius r gives a certificate for the
same coefficient in a box whose axial contraction step is 4r+1. -/
theorem native_freeCertificate_of_small_exit_cut {K : ℝ} {r : ℕ}
    (cut : HasNativeSmallExitCut K r) :
    Nonempty (FreeCertificate (Real.tanh K) (4*r+1) (1/10)) := by
  obtain ⟨S, root, interior, exit⟩ := cut
  have fit : r ≤ 4*r+1 := by omega
  let i := centerEmbedding fit
  let T := S.map i.vertex
  have covered (f : BoxBond (4*r+1)) :
      (boxGraph (4*r+1)).src f ∈ T ∨ (boxGraph (4*r+1)).dst f ∈ T → f ∈ Set.range i.edge :=
    centerEmbedding_covers_interior fit S (fun v hv =>
      (not_mem_boxOuterBoundary_iff v).mp (Finset.disjoint_left.mp interior hv)) f
  have center_map : i.vertex (center r) = center (4*r+1) := centerVertices_center fit
  have coeff := i.sum_exitWeight_map (fun _ => Real.tanh K) S (center r) covered
  rw [center_map] at coeff
  refine ⟨⟨T, Finset.mem_map.mpr ⟨center r, root, center_map⟩, ?_, ?_⟩⟩
  · intro v hv
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hv
    change radialDistance (4*r+1) (centerVertices fit u) < 4*r+1
    rw [centerVertices_radialDistance]
    have := radialDistance_le_four_mul r u
    omega
  · change (∑ e, exitWeight (boxGraph (4*r+1)) (fun _ => Real.tanh K)
      (S.map i.vertex) (center (4*r+1)) e) ≤ 1/10
    rwa [coeff]

private theorem isingDecay_le_nativeAxialMass {x α : ℝ} {R : ℕ}
    (hx : 0 < x) (hx₁ : x ≤ 1) (hα : 0 < α) (hα₁ : α < 1) (hR : 0 < R)
    (C : FreeCertificate x R α) :
    GibbsRegional.isingDecay α R ≤ nativeAxialMass hx hx₁ := by
  let D := nativeFreeAxialData hx hx₁
  let m := GibbsRegional.isingDecay α R
  have mass := axial_cost_per_step_tendsto_mass D
  have err := tendsto_const_div_atTop_nhds_zero_nat (Real.log α)
  have lower : Tendsto (fun n : ℕ => m + Real.log α / n) atTop (𝓝 m) := by
    simpa only [add_zero] using tendsto_const_nhds.add err
  change Tendsto (fun n : ℕ => -Real.log (D.g n) / (n : ℝ)) atTop
    (𝓝 (nativeAxialMass hx hx₁)) at mass
  apply le_of_tendsto_of_tendsto lower mass
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have nPos : 0 < (n : ℝ) := by exact_mod_cast hn
  have estimate : D.g n ≤ α⁻¹ * Real.exp (-(m * (n : ℝ))) :=
    freeLimit_axis_le_exp_of_free_certificate C hx.le hx₁ hR hα hα₁ n 0
  have logEstimate := Real.log_le_log (D.g_pos n) estimate
  rw [Real.log_mul (inv_ne_zero hα.ne') (Real.exp_ne_zero _), Real.log_inv, Real.log_exp] at logEstimate
  rw [← mul_div_cancel_right₀ m nPos.ne', ← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [logEstimate]) nPos.le

/-- A quantitative lower bound on the axial mass from a finite exit cut. -/
theorem native_axialMass_ge_of_small_exit_cut {K : ℝ} (hK : 0 < K) {r : ℕ}
    (cut : HasNativeSmallExitCut K r) :
    Real.log 10 / (4*(r : ℝ)+1) ≤
      nativeAxialMass (native_xi_positive_tanh hK) (Real.tanh_lt_one K).le := by
  obtain ⟨C⟩ := native_freeCertificate_of_small_exit_cut cut
  have rate := isingDecay_le_nativeAxialMass (native_xi_positive_tanh hK)
    (Real.tanh_lt_one K).le (by norm_num) (by norm_num) (by omega) C
  simpa only [GibbsRegional.isingDecay, one_div, Real.log_inv, neg_neg, Nat.cast_add,
    Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using rate

/-- The native near-critical finite cut with its logarithmic scale,
using the inverse susceptibility and reflected-current summation theorems. -/
theorem native_nearCriticalSharpCut : NativeNearCriticalSharpCut :=
  nativeNearCriticalSharpCut_of_susceptibility
    (native_freeCubeSusceptibility_le_log_over_deficit nativeInverseSusceptibilityLower)
    nativeNoCutSusceptibilityLower_of_reflectionAverage

private theorem nativeAxialMass_congr {x y : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1)
    (hy : 0 < y) (hy₁ : y ≤ 1) (same : x = y) :
    nativeAxialMass hx hx₁ = nativeAxialMass hy hy₁ := by
  subst y
  rfl

private theorem coldCorrelationLength_eq_inv_mass {w : ℝ} (cold : plusCriticalPenalty < w) :
    coldCorrelationLength w =
      (nativeAxialMass (Real.exp_pos (-w))
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (paper_ordered_coupling cold).1.le)))⁻¹ := by
  have identity := (native_static_winding_rate_ordered (paper_ordered_coupling cold).1
    (paper_ordered_coupling cold).2).2.2.1
  have invIdentity := congrArg (fun y : ℝ => y⁻¹) identity
  unfold coldCorrelationLength
  rw [dite_eq_left cold]
  simpa only [inv_inv] using invIdentity.symm

/-- Identify the length in the P1 exponent statement with the reciprocal
of the same canonical Ising axial mass at activity tanh(K). -/
theorem couplingCorrelationLength_eq_inv_nativeAxialMass {K : ℝ}
    (hK : 0 < K) (cold : K < plusCriticalCoupling) :
    couplingCorrelationLength K =
      (nativeAxialMass (native_xi_positive_tanh hK) (Real.tanh_lt_one K).le)⁻¹ := by
  let w := -Real.log (Real.tanh K)
  have tanhOrder : Real.tanh K < Real.tanh plusCriticalCoupling := by
    apply (Real.artanh_lt_artanh_iff
      (show Real.tanh K ∈ Set.Ioo (-1 : ℝ) 1 from ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩)
      (show Real.tanh plusCriticalCoupling ∈ Set.Ioo (-1 : ℝ) 1 from
        ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩)).mp
    simpa only [Real.artanh_tanh] using cold
  have coldW : plusCriticalPenalty < w :=
    neg_lt_neg (Real.log_lt_log (native_xi_positive_tanh hK) tanhOrder)
  have h₁ : Real.exp (-w) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (paper_ordered_coupling coldW).1.le)
  have eq : Real.exp (-w) = Real.tanh K := by
    dsimp [w]
    rw [neg_neg, Real.exp_log (native_xi_positive_tanh hK)]
  have massEq := nativeAxialMass_congr (Real.exp_pos (-w)) h₁
    (native_xi_positive_tanh hK) (Real.tanh_lt_one K).le eq
  change coldCorrelationLength w = _
  exact (coldCorrelationLength_eq_inv_mass coldW).trans (congrArg (fun x : ℝ => x⁻¹) massEq)

/-- The upper side of the four-dimensional axial length exponent,
with an explicit logarithmic loss. -/
theorem native_nearCritical_axialCorrelationLength_upper :
    ∃ C > (0 : ℝ), ∃ K₁ ∈ Set.Ioo 0 plusCriticalCoupling,
      ∀ K ∈ Set.Ioo K₁ plusCriticalCoupling,
        couplingCorrelationLength K ≤
          C * (|Real.log (plusCriticalCoupling-K)| / Real.sqrt (plusCriticalCoupling-K)) := by
  obtain ⟨A, Apos, K₀, hK₀, smallCut⟩ := native_nearCriticalSharpCut
  have log10pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  let K₁ := max K₀ (plusCriticalCoupling - Real.exp (-1))
  refine ⟨(4*A+13)/Real.log 10, by positivity, K₁,
    ⟨hK₀.1.trans_le (le_max_left _ _),
      max_lt hK₀.2 (by linarith only [Real.exp_pos (-1)])⟩, ?_⟩
  intro K hK
  have hK₀' : K ∈ Set.Ioo K₀ plusCriticalCoupling := ⟨(le_max_left _ _).trans_lt hK.1, hK.2⟩
  have Kpos := hK₀.1.trans hK₀'.1
  let δ := plusCriticalCoupling-K
  have δpos : 0 < δ := sub_pos.mpr hK.2
  have δnear : δ < Real.exp (-1) := by
    have h := (le_max_right K₀ _).trans_lt hK.1
    dsimp only [δ]
    linarith only [h]
  have log₁ : 1 ≤ |Real.log δ| := by
    have h := (Real.log_lt_iff_lt_exp δpos).mpr δnear
    linarith only [h, neg_abs_le (Real.log δ)]
  have δone : δ ≤ 1 := δnear.le.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have rootPos := Real.sqrt_pos.mpr δpos
  let q := |Real.log δ| / Real.sqrt δ
  have qOne : 1 ≤ q := (le_div_iff₀ rootPos).mpr (by
    rw [one_mul]
    exact (by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt δone :
      Real.sqrt δ ≤ 1).trans log₁)
  let r := ⌈A*q⌉₊ + 2
  have ceilLower : A*q ≤ (⌈A*q⌉₊ : ℝ) := Nat.le_ceil _
  have ceilUpper : (⌈A*q⌉₊ : ℝ) < A*q + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg Apos.le (zero_le_one.trans qOne))
  have rFormula : (r : ℝ) = (⌈A*q⌉₊ : ℝ) + 2 := by simp [r]
  have large : A/Real.sqrt δ*|Real.log δ| ≤ (r : ℝ) := by
    rw [show A/Real.sqrt δ*|Real.log δ| = A*q by dsimp [q]; ring, rFormula]
    linarith only [ceilLower]
  have cut := smallCut K hK₀' r (by dsimp [r]; omega) large
  let m := nativeAxialMass (native_xi_positive_tanh Kpos) (Real.tanh_lt_one K).le
  have denPos : 0 < 4*(r : ℝ)+1 := by positivity
  have massBound : Real.log 10/(4*(r : ℝ)+1) ≤ m := native_axialMass_ge_of_small_exit_cut Kpos cut
  have invBound := inv_anti₀ (div_pos log10pos denPos) massBound
  rw [inv_div] at invBound
  have rBound : 4*(r : ℝ)+1 ≤ (4*A+13)*q := by
    rw [rFormula]
    nlinarith only [ceilUpper, qOne]
  rw [couplingCorrelationLength_eq_inv_nativeAxialMass Kpos hK.2]
  calc
    m⁻¹ ≤ (4*(r : ℝ)+1)/Real.log 10 := invBound
    _ ≤ ((4*A+13)*q)/Real.log 10 := div_le_div_of_nonneg_right rBound log10pos.le
    _ = _ := by change _ = (4*A+13)/Real.log 10*q; ring

end
end PaperA.Ising.Xi
-/
-- P1 END PaperA.NativeNearCriticalAxialUpper

-- P1 SOURCE PaperA.NativeNearCriticalSusceptibilityLower block
/-
module

public import PaperA.NativeFourDimensionalInverseSusceptibility

/-! The upper differential bound for the native periodic susceptibility
and its integrated form near the critical coupling. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.GaussianReflection
noncomputable section
open scoped Classical BigOperators ENNReal NNReal
open Filter PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising.Torus
open PaperA.Ising.Xi PaperA.Relay.Current

private theorem separatedCurrentProbability_le_twoPoint_product {V E : Type*}
    [Fintype V] [Fintype E] (G : Graph V E) (K : E → ℝ≥0) (o u x v : V) :
    separatedCurrentProbability G K o u x v ≤
      isingCorrelation G (fun e => K e) o u * isingCorrelation G (fun e => K e) x v := by
  let Z := (currentPartition G Finset.univ K 0).toReal
  have Zpos : 0 < Z := ENNReal.toReal_pos (currentPartition_zero_ne_zero G Finset.univ K)
    (currentPartition_ne_top G Finset.univ K 0)
  let P (a b : V) := currentPartition G Finset.univ K (twoSource a b)
  have part (a b : V) : (P a b).toReal = Z * isingCorrelation G (fun e => K e) a b := by
    have ratio := congrArg ENNReal.toReal
      (currentPartition_ratio_eq_restricted_correlation G Finset.univ K a b)
    change (P a b / currentPartition G Finset.univ K 0).toReal =
      (fullCurrentCorrelation G K a b).toReal at ratio
    unfold fullCurrentCorrelation at ratio
    have nonneg (e : E) : 0 ≤ Real.tanh (K e) :=
      (maskedTanh_nonneg Finset.univ K e).trans_eq (ite_eq_left (Finset.mem_univ e))
    rw [ENNReal.toReal_div, sourceCorrelationOn_univ,
      ENNReal.toReal_ofReal (sourceCorrelation_nonneg G _ nonneg a b),
      ← isingCorrelation_eq_source G (fun e => K e) (fun e => (K e).property)] at ratio
    exact ((div_eq_iff Zpos.ne').mp ratio).trans (mul_comm _ _)
  have bound : separatedCurrentMass G K o u x v ≤ P o u * P x v := by
    calc
      _ ≤ totalCurrentEventMass G Finset.univ Finset.univ K (twoSource o u) (twoSource x v)
          (fun _ => True) := by
        unfold separatedCurrentMass totalCurrentEventMass
        apply tsum_le_tsum
        intro q
        by_cases h : x ∈ totalCurrentRootCluster G q o <;> simp [h]
      _ = _ := totalCurrentEventMass_true ..
  have realBound := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (currentPartition_ne_top _ _ _ _) (currentPartition_ne_top _ _ _ _))
    bound
  rw [ENNReal.toReal_mul, part, part] at realBound
  unfold separatedCurrentProbability
  apply (div_le_iff₀ (sq_pos_of_pos Zpos)).mpr
  convert realBound using 1
  ring

/-- Sum the current-product upper bound over the eight oriented
nearest-neighbour bonds per vertex. -/
theorem native_torusSusceptibility_deriv_le {L : ℕ} [NeZero L] (hL : 5 ≤ L) (K : ℝ≥0) :
    deriv (torusSusceptibility L) (K : ℝ) ≤ 8*(torusSusceptibility L (K : ℝ))^2 := by
  let g := isingCorrelation (graph L) (fun _ => (K : ℝ))
  let χ := torusSusceptibility L (K : ℝ)
  let I := currentFirstExitIndex (graph L) ∅
  have row (u : Vertex L) : (∑ v, g u v) = χ := sum_torusCorrelation_row hL K u id
  rw [deriv_torusSusceptibility_eq_oriented_separated hL K]
  calc
    _ ≤ ∑ x : Vertex L, ∑ e ∈ I, g 0 e.2.1 * g e.2.2 x :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun e _ => by
        simpa only [g, isingCorrelation_swap (fun _ => (K : ℝ)) x e.2.2] using
          separatedCurrentProbability_le_twoPoint_product (graph L) (fun _ => K) 0 e.2.1 x e.2.2
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, row]
      rw [← Finset.sum_mul, sum_torus_orientedBond_first hL (fun v => g 0 v), row 0]
      simp only [nsmul_eq_mul, Nat.cast_ofNat]
      change 8*χ*χ = 8*χ^2
      ring

/-- On large even tori, the inverse susceptibility is at most
8(Kc-K) up to an arbitrarily small additive error. -/
theorem native_eventually_torus_inverseSusceptibility_le_deficit {K ε : ℝ} (hK : 0 < K)
    (cold : K < plusCriticalCoupling) (εpos : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero (2*N)], 5 ≤ 2*N →
      (torusSusceptibility (2*N) K)⁻¹ ≤ 8*(plusCriticalCoupling-K)+ε := by
  obtain ⟨K₀, hK₀, large⟩ := native_eventually_torusSusceptibility_ge_nearCritical ε⁻¹
  let J := max K K₀
  have KJ : K ≤ J := le_max_left _ _
  have Jcold : J < plusCriticalCoupling := max_lt cold hK₀.2
  filter_upwards [large] with N hN
  intro _ size
  let χ := torusSusceptibility (2*N)
  let f (t : ℝ) := (χ t)⁻¹
  have pos (t : ℝ) (ht : t ∈ Set.Icc K J) : 0 < χ t :=
    zero_lt_one.trans_le (one_le_torusSusceptibility (hK.le.trans ht.1))
  have diff (t : ℝ) (ht : t ∈ Set.Icc K J) :
      HasDerivAt f (-(deriv χ t)/(χ t)^2) t := by
    exact (differentiable_torusSusceptibility (2*N) t).hasDerivAt.fun_inv (pos t ht).ne'
  have rate (t : ℝ) (ht : t ∈ interior (Set.Icc K J)) : -8 ≤ deriv f t := by
    have ht' := interior_subset ht
    rw [(diff t ht').deriv]
    apply (le_div_iff₀ (sq_pos_of_pos (pos t ht'))).mpr
    have b := native_torusSusceptibility_deriv_le size (⟨t,hK.le.trans ht'.1⟩ : ℝ≥0)
    change deriv χ t ≤ 8*(χ t)^2 at b
    linarith only [b]
  have gap := (convex_Icc K J).mul_sub_le_image_sub_of_le_deriv
    (fun t ht => (diff t ht).continuousAt.continuousWithinAt)
    (fun t ht => (diff t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    rate K (Set.left_mem_Icc.mpr KJ) J (Set.right_mem_Icc.mpr KJ) KJ
  have invJ : f J ≤ ε := by
    have inv := inv_anti₀ (inv_pos.mpr εpos) (hN size J (le_max_right _ _))
    simpa only [inv_inv] using inv
  change f K ≤ _
  linarith only [gap, invJ, Jcold]

end
end PaperA.Ising.GaussianReflection
-/
-- P1 END PaperA.NativeNearCriticalSusceptibilityLower

-- P1 SOURCE PaperA.NativeNearCriticalAxialLower block
/-
module

public import PaperA.NativeNearCriticalAxialUpper
public import PaperA.NativeNearCriticalSusceptibilityLower
public import PaperA.IsingTorusInfraredBallEstimates

/-! Sum the first-exit inequality over the sites outside a half-cut.
The part inside the cut is bounded by the infrared row estimate on the
same periodic lattice as the lower susceptibility bound. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.Xi
noncomputable section
open scoped Classical BigOperators NNReal Topology
open Filter PaperA.Cubical PaperA.FK PaperA.FK.Torus
open PaperA.Ising.FreeLatticeBox PaperA.Ising.GaussianReflection PaperA.Ising.Torus
open PaperA.Ising.StaticWinding

/-- A half-cut controls the full periodic susceptibility by twice the
row sum in the ball containing the cut. -/
theorem native_torusSusceptibility_le_ball_of_half_cut {L R : ℕ} [NeZero L]
    {K α : ℝ} (Kpos : 0 < K) (hL : 5 ≤ L) (room : 4*R+4 ≤ L)
    (C : FreeCertificate (Real.tanh K) R α) (half : α ≤ 1/2) :
    torusSusceptibility L K ≤
      2 * ∑ v ∈ supBall (0 : Vertex L) (2*R), torusSpatialCorrelation K v := by
  obtain ⟨N, root, near, crossing⟩ := C.torus_data hL room
  let S := N (0 : Vertex L)
  let O := (Finset.univ : Finset (Vertex L)) \ S
  let x : Bond L → ℝ := fun _ => Real.tanh K
  let g := sourceCorrelation (graph L) x
  let W := exitWeight (graph L) x S (0 : Vertex L)
  let χ := torusSusceptibility L K
  have x0 (e : Bond L) : 0 ≤ x e := (native_xi_positive_tanh Kpos).le
  have nonneg (u v : Vertex L) : 0 ≤ g u v := sourceCorrelation_nonneg _ _ x0 _ _
  have correlation (u v : Vertex L) :
      g u v = isingCorrelation (graph L) (fun _ => K) u v :=
    (isingCorrelation_eq_source _ _ (fun _ => Kpos.le) _ _).symm
  let k : ℝ≥0 := ⟨K, Kpos.le⟩
  have row (u : Vertex L) : (∑ v, g u v) = χ := by
    simp_rw [correlation]
    exact sum_torusCorrelation_row hL k u id
  have χ0 : 0 ≤ χ := zero_le_one.trans (one_le_torusSusceptibility Kpos.le)
  have W0 (j : Bond L × Vertex L × Vertex L) : 0 ≤ W j := by
    unfold W exitWeight
    split
    · exact mul_nonneg (x0 j.1) (sourceCorrelationOn_nonneg _ _ x0 _ _ _)
    · exact le_rfl
  have step (v : Vertex L) (hv : v ∈ O) :
      g 0 v ≤ ∑ j : Bond L × Vertex L × Vertex L, W j * g j.2.2 v := by
    have h := sourceCorrelation_le_first_exit (graph L) x x0 S (root 0)
      (Finset.mem_sdiff.mp hv).2
    simpa only [g, W, exitWeight, ite_mul, zero_mul] using h
  have Wsum : (∑ j, W j) ≤ (1 : ℝ)/2 := (crossing 0).trans half
  have outside : (∑ v ∈ O, g 0 v) ≤ (1/2)*χ := by
    calc
      _ ≤ ∑ v ∈ O, ∑ j, W j * g j.2.2 v := Finset.sum_le_sum step
      _ = ∑ j, W j * ∑ v ∈ O, g j.2.2 v := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]
      _ ≤ ∑ j, W j * χ := by
        apply Finset.sum_le_sum
        intro j _
        rw [← row j.2.2]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ O) (fun v _ _ => nonneg j.2.2 v)) (W0 j)
      _ = (∑ j, W j) * χ := (Finset.sum_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right Wsum χ0
  have insideBall : S ⊆ supBall (0 : Vertex L) (2*R) := by
    intro v hv
    have dist := near 0 v hv
    apply mem_supBall.mpr
    intro d
    have coord := coordDistance_le_distance (0 : Vertex L) v d
    omega
  have inside : (∑ v ∈ S, g 0 v) ≤ ∑ v ∈ supBall (0 : Vertex L) (2*R),
      torusSpatialCorrelation K v := by
    simp_rw [correlation]
    exact Finset.sum_le_sum_of_subset_of_nonneg insideBall
      (fun v _ _ => torusSpatialCorrelation_nonneg Kpos.le v)
  have split : (∑ v ∈ O, g 0 v) + (∑ v ∈ S, g 0 v) = χ :=
    (Finset.sum_sdiff (Finset.subset_univ S)).trans (row 0)
  change χ ≤ _
  linarith only [outside, inside, split]

private theorem coupling_length_eq_canonical {K : ℝ}
    (Kpos : 0 < K) (cold : K < plusCriticalCoupling)
    (decay : FreeLimitSubcriticalDecay (Real.tanh K)) :
    couplingCorrelationLength K =
      (canonicalFreeIsingLimit (native_xi_positive_tanh Kpos) (Real.tanh_lt_one K).le
        decay).correlationLength := by
  rw [couplingCorrelationLength_eq_inv_nativeAxialMass Kpos cold,
    nativeAxialMass_eq_free_inverse_length _ _ decay, inv_inv]

/-- The infrared estimate and the inverse susceptibility lower bound
force a lower bound on the length scale of the first half-cut. -/
theorem native_nearCritical_deficit_mul_axial_scale_sq_ge :
    ∃ a > (0 : ℝ), ∀ K ∈ Set.Ioo (plusCriticalCoupling/2) plusCriticalCoupling,
      a ≤ (plusCriticalCoupling-K) * (scale (couplingCorrelationLength K))^2 := by
  let B := infraredFirstRowConstant criticalRowInfraredAmplitude
  have Bpos : 0 < B := by
    have := criticalRowInfraredAmplitude_pos
    unfold B infraredFirstRowConstant
    positivity
  refine ⟨1/(9*(2*B*136^2)), by positivity, ?_⟩
  intro K hK
  have Kpos : 0 < K := by linarith only [plusCriticalCoupling_pos, hK.1]
  let δ := plusCriticalCoupling-K
  have δpos : 0 < δ := sub_pos.mpr hK.2
  have xPos := native_xi_positive_tanh Kpos
  have xOne := (Real.tanh_lt_one K).le
  have decay := freeLimitSubcriticalDecay_of_lt_plusCriticalCoupling Kpos hK.2
  obtain ⟨cut⟩ := canonical_cube_first_crossing xPos le_rfl xOne decay
  let R := radiusParameter cut.radius
  have Rpos : 0 < R := by unfold R radiusParameter; omega
  have radius : (R : ℝ) ≤ 136 * scale (couplingCorrelationLength K) := by
    rw [coupling_length_eq_canonical Kpos hK.2 decay]
    exact cut.R_bound
  let ε : ℝ := 1/((2*R+1 : ℕ) : ℝ)^2
  have εpos : 0 < ε := by unfold ε; positivity
  obtain ⟨N₀, infraredReady⟩ := eventually_atTop.mp
    (native_subcritical_normalized_zeroMode_eventually Kpos hK.2 εpos)
  obtain ⟨N₁, susceptibilityReady⟩ := eventually_atTop.mp
    (native_eventually_torus_inverseSusceptibility_le_deficit Kpos hK.2 δpos)
  let m := N₀+N₁+1
  let N := 4*(2*R+1)*m
  have mpos : 0 < m := by unfold m; omega
  have m_le_N : m ≤ N := Nat.le_mul_of_pos_left _ (by positivity)
  have base : 4*(2*R+1) ≤ N := Nat.le_mul_of_pos_right _ mpos
  have hL : 5 ≤ 2*N := by omega
  have room : 4*R+4 ≤ 2*N := by omega
  let : NeZero (2*N) := ⟨by omega⟩
  have ready0 : N₀ ≤ N := (by dsimp [m]; omega : N₀ ≤ m).trans m_le_N
  have ready1 : N₁ ≤ N := (by dsimp [m]; omega : N₁ ≤ m).trans m_le_N
  have zeroCap : torusFrequencyCorrelation K (0 : Vertex (2*N)) /
      (Fintype.card (Vertex (2*N)) : ℝ) ≤ ε := by
    simpa only [torusFrequencyCorrelation, torusFrequencyCharacter_zero] using
      (infraredReady N ready0 hL).2
  have amp : (16*K)⁻¹ ≤ criticalRowInfraredAmplitude := by
    unfold criticalRowInfraredAmplitude
    apply (inv_le_inv₀ (show 0 < 16*K by positivity) plusCriticalCoupling_pos).mpr
    linarith only [hK.1, plusCriticalCoupling_pos]
  have ir := (native_auxiliary_torus_rows Rpos mpos Kpos amp zeroCap).1
  have susceptibilityUpper : torusSusceptibility (2*N) K ≤ 2*B*(R : ℝ)^2 := by
    have cutUpper := native_torusSusceptibility_le_ball_of_half_cut Kpos hL room
      (cubeFreeCertificate (Real.tanh K) cut.radius) cut.alpha_high
    calc
      _ ≤ 2 * ∑ v ∈ supBall (0 : Vertex (2*N)) (2*R), torusSpatialCorrelation K v := cutUpper
      _ ≤ 2 * (B*(R : ℝ)^2) := mul_le_mul_of_nonneg_left ir (by norm_num)
      _ = _ := by ring
  let χ := torusSusceptibility (2*N) K
  have χpos : 0 < χ := zero_lt_one.trans_le (one_le_torusSusceptibility Kpos.le)
  have inverseBound : χ⁻¹ ≤ 9*δ := by
    have h : χ⁻¹ ≤ 8*δ+δ := susceptibilityReady N ready1 hL
    linarith only [h]
  have product : 1 ≤ 9*δ*χ := by
    exact (div_le_iff₀ χpos).mp (by rwa [one_div])
  have bound : χ ≤ (2*B*136^2) * (scale (couplingCorrelationLength K))^2 := by
    calc
      _ ≤ 2*B*(R : ℝ)^2 := susceptibilityUpper
      _ ≤ 2*B*(136*scale (couplingCorrelationLength K))^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg R) radius 2) (by positivity)
      _ = _ := by ring
  have final := product.trans (mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ 9*δ))
  change 1/(9*(2*B*136^2)) ≤ δ*(scale (couplingCorrelationLength K))^2
  apply (div_le_iff₀ (by positivity)).mpr
  convert final using 1
  ring

end
end PaperA.Ising.Xi
-/
-- P1 END PaperA.NativeNearCriticalAxialLower

-- P1 SOURCE PaperA.NativeNearCriticalAxialExponent block
/-
module

public import PaperA.NativeNearCriticalAxialLower

/-! The two quantitative axial bounds imply the logarithmic exponent
in the manuscript. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.Xi
noncomputable section
open scoped Topology
open Filter PaperA.Ising.StaticWinding

private theorem axial_log_error_le {a C ξ δ : ℝ} (apos : 0 < a) (Cpos : 0 < C)
    (ξone : 1 ≤ ξ) (δpos : 0 < δ) (logLarge : 1 ≤ -Real.log δ)
    (lower : a ≤ δ*(scale ξ)^2)
    (upper : ξ ≤ C*(|Real.log δ| / Real.sqrt δ)) :
    |Real.log ξ + Real.log δ/2| ≤
      (|Real.log C| + |Real.log a/2 - Real.log 2 - Real.log (Real.log (2+C)+3/2)|) +
        Real.log (-Real.log δ) := by
  let t := -Real.log δ
  have tpos : 0 < t := zero_lt_one.trans_le logLarge
  have ξpos : 0 < ξ := zero_lt_one.trans_le ξone
  have rootPos := Real.sqrt_pos.mpr δpos
  have absLog : |Real.log δ| = t := abs_of_neg (neg_pos.mp tpos)
  have expRoot : Real.exp (t/2) = (Real.sqrt δ)⁻¹ := by
    rw [← Real.exp_log (inv_pos.mpr rootPos), Real.log_inv, Real.log_sqrt δpos.le]
    congr 1
    dsimp [t]
    ring
  have ξUpper : ξ ≤ C*(t*Real.exp (t/2)) := by
    rw [expRoot]
    simpa only [absLog, div_eq_mul_inv] using upper
  have atLeastOne : 1 ≤ t*Real.exp (t/2) := logLarge.trans (by
    have expOne := Real.one_le_exp_iff.mpr (show 0 ≤ t/2 by positivity)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left expOne tpos.le)
  have expanded : 2+ξ ≤ (2+C)*(t*Real.exp (t/2)) := by
    nlinarith only [ξUpper, mul_le_mul_of_nonneg_left atLeastOne (by norm_num : (0 : ℝ) ≤ 2)]
  let B := Real.log (2+C)+3/2
  have baseLog := Real.log_nonneg (show 1 ≤ 2+C by linarith only [Cpos])
  have Bpos : 0 < B := by dsimp [B]; linarith only [baseLog]
  have log2ξpos : 0 < Real.log (2+ξ) := Real.log_pos (by linarith only [ξone])
  have logUpper := Real.log_le_log (show 0 < 2+ξ by positivity) expanded
  rw [Real.log_mul (by positivity : 2+C ≠ 0) (by positivity : t*Real.exp (t/2) ≠ 0),
    Real.log_mul tpos.ne' (Real.exp_ne_zero _), Real.log_exp] at logUpper
  have log2ξBound : Real.log (2+ξ) ≤ B*t := by
    have b := mul_le_mul_of_nonneg_left logLarge baseLog
    dsimp only [B]
    nlinarith only [logUpper, Real.log_le_self tpos.le, b]
  have logLog := Real.log_le_log log2ξpos log2ξBound
  rw [Real.log_mul Bpos.ne' tpos.ne'] at logLog
  have log1ξ := Real.log_le_log (show 0 < 1+ξ by positivity)
    (show 1+ξ ≤ 2*ξ by linarith only [ξone])
  rw [Real.log_mul two_ne_zero ξpos.ne'] at log1ξ
  have scalePos : 0 < scale ξ := mul_pos (by positivity) log2ξpos
  have hLower := Real.log_le_log apos lower
  rw [Real.log_mul δpos.ne' (pow_pos scalePos 2).ne', Real.log_pow, scale,
    Real.log_mul (by positivity : 1+ξ ≠ 0) log2ξpos.ne'] at hLower
  norm_num only [Nat.cast_ofNat] at hLower
  have hUpper := Real.log_le_log ξpos ξUpper
  rw [Real.log_mul Cpos.ne' (by positivity : t*Real.exp (t/2) ≠ 0),
    Real.log_mul tpos.ne' (Real.exp_ne_zero _), Real.log_exp] at hUpper
  change |Real.log ξ + Real.log δ/2| ≤
    |Real.log C| + |Real.log a/2 - Real.log 2 - Real.log B| + Real.log t
  apply abs_le.mpr
  constructor
  · linarith only [hLower, log1ξ, logLog, abs_nonneg (Real.log C),
      neg_abs_le (Real.log a/2 - Real.log 2 - Real.log B)]
  · dsimp only [t] at hUpper ⊢
    linarith only [hUpper, le_abs_self (Real.log C),
      abs_nonneg (Real.log a/2 - Real.log 2 - Real.log B)]

/-- The native axial correlation length satisfies the exponent used in
P1, with no external correlation-length input. -/
theorem native_DCP25CorrelationLengthLaw : DCP25CorrelationLengthLaw := by
  obtain ⟨C, Cpos, K₁, K₁range, upper⟩ := native_nearCritical_axialCorrelationLength_upper
  obtain ⟨a, apos, lower⟩ := native_nearCritical_deficit_mul_axial_scale_sq_ge
  let δ (K : ℝ) := plusCriticalCoupling-K
  let t (K : ℝ) := -Real.log (δ K)
  let ξ := couplingCorrelationLength
  let M := |Real.log C| + |Real.log a/2 - Real.log 2 - Real.log (Real.log (2+C)+3/2)|
  have near (b : ℝ) (hb : b < plusCriticalCoupling) :
      ∀ᶠ K : ℝ in 𝓝[<] plusCriticalCoupling, K ∈ Set.Ioo b plusCriticalCoupling := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hb), self_mem_nhdsWithin] with K left right
    exact ⟨left, right⟩
  have tTop : Tendsto t (𝓝[<] plusCriticalCoupling) atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [near (plusCriticalCoupling-Real.exp (-b))
      (by linarith only [Real.exp_pos (-b)])] with K hK
    have bound : δ K ≤ Real.exp (-b) := by dsimp [δ]; linarith only [hK.1]
    have lg := Real.log_le_log (sub_pos.mpr hK.2) bound
    rw [Real.log_exp] at lg
    dsimp [t]
    linarith only [lg]
  have ξone : ∀ᶠ K in 𝓝[<] plusCriticalCoupling, 1 ≤ ξ K := by
    let b := (2*Real.log 3)^2
    have lb : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have bpos : 0 < b := by unfold b; positivity
    filter_upwards [near (plusCriticalCoupling/2) (by linarith only [plusCriticalCoupling_pos]),
      near (plusCriticalCoupling-a/b) (by linarith only [div_pos apos bpos])] with K hK small
    have Kpos : 0 < K := by linarith only [hK.1, plusCriticalCoupling_pos]
    have dp : 0 < δ K := sub_pos.mpr hK.2
    have ξpos : 0 < ξ K := by
      change 0 < couplingCorrelationLength K
      rw [couplingCorrelationLength_eq_inv_nativeAxialMass Kpos hK.2,
        nativeAxialMass_eq_free_inverse_length _ _
          (freeLimitSubcriticalDecay_of_lt_plusCriticalCoupling Kpos hK.2), inv_inv]
      exact (canonicalFreeIsingLimit _ _ _).correlationLength_pos
    by_contra! h
    have ell := Real.log_le_log (show 0 < 2+ξ K by positivity) (show 2+ξ K ≤ 3 by linarith only [h])
    have ell0 := Real.log_nonneg (show 1 ≤ 2+ξ K by linarith only [ξpos])
    have scl : scale (ξ K) ≤ 2*Real.log 3 :=
      mul_le_mul (by linarith only [h]) ell ell0 (by norm_num)
    have scl0 : 0 ≤ scale (ξ K) := mul_nonneg (by positivity) ell0
    have p := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ scl0 scl 2) dp.le
    have larg : a ≤ δ K*b := (lower K hK).trans p
    have r : δ K < a/b := by dsimp [δ]; linarith only [small.1]
    exact (not_lt_of_ge larg) ((lt_div_iff₀ bpos).mp r)
  have logRatio : Tendsto (fun u : ℝ => Real.log u/u) atTop (𝓝 0) :=
    (Asymptotics.isLittleO_iff_tendsto (f := Real.log) (g := id)
      (fun u hu => by change u = 0 at hu; simp only [hu, Real.log_zero])).mp
      Real.isLittleO_log_id_atTop
  have vanishes : Tendsto (fun K => (M+Real.log (t K))/(t K))
      (𝓝[<] plusCriticalCoupling) (𝓝 0) := by
    simpa only [div_eq_mul_inv, add_mul, Function.comp_apply, mul_zero, add_zero] using
      ((tendsto_inv_atTop_zero.comp tTop).const_mul M).add (logRatio.comp tTop)
  unfold DCP25CorrelationLengthLaw
  apply tendsto_sub_nhds_zero_iff.mp
  apply squeeze_zero_norm' _ vanishes
  filter_upwards [near K₁ K₁range.2,
    near (plusCriticalCoupling/2) (by linarith only [plusCriticalCoupling_pos]),
    tTop.eventually_ge_atTop (1 : ℝ), ξone] with K upRange lowRange tOne one
  have tpos : 0 < t K := zero_lt_one.trans_le tOne
  have logNeg : Real.log (δ K) < 0 := neg_pos.mp tpos
  have bound := axial_log_error_le apos Cpos one (sub_pos.mpr upRange.2) tOne
    (lower K lowRange) (upper K upRange)
  have form : Real.log (ξ K)/Real.log (δ K) - (-1/2) =
      -(Real.log (ξ K)+Real.log (δ K)/2)/(t K) := by
    dsimp only [t]
    field_simp [logNeg.ne]
    ring
  change ‖Real.log (ξ K)/Real.log (δ K) - (-1/2)‖ ≤ _
  rw [Real.norm_eq_abs, form, abs_div, abs_neg, abs_of_pos tpos]
  exact div_le_div_of_nonneg_right bound tpos.le

/-- The lifetime exponent in the penalty variable, now with its
correlation-length input discharged. -/
theorem native_exact_exponent_vanishing_rate_unconditional :
    Tendsto (fun w => Real.log (2 * (coldCorrelationLength w)⁻¹) /
        Real.log (w - plusCriticalPenalty))
      (𝓝[>] plusCriticalPenalty) (𝓝 (1/2)) :=
  native_exact_exponent_vanishing_rate native_DCP25CorrelationLengthLaw

end
end PaperA.Ising.Xi
-/
-- P1 END PaperA.NativeNearCriticalAxialExponent
