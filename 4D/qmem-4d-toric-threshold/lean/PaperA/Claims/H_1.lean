module

public import PaperA.NativeColdExactLifetime
public import PaperA.NativeWarmSourcePosterior
public import PaperA.NativeWarmSourceReadout
public import PaperA.NativeParityGuess
public import PaperA.NativeParityResponse
public import PaperA.FiniteBlockRedraw
public import PaperA.SignedParityRedraw
public import PaperA.ParityRedrawLifetime
public import PaperA.NativeParityBlockLoss

/-!
# H.1 · Fixed and optimal readout from the initialized source

Paper label: source:thm:bridge.

Checked Lean declarations:
- `PaperA.CompletePauliLift.warmSourcePosterior_eq_pushed_mass`
- `PaperA.CompletePauliLift.warmSourcePosterior_nonneg`
- `PaperA.CompletePauliLift.warmSourcePosterior_sum_fiber`
- `PaperA.CompletePauliLift.warmSourcePosterior_collision`
- `PaperA.CompletePauliLift.warmSourcePosterior_fixed_label`
- `PaperA.CompletePauliLift.native_prescribed_error_eq_warmSourceResponse`
- `PaperA.CompletePauliLift.warmSourceGuessMass_bounds`
- `PaperA.CompletePauliLift.native_decoder_error_ge_warmSourceGuess`
- `PaperA.CompletePauliLift.native_optimalDecoderError_eq_warmSourceGuess`
- `PaperA.CompletePauliLift.native_warmSource_error_bridge`
- `PaperA.CompletePauliLift.native_warmSource_lifetime_bridge`
- `PaperA.CompletePauliLift.warmSourceGuessMass_le_parity_second_moment`
- `PaperA.CompletePauliLift.nativeParityResponse_double_eq_posterior`
- `PaperA.Relay.blockRedrawVariance_eq_conditional_variance`
- `PaperA.Relay.blockRedrawVariance_le_normSq`
- `PaperA.Relay.blockRedrawVariance_eq_deviation`
- `PaperA.Relay.blockRedrawVariance_parity`
- `PaperA.Relay.blockRedrawVariance_sqrt_add_le`
- `PaperA.Relay.SignedSystem.abs_resolventVector_le_one`
- `PaperA.Relay.SignedSystem.parity_loss_of_block_variance`
- `PaperA.Targets.lifetime_le_of_parity_redraw`
- `PaperA.CompletePauliLift.nativeParityResponse_eq_signed`
- `PaperA.CompletePauliLift.native_logical_parity_block_loss`
- `PaperA.CompletePauliLift.native_optimalDecoderError_ge_parity`
- `PaperA.CompletePauliLift.native_optimalLifetime_le_of_parity_redraw`

The following Lean source blocks belong to this result. The build restores each
block to its original module so that shared imports and private declarations
retain their original scope.
-/

-- P1 SOURCE PaperA.FKSurfaceIsingOrder block
/-
module

public import PaperA.FKSurfaceIsingRatio
public import PaperA.FKHalfSpaceSpinLimit

/-! A split-boundary partition-ratio estimate at large scales supplies
the wired disconnection input on sufficiently thin rectangles. -/

@[expose] public section
namespace PaperA.FK.LocalArmDensity

noncomputable section
open scoped Classical Topology
open PaperA.Ising.FreeLatticeBox Set

/-- A common positive exponent for the finite split-boundary partition ratio
at each positive aspect ratio up to one. -/
def SplitIsingSurfaceOrder (β b : ℝ) : Prop :=
  ∀ δ ∈ Ioc (0:ℝ) 1, ∀ L₀ : ℕ, ∃ L ≥ L₀,
    surfaceSplitIsingRatio L L ⌊δ*(L : ℝ)⌋₊ β ≤ Real.exp (-(b*(L : ℝ)^3))

/-- The lateral cost is absorbed by taking the aspect ratio small enough. -/
theorem wiredSurfaceOrderBelow_of_splitIsing {β b : ℝ} (hβ : 0 < β) (hb : 0 < b)
    (ratio : SplitIsingSurfaceOrder β b) :
    ∃ cutoff > 0, WiredSurfaceOrderBelow (isingBondIntens β) (b/2) cutoff := by
  let cutoff : ℝ := min 1 (b/(5184*β))
  have cutpos : 0 < cutoff := lt_min (by norm_num) (by positivity)
  have cut_le : cutoff ≤ 1 := min_le_left _ _
  have cut_cost : cutoff ≤ b/(5184*β) := min_le_right _ _
  refine ⟨cutoff,cutpos,?_⟩
  intro δ hδ L₀
  have δone : δ ≤ 1 := hδ.2.trans cut_le
  obtain ⟨M,hM⟩ := exists_nat_ge (max 1 (1/δ))
  obtain ⟨L,hL,r⟩ := ratio δ ⟨hδ.1,δone⟩ (max L₀ M)
  have enough : max 1 (1/δ) ≤ (L : ℝ) :=
    hM.trans (by exact_mod_cast (le_max_right L₀ M).trans hL)
  have Lpos : 1 ≤ L := by
    exact_mod_cast (le_max_left (1:ℝ) (1/δ)).trans enough
  have scale : 1 ≤ δ*(L : ℝ) := by
    have le := (div_le_iff₀ hδ.1).mp ((le_max_right (1:ℝ) (1/δ)).trans enough)
    simpa only [mul_comm] using le
  let d := ⌊δ*(L : ℝ)⌋₊
  have cast : (d : ℝ) ≤ δ*(L : ℝ) := Nat.floor_le (by positivity)
  have hd : d ≤ L := by
    have le : (d : ℝ) ≤ (L : ℝ) := cast.trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right δone (show 0 ≤ (L : ℝ) by positivity))
    exact_mod_cast le
  have dpos : 0 < d := by
    apply (Nat.le_floor_iff (by positivity)).mpr
    exact_mod_cast scale
  have transfer := surfaceWired_disconnection_le_exp_of_splitIsingRatio le_rfl hd dpos Lpos
    scale cast hβ.le r
  have cost : 2592*β*δ ≤ b/2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 5184*β)).mp (hδ.2.trans cut_cost)
    nlinarith only [h]
  have scaled := mul_le_mul_of_nonneg_right cost (show 0 ≤ (L : ℝ)^3 by positivity)
  refine ⟨L,(le_max_left _ _).trans hL,?_⟩
  exact transfer.trans (Real.exp_le_exp.mpr (by linarith only [scaled]))

/-- The finite partition-ratio input and half-space mixing together give the
free surface-order estimate used in the network proof. -/
theorem freeSurfaceOrder_of_splitIsing_and_halfBoxMixing {β b : ℝ} (hβ : 0 < β) (hb : 0 < b)
    (ratio : SplitIsingSurfaceOrder β b) (mixing : HalfSpaceContactMixing (isingBondIntens β)) :
    FreeSurfaceOrder (isingBondIntens β) := by
  obtain ⟨cutoff,hcut,wired⟩ := wiredSurfaceOrderBelow_of_splitIsing hβ hb ratio
  exact freeSurfaceOrder_of_wiredBelow_and_halfBoxMixing (isingBondIntens_mem hβ)
    (by positivity) hcut wired mixing

end
end PaperA.FK.LocalArmDensity

namespace PaperA.FK.SlabEnlargement

open PaperA.FK.LocalArmDensity Set

/-- The D.1 conclusion with the split-boundary Ising ratio and the concrete
half-space spin limits as explicit inputs. -/
theorem exists_admissibleTriple_of_splitIsing_and_analytic_halfSpace {β q b : ℝ} (hβ : 0 < β)
    (below : isingBondIntens β < q) (hq : q < 1) (hb : 0 < b)
    (ratio : SplitIsingSurfaceOrder β b)
    (aFree : AnalyticOnNhd ℝ (halfBoxContactSpinLimit false β) (Ioi 0))
    (aWired : AnalyticOnNhd ℝ (halfBoxContactSpinLimit true β) (Ioi 0))
    (high : ∀ h ≥ 1, halfBoxContactSpinLimit true β h = halfBoxContactSpinLimit false β h) :
    ∃ k c r₀, AdmissibleTriple q k c r₀ :=
  exists_admissibleTriple_of_free_surfaceOrder (isingBondIntens_mem hβ).1 below hq
    (freeSurfaceOrder_of_splitIsing_and_halfBoxMixing hβ hb ratio
      (halfSpaceContactMixing_of_analytic_limits hβ aFree aWired high))

end PaperA.FK.SlabEnlargement
-/
-- P1 END PaperA.FKSurfaceIsingOrder

-- P1 SOURCE PaperA.FKSurfaceMagnetizationConnection block
/-
module

public import PaperA.FKSurfaceVerticalColumns

/-! The aligned magnetization in the incident-edge Ising box is exactly
the wired FK connection probability to the same box boundary. -/

@[expose] public section
namespace PaperA.Ising

noncomputable section
open scoped Classical BigOperators
open PaperA.FK

private def alignedBoundarySpins {V : Type*} (B : V → Prop) :
    {s : Bits (SplitBoundaryVertex B) // s (.inl false) = 0 ∧ s (.inl true) = 0} ≃
      {s : Bits (BoundaryVertex B) // s (.inl ()) = 0} where
  toFun s := ⟨Sum.elim (fun _ => s.val (.inl false)) (fun v => s.val (.inr v)),s.property.1⟩
  invFun s := ⟨Sum.elim (fun _ => s.val (.inl ())) (fun v => s.val (.inr v)),
    ⟨s.property,s.property⟩⟩
  left_inv s := by
    apply Subtype.ext
    funext v
    rcases v with v | v
    · cases v
      · rfl
      · exact s.property.1.trans s.property.2.symm
    · rfl
  right_inv s := by
    apply Subtype.ext
    funext v
    rcases v with v | v
    · cases v
      rfl
    · rfl

private theorem alignedBoundarySpins_read {V : Type*} (B : V → Prop) (side : V → Bool)
    (s : {s : Bits (SplitBoundaryVertex B) // s (.inl false) = 0 ∧ s (.inl true) = 0})
    (v : V) :
    (alignedBoundarySpins B s).val (boundaryVertex B v) =
      s.val (splitBoundaryVertex B side v) := by
  by_cases hv : B v
  · rw [boundaryVertex_eq_wired hv,splitBoundaryVertex_eq_side side hv]
    change s.val (.inl false) = s.val (.inl (side v))
    cases side v
    · rfl
    · exact s.property.1.trans s.property.2.symm
  · rw [boundaryVertex_eq_free hv,splitBoundaryVertex_eq_free side hv]
    rfl

private theorem sum_indicated {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] (f : α → ℝ) :
    (∑ a : α, if P a then f a else 0) = ∑ a : {x : α // P x}, f a.val := by
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (fun x => by simp) f

private theorem isingAlignedSite_eq_collapse {V E : Type*} [Fintype V] [Fintype E]
    (G : Graph V E) (B : V → Prop) (side : V → Bool) (K : E → ℝ) (v : V) :
    isingTwoFaceSiteExpectation (G.splitBoundary B side) K (.inl false) (.inl true)
        0 (splitBoundaryVertex B side v) =
      isingFixedSpinMagnetization (G.collapseBoundary B) K (.inl ()) (boundaryVertex B v) := by
  let _ : DecidableEq (SplitBoundaryVertex B) := Classical.decEq _
  let _ : DecidableEq (BoundaryVertex B) := Classical.decEq _
  let J := G.splitBoundary B side
  let H := G.collapseBoundary B
  let F := alignedBoundarySpins B
  let P (s : Bits (SplitBoundaryVertex B)) := s (.inl false) = 0 ∧ s (.inl true) = 0
  let Q (s : Bits (BoundaryVertex B)) := s (.inl ()) = 0
  let A := {s // P s}
  let C := {s // Q s}
  have weight (s : A) : isingWeight H K (F s).val = isingWeight J K s.val := by
    unfold isingWeight
    congr 1
    apply Finset.sum_congr rfl
    intro e _
    change K e * spinSign ((F s).val (boundaryVertex B (G.src e)) +
        (F s).val (boundaryVertex B (G.dst e))) =
      K e * spinSign (s.val (splitBoundaryVertex B side (G.src e)) +
        s.val (splitBoundaryVertex B side (G.dst e)))
    rw [alignedBoundarySpins_read,alignedBoundarySpins_read]
  have part : (∑ s : A, isingWeight J K s.val) = ∑ t : C, isingWeight H K t.val := by
    rw [← Equiv.sum_comp F (fun t : C => isingWeight H K t.val)]
    exact Finset.sum_congr (by ext s; simp) (fun s _ => (weight s).symm)
  have numer :
      (∑ s : A, spinSign (s.val (splitBoundaryVertex B side v)) * isingWeight J K s.val) =
        ∑ t : C, spinSign (t.val (boundaryVertex B v)) * isingWeight H K t.val := by
    rw [← Equiv.sum_comp F (fun t : C => spinSign (t.val (boundaryVertex B v)) * isingWeight H K t.val)]
    refine Finset.sum_congr (by ext s; simp) fun s _ => ?_
    have read : (F s).val (boundaryVertex B v) = s.val (splitBoundaryVertex B side v) :=
      alignedBoundarySpins_read B side s v
    change _ = spinSign ((F s).val (boundaryVertex B v)) * isingWeight H K (F s).val
    rw [read,weight]
  unfold isingTwoFaceSiteExpectation isingTwoFacePartition isingFixedSpinMagnetization
  change ((∑ s, if P s then spinSign (s (splitBoundaryVertex B side v))*isingWeight J K s else 0) /
      (∑ s, if P s then isingWeight J K s else 0)) =
    (∑ t, if Q t then spinSign (t (boundaryVertex B v))*isingWeight H K t else 0) /
      (∑ t, if Q t then isingWeight H K t else 0)
  rw [sum_indicated P, sum_indicated P, sum_indicated Q, sum_indicated Q, numer, part]

private theorem isingCorrelation_remove_loops {V E : Type*} [Fintype V] [Fintype E]
    (G : Graph V E) (K : E → ℝ) (S : Finset E)
    (loops : ∀ e ∈ S, G.src e = G.dst e) (u v : V) :
    isingCorrelation G K u v =
      isingCorrelation G (removeIsingCouplings K S) u v := by
  let c := ∑ e, if e ∈ S then K e else 0
  have reweight (s : Bits V) : isingWeight G K s =
      Real.exp c * isingWeight G (removeIsingCouplings K S) s := by
    rw [isingWeight,isingWeight,← Real.exp_add]
    congr 1
    unfold c
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : e ∈ S
    · rw [loops e h]
      simp only [ZModModule.add_self,spinSign_zero,mul_one,h,ite_true,
        removeIsingCouplings,add_zero]
    · simp only [h,ite_false,removeIsingCouplings,zero_add]
  unfold isingCorrelation
  simp_rw [reweight, ← mul_left_comm (Real.exp c), ← Finset.mul_sum]
  exact mul_div_mul_left _ _ (Real.exp_pos c).ne'

namespace FreeLatticeBox

open PaperA.FK.LocalArmDensity

/-- In the original rectangle with its whole boundary wired, the probability
that a specified site is connected to that boundary. -/
def surfaceWiredConnection (T L d : ℕ) (p : ℝ) (v : SurfaceVertex T L d) : ℝ :=
  let J := (surfaceRectangleGraph T L d).collapseBoundary (surfaceFullBoundary T L d)
  graphEvent J (fun _ => p) (fun ω =>
    Reach J ω (.inl ()) (boundaryVertex (surfaceFullBoundary T L d) v))

/-- Removing edges with both endpoints fixed plus leaves aligned
magnetizations unchanged. On the fully wired graph these edges are loops. -/
theorem incidentSurfaceMagnetization_eq_wired_connection (T L d : ℕ) (β : ℝ)
    (v : SurfaceVertex T L d) :
    incidentSurfaceMagnetization T L d β 0 v =
      surfaceWiredConnection T L d (isingBondIntens β) v := by
  let R := surfaceRectangleGraph T L d
  let B := surfaceFullBoundary T L d
  let J := R.collapseBoundary B
  let S := surfaceBoundaryOnlyBonds T L d
  have loops (e : SurfaceBond T L d) (he : e ∈ S) : J.src e = J.dst e := by
    have both : B (R.src e) ∧ B (R.dst e) := by
      simpa only [S,surfaceBoundaryOnlyBonds,Finset.mem_filter,Finset.mem_univ,true_and] using he
    change boundaryVertex B (R.src e) = boundaryVertex B (R.dst e)
    rw [boundaryVertex_eq_wired both.1,boundaryVertex_eq_wired both.2]
  unfold incidentSurfaceMagnetization surfaceSplitBoundaryGraph
  rw [isingAlignedSite_eq_collapse,← isingCorrelation_eq_fixedSpinMagnetization]
  change isingCorrelation J (removeIsingCouplings (fun _ => β) S) (.inl ()) (boundaryVertex B v) = _
  rw [← isingCorrelation_remove_loops J (fun _ => β) S loops,isingCorrelation_eq_spinBond,
    spinCorrelation_eq_fk_connected]
  have parameter : bondFromActivity (fun _ : SurfaceBond T L d => Real.tanh β) =
      fun _ => isingBondIntens β :=
    funext (fk_parameter_tanh (fun _ => β))
  rw [parameter]
  rfl

theorem incidentSurfaceMagnetization_monotoneOn (T L d : ℕ) (v : SurfaceVertex T L d) :
    MonotoneOn (fun β => incidentSurfaceMagnetization T L d β 0 v) (Set.Ici 0) := by
  intro a ha b hb hab
  simp only [incidentSurfaceMagnetization_eq_wired_connection,surfaceWiredConnection]
  have mem (t : ℝ) (ht : 0 ≤ t) : 0 ≤ isingBondIntens t ∧ isingBondIntens t ≤ 1 := by
    unfold isingBondIntens
    refine ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)),?_⟩
    linarith [Real.exp_pos (-2*t)]
  apply fk_monotone _ (fun _ => mem a ha) (fun _ => mem b hb)
  · intro e
    unfold isingBondIntens
    exact sub_le_sub_left (Real.exp_le_exp.mpr (by linarith)) 1
  · exact fun _ _ hω hreach => reach_mono _ hω hreach

/-- It suffices to bound the wired connection probability at the lower end
of the inverse-temperature interval. -/
theorem uniformIncidentMagnetization_of_wired_connection {β₀ β m : ℝ} (hβ₀ : 0 ≤ β₀)
    (lower : ∀ L d : ℕ, 0 < d → d ≤ L →
      ∀ v, m ≤ surfaceWiredConnection L L d (isingBondIntens β₀) v) :
    UniformIncidentMagnetization β₀ β m := by
  intro L d hpos hd t ht v
  have atStart := lower L d hpos hd v
  rw [← incidentSurfaceMagnetization_eq_wired_connection L L d β₀ v] at atStart
  exact atStart.trans
    (incidentSurfaceMagnetization_monotoneOn L L d v hβ₀ (hβ₀.trans ht.1) ht.1)

end FreeLatticeBox
end
end PaperA.Ising
-/
-- P1 END PaperA.FKSurfaceMagnetizationConnection

-- P1 SOURCE PaperA.IsingStaticBallDecayFreeLimit block
/-
module

public import PaperA.IsingStaticBallBoundaryResponse
public import PaperA.IsingFiniteGraphGKS
public import PaperA.RelayFreeLimitDecay

/-! A canonical free-volume decay certificate supplies uniform interior
ball decay for every deletion pattern on the physical torus. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus
open PaperA.Ising.Xi PaperA.Ising.FreeLatticeBox

def interiorGraphEmbedding (G : Graph V E) (B : Finset V) :
    (interiorGraph G B).Embedding G where
  vertex := ⟨Subtype.val,Subtype.val_injective⟩
  edge := ⟨Subtype.val,Subtype.val_injective⟩
  src_eq _ := rfl
  dst_eq _ := rfl

theorem cavityIsingCoupling_tanh (S : Finset E) {w : ℝ} (hw : 0 < w) (e : E) :
    Real.tanh (cavityIsingCoupling S w e) = if e ∈ S then Real.exp (-w) else 0 := by
  by_cases he : e ∈ S
  · rw [cavityIsingCoupling,ite_eq_left he,ite_eq_left he]
    exact Real.tanh_artanh
      ⟨by linarith [Real.exp_pos (-w)],Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hw)⟩
  · simp [cavityIsingCoupling,he]

private theorem isingCorrelation_interior_le_uniform_torus {L : ℕ} [NeZero L] {w : ℝ}
    (hw : 0 < w) (B : Finset (Vertex L)) (S : Finset (Bond L)) (u v : ↥B) :
    isingCorrelation (interiorGraph (graph L) B) (fun e => cavityIsingCoupling S w e.val) u v ≤
      sourceCorrelation (graph L) (fun _ => Real.exp (-w)) u.val v.val := by
  let x := Real.exp (-w)
  let G := interiorGraph (graph L) B
  let K (e : InteriorBond (graph L) B) := cavityIsingCoupling S w e.val
  have hx : 0 ≤ x := Real.exp_nonneg _
  have hx₁ : x ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le)
  have hK (e : InteriorBond (graph L) B) : 0 ≤ K e := cavityIsingCoupling_nonneg _ _ _
  have hTan (e : InteriorBond (graph L) B) :
      0 ≤ Real.tanh (K e) ∧ Real.tanh (K e) ≤ x := by
    change 0 ≤ Real.tanh (cavityIsingCoupling S w e.val) ∧ Real.tanh (cavityIsingCoupling S w e.val) ≤ x
    rw [cavityIsingCoupling_tanh S hw]
    by_cases h : e.val ∈ S
    · simpa only [h,ite_true,x,le_refl,and_true] using hx
    · simpa only [h,ite_false,le_refl,true_and] using hx
  have hMono : isingCorrelation G K u v ≤ sourceCorrelation G (fun _ => x) u v := by
    rw [isingCorrelation_eq_source G K hK]
    simpa only [sourceCorrelationOn_univ] using sourceCorrelationOn_mono G Finset.univ
      (fun e => (hTan e).1) (fun _ => hx₁) (fun e => (hTan e).2) u v
  exact hMono.trans (sourceCorrelation_le_embedding (interiorGraphEmbedding (graph L) B)
    (fun _ => x) (fun _ => ⟨hx,hx₁⟩) u v)

private theorem torus_distance_le_four_period {L : ℕ} [NeZero L] (u v : Vertex L) :
    distance u v ≤ 4*L := by
  unfold distance
  calc
    _ ≤ ∑ _ : Axis, L := Finset.sum_le_sum fun i _ =>
      (min_le_left _ _).trans (Fin.is_lt (v i - u i)).le
    _ = _ := by simp [Axis]

theorem ballInteriorCorrelationDecay_of_free_limit {w : ℝ} (hw : 0 < w)
    (hDecay : FreeLimitSubcriticalDecay (Real.exp (-w))) :
    ∃ A > 0, ∃ m > 0, BallInteriorCorrelationDecay w A m := by
  let x := Real.exp (-w)
  have hx : 0 < x := Real.exp_pos _
  have hx₁ : x ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le)
  obtain ⟨cross⟩ := canonical_cube_first_crossing hx le_rfl hx₁ hDecay
  let r := radiusParameter cross.radius
  let α := cubeCoefficient x cross.radius
  have hr : 0 < r := by unfold r radiusParameter; omega
  have hα : 0 < α := (by positivity : 0 < x/2).trans_le cross.alpha_low
  have hα₁ : α < 1 := cross.alpha_high.trans_lt (by norm_num)
  let m := GibbsRegional.isingDecay α r
  let N := 4*r+4
  let A := max α⁻¹ (Real.exp (m*(4*(N : ℝ))))
  have hm : 0 < m := div_pos (neg_pos.mpr (Real.log_neg hα hα₁)) (Nat.cast_pos.mpr hr)
  have hA : 0 < A := (inv_pos.mpr hα).trans_le (le_max_left _ _)
  refine ⟨A,hA,m,hm,?_⟩
  intro L hInst center R hL _ S u v
  apply (isingCorrelation_interior_le_uniform_torus hw _ S u v).trans
  by_cases hN : N ≤ L
  · have hBound := (torus_source_correlation_of_free_certificate hL hN
      (cubeFreeCertificate x cross.radius) hr hα hα₁ hx₁ (fun _ => x) (fun _ => hx.le)
      (fun _ => le_rfl) u.val v.val).2
    rw [neg_mul] at hBound
    exact hBound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))
  · have hd : (distance u.val v.val : ℝ) ≤ 4*(N : ℝ) := by
      exact_mod_cast (torus_distance_le_four_period u.val v.val).trans (Nat.mul_le_mul_left 4 (by omega))
    have hProd : 1 ≤ Real.exp (m*(4*(N : ℝ)))*Real.exp (-(m*(distance u.val v.val : ℝ))) := by
      rw [← Real.exp_add,← Real.exp_zero]
      exact Real.exp_le_exp.mpr (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hd hm.le))
    exact (sourceCorrelation_le_one (graph L) (fun _ => x) (fun _ => ⟨hx.le,hx₁⟩)
      u.val v.val).trans (hProd.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)))

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticBallDecayFreeLimit

-- P1 SOURCE PaperA.IsingStaticCyclicTrace block
/-
module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic

/-! A trace of a matrix power enumerates cyclic tuples of states.
The last transition returns to the zeroth state. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators

variable {S : Type*} [Fintype S] [DecidableEq S]

private theorem sum_fin_cons (n : ℕ) (f : (Fin (n+1) → S) → ℝ) :
    (∑ a, f a) = ∑ u : S, ∑ b : Fin n → S, f (Fin.cons u b) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => S)),Fintype.sum_prod_type]
  rfl

private def pathCons {n : ℕ} (u : S) (f : Fin n → S) : Fin (n+1) → S :=
  Fin.cons u f

private theorem matrix_pow_apply_paths (M : Matrix S S ℝ) (n : ℕ) (u v : S) :
    (M^(n+1)) u v = ∑ b : Fin n → S,
      (∏ j : Fin n, M (pathCons u b j.castSucc) (b j)) *
        M (pathCons u b (Fin.last n)) v := by
  induction n generalizing u with
  | zero => simp [pathCons]
  | succ n ih =>
    rw [pow_succ',Matrix.mul_apply,sum_fin_cons (S := S) n]
    apply Finset.sum_congr rfl
    intro w _
    rw [ih w,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f _
    rw [Fin.prod_univ_succ]
    have hcons (j : Fin n) : (j.succ).castSucc = (j.castSucc).succ := Fin.ext rfl
    have hlast : Fin.last (n+1) = (Fin.last n).succ := Fin.ext rfl
    simp only [pathCons,hcons,hlast,Fin.cons_zero,Fin.cons_succ,mul_assoc]
    rfl

private theorem castSucc_add_one {n : ℕ} (j : Fin n) :
    (j.castSucc : Fin (n+1)) + 1 = j.succ := by
  apply Fin.ext
  simp

private theorem last_add_one (n : ℕ) : Fin.last n + 1 = (0 : Fin (n+1)) := by
  cases n with
  | zero => apply Fin.ext; decide
  | succ n =>
    apply Fin.ext
    simp

theorem trace_pow_eq_cyclic_successor (M : Matrix S S ℝ) (L : ℕ) [NeZero L] :
    Matrix.trace (M^L) = ∑ a : Fin L → S, ∏ r : Fin L, M (a r) (a (r+1)) := by
  cases L with
  | zero => exact (NeZero.ne (0 : ℕ) rfl).elim
  | succ n =>
    change (∑ u : S, (M^(n+1)) u u) = ∑ a : Fin (n+1) → S, ∏ r : Fin (n+1), M (a r) (a (r+1))
    rw [sum_fin_cons (S := S) n]
    apply Finset.sum_congr rfl
    intro u _
    rw [matrix_pow_apply_paths M n u u]
    apply Finset.sum_congr rfl
    intro b _
    rw [Fin.prod_univ_castSucc]
    simp only [pathCons,castSucc_add_one,last_add_one,Fin.cons_zero,Fin.cons_succ]

theorem trace_pow_eq_cyclic_predecessor (M : Matrix S S ℝ) (L : ℕ) [NeZero L] :
    Matrix.trace (M^L) = ∑ a : Fin L → S, ∏ r : Fin L, M (a (r-1)) (a r) := by
  rw [trace_pow_eq_cyclic_successor]
  apply Finset.sum_congr rfl
  intro a _
  have h := Equiv.prod_comp (Equiv.addRight (1 : Fin L)) (fun r => M (a (r-1)) (a r))
  change (∏ r : Fin L, M (a (r+1-1)) (a (r+1))) = _ at h
  simpa only [add_sub_cancel_right] using h

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticCyclicTrace

-- P1 SOURCE PaperA.IsingStaticNativeSliceTrace block
/-
module

public import PaperA.IsingStaticSliceWeights
public import PaperA.IsingStaticSliceTraceWeights

/-! The Fourier-weighted homology partition of the actual periodic
four-torus is the cyclic trace on the corresponding cut-parity space. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators Topology
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Relay.Current Filter

variable {L : ℕ} [NeZero L]

def sliceParityClass (i : Axis) (p : Bit) (k : TransverseBits i) : Bits Axis :=
  fun j => if hj : j = i then p else k ⟨j,hj⟩

theorem sliceParityClass_one (i : Axis) (k : TransverseBits i) :
    sliceParityClass i 1 k = oddSliceClass i k := rfl

theorem eq_sliceParityClass_iff (i : Axis) (p : Bit) (s : Bits Axis) (k : TransverseBits i) :
    s = sliceParityClass i p k ↔ s i = p ∧ (fun j : TransverseAxis i => s j.val) = k := by
  constructor
  · intro hs
    rw [hs]
    exact ⟨by simp [sliceParityClass],funext fun j => by simp [sliceParityClass,j.property]⟩
  · rintro ⟨hi,hOff⟩
    funext j
    by_cases hj : j=i
    · subst j
      simpa [sliceParityClass] using hi
    · simpa [sliceParityClass,hj] using congrFun hOff ⟨j,hj⟩

theorem slice_fourier_eq_signed_chain_sum (w : ℝ) (i : Axis) (p : Bit) (χ : TransverseBits i) :
    binaryFourier (fun k => classPartition (graph L) (fun _ => w) h (sliceParityClass i p k)) χ =
      ∑ s : Bits (Bond L), if even (graph L) s ∧ h s i=p then
        spinSign (dotProduct χ (fun j : TransverseAxis i => h s j.val)) *
          gibbsWeight (fun _ => w) s else 0 := by
  unfold binaryFourier classPartition
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  letI : DecidableEq (TransverseAxis i) := Classical.decEq _
  have hPoint (s : Bits (Bond L)) :
      (∑ k : TransverseBits i, spinSign (dotProduct χ k) *
        (if even (graph L) s ∧ h s = sliceParityClass i p k then gibbsWeight (fun _ => w) s else 0)) =
      if even (graph L) s ∧ h s i=p then
        spinSign (dotProduct χ (fun j : TransverseAxis i => h s j.val))*gibbsWeight (fun _ => w) s
      else 0 := by
    let k₀ : TransverseBits i := fun j => h s j.val
    have hK (k : TransverseBits i) : h s = sliceParityClass i p k ↔ h s i=p ∧ k₀=k :=
      eq_sliceParityClass_iff i p _ _
    by_cases he : even (graph L) s <;> by_cases hp : h s i=p <;>
      simp [hK,he,hp,mul_ite,k₀]
  exact Finset.sum_congr (by ext s; simp) fun s _ => hPoint s

def cutParityFamilyEquiv (L : ℕ) (i : Axis) (p : Bit) :
    (Fin L → CutParityState (SliceSite L i) p) ≃
      {a : SliceLongitudinal L i // ∀ r, cutParity (a r)=p} where
  toFun a := ⟨fun r => (a r).val,fun r => (a r).property⟩
  invFun a r := ⟨a.val r,a.property r⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem slice_even_with_parity_iff (hL : 5 ≤ L) (i : Axis) (p : Bit)
    (a : SliceLongitudinal L i) (t : SliceTransverse L i) :
    (even (graph L) (assembleSlices hL i a t) ∧ h (assembleSlices hL i a t) i=p) ↔
      (∀ r : Fin L, (incident (transverseSliceGraph L i)).mulVecLin (edgeBits (t r)) =
        a (r-1)+a r) ∧ (∀ r : Fin L, cutParity (a r)=p) := by
  have hEven := slice_even_iff hL i (assembleSlices hL i a t)
  rw [sliceLongitudinal_assemble,sliceTransverse_assemble] at hEven
  constructor
  · rintro ⟨he,hp⟩
    refine ⟨hEven.mp he,fun r => ?_⟩
    have hcut := cutParity_sliceLongitudinal_eq_homology hL i _ he r
    rwa [sliceLongitudinal_assemble,hp] at hcut
  · rintro ⟨hBd,hCut⟩
    have he := hEven.mpr hBd
    refine ⟨he,?_⟩
    have hcut := cutParity_sliceLongitudinal_eq_homology hL i _ he 0
    rw [sliceLongitudinal_assemble,hCut] at hcut
    exact hcut.symm

theorem slice_signed_chain_term (hL : 5 ≤ L) (w : ℝ) (i : Axis) (p : Bit)
    (χ : TransverseBits i) (a : SliceLongitudinal L i) (t : SliceTransverse L i) :
    (if even (graph L) (assembleSlices hL i a t) ∧ h (assembleSlices hL i a t) i=p then
      spinSign (dotProduct χ (fun j : TransverseAxis i => h (assembleSlices hL i a t) j.val)) *
        gibbsWeight (fun _ => w) (assembleSlices hL i a t) else 0) =
      if ∀ r : Fin L, cutParity (a r)=p then
        ∏ r : Fin L, signedLayerWeight (transverseSliceGraph L i) (Real.exp (-w))
          (fun e => dotProduct χ (transverseSeam i e)) (a (r-1)) (a r) (t r)
      else 0 := by
  have hw := slice_even_with_parity_iff hL i p a t
  by_cases hp : ∀ r : Fin L, cutParity (a r)=p
  · rw [ite_eq_left hp]
    by_cases hb : ∀ r : Fin L,
        (incident (transverseSliceGraph L i)).mulVecLin (edgeBits (t r)) = a (r-1)+a r
    · rw [ite_eq_left (hw.mpr ⟨hb,hp⟩),slice_transverse_homology hL,
        spinSign_dotProduct_sum,slice_gibbsWeight hL,← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro r _
      rw [signedLayerWeight,ite_eq_left (hb r),signedSliceActivity_weight]
      ring
    · obtain ⟨r,hr⟩ := not_forall.mp hb
      rw [ite_eq_right (fun he => hb (hw.mp he).1)]
      exact (Finset.prod_eq_zero (Finset.mem_univ r)
        (show signedLayerWeight _ _ _ _ _ (t r) = 0 by rw [signedLayerWeight,ite_eq_right hr])).symm
  · rw [ite_eq_right (fun he => hp (hw.mp he).2),ite_eq_right hp]

set_option maxHeartbeats 800000 in
theorem native_slice_fourier_eq_trace (hL : 5 ≤ L) (w : ℝ) (i : Axis) (p : Bit)
    (χ : TransverseBits i) :
    binaryFourier (fun k => classPartition (graph L) (fun _ => w) h (sliceParityClass i p k)) χ =
      signedSliceTrace (transverseSliceGraph L i) (Real.exp (-w))
        (fun e => dotProduct χ (transverseSeam i e)) p L := by
  let x := Real.exp (-w)
  let G := transverseSliceGraph L i
  let ψ (e : SliceBond L i) := dotProduct χ (transverseSeam i e)
  let F (a : SliceLongitudinal L i) : ℝ :=
    ∑ t : SliceTransverse L i, ∏ r : Fin L, signedLayerWeight G x ψ (a (r-1)) (a r) (t r)
  rw [slice_fourier_eq_signed_chain_sum (L := L) w i p χ,
    ← Equiv.sum_comp (sliceChainEquiv hL i).symm,Fintype.sum_prod_type,
    signedSliceTransfer_trace_eq_layer_sum G (Real.exp_nonneg (-w)) ψ p L]
  calc
    _ = ∑ a : SliceLongitudinal L i, if ∀ r : Fin L, cutParity (a r)=p then F a else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases hp : ∀ r : Fin L, cutParity (a r)=p
      · rw [ite_eq_left hp]
        apply Finset.sum_congr rfl
        intro t _
        exact (slice_signed_chain_term hL w i p χ a t).trans (ite_eq_left hp)
      · rw [ite_eq_right hp]
        apply Finset.sum_eq_zero
        intro t _
        exact (slice_signed_chain_term hL w i p χ a t).trans (ite_eq_right hp)
    _ = ∑ a : {a : SliceLongitudinal L i // ∀ r : Fin L, cutParity (a r)=p}, F a.val := by
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype _ (fun _ => by simp) _
    _ = _ := by
      rw [← Equiv.sum_comp (cutParityFamilyEquiv L i p)]
      refine Finset.sum_congr (by ext a; simp) ?_
      intro a _
      dsimp only [F,cutParityFamilyEquiv,Equiv.coe_fn_mk]

set_option maxHeartbeats 800000 in
theorem positiveAxialSliceFourier_native (hL : 5 ≤ L) {w : ℝ} (hw : 0 ≤ w) :
    PositiveAxialSliceFourier L w := by
  intro i χ
  change 0 ≤ binaryFourier (fun k => classPartition (graph L) (fun _ => w) h (sliceParityClass i 1 k)) χ
  rw [native_slice_fourier_eq_trace hL w i 1 χ]
  exact signed_slice_trace_pow_nonneg (transverseSliceGraph L i) (Real.exp_nonneg (-w))
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw)) (fun e => dotProduct χ (transverseSeam i e)) 1 L

theorem axial_class_dominance_native (hL : 5 ≤ L) {w : ℝ} (hw : 0 ≤ w) :
    AxialClassDominance L w :=
  axial_class_dominance_of_slice_fourier hL w (positiveAxialSliceFourier_native hL hw)

theorem native_axial_residual_eventually_of_matched_plus {w C c : ℝ}
    (hw : 0 < w) (hC : 0 ≤ C) (hPlus : ProtectionMatchedPlus w C c) :
    ∀ᶠ (L : ℕ) in atTop, nativeProtectionResidual w L ≤ nativeProtectionAxialEnvelope w C c L := by
  apply native_axial_residual_eventually_of_slice_fourier_and_plus hw hC _ hPlus
  intro L hL
  letI : NeZero L := ⟨by omega⟩
  exact positiveAxialSliceFourier_native hL hw.le

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticNativeSliceTrace

-- P1 SOURCE PaperA.NativeProtectionBlockTrace block
/-
module

public import PaperA.NativeProtectionDecoder

/-! A wrong decoded Pauli block has zero trace in its compressed
logical representative, hence zero overlap with the Bell test state. -/

@[expose] public section
namespace PaperA.CompletePauliLift
noncomputable section
open scoped BigOperators Classical Kronecker Matrix
open Matrix PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.NativePauli PaperA.NativeCheckAlgebra PaperA.PauliQuotient
open PaperA.PauliBlockChannel PaperA.PauliDiamondNorm PaperA.DiamondNorm
open PaperA.EntanglementWitness

private theorem sandwich_single_entry {I J : Type*} [Fintype I] [DecidableEq I]
    (U : Matrix J I ℂ) (i j : J) (a b : I) :
    (sandwich U (Matrix.single a b 1)) i j = U i a * star (U j b) := by
  change (U * Matrix.single a b (1 : ℂ) * Uᴴ) i j = _
  rw [Matrix.mul_apply,Finset.sum_eq_single b]
  · rw [Matrix.mul_single_apply_same,mul_one,Matrix.conjTranspose_apply]
  · intro l _ hl
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hl,zero_mul]
  · simp

private theorem sandwich_eq_smul {I J : Type*} [Fintype I] [DecidableEq I]
    (U W : Matrix J I ℂ) (hW : ∃ j a, W j a ≠ 0) (h : sandwich U = sandwich W) :
    ∃ c : ℂ, c ≠ 0 ∧ U = c • W := by
  obtain ⟨j,b,hW⟩ := hW
  have entry (i : J) (a : I) : U i a * star (U j b) = W i a * star (W j b) := by
    simpa only [sandwich_single_entry] using congrArg (fun F => F (Matrix.single a b 1) i j) h
  have hU : U j b ≠ 0 := by
    intro hz
    have hh := entry j b
    rw [hz,zero_mul] at hh
    exact (mul_ne_zero hW (star_ne_zero.mpr hW)) hh.symm
  refine ⟨star (W j b)/star (U j b),div_ne_zero (star_ne_zero.mpr hW) (star_ne_zero.mpr hU),?_⟩
  ext i a
  change U i a = (star (W j b)/star (U j b))*W i a
  rw [mul_comm _ (W i a),← mul_div_assoc]
  exact (eq_div_iff (star_ne_zero.mpr hU)).mpr (entry i a)

variable {L : ℕ} [NeZero L]

theorem nativeDecode_comp_wrong_block_trace_zero (hL : 5 ≤ L) (R : R1BData (L := L))
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : nativeSyndromeProjector hL zeroSyndrome * V = V)
    (x : PauliClass L) (hx : x ≠ correctionOrigin hL R (syndrome hL x)) :
    ∃ U : Matrix (Fin 64) (Fin 64) ℂ, Uᴴ * U = 1 ∧ Matrix.trace U = 0 ∧
      (thermalDecoderMap (nativeDecodingFrame hL R V hV hCode)).comp (blockChannel hL V x) =
        sandwich U := by
  let F := nativeDecodingFrame hL R V hV hCode
  let s := syndrome hL x
  let W := frameOperator F s
  let B := blockEmbedding hL V x
  let y := correctionOrigin hL R s
  let Y := blockEmbedding hL V y
  have hSupport : stabilizerProjector F.check F.bit s * B = B :=
    blockEmbedding_supported hL V hV hCode x
  have hw : Wᴴ * W = 1 := by
    rw [show Wᴴ = frameOperatorAdj F s from (frameOperatorAdj_is_adjoint F s).symm]
    exact frameOperator_isometry F s
  have hnz : ∃ j a, W j a ≠ 0 := by
    by_contra! h
    have hh := congrArg (fun M => M (0 : Fin 64) 0) hw
    simp [Matrix.mul_apply,Matrix.conjTranspose_apply,h] at hh
  have hEq : sandwich Y = sandwich W := correction_blockChannel hL R V hCode s
  obtain ⟨c,hc,hYW⟩ := sandwich_eq_smul Y W hnz hEq
  have htrace : Matrix.trace (Yᴴ * B) = 0 :=
    blockEmbedding_trace_orthogonal hL V hV hCode y x (Ne.symm hx)
  rw [hYW,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul] at htrace
  have htrace' := (mul_eq_zero.mp htrace).resolve_left (star_ne_zero.mpr hc)
  refine ⟨frameOperatorAdj F s * B,
    thermalDecoder_compressed_isometry F s B hSupport (blockEmbedding_isometry hL V hV x),?_,
    thermalDecoderMap_comp_supported F s B hSupport⟩
  simpa only [frameOperatorAdj_is_adjoint,W] using htrace'

/-- The diagonal of the Bell vector selects the trace of the logical
matrix when the reference is left untouched. -/
theorem bellVector_kronecker_trace (m : ℕ) (A : Matrix (Fin m) (Fin m) ℂ) :
    star (bellVector m) ⬝ᵥ ((A ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ bellVector m) =
      (((Real.sqrt (m : ℝ))⁻¹ : ℝ) : ℂ)^2 * Matrix.trace A := by
  let c : ℂ := ((Real.sqrt (m : ℝ))⁻¹ : ℝ)
  let M := A ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)
  have hentry (i j : Fin m) : (M *ᵥ bellVector m) (i, j) = A i j * c := by
    change (∑ p : Fin m × Fin m, A i p.1 * (1 : Matrix (Fin m) (Fin m) ℂ) j p.2 *
      bellVector m p) = _
    rw [Fintype.sum_prod_type]
    have hrow (k : Fin m) :
        (∑ l : Fin m, A i k * (1 : Matrix (Fin m) (Fin m) ℂ) j l * bellVector m (k,l)) =
          A i k * bellVector m (k,j) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hl
        simp [Matrix.one_apply_ne (Ne.symm hl)]
      · simp
    simp_rw [hrow]
    rw [Finset.sum_eq_single j]
    · simp [c,bellVector]
    · intro k _ hk
      simp [bellVector,hk]
    · simp
  change star (bellVector m) ⬝ᵥ (M *ᵥ bellVector m) = _
  rw [dotProduct,Fintype.sum_prod_type]
  have hrow (i : Fin m) :
      (∑ j : Fin m, star (bellVector m) (i,j)* (M *ᵥ bellVector m) (i,j)) =
      (c*c)*A i i := by
    rw [Finset.sum_eq_single i]
    · rw [hentry]
      have hc : star (bellVector m (i,i)) = c := by simp [bellVector,c]
      change star (bellVector m (i,i)) * (A i i*c) = _
      rw [hc]
      ring
    · intro j _ hj
      simp [bellVector,Ne.symm hj]
    · simp
  calc
    _ = ∑ i, (c*c)*A i i := Finset.sum_congr rfl fun i _ => hrow i
    _ = _ := by
      rw [← Finset.mul_sum]
      change (c*c) * Matrix.trace A = c^2 * Matrix.trace A
      rw [pow_two]

theorem bell_wrong_block_overlap_zero (m : ℕ) (U : Matrix (Fin m) (Fin m) ℂ)
    (hU : Matrix.trace U = 0) :
    Matrix.trace (bellState m * amplify (Fin m) (sandwich U) (bellState m)) = 0 := by
  rw [amplify_sandwich]
  let W := U ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)
  let P := bellState m
  have hZero : P * W * P = 0 := by
    have h := bellVector_kronecker_trace m U
    rw [hU,mul_zero] at h
    change Matrix.vecMulVec (bellVector m) (star (bellVector m)) * W *
      Matrix.vecMulVec (bellVector m) (star (bellVector m)) = 0
    rw [Matrix.vecMulVec_mul,Matrix.vecMulVec_mul_vecMulVec,← Matrix.dotProduct_mulVec,h,
      zero_smul,Matrix.vecMulVec_zero]
  change Matrix.trace (P * (W * P * Wᴴ)) = 0
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hZero,Matrix.zero_mul]
  simp

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.NativeProtectionBlockTrace

-- P1 SOURCE PaperA.NativeProtectionBondParts block
/-
module

public import PaperA.NativeProtectionIntegerComponent
public import PaperA.RelayWholeDecomposition

/-! Legal raw decoder edges and physical bonds induce the same occupied
connected components, including vertex-only contacts. -/

@[expose] public section
namespace PaperA.CompletePauliLift
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.Components PaperA.ThermalFrame PaperA.ThermalFrameBridge
open PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Relay.Exchange

variable {L : ℕ} [NeZero L]

theorem bond_corner_iff (e : Bond L) (v : Vertex L) :
    corner e.val.shape v ↔ Hits (graph L) {v} e := by
  constructor
  · intro hv
    rcases hv e.val.axis with h₁ | h₂
    · left
      apply Set.mem_singleton_iff.mpr
      funext j
      by_cases hj : j = e.val.axis
      · subst j; exact h₁.symm
      · have eq := (e.property j).2.2 hj
        exact (hv j).elim Eq.symm (fun h => eq.trans h.symm)
    · right
      apply Set.mem_singleton_iff.mpr
      funext j
      by_cases hj : j = e.val.axis
      · subst j; exact h₂.symm
      · have eq := (e.property j).2.2 hj
        exact (hv j).elim (fun h => eq.symm.trans h.symm) Eq.symm
  · rintro h
    rcases h with h | h
    · rw [← Set.mem_singleton_iff.mp h]
      exact fun _ => .inl rfl
    · rw [← Set.mem_singleton_iff.mp h]
      exact fun _ => .inr rfl

theorem rawMeet_iff_bondAdjacent (e f : Bond L) :
    meet e.val f.val ↔ Adjacent (graph L) e f := by
  constructor
  · rintro ⟨v,hv,hw⟩
    exact ⟨v,(bond_corner_iff e v).mp hv,(bond_corner_iff f v).mp hw⟩
  · rintro ⟨v,hv,hw⟩
    exact ⟨v,(bond_corner_iff e v).mpr hv,(bond_corner_iff f v).mpr hw⟩

theorem readBondSupport_part (S : Finset (Edge (Fin L))) (valid : ∀ e ∈ S, legalEdge e)
    (a : Bond L) :
    readBondSupport (part meet S a.val) = part (Adjacent (graph L)) (readBondSupport S) a := by
  let toBond (e : Edge (Fin L)) : Bond L := if he : legalEdge e then ⟨e,he⟩ else a
  have enc {x y : Edge (Fin L)} (p : Connected meet S x y) :
      Connected (Adjacent (graph L)) (readBondSupport S) (toBond x) (toBond y) := by
    induction p with
    | rel x y h =>
      have hx : toBond x = ⟨x,valid x h.1⟩ := dite_eq_left (valid x h.1)
      have hy : toBond y = ⟨y,valid y h.2.1⟩ := dite_eq_left (valid y h.2.1)
      rw [hx,hy]
      exact .rel _ _ ⟨(mem_readBondSupport _ _).mpr h.1,(mem_readBondSupport _ _).mpr h.2.1,
        (rawMeet_iff_bondAdjacent _ _).mp h.2.2⟩
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  have dec {x y : Bond L} (p : Connected (Adjacent (graph L)) (readBondSupport S) x y) :
      Connected meet S x.val y.val := by
    induction p with
    | rel x y h =>
      exact .rel _ _ ⟨(mem_readBondSupport _ _).mp h.1,(mem_readBondSupport _ _).mp h.2.1,
        (rawMeet_iff_bondAdjacent _ _).mpr h.2.2⟩
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  ext e
  rw [mem_readBondSupport,part,part,Finset.mem_filter,Finset.mem_filter,mem_readBondSupport]
  refine and_congr_right (fun _ => ⟨?_,dec⟩)
  intro h
  have q := enc h
  rw [show toBond a.val = a from dite_eq_left a.property,
    show toBond e.val = e from dite_eq_left e.property] at q
  exact q

theorem readBondSupport_component_image (S : Finset (Edge (Fin L))) (valid : ∀ e ∈ S, legalEdge e) :
    (allParts meet S).image readBondSupport = allParts (Adjacent (graph L)) (readBondSupport S) := by
  ext C
  constructor
  · intro hC
    obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hD
    let a : Bond L := ⟨e,valid e he⟩
    let : DecidableEq (Bond L) := Classical.decEq _
    exact Finset.mem_image.mpr ⟨a,(mem_readBondSupport _ _).mpr he,(readBondSupport_part S valid a).symm⟩
  · intro hC
    have repr : ∃ a ∈ readBondSupport S, part (Adjacent (graph L)) (readBondSupport S) a = C := by
      let : DecidableEq (Bond L) := Classical.decEq _
      exact Finset.mem_image.mp hC
    obtain ⟨a,ha,rfl⟩ := repr
    let D := part meet S a.val
    exact Finset.mem_image.mpr ⟨D,Finset.mem_image_of_mem _ ((mem_readBondSupport _ _).mp ha),
      readBondSupport_part S valid a⟩

theorem readBondSupport_injOn_rawParts (s : EC L) (hs : FillableSector s) :
    Set.InjOn (readBondSupport (L := L)) ↑(allParts meet s.support) := by
  intro C hc D hd Eq
  rw [← readBondSupport_projects C (rawComponent_legal hs hc),
    ← readBondSupport_projects D (rawComponent_legal hs hd),Eq]

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.NativeProtectionBondParts

-- P1 SOURCE PaperA.NativeProtectionExactError block
/-
module

public import PaperA.NativeProtectionBlockTrace
public import PaperA.NativeProtectionError

/-! The Bell test attains the arbitrary-reference upper bound,
so the unhalved physical diamond error is exactly twice the mass of
nonzero original logical error. -/

@[expose] public section
namespace PaperA.CompletePauliLift
noncomputable section
open scoped BigOperators Classical Kronecker Matrix
open Matrix PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.NativePauli PaperA.NativeCheckAlgebra PaperA.NativeDavies PaperA.PauliQuotient
open PaperA.PauliBlockChannel PaperA.PauliDiamondNorm PaperA.EntanglementWitness
open PaperA.DiamondNorm PaperA.DiamondBounds PaperA.TraceNorm

variable {L : ℕ} [NeZero L]

private theorem trace_amplify_sandwich_of_isometry {I R : Type*}
    [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
    (U : Matrix I I ℂ) (hU : Uᴴ * U = 1) (P : Matrix (I × R) (I × R) ℂ) :
    Matrix.trace (amplify R (sandwich U) P) = Matrix.trace P := by
  rw [amplify_sandwich]
  let W := U ⊗ₖ (1 : Matrix R R ℂ)
  change Matrix.trace (W*P*Wᴴ) = Matrix.trace P
  rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,show Wᴴ*W=1 from reference_isometry U hU,Matrix.one_mul]


theorem native_prescribed_error_eq_twice_logical_mass (hL : 5 ≤ L)
    (wX wZ : Edge (Fin L) → ℝ) (r : Rates L) (hr : ∀ a ω, 0 ≤ r a ω)
    (HLS : NativeOperator L) (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS)
    (R : R1BData (L := L)) (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : nativeSyndromeProjector hL zeroSyndrome * V = V)
    (t : ℝ) (ht : 0 ≤ t) :
    diamondNorm ((nativePrescribedRecovery hL R V hV hCode).val.comp
        (encodedEvolution hL wX wZ r HLS R V t) - LinearMap.id) =
      2*warmLogicalErrorMass hL wX wZ r R t := by
  apply le_antisymm (native_prescribed_error_le_twice_logical_mass hL wX wZ r hr HLS ha hs
    R V hV hCode t ht)
  let μ := warmLaw hL wX wZ r (correctionOrigin hL R) t
  let D := (nativePrescribedRecovery hL R V hV hCode).val
  let F := D.comp (encodedEvolution hL wX wZ r HLS R V t)
  let C (x : PauliClass L) := D.comp (blockChannel hL V x)
  let P := bellState 64
  let X := amplify (Fin 64) F P
  have hPstar : Pᴴ = P := pureState_selfAdjoint _
  have hPid : P*P = P := pureState_idempotent _ (bellVector_normalized 64 (by decide))
  have hPtr : Matrix.trace P = 1 := pureState_trace _ (bellVector_normalized 64 (by decide))
  have hμ : ∑ x, μ x = 1 := (warmLaw_probability hL wX wZ r hr (correctionOrigin hL R) t ht).2
  have hF : F = ∑ x, (μ x : ℂ) • C x := by
    apply LinearMap.ext
    intro Z
    change D (encodedEvolution hL wX wZ r HLS R V t Z) = _
    rw [encodedEvolution_eq_warmLaw hL wX wZ r HLS ha hs R V hCode]
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,C,LinearMap.comp_apply,μ]
  have hX : X = ∑ x, (μ x : ℂ) • amplify (Fin 64) (C x) P := by
    unfold X
    rw [hF,amplify_sum_apply]
    simp_rw [amplify_smul_apply]
  have hOne (x : PauliClass L) : Matrix.trace (amplify (Fin 64) (C x) P) = 1 := by
    obtain ⟨U,hU,hC⟩ := nativeDecode_comp_block_isometry hL R V hV hCode x
    change C x = _ at hC
    rw [hC]
    exact (trace_amplify_sandwich_of_isometry U hU P).trans hPtr
  have hXtr : Matrix.trace X = 1 := by
    rw [hX,Matrix.trace_sum]
    simp only [Matrix.trace_smul,hOne,smul_eq_mul,mul_one,← Complex.ofReal_sum,hμ,Complex.ofReal_one]
  have hAmpId : amplify (Fin 64) (LinearMap.id : Matrix (Fin 64) (Fin 64) ℂ →ₗ[ℂ]
      Matrix (Fin 64) (Fin 64) ℂ) P = P := by ext i j; rfl
  have hEach (x : PauliClass L) :
      Matrix.trace (P * amplify (Fin 64) (C x) P) =
        if originalLogicalError hL R x then (0 : ℂ) else 1 := by
    by_cases h : originalLogicalError hL R x
    · obtain ⟨U,_,hU,hC⟩ := nativeDecode_comp_wrong_block_trace_zero hL R V hV hCode x h
      rw [ite_eq_left h,show C x = sandwich U from hC]
      exact bell_wrong_block_overlap_zero 64 U hU
    · have hEq : x = correctionOrigin hL R (syndrome hL x) := not_ne_iff.mp h
      have hC : C x = LinearMap.id := by
        unfold C
        conv_lhs => arg 2; rw [hEq]
        exact nativeDecode_comp_correctionBlock hL R V hV hCode (syndrome hL x)
      rw [ite_eq_right h,hC,hAmpId,hPid,hPtr]
  have hOverlap : (Matrix.trace (P*X)).re = ∑ x, if originalLogicalError hL R x then 0 else μ x := by
    have hh : Matrix.trace (P*X) = ((∑ x, if originalLogicalError hL R x then 0 else μ x : ℝ) : ℂ) := by
      rw [hX,Matrix.mul_sum,Matrix.trace_sum,Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [Matrix.mul_smul,Matrix.trace_smul,hEach]
      by_cases h : originalLogicalError hL R x <;> simp [h]
    rw [hh,Complex.ofReal_re]
  have hComp : (∑ x, if originalLogicalError hL R x then 0 else μ x) +
      warmLogicalErrorMass hL wX wZ r R t = 1 := by
    unfold warmLogicalErrorMass
    rw [← Finset.sum_add_distrib,← hμ]
    exact Finset.sum_congr rfl (fun x _ => by by_cases h : originalLogicalError hL R x <;> simp [h,μ])
  have lower := projection_test_lower_bound P X hPstar hPid hPtr hXtr
  rw [hOverlap] at lower
  have hTrace : traceNorm (P-X) = traceNorm (X-P) := by
    rw [show P-X = (-1 : ℂ) • (X-P) by simp [neg_sub],traceNorm_smul,norm_neg,norm_one,one_mul]
  have hTest := test_le_diamondNorm (F-LinearMap.id) 64 P (by rw [show traceNorm P = 1 from
    bellState_traceNorm 64 (by decide)])
  rw [amplify_sub,LinearMap.sub_apply,hAmpId] at hTest
  rw [hTrace] at lower
  exact (show 2*warmLogicalErrorMass hL wX wZ r R t ≤ traceNorm (X-P) by nlinarith only [lower,hComp]).trans hTest

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.NativeProtectionExactError

-- P1 SOURCE PaperA.NativeProtectionIncidentZeroOdd block
/-
module

public import PaperA.NativeProtectionIncidentRemainder
public import PaperA.NativeProtectionIncidentWholeFace

/-! A closed subchain of the boundary of one physical face is empty or
the full face boundary. The one-cell box has only one basis face. -/

@[expose] public section
namespace PaperA.CompletePauliLift
noncomputable section
open scoped Classical BigOperators Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid Tile PaperA.Components
open PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.StaticWinding
open PaperA.NativePauli PaperA.NativeChecks PaperA.PauliQuotient PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.Relay PaperA.Relay.Scan PaperA.Relay.Marked PaperA.LogicalFiber

variable {L : ℕ} [NeZero L]

private def oneFaceBox (hL : 5 ≤ L) (w : Grid.Word L 4) : Axis → Arc L :=
  fun i => ⟨baseOf w i,if i ∈ dirs w then 1 else 0,by split <;> omega⟩

private theorem oneFaceBox_unique (hL : 5 ≤ L) (w u : Grid.Word L 4)
    (dw : degree w = 2) (du : degree u = 2) (inside : insideWord (oneFaceBox hL w) u) :
    u = w := by
  let B := oneFaceBox hL w
  have inside' : insideWord B (native (dirs u) (baseOf u)) := by
    simpa only [native_word] using inside
  have til (i : Axis) := (insideWord_fin4_iff_tiles B _).mp inside' i
  have sub : dirs u ⊆ dirs w := by
    intro i hi
    have e : insideTile (B i) (edge (baseOf u i)) := by simpa [native,hi] using til i
    by_contra hn
    simp [oneFaceBox,B,insideTile,hn] at e
  have sameDir : dirs u = dirs w := Finset.eq_of_subset_of_card_le sub (by
    rw [← degree_dirs,← degree_dirs,dw,du])
  have sameBase : baseOf u = baseOf w := by
    funext i
    have off : (baseOf u i - baseOf w i).val = 0 := by
      by_cases hi : i ∈ dirs u
      · have wi := sub hi
        have h : (baseOf u i - baseOf w i).val+1 ≤ 1 := by
          simpa [native,hi,insideTile,B,oneFaceBox,wi] using til i
        omega
      · have hn : i ∉ dirs w := fun hw => hi (sameDir.symm ▸ hw)
        have h : (baseOf u i - baseOf w i).val ≤ 0 := by
          simpa [native,hi,insideTile,Arc.contains,B,oneFaceBox,hn] using til i
        omega
    apply sub_eq_zero.mp
    exact Fin.ext off
  calc
    u = native (dirs u) (baseOf u) := (native_word u).symm
    _ = native (dirs w) (baseOf w) := by rw [sameDir,sameBase]
    _ = w := native_word w

private theorem faceCorner_in_oneFaceBox (hL : 5 ≤ L) (f : PhysicalFace (L := L))
    (v : Vertex L) (hv : corner f.val.shape v) (i : Axis) :
    (oneFaceBox hL (faceKey f.val) i).contains (v i) := by
  let w := faceKey f.val
  let I : Finset Axis := {f.val.first,f.val.second}
  have legalShape : legal (· ∈ I) f.val.shape := by
    simpa [I,legal,legalFace] using f.property
  obtain ⟨directions,shape⟩ := word_shape hL I f.val.shape legalShape
  change dirs w = I at directions
  change cellShape (· ∈ I) (baseOf w) = f.val.shape at shape
  have h := hv i
  rw [← shape] at h
  by_cases hi : i ∈ I
  · have hm : v i = baseOf w i ∨ v i = baseOf w i + 1 := by
      change v i = (cellShape (· ∈ I) (baseOf w) i).1 ∨
        v i = (cellShape (· ∈ I) (baseOf w) i).2 at h
      rcases le_total (baseOf w i) (baseOf w i+1) with order | order
      · simpa [cellShape,hi,min_eq_left order,max_eq_right order] using h
      · simpa [cellShape,hi,min_eq_right order,max_eq_left order,or_comm] using h
    change (v i-baseOf w i).val ≤ (if i ∈ dirs w then 1 else 0)
    rw [directions,ite_eq_left hi]
    rcases hm with he | he
    · simp [he]
    · rw [he,add_sub_cancel_left]
      change 1 % L ≤ 1
      exact Nat.mod_le _ _
  · have hm : v i = baseOf w i := by
      change v i = (cellShape (· ∈ I) (baseOf w) i).1 ∨
        v i = (cellShape (· ∈ I) (baseOf w) i).2 at h
      simpa [cellShape,hi] using h
    change (v i-baseOf w i).val ≤ (if i ∈ dirs w then 1 else 0)
    simp [hm]

theorem even_face_boundary_subset_empty_or_full (hL : 5 ≤ L) (f : PhysicalFace (L := L))
    (A : Finset (Bond L)) (sub : A ⊆ readBondSupport (boundaryFace f.val).support)
    (ev : even (graph L) (edgeBits A)) :
    A = ∅ ∨ A = readBondSupport (boundaryFace f.val).support := by
  let w := faceKey f.val
  let B := oneFaceBox hL w
  have loc : bondMaskChain A ∈ localChains B 1 := by
    apply bondMaskChain_local_of_endpoints hL _ (fun i => by
      change (if i ∈ dirs w then 1 else 0)+1 < L
      split <;> omega)
    intro e he
    have he' := (mem_readBondSupport _ _).mp (sub he)
    exact ⟨fun i => faceCorner_in_oneFaceBox hL f _ (boundary_corners _ he' _ (fun _ => .inl rfl)) i,
      fun i => faceCorner_in_oneFaceBox hL f _ (boundary_corners _ he' _ (fun _ => .inr rfl)) i⟩
  let c := cone B (bondMaskChain A)
  obtain ⟨lc,hc⟩ := box_exact B (by decide : 0 < 1) _ loc (bondMaskChain_closed A ev)
  change d 4 c = bondMaskChain A at hc
  have wdeg : degree w = 2 := (faceChain hL f).property (by simp [faceChain,w,atom])
  have hc' : c = c w • atom w := by
    ext u
    by_cases h : u = w
    · subst u
      simp [atom]
    · have hzero : c u = 0 := Finsupp.notMem_support_iff.mp (fun hSupport =>
        h (oneFaceBox_unique hL w u wdeg (lc hSupport).2 (lc hSupport).1))
      simp [hzero,atom,h]
  by_cases hz : c w = 0
  · left
    have he : c = 0 := by rw [hc',hz,zero_smul]
    have hm : bondMaskChain A = 0 := by rw [← hc,he,map_zero]
    have hs := congrArg Finsupp.support hm
    rw [bondMaskChain_support hL] at hs
    apply Finset.map_injective (physicalBondWord hL)
    simpa using hs
  · right
    have hOne := zmod_two_eq_one_of_ne_zero _ hz
    have he : c = atom w := by rw [hc',hOne,one_smul]
    have enc : bondMaskChain (readBondSupport (boundaryFace f.val).support) =
        recode edgeKey (boundaryFace f.val) := by
      unfold bondMaskChain
      rw [readBondSupport_eq_encoding _ (boundary_legal f.property),support_edgeChain]
    have hm : bondMaskChain A = bondMaskChain (readBondSupport (boundaryFace f.val).support) := by
      rw [← hc,he,enc]
      exact d_faceKey f.property
    have hs := congrArg Finsupp.support hm
    apply Finset.map_injective (physicalBondWord hL)
    rwa [bondMaskChain_support hL,bondMaskChain_support hL] at hs

private theorem old_boundary_bond_incident (s : EC L) (f : Face (Fin L)) (e : Bond L)
    (old : e.val ∈ s.support) (boundary : e.val ∈ (boundaryFace f).support) :
    e.val ∈ (faceIncidentRawChain s f).support := by
  rw [faceIncidentRawChain_support]
  let C := part meet s.support e.val
  have hC : C ∈ allParts meet s.support := Finset.mem_image_of_mem _ old
  have heC : e.val ∈ C := Finset.mem_filter.mpr ⟨old,.refl _⟩
  let v : Vertex L := fun i => (e.val.shape i).1
  have hv : corner e.val.shape v := fun _ => .inl rfl
  have hit : contact f.shape e.val.shape := ⟨v,boundary_corners f boundary v hv,hv⟩
  exact Finset.mem_biUnion.mpr ⟨C,Finset.mem_filter.mpr ⟨hC,e.val,heC,hit⟩,heC⟩

theorem nativeIntegerFilling_increment_zero_of_no_odd (hL : 5 ≤ L)
    (s : Syndrome (L := L)) (a : SingleFaceLabel L)
    (old : NativeIncidentLiftable hL a s) (new : NativeIncidentLiftable hL a (updateSyndrome hL a s))
    (card : (faceRemainderOddVertices hL a s).card = 0) :
    sectionIncrement hL (nativeIntegerFilling hL) s a = 0 := by
  let f := selectedPhysicalFace hL a
  let u := selectedRawSyndrome a.kind s
  let A := occupiedIncidentFaceEdges hL a s
  have ev : even (graph L) (edgeBits A) := by
    have h := incidentFaceRemainder_even_of_zero_odd hL a s card
    change (incident (graph L)).mulVecLin (edgeBits (incidentFaceRemainder hL a s)) = 0 at h
    rw [incidentFaceRemainder_boundary hL a s old] at h
    exact h
  rcases even_face_boundary_subset_empty_or_full hL f A Finset.inter_subset_right ev with hA | hA
  · apply nativeIntegerFilling_increment_zero_of_incident_face_boundary_empty hL s a old new
    apply Finset.disjoint_left.mpr
    intro e hS hF
    let b : Bond L := ⟨e,boundary_legal f.property e hF⟩
    have hm : b ∈ A := Finset.mem_inter.mpr
      ⟨(mem_readBondSupport _ _).mpr (old_boundary_bond_incident u f.val b hS hF),
        (mem_readBondSupport _ _).mpr hF⟩
    rw [hA] at hm
    exact Finset.notMem_empty _ hm
  · apply nativeIntegerFilling_increment_zero_of_incident_face_boundary_full hL s a old new
    intro e he
    let b : Bond L := ⟨e,boundary_legal f.property e he⟩
    have hm : b ∈ A := hA.symm ▸ (mem_readBondSupport _ _).mpr he
    exact faceIncidentRawChain_support_subset u f.val
      ((mem_readBondSupport _ _).mp (Finset.mem_inter.mp hm).1)

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.NativeProtectionIncidentZeroOdd

-- P1 SOURCE PaperA.NativeProtectionIntegerCommonChart block
/-
module

public import PaperA.NativeProtectionIntegerGauge

/-! If the full selected support is liftable, a single consistent chart
computes the sum of all its actual component filling classes. -/

@[expose] public section
namespace PaperA.CompletePauliLift
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.Cubical.Grid PaperA.Components
open PaperA.FK PaperA.FK.Torus PaperA.FK.Torus.IsingGeometry PaperA.Ising PaperA.Ising.StaticWinding
open PaperA.PauliQuotient PaperA.Relay PaperA.Relay.Scan PaperA.ThermalFrame PaperA.ThermalFrameBridge

variable {L P : ℕ} [NeZero L] [NeZero P]

theorem r1bIntegerComponentClass_eq_chart (hL : 5 ≤ L) (hP : 5 ≤ P) (period : L ∣ P)
    {s : EC L} (hs : FillableSector s) {C : Finset (Edge (Fin L))}
    (hC : C ∈ allParts meet s.support) {sheets : Vertex L → Axis → ℤ}
    (chart : IntegerLiftChart sheets P) (valid : ConsistentBondLift (readBondSupport C) sheets) :
    r1bIntegerComponentClass hL C =
      sectorClass (reduceTwoChain (L := L)
        (integerLiftFilling hL hP chart valid (rawComponent_bondEven hs hC))) := by
  let liftable : RawComponentLiftable C := ⟨sheets,valid⟩
  rw [r1bIntegerComponentClass_of_part hL hs hC liftable]
  obtain ⟨r,reach⟩ := raw_component_has_bond_root s hs C hC
  let : NeZero (integerLiftChart_exists hL liftable.choose).choose :=
    ⟨by have hp := (integerLiftChart_exists hL liftable.choose).choose_spec.1; omega⟩
  unfold rawIntegerComponentClass rootedIntegerFillingRepresentative
  exact integerLiftFilling_class_eq_of_root hL _ hP
    (integerLiftChart_exists hL liftable.choose).choose_spec.2.1 period
    _ chart liftable.choose_spec valid r reach (rawComponent_bondEven hs hC)

private theorem readBondSupport_subset {C T : Finset (Edge (Fin L))} (h : C ⊆ T) :
    readBondSupport C ⊆ readBondSupport T :=
  fun e he => (mem_readBondSupport _ _).mpr (h ((mem_readBondSupport _ _).mp he))

theorem liftableRawComponents_eq_all_of_liftable {s : EC L} {sheets : Vertex L → Axis → ℤ}
    (valid : ConsistentBondLift (readBondSupport s.support) sheets) :
    liftableRawComponents s = allParts meet s.support := by
  apply Finset.filter_eq_self.mpr
  intro C hC
  have sub : C ⊆ s.support := by
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hC
    exact Finset.filter_subset _ _
  exact ⟨sheets,fun e he => valid e (readBondSupport_subset sub he)⟩

theorem nonliftableRawResidual_eq_zero_of_liftable {s : EC L} {sheets : Vertex L → Axis → ℤ}
    (valid : ConsistentBondLift (readBondSupport s.support) sheets) :
    nonliftableRawResidual s = 0 := by
  let : DecidableEq (Edge (Fin L)) := @LinearOrder.toDecidableEq _ physicalEdgeOrder
  unfold nonliftableRawResidual
  rw [liftableRawComponents_eq_all_of_liftable valid,Finset.sdiff_self]
  simp [componentGroupChain]

private def liftedRawBondWeight {sheets : Vertex L → Axis → ℤ}
    (chart : IntegerLiftChart sheets P) (e : Edge (Fin L)) : Chain (Word P 4) :=
  if h : legalEdge e then
    atom (native {(bondAnchor (⟨e,h⟩ : Bond L)).1}
      (integerLiftVertex chart (bondAnchor (⟨e,h⟩ : Bond L)).2))
  else 0

private theorem integerLiftedChain_readRaw_sum {sheets : Vertex L → Axis → ℤ}
    (chart : IntegerLiftChart sheets P) (C : Finset (Edge (Fin L)))
    (legal : ∀ e ∈ C, legalEdge e) :
    integerLiftedChain chart (readBondSupport C) = ∑ e ∈ C, liftedRawBondWeight chart e := by
  unfold integerLiftedChain
  conv_rhs => rw [← readBondSupport_projects C legal,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro e he
  simp only [liftedRawBondWeight,dite_eq_left e.property,Function.Embedding.coeFn_mk]

theorem sum_component_integerLiftedChains (s : EC L) (hs : FillableSector s)
    {sheets : Vertex L → Axis → ℤ} (chart : IntegerLiftChart sheets P) :
    (∑ C ∈ allParts meet s.support, integerLiftedChain chart (readBondSupport C)) =
      integerLiftedChain chart (readBondSupport s.support) := by
  rw [integerLiftedChain_readRaw_sum chart _ (fillable_sector_geometry hs).1,
    ← sum_parts meet s.support (liftedRawBondWeight chart)]
  apply Finset.sum_congr rfl
  intro C hc
  exact integerLiftedChain_readRaw_sum chart C (rawComponent_legal hs hc)

theorem readBondSupport_even (s : EC L) (hs : FillableSector s) :
    even (graph L) (edgeBits (readBondSupport s.support)) :=
  (even_iff _).mpr (by
    rw [readBondSupport_eq_encoding _ (fillable_sector_geometry hs).1,support_edgeChain]
    exact (fillable_sector_geometry hs).2)

theorem sum_r1bIntegerComponentClass_eq_common_chart (hL : 5 ≤ L) (hP : 5 ≤ P) (period : L ∣ P)
    (s : EC L) (hs : FillableSector s) {sheets : Vertex L → Axis → ℤ}
    (chart : IntegerLiftChart sheets P)
    (valid : ConsistentBondLift (readBondSupport s.support) sheets) :
    (∑ C ∈ liftableRawComponents s, r1bIntegerComponentClass hL C) =
      sectorClass (reduceTwoChain (L := L)
        (integerLiftFilling hL hP chart valid (readBondSupport_even s hs))) := by
  let T := allParts meet s.support
  let G := integerLiftFilling hL hP chart valid (readBondSupport_even s hs)
  let hSub (C : Finset (Edge (Fin L))) (hC : C ∈ T) : readBondSupport C ⊆ readBondSupport s.support :=
    readBondSupport_subset (by
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hC
      exact Finset.filter_subset _ _)
  let each (C : Finset (Edge (Fin L))) (hC : C ∈ T) :=
    integerLiftFilling hL hP chart (fun e he => valid e (hSub C hC he)) (rawComponent_bondEven hs hC)
  let F (C : Finset (Edge (Fin L))) : TwoChain P := if hC : C ∈ T then each C hC else 0
  have sumLocal : (∑ C ∈ T, F C).val ∈ localChains (integerLiftBox hP) 2 := by
    change (grade 2).subtype (∑ C ∈ T, F C) ∈ _
    rw [map_sum]
    apply Submodule.sum_mem
    intro C hc
    simp only [F,dite_eq_left hc]
    exact (integerLiftFilling_spec hL hP chart
      (fun e he => valid e (hSub C hc he)) (rawComponent_bondEven hs hc)).1
  have sumBoundary : d 4 (∑ C ∈ T, F C).val = d 4 G.val := by
    change d 4 ((grade 2).subtype (∑ C ∈ T, F C)) = _
    rw [map_sum,map_sum,(integerLiftFilling_spec hL hP chart valid (readBondSupport_even s hs)).2,
      ← sum_component_integerLiftedChains s hs chart]
    apply Finset.sum_congr rfl
    intro C hc
    simp only [F,dite_eq_left hc]
    exact (integerLiftFilling_spec hL hP chart
      (fun e he => valid e (hSub C hc he)) (rawComponent_bondEven hs hc)).2
  have same := reduced_local_fillings_class_eq (L := L) period (integerLiftBox hP)
    (∑ C ∈ T, F C) G sumLocal
    (integerLiftFilling_spec hL hP chart valid (readBondSupport_even s hs)).1 sumBoundary
  unfold sectorClass at same
  rw [map_sum,map_sum] at same
  rw [liftableRawComponents_eq_all_of_liftable valid]
  refine Eq.trans ?_ same
  apply Finset.sum_congr rfl
  intro C hc
  have hcT : C ∈ T := hc
  rw [show F C = each C hcT from dite_eq_left hcT]
  exact r1bIntegerComponentClass_eq_chart hL hP period hs hc chart
    (fun e he => valid e (hSub C hc he))

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.NativeProtectionIntegerCommonChart

-- P1 SOURCE PaperA.NativeProtectionPaperSectionAgreement block
/-
module

public import PaperA.NativeProtectionBondParts
public import PaperA.NativeProtectionIntegerGaugeFormula
public import PaperA.NativeProtectionIntegerCommonChart
public import PaperA.RelayProjectedCommonChart
public import PaperA.RelayPaperFillingField

/-! The decoder-edge formulation used for physical protection and the
bond formulation used for relay geometry define the same auxiliary
section on the full physical syndrome space. -/

@[expose] public section
namespace PaperA.CompletePauliLift
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.Cubical.Grid PaperA.Components
open PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus PaperA.Ising.StaticWinding
open PaperA.PauliQuotient PaperA.ThermalFrame PaperA.ThermalFrameBridge PaperA.LogicalFiber
open PaperA.Relay PaperA.Relay.Scan PaperA.Relay.Exchange PaperA.Relay.Current

variable {L : ℕ} [NeZero L]

theorem readBondSupport_image_liftableRawComponents (s : EC L) (hs : FillableSector s) :
    (liftableRawComponents s).image readBondSupport = integerLiftableParts (readBondSupport s.support) := by
  have all := readBondSupport_component_image s.support (fillable_sector_geometry hs).1
  ext C
  constructor
  · intro hm
    obtain ⟨D,hd,rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨hp,hl⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr ⟨all ▸ Finset.mem_image_of_mem _ hp,hl⟩
  · intro hm
    obtain ⟨hp,hl⟩ := Finset.mem_filter.mp hm
    obtain ⟨D,hd,rfl⟩ := Finset.mem_image.mp (all.symm ▸ hp)
    exact Finset.mem_image.mpr ⟨D,Finset.mem_filter.mpr ⟨hd,hl⟩,rfl⟩

theorem encoded_nonliftableResidual_eq_raw (s : EC L) (hs : FillableSector s) :
    edgeEncoding (nonliftableResidual (readBondSupport s.support)) = nonliftableRawResidual s := by
  let bondEquality : DecidableEq (Bond L) := inferInstance
  let : DecidableEq (Edge (Fin L)) := @LinearOrder.toDecidableEq _ physicalEdgeOrder
  let : DecidableEq (Bond L) := bondEquality
  let T := allParts meet s.support
  let U := liftableRawComponents s
  have sub : U ⊆ T := Finset.filter_subset _ _
  have image : (T \ U).image readBondSupport =
      allParts (Adjacent (graph L)) (readBondSupport s.support) \ integerLiftableParts (readBondSupport s.support) := by
    rw [Finset.image_sdiff_of_injOn (readBondSupport_injOn_rawParts s hs) sub]
    rw [show T.image readBondSupport = _ from readBondSupport_component_image _ (fillable_sector_geometry hs).1,
      show U.image readBondSupport = _ from readBondSupport_image_liftableRawComponents s hs]
  unfold nonliftableResidual
  rw [← image,map_sum,Finset.sum_image]
  · unfold nonliftableRawResidual componentGroupChain
    apply Finset.sum_congr rfl
    intro C hc
    exact readBondSupport_eq_encoding C (rawComponent_legal hs (Finset.mem_sdiff.mp hc).1)
  · intro C hC D hD hEq
    exact readBondSupport_injOn_rawParts s hs (Finset.mem_sdiff.mp hC).1
      (Finset.mem_sdiff.mp hD).1 hEq

theorem r1bIntegerComponentClass_eq_projectedPart (hL : 5 ≤ L) (s : EC L) (hs : FillableSector s)
    {C : Finset (Edge (Fin L))} (hC : C ∈ liftableRawComponents s) :
    r1bIntegerComponentClass hL C =
      integerLiftablePartClass hL (readBondSupport s.support) (readBondSupport_even s hs) (readBondSupport C) := by
  have mem : readBondSupport C ∈ integerLiftableParts (readBondSupport s.support) :=
    readBondSupport_image_liftableRawComponents s hs ▸ Finset.mem_image_of_mem _ hC
  obtain ⟨hp,sheets,valid⟩ := (show C ∈ (allParts meet s.support).filter RawComponentLiftable from hC)
    |> Finset.mem_filter.mp
  obtain ⟨P,hP,period,⟨chart⟩⟩ := integerLiftChart_exists hL sheets
  let : NeZero P := ⟨by omega⟩
  rw [r1bIntegerComponentClass_eq_chart hL hP period hs hp chart valid,
    integerLiftablePartClass,dite_eq_left mem]
  symm
  exact projectedComponentClass_eq_commonChart hL hP period _ _ _ chart valid

theorem r1bIntegerComponentClass_sum_eq_projectedParts (hL : 5 ≤ L) (s : EC L) (hs : FillableSector s) :
    (∑ C ∈ liftableRawComponents s, r1bIntegerComponentClass hL C) =
      ∑ C ∈ integerLiftableParts (readBondSupport s.support),
        integerLiftablePartClass hL (readBondSupport s.support) (readBondSupport_even s hs) C := by
  rw [← readBondSupport_image_liftableRawComponents s hs,Finset.sum_image]
  · exact Finset.sum_congr rfl fun _ hc => r1bIntegerComponentClass_eq_projectedPart hL s hs hc
  · intro C hC D hD hEq
    exact readBondSupport_injOn_rawParts s hs (Finset.mem_filter.mp hC).1
      (Finset.mem_filter.mp hD).1 hEq

theorem integerLiftFillingSector_readPhysical (hL : 5 ≤ L) (ord : LinearOrder (Face (Fin L)))
    (s : EC L) (hs : FillableSector s) (hr : FillableSector (nonliftableRawResidual s)) :
    integerLiftFillingSector hL ord (readPhysicalSector s hs) =
      orderedR1BSectorClass hL ord (nonliftableRawResidual s) hr +
        ∑ C ∈ liftableRawComponents s, r1bIntegerComponentClass hL C := by
  have occ : edgeSupport (readPhysicalSector s hs).val = readBondSupport s.support := by
    ext e
    rw [mem_edgeSupport,mem_readBondSupport,Finsupp.mem_support_iff]
    rfl
  have eq := encoded_nonliftableResidual_eq_raw s hs
  have residual (u v : EC L) (hu : FillableSector u) (hv : FillableSector v) (e : u = v) :
      orderedR1BSectorClass hL ord u hu = orderedR1BSectorClass hL ord v hv := by
    subst v
    rfl
  unfold integerLiftFillingSector
  simp only [occ]
  rw [residual _ _ _ hr eq,r1bIntegerComponentClass_sum_eq_projectedParts hL s hs]

theorem nativeIntegerFilling_eq_integerLiftFillingSection (hL : 5 ≤ L) :
    nativeIntegerFilling hL = integerLiftFillingSection hL := by
  funext s
  apply Subtype.ext
  rw [nativeIntegerFilling_residual_plus_components]
  let r := nativeIntegerResidualSyndrome hL s
  apply Prod.ext
  · change orderedR1BSectorClass hL physicalFaceOrder (nonliftableRawResidual s.val.1) r.property.1 +
      (∑ C ∈ liftableRawComponents s.val.1, r1bIntegerComponentClass hL C) =
      integerLiftFillingSector hL physicalFaceOrder (readPhysicalSector s.val.1 s.property.1)
    exact (integerLiftFillingSector_readPhysical hL _ _ _ _).symm
  · change orderedR1BSectorClass hL (dualOrderWith physicalFaceOrder hL)
      (nonliftableRawResidual s.val.2) r.property.2 +
      (∑ C ∈ liftableRawComponents s.val.2, r1bIntegerComponentClass hL C) =
      integerLiftFillingSector hL (dualOrderWith physicalFaceOrder hL) (readPhysicalSector s.val.2 s.property.2)
    exact (integerLiftFillingSector_readPhysical hL _ _ _ _).symm

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.NativeProtectionPaperSectionAgreement

-- P1 SOURCE PaperA.NativeWarmSourceReadout block
/-
module

public import PaperA.NativeWarmSourcePosterior
public import PaperA.NativeProtectionExactError
public import PaperA.GibbsRegionalLifetime

/-! The maximum posterior bound and fixed physical readout of Appendix H.1. -/

@[expose] public section
namespace PaperA.CompletePauliLift
noncomputable section

open scoped BigOperators Classical Matrix ENNReal
open Matrix PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.NativePauli PaperA.NativeDavies PaperA.PauliQuotient PaperA.LogicalFiber
open PaperA.NativeCheckAlgebra
open PaperA.DiamondNorm

variable {L : ℕ} [NeZero L]

/-- A maximizing label in each physical syndrome fiber. -/
def warmSourceBestLabel (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (r : Rates L) (origin : Syndrome (L := L) → PauliClass L)
    (ho : ∀ s, syndrome hL (origin s) = s) (t : ℝ) (s : Syndrome (L := L)) :
    SyndromeFiber hL s :=
  (Finset.exists_max_image Finset.univ
    (fun x : SyndromeFiber hL s => warmSourcePosterior hL wX wZ r origin t x.val)
    ⟨⟨origin s, ho s⟩, Finset.mem_univ _⟩).choose

theorem warmSourceBestLabel_max (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (r : Rates L) (origin : Syndrome (L := L) → PauliClass L)
    (ho : ∀ s, syndrome hL (origin s) = s) (t : ℝ) (s : Syndrome (L := L))
    (x : SyndromeFiber hL s) :
    warmSourcePosterior hL wX wZ r origin t x.val ≤
      warmSourcePosterior hL wX wZ r origin t (warmSourceBestLabel hL wX wZ r origin ho t s).val :=
  (Finset.exists_max_image Finset.univ
    (fun y : SyndromeFiber hL s => warmSourcePosterior hL wX wZ r origin t y.val)
    ⟨⟨origin s, ho s⟩, Finset.mem_univ _⟩).choose_spec.2 x (Finset.mem_univ x)

/-- Gibbs average of the maximum of the posterior in each syndrome. -/
def warmSourceGuessMass (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (r : Rates L) (origin : Syndrome (L := L) → PauliClass L)
    (ho : ∀ s, syndrome hL (origin s) = s) (t : ℝ) : ℝ :=
  ∑ s, syndromeGibbsWeight wX wZ s *
    warmSourcePosterior hL wX wZ r origin t (warmSourceBestLabel hL wX wZ r origin ho t s).val

private theorem centered_component_le {I : Type*} [Fintype I] (hcard : Fintype.card I = 4096)
    (u : I → ℝ) (hu : ∑ i, u i = 0) (j : I) :
    u j ≤ Real.sqrt (4095 / 4096) * Real.sqrt (∑ i, (u i)^2) := by
  let e (i : I) : ℝ := if i = j then 1 else 0
  let a (i : I) := e i - 1/4096
  have he : ∑ i, e i = 1 := by simp [e]
  have heu : ∑ i, e i * u i = u j := by simp [e, ite_mul]
  have he2 (i : I) : e i ^ 2 = e i := by by_cases h : i = j <;> simp [e, h]
  have ha (i : I) : a i ^ 2 = e i - (2/4096)*e i + (1/4096)^2 := by
    calc
      a i ^ 2 = e i ^ 2 - (2/4096)*e i + (1/4096)^2 := by unfold a; ring
      _ = _ := by rw [he2]
  have norm_a : ∑ i, a i ^ 2 = 4095 / 4096 := by
    simp only [ha, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, he, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
    norm_num
  have pairing : ∑ i, a i * u i = u j := by
    simp only [a, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, heu, hu, mul_zero, sub_zero]
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ a u
  rwa [pairing, norm_a] at h

theorem warmSourceResponse_nonneg (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (r : Rates L) (hkms : ∀ a ω, r a (-ω) = Real.exp (-ω) * r a ω)
    (origin : Syndrome (L := L) → PauliClass L) (t : ℝ) :
    0 ≤ warmSourceResponse hL wX wZ r origin t := by
  rw [show t = 2 * (t/2) by ring, warmSourceResponse_double hL wX wZ r hkms]
  apply div_nonneg _ (by norm_num)
  exact Finset.sum_nonneg fun x _ => mul_nonneg (weight_pos hL wX wZ x).le (sq_nonneg _)

/-- The sharp conversion from the posterior collision identity to the
success probability of the maximum-posterior rule. -/
theorem warmSourceGuessMass_bounds (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (r : Rates L) (hkms : ∀ a ω, r a (-ω) = Real.exp (-ω) * r a ω)
    (origin : Syndrome (L := L) → PauliClass L) (ho : ∀ s, syndrome hL (origin s) = s)
    (t : ℝ) :
    1/4096 + (4095/4096 : ℝ)*warmSourceResponse hL wX wZ r origin t ≤
      warmSourceGuessMass hL wX wZ r origin ho t ∧
    warmSourceGuessMass hL wX wZ r origin ho t ≤
      1/4096 + (4095/4096 : ℝ)*Real.sqrt (warmSourceResponse hL wX wZ r origin (2*t)) := by
  let π := syndromeGibbsWeight wX wZ
  let q := warmSourcePosterior hL wX wZ r origin t
  let j := warmSourceBestLabel hL wX wZ r origin ho t
  let b := (4095/4096 : ℝ)
  let C (s : Syndrome (L := L)) := ∑ x : SyndromeFiber hL s, (q x.val - 1/4096)^2
  have hπ (s : Syndrome (L := L)) : 0 ≤ π s := (syndromeGibbsLaw wX wZ).weight_nonneg s
  have hπsum : ∑ s, π s = 1 := (syndromeGibbsLaw wX wZ).normalized
  have hC (s : Syndrome (L := L)) : 0 ≤ C s := Finset.sum_nonneg fun _ _ => sq_nonneg _
  constructor
  · rw [← warmSourcePosterior_fixed_label hL wX wZ r origin ho t]
    exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
      (warmSourceBestLabel_max hL wX wZ r origin ho t s ⟨origin s, ho s⟩) (hπ s)
  · have component (s : Syndrome (L := L)) : q (j s).val ≤ 1/4096 + Real.sqrt b * Real.sqrt (C s) := by
      have hcard : Fintype.card (SyndromeFiber hL s) = 4096 :=
        Nat.card_eq_fintype_card.symm.trans (syndromeFiber_card hL s)
      have hzero : (∑ x : SyndromeFiber hL s, (q x.val - 1/4096)) = 0 := by
        rw [Finset.sum_sub_distrib, show (∑ x : SyndromeFiber hL s, q x.val) = 1 from
          warmSourcePosterior_sum_fiber hL wX wZ r origin ho t s,
          Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
        norm_num
      have h := centered_component_le hcard (fun x : SyndromeFiber hL s => q x.val - 1/4096) hzero (j s)
      change q (j s).val - 1/4096 ≤ Real.sqrt b * Real.sqrt (C s) at h
      linarith
    have weighted (s : Syndrome (L := L)) :
        Real.sqrt (π s) * (Real.sqrt (π s) * Real.sqrt (C s)) = π s * Real.sqrt (C s) := by
      rw [← mul_assoc, Real.mul_self_sqrt (hπ s)]
    have weighted_sq (s : Syndrome (L := L)) :
        (Real.sqrt (π s) * Real.sqrt (C s))^2 = π s * C s := by
      rw [mul_pow, Real.sq_sqrt (hπ s), Real.sq_sqrt (hC s)]
    have avg := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun s => Real.sqrt (π s)) (fun s => Real.sqrt (π s) * Real.sqrt (C s))
    simp only [weighted, Real.sq_sqrt (hπ _), weighted_sq, hπsum, Real.sqrt_one, one_mul] at avg
    change (∑ s, π s * q (j s).val) ≤
      1/4096 + b * Real.sqrt (warmSourceResponse hL wX wZ r origin (2*t))
    calc
      _ ≤ ∑ s, π s * (1/4096 + Real.sqrt b * Real.sqrt (C s)) :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (component s) (hπ s)
      _ = 1/4096 + Real.sqrt b * (∑ s, π s * Real.sqrt (C s)) := by
        simp_rw [mul_add, mul_left_comm _ (Real.sqrt b), Finset.sum_add_distrib,
          ← Finset.sum_mul, ← Finset.mul_sum, hπsum, one_mul]
      _ ≤ 1/4096 + Real.sqrt b * Real.sqrt (∑ s, π s * C s) :=
        add_le_add_right (mul_le_mul_of_nonneg_left avg (Real.sqrt_nonneg b)) _
      _ = _ := by
        rw [show (∑ s, π s * C s) = b * warmSourceResponse hL wX wZ r origin (2*t) from
          warmSourcePosterior_collision hL wX wZ r hkms origin t,
          Real.sqrt_mul (show 0 ≤ b by norm_num [b]), ← mul_assoc,
          Real.mul_self_sqrt (show 0 ≤ b by norm_num [b])]

theorem warmLaw_eq_syndromePosterior (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (r : Rates L) (hkms : ∀ a ω, r a (-ω) = Real.exp (-ω) * r a ω)
    (origin : Syndrome (L := L) → PauliClass L) (ho : ∀ s, syndrome hL (origin s) = s)
    (t : ℝ) (x : PauliClass L) :
    warmLaw hL wX wZ r origin t x =
      syndromeGibbsWeight wX wZ (syndrome hL x) * warmSourcePosterior hL wX wZ r origin t x := by
  have h := warmLaw_sub_weight_eq_evolve hL wX wZ r hkms origin ho t x
  rw [weight] at h
  unfold warmSourcePosterior
  linarith

theorem warmLogicalErrorMass_eq_response (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (r : Rates L) (hkms : ∀ a ω, r a (-ω) = Real.exp (-ω) * r a ω)
    (hr : ∀ a ω, 0 ≤ r a ω) (R : R1BData (L := L)) (t : ℝ) (ht : 0 ≤ t) :
    warmLogicalErrorMass hL wX wZ r R t =
      (4095/4096 : ℝ) * (1 - warmSourceResponse hL wX wZ r (correctionOrigin hL R) t) := by
  let origin := correctionOrigin hL R
  let q := warmSourcePosterior hL wX wZ r origin t
  let μ := warmLaw hL wX wZ r origin t
  have ho : ∀ s, syndrome hL (origin s) = s := syndrome_correctionOrigin hL R
  have hp (s : Syndrome (L := L)) :
      μ (origin s) = syndromeGibbsWeight wX wZ s * q (origin s) := by
    change warmLaw hL wX wZ r origin t (origin s) = _
    rw [warmLaw_eq_syndromePosterior hL wX wZ r hkms origin ho, ho s]
  let keep (x : PauliClass L) := if x = origin (syndrome hL x) then μ x else 0
  have hkeep : (∑ x, keep x) = ∑ s, μ (origin s) := by
    rw [← Finset.sum_fiberwise Finset.univ (syndrome hL)]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.sum_subtype (p := fun x => syndrome hL x = s)
      (F := inferInstanceAs (Fintype (SyndromeFiber hL s))) _ (by simp)]
    let o : SyndromeFiber hL s := ⟨origin s, ho s⟩
    rw [Finset.sum_eq_single o]
    · change (if o.val = origin (syndrome hL o.val) then μ o.val else 0) = _
      rw [o.property, ite_eq_left (show o.val = origin s from rfl)]
    · intro x _ ne
      have hne : x.val ≠ origin s := fun h => ne (Subtype.ext h)
      change (if x.val = origin (syndrome hL x.val) then μ x.val else 0) = _
      rw [x.property, ite_eq_right hne]
    · simp
  have total : warmLogicalErrorMass hL wX wZ r R t + (∑ x, keep x) = 1 := by
    unfold warmLogicalErrorMass
    rw [← Finset.sum_add_distrib, ← (warmLaw_probability hL wX wZ r hr origin t ht).2]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : originalLogicalError hL R x
    · have h' : x ≠ origin (syndrome hL x) := h
      rw [ite_eq_left h, show keep x = 0 by unfold keep; rw [ite_eq_right h'], add_zero]
    · have h' : x = origin (syndrome hL x) := not_ne_iff.mp h
      rw [ite_eq_right h, show keep x = μ x by unfold keep; rw [ite_eq_left h'], zero_add]
  rw [hkeep, Finset.sum_congr rfl (fun s _ => hp s),
    show (∑ s, syndromeGibbsWeight wX wZ s * q (origin s)) = _ from
      warmSourcePosterior_fixed_label hL wX wZ r origin ho t] at total
  linarith

/-- The exact fixed-decoder diamond error in the original thermal frame. -/
theorem native_prescribed_error_eq_warmSourceResponse (hL : 5 ≤ L)
    (wX wZ : Edge (Fin L) → ℝ) (r : Rates L)
    (hkms : ∀ a ω, r a (-ω) = Real.exp (-ω) * r a ω) (hr : ∀ a ω, 0 ≤ r a ω)
    (HLS : NativeOperator L) (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS)
    (R : R1BData (L := L)) (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : nativeSyndromeProjector hL zeroSyndrome * V = V)
    (t : ℝ) (ht : 0 ≤ t) :
    diamondNorm ((nativePrescribedRecovery hL R V hV hCode).val.comp
        (encodedEvolution hL wX wZ r HLS R V t) - LinearMap.id) =
      (4095/2048 : ℝ) * (1 - warmSourceResponse hL wX wZ r (correctionOrigin hL R) t) := by
  rw [native_prescribed_error_eq_twice_logical_mass hL wX wZ r hr HLS ha hs R V hV hCode t ht,
    warmLogicalErrorMass_eq_response hL wX wZ r hkms hr R t ht]
  ring

/-- The lifetime comparison uses the full initial interval and retains infinity. -/
theorem warmSource_lifetime_compare (F fixed opt : ℝ → ℝ) (c ε : ℝ)
    (hε : 0 < ε) (hεc : ε < c)
    (hF : ∀ t ≥ 0, 0 ≤ F t) (hfixed : ∀ t ≥ 0, fixed t = c * (1 - F t))
    (hupper : ∀ t ≥ 0, opt t ≤ fixed t)
    (hlower : ∀ t ≥ 0, c * (1 - Real.sqrt (F (2*t))) ≤ opt t) :
    PaperA.Targets.lifetime fixed ε ≤ PaperA.Targets.lifetime opt ε ∧
    PaperA.Targets.lifetime opt ε ≤
      (1/2 : ℝ≥0∞) * PaperA.Targets.lifetime fixed (2*ε - ε^2/c) := by
  have hc : 0 < c := hε.trans hεc
  constructor
  · unfold PaperA.Targets.lifetime at *
    refine iSup_le fun T => iSup_le fun hT => iSup_le fun hvalid => ?_
    exact le_iSup_of_le T (le_iSup_of_le hT (le_iSup_of_le
      (fun t ht => (hupper t ht.1).trans (hvalid t ht)) le_rfl))
  · conv_lhs => unfold PaperA.Targets.lifetime
    refine iSup_le fun T => iSup_le fun hT => iSup_le fun hvalid => ?_
    have h2T : 0 ≤ 2*T := by positivity
    have hinterval (t : ℝ) (ht : t ∈ Set.Icc 0 (2*T)) : fixed t ≤ 2*ε - ε^2/c := by
      have hhalf : t/2 ∈ Set.Icc 0 T := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hroot := (hlower (t/2) hhalf.1).trans (hvalid (t/2) hhalf)
      rw [show 2*(t/2) = t by ring] at hroot
      have hle : 1 - ε/c ≤ Real.sqrt (F t) := by
        have hquot := (le_div_iff₀ hc).2 (show (1 - Real.sqrt (F t))*c ≤ ε by simpa [mul_comm] using hroot)
        linarith
      have hnonneg : 0 ≤ 1 - ε/c := sub_nonneg.mpr ((div_le_iff₀ hc).2 (by simpa using hεc.le))
      have hsquare := pow_le_pow_left₀ hnonneg hle 2
      rw [Real.sq_sqrt (hF t ht.1)] at hsquare
      calc
        fixed t = c * (1 - F t) := hfixed t ht.1
        _ ≤ c * (1 - (1 - ε/c)^2) := mul_le_mul_of_nonneg_left (sub_le_sub_left hsquare 1) hc.le
        _ = 2*ε - ε^2/c := by field_simp; ring
    have htime := PaperA.GibbsRegional.lifetime_lower_of_interval_bound fixed (2*ε - ε^2/c) (2*T) h2T hinterval
    calc
      ENNReal.ofReal T = (1/2 : ℝ≥0∞) * ENNReal.ofReal (2*T) := by
        rw [show (1/2 : ℝ≥0∞) = ENNReal.ofReal (1/2) by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num,
          ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        ring
      _ ≤ _ := by gcongr

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.NativeWarmSourceReadout

-- P1 SOURCE PaperA.RelayDecoderSignedResponse block
/-
module

public import PaperA.RelaySignedSpectral
public import PaperA.RelaySourceGauge
public import PaperA.RelaySourceResolvent

/-! The vanishing average signed correlation at the intended cold
deadline, using the canonical decoder gauge. -/

@[expose] public section
namespace PaperA.Relay
noncomputable section
open scoped Classical Topology BigOperators
open Filter PaperA.FK PaperA.Ising PaperA.Ising.Xi PaperA.Ising.StaticWinding
open PaperA.LogicalFiber PaperA.LogicalSignDecomposition PaperA.ThermalDynamics
open PaperA.ThermalFrameBridge PaperA.LowTemperature PaperA.CompletePauliLift
open PaperA.Relay.Scan PaperA.FiniteChainEvolution

def nativeDecoderSignedCorrelationAverage {L : ℕ} [NeZero L] (hL : 5 ≤ L)
    (w t : ℝ) (R : SingleFaceKMSRates (L := L)) : ℝ :=
  let : Fintype (logicalKernel hL →ₗ[Bit] Bit) :=
    Fintype.ofEquiv _ ((logicalMembraneBasis hL).constr Bit).toEquiv
  let D := correctionRepresentative hL (canonicalR1BFullData hL)
  (1/4095 : ℝ) * ∑ χ : {χ : logicalKernel hL →ₗ[Bit] Bit // χ ≠ 0},
    let M := nativeKMSSignedSystem hL (fun _ => w) (fun _ => w) D χ.val R
    M.dot (fun _ => 1) (evolve M.laplacian.toMatrix' (-t) (fun _ => 1))

set_option maxHeartbeats 900000 in
theorem native_decoder_signed_correlation_average_tendsto_zero (F : NativeLowTemperatureFamily)
    {w δ γ g : ℝ} (cold : plusCriticalPenalty < w) (hδ : 0 < δ) (hγ : 0 < γ) (hg : 0 < g)
    (floor : ∀ L [NeZero L] (hL : 5 ≤ L), NativeHomogeneousBathFloor hL (F w L hL) w g) :
    let hw := (paper_ordered_coupling cold).1
    let μ := nativeAxialMass (Real.exp_pos (-w)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le))
    let ζ (L : ℕ) := γ * Real.exp (-(2*μ+δ)*(L : ℝ))
    Tendsto (fun L : ℕ => if hL : 5 ≤ L then
      let : NeZero L := ⟨by omega⟩
      nativeDecoderSignedCorrelationAverage hL w (ζ L)⁻¹ (F w L hL).rates
    else 0) atTop (𝓝 0) := by
  intro hw μ ζ
  obtain ⟨C, _, c, _, mismatchSmall, mismatchBound⟩ :=
    eventually_native_relay_r1b_gauge_distance_sq cold
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have part : 0 < ε/8 := by positivity
  filter_upwards [native_relay_source_resolvent_tends_zero cold hδ hγ hg (ε/8) part,
    mismatchBound, (tendsto_order.mp mismatchSmall).2 (ε/8) part,
    eventually_ge_atTop (5 : ℕ)] with L resolvent mismatch small hL
  let : NeZero L := ⟨by omega⟩
  let : Fintype (logicalKernel hL →ₗ[Bit] Bit) :=
    Fintype.ofEquiv _ ((logicalMembraneBasis hL).constr Bit).toEquiv
  let Ξ := {χ : logicalKernel hL →ₗ[Bit] Bit // χ ≠ 0}
  let R := (F w L hL).rates
  let D := correctionRepresentative hL (canonicalR1BFullData hL)
  let K := integerLiftFillingSection hL
  have hζ : 0 < ζ L := mul_pos hγ (Real.exp_pos _)
  let value (χ : Ξ) :=
    let M := nativeKMSSignedSystem hL (fun _ => w) (fun _ => w) D χ.val R
    M.dot (fun _ => 1) (evolve M.laplacian.toMatrix' (-(ζ L)⁻¹) (fun _ => 1))
  have pointwise (χ : Ξ) : 0 ≤ value χ ∧ value χ ≤ ε/2 := by
    let M := nativeKMSSignedSystem hL (fun _ => w) (fun _ => w) K χ.val R
    let b := sectionGaugeSign hL D K χ.val
    have res : M.resolventMean (ζ L) hζ ≤ ε/8 :=
      (resolvent hL R χ.val χ.property (fun s a => floor L hL a s)).2
    have distance : M.normSq (fun s => b s - 1) ≤ ε/8 :=
      (mismatch hL χ.val).trans small.le
    have gauge : value χ = M.dot b (evolve M.laplacian.toMatrix' (-(ζ L)⁻¹) b) :=
      native_kms_signed_correlation_change_of_section hL (fun _ => w) (fun _ => w) D K χ.val R _
    have spectral := M.correlation_inv_time_le_resolvent hζ b
    dsimp only at spectral
    have bound : 2*M.resolventMean (ζ L) hζ + 2*M.normSq (fun s => b s - 1) ≤ ε/2 := by
      linarith only [res, distance]
    rw [gauge]
    exact ⟨spectral.1, spectral.2.2.trans bound⟩
  have card : Fintype.card Ξ = 4095 := by
    rw [← Nat.card_eq_fintype_card]
    exact nativeNontrivialLogicalCharacter_card hL
  rw [dite_eq_left hL, Real.dist_0_eq_abs]
  change |(1/4095 : ℝ) * ∑ χ : Ξ, value χ| < ε
  rw [abs_of_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun χ _ => (pointwise χ).1))]
  calc
    _ ≤ (1/4095 : ℝ) * ∑ _χ : Ξ, ε/2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun χ _ => (pointwise χ).2) (by norm_num)
    _ = ε/2 := by simp only [Finset.sum_const, Finset.card_univ, card, nsmul_eq_mul]; ring
    _ < ε := by linarith

end
end PaperA.Relay
-/
-- P1 END PaperA.RelayDecoderSignedResponse

-- P1 SOURCE PaperA.RelayIntegerLiftFilling block
/-
module

public import PaperA.RelayIntegerLiftChart
public import PaperA.RelayEndpointComponentFilling
public import PaperA.IsingStaticTorusWalkDistance

/-! Lift an even physical bond chain to a finite cubical box, fill it there,
and project its filling class to the original torus. -/

@[expose] public section
namespace PaperA.Relay
noncomputable section
open scoped Classical Fin.NatCast BigOperators
open PaperA.Cubical PaperA.Cubical.Grid Tile PaperA.FK PaperA.FK.Torus
open PaperA.FK.Torus.IsingGeometry PaperA.Ising PaperA.Ising.Torus PaperA.Ising.StaticWinding
open PaperA.PauliQuotient PaperA.Relay.Scan

variable {L P : ℕ} [NeZero L] [NeZero P]

theorem bondMaskChain_eq_sum (A : Finset (Bond L)) :
    bondMaskChain A = ∑ e ∈ A, atom (edgeKey e.val) := by
  simp only [bondMaskChain,edgeEncoding,Fintype.linearCombination_apply,map_sum,
    recode_atom,edgeBits,ite_smul,one_smul,zero_smul,← Finset.sum_filter]
  congr 1
  ext e
  simp

private theorem d_bond_atom (e : Bond L) :
    d 4 (atom (edgeKey e.val)) =
      atom (native ∅ ((graph L).src e)) + atom (native ∅ ((graph L).dst e)) := by
  rw [d_edgeKey e.property,boundary_single,map_add,recode_atom,recode_atom]
  have point (v : Vertex L) : vertexKey (diagonal v) = native ∅ v := by
    unfold vertexKey word native
    apply congrArg four
    funext j
    simp [fact,diagonal]
  rw [point,point]

private theorem d_native_bond (hP : 5 ≤ P) (i : Axis) (v : Vertex P) :
    d 4 (atom (native {i} v)) =
      atom (native ∅ v) + atom (native ∅ (forwardVertex i v)) := by
  let e := bondOfAnchor hP i v
  have ha := bondAnchor_bondOfAnchor hP i v
  have hd := d_bond_atom e
  rw [edgeKey_bond_anchor hP,ha] at hd
  rw [hd]
  rcases anchoredBond_ends hP i v with ⟨hl,hr⟩ | ⟨hl,hr⟩
  · rw [show (graph P).src e = v from hl, show (graph P).dst e = forwardVertex i v from hr]
  · rw [show (graph P).src e = forwardVertex i v from hl,
      show (graph P).dst e = v from hr, add_comm]

/-- The selected torus bonds placed in the cubical chart by their positive
anchors. -/
def integerLiftedChain {sheets : Vertex L → Axis → ℤ} (chart : IntegerLiftChart sheets P)
    (A : Finset (Bond L)) : Chain (Word P 4) :=
  ∑ e ∈ A, atom (native {(bondAnchor e).1} (integerLiftVertex chart (bondAnchor e).2))

theorem d_integerLiftedChain (hL : 5 ≤ L) (hP : 5 ≤ P)
    {sheets : Vertex L → Axis → ℤ} (chart : IntegerLiftChart sheets P)
    {A : Finset (Bond L)} (hLift : ConsistentBondLift A sheets) :
    d 4 (integerLiftedChain chart A) =
      recode (fun w : Word L 4 => native ∅ (integerLiftVertex chart (baseOf w)))
        (d 4 (bondMaskChain A)) := by
  rw [integerLiftedChain,bondMaskChain_eq_sum]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [d_native_bond hP,← integerLiftVertex_forward chart hLift e he,d_bond_atom,
    map_add,recode_atom,recode_atom,base_native,base_native]
  have hb : bondOfAnchor hL (bondAnchor e).1 (bondAnchor e).2 = e :=
    bondOfAnchor_bondAnchor hL e
  have ends := anchoredBond_ends hL (bondAnchor e).1 (bondAnchor e).2
  rw [hb] at ends
  rcases ends with ⟨hl,hr⟩ | ⟨hl,hr⟩
  · rw [hl,hr]
  · rw [hl,hr,add_comm]

theorem integerLiftedChain_closed (hL : 5 ≤ L) (hP : 5 ≤ P)
    {sheets : Vertex L → Axis → ℤ} (chart : IntegerLiftChart sheets P)
    {A : Finset (Bond L)} (hLift : ConsistentBondLift A sheets)
    (hEven : even (graph L) (edgeBits A)) : d 4 (integerLiftedChain chart A) = 0 := by
  rw [d_integerLiftedChain hL hP chart hLift,bondMaskChain_closed A hEven,map_zero]

omit [NeZero P] in
theorem reduceWord_native (I : Finset Axis) (v : Vertex P) :
    reduceWord (L := L) (native I v) = native I (fun i => reduceCoordinate (v i)) := by
  unfold reduceWord
  rw [native,tiles_four]
  apply congrArg four
  funext i
  by_cases hi : i ∈ I <;> simp [hi,reduceTile]

theorem integerLiftedChain_projects (hL : 5 ≤ L)
    {sheets : Vertex L → Axis → ℤ} (chart : IntegerLiftChart sheets P)
    (A : Finset (Bond L)) :
    recode reduceWord (integerLiftedChain chart A) = bondMaskChain A := by
  rw [integerLiftedChain,bondMaskChain_eq_sum,map_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [recode_atom,reduceWord_native,edgeKey_bond_anchor hL]
  congr 2
  funext i
  exact integerLiftVertex_reduces chart (bondAnchor e).2 i

/-- All lifted cells lie in the same box before coordinate reduction. -/
def integerLiftBox (hP : 5 ≤ P) : Axis → Arc P :=
  fun _ => ⟨0,P-2,by omega⟩

theorem integerLiftedChain_local (hP : 5 ≤ P)
    {sheets : Vertex L → Axis → ℤ} (chart : IntegerLiftChart sheets P)
    (A : Finset (Bond L)) : integerLiftedChain chart A ∈ localChains (integerLiftBox hP) 1 := by
  unfold integerLiftedChain
  apply Submodule.sum_mem
  intro e _
  have hw : insideWord (integerLiftBox hP)
      (native {(bondAnchor e).1} (integerLiftVertex chart (bondAnchor e).2)) := by
    apply (insideWord_fin4_iff_tiles _ _).mpr
    intro i
    have hu := chart.room (bondAnchor e).2 i
    rw [← integerLiftVertex_value chart (bondAnchor e).2 i] at hu
    by_cases hi : i = (bondAnchor e).1
    · subst i
      simp [native,insideTile,integerLiftBox]
      omega
    · simp [native,hi,insideTile,integerLiftBox,Arc.contains]
      omega
  have hc := atom_mem hw
  rwa [degree_dirs,dirs_native,Finset.card_singleton] at hc

omit [NeZero P] in
theorem integerLiftedChain_union {sheets : Vertex L → Axis → ℤ}
    (chart : IntegerLiftChart sheets P) {A C : Finset (Bond L)} (h : Disjoint A C) :
    integerLiftedChain chart (A ∪ C) = integerLiftedChain chart A + integerLiftedChain chart C :=
  Finset.sum_union h

/-- A chosen filling and the two defining checks for the finite chart. -/
def integerLiftFilling (hL : 5 ≤ L) (hP : 5 ≤ P)
    {sheets : Vertex L → Axis → ℤ} (chart : IntegerLiftChart sheets P)
    {A : Finset (Bond L)} (hLift : ConsistentBondLift A sheets)
    (hEven : even (graph L) (edgeBits A)) : TwoChain P :=
  ⟨cone (integerLiftBox hP) (integerLiftedChain chart A),fun _ h =>
    ((box_exact _ (by decide : 0 < 1) _ (integerLiftedChain_local hP chart A)
      (integerLiftedChain_closed hL hP chart hLift hEven)).1 h).2⟩

theorem integerLiftFilling_spec (hL : 5 ≤ L) (hP : 5 ≤ P)
    {sheets : Vertex L → Axis → ℤ} (chart : IntegerLiftChart sheets P)
    {A : Finset (Bond L)} (hLift : ConsistentBondLift A sheets)
    (hEven : even (graph L) (edgeBits A)) :
    let F := integerLiftFilling hL hP chart hLift hEven
    F.val ∈ localChains (integerLiftBox hP) 2 ∧ d 4 F.val = integerLiftedChain chart A :=
  box_exact _ (by decide : 0 < 1) _ (integerLiftedChain_local hP chart A)
    (integerLiftedChain_closed hL hP chart hLift hEven)

theorem integerLiftFilling_projects_boundary (hL : 5 ≤ L) (hP : 5 ≤ P) (period : L ∣ P)
    {sheets : Vertex L → Axis → ℤ} (chart : IntegerLiftChart sheets P)
    {A : Finset (Bond L)} (hLift : ConsistentBondLift A sheets)
    (hEven : even (graph L) (edgeBits A)) :
    d 4 (reduceTwoChain (L := L) (integerLiftFilling hL hP chart hLift hEven)).val =
      bondMaskChain A := by
  change d 4 (recode reduceWord (integerLiftFilling hL hP chart hLift hEven).val) = _
  rw [← reduce_d period,(integerLiftFilling_spec hL hP chart hLift hEven).2,
    integerLiftedChain_projects hL]

theorem reduced_local_fillings_class_eq (period : L ∣ P) (B : Axis → Arc P)
    (F H : TwoChain P) (hF : F.val ∈ localChains B 2) (hH : H.val ∈ localChains B 2)
    (hEq : d 4 F.val = d 4 H.val) :
    sectorClass (reduceTwoChain (L := L) F) = sectorClass (reduceTwoChain H) := by
  have hLocal : (F-H).val ∈ localChains B 2 := Submodule.sub_mem _ hF hH
  have hClosed : d 4 ((F-H).val) = 0 := by
    change d 4 (F.val-H.val) = 0
    rw [map_sub,hEq,sub_self]
  have hZero := reduced_local_cycle_class_zero period B (F-H) hLocal hClosed
  simpa only [sectorClass,map_sub,sub_eq_zero] using hZero

/-- For disjoint even subgraphs in a common lift the projected filling
class of their union is the sum of their projected filling classes. -/
theorem integerLiftFilling_union_class (hL : 5 ≤ L) (hP : 5 ≤ P) (period : L ∣ P)
    {sheets : Vertex L → Axis → ℤ} (chart : IntegerLiftChart sheets P)
    {A C : Finset (Bond L)} (h : Disjoint A C)
    (liftA : ConsistentBondLift A sheets) (liftC : ConsistentBondLift C sheets)
    (liftAC : ConsistentBondLift (A ∪ C) sheets)
    (evenA : even (graph L) (edgeBits A)) (evenC : even (graph L) (edgeBits C))
    (evenAC : even (graph L) (edgeBits (A ∪ C))) :
    sectorClass (reduceTwoChain (L := L) (integerLiftFilling hL hP chart liftAC evenAC)) =
      sectorClass (reduceTwoChain (integerLiftFilling hL hP chart liftA evenA)) +
      sectorClass (reduceTwoChain (integerLiftFilling hL hP chart liftC evenC)) := by
  let F := integerLiftFilling hL hP chart liftA evenA
  let H := integerLiftFilling hL hP chart liftC evenC
  let J := integerLiftFilling hL hP chart liftAC evenAC
  have hF := integerLiftFilling_spec hL hP chart liftA evenA
  have hH := integerLiftFilling_spec hL hP chart liftC evenC
  have hJ := integerLiftFilling_spec hL hP chart liftAC evenAC
  have hLocal : (F+H).val ∈ localChains (integerLiftBox hP) 2 :=
    Submodule.add_mem _ hF.1 hH.1
  have hEq : d 4 J.val = d 4 (F+H).val := by
    change d 4 J.val = d 4 (F.val+H.val)
    rw [hJ.2,map_add,hF.2,hH.2,integerLiftedChain_union chart h]
  simpa only [sectorClass,map_add,F,H,J] using
    reduced_local_fillings_class_eq (L := L) period _ J (F+H) hJ.1 hLocal hEq

end
end PaperA.Relay
-/
-- P1 END PaperA.RelayIntegerLiftFilling

-- P1 SOURCE PaperA.RelayLaneEndpointCutGeometry block
/-
module

public import PaperA.RelayLaneCutGeometry
public import PaperA.RelayLaneEndpointCaps

/-! The changed endpoint fillings are confined near an actual tube. The
three chosen transverse cuts are outside that neighbourhood. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical Fin.NatCast
open PaperA.Cubical PaperA.FK.Torus PaperA.Ising.Torus
open PaperA.Relay.Tube

variable {L : ℕ} [NeZero L]

def laneCutRadius (lane : Lane L) (τ : ℕ) : ℕ := lane.rho+(τ+3)+2*τ

theorem constraint_near_active_tube (lane : Lane L) (τ : ℕ) {v : Vertex L}
    (near : v ∈ neighbourhood (laneExchangeNeighborhood lane τ) (2*τ)) :
    ∃ a : Vertex L, (a = lane.a ∨ ∃ m ≤ lane.M, a = station lane.f lane.a lane.rho lane.b lane.M m) ∧
      v ∈ tube lane.f.long (laneCutRadius lane τ) a := by
  obtain ⟨u,⟨i,w,hw,first⟩,second⟩ := near
  have hit : ∃ a : Vertex L,
      (a = lane.a ∨ ∃ m ≤ lane.M, a = station lane.f lane.a lane.rho lane.b lane.M m) ∧ w ∈ tube lane.f.long lane.rho a := by
    by_cases start : i.val = 0
    · simp only [Lane.activeTubes,start,ite_true] at hw
      rcases hw with h | h
      · exact ⟨lane.a,.inl rfl,h⟩
      · exact ⟨_,.inr ⟨0,Nat.zero_le _,rfl⟩,h⟩
    · by_cases finish : i.val = lane.M+1
      · simp only [Lane.activeTubes,finish,ite_true] at hw
        rcases hw with h | h
        · exact ⟨lane.a,.inl rfl,h⟩
        · exact ⟨_,.inr ⟨lane.M,le_rfl,rfl⟩,h⟩
      · simp only [Lane.activeTubes,start,finish,ite_false] at hw
        have hi := i.isLt
        rcases hw with h | h
        · exact ⟨_,.inr ⟨i.val-1,by omega,rfl⟩,h⟩
        · exact ⟨_,.inr ⟨i.val,by omega,rfl⟩,h⟩
  obtain ⟨a,choice,whereW⟩ := hit
  have inside : u ∈ tube lane.f.long (lane.rho+(τ+3)) a := neighbourhood_tube_in_expanded ⟨w,whereW,first⟩
  exact ⟨a,choice,neighbourhood_tube_in_expanded ⟨u,inside,second⟩⟩

theorem travel_middle_far_from_station (a : Fin L) {q R z g : ℕ}
    (after : R < q) (before : q+R < g) (period : g ≤ L)
    (station : z = 0 ∨ g ≤ z ∧ z ≤ L) :
    R < coordDistance (a+(z : Fin L)) (a+(q : Fin L)) := by
  have qLT : q < L := by omega
  have qVal : (q : Fin L).val = q := by rw [Fin.val_natCast,Nat.mod_eq_of_lt qLT]
  have first : R < coordDistance a (a+(q : Fin L)) := by
    have nonzero : (q : Fin L) ≠ 0 := by
      intro eq
      rw [eq,Fin.val_zero] at qVal
      omega
    rw [coordDistance,add_sub_cancel_left,cycleNorm,Fin.val_neg,ite_eq_right nonzero,qVal]
    omega
  rcases station with rfl | ⟨afterGap,bound⟩
  · simpa only [Nat.cast_zero,add_zero] using first
  · by_cases endAt : z = L
    · subst z
      simpa using first
    · have zLT : z < L := by omega
      have zVal : (z : Fin L).val = z := by rw [Fin.val_natCast,Nat.mod_eq_of_lt zLT]
      have pos : (q : Fin L) ≤ (z : Fin L) := by change (q : Fin L).val ≤ (z : Fin L).val; omega
      rw [coordDistance,show a+(q : Fin L)-(a+(z : Fin L)) = (q : Fin L)-(z : Fin L) by abel,
        cycleNorm,neg_sub,Fin.sub_val_of_le pos,Fin.val_sub, qVal,zVal,Nat.mod_eq_of_lt (by omega)]
      omega

theorem endpointNeighborhood_misses_travel_cut (lane : Lane L) (τ : ℕ) {q : ℕ}
    (after : laneCutRadius lane τ < q) (before : q+laneCutRadius lane τ < firstTravelGap lane)
    (v : Vertex L) (near : v ∈ neighbourhood (laneExchangeNeighborhood lane τ) (2*τ)) :
    v lane.f.travel ≠ lane.a lane.f.travel + (q : Fin L) := by
  intro onCut
  obtain ⟨a,choose,hv⟩ := constraint_near_active_tube lane τ near
  have close := hv lane.f.travel lane.f.travel_ne_long
  rw [onCut] at close
  rcases choose with rfl | ⟨m,hm,rfl⟩
  · have far := travel_middle_far_from_station (lane.a lane.f.travel) (z := 0) after before
      (firstTravelGap_le_period lane) (Or.inl rfl)
    simp only [Nat.cast_zero,add_zero] at far
    omega
  · have period := (stationOffset_mono_index L lane.M hm).trans
      (stationOffset_at_end L lane.M lane.stages_pos).le
    have choice : stationOffset L lane.M m = 0 ∨ firstTravelGap lane ≤ stationOffset L lane.M m ∧
        stationOffset L lane.M m ≤ L := by
      by_cases zero : m = 0
      · exact Or.inl (zero ▸ stationOffset_at_start L lane.M)
      · exact Or.inr ⟨stationOffset_mono_index L lane.M (by omega : 1 ≤ m),period⟩
    have far := travel_middle_far_from_station (lane.a lane.f.travel) after before (firstTravelGap_le_period lane) choice
    have centre : station lane.f lane.a lane.rho lane.b lane.M m lane.f.travel =
        lane.a lane.f.travel + (stationOffset L lane.M m : Fin L) := by
      simp [station,shift_off lane.f.park_ne_travel.symm]
    rw [centre] at close
    exact (not_le_of_gt far) close

theorem endpointNeighborhood_misses_park_cut (lane : Lane L) (τ : ℕ)
    (room : parkOffset lane + laneCutRadius lane τ < L/2)
    (v : Vertex L) (near : v ∈ neighbourhood (laneExchangeNeighborhood lane τ) (2*τ)) :
    v lane.f.park ≠ lane.a lane.f.park + ((L/2 : ℕ) : Fin L) := by
  intro onCut
  obtain ⟨a,choose,hv⟩ := constraint_near_active_tube lane τ near
  have far := coordDistance_forward (lane.a lane.f.park) (by omega : 2*(L/2) ≤ L)
  have base : coordDistance (lane.a lane.f.park) (a lane.f.park) ≤ parkOffset lane := by
    rcases choose with rfl | ⟨m,hm,rfl⟩
    · simp [coordDistance,cycleNorm]
    · have eq : station lane.f lane.a lane.rho lane.b lane.M m lane.f.park =
          lane.a lane.f.park + (parkOffset lane : Fin L) := by
        simp [station,shift_off lane.f.park_ne_travel,parkOffset]
      rw [eq,coordDistance_forward _ (show 2*parkOffset lane ≤ L from lane.park_room)]
  have dist := (coordDistance_triangle (lane.a lane.f.park) (a lane.f.park) (v lane.f.park)).trans
    (Nat.add_le_add base (hv lane.f.park lane.f.park_ne_long))
  rw [onCut,far] at dist
  omega

theorem endpointNeighborhood_misses_spectator_cut (lane : Lane L) (τ : ℕ) (room : laneCutRadius lane τ < L/2)
    (v : Vertex L) (near : v ∈ neighbourhood (laneExchangeNeighborhood lane τ) (2*τ)) :
    v lane.f.spectator ≠ lane.a lane.f.spectator + ((L/2 : ℕ) : Fin L) := by
  intro onCut
  obtain ⟨a,choose,hv⟩ := constraint_near_active_tube lane τ near
  have base : a lane.f.spectator = lane.a lane.f.spectator := by
    rcases choose with rfl | ⟨m,_,rfl⟩
    · rfl
    · simp [station,shift_off lane.f.spectator_ne_travel,shift_off lane.f.spectator_ne_park]
  have dist := hv lane.f.spectator lane.f.spectator_ne_long
  rw [base,onCut,coordDistance_forward _ (by omega : 2*(L/2) ≤ L)] at dist
  omega

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayLaneEndpointCutGeometry

-- P1 SOURCE PaperA.RelayProjectedCommonChart block
/-
module

public import PaperA.RelayProjectedComponentClass
public import PaperA.RelayIntegerFillingClass
public import PaperA.RelayCoordinateBoxTransport

/-! A common chart computes the same projected class as the component's
canonical normalized chart, even when the origins and periods differ. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical Fin.NatCast BigOperators
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.FK.Torus PaperA.FK.Torus.IsingGeometry
open PaperA.Ising PaperA.Ising.Torus PaperA.Ising.StaticWinding PaperA.PauliQuotient PaperA.Relay.Exchange

variable {L P : ℕ} [NeZero L] [NeZero P]

set_option maxHeartbeats 1500000 in
theorem projectedComponentClass_eq_commonChart (hL : 5 ≤ L) (hP : 5 ≤ P) (period : L ∣ P)
    {A C : Finset (Bond L)} (whole : Whole (graph L) A C) (ev : even (graph L) (edgeBits C))
    (liftable : integerLiftableComponent C) {sheets : Vertex L → Axis → ℤ}
    (chart : IntegerLiftChart sheets P) (valid : ConsistentBondLift C sheets) :
    projectedComponentClass hL whole ev liftable =
      sectorClass (reduceTwoChain (L := L) (integerLiftFilling hL hP chart valid ev)) := by
  let root := endpointComponentCentre C
  let R := componentLiftRadius C
  let B := canonicalComponentCoverBox C
  let V := canonicalComponentChart C sheets
  let oB (j : Axis) := (B j).start.val + integerLiftRootShift chart root j
  let oT (_ : Axis) := L*(R+1)
  rw [projectedComponentClass_eq hL whole ev liftable valid]
  obtain ⟨loc,bd⟩ := canonicalComponentCoverFill_spec hL whole ev valid
  obtain ⟨loc',bd'⟩ := integerLiftFilling_spec hL hP chart valid ev
  apply projected_box_fillings_eq_of_bond_offsets hL (componentCoverPeriod_multiple C) period B
    (integerLiftBox hP) _ _ loc loc' C V (integerLiftVertex chart) bd bd' oB oT
  · intro j
    simp only [oB,Nat.cast_add,integerLiftRootShift_cast,add_zero,reduceCoordinate]
  · intro j
    change ((L*(R+1) : ℕ) : Fin L) = reduceCoordinate 0
    apply Fin.ext
    simp only [reduceCoordinate,Fin.val_natCast,Nat.mul_mod_right,Fin.val_zero,Nat.zero_mod]
  · intro e he j
    have reach := (whole_root_reaches_bond_anchors hL whole e he).1
    obtain ⟨inside,canon⟩ := canonicalComponentChart_inside hL ev valid reach j
    let a := (bondAnchor e).2
    have below : (B j).start.val ≤ (V a j).val :=
      (arc_contains_val_of_nonwrap _ (canonicalComponentCoverBox_nonwrapping C j) _ inside).1
    change (B j).start.val + integerLiftRootShift chart root j + (V a j-(B j).start).val =
      L*(R+1) + (integerLiftVertex chart a j-0).val
    rw [Fin.sub_val_of_le below,sub_zero]
    apply Int.ofNat_inj.mp
    push_cast [Nat.cast_sub below]
    rw [show ((V a j).val : ℤ) =
      liftCoordinate (normalizedLiftSheets sheets root (R+1)) a j from canon,
      integerLiftVertex_value,integerLiftRootShift_value hL]
    simp only [liftCoordinate,normalizedLiftSheets]
    push_cast
    ring

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayProjectedCommonChart

-- P1 SOURCE PaperA.RelaySignedSpectral block
/-
module

public import PaperA.RelaySignedLaplacian
public import PaperA.FiniteChainEvolution
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! The finite spectral comparison between a signed relay correlation
and its positive resolvent at the reciprocal time. -/

@[expose] public section
namespace PaperA.Relay
noncomputable section
open scoped Classical BigOperators Matrix Matrix.Norms.Operator
open Matrix PaperA.FiniteChainEvolution

private theorem psd_exp_inv_dot_bounds {S : Type*} [Fintype S] [DecidableEq S] (H : Matrix S S ℝ)
    (pos : H.PosSemidef) {ζ : ℝ} (hζ : 0 < ζ) (x y b : S → ℝ)
    (solve : H *ᵥ y + ζ • y = ζ • x) :
    let E := NormedSpace.exp ((-ζ⁻¹) • H)
    0 ≤ b ⬝ᵥ (E *ᵥ b) ∧
      x ⬝ᵥ (E *ᵥ x) ≤ x ⬝ᵥ y ∧
      b ⬝ᵥ (E *ᵥ b) ≤ 2 * (x ⬝ᵥ y) + 2 * ((b-x) ⬝ᵥ (b-x)) := by
  intro E
  let U := (pos.1.eigenvectorUnitary : Matrix S S ℝ)
  let V := Uᴴ
  let eig := pos.1.eigenvalues
  let q (i : S) := Real.exp ((-ζ⁻¹) * eig i)
  let coord (f : S → ℝ) := V *ᵥ f
  have UV : U * V = 1 := Unitary.coe_mul_star_self pos.1.eigenvectorUnitary
  have VU : V * U = 1 := Unitary.coe_star_mul_self pos.1.eigenvectorUnitary
  have diagH : H = U * diagonal eig * V := by
    simpa only [U, V, eig, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      RCLike.ofReal_real_eq_id, Function.id_comp] using pos.1.spectral_theorem
  have diagE : E = U * diagonal q * V := by
    have scaled : (-ζ⁻¹) • H = U * diagonal (fun i => (-ζ⁻¹) * eig i) * V := by
      change (-ζ⁻¹) • H = U * diagonal ((-ζ⁻¹) • eig) * V
      rw [diagH, diagonal_smul, mul_smul_comm, smul_mul_assoc]
    let unit : (Matrix S S ℝ)ˣ := ⟨U, V, UV, VU⟩
    calc
      E = U * NormedSpace.exp (diagonal (fun i => (-ζ⁻¹) * eig i)) * V := by
        change NormedSpace.exp ((-ζ⁻¹) • H) = _
        rw [scaled]
        exact Matrix.exp_units_conj unit _
      _ = _ := by simp only [Matrix.exp_diagonal, Pi.exp_def, q, Real.exp_eq_exp_ℝ]
  have coordDot (f g : S → ℝ) : coord f ⬝ᵥ coord g = f ⬝ᵥ g := by
    change (V *ᵥ f) ⬝ᵥ (V *ᵥ g) = f ⬝ᵥ g
    have transpose : V = Uᵀ := Matrix.conjTranspose_eq_transpose_of_trivial U
    rw [show V *ᵥ g = Uᵀ *ᵥ g by rw [transpose],
      dotProduct_transpose_mulVec, mulVec_mulVec, UV, one_mulVec, dotProduct_comm]
  have coordAction (v f : S → ℝ) :
      coord ((U * diagonal v * V) *ᵥ f) = diagonal v *ᵥ coord f := by
    change V *ᵥ ((U * diagonal v * V) *ᵥ f) = diagonal v *ᵥ (V *ᵥ f)
    rw [mulVec_mulVec, ← mul_assoc, ← mul_assoc, VU, one_mul, ← mulVec_mulVec]
  have indexed : coord (H *ᵥ y) + ζ • coord y = ζ • coord x := by
    have h := congrArg coord solve
    change V *ᵥ (H *ᵥ y + ζ • y) = V *ᵥ (ζ • x) at h
    simpa only [mulVec_add, mulVec_smul, coord] using h
  have entry (i : S) : coord y i = (ζ/(eig i+ζ)) * coord x i := by
    rw [diagH, coordAction] at indexed
    have h := congrFun indexed i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec_diagonal] at h
    have denom : 0 < eig i+ζ := add_pos_of_nonneg_of_pos (pos.eigenvalues_nonneg i) hζ
    calc
      _ = ζ * coord x i / (eig i+ζ) :=
        (eq_div_iff denom.ne').mpr (by nlinarith only [h])
      _ = _ := by ring
  have corr (f : S → ℝ) : f ⬝ᵥ (E *ᵥ f) = ∑ i, q i * (coord f i)^2 := by
    rw [← coordDot f (E *ᵥ f), diagE, coordAction]
    unfold dotProduct
    apply Finset.sum_congr rfl
    intro i _
    rw [mulVec_diagonal]
    ring
  have invCorr : x ⬝ᵥ y = ∑ i, (ζ/(eig i+ζ)) * (coord x i)^2 := by
    rw [← coordDot x y]
    unfold dotProduct
    apply Finset.sum_congr rfl
    intro i _
    rw [entry]
    ring
  have qBound (i : S) : q i ≤ ζ/(eig i+ζ) := by
    have argument : 0 ≤ eig i/ζ := div_nonneg (pos.eigenvalues_nonneg i) hζ.le
    have h := one_div_le_one_div_of_le (show 0 < eig i/ζ+1 by positivity)
      (Real.add_one_le_exp (eig i/ζ))
    have leftEq : q i = 1 / Real.exp (eig i/ζ) := by
      dsimp [q]
      rw [show -ζ⁻¹ * eig i = -(eig i/ζ) by ring, Real.exp_neg, one_div]
    have rightEq : 1 / (eig i/ζ+1) = ζ/(eig i+ζ) := by
      field_simp [hζ.ne', (add_pos_of_nonneg_of_pos (pos.eigenvalues_nonneg i) hζ).ne']
    exact leftEq.trans_le (h.trans_eq rightEq)
  have qLeOne (i : S) : q i ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (inv_nonneg.mpr hζ.le)) (pos.eigenvalues_nonneg i))
  have upper : x ⬝ᵥ (E *ᵥ x) ≤ x ⬝ᵥ y := by
    rw [corr, invCorr]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (qBound i) (sq_nonneg _)
  refine ⟨?_, upper, ?_⟩
  · rw [corr]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  · have near : b ⬝ᵥ (E *ᵥ b) ≤ 2 * (x ⬝ᵥ (E *ᵥ x)) + 2 * ((b-x) ⬝ᵥ (b-x)) := by
      rw [corr b, corr x, ← coordDot (b-x) (b-x)]
      have diff : coord (b-x) = coord b - coord x := mulVec_sub V b x
      rw [diff]
      unfold dotProduct
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      change q i * (coord b i)^2 ≤
        2 * (q i * (coord x i)^2) + 2 * ((coord b i-coord x i)*(coord b i-coord x i))
      have square : (coord b i)^2 ≤ 2*(coord x i)^2 + 2*(coord b i-coord x i)^2 := by
        nlinarith only [sq_nonneg (coord b i-2*coord x i)]
      have qNonneg : 0 ≤ q i := (Real.exp_pos _).le
      have scaled := mul_le_mul_of_nonneg_left square qNonneg
      have tail := mul_le_mul_of_nonneg_right (qLeOne i) (sq_nonneg (coord b i-coord x i))
      nlinarith only [scaled, tail]
    exact near.trans (add_le_add (mul_le_mul_of_nonneg_left upper (by norm_num : (0 : ℝ) ≤ 2)) le_rfl)

variable {S A : Type*} [Fintype S] [Fintype A]

private theorem dot_laplacian_bilinear (M : SignedSystem S A) (f g : S → ℝ) :
    M.dot f (M.laplacian g) = (1/2 : ℝ) * ∑ s, ∑ a,
      M.π s * M.rate s a * M.diff f s a * M.diff g s a := by
  let forward (s : S) (a : A) := M.π s * M.rate s a * (f s * M.diff g s a)
  let reverse (s : S) (a : A) := M.π s * M.rate s a *
    (f (M.jump s a) * (g (M.jump s a) - M.sign s a * g s))
  have swapped : (∑ s, ∑ a, reverse s a) = ∑ s, ∑ a, forward s a := by
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    let e : S ≃ S := ⟨fun s => M.jump s a, fun s => M.jump s a,
      (fun s => M.jump_rev s a), (fun s => M.jump_rev s a)⟩
    calc
      _ = ∑ s, forward (e s) a := by
        apply Finset.sum_congr rfl
        intro s _
        simp only [reverse, forward, e, Equiv.coe_fn_mk, SignedSystem.diff, M.jump_rev, M.sign_rev, M.balance]
      _ = _ := Equiv.sum_comp e (fun s => forward s a)
  have point (s : S) (a : A) :
      M.π s * M.rate s a * M.diff f s a * M.diff g s a = forward s a + reverse s a := by
    unfold forward reverse SignedSystem.diff
    linear_combination (M.π s * M.rate s a * f (M.jump s a) * g (M.jump s a)) * (M.sign_sq s a)
  calc
    _ = ∑ s, ∑ a, forward s a := by
      simp only [SignedSystem.dot, SignedSystem.laplacian_apply, Finset.mul_sum, forward]
      apply Finset.sum_congr rfl
      intro s _
      exact Finset.sum_congr rfl fun a _ => by ring
    _ = _ := by
      simp only [point, Finset.sum_add_distrib, swapped]
      ring

private def gibbsWeightVec (M : SignedSystem S A) (f : S → ℝ) : S → ℝ :=
  fun s => Real.sqrt (M.π s) * f s

private def gibbsUnweightVec (M : SignedSystem S A) (f : S → ℝ) : S → ℝ :=
  fun s => (Real.sqrt (M.π s))⁻¹ * f s

variable [DecidableEq S]

private def gibbsLaplacianMatrix (M : SignedSystem S A) : Matrix S S ℝ :=
  diagonal (fun s => Real.sqrt (M.π s)) * M.laplacian.toMatrix' *
    diagonal (fun s => (Real.sqrt (M.π s))⁻¹)

omit [Fintype A] [DecidableEq S] in
private theorem unweight_weight (M : SignedSystem S A) (f : S → ℝ) :
    gibbsUnweightVec M (gibbsWeightVec M f) = f := by
  funext s
  simp only [gibbsUnweightVec, gibbsWeightVec, ← mul_assoc,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr (M.mass_pos s)).ne', one_mul]

private theorem gibbsLaplacian_mulVec (M : SignedSystem S A) (f : S → ℝ) :
    gibbsLaplacianMatrix M *ᵥ f = gibbsWeightVec M (M.laplacian (gibbsUnweightVec M f)) := by
  unfold gibbsLaplacianMatrix
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  have unweight : diagonal (fun s => (Real.sqrt (M.π s))⁻¹) *ᵥ f = gibbsUnweightVec M f := by
    funext s
    exact mulVec_diagonal _ _ _
  rw [unweight, LinearMap.toMatrix'_mulVec]
  funext s
  exact mulVec_diagonal _ _ _

omit [Fintype A] [DecidableEq S] in
private theorem gibbsWeight_pair (M : SignedSystem S A) (x y : S → ℝ) :
    x ⬝ᵥ gibbsWeightVec M y = M.dot (gibbsUnweightVec M x) y := by
  unfold dotProduct SignedSystem.dot gibbsWeightVec gibbsUnweightVec
  apply Finset.sum_congr rfl
  intro s _
  let r := Real.sqrt (M.π s)
  have sq : r ^ 2 = M.π s := Real.sq_sqrt (M.mass_pos s).le
  have invert : r * r⁻¹ = 1 := mul_inv_cancel₀ (Real.sqrt_pos.mpr (M.mass_pos s)).ne'
  change x s * (r * y s) = M.π s * (r⁻¹ * x s) * y s
  rw [← sq, pow_two]
  calc
    _ = (r * (r * r⁻¹)) * (x s * y s) := by rw [invert, mul_one]; ring
    _ = _ := by ring

private theorem gibbsLaplacian_posSemidef (M : SignedSystem S A) :
    (gibbsLaplacianMatrix M).PosSemidef := by
  let H := gibbsLaplacianMatrix M
  have symm (f g : S → ℝ) : f ⬝ᵥ (H *ᵥ g) = g ⬝ᵥ (H *ᵥ f) := by
    change f ⬝ᵥ (gibbsLaplacianMatrix M *ᵥ g) = g ⬝ᵥ (gibbsLaplacianMatrix M *ᵥ f)
    simp only [gibbsLaplacian_mulVec, gibbsWeight_pair, dot_laplacian_bilinear]
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro a _
    ring
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · apply Matrix.isHermitian_iff_isSymm.mpr
    change Hᵀ = H
    ext i j
    rw [Matrix.transpose_apply]
    have read (u v : S) : (Pi.single u (1 : ℝ)) ⬝ᵥ (H *ᵥ Pi.single v 1) = H u v := by
      rw [Matrix.mulVec_single_one, single_dotProduct, one_mul]
      rfl
    exact (read j i).symm.trans ((symm (Pi.single j 1) (Pi.single i 1)).trans (read i j))
  · intro x
    have realStar : star x = x := funext fun _ => star_trivial _
    rw [realStar, gibbsLaplacian_mulVec, gibbsWeight_pair, M.dot_laplacian]
    exact M.energy_nonneg _

private theorem gibbs_evolve (M : SignedSystem S A) (t : ℝ) (f : S → ℝ) :
    evolve (gibbsLaplacianMatrix M) t (gibbsWeightVec M f) =
      gibbsWeightVec M (evolve M.laplacian.toMatrix' t f) := by
  let D := diagonal (fun s => Real.sqrt (M.π s))
  let V := diagonal (fun s => (Real.sqrt (M.π s))⁻¹)
  let H := gibbsLaplacianMatrix M
  let J := M.laplacian.toMatrix'
  have DV : D * V = 1 := by
    change diagonal _ * diagonal _ = 1
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext s
    exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (M.mass_pos s)).ne'
  have VD : V * D = 1 := by
    change diagonal _ * diagonal _ = 1
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext s
    exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (M.mass_pos s)).ne'
  have scaled : t • H = D * (t • J) * V := by
    change t • (D * J * V) = _
    rw [mul_smul_comm, smul_mul_assoc]
  let U : (Matrix S S ℝ)ˣ := ⟨D, V, DV, VD⟩
  have expGauge : NormedSpace.exp (t • H) = D * NormedSpace.exp (t • J) * V := by
    rw [scaled]
    exact Matrix.exp_units_conj U _
  have weight (v : S → ℝ) : gibbsWeightVec M v = D *ᵥ v := by
    funext s
    exact (mulVec_diagonal (fun u : S => Real.sqrt (M.π u)) v s).symm
  have cancel : V *ᵥ (D *ᵥ f) = f := by rw [mulVec_mulVec, VD, one_mulVec]
  change NormedSpace.exp (t • H) *ᵥ gibbsWeightVec M f =
    gibbsWeightVec M (NormedSpace.exp (t • J) *ᵥ f)
  rw [weight, weight, expGauge, ← mulVec_mulVec, ← mulVec_mulVec, cancel]

/-- Convert the source resolvent to a correlation at the reciprocal
time. A second source can differ from the constant by a small weighted
squared distance. -/
theorem SignedSystem.correlation_inv_time_le_resolvent (M : SignedSystem S A)
    {ζ : ℝ} (hζ : 0 < ζ) (b : S → ℝ) :
    let corr (f : S → ℝ) := M.dot f (evolve M.laplacian.toMatrix' (-ζ⁻¹) f)
    0 ≤ corr b ∧ corr (fun _ => 1) ≤ M.resolventMean ζ hζ ∧
      corr b ≤ 2*M.resolventMean ζ hζ + 2*M.normSq (fun s => b s - 1) := by
  intro corr
  let H := gibbsLaplacianMatrix M
  let x := gibbsWeightVec M (fun _ => 1)
  let y := gibbsWeightVec M (M.resolventVector ζ hζ)
  let z := gibbsWeightVec M b
  have solve : H *ᵥ y + ζ • y = ζ • x := by
    change gibbsLaplacianMatrix M *ᵥ gibbsWeightVec M (M.resolventVector ζ hζ) + ζ • y = ζ • x
    rw [gibbsLaplacian_mulVec, unweight_weight]
    funext s
    have atS := congrFun (M.shifted_resolventVector ζ hζ) s
    rw [M.shifted_apply] at atS
    dsimp only [x, y, gibbsWeightVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination Real.sqrt (M.π s) * atS
  have corrEq (f : S → ℝ) :
      gibbsWeightVec M f ⬝ᵥ (NormedSpace.exp ((-ζ⁻¹) • H) *ᵥ gibbsWeightVec M f) = corr f := by
    change gibbsWeightVec M f ⬝ᵥ (evolve (gibbsLaplacianMatrix M) (-ζ⁻¹) (gibbsWeightVec M f)) = _
    rw [gibbs_evolve, gibbsWeight_pair, unweight_weight]
  have resp : x ⬝ᵥ y = M.resolventMean ζ hζ := by
    change gibbsWeightVec M (fun _ => 1) ⬝ᵥ gibbsWeightVec M (M.resolventVector ζ hζ) = _
    rw [gibbsWeight_pair, unweight_weight]
    simp [SignedSystem.dot, SignedSystem.resolventMean, SignedSystem.mean]
  have distance : (z-x) ⬝ᵥ (z-x) = M.normSq (fun s => b s - 1) := by
    have eq : z-x = gibbsWeightVec M (fun s => b s-1) := by
      funext s
      dsimp [z, x, gibbsWeightVec]
      ring
    rw [eq, gibbsWeight_pair, unweight_weight]
    simp [SignedSystem.dot, SignedSystem.normSq, pow_two, mul_assoc]
  have bound := psd_exp_inv_dot_bounds H (gibbsLaplacian_posSemidef M) hζ x y z solve
  dsimp only at bound
  exact ⟨(corrEq b) ▸ bound.1, (corrEq (fun _ => 1)) ▸ resp ▸ bound.2.1,
    (corrEq b) ▸ resp ▸ distance ▸ bound.2.2⟩

end
end PaperA.Relay
-/
-- P1 END PaperA.RelaySignedSpectral

-- P1 SOURCE PaperA.RelaySourceGauge block
/-
module

public import PaperA.NativeProtectionPaperSectionAgreement
public import PaperA.NativeProtectionPaperFirstExit
public import PaperA.FiniteChainEvolution
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-! The canonical decoder source in the integer-lift filling gauge, and
its squared Gibbs distance from the constant source used by the relay. -/

@[expose] public section
namespace PaperA.Relay
noncomputable section
open scoped Classical Topology Matrix Matrix.Norms.Operator
open Filter PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.ThermalFrameBridge
open PaperA.PauliQuotient PaperA.LogicalFiber PaperA.CompletePauliLift
open PaperA.FK PaperA.Ising PaperA.Ising.Xi PaperA.Ising.StaticWinding PaperA.Relay.Scan
open PaperA.FiniteChainEvolution

variable {L : ℕ} [NeZero L]

def sectionGaugeOffset (hL : 5 ≤ L) (D K : SyndromeSection hL) (s : Syndrome (L := L)) :
    logicalKernel hL :=
  ⟨(D s).val - (K s).val, (syndrome_eq_iff_sub_mem hL _ _).1 ((D s).property.trans (K s).property.symm)⟩

def sectionGaugeSign (hL : 5 ≤ L) (D K : SyndromeSection hL)
    (χ : logicalKernel hL →ₗ[Bit] Bit) (s : Syndrome (L := L)) : ℝ :=
  spinSign (χ (sectionGaugeOffset hL D K s))

theorem sectionGaugeSign_sq (hL : 5 ≤ L) (D K : SyndromeSection hL)
    (χ : logicalKernel hL →ₗ[Bit] Bit) (s : Syndrome (L := L)) :
    sectionGaugeSign hL D K χ s ^ 2 = 1 := by
  unfold sectionGaugeSign spinSign
  split <;> norm_num

private theorem shiftSection_gaugeOffset (hL : 5 ≤ L) (D K : SyndromeSection hL) :
    shiftSection hL K (sectionGaugeOffset hL D K) = D := by
  funext s
  apply Subtype.ext
  change (K s).val + ((D s).val - (K s).val) = (D s).val
  abel

theorem nativeSectionSign_change_of_section (hL : 5 ≤ L) (D K : SyndromeSection hL)
    (χ : logicalKernel hL →ₗ[Bit] Bit) (s : Syndrome (L := L)) (a : SingleFaceLabel L) :
    nativeSectionSign hL D χ s a =
      sectionGaugeSign hL D K χ s * nativeSectionSign hL K χ s a *
        sectionGaugeSign hL D K χ (updateSyndrome hL a s) := by
  conv_lhs => rw [← shiftSection_gaugeOffset hL D K]
  change spinSign (χ (sectionIncrement hL (shiftSection hL K (sectionGaugeOffset hL D K)) s a)) =
    spinSign (χ (sectionGaugeOffset hL D K s)) * spinSign (χ (sectionIncrement hL K s a)) *
      spinSign (χ (sectionGaugeOffset hL D K (updateSyndrome hL a s)))
  rw [sectionIncrement_shift, map_add, map_add, spinSign_add, spinSign_add]
  ring

/-- Diagonal multiplication by the endpoint character signs intertwines
the two signed generators at the same physical KMS rates. -/
theorem native_kms_laplacian_section_gauge (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (D K : SyndromeSection hL) (χ : logicalKernel hL →ₗ[Bit] Bit)
    (R : SingleFaceKMSRates (L := L)) (f : Syndrome (L := L) → ℝ) (s : Syndrome (L := L)) :
    let b := sectionGaugeSign hL D K χ
    let M_D := nativeKMSSignedSystem hL wX wZ D χ R
    let M_K := nativeKMSSignedSystem hL wX wZ K χ R
    M_D.laplacian (fun u => b u * f u) s = b s * M_K.laplacian f s := by
  intro b M_D M_K
  simp only [SignedSystem.laplacian_apply, SignedSystem.diff, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  let t := updateSyndrome hL a s
  let rate := R.rate a (bohrDrop hL wX wZ a s)
  change rate * (b s * f s - nativeSectionSign hL D χ s a * (b t * f t)) =
    b s * (rate * (f s - nativeSectionSign hL K χ s a * f t))
  rw [nativeSectionSign_change_of_section hL D K χ s a]
  change rate * (b s * f s - b s * nativeSectionSign hL K χ s a * b t * (b t * f t)) =
    b s * (rate * (f s - nativeSectionSign hL K χ s a * f t))
  have square : b t ^ 2 = 1 := sectionGaugeSign_sq hL D K χ t
  linear_combination -(rate * b s * nativeSectionSign hL K χ s a * f t) * square

/-- The decoder's constant source in its own gauge becomes the endpoint
character sign in the integer-lift gauge, with the same signed correlation. -/
theorem native_kms_signed_correlation_change_of_section (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (D K : SyndromeSection hL) (χ : logicalKernel hL →ₗ[Bit] Bit)
    (R : SingleFaceKMSRates (L := L)) (t : ℝ) :
    let b := sectionGaugeSign hL D K χ
    let M_D := nativeKMSSignedSystem hL wX wZ D χ R
    let M_K := nativeKMSSignedSystem hL wX wZ K χ R
    M_D.dot (fun _ => 1) (evolve M_D.laplacian.toMatrix' (-t) (fun _ => 1)) =
      M_K.dot b (evolve M_K.laplacian.toMatrix' (-t) b) := by
  intro b M_D M_K
  let G := Matrix.diagonal b
  let A_D := M_D.laplacian.toMatrix'
  let A_K := M_K.laplacian.toMatrix'
  have square : G * G = 1 := by
    change Matrix.diagonal b * Matrix.diagonal b = 1
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext s
    exact (pow_two (b s)).symm.trans (sectionGaugeSign_sq hL D K χ s)
  have intertwine : A_D * G = G * A_K := by
    ext i j
    change (A_D * Matrix.diagonal b) i j = (Matrix.diagonal b * A_K) i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    dsimp only [A_D, A_K]
    rw [LinearMap.toMatrix'_apply, LinearMap.toMatrix'_apply]
    let e : Syndrome (L := L) → ℝ := Pi.single j 1
    have act := native_kms_laplacian_section_gauge hL wX wZ D K χ R e i
    change M_D.laplacian (fun u => b u * e u) i = b i * M_K.laplacian e i at act
    have scalar : (fun u => b u * e u) = b j • e := by
      funext u
      by_cases eq : u = j <;> simp [e, eq, Pi.smul_apply, smul_eq_mul]
    rw [scalar, map_smul] at act
    simpa only [Pi.smul_apply, smul_eq_mul, mul_comm (b j)] using act
  have conjugate : A_D = G * A_K * G := by
    calc
      _ = (A_D * G) * G := by rw [Matrix.mul_assoc, square, mul_one]
      _ = _ := by rw [intertwine]
  have scaled : (-t) • A_D = G * ((-t) • A_K) * G := by
    rw [conjugate, mul_smul_comm, smul_mul_assoc]
  let U : (Matrix (Syndrome (L := L)) (Syndrome (L := L)) ℝ)ˣ := ⟨G, G, square, square⟩
  have expGauge : NormedSpace.exp ((-t) • A_D) = G * NormedSpace.exp ((-t) • A_K) * G := by
    rw [scaled]
    exact Matrix.exp_units_conj U ((-t) • A_K)
  change M_D.dot (fun _ => 1) (evolve A_D (-t) (fun _ => 1)) = M_K.dot b (evolve A_K (-t) b)
  unfold evolve SignedSystem.dot
  rw [expGauge, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have constant : G *ᵥ (fun _ => 1) = b := by
    funext s
    simp [G, Matrix.mulVec_diagonal]
  rw [constant]
  apply Finset.sum_congr rfl
  intro s _
  change syndromeGibbsWeight wX wZ s * 1 *
      ((Matrix.diagonal b) *ᵥ (NormedSpace.exp ((-t) • A_K) *ᵥ b)) s =
    syndromeGibbsWeight wX wZ s * b s * (NormedSpace.exp ((-t) • A_K) *ᵥ b) s
  rw [Matrix.mulVec_diagonal, mul_one, mul_assoc]

theorem native_section_gauge_distance_sq (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (D K : SyndromeSection hL) (χ : logicalKernel hL →ₗ[Bit] Bit) :
    (∑ s, syndromeGibbsWeight wX wZ s * (sectionGaugeSign hL D K χ s - 1)^2) ≤
      4 * syndromeEventMass wX wZ (sectionMismatch hL D K) := by
  unfold syndromeEventMass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  have point : (sectionGaugeSign hL D K χ s - 1)^2 ≤
      4 * (if sectionMismatch hL D K s then (1 : ℝ) else 0) := by
    by_cases same : (D s).val = (K s).val
    · have off : sectionGaugeOffset hL D K s = 0 := Subtype.ext (sub_eq_zero.mpr same)
      simp [sectionMismatch, same, sectionGaugeSign, off, spinSign]
    · have mismatch : sectionMismatch hL D K s := same
      simp only [ite_eq_left mismatch, mul_one]
      unfold sectionGaugeSign spinSign
      split <;> norm_num
  calc
    _ ≤ syndromeGibbsWeight wX wZ s *
        (4 * (if sectionMismatch hL D K s then (1 : ℝ) else 0)) :=
      mul_le_mul_of_nonneg_left point ((syndromeGibbsLaw wX wZ).weight_nonneg s)
    _ = _ := by ring

/-- For the actual R1-B and integer-lift sections, a common vanishing
bound controls the squared Gibbs distance for every logical character. -/
theorem eventually_native_relay_r1b_gauge_distance_sq {w : ℝ} (cold : plusCriticalPenalty < w) :
    ∃ C > (0 : ℝ), ∃ c > (0 : ℝ),
      Tendsto (fun n => 4 * nativeMismatchEnvelope C c n) atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ (hn : 5 ≤ n) (χ : logicalKernel hn →ₗ[Bit] Bit),
        let D := correctionRepresentative hn (canonicalR1BFullData hn)
        let K := integerLiftFillingSection hn
        (∑ s, syndromeGibbsWeight (fun _ => w) (fun _ => w) s *
          (sectionGaugeSign hn D K χ s - 1)^2) ≤ 4 * nativeMismatchEnvelope C c n := by
  obtain ⟨hw, Kw⟩ := paper_ordered_coupling cold
  let decay := ordered_coupling_free_decay hw Kw
  obtain ⟨C, hC, c, hc, bound⟩ := native_filling_mismatch_eventually_of_free_limit hw decay
  refine ⟨C, hC, c, hc, ?_, ?_⟩
  · simpa only [mul_zero] using (nativeMismatchEnvelope_tendsto (C := C) hc).const_mul 4
  · filter_upwards [bound] with n small
    intro inst hn χ D K
    have mismatch := small hn (canonicalR1BFullData hn) (nativeIntegerFilling hn)
      (nativeIntegerFilling_mismatch_support hn)
    rw [nativeIntegerFilling_eq_integerLiftFillingSection hn] at mismatch
    exact (native_section_gauge_distance_sq hn (fun _ => w) (fun _ => w) D K χ).trans
      (mul_le_mul_of_nonneg_left mismatch (by norm_num))

end
end PaperA.Relay
-/
-- P1 END PaperA.RelaySourceGauge

-- P1 SOURCE PaperA.RelayWholeDecomposition block
/-
module

public import PaperA.RelayCavityFactorization

/-! A nonzero binary observable of an edge set is nonzero on at least
one of its whole occupied components. -/

@[expose] public section
namespace PaperA.Relay.Exchange
noncomputable section
open scoped Classical symmDiff
open PaperA.FK PaperA.Ising PaperA.Components PaperA.Relay.Marked

variable {V E : Type*}

theorem connected_in_closed_subset {G : Graph V E} {S A : Finset E}
    (closed : ∀ e ∈ A, ∀ f ∈ S, Adjacent G e f → f ∈ A)
    {a b : E} (path : Connected (Adjacent G) S a b) :
    (a ∈ A ↔ b ∈ A) ∧ (a ∈ A → Connected (Adjacent G) A a b) := by
  induction path with
  | rel a b h =>
    have right (ha : a ∈ A) := closed a ha b h.2.1 h.2.2
    have left (hb : b ∈ A) := closed b hb a h.1 (adjacent_symm h.2.2)
    exact ⟨⟨right,left⟩,fun ha => .rel _ _ ⟨ha,right ha,h.2.2⟩⟩
  | refl => exact ⟨Iff.rfl,fun _ => .refl _⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm,fun hb => .symm _ _ (ih.2 (ih.1.mpr hb))⟩
  | trans _ _ _ _ _ ih₁ ih₂ =>
    exact ⟨ih₁.1.trans ih₂.1,fun ha => .trans _ _ _ (ih₁.2 ha) (ih₂.2 (ih₁.1.mp ha))⟩

theorem whole_touching_endpoint {G : Graph V E} {S : Finset E} {e : E} (he : e ∈ S) :
    Whole G S (touching G S {G.src e}) := by
  let A := touching G S {G.src e}
  have root : e ∈ A := mem_touching_of_hits he (.inl rfl)
  have closed (p : E) (hp : p ∈ A) (q : E) (hq : q ∈ S) (adj : Adjacent G p q) : q ∈ A :=
    touching_closed hp hq adj
  have path (p : E) (hp : p ∈ A) : Connected (Adjacent G) A e p := by
    obtain ⟨_,q,hq,hit,conn⟩ := Finset.mem_filter.mp hp
    have eq : Connected (Adjacent G) S e q := .rel _ _ ⟨he,hq,G.src e,.inl rfl,hit⟩
    exact (connected_in_closed_subset closed (.trans _ _ _ eq conn)).2 root
  exact ⟨⟨e,root⟩,touching_subset G S _,fun p hp q hq =>
    .trans _ _ _ (.symm _ _ (path p hp)) (path q hq),closed⟩

theorem whole_sdiff_lifts {G : Graph V E} {A S C : Finset E}
    (part : Whole G S A) (component : Whole G (S \ A) C) : Whole G S C := by
  refine ⟨component.nonempty,fun e he => (Finset.mem_sdiff.mp (component.subset he)).1,component.connected,?_⟩
  intro e he g hg adj
  have absent : g ∉ A := fun hg' =>
    (Finset.mem_sdiff.mp (component.subset he)).2 (part.closed g hg' e
      (Finset.mem_sdiff.mp (component.subset he)).1 (adjacent_symm adj))
  exact component.closed e he g (Finset.mem_sdiff.mpr ⟨hg,absent⟩) adj

theorem exists_whole_nonzero_of_linear (G : Graph V E) (F : Bits E →ₗ[Bit] Bit)
    (S : Finset E) (nz : F (edgeBits S) ≠ 0) : ∃ A, Whole G S A ∧ F (edgeBits A) ≠ 0 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have nonempty : S.Nonempty := by
      by_contra absent
      have eq := Finset.not_nonempty_iff_eq_empty.mp absent
      have zero : edgeBits (∅ : Finset E) = 0 := by funext e; simp [edgeBits]
      exact nz (by rw [eq,zero,map_zero])
    obtain ⟨e,he⟩ := nonempty
    let C := touching G S {G.src e}
    have whole : Whole G S C := whole_touching_endpoint he
    by_cases hC : F (edgeBits C) = 0
    · have strict : S \ C ⊂ S := by
        have key : e ∈ C := mem_touching_of_hits he (.inl rfl)
        exact Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.sdiff_subset,fun eq => (Finset.mem_sdiff.mp (eq.symm ▸ he)).2 key⟩
      have split : C ∆ (S \ C) = S := by
        ext y
        simp only [Finset.mem_symmDiff,Finset.mem_sdiff]
        have eq : y ∈ C → y ∈ S := fun h => whole.subset h
        tauto
      have total : F (edgeBits S) = F (edgeBits (S \ C)) := by
        conv_lhs => rw [← split,edgeBits_xor,map_add,hC,zero_add]
      obtain ⟨A,hA,hNZ⟩ := ih _ strict (total ▸ nz)
      exact ⟨A,whole_sdiff_lifts whole hA,hNZ⟩
    · exact ⟨C,whole,hC⟩

end
end PaperA.Relay.Exchange
-/
-- P1 END PaperA.RelayWholeDecomposition

-- P1 SOURCE PaperA.RelayWordMembranePhase block
/-
module

public import PaperA.RelayNativeScanPrefix
public import PaperA.TorusMembraneBasis

/-! The quotient class of a native scan is its cubical face chain.
Six verified membrane coefficients suffice to compute its logical sign. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.Cubical.Grid
open PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.PauliQuotient PaperA.LogicalFiber

variable {L : ℕ} [NeZero L]

def faceWordTwoChain (hL : 5 ≤ L) (w : FaceWord L) : TwoChain L :=
  ⟨recode faceKey (faceWordChain w), recode_faces_grade hL _ (faceWordChain_legal w)⟩

theorem faceWordTwoChain_nil (hL : 5 ≤ L) :
    faceWordTwoChain hL ([] : FaceWord L) = 0 := by
  apply Subtype.ext
  simp [faceWordTwoChain,faceWordChain]

theorem faceWordTwoChain_cons (hL : 5 ≤ L) (p : {p : Face (Fin L) // legalFace p}) (w : FaceWord L) :
    faceWordTwoChain hL (some p :: w) = faceChain hL p + faceWordTwoChain hL w := by
  apply Subtype.ext
  show recode faceKey (atom p.val + faceWordChain w) = atom (faceKey p.val) + recode faceKey (faceWordChain w)
  rw [map_add,recode_atom]

def placeSector (kind : PauliKind) (a b : SectorClass L) : PauliClass L :=
  match kind with
  | .z => (a,b)
  | .x => (b,a)

theorem placeSector_add (kind : PauliKind) (a b c d : SectorClass L) :
    placeSector kind a b + placeSector kind c d = placeSector kind (a+c) (b+d) := by
  cases kind <;> rfl

theorem labelInSector_class (hL : 5 ≤ L) (kind : PauliKind)
    (p : {p : Face (Fin L) // legalFace p}) :
    labelClass hL (labelInSector hL kind p) = placeSector kind (sectorClass (faceChain hL p)) 0 := by
  cases kind <;> simp [labelClass,labelInSector,placeSector]

theorem nativeFaceWord_applied_class (hL : 5 ≤ L) (kind : PauliKind) (w : FaceWord L) :
    appliedClass hL (nativeFaceWord hL kind w) =
      placeSector kind (sectorClass (faceWordTwoChain hL w)) 0 := by
  induction w with
  | nil =>
    rw [faceWordTwoChain_nil]
    cases kind <;> simp [nativeFaceWord,appliedClass,sectorClass,placeSector] <;> rfl
  | cons a w ih =>
    cases a with
    | none => exact ih
    | some p =>
      change labelClass hL (labelInSector hL kind p) + appliedClass hL (nativeFaceWord hL kind w) = _
      rw [ih,labelInSector_class,placeSector_add,zero_add,faceWordTwoChain_cons]
      change _ = placeSector kind ((cubeBoundaries L).mkQ (_ + _)) 0
      rw [map_add]
      rfl

theorem sectorClass_of_matching_membrane (C D : TwoChain L)
    (closedC : d 4 C.val = 0) (closedD : d 4 D.val = 0)
    (coeff : ∀ I : MembraneDirection,
      (torusP 4 C.val) (membraneRepresentative I.val) =
        (torusP 4 D.val) (membraneRepresentative I.val)) :
    sectorClass C = sectorClass D := by
  have projection : torusP 4 C.val = torusP 4 D.val := by
    rw [torusP_twoChain_expansion _ C.property,torusP_twoChain_expansion _ D.property]
    exact Finset.sum_congr rfl fun I _ => by rw [coeff]
  obtain ⟨g,hg,eq⟩ :=
    (torusP_eq_iff_boundary_of_cycles C.property D.property closedC closedD).mp projection
  have rel : C + D = (⟨d 4 g,d_grade hg⟩ : TwoChain L) := Subtype.ext eq.symm
  have cancel : sectorClass C + sectorClass D = 0 := by
    change (cubeBoundaries L).mkQ C + (cubeBoundaries L).mkQ D = 0
    rw [← map_add,rel]
    exact sectorClass_cube_boundary ⟨g,hg⟩
  rw [add_eq_zero_iff_eq_neg] at cancel
  exact cancel.trans (ZModModule.neg_eq_self _)

theorem nativeFaceWord_sign_of_membrane (hL : 5 ≤ L) (base : SyndromeSection hL)
    (χ : logicalKernel hL →ₗ[ZMod 2] ZMod 2) (kind : PauliKind) (s : Syndrome (L := L)) (w : FaceWord L)
    (F₀ F₁ plane : TwoChain L) (untouched : SectorClass L) (sheet : logicalKernel hL)
    (first : (base s).val = placeSector kind (sectorClass F₀) untouched)
    (last : (base (endState hL s (nativeFaceWord hL kind w))).val =
      placeSector kind (sectorClass F₁) untouched)
    (reference : sheet.val = placeSector kind (sectorClass plane) 0)
    (detected : χ sheet = 1)
    (closed : d 4 (F₀ + faceWordTwoChain hL w + F₁ : TwoChain L).val = 0)
    (planeClosed : d 4 plane.val = 0)
    (coeff : ∀ I : MembraneDirection,
      (torusP 4 (F₀ + faceWordTwoChain hL w + F₁ : TwoChain L).val) (membraneRepresentative I.val) =
        (torusP 4 plane.val) (membraneRepresentative I.val)) :
    signProduct hL base χ s (nativeFaceWord hL kind w) = -1 := by
  have classEq := sectorClass_of_matching_membrane _ plane closed planeClosed coeff
  apply signProduct_eq_neg_one_of_closed_class hL base χ s _ sheet detected
  rw [first,last,nativeFaceWord_applied_class,placeSector_add,placeSector_add,add_zero,ZModModule.add_self,reference]
  congr 1

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayWordMembranePhase

-- P1 SOURCE PaperA.NativeParityGuess block
/-
module

public import PaperA.NativeColdExactLifetime

/-! Maximum posterior guessing is bounded by the mass of the more likely
parity class, averaged over the actual syndrome marginal. -/

@[expose] public section
namespace PaperA.CompletePauliLift

noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.PauliQuotient PaperA.LogicalFiber

private theorem posterior_label_le_parity_mass {I : Type*} [Fintype I] (q χ : I → ℝ)
    (nonneg : ∀ x, 0 ≤ q x) (total : ∑ x, q x = 1) (sign : ∀ x, χ x = 1 ∨ χ x = -1)
    (j : I) : q j ≤ (1+|∑ x, q x*χ x|)/2 := by
  have summand (x : I) : 0 ≤ q x * (1+χ j*χ x) := by
    refine mul_nonneg (nonneg x) ?_
    rcases sign j with hj | hj <;> rcases sign x with hx | hx <;> norm_num [hj,hx]
  have diagonal : q j*(1+χ j*χ j) = 2*q j := by
    rcases sign j with hj | hj <;> rw [hj] <;> ring
  have cap := Finset.single_le_sum (f := fun x => q x*(1+χ j*χ x))
    (fun x _ => summand x) (Finset.mem_univ j)
  rw [diagonal] at cap
  have sum : (∑ x, q x*(1+χ j*χ x)) = 1+χ j*(∑ x, q x*χ x) := by
    simp only [mul_add,mul_one,mul_left_comm (q _) (χ j),Finset.sum_add_distrib,
      ← Finset.mul_sum,total]
  rw [sum] at cap
  have avg : χ j*(∑ x, q x*χ x) ≤ |∑ x, q x*χ x| := by
    rcases sign j with hj | hj
    · simpa only [hj,one_mul] using le_abs_self (∑ x, q x*χ x)
    · simpa only [hj,neg_one_mul] using neg_le_abs (∑ x, q x*χ x)
  linarith only [cap,avg]

variable {L : ℕ} [NeZero L]

def warmSourceParityMoment (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (r : Rates L) (origin : Syndrome (L := L) → PauliClass L) (χ : PauliClass L → ℝ)
    (t : ℝ) (s : Syndrome (L := L)) : ℝ :=
  ∑ x : SyndromeFiber hL s, warmSourcePosterior hL wX wZ r origin t x.val * χ x.val

set_option maxHeartbeats 850000 in
/-- The native maximum-posterior probability is bounded by the Gibbs
second moment of any parity on the physical Pauli quotient. -/
theorem warmSourceGuessMass_le_parity_second_moment (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (r : Rates L) (hkms : ∀ a ω, r a (-ω) = Real.exp (-ω) * r a ω)
    (hr : ∀ a ω, 0 ≤ r a ω) (origin : Syndrome (L := L) → PauliClass L)
    (ho : ∀ s, syndrome hL (origin s) = s) (χ : PauliClass L → ℝ)
    (sign : ∀ x, χ x = 1 ∨ χ x = -1) (t : ℝ) (ht : 0 ≤ t) :
    warmSourceGuessMass hL wX wZ r origin ho t ≤
      (1+Real.sqrt (∑ s, syndromeGibbsWeight wX wZ s *
        (warmSourceParityMoment hL wX wZ r origin χ t s)^2))/2 := by
  let π := syndromeGibbsWeight wX wZ
  let b := warmSourceParityMoment hL wX wZ r origin χ t
  have πn (s : Syndrome (L := L)) : 0 ≤ π s := (syndromeGibbsLaw wX wZ).weight_nonneg s
  have πsum : ∑ s, π s = 1 := (syndromeGibbsLaw wX wZ).normalized
  have point (s : Syndrome (L := L)) :
      warmSourcePosterior hL wX wZ r origin t (warmSourceBestLabel hL wX wZ r origin ho t s).val ≤
        (1+|b s|)/2 :=
    posterior_label_le_parity_mass (fun x : SyndromeFiber hL s => warmSourcePosterior hL wX wZ r origin t x.val)
      (fun x => χ x.val) (fun x => warmSourcePosterior_nonneg hL wX wZ r hkms hr origin t ht x.val)
      (warmSourcePosterior_sum_fiber hL wX wZ r origin ho t s) (fun x => sign x.val) _
  have cross (s : Syndrome (L := L)) : Real.sqrt (π s)*(Real.sqrt (π s)*|b s|) = π s*|b s| := by
    rw [← mul_assoc,Real.mul_self_sqrt (πn s)]
  have square (s : Syndrome (L := L)) : (Real.sqrt (π s)*|b s|)^2 = π s*(b s)^2 := by
    rw [mul_pow,Real.sq_sqrt (πn s),sq_abs]
  have cauchy := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun s => Real.sqrt (π s)) (fun s => Real.sqrt (π s)*|b s|)
  simp only [cross,Real.sq_sqrt (πn _),square,πsum,Real.sqrt_one,one_mul] at cauchy
  calc
    _ ≤ ∑ s, π s*((1+|b s|)/2) := Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (point s) (πn s))
    _ = (1+∑ s, π s*|b s|)/2 := by
      simp only [← mul_div_assoc,mul_add,mul_one,← Finset.sum_div,Finset.sum_add_distrib,πsum]
    _ ≤ _ := div_le_div_of_nonneg_right (add_le_add le_rfl cauchy) (by norm_num)

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.NativeParityGuess

-- P1 SOURCE PaperA.NativeParityResponse block
/-
module

public import PaperA.NativeParityGuess

/-! The character projection of the native initialized distribution
evolves as the character observable on the physical Pauli quotient. -/

@[expose] public section
namespace PaperA.CompletePauliLift

noncomputable section
open scoped Classical BigOperators Matrix Matrix.Norms.Operator
open Matrix PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.PauliQuotient PaperA.LogicalFiber PaperA.FiniteChainEvolution
open PaperA.LogicalSignDecomposition PaperA.PauliSlabPotential PaperA.Ising PaperA.FK

variable {L : ℕ} [NeZero L]

def nativeParityObservable (hL : 5 ≤ L) (D : ∀ s, SyndromeFiber hL s)
    (χ : logicalKernel hL →ₗ[Bit] Bit) (x : PauliClass L) : ℝ :=
  spinSign (χ (fiberEquivKernel hL (syndrome hL x) (D (syndrome hL x)) ⟨x,rfl⟩))

theorem nativeParityObservable_sign (hL : 5 ≤ L) (D : ∀ s, SyndromeFiber hL s)
    (χ : logicalKernel hL →ₗ[Bit] Bit) (x : PauliClass L) :
    nativeParityObservable hL D χ x = 1 ∨ nativeParityObservable hL D χ x = -1 := by
  unfold nativeParityObservable spinSign
  split <;> simp

theorem nativeParityObservable_sq (hL : 5 ≤ L) (D : ∀ s, SyndromeFiber hL s)
    (χ : logicalKernel hL →ₗ[Bit] Bit) (x : PauliClass L) : nativeParityObservable hL D χ x^2 = 1 := by
  rcases nativeParityObservable_sign hL D χ x with h | h <;> norm_num [h]

private theorem observable_at_section (hL : 5 ≤ L) (D : ∀ s, SyndromeFiber hL s)
    (χ : logicalKernel hL →ₗ[Bit] Bit) (s : Syndrome (L := L)) :
    nativeParityObservable hL D χ (D s).val = 1 := by
  have zero : fiberEquivKernel hL (syndrome hL (D s).val) (D (syndrome hL (D s).val))
      ⟨(D s).val,rfl⟩ = 0 := by
    apply Subtype.ext
    change (D s).val-(D (syndrome hL (D s).val)).val = 0
    rw [(D s).property,sub_self]
  simp [nativeParityObservable,zero,spinSign]

private theorem observable_add_kernel (hL : 5 ≤ L) (D : ∀ s, SyndromeFiber hL s)
    (χ : logicalKernel hL →ₗ[Bit] Bit) (x : PauliClass L) (k : logicalKernel hL) :
    nativeParityObservable hL D χ (x+k.val) = nativeParityObservable hL D χ x * spinSign (χ k) := by
  have coord : fiberEquivKernel hL (syndrome hL (x+k.val)) (D (syndrome hL (x+k.val))) ⟨_,rfl⟩ =
      fiberEquivKernel hL (syndrome hL x) (D (syndrome hL x)) ⟨_,rfl⟩ + k := by
    apply Subtype.ext
    change x+k.val-(D (syndrome hL (x+k.val))).val = x-(D (syndrome hL x)).val+k.val
    rw [syndrome_add_kernel]
    abel
  rw [nativeParityObservable,coord,map_add,spinSign_add]
  rfl

private def characterProjection (hL : 5 ≤ L) (χ : logicalKernel hL →ₗ[Bit] Bit) :
    (PauliClass L → ℝ) →ₗ[ℝ] (PauliClass L → ℝ) :=
  ((4096 : ℝ)⁻¹) • ∑ k : logicalKernel hL, spinSign (χ k) • translate hL k

set_option maxHeartbeats 850000 in
private theorem projection_formula (hL : 5 ≤ L) (D : ∀ s, SyndromeFiber hL s)
    (χ : logicalKernel hL →ₗ[Bit] Bit) (f : PauliClass L → ℝ) (x : PauliClass L) :
    characterProjection hL χ f x = nativeParityObservable hL D χ x *
      ((∑ y : SyndromeFiber hL (syndrome hL x), f y.val * nativeParityObservable hL D χ y.val)/4096) := by
  let e := (fiberEquivKernel hL (syndrome hL x) ⟨x,rfl⟩).symm
  have val (k : logicalKernel hL) : (e k).val = k.val+x := rfl
  have square := nativeParityObservable_sq hL D χ x
  rw [← Equiv.sum_comp e (fun y : SyndromeFiber hL (syndrome hL x) =>
    f y.val * nativeParityObservable hL D χ y.val)]
  simp only [characterProjection,LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,LinearMap.sum_apply,
    Finset.sum_apply,translate,LinearMap.funLeft_apply,val,add_comm _ x]
  rw [Finset.mul_sum,Finset.sum_div,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [observable_add_kernel hL D χ x k]
  linear_combination -(4096 : ℝ)⁻¹ * f (x+k.val) * spinSign (χ k) * square

set_option maxHeartbeats 850000 in
private theorem projection_evolve (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) (r : Rates L)
    (χ : logicalKernel hL →ₗ[Bit] Bit) (t : ℝ) (f : PauliClass L → ℝ) :
    characterProjection hL χ (evolve (generator hL wX wZ r) t f) =
      evolve (generator hL wX wZ r) t (characterProjection hL χ f) := by
  let Q := generator hL wX wZ r
  let P := LinearMap.toMatrix' (characterProjection hL χ)
  let K := NormedSpace.exp (t • Q)
  have translate_commute (k : logicalKernel hL) :
      Q.mulVecLin.comp (translate hL k) = (translate hL k).comp Q.mulVecLin := by
    apply LinearMap.ext
    intro g
    funext x
    change (generator hL wX wZ r *ᵥ translate hL k g) x = (generator hL wX wZ r *ᵥ g) (x+k.val)
    have moveShift (a : SingleFaceLabel L) : move hL a x+k.val = move hL a (x+k.val) :=
      add_right_comm x _ _
    rw [generator_mulVec,generator_mulVec]
    simp only [translate,LinearMap.funLeft_apply,moveShift,rate,syndrome_add_kernel hL x k]
  have hP : Matrix.toLin' P = characterProjection hL χ := Matrix.toLin'_toMatrix' _
  have hgen : Commute P Q := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_mul,hP]
    symm
    apply LinearMap.ext
    intro g
    simp only [characterProjection,LinearMap.comp_apply,LinearMap.smul_apply,LinearMap.sum_apply,map_smul,map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    exact congrArg (fun F : (PauliClass L → ℝ) →ₗ[ℝ] (PauliClass L → ℝ) => spinSign (χ k) • F g)
      (translate_commute k)
  have hK : Commute P K := (hgen.smul_right t).exp_right
  have hmul (g : PauliClass L → ℝ) : P *ᵥ g = characterProjection hL χ g := LinearMap.toMatrix'_mulVec _ _
  change characterProjection hL χ (K *ᵥ f) = K *ᵥ characterProjection hL χ f
  rw [← hmul,← hmul,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hK.eq]

def nativeParityResponse (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) (r : Rates L)
    (D : ∀ s, SyndromeFiber hL s) (χ : logicalKernel hL →ₗ[Bit] Bit) (t : ℝ) : ℝ :=
  let c := nativeParityObservable hL D χ
  weightedPairing hL wX wZ c (evolve (generator hL wX wZ r) t c)

set_option maxHeartbeats 1000000 in
theorem nativeParityResponse_double_eq_posterior (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (r : Rates L) (hkms : ∀ a ω, r a (-ω) = Real.exp (-ω) * r a ω)
    (D : ∀ s, SyndromeFiber hL s) (χ : logicalKernel hL →ₗ[Bit] Bit) (t : ℝ) :
    nativeParityResponse hL wX wZ r D χ (2*t) = ∑ s, syndromeGibbsWeight wX wZ s *
      (warmSourceParityMoment hL wX wZ r (fun s => (D s).val) (nativeParityObservable hL D χ) t s)^2 := by
  let c := nativeParityObservable hL D χ
  let origin (s : Syndrome (L := L)) := (D s).val
  let Q := generator hL wX wZ r
  let f₀ := centeredWarmDensity hL origin
  let f (x : PauliClass L) := 1+f₀ x
  let b := warmSourceParityMoment hL wX wZ r origin c t
  have projection : characterProjection hL χ f = c := by
    funext x
    let s := syndrome hL x
    rw [projection_formula hL D]
    change c x*((∑ y : SyndromeFiber hL s, f y.val*c y.val)/4096) = c x
    have shape (y : SyndromeFiber hL s) : f y.val = if y = D s then 4096 else 0 := by
      have read : y.val = (D (syndrome hL y.val)).val ↔ y = D s := by
        rw [y.property]
        exact ⟨Subtype.ext, congrArg Subtype.val⟩
      simp [f,f₀,centeredWarmDensity,origin,read]
    rw [Finset.sum_eq_single (D s)]
    · rw [shape,ite_eq_left rfl,show c (D s).val = 1 from observable_at_section hL D χ s]
      ring
    · intro y _ h
      rw [shape,ite_eq_right h,zero_mul]
    · simp
  have posterior_read (x : PauliClass L) : evolve Q t f x =
      4096*warmSourcePosterior hL wX wZ r origin t x := by
    have one := evolve_of_mulVec_zero Q (fun _ => 1) (generator_mulVec_one hL wX wZ r) t x
    change evolve Q t ((fun _ => 1)+f₀) x = 4096*warmSourcePosterior hL wX wZ r origin t x
    unfold evolve at one ⊢
    rw [mulVec_add,Pi.add_apply,one]
    change 1 + evolve Q t f₀ x = _
    unfold warmSourcePosterior
    ring
  have evolution (x : PauliClass L) : evolve Q t c x = c x*b (syndrome hL x) := by
    have projected : characterProjection hL χ (evolve Q t f) = evolve Q t c := by
      rw [projection_evolve hL wX wZ r χ,projection]
    rw [← projected,projection_formula hL D]
    simp only [posterior_read,mul_assoc,← Finset.mul_sum,b,warmSourceParityMoment]
    ring
  change weightedPairing hL wX wZ c (evolve Q (2*t) c) = ∑ s, syndromeGibbsWeight wX wZ s * (b s)^2
  rw [two_mul,evolve_add,weightedPairing_evolve_selfadjoint hL wX wZ r hkms]
  change weightedPairing hL wX wZ (evolve Q t c) (evolve Q t c) = _
  unfold weightedPairing
  simp_rw [evolution]
  rw [← Finset.sum_fiberwise Finset.univ (syndrome hL)]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_subtype (p := fun x => syndrome hL x = s)
    (F := inferInstanceAs (Fintype (SyndromeFiber hL s))) _ (by simp)]
  have term (y : SyndromeFiber hL s) : weight hL wX wZ y.val*(c y.val*b (syndrome hL y.val))*
      (c y.val*b (syndrome hL y.val)) = weight hL wX wZ y.val*(b s)^2 := by
    rw [y.property]
    have sq : c y.val ^ 2 = 1 := nativeParityObservable_sq hL D χ y.val
    linear_combination weight hL wX wZ y.val*(b s)^2*sq
  simp only [term,← Finset.sum_mul]
  exact congrArg (fun z : ℝ => z*(b s)^2) (weight_sum_fiber hL wX wZ s)

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.NativeParityResponse

-- P1 SOURCE PaperA.FiniteBlockRedraw block
/-
module

public import PaperA.RelayChamberPositivePaths
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Conditional independent redraw on the fibers of a finite tag map.
Its paired quadratic form is the squared conditional deviation. -/

@[expose] public section
namespace PaperA.Relay

noncomputable section
open scoped Classical BigOperators

variable {Ω B : Type*} [Fintype Ω] [Fintype B]

def blockMass (τ : Ω → B) (ν : Ω → ℝ) (b : B) : ℝ :=
  ∑ x, if τ x = b then ν x else 0

def blockConditional (τ : Ω → B) (ν : Ω → ℝ) (b : B) (x : Ω) : ℝ :=
  if τ x = b then ν x / blockMass τ ν b else 0

omit [Fintype B] in
private theorem blockMass_nonneg (τ : Ω → B) {ν : Ω → ℝ} (pos : ∀ x, 0 ≤ ν x) (b : B) :
    0 ≤ blockMass τ ν b := Finset.sum_nonneg fun x _ => by split <;> simp [pos]

omit [Fintype B] in
private theorem blockConditional_nonneg (τ : Ω → B) {ν : Ω → ℝ} (pos : ∀ x, 0 ≤ ν x) (b : B) (x : Ω) :
    0 ≤ blockConditional τ ν b x := by
  unfold blockConditional
  split
  · exact div_nonneg (pos x) (blockMass_nonneg τ pos b)
  · exact le_rfl

omit [Fintype B] in
private theorem blockConditional_sum (τ : Ω → B) (ν : Ω → ℝ) (b : B) (nz : blockMass τ ν b ≠ 0) :
    ∑ x, blockConditional τ ν b x = 1 := by
  calc
    _ = ∑ x, (if τ x = b then ν x else 0)/blockMass τ ν b := by simp only [ite_div,zero_div,blockConditional]
    _ = _ := by rw [← Finset.sum_div]; exact div_self nz

private theorem blockConditional_marginal (τ : Ω → B) {ν : Ω → ℝ} (pos : ∀ x, 0 < ν x) (x : Ω) :
    ∑ b, blockMass τ ν b * blockConditional τ ν b x = ν x := by
  rw [Finset.sum_eq_single (τ x)]
  · simp only [blockConditional,ite_true]
    have lower : ν x ≤ blockMass τ ν (τ x) := by
      have h := Finset.single_le_sum (f := fun y => if τ y = τ x then ν y else 0)
        (fun y _ => by split <;> simp [(pos y).le]) (Finset.mem_univ x)
      simpa only [ite_true,blockMass] using h
    field_simp [(pos x |>.trans_le lower).ne']
  · intro b _ neq
    simp [blockConditional,Ne.symm neq]
  · simp

def blockRedrawPair (τ : Ω → B) (ν : Ω → ℝ) (p : B × Ω × Ω) : ℝ :=
  blockMass τ ν p.1 * (blockConditional τ ν p.1 p.2.1 * blockConditional τ ν p.1 p.2.2)

def blockRedrawVariance (τ : Ω → B) (ν : Ω → ℝ) (f : Ω → ℝ) : ℝ :=
  ∑ p : B × Ω × Ω, (blockRedrawPair τ ν p / 2)*(f p.2.2-f p.2.1)^2

def blockParityDisagreement (τ : Ω → B) (ν : Ω → ℝ) (χ : Ω → ℝ) : ℝ :=
  ∑ p : B × Ω × Ω, if χ p.2.1 ≠ χ p.2.2 then blockRedrawPair τ ν p else 0

omit [Fintype B] in
private theorem pair_nonneg (τ : Ω → B) {ν : Ω → ℝ} (pos : ∀ x, 0 ≤ ν x) (p : B × Ω × Ω) :
    0 ≤ blockRedrawPair τ ν p := mul_nonneg (blockMass_nonneg τ pos p.1)
      (mul_nonneg (blockConditional_nonneg τ pos p.1 p.2.1) (blockConditional_nonneg τ pos p.1 p.2.2))

theorem blockRedrawVariance_eq_conditional_variance (τ : Ω → B) (ν : Ω → ℝ) (f : Ω → ℝ) :
    blockRedrawVariance τ ν f = ∑ b, blockMass τ ν b *
      ((∑ x, blockConditional τ ν b x*f x^2)-(∑ x, blockConditional τ ν b x*f x)^2) := by
  unfold blockRedrawVariance
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  by_cases zero : blockMass τ ν b = 0
  · simp [blockRedrawPair,zero]
  · let μ := blockConditional τ ν b
    calc
      _ = (blockMass τ ν b/2)*∑ p : Ω × Ω, (μ p.1*μ p.2)*(f p.2-f p.1)^2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        simp only [blockRedrawPair,μ]
        ring
      _ = _ := by
        rw [Tube.chamber_variance_pair_identity μ (blockConditional_sum τ ν b zero) f]
        ring

theorem blockRedrawVariance_le_normSq (τ : Ω → B) {ν : Ω → ℝ} (pos : ∀ x, 0 < ν x) (f : Ω → ℝ) :
    blockRedrawVariance τ ν f ≤ ∑ x, ν x*f x^2 := by
  rw [blockRedrawVariance_eq_conditional_variance]
  calc
    _ ≤ ∑ b, blockMass τ ν b*(∑ x, blockConditional τ ν b x*f x^2) := by
      exact Finset.sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left
        (sub_le_self _ (sq_nonneg _)) (blockMass_nonneg τ (fun x => (pos x).le) b))
    _ = _ := by
      simp only [Finset.mul_sum,← mul_assoc]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul,blockConditional_marginal τ pos]

def blockConditionalExpectation (τ : Ω → B) (ν f : Ω → ℝ) (x : Ω) : ℝ :=
  ∑ y, blockConditional τ ν (τ x) y * f y

/-- This deviation is exactly the squared weighted norm of `(I-P)f`,
where `P` conditions on the supplied block tag. -/
theorem blockRedrawVariance_eq_deviation (τ : Ω → B) {ν : Ω → ℝ} (pos : ∀ x, 0 < ν x) (f : Ω → ℝ) :
    blockRedrawVariance τ ν f = ∑ x, ν x * (f x-blockConditionalExpectation τ ν f x)^2 := by
  rw [blockRedrawVariance_eq_conditional_variance]
  let m (b : B) := ∑ x, blockConditional τ ν b x*f x
  calc
    _ = ∑ b, blockMass τ ν b * ∑ x, blockConditional τ ν b x*(f x-m b)^2 := by
      apply Finset.sum_congr rfl
      intro b _
      by_cases zero : blockMass τ ν b = 0
      · simp [zero]
      · have term (x : Ω) : blockConditional τ ν b x * (f x-m b)^2 =
            blockConditional τ ν b x*f x^2 -
              (2*m b)*(blockConditional τ ν b x*f x) + (m b)^2*blockConditional τ ν b x := by ring
        simp only [term,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
          blockConditional_sum τ ν b zero,mul_one]
        change blockMass τ ν b * (_-(m b)^2) = blockMass τ ν b * (_-(2*m b)*m b+(m b)^2)
        ring
    _ = ∑ b, ∑ x, (blockMass τ ν b*blockConditional τ ν b x) *
        (f x-blockConditionalExpectation τ ν f x)^2 := by
      simp only [Finset.mul_sum,← mul_assoc]
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro x _
      by_cases eq : τ x = b
      · simp [blockConditionalExpectation,eq,m]
      · simp [blockConditional,eq]
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul,blockConditional_marginal τ pos]

theorem blockRedrawVariance_parity (τ : Ω → B) (ν : Ω → ℝ) (χ : Ω → ℝ)
    (sign : ∀ x, χ x = 1 ∨ χ x = -1) :
    blockRedrawVariance τ ν χ = 2*blockParityDisagreement τ ν χ := by
  unfold blockRedrawVariance blockParityDisagreement
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rcases sign p.2.1 with h | h <;> rcases sign p.2.2 with k | k <;> norm_num [h,k] <;> ring

theorem blockRedrawVariance_sqrt_add_le (τ : Ω → B) {ν : Ω → ℝ} (pos : ∀ x, 0 ≤ ν x)
    (f g : Ω → ℝ) : Real.sqrt (blockRedrawVariance τ ν (f+g)) ≤
      Real.sqrt (blockRedrawVariance τ ν f)+Real.sqrt (blockRedrawVariance τ ν g) := by
  let vector (u : Ω → ℝ) : EuclideanSpace ℝ (B × Ω × Ω) := WithLp.toLp 2
    (fun p => Real.sqrt (blockRedrawPair τ ν p/2)*(u p.2.2-u p.2.1))
  have norm (u) : ‖vector u‖ = Real.sqrt (blockRedrawVariance τ ν u) := by
    rw [EuclideanSpace.norm_eq,blockRedrawVariance]
    congr 1
    apply Finset.sum_congr rfl
    intro p _
    change ‖Real.sqrt (blockRedrawPair τ ν p/2)*(u p.2.2-u p.2.1)‖^2 = _
    rw [Real.norm_eq_abs,sq_abs,mul_pow,Real.sq_sqrt (div_nonneg (pair_nonneg τ pos p) (by norm_num))]
  have vector_add : vector (f+g) = vector f + vector g := by
    ext p
    change _ * ((f p.2.2+g p.2.2)-(f p.2.1+g p.2.1)) = _
    change _ = _*(f p.2.2-f p.2.1) + _*(g p.2.2-g p.2.1)
    ring
  rw [← norm,vector_add,← norm f,← norm g]
  exact norm_add_le _ _

end
end PaperA.Relay
-/
-- P1 END PaperA.FiniteBlockRedraw

-- P1 SOURCE PaperA.SignedParityRedraw block
/-
module

public import PaperA.RelaySignedSpectral

/-! The maximum principle for the signed resolvent and the parity loss
estimate from a conditional-variance comparison. -/

@[expose] public section
namespace PaperA.Relay

noncomputable section
open scoped BigOperators Classical Matrix
open Matrix PaperA.FiniteChainEvolution

variable {S A : Type*} [Fintype S] [Fintype A]

theorem SignedSystem.abs_resolventVector_le_one (M : SignedSystem S A) {ζ : ℝ} (hζ : 0 < ζ)
    (x : S) : |M.resolventVector ζ hζ x| ≤ 1 := by
  let u := M.resolventVector ζ hζ
  obtain ⟨s,_,maximum⟩ := Finset.exists_max_image (Finset.univ : Finset S) (fun s => |u s|)
    ⟨x,Finset.mem_univ _⟩
  have point (a : A) : 0 ≤ u s * M.diff u s a := by
    have abs_sign : |M.sign s a| = 1 := by rw [← Real.sqrt_sq_eq_abs,M.sign_sq,Real.sqrt_one]
    have cross : u s*(M.sign s a*u (M.jump s a)) ≤ (u s)^2 := by
      apply (le_abs_self _).trans
      rw [abs_mul,abs_mul,abs_sign,one_mul,← sq_abs, sq]
      exact mul_le_mul_of_nonneg_left (maximum _ (Finset.mem_univ _)) (abs_nonneg _)
    unfold SignedSystem.diff
    nlinarith only [cross]
  have lap : 0 ≤ u s*M.laplacian u s := by
    rw [M.laplacian_apply,Finset.mul_sum]
    exact Finset.sum_nonneg fun a _ => by
      rw [mul_left_comm]
      exact mul_nonneg (M.rate_nonneg s a) (point a)
  have solve := congrFun (M.shifted_resolventVector ζ hζ) s
  rw [M.shifted_apply] at solve
  change M.laplacian u s+ζ*u s = ζ at solve
  have sq : (u s)^2 ≤ u s := (mul_le_mul_iff_right₀ hζ).mp (by
    nlinarith only [lap,congrArg (fun y : ℝ => y*u s) solve])
  have lower : 0 ≤ u s := (sq_nonneg _).trans sq
  have upper : u s ≤ 1 := by nlinarith only [sq,sq_nonneg (u s-1)]
  exact (maximum _ (Finset.mem_univ _)).trans (by rwa [abs_of_nonneg lower])

private theorem sqrt_add_le_sum {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a+b) ≤ Real.sqrt a+Real.sqrt b := by
  apply (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (by positivity) (by decide : 2 ≠ 0)).mp
  rw [Real.sq_sqrt (add_nonneg ha hb)]
  nlinarith only [Real.sq_sqrt ha,Real.sq_sqrt hb,mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

private theorem squared_weighted_sum {a b k : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 ≤ k) :
    (Real.sqrt a+Real.sqrt (k*b))^2 ≤ (1+k)*(a+b) := by
  rw [Real.sqrt_mul hk]
  have h : (Real.sqrt a+Real.sqrt k*Real.sqrt b)^2 ≤
      (1+(Real.sqrt k)^2)*((Real.sqrt a)^2+(Real.sqrt b)^2) := by
    nlinarith only [sq_nonneg (Real.sqrt k*Real.sqrt a-Real.sqrt b)]
  rwa [Real.sq_sqrt hk,Real.sq_sqrt ha,Real.sq_sqrt hb] at h

/-- Resolvent proof of the local-redraw estimate. `B` is the conditional
variance of the lifted character times a syndrome function. -/
theorem SignedSystem.parity_loss_of_block_variance [DecidableEq S] (M : SignedSystem S A)
    (B : (S → ℝ) → ℝ) {p Θ δ t : ℝ} (hΘ : 0 ≤ Θ) (hδ : 0 ≤ δ) (ht : 0 < t)
    (parity : B (fun _ => 1) = 2*p)
    (triangle : ∀ u, Real.sqrt (B (fun _ => 1)) ≤
      Real.sqrt (B (fun s => 1-u s))+Real.sqrt (B u))
    (contract : ∀ u, B u ≤ M.normSq u)
    (compare : ∀ u, (∀ s, |u s| ≤ 1) → B u ≤ Θ*M.energy u+δ) :
    (max (Real.sqrt (2*p)-Real.sqrt δ) 0)^2 * (t/(t+Θ)) ≤
      1 - M.dot (fun _ => 1) (evolve M.laplacian.toMatrix' (-t) (fun _ => 1)) := by
  let ζ := t⁻¹
  have hz : 0 < ζ := inv_pos.mpr ht
  let u := M.resolventVector ζ hz
  let a := M.normSq (fun s => 1-u s)
  let b := M.energy u/ζ
  let k := Θ*ζ
  have ha : 0 ≤ a := M.normSq_nonneg _
  have hb : 0 ≤ b := div_nonneg (M.energy_nonneg _) hz.le
  have hk : 0 ≤ k := mul_nonneg hΘ hz.le
  have energy : k*b = Θ*M.energy u := by dsimp only [k,b]; field_simp [hz.ne']
  have abs_u : ∀ s, |u s| ≤ 1 := M.abs_resolventVector_le_one hz
  have contribution : Real.sqrt (2*p)-Real.sqrt δ ≤ Real.sqrt a+Real.sqrt (k*b) := by
    have tri := triangle u
    rw [parity] at tri
    have first := Real.sqrt_le_sqrt (contract (fun s => 1-u s))
    have second := (Real.sqrt_le_sqrt (compare u abs_u)).trans
      (sqrt_add_le_sum (mul_nonneg hΘ (M.energy_nonneg u)) hδ)
    rw [energy]
    linarith only [tri,first,second]
  have sq := pow_le_pow_left₀ (le_max_right _ _) (max_le contribution (by positivity)) 2
  have norm_energy : a+b = 1-M.resolventMean ζ hz := by
    dsimp only [a,b,u]
    rw [M.resolvent_energy, mul_div_cancel_left₀ _ hz.ne', M.complement_normSq]
    unfold SignedSystem.resolventMean
    ring
  have spectral := (M.correlation_inv_time_le_resolvent hz (fun _ => 1)).2.1
  have inv : ζ⁻¹ = t := inv_inv t
  rw [inv] at spectral
  have E : a+b ≤ 1-M.dot (fun _ => 1) (evolve M.laplacian.toMatrix' (-t) (fun _ => 1)) := by
    rw [norm_energy]
    linarith only [spectral]
  have C := sq.trans ((squared_weighted_sum ha hb hk).trans (mul_le_mul_of_nonneg_left E (by positivity)))
  have positive : 0 < t+Θ := add_pos_of_pos_of_nonneg ht hΘ
  have factor : 1+k = (t+Θ)/t := by dsimp only [k,ζ]; field_simp [ht.ne']
  rw [factor,div_mul_eq_mul_div] at C
  rw [← mul_div_assoc]
  apply (div_le_iff₀ positive).mpr
  simpa only [mul_comm (t+Θ)] using (le_div_iff₀ ht).mp C

end
end PaperA.Relay
-/
-- P1 END PaperA.SignedParityRedraw

-- P1 SOURCE PaperA.ParityRedrawLifetime block
/-
module

public import PaperA.Targets

/-! From the parity guessing and loss inequalities to the lifetime bound
with the paper's initial-interval convention. -/

@[expose] public section
namespace PaperA.Targets

noncomputable section
open scoped ENNReal

theorem lifetime_le_of_parity_redraw {error response : ℝ → ℝ} {ε V Θ : ℝ}
    (eps_pos : 0 < ε) (eps_lt : ε < 1) (time_nonneg : 0 ≤ Θ)
    (guess : ∀ t, 0 ≤ t → 1-Real.sqrt (response (2*t)) ≤ error t)
    (loss : ∀ t, 0 < t → V*t/(t+Θ) ≤ 1-response t)
    (strict : 2*ε-ε^2 < V) :
    lifetime error ε ≤ ENNReal.ofReal (Θ*(2*ε-ε^2)/(2*(V-(2*ε-ε^2)))) := by
  let z := 2*ε-ε^2
  let cutoff := Θ*z/(2*(V-z))
  have zpos : 0 < z := by
    have h : 0 < ε*(2-ε) := mul_pos eps_pos (by linarith)
    dsimp only [z]
    linarith only [h]
  have gap : 0 < V-z := sub_pos.mpr strict
  have cutoff_nonneg : 0 ≤ cutoff := by dsimp only [cutoff]; positivity
  change lifetime error ε ≤ ENNReal.ofReal cutoff
  unfold lifetime
  refine iSup_le fun t => iSup_le fun nonneg => iSup_le fun good => ENNReal.ofReal_le_ofReal ?_
  by_contra! beyond
  have positive : 0 < t := cutoff_nonneg.trans_lt beyond
  have accepted : error t ≤ ε := good t ⟨nonneg,le_rfl⟩
  have sqrt_lower : 1-ε ≤ Real.sqrt (response (2*t)) := by linarith only [guess t nonneg, accepted]
  have response_pos : 0 < response (2*t) := Real.sqrt_pos.mp ((sub_pos.mpr eps_lt).trans_le sqrt_lower)
  have squared := pow_le_pow_left₀ (sub_nonneg.mpr eps_lt.le) sqrt_lower 2
  rw [Real.sq_sqrt response_pos.le] at squared
  have complement : 1-response (2*t) ≤ z := by dsimp only [z]; nlinarith only [squared]
  have den : 0 < 2*t+Θ := by positivity
  have beyond' : Θ*z < t*(2*(V-z)) := (div_lt_iff₀ (by positivity)).mp beyond
  have too_late : z < V*(2*t)/(2*t+Θ) := (lt_div_iff₀ den).mpr (by nlinarith only [beyond'])
  exact (not_lt_of_ge ((loss (2*t) (by positivity)).trans complement)) too_late

end
end PaperA.Targets
-/
-- P1 END PaperA.ParityRedrawLifetime

-- P1 SOURCE PaperA.NativeParityBlockLoss block
/-
module

public import PaperA.NativeParityResponse
public import PaperA.FiniteBlockRedraw
public import PaperA.SignedParityRedraw
public import PaperA.ParityRedrawLifetime

/-! The local-redraw bound for a logical parity of the native Pauli
process, with the comparison stated on its full physical Dirichlet form. -/

@[expose] public section
namespace PaperA.CompletePauliLift

noncomputable section
open scoped Classical BigOperators Matrix Matrix.Norms.Operator
open Matrix PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.PauliQuotient PaperA.LogicalFiber PaperA.FiniteChainEvolution
open PaperA.Relay PaperA.Ising PaperA.FK PaperA.PauliSlabPotential
open PaperA.LogicalSignDecomposition
open PaperA.NativePauli PaperA.NativeDavies PaperA.NativeCheckAlgebra PaperA.DiamondNorm PaperA.AllDecoderConverse

variable {L : ℕ} [NeZero L]

private def liftParity (hL : 5 ≤ L) (D : SyndromeSection hL)
    (χ : logicalKernel hL →ₗ[Bit] Bit) (f : Syndrome (L := L) → ℝ) (x : PauliClass L) : ℝ :=
  nativeParityObservable hL D χ x * f (syndrome hL x)

private theorem observable_move (hL : 5 ≤ L) (D : SyndromeSection hL)
    (χ : logicalKernel hL →ₗ[Bit] Bit) (x : PauliClass L) (a : SingleFaceLabel L) :
    nativeParityObservable hL D χ (move hL a x) =
      nativeParityObservable hL D χ x * spinSign (χ (sectionIncrement hL D (syndrome hL x) a)) := by
  let k := sectionIncrement hL D (syndrome hL x) a
  have residue : fiberEquivKernel hL (syndrome hL (move hL a x)) (D (syndrome hL (move hL a x)))
      ⟨_,rfl⟩ = fiberEquivKernel hL (syndrome hL x) (D (syndrome hL x)) ⟨_,rfl⟩ + k := by
    apply Subtype.ext
    change move hL a x-(D (syndrome hL (move hL a x))).val =
      x-(D (syndrome hL x)).val+
        (move hL a (D (syndrome hL x)).val-(D (updateSyndrome hL a (syndrome hL x))).val)
    rw [syndrome_move]
    unfold move
    abel
  rw [nativeParityObservable,residue,map_add,spinSign_add]
  rfl

private theorem generator_mulVec_liftParity (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (D : SyndromeSection hL) (χ : logicalKernel hL →ₗ[Bit] Bit) (R : SingleFaceKMSRates (L := L))
    (f : Syndrome (L := L) → ℝ) (x : PauliClass L) :
    let M := nativeKMSSignedSystem hL wX wZ D χ R
    (generator hL wX wZ R.rate *ᵥ liftParity hL D χ f) x =
      -liftParity hL D χ (M.laplacian f) x := by
  intro M
  rw [generator_mulVec]
  simp only [liftParity,SignedSystem.laplacian_apply,Finset.mul_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [observable_move,syndrome_move]
  change R.rate a (bohrDrop hL wX wZ a (syndrome hL x)) *
      (nativeParityObservable hL D χ x * spinSign (χ (sectionIncrement hL D (syndrome hL x) a)) *
        f (updateSyndrome hL a (syndrome hL x)) - nativeParityObservable hL D χ x * f (syndrome hL x)) =
    -(nativeParityObservable hL D χ x * (R.rate a (bohrDrop hL wX wZ a (syndrome hL x)) *
      (f (syndrome hL x)-spinSign (χ (sectionIncrement hL D (syndrome hL x) a)) *
        f (updateSyndrome hL a (syndrome hL x)))))
  ring

private theorem evolve_liftParity (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (D : SyndromeSection hL) (χ : logicalKernel hL →ₗ[Bit] Bit) (R : SingleFaceKMSRates (L := L))
    (f : Syndrome (L := L) → ℝ) (t : ℝ) (x : PauliClass L) :
    let M := nativeKMSSignedSystem hL wX wZ D χ R
    evolve (generator hL wX wZ R.rate) t (liftParity hL D χ f) x =
      liftParity hL D χ (evolve M.laplacian.toMatrix' (-t) f) x := by
  intro M
  let Q := generator hL wX wZ R.rate
  let A := -M.laplacian.toMatrix'
  have step (g : Syndrome (L := L) → ℝ) (u : PauliClass L) :
      (Q *ᵥ liftParity hL D χ g) u = liftParity hL D χ (A *ᵥ g) u := by
    have gen := generator_mulVec_liftParity hL wX wZ D χ R g u
    change (Q *ᵥ liftParity hL D χ g) u = -liftParity hL D χ (M.laplacian g) u at gen
    rw [show A = -M.laplacian.toMatrix' from rfl,neg_mulVec,LinearMap.toMatrix'_mulVec]
    rw [gen]
    simp [liftParity]
  have power (n : ℕ) : Q^n *ᵥ liftParity hL D χ f = liftParity hL D χ (A^n *ᵥ f) := by
    induction n with
    | zero => simp only [pow_zero,one_mulVec]
    | succ n ih =>
      rw [pow_succ' Q,pow_succ' A,← mulVec_mulVec,← mulVec_mulVec,ih]
      exact funext (step _)
  have eq : evolve Q t (liftParity hL D χ f) x = liftParity hL D χ (evolve A t f) x := by
    apply (action_hasSum Q t (liftParity hL D χ f) x).unique
    convert (action_hasSum A t f (syndrome hL x)).mul_left (nativeParityObservable hL D χ x) using 1
    · funext n
      rw [power]
      unfold liftParity
      ring
    · rfl
  have time : evolve A t f = evolve M.laplacian.toMatrix' (-t) f := by
    unfold evolve A
    rw [smul_neg,neg_smul]
  exact eq.trans (by rw [time])

private theorem pairing_liftParity (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (D : SyndromeSection hL) (χ : logicalKernel hL →ₗ[Bit] Bit) (f g : Syndrome (L := L) → ℝ) :
    weightedPairing hL wX wZ (liftParity hL D χ f) (liftParity hL D χ g) =
      ∑ s, syndromeGibbsWeight wX wZ s*f s*g s := by
  unfold weightedPairing
  rw [← Finset.sum_fiberwise Finset.univ (syndrome hL)]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_subtype (p := fun x => syndrome hL x = s)
    (F := inferInstanceAs (Fintype (SyndromeFiber hL s))) _ (by simp)]
  have point (x : SyndromeFiber hL s) : weight hL wX wZ x.val*liftParity hL D χ f x.val*
      liftParity hL D χ g x.val = weight hL wX wZ x.val*(f s*g s) := by
    simp only [liftParity,x.property]
    linear_combination weight hL wX wZ x.val*f s*g s*nativeParityObservable_sq hL D χ x.val
  simp only [point,← Finset.sum_mul, mul_assoc]
  exact congrArg (fun z : ℝ => z*(f s*g s)) (weight_sum_fiber hL wX wZ s)

set_option maxHeartbeats 850000 in
theorem nativeParityResponse_eq_signed (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (D : SyndromeSection hL) (χ : logicalKernel hL →ₗ[Bit] Bit) (R : SingleFaceKMSRates (L := L)) (t : ℝ) :
    let M := nativeKMSSignedSystem hL wX wZ D χ R
    nativeParityResponse hL wX wZ R.rate D χ t =
      M.dot (fun _ => 1) (evolve M.laplacian.toMatrix' (-t) (fun _ => 1)) := by
  intro M
  have one : liftParity hL D χ (fun _ => 1) = nativeParityObservable hL D χ := by funext x; simp [liftParity]
  have eq := funext (evolve_liftParity hL wX wZ D χ R (fun _ => 1) t)
  change weightedPairing hL wX wZ (nativeParityObservable hL D χ)
    (evolve (generator hL wX wZ R.rate) t (nativeParityObservable hL D χ)) = _
  rw [← one,eq,pairing_liftParity]
  rfl

private theorem native_liftParity_energy (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (D : SyndromeSection hL) (χ : logicalKernel hL →ₗ[Bit] Bit) (R : SingleFaceKMSRates (L := L))
    (f : Syndrome (L := L) → ℝ) :
    let M := nativeKMSSignedSystem hL wX wZ D χ R
    weightedPairing hL wX wZ (liftParity hL D χ f) (-(generator hL wX wZ R.rate *ᵥ liftParity hL D χ f)) =
      M.energy f := by
  intro M
  have eq : -(generator hL wX wZ R.rate *ᵥ liftParity hL D χ f) = liftParity hL D χ (M.laplacian f) := by
    funext x
    have gen := generator_mulVec_liftParity hL wX wZ D χ R f x
    change _ = -liftParity hL D χ (M.laplacian f) x at gen
    rw [Pi.neg_apply,gen,neg_neg]
  rw [eq,pairing_liftParity,← M.dot_laplacian]
  rfl

set_option maxHeartbeats 850000 in
/-- The conditional independent redraw of the physical quotient obeys
`op:block-loss` whenever its native Dirichlet comparison holds. -/
theorem native_logical_parity_block_loss {B : Type*} [Fintype B] (hL : 5 ≤ L)
    (wX wZ : Edge (Fin L) → ℝ) (D : SyndromeSection hL) (χ : logicalKernel hL →ₗ[Bit] Bit)
    (R : SingleFaceKMSRates (L := L)) (tag : PauliClass L → B) {Θ δ t : ℝ}
    (hΘ : 0 ≤ Θ) (hδ : 0 ≤ δ) (ht : 0 < t)
    (comparison : ∀ f : PauliClass L → ℝ, (∀ x, |f x| ≤ 1) →
      blockRedrawVariance tag (weight hL wX wZ) f ≤
        Θ*weightedPairing hL wX wZ f (-(generator hL wX wZ R.rate *ᵥ f))+δ) :
    let p := blockParityDisagreement tag (weight hL wX wZ) (nativeParityObservable hL D χ)
    (max (Real.sqrt (2*p)-Real.sqrt δ) 0)^2*(t/(t+Θ)) ≤
      1-nativeParityResponse hL wX wZ R.rate D χ t := by
  intro p
  let M := nativeKMSSignedSystem hL wX wZ D χ R
  let c := nativeParityObservable hL D χ
  let ν := weight hL wX wZ
  let V (u : Syndrome (L := L) → ℝ) := blockRedrawVariance tag ν (liftParity hL D χ u)
  have sign : ∀ x, c x = 1 ∨ c x = -1 := nativeParityObservable_sign hL D χ
  have one : liftParity hL D χ (fun _ => 1) = c := by funext x; simp [liftParity,c]
  rw [nativeParityResponse_eq_signed]
  apply M.parity_loss_of_block_variance V hΘ hδ ht
  · unfold V
    rw [one]
    exact blockRedrawVariance_parity tag ν c sign
  · intro u
    unfold V
    have split : liftParity hL D χ (fun s => 1-u s)+liftParity hL D χ u =
        liftParity hL D χ (fun _ => 1) := by
      funext x
      simp [liftParity]
      ring
    rw [← split]
    exact blockRedrawVariance_sqrt_add_le tag (fun x => (weight_pos hL wX wZ x).le) _ _
  · intro u
    have upper := blockRedrawVariance_le_normSq tag (weight_pos hL wX wZ) (liftParity hL D χ u)
    have squared : (∑ x, ν x * (liftParity hL D χ u x)^2) = M.normSq u := by
      calc
        _ = weightedPairing hL wX wZ (liftParity hL D χ u) (liftParity hL D χ u) := by
          simp only [weightedPairing,ν,pow_two,mul_assoc]
        _ = _ := by
          rw [pairing_liftParity]
          unfold SignedSystem.normSq
          simp only [pow_two,mul_assoc]
          rfl
    exact upper.trans_eq squared
  · intro u bound
    have abs_bound (x : PauliClass L) : |liftParity hL D χ u x| ≤ 1 := by
      rcases sign x with h | h <;> simp only [liftParity,show nativeParityObservable hL D χ x = c x from rfl,
        h,one_mul,neg_one_mul,abs_neg] <;> exact bound (syndrome hL x)
    have compare := comparison (liftParity hL D χ u) abs_bound
    rw [native_liftParity_energy] at compare
    exact compare

set_option maxHeartbeats 850000 in
/-- The native optimal final CPTP decoder obeys the single-parity
guessing lower bound `op:guess`, with the original normalization. -/
theorem native_optimalDecoderError_ge_parity (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (rates : SingleFaceKMSRates (L := L)) (HLS : NativeOperator L)
    (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS) (R : R1BData (L := L))
    (χ : logicalKernel hL →ₗ[Bit] Bit) (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : nativeSyndromeProjector hL zeroSyndrome * V = V)
    (t : ℝ) (ht : 0 ≤ t) :
    1-Real.sqrt (nativeParityResponse hL wX wZ rates.rate (correctionRepresentative hL R) χ (2*t)) ≤
      optimalDecoderError 64 (encodedEvolution hL wX wZ rates.rate HLS R V t) := by
  let D := correctionRepresentative hL R
  let origin := correctionOrigin hL R
  let ho := syndrome_correctionOrigin hL R
  let c := nativeParityObservable hL D χ
  rw [native_optimalDecoderError_eq_warmSourceGuess hL wX wZ rates.rate rates.kms rates.rate_nonneg
    HLS ha hs R V hV hCode t ht]
  have guess := warmSourceGuessMass_le_parity_second_moment hL wX wZ rates.rate rates.kms
    rates.rate_nonneg origin ho c (nativeParityObservable_sign hL D χ) t ht
  have eq := nativeParityResponse_double_eq_posterior hL wX wZ rates.rate rates.kms D χ t
  change nativeParityResponse hL wX wZ rates.rate D χ (2*t) = ∑ s, syndromeGibbsWeight wX wZ s *
      (warmSourceParityMoment hL wX wZ rates.rate origin c t s)^2 at eq
  rw [← eq] at guess
  linarith only [guess]

set_option maxHeartbeats 850000 in
/-- The local-redraw criterion bounds the actual optimal initial-interval
storage time at the chosen tolerance. -/
theorem native_optimalLifetime_le_of_parity_redraw {B : Type*} [Fintype B] (hL : 5 ≤ L)
    (wX wZ : Edge (Fin L) → ℝ) (rates : SingleFaceKMSRates (L := L))
    (HLS : NativeOperator L) (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS)
    (R : R1BData (L := L)) (χ : logicalKernel hL →ₗ[Bit] Bit)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : nativeSyndromeProjector hL zeroSyndrome * V = V)
    (tag : PauliClass L → B) {Θ δ ε : ℝ} (hΘ : 0 ≤ Θ) (hδ : 0 ≤ δ)
    (eps_pos : 0 < ε) (eps_lt : ε < 1)
    (comparison : ∀ f : PauliClass L → ℝ, (∀ x, |f x| ≤ 1) →
      blockRedrawVariance tag (weight hL wX wZ) f ≤
        Θ*weightedPairing hL wX wZ f (-(generator hL wX wZ rates.rate *ᵥ f))+δ) :
    let c := nativeParityObservable hL (correctionRepresentative hL R) χ
    let p := blockParityDisagreement tag (weight hL wX wZ) c
    let W := (max (Real.sqrt (2*p)-Real.sqrt δ) 0)^2
    let z := 2*ε-ε^2
    z < W → Targets.lifetime (fun t => optimalDecoderError 64 (encodedEvolution hL wX wZ rates.rate HLS R V t)) ε ≤
      ENNReal.ofReal (Θ*z/(2*(W-z))) := by
  intro c p W z strict
  exact Targets.lifetime_le_of_parity_redraw eps_pos eps_lt hΘ
    (native_optimalDecoderError_ge_parity hL wX wZ rates HLS ha hs R χ V hV hCode)
    (fun t ht => by
      simpa only [← mul_div_assoc] using native_logical_parity_block_loss hL wX wZ
        (correctionRepresentative hL R) χ rates tag hΘ hδ ht comparison) strict

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.NativeParityBlockLoss
