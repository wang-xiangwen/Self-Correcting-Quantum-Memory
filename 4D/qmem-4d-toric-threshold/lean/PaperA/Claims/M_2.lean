module

public import PaperA.LowTemperatureCoefficient
public import PaperA.NativeLowTemperaturePaperCoefficient

/-!
# M.2 · Iterated low-temperature coefficient

Paper label: quant:cor:coefficient.

Checked Lean declarations:
- `PaperA.LowTemperature.frame_low_temperature_coefficient`
- `PaperA.LowTemperature.native_low_temperature_coefficient`

The following Lean source blocks belong to this result. The build restores each
block to its original module so that shared imports and private declarations
retain their original scope.
-/

-- P1 SOURCE PaperA.IsingStaticCoverLocalChart block
/-
module

public import PaperA.IsingStaticCoverCut

/-! The projection of the double cover is an isometry on every
sufficiently small rooted ball, with the corresponding labelled bonds. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.FK.Torus
open PaperA.FK.Torus.IsingGeometry PaperA.Ising.Torus PaperA.Relay.Marked

variable {L : ℕ} [NeZero L] [NeZero (2*L)]

theorem coverBond_lift_oriented (hL : 5 ≤ L) (e : Bond L) {u v : Vertex L}
    (he : OrientedEnds (graph L) e u v) (z : Vertex (2*L)) (hz : coverBase z = u) :
    ∃ (f : Bond (2*L)) (w : Vertex (2*L)),
      coverBondBase hL f = e ∧ coverBase w = v ∧ OrientedEnds (graph (2*L)) f z w := by
  let a := (bondAnchor e).2
  let d := (bondAnchor e).1
  let b := forwardVertex d a
  have ho : OrientedEnds (graph L) e a b := bond_anchored_oriented hL e
  have hPair : ({u,v} : Finset (Vertex L)) = {a,b} := by
    rcases he with h₁ | h₁ <;> rcases ho with h₂ | h₂
    · rw [← h₁.1,← h₁.2,h₂.1,h₂.2]
    · rw [← h₁.1,← h₁.2,h₂.1,h₂.2]
      exact Finset.pair_comm _ _
    · rw [← h₁.1,← h₁.2,h₂.1,h₂.2]
      exact Finset.pair_comm _ _
    · rw [← h₁.1,← h₁.2,h₂.1,h₂.2]
  have liftAt (t : Bits Axis) :
      OrientedEnds (graph (2*L)) (coverBond hL e t)
        (coverVertex a t) (coverVertex b (t+seamCharge e)) := by
    have h := bond_anchored_oriented (L := 2*L) (by omega) (coverBond hL e t)
    rw [show bondAnchor (coverBond hL e t) = (d,coverVertex a t) by
      simp only [coverBond,bondAnchor_bondOfAnchor,a,d]] at h
    have ht : forwardVertex d (coverVertex a t) = coverVertex b (t+seamCharge e) :=
      coverBond_anchor_target hL e t
    rwa [ht] at h
  have hZ : coverVertex u (coverSheet z) = z := hz ▸ coverVertex_base_sheet z
  rcases ordered_or_swapped_of_pair_eq hPair with ⟨hu,hv⟩ | ⟨hu,hv⟩
  · refine ⟨coverBond hL e (coverSheet z),coverVertex b (coverSheet z+seamCharge e),
        coverBondBase_coverBond _ _ _,(coverBase_vertex _ _).trans hv.symm,?_⟩
    have hstart : coverVertex a (coverSheet z) = z := hu ▸ hZ
    rcases liftAt (coverSheet z) with h | h
    · exact .inl ⟨h.1.trans hstart,h.2⟩
    · exact .inr ⟨h.1,h.2.trans hstart⟩
  · let t := coverSheet z+seamCharge e
    refine ⟨coverBond hL e t,coverVertex a t,coverBondBase_coverBond _ _ _,
      (coverBase_vertex _ _).trans hv.symm,?_⟩
    have hcover : coverVertex b (t+seamCharge e) = z := by
      rw [show t+seamCharge e = coverSheet z by simp [t,add_assoc,ZModModule.add_self],← hu,hZ]
    rcases liftAt t with h | h
    · exact .inr ⟨h.1,h.2.trans hcover⟩
    · exact .inl ⟨h.1.trans hcover,h.2⟩

theorem coverWalk_lift (hL : 5 ≤ L) {u v : Vertex L} {l : List (Bond L)}
    (p : BondWalk (graph L) u v l) (z : Vertex (2*L)) (hz : coverBase z = u) :
    ∃ (w : Vertex (2*L)) (k : List (Bond (2*L))),
      coverBase w = v ∧ BondWalk (graph (2*L)) z w k ∧ k.map (coverBondBase hL) = l := by
  induction p generalizing z with
  | nil u => exact ⟨z,[],hz,.nil z,rfl⟩
  | @cons u a v e l he p ih =>
    obtain ⟨f,w,hf,hw,hEnds⟩ := coverBond_lift_oriented hL e he z hz
    obtain ⟨v₂,k,hv,hk,hmap⟩ := ih w hw
    exact ⟨v₂,f::k,hv,.cons hEnds hk,by rw [List.map_cons,hf,hmap]⟩

theorem cover_distance_project_le (hL : 5 ≤ L) (u v : Vertex (2*L)) :
    distance (coverBase u) (coverBase v) ≤ distance u v := by
  obtain ⟨l,hWalk,hLength⟩ := torus_shortest_walk (L := 2*L) (by omega) u v
  simpa only [List.length_map,hLength] using (coverWalk_projection hL hWalk).distance_le_length hL

theorem cover_distinct_fiber_distance_ge (hL : 5 ≤ L) {u v : Vertex (2*L)}
    (hbase : coverBase u = coverBase v) (hne : u ≠ v) : L ≤ distance u v := by
  obtain ⟨l,hWalk,hLength⟩ := torus_shortest_walk (L := 2*L) (by omega) u v
  obtain ⟨b,hb,B,hCard,S,hS⟩ := cover_near_walk_supplies_charged_bridge hL ∅ (distance u v)
    hWalk hLength.le (.nil v) (by simp) hbase.symm hne.symm
  have hs : S.val ⊆ B := by simpa only [Finset.empty_union] using hS
  obtain ⟨i,hi⟩ : ∃ i : Axis, b i ≠ 0 := by
    by_contra! h
    exact hb (funext h)
  have hn : h (edgeBits S.val) i ≠ 0 := by simpa only [S.property.2] using hi
  exact (winding_support_ge_period hL i S.property.1 hn).trans ((Finset.card_le_card hs).trans hCard)

def graphBall {N : ℕ} [NeZero N] (u : Vertex N) (R : ℕ) : Set (Vertex N) :=
  {v | distance u v ≤ R}

theorem cover_ball_bijective (hL : 5 ≤ L) (u : Vertex (2*L)) {R : ℕ}
    (hR : 2*R < L) :
    Set.BijOn (coverBase (L := L)) (graphBall u R) (graphBall (coverBase u) R) := by
  refine ⟨?_,?_,?_⟩
  · exact fun v hv => (cover_distance_project_le hL u v).trans hv
  · intro v hv w hw he
    by_contra hne
    have hl := cover_distinct_fiber_distance_ge hL he hne
    have hh := distance_triangle v u w
    rw [torus_distance_symm v u] at hh
    change distance u v ≤ R at hv
    change distance u w ≤ R at hw
    omega
  · intro v hv
    obtain ⟨l,hWalk,hLength⟩ := torus_shortest_walk hL (coverBase u) v
    obtain ⟨w,k,hw,hPath,hMap⟩ := coverWalk_lift hL hWalk u rfl
    refine ⟨w,?_,hw⟩
    have hh := hPath.distance_le_length (by omega)
    have hk : k.length = l.length := by simpa only [List.length_map] using congrArg List.length hMap
    change distance u w ≤ R
    rw [hk,hLength] at hh
    exact hh.trans hv

theorem cover_ball_distance_eq (hL : 5 ≤ L) (u v : Vertex (2*L)) {R : ℕ}
    (hR : 2*R < L) (hv : v ∈ graphBall u R) :
    distance (coverBase u) (coverBase v) = distance u v := by
  apply le_antisymm (cover_distance_project_le hL u v)
  obtain ⟨l,hWalk,hLength⟩ := torus_shortest_walk hL (coverBase u) (coverBase v)
  obtain ⟨w,k,hw,hPath,hMap⟩ := coverWalk_lift hL hWalk u rfl
  have hh := hPath.distance_le_length (by omega)
  have hk : k.length = l.length := by simpa only [List.length_map] using congrArg List.length hMap
  rw [hk,hLength] at hh
  have hBall : w ∈ graphBall u R := hh.trans ((cover_distance_project_le hL u v).trans hv)
  exact (cover_ball_bijective hL u hR).injOn hBall hv hw ▸ hh

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticCoverLocalChart

-- P1 SOURCE PaperA.IsingStaticProtectionFromLocality block
/-
module

public import PaperA.IsingStaticCoverLocalDeletion
public import PaperA.IsingStaticFarMass

/-! Appendix T with the bond-locality estimate and the native physical
source inequality as explicit input propositions. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical ENNReal Topology
open Filter PaperA.Targets PaperA.Ising.Xi

def nativeProtectionResidual (w : ℝ) (L : ℕ) : ℝ :=
  if h : 0 < L then
    letI : NeZero L := ⟨h.ne'⟩
    zeroClassSupportProbability L w NonliftableSupport
  else 0

def ProtectionBondLocality (w C c : ℝ) : Prop :=
  ∀ (L : ℕ) (hL : 5 ≤ L),
    letI : NeZero L := ⟨by omega⟩
    letI : NeZero (2*L) := ⟨by omega⟩
    8 ≤ protectionRadius L → 4*protectionRadius L < L →
    FiniteBondLocalityInput hL (protectionRadius L/4) (Real.exp (-w))
      (C/4 * Real.exp (-(c*((protectionRadius L/4 : ℕ) : ℝ))))

theorem native_protection_residual_eventually_of_locality {w C c : ℝ} (hw : 0 < w) (hC : 0 ≤ C)
    (hDecay : FreeLimitSubcriticalDecay (Real.exp (-w)))
    (hLocal : ProtectionBondLocality w C c) :
    ∀ᶠ (L : ℕ) in atTop, nativeProtectionResidual w L ≤ staticProtectionEnvelope w
      (nativeAxialMass (Real.exp_pos (-w)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le))) C c L := by
  filter_upwards [eventually_ge_atTop (5 : ℕ),protectionRadius_eventually] with L hL hRad
  have hp : 0 < L := by omega
  letI : NeZero L := ⟨hp.ne'⟩
  letI : NeZero (2*L) := ⟨by omega⟩
  have hr : 1 ≤ protectionRadius L := by have := hRad.1; omega
  have hR : protectionRadius L/4+2 ≤ protectionRadius L := by have := hRad.1; omega
  have hSmall : 2*(protectionRadius L/4+1) < L := by
    have := hRad.1
    have := hRad.2
    omega
  rw [nativeProtectionResidual,dif_pos hp]
  exact native_protection_residual_of_cavity_locality hL hr hw hC hDecay
    (farCavityLocality_of_matched_neighborhoods hL hR hSmall (hLocal L hL hRad.1 hRad.2))

theorem frame_protection_at_native_static_rate_of_bond_locality (experiment : Experiment)
    (mismatch : ℕ → ℝ) {w C c γ ε : ℝ} (hw : 0 < w)
    (hC : 0 ≤ C) (hc : 0 < c) (hγ : 0 < γ) (hε : 0 < ε)
    (hDecay : FreeLimitSubcriticalDecay (Real.exp (-w)))
    (hLocal : ProtectionBondLocality w C c)
    (hMismatch : Tendsto mismatch atTop (𝓝 0))
    (hError : ∀ᶠ (L : ℕ) in atTop, ∀ t ≥ 0,
      experiment.error L 64 (experiment.frame L) (experiment.decoder L) t ≤
        min 2 (4*mismatch L + 48*γ*(L : ℝ)^4*t*nativeProtectionResidual w L))
    (hRecovery : ∀ L t (D : experiment.Recovery L 64),
      0 ≤ experiment.error L 64 (experiment.frame L) D t) (X : Readout) :
    (↑(2*nativeAxialMass (Real.exp_pos (-w))
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le))) : EReal) ≤ liminf
      (protectionLogRate fun L => ENNReal.ofReal γ * frameLife experiment L ε X) atTop :=
  frame_protection_at_native_static_rate_of_near_far experiment mismatch (nativeProtectionResidual w)
    hw hC hc hγ hε hMismatch (native_protection_residual_eventually_of_locality hw hC hDecay hLocal)
    hError hRecovery X

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticProtectionFromLocality

-- P1 SOURCE PaperA.LowTemperatureCoefficient block
/-
module

public import PaperA.GibbsRegionalLifetime
public import Mathlib.Topology.Order.LiminfLimsup

/-! Conditional scope of `quant:cor:coefficient`.  The two finite-size
certificates provide the normalized lifetime bounds in each fixed bath.
The size limit is taken before the low-temperature limit. -/

@[expose] public section
namespace PaperA.LowTemperature
noncomputable section
open Filter PaperA.GibbsRegional
open scoped ENNReal Topology

private theorem log_exp_poly_rate (b c : ℝ) (hb : 0 < b) (m : ℕ) :
    Tendsto (fun L : ℕ => Real.log (b * Real.exp (c * (L : ℝ)) * (L : ℝ) ^ m) / (L : ℝ))
      atTop (𝓝 c) := by
  have h := (log_poly_exp_rate b⁻¹ (-c) (inv_pos.mpr hb) m).neg
  rw [neg_neg] at h
  apply h.congr'
  apply Eventually.of_forall
  intro L
  have he : b⁻¹ * Real.exp (-c * (L : ℝ)) / (L : ℝ) ^ m =
      (b * Real.exp (c * (L : ℝ)) * (L : ℝ) ^ m)⁻¹ := by
    rw [neg_mul, Real.exp_neg, mul_inv, mul_inv, div_eq_mul_inv]
  change -(Real.log (b⁻¹ * Real.exp (-c * (L : ℝ)) / (L : ℝ) ^ m) / (L : ℝ)) =
    Real.log (b * Real.exp (c * (L : ℝ)) * (L : ℝ) ^ m) / (L : ℝ)
  rw [he, Real.log_inv, neg_div, neg_neg]

def sizeRate (time : ℕ → ℝ≥0∞) (L : ℕ) : ℝ := Real.log (time L).toReal / (L : ℝ)

theorem fixed_temperature_rate_bracket (time : ℕ → ℝ≥0∞) {w a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (m : ℕ)
    (hLo : ∀ᶠ (L : ℕ) in atTop,
      ENNReal.ofReal (a * Real.exp (2 * (w - Real.log 7) * (L : ℝ)) / (L : ℝ) ^ 28) ≤ time L)
    (hHi : ∀ᶠ (L : ℕ) in atTop,
      time L ≤ ENNReal.ofReal (b * Real.exp (2 * w * (L : ℝ)) * (L : ℝ) ^ m)) :
    2 * (w - Real.log 7) ≤ liminf (sizeRate time) atTop ∧
      liminf (sizeRate time) atTop ≤ limsup (sizeRate time) atTop ∧
      limsup (sizeRate time) atTop ≤ 2 * w := by
  let low (L : ℕ) := a * Real.exp (2 * (w - Real.log 7) * (L : ℝ)) / (L : ℝ) ^ 28
  let high (L : ℕ) := b * Real.exp (2 * w * (L : ℝ)) * (L : ℝ) ^ m
  have hcompare : ∀ᶠ (L : ℕ) in atTop,
      Real.log (low L) / (L : ℝ) ≤ sizeRate time L ∧ sizeRate time L ≤ Real.log (high L) / (L : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ), hLo, hHi] with L hL hLo hHi
    have hL' : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
    have hl : 0 < low L := by unfold low; positivity
    have hh : 0 < high L := by unfold high; positivity
    have hfin : time L ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hHi
    have hlo := ENNReal.toReal_mono hfin hLo
    have hhi := ENNReal.toReal_mono ENNReal.ofReal_ne_top hHi
    rw [ENNReal.toReal_ofReal (show 0 ≤ low L from hl.le)] at hlo
    rw [ENNReal.toReal_ofReal (show 0 ≤ high L from hh.le)] at hhi
    change _ ≤ Real.log (time L).toReal / (L : ℝ) ∧ _ ≤ _
    exact ⟨div_le_div_of_nonneg_right (Real.log_le_log hl hlo) hL'.le,
      div_le_div_of_nonneg_right (Real.log_le_log (hl.trans_le hlo) hhi) hL'.le⟩
  have hlowlim : Tendsto (fun L : ℕ => Real.log (low L) / (L : ℝ)) atTop (𝓝 (2 * (w - Real.log 7))) :=
    log_poly_exp_rate a _ ha 28
  have hhighlim : Tendsto (fun L : ℕ => Real.log (high L) / (L : ℝ)) atTop (𝓝 (2 * w)) :=
    log_exp_poly_rate b _ hb m
  have hbdLow : atTop.IsBoundedUnder (· ≥ ·) (sizeRate time) := by
    obtain ⟨bound, hbound⟩ := hlowlim.isBoundedUnder_ge
    apply isBoundedUnder_of_eventually_ge (a := bound)
    filter_upwards [hbound, hcompare] with L hb hh
    exact hb.trans hh.1
  have hbdHigh : atTop.IsBoundedUnder (· ≤ ·) (sizeRate time) := by
    obtain ⟨bound, hbound⟩ := hhighlim.isBoundedUnder_le
    apply isBoundedUnder_of_eventually_le (a := bound)
    filter_upwards [hbound, hcompare] with L hb hh
    exact hh.2.trans hb
  refine ⟨?_, liminf_le_limsup hbdHigh hbdLow, ?_⟩
  · rw [← hlowlim.liminf_eq]
    exact liminf_le_liminf (hcompare.mono fun _ h => h.1) hlowlim.isBoundedUnder_ge
      hbdHigh.isCoboundedUnder_ge
  · rw [← hhighlim.limsup_eq]
    exact limsup_le_limsup (hcompare.mono fun _ h => h.2) hbdLow.isCoboundedUnder_le
      hhighlim.isBoundedUnder_le

/-- The two iterated limits in `quant:cor:coefficient`, for the lifetime
with the paper's size-independent clock already multiplied in. -/
theorem iterated_low_temperature_coefficient (time : ℝ → ℕ → ℝ≥0∞)
    (certificates : ∀ w > Real.log 7, ∃ a > 0, ∃ b > 0, ∃ m : ℕ,
      (∀ᶠ (L : ℕ) in atTop,
        ENNReal.ofReal (a * Real.exp (2 * (w - Real.log 7) * (L : ℝ)) / (L : ℝ) ^ 28) ≤ time w L) ∧
      (∀ᶠ (L : ℕ) in atTop,
        time w L ≤ ENNReal.ofReal (b * Real.exp (2 * w * (L : ℝ)) * (L : ℝ) ^ m))) :
    (∀ w > Real.log 7,
      2 * (w - Real.log 7) ≤ liminf (sizeRate (time w)) atTop ∧
        liminf (sizeRate (time w)) atTop ≤ limsup (sizeRate (time w)) atTop ∧
        limsup (sizeRate (time w)) atTop ≤ 2 * w) ∧
    Tendsto (fun w : ℝ => liminf (sizeRate (time w)) atTop / w) atTop (𝓝 2) ∧
    Tendsto (fun w : ℝ => limsup (sizeRate (time w)) atTop / w) atTop (𝓝 2) := by
  have hw (w : ℝ) (hw : Real.log 7 < w) :
      2 * (w - Real.log 7) ≤ liminf (sizeRate (time w)) atTop ∧
        liminf (sizeRate (time w)) atTop ≤ limsup (sizeRate (time w)) atTop ∧
        limsup (sizeRate (time w)) atTop ≤ 2 * w := by
    obtain ⟨a, ha, b, hb, m, hl, hh⟩ := certificates w hw
    exact fixed_temperature_rate_bracket (time w) ha hb m hl hh
  have htail : ∀ᶠ w : ℝ in atTop, Real.log 7 < w ∧ 0 < w :=
    (eventually_gt_atTop (Real.log 7)).and (eventually_gt_atTop 0)
  have hlower : Tendsto (fun w : ℝ => 2 * (w - Real.log 7) / w) atTop (𝓝 2) := by
    have h : Tendsto (fun w : ℝ => 2 - (2 * Real.log 7) * w⁻¹) atTop (𝓝 2) := by
      simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.const_mul (2 * Real.log 7))
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw
    field_simp
  have hBounds : ∀ᶠ w : ℝ in atTop,
      (2 * (w - Real.log 7) / w ≤ liminf (sizeRate (time w)) atTop / w ∧
        liminf (sizeRate (time w)) atTop / w ≤ limsup (sizeRate (time w)) atTop / w ∧
        limsup (sizeRate (time w)) atTop / w ≤ 2) := by
    filter_upwards [htail] with w h
    obtain ⟨hlo, hmid, hhi⟩ := hw w h.1
    refine ⟨div_le_div_of_nonneg_right hlo h.2.le, div_le_div_of_nonneg_right hmid h.2.le, ?_⟩
    have hh := div_le_div_of_nonneg_right hhi h.2.le
    rwa [mul_div_cancel_right₀ _ h.2.ne'] at hh
  refine ⟨hw, ?_, ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds
      (hBounds.mono fun _ h => h.1) (hBounds.mono fun _ h => h.2.1.trans h.2.2)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds
      (hBounds.mono fun _ h => h.1.trans h.2.1) (hBounds.mono fun _ h => h.2.2)

/-- The clock and physical frame enter through the existing lifetime definition.
The low-tail bound and the finite-size optimal-readout upper bound are inputs. -/
theorem frame_low_temperature_coefficient
    (experiment : ℝ → PaperA.Targets.Experiment) (clock : ℝ → ℝ)
    {ε : ℝ} (hε : 0 < ε)
    (hClock : ∀ w > Real.log 7, 0 < clock w)
    (hRecovery : ∀ w > Real.log 7, ∀ L t (D : (experiment w).Recovery L 64),
      0 ≤ (experiment w).error L 64 ((experiment w).frame L) D t)
    (hTail : ∀ w > Real.log 7, ∃ A > 0, ∀ᶠ (L : ℕ) in atTop, ∀ t ≥ 0,
      (experiment w).error L 64 ((experiment w).frame L) ((experiment w).decoder L) t ≤
        A * clock w * t * (L : ℝ) ^ 28 * Real.exp (-(2 * (w - Real.log 7) * (L : ℝ))))
    (hUpper : ∀ w > Real.log 7, ∃ B > 0, ∀ᶠ (L : ℕ) in atTop,
      PaperA.Targets.frameLife (experiment w) L ε .optimal ≤
        ENNReal.ofReal (B * Real.exp (2 * w * (L : ℝ)) * (L : ℝ) ^ 2))
    (X : PaperA.Targets.Readout) :
    let time (w : ℝ) (L : ℕ) := ENNReal.ofReal (clock w) * PaperA.Targets.frameLife (experiment w) L ε X
    (∀ w > Real.log 7,
      2 * (w - Real.log 7) ≤ liminf (sizeRate (time w)) atTop ∧
        liminf (sizeRate (time w)) atTop ≤ limsup (sizeRate (time w)) atTop ∧
        limsup (sizeRate (time w)) atTop ≤ 2 * w) ∧
    Tendsto (fun w : ℝ => liminf (sizeRate (time w)) atTop / w) atTop (𝓝 2) ∧
    Tendsto (fun w : ℝ => limsup (sizeRate (time w)) atTop / w) atTop (𝓝 2) := by
  intro time
  apply iterated_low_temperature_coefficient time
  intro w hw
  have hg := hClock w hw
  obtain ⟨A, hA, htail⟩ := hTail w hw
  obtain ⟨B, hB, hupper⟩ := hUpper w hw
  have hFrame (L : ℕ) : PaperA.Targets.frameLife (experiment w) L ε .prescribed ≤
      PaperA.Targets.frameLife (experiment w) L ε .optimal := by
    unfold PaperA.Targets.frameLife PaperA.Targets.lifetime
    refine iSup_le fun T => iSup_le fun hT => iSup_le fun hgood => ?_
    apply le_iSup_of_le T
    apply le_iSup_of_le hT
    refine le_iSup_of_le ?_ le_rfl
    intro t ht
    refine (ciInf_le ?_ ((experiment w).decoder L)).trans (hgood t ht)
    exact ⟨0, by
      rintro _ ⟨D, rfl⟩
      exact hRecovery w hw L t D⟩
  have lFrame (L : ℕ) : PaperA.Targets.frameLife (experiment w) L ε .prescribed ≤
      PaperA.Targets.frameLife (experiment w) L ε X := by cases X <;> first | exact le_rfl | exact hFrame L
  have uFrame (L : ℕ) : PaperA.Targets.frameLife (experiment w) L ε X ≤
      PaperA.Targets.frameLife (experiment w) L ε .optimal := by cases X <;> first | exact le_rfl | exact hFrame L
  refine ⟨ε / A, div_pos hε hA, clock w * B, mul_pos hg hB, 2, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop (1 : ℕ), htail] with L hL herr
    have hL' : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
    let scale := (ε / A) * Real.exp (2 * (w - Real.log 7) * (L : ℝ)) / (L : ℝ) ^ 28
    have hT : 0 ≤ scale / clock w := by unfold scale; positivity
    have hlower : ENNReal.ofReal (scale / clock w) ≤ PaperA.Targets.frameLife (experiment w) L ε .prescribed := by
      apply lifetime_lower_of_interval_bound _ _ _ hT
      intro t ht
      calc
        _ ≤ A * clock w * t * (L : ℝ) ^ 28 *
            Real.exp (-(2 * (w - Real.log 7) * (L : ℝ))) := herr t ht.1
        _ ≤ A * clock w * (scale / clock w) * (L : ℝ) ^ 28 *
            Real.exp (-(2 * (w - Real.log 7) * (L : ℝ))) := by gcongr; exact ht.2
        _ = ε := by
          unfold scale
          rw [Real.exp_neg]
          field_simp
    change ENNReal.ofReal scale ≤ ENNReal.ofReal (clock w) * PaperA.Targets.frameLife (experiment w) L ε X
    have hscale : scale = clock w * (scale / clock w) := by
      field_simp
    rw [hscale, ENNReal.ofReal_mul hg.le]
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hg).ne' ENNReal.ofReal_ne_top).2
      (hlower.trans (lFrame L))
  · filter_upwards [hupper] with L hbound
    change ENNReal.ofReal (clock w) * PaperA.Targets.frameLife (experiment w) L ε X ≤ _
    calc
      _ ≤ ENNReal.ofReal (clock w) *
          ENNReal.ofReal (B * Real.exp (2 * w * (L : ℝ)) * (L : ℝ) ^ 2) :=
        (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hg).ne' ENNReal.ofReal_ne_top).2
          ((uFrame L).trans hbound)
      _ = _ := by rw [← ENNReal.ofReal_mul hg.le, ← mul_assoc, ← mul_assoc]

end
end PaperA.LowTemperature
-/
-- P1 END PaperA.LowTemperatureCoefficient

-- P1 SOURCE PaperA.NativeLowTemperatureCandidateCover block
/-
module

public import PaperA.NativeLowTemperatureErasure
public import PaperA.NativeLowTemperatureTrailCount
public import PaperA.FaceUpdate

/-! The finite covering family can be counted directly in the native
torus. Its remaining premise says which legal candidate occurs in each
bad syndrome. -/

@[expose] public section
namespace PaperA.LowTemperature
noncomputable section

open scoped BigOperators Classical Matrix
open Matrix PaperA.Cubical PaperA.FK.Torus PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.NativePauli PaperA.NativeDavies PaperA.NativeCheckAlgebra PaperA.PauliQuotient
open PaperA.DiamondNorm PaperA.CompletePauliLift PaperA.ThermalFrameBridge PaperA.Relay PaperA.LogicalFiber

variable {L : ℕ} [NeZero L]

def oneSectorWitnessOfBondSet (p : Finset (Bond L) × Bool) : Syndrome (L := L) :=
  let c := edgeChain (p.1.map ⟨Subtype.val,Subtype.val_injective⟩)
  if h : FillableSector c then
    if p.2 then ⟨(c,0),h,(zeroSyndrome (L := L)).property.2⟩
      else ⟨(0,c),(zeroSyndrome (L := L)).property.1,h⟩
  else zeroSyndrome

def nativeWitnessBitUnions (L : ℕ) [NeZero L] (k : ℕ) : Finset (Finset (Bond L)) :=
  componentUnionCandidates (nativeTrailCandidates L) k

def nativeLegalWitnessCandidates (L : ℕ) [NeZero L] (k : ℕ) : Finset (Syndrome (L := L)) :=
  (((nativeWitnessBitUnions L k) ×ˢ (Finset.univ : Finset Bool)).image oneSectorWitnessOfBondSet).filter
    fun u => witnessLength u = k

theorem nativeLegalWitnessCandidates_count (hL : 5 ≤ L) {k : ℕ} (hk : 1 ≤ k) :
    ((nativeLegalWitnessCandidates L k).card : ℝ) ≤
      10 * ((8 / 7 : ℝ) * (L : ℝ)^4)^5 * ((k : ℝ)^4 * (7 : ℝ)^k) := by
  let C := nativeWitnessBitUnions L k
  have hn : (nativeLegalWitnessCandidates L k).card ≤ C.card * 2 := by
    unfold nativeLegalWitnessCandidates
    refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans_eq ?_)
    rw [Finset.card_product,Finset.card_univ,Fintype.card_bool]
  have hc : ((nativeLegalWitnessCandidates L k).card : ℝ) ≤ (C.card : ℝ) * 2 := by exact_mod_cast hn
  have hC : (C.card : ℝ) ≤ 5 * ((8 / 7 : ℝ)*(L : ℝ)^4)^5 * (k : ℝ)^4 * 7^k :=
    native_four_dimensional_witness_candidate_count hL hk
  exact hc.trans ((mul_le_mul_of_nonneg_right hC (by norm_num)).trans_eq (by ring))

/-- The witness-cover premise refers to the actual legal candidates
built from at most five edge-trail supports in one sector. -/
def NativeLowTemperatureCovered (bad : Syndrome (L := L) → Prop) (N : ℕ) : Prop :=
  ∀ s, bad s → ∃ (j : Fin N) (u : Syndrome (L := L)),
    u ∈ nativeLegalWitnessCandidates L (2*L+(j : ℕ)) ∧ containsWitness u s

def lowTemperatureWitnessCoverOfCandidates (hL : 5 ≤ L)
    {bad : Syndrome (L := L) → Prop} {N : ℕ} (cover : NativeLowTemperatureCovered bad N) :
    LowTemperatureWitnessCover L bad N := by
  let U (j : Fin N) := nativeLegalWitnessCandidates L (2*L+(j : ℕ))
  let entry (j : Fin N) := Fintype.equivFin ↥(U j)
  refine ⟨fun j => Fintype.card ↥(U j),fun j i => (entry j).symm i,?_ ,?_ ,?_⟩
  · intro j i
    exact (Finset.mem_filter.mp ((entry j).symm i).property).2
  · intro s hs
    obtain ⟨j,u,hu,contained⟩ := cover s hs
    refine ⟨j,entry j ⟨u,hu⟩,?_⟩
    rw [Equiv.symm_apply_apply]
    exact contained
  · intro j
    rw [Fintype.card_coe]
    exact nativeLegalWitnessCandidates_count hL (by omega)

theorem native_explicit_low_temperature_tail_of_candidate_cover (hL : 5 ≤ L)
    (wX wZ : Edge (Fin L) → ℝ) {w : ℝ} (hw : Real.log 7 < w)
    (hX : ∀ e, w ≤ wX e) (hZ : ∀ e, w ≤ wZ e)
    (rates : SingleFaceKMSRates (L := L))
    (HLS : NativeOperator L) (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : nativeSyndromeProjector hL zeroSyndrome * V = V)
    (bad : Syndrome (L := L) → Prop)
    (support : ∀ s a, ¬ bad s →
      sectionIncrement hL (correctionRepresentative hL (canonicalR1BFullData hL)) s a = 0)
    {N : ℕ} (cover : NativeLowTemperatureCovered bad N) (t : ℝ) (ht : 0 ≤ t) :
    let R := canonicalR1BFullData hL
    diamondNorm ((nativePrescribedRecovery hL R V hV hCode).val.comp
        (encodedEvolution hL wX wZ rates.rate HLS R V t) - LinearMap.id) ≤
      min 2 (explicitLowTemperatureConstant w * rates.gamma0 * t * (L : ℝ)^28 *
        Real.exp (-2*(w - Real.log 7)*(L : ℝ))) :=
  native_explicit_low_temperature_tail_of_legal_witnesses hL wX wZ hw hX hZ rates HLS ha hs
    V hV hCode bad support (lowTemperatureWitnessCoverOfCandidates hL cover) t ht

end
end PaperA.LowTemperature
-/
-- P1 END PaperA.NativeLowTemperatureCandidateCover

-- P1 SOURCE PaperA.NativeLowTemperatureCoefficient block
/-
module

public import PaperA.NativeLowTemperatureLifetime

/-! The two iterated limits on the actual native thermal lifetimes.
The explicit low tail supplies the whole lower interval. The remaining
input is the homogeneous logical-fiber bound for the complete KMS bath. -/

@[expose] public section
namespace PaperA.LowTemperature
noncomputable section

open scoped ENNReal Topology
open Filter PaperA.Targets PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.CompletePauliLift PaperA.PauliQuotient PaperA.LogicalFiber

theorem replacement_log_pos {ε : ℝ} (hε : admissible ε) :
    0 < Real.log (Real.sqrt 4095 / (replacementThreshold - ε)) := by
  apply Real.log_pos
  apply (lt_div_iff₀ (sub_pos.mpr hε.2)).2
  have two : replacementThreshold < 2 := by norm_num [replacementThreshold]
  have root : 2 < Real.sqrt 4095 := by
    have he := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 4095)
    have hn := Real.sqrt_nonneg 4095
    by_contra! h
    have hm := mul_le_mul h h hn (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith
  linarith [hε.1]

theorem native_low_temperature_coefficient_of_gap
    (F : NativeLowTemperatureFamily) (clock g : ℝ → ℝ)
    {ε : ℝ} (hε : admissible ε)
    (floor_pos : ∀ w > Real.log 7, 0 < g w)
    (cap_eq : ∀ w > Real.log 7, ∀ L [NeZero L] (hL : 5 ≤ L), (F w L hL).rates.gamma0 = clock w)
    (gap : ∀ w > Real.log 7, ∀ L [NeZero L] (hL : 5 ≤ L),
      NativeHomogeneousFiberGap hL (F w L hL) w (g w))
    (X : Readout) :
    let time (w : ℝ) (L : ℕ) := ENNReal.ofReal (clock w) * nativeLowTemperatureLife F w ε X L
    (∀ w > Real.log 7,
      2 * (w - Real.log 7) ≤ liminf (sizeRate (time w)) atTop ∧
        liminf (sizeRate (time w)) atTop ≤ limsup (sizeRate (time w)) atTop ∧
        limsup (sizeRate (time w)) atTop ≤ 2 * w) ∧
    Tendsto (fun w : ℝ => liminf (sizeRate (time w)) atTop / w) atTop (𝓝 2) ∧
    Tendsto (fun w : ℝ => limsup (sizeRate (time w)) atTop / w) atTop (𝓝 2) := by
  intro time
  apply iterated_low_temperature_coefficient time
  intro w hw
  let A := explicitLowTemperatureConstant w
  let c := Real.log (Real.sqrt 4095 / (replacementThreshold - ε))
  let B := clock w * Real.exp (2*w) * c / (2*g w)
  have hA : 0 < A := explicitLowTemperatureConstant_pos hw
  have hg := floor_pos w hw
  have hclock : 0 < clock w := by
    letI : NeZero 5 := ⟨by decide⟩
    rw [← cap_eq w hw 5 (by decide : 5 ≤ 5)]
    exact (F w 5 (by decide : 5 ≤ 5)).rates.gamma0_pos
  have hc : 0 < c := replacement_log_pos hε
  refine ⟨ε/A,div_pos hε.1 hA,B,by dsimp [B]; positivity,2,?_,?_⟩
  · filter_upwards [eventually_ge_atTop (5 : ℕ)] with L hL
    letI : NeZero L := ⟨by omega⟩
    have low := native_low_temperature_lifetime_lower hL (F w L hL) hw hε.1 X
    rw [cap_eq w hw L hL] at low
    change ENNReal.ofReal _ ≤ ENNReal.ofReal (clock w) * nativeLowTemperatureLife F w ε X L
    rw [nativeLowTemperatureLife,dite_eq_left hL]
    have hL' : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
    have scaled : ENNReal.ofReal (clock w) * ENNReal.ofReal
        (ε * Real.exp (2*(w-Real.log 7)*(L : ℝ)) / (A*clock w*(L : ℝ)^28)) ≤
        ENNReal.ofReal (clock w) * lifetime (nativeLowTemperatureError hL (F w L hL) w X) ε :=
      by gcongr
    rw [← ENNReal.ofReal_mul hclock.le] at scaled
    refine le_trans (le_of_eq (congrArg ENNReal.ofReal ?_)) scaled
    change ε/A * Real.exp (2*(w-Real.log 7)*(L : ℝ)) / (L : ℝ)^28 =
      clock w * (ε * Real.exp (2*(w-Real.log 7)*(L : ℝ)) / (A*clock w*(L : ℝ)^28))
    field_simp [hA.ne',hL'.ne',hclock.ne']
  · filter_upwards [eventually_ge_atTop (5 : ℕ)] with L hL
    letI : NeZero L := ⟨by omega⟩
    have up := native_low_temperature_lifetime_upper_of_gap hL (F w L hL)
      hg hε (gap w hw L hL) X
    change ENNReal.ofReal (clock w) * nativeLowTemperatureLife F w ε X L ≤ _
    rw [nativeLowTemperatureLife,dite_eq_left hL]
    have scaled : ENNReal.ofReal (clock w) *
        lifetime (nativeLowTemperatureError hL (F w L hL) w X) ε ≤
        ENNReal.ofReal (clock w) * ENNReal.ofReal ((L : ℝ)^2 * Real.exp (2*w*((L : ℝ)+1)) / (2*g w) * c) :=
      by gcongr
    rw [← ENNReal.ofReal_mul hclock.le] at scaled
    refine scaled.trans_eq (congrArg ENNReal.ofReal ?_)
    change clock w * ((L : ℝ)^2 * Real.exp (2*w*((L : ℝ)+1)) / (2*g w) * c) =
      B * Real.exp (2*w*(L : ℝ)) * (L : ℝ)^2
    rw [show 2*w*((L : ℝ)+1) = 2*w*(L : ℝ)+2*w by ring,Real.exp_add]
    dsimp [B]
    ring

end
end PaperA.LowTemperature
-/
-- P1 END PaperA.NativeLowTemperatureCoefficient

-- P1 SOURCE PaperA.NativeLowTemperatureFillingMinima block
/-
module

public import PaperA.NativeLowTemperatureSafetyReduction
public import PaperA.R1BFullAgreement
public import PaperA.LocalAgreement
public import PaperA.Incidence

/-! The canonical singleton is a global minimum, including when its
tie rule uses an intrinsic box. The length change is the exact face
symmetric-difference identity. -/

@[expose] public section
namespace PaperA.LowTemperature
noncomputable section

open scoped BigOperators Classical symmDiff
open PaperA.Cubical PaperA.Cubical.Grid PaperA.Components PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.ThermalFrameBridge PaperA.CompletePauliLift PaperA.NativePauli PaperA.Incidence

variable {L : ℕ} [NeZero L]

theorem whole_torus_fill_card_le (ord : LinearOrder (Face (Fin L))) {s : EC L}
    (hs : FillableSector s) (F : FC L) (fillsF : fills s F) :
    (r1bWholeTorusFill ord s).support.card ≤ F.support.card := by
  letI := ord
  have min := ((r1bWholeTorusFill_exact ord hs _).mp rfl).2 F fillsF
  exact Prod.Lex.monotone_fst_ofLex min

theorem r1b_singleton_card_le_unrestricted (hL : 5 ≤ L)
    (ord : LinearOrder (Face (Fin L))) {s : EC L} (hs : FillableSector s)
    {C : Finset (Edge (Fin L))} (hC : C ∈ allParts meet s.support)
    (F : FC L) (fillsF : fills (edgeChain C) F) :
    (r1bSingletonFill ord C).support.card ≤ F.support.card := by
  letI := ord
  by_cases short : ∃ B : ShortBox L, covers B C
  · obtain ⟨B,hB,_,agree⟩ := r1bSingletonFill_exact_intrinsic hL ord hs hC short
    have inside : ∀ e ∈ (edgeChain C).support, legalEdge e ∧ localized B e.shape := by
      intro e he
      rw [raw_edgeChain_support] at he
      exact ⟨rawComponent_legal hs hC e he,hB e he⟩
    obtain ⟨retract,weight⟩ := retract_filling B inside fillsF
    have min := ((agree _).mp rfl).2 _ retract
    have small : (r1bSingletonFill ord C).support.card ≤ (pushFaces B.retract F).support.card :=
      Prod.Lex.monotone_fst_ofLex min
    exact small.trans weight
  · simp only [r1bSingletonFill,ite_eq_right short]
    exact whole_torus_fill_card_le ord ⟨F,fillsF⟩ F fillsF

theorem r1b_full_correction_eq_null_sum (edgeOrd : LinearOrder (Edge (Fin L)))
    (ord : LinearOrder (Face (Fin L))) (s : EC L) (hs : FillableSector s)
    (null : ∀ C ∈ allParts meet s.support, componentZeroWinding C) :
    r1bFullSectorCorrection edgeOrd ord s hs = ∑ C ∈ allParts meet s.support, r1bSingletonFill ord C := by
  have hFilter : (allParts meet s.support).filter componentZeroWinding = allParts meet s.support :=
    Finset.filter_eq_self.mpr null
  have hRemain := r1bRemainingComponents_empty s null
  have hGroups : r1bNonzeroGroups edgeOrd s hs = [] := by
    letI : LinearOrder (Finset (Edge (Fin L))) := componentOrder edgeOrd
    letI : Fintype (Finset (Edge (Fin L))) := Fintype.ofFinite _
    unfold r1bNonzeroGroups
    rw [minimumZeroGroups]
    rw [dite_eq_right (by rw [hRemain]; simp : ¬ (r1bRemainingComponents s).Nonempty)]
  unfold r1bFullSectorCorrection
  rw [hFilter,hGroups,List.map_nil,List.sum_nil,add_zero]

theorem allParts_singleton_chain {s : EC L} {C : Finset (Edge (Fin L))}
    (parts : allParts meet s.support = {C}) : edgeChain C = s := by
  have sum : componentGroupChain (allParts meet s.support) = s :=
    (sum_parts meet s.support atom).trans (support_edgeChain s)
  rwa [parts,componentGroupChain,Finset.sum_singleton] at sum

theorem fillable_sector_single_component_null {s : EC L} (hs : FillableSector s)
    {C : Finset (Edge (Fin L))} (parts : allParts meet s.support = {C}) :
    componentZeroWinding C := by
  intro i
  rw [allParts_singleton_chain parts]
  obtain ⟨F,_,rfl⟩ := hs
  exact winding_boundary i F

theorem r1b_full_correction_single_component_card_le (hL : 5 ≤ L)
    (edgeOrd : LinearOrder (Edge (Fin L))) (ord : LinearOrder (Face (Fin L)))
    {s : EC L} (hs : FillableSector s) {C : Finset (Edge (Fin L))}
    (parts : allParts meet s.support = {C}) (F : FC L) (fillsF : fills s F) :
    (r1bFullSectorCorrection edgeOrd ord s hs).support.card ≤ F.support.card := by
  have zero := fillable_sector_single_component_null hs parts
  have allZero : ∀ D ∈ allParts meet s.support, componentZeroWinding D := by
    intro D hD
    rw [parts] at hD
    exact (Finset.mem_singleton.mp hD).symm ▸ zero
  rw [r1b_full_correction_eq_null_sum edgeOrd ord s hs allZero,parts,Finset.sum_singleton]
  have hC : C ∈ allParts meet s.support := parts.symm ▸ Finset.mem_singleton_self C
  have Ffills : fills (edgeChain C) F := by rwa [allParts_singleton_chain parts]
  exact r1b_singleton_card_le_unrestricted hL ord hs hC F Ffills

theorem physical_face_boundary_card (hL : 5 ≤ L) (f : PhysicalFace (L := L)) :
    (boundaryFace f.val).support.card = 4 := by
  rw [← faceBoundary_map_edgeEmbedding hL f.val f.property, Finset.card_map]
  exact faceBoundary_card (by omega) _

/-- Adding the face changes the remaining length by four minus twice the
occupied portion of the face boundary, stated without subtraction. -/
theorem incidentSectorChain_card_update (hL : 5 ≤ L) (s : EC L) (f : PhysicalFace (L := L)) :
    (incidentSectorChain (s + boundaryFace f.val) f.val).support.card +
      2 * ((incidentSectorChain s f.val).support ∩ (boundaryFace f.val).support).card =
      (incidentSectorChain s f.val).support.card + 4 := by
  rw [incidentSectorChain_update, PaperA.LocalAgreement.support_add_symmDiff,
    ← physical_face_boundary_card hL f]
  exact PaperA.LocalAgreement.card_symmDiff_add_inter _ _

end
end PaperA.LowTemperature
-/
-- P1 END PaperA.NativeLowTemperatureFillingMinima

-- P1 SOURCE PaperA.NativeLowTemperatureMembraneCuts block
/-
module

public import PaperA.RelayDoubleCutCoordinates

/-! A coordinate membrane contributes on every translate of its own
double cut, and contributes zero in the other orientations. -/

@[expose] public section
namespace PaperA.LowTemperature
noncomputable section

open scoped BigOperators Classical Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid Tile PaperA.Relay.Scan
open PaperA.PauliQuotient

variable {L : ℕ} [NeZero L]

private theorem sweep_full_entry {n : ℕ} (C : Chain (Word L n)) (b : Tile L) (v : Word L n) :
    sweep 0 L C (b,v) = match b with | vertex _ => 0 | edge _ => C v := by
  rw [sweep,LinearMap.sum_apply,Finset.sum_apply']
  cases b with
  | vertex x => simp [cons_coefficient (n := n)]
  | edge x =>
    simp only [zero_add,cons_coefficient (n := n),Tile.edge.injEq]
    rw [Finset.sum_eq_single x.val]
    · simp
    · intro j hj hne
      have hcast : (j : Fin L) ≠ x := by
        intro he
        have hv := congrArg Fin.val he
        exact hne (by simpa [Fin.val_natCast,Nat.mod_eq_of_lt (Finset.mem_range.mp hj)] using hv)
      simp [hcast]
    · exact fun h => (h (Finset.mem_range.mpr x.isLt)).elim

private def projectsTile : Tile L → Tile L → Prop
  | vertex _, vertex y => y = 0
  | edge x, edge _ => x.val+1 = L
  | _, _ => False

private def projectsWord : {n : ℕ} → Word L n → Word L n → Prop
  | 0, _, _ => True
  | _+1, (a,w), (b,v) => projectsTile a b ∧ projectsWord w v

private theorem torusP_atom_entry {n : ℕ} (w v : Word L n) :
    (torusP n (atom w)) v = if projectsWord w v then 1 else 0 := by
  induction n with
  | zero =>
    cases w
    cases v
    simp [torusP,projectsWord,atom]
  | succ n ih =>
    obtain ⟨a,w⟩ := w
    obtain ⟨b,v⟩ := v
    rw [← cons_atom (n := n) a w,p_cons]
    cases a with
    | vertex x =>
      cases b with
      | vertex y =>
        rw [show circleP (n := n) (vertex x) = cons (vertex 0) from rfl,cons_coefficient (n := n),ih]
        by_cases hy : y = 0 <;> simp [projectsWord,projectsTile,hy,eq_comm]
      | edge y =>
        rw [show circleP (n := n) (vertex x) = cons (vertex 0) from rfl,cons_coefficient (n := n)]
        simp [projectsWord,projectsTile]
    | edge x =>
      by_cases hx : x.val+1 = L
      · rw [show circleP (n := n) (edge x) = sweep 0 L by simp [circleP,hx],
          sweep_full_entry (n := n)]
        cases b <;> simp [ih,projectsWord,projectsTile,hx]
      · rw [show circleP (n := n) (edge x) = 0 by simp [circleP,hx]]
        cases b <;> simp [projectsWord,projectsTile,hx]

private theorem projectsWord_four (w v : Word L 4) :
    projectsWord w v ↔ ∀ i : Axis, projectsTile (tiles w i) (tiles v i) := by
  obtain ⟨a,b,c,d,z⟩ := w
  cases z
  obtain ⟨e,f,g,h,z⟩ := v
  cases z
  constructor
  · intro hm i
    fin_cases i
    · exact hm.1
    · exact hm.2.1
    · exact hm.2.2.1
    · exact hm.2.2.2.1
  · intro hm
    exact ⟨hm 0,hm 1,hm 2,hm 3,trivial⟩

private def closesTile : Tile L → Prop
  | vertex _ => True
  | edge x => x.val+1 = L

private theorem usesClosingEdges_cons_iff {n : ℕ} (a : Tile L) (v : Word L n) :
    usesClosingEdges (n := n+1) (a,v) ↔ closesTile a ∧ usesClosingEdges v := by
  cases a <;> simp [usesClosingEdges,closesTile]

theorem usesClosingEdges_of_tiles (v : Word L 4) (hv : ∀ i x, tiles v i = edge x → x.val+1 = L) :
    usesClosingEdges v := by
  have every (i : Axis) : closesTile (tiles v i) := by
    cases eq : tiles v i with
    | vertex _ => trivial
    | edge x => exact hv i x eq
  obtain ⟨a,b,c,d,z⟩ := v
  cases z
  exact (usesClosingEdges_cons_iff (n := 3) a (b,c,d,PUnit.unit)).mpr ⟨every 0,
    (usesClosingEdges_cons_iff (n := 2) b (c,d,PUnit.unit)).mpr ⟨every 1,
      (usesClosingEdges_cons_iff (n := 1) c (d,PUnit.unit)).mpr ⟨every 2,
        (usesClosingEdges_cons_iff (n := 0) d PUnit.unit).mpr ⟨every 3,trivial⟩⟩⟩⟩

theorem dirs_shiftWordEquiv (s : Vertex L) (v : Word L 4) :
    dirs (shiftWordEquiv s v) = dirs v := by
  ext i
  simp only [dirs,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [shiftWordEquiv_tiles s v i]
  cases tiles v i <;> rfl

theorem base_shiftWordEquiv (s : Vertex L) (v : Word L 4) (i : Axis) :
    baseOf (shiftWordEquiv s v) i = baseOf v i + s i := by
  change coord (tiles (shiftWordEquiv s v) i) = coord (tiles v i) + s i
  rw [shiftWordEquiv_tiles]
  cases tiles v i <;> rfl

theorem coordinateMembraneClass_mem_support_iff (I : MembraneDirection) (v : Word L 4) :
    v ∈ (coordinateMembraneClass (L := L) I).support ↔
      dirs v = I.val ∧ ∀ i ∉ I.val, baseOf v i = 0 := by
  have last : (closingCoordinate (L := L)).val + 1 = L := by
    have pos := Nat.pos_of_ne_zero (NeZero.ne L)
    change L-1+1 = L
    omega
  rw [Finsupp.mem_support_iff,coordinateMembraneClass,torusP_atom_entry]
  have nz : ((if projectsWord (membraneRepresentative I.val) v then (1 : ZMod 2) else 0) ≠ 0) ↔
      projectsWord (membraneRepresentative I.val) v := by
    by_cases h : projectsWord (membraneRepresentative I.val) v <;> simp [h]
  rw [nz,projectsWord_four]
  constructor
  · intro hp
    constructor
    · ext i
      change i ∈ dirs v ↔ i ∈ I.val
      have dmem : i ∈ dirs v ↔ activeTile (tiles v i) = true := by simp [dirs]
      rw [dmem]
      have at_i := hp i
      by_cases hi : i ∈ I.val
      · simp only [membraneRepresentative,native,tiles_four,hi,ite_true] at at_i
        cases eq : tiles v i with
        | vertex x => simp [eq,projectsTile] at at_i
        | edge x => simp [activeTile,hi]
      · simp only [membraneRepresentative,native,tiles_four,hi,ite_false] at at_i
        cases eq : tiles v i with
        | vertex x => simp [activeTile,hi]
        | edge x => simp [eq,projectsTile] at at_i
    · intro i hi
      have at_i := hp i
      simp only [membraneRepresentative,native,tiles_four,hi,ite_false] at at_i
      cases eq : tiles v i with
      | vertex x =>
        simpa [baseOf,eq,coord,projectsTile] using (show x = 0 by simpa [eq,projectsTile] using at_i)
      | edge x => simp [eq,projectsTile] at at_i
  · rintro ⟨hd,hb⟩ i
    have hp : (activeTile (tiles v i) = true) ↔ i ∈ I.val := by
      rw [← hd]
      simp [dirs]
    by_cases hi : i ∈ I.val
    · simp only [membraneRepresentative,native,tiles_four,hi,ite_true]
      cases eq : tiles v i with
      | vertex x => simp [eq,activeTile,hi] at hp
      | edge x => exact last
    · simp only [membraneRepresentative,native,tiles_four,hi,ite_false]
      cases eq : tiles v i with
      | vertex x => simpa [baseOf,eq,coord,projectsTile] using hb i hi
      | edge x => simp [eq,activeTile,hi] at hp

private def cutCell (I : MembraneDirection) (s : Vertex L) : Word L 4 :=
  native I.val (fun i => if i ∈ I.val then closingCoordinate - s i else 0)

private theorem projected_plane_cut_card (I J : MembraneDirection) (s : Vertex L) :
    (doubleCutFaces I (recode (shiftWordEquiv s) (coordinateMembraneClass (L := L) J))).card =
      if I = J then 1 else 0 := by
  let T := recode (shiftWordEquiv s) (coordinateMembraneClass (L := L) J)
  have sup : T.support = (coordinateMembraneClass (L := L) J).support.image (shiftWordEquiv s) :=
    Finsupp.mapDomain_support_of_injective (shiftWordEquiv s).injective _
  have wind_support {v} (h : v ∈ doubleCutFaces I T) :
      ∃ w ∈ (coordinateMembraneClass (L := L) J).support,
        v = shiftWordEquiv s w ∧ dirs v = I.val ∧ usesClosingEdges v := by
    obtain ⟨hs,hd,hc⟩ := Finset.mem_filter.mp h
    obtain ⟨w,hw,eq⟩ := Finset.mem_image.mp (sup ▸ hs)
    exact ⟨w,hw,eq.symm,hd,hc⟩
  by_cases same : I = J
  · subst J
    have eq_single : doubleCutFaces I T = {shiftWordEquiv s (cutCell I s)} := by
      ext v
      constructor
      · intro hv
        obtain ⟨w,hw,rfl,_,closed⟩ := wind_support hv
        obtain ⟨hd,hv⟩ := coordinateMembraneClass_mem_support_iff I w |>.mp hw
        have equal : baseOf w = baseOf (cutCell I s) := by
          funext i
          rw [show baseOf (cutCell I s) i = _ from congrFun (base_native _ _) i]
          by_cases hI : i ∈ I.val
          · have active : activeTile (tiles w i) = true := by
              have hi : i ∈ dirs w := hd.symm ▸ hI
              exact (Finset.mem_filter.mp hi).2
            cases ht : tiles w i with
            | vertex x => simp [ht,activeTile] at active
            | edge x =>
              have hl := edge_closes_of_usesClosingEdges closed (i := i) (x := x+s i)
                (by rw [shiftWordEquiv_tiles,ht]; rfl)
              have hc : x+s i = closingCoordinate := Fin.ext (by
                change (x+s i).val = L-1
                exact Nat.eq_sub_of_add_eq hl)
              simpa [baseOf,ht,coord,hI] using eq_sub_of_add_eq hc
          · simpa [hI] using hv i hI
        have hw' : w = cutCell I s := by
          calc
            _ = native (dirs w) (baseOf w) := (native_word w).symm
            _ = native I.val (baseOf (cutCell I s)) := by rw [hd,equal]
            _ = _ := by
              dsimp only [cutCell]
              rw [base_native]
        simp [hw']
      · intro hv
        obtain rfl := Finset.mem_singleton.mp hv
        have hmem : cutCell I s ∈ (coordinateMembraneClass (L := L) I).support := by
          apply (coordinateMembraneClass_mem_support_iff I _).mpr
          exact ⟨dirs_native _ _,fun i hi => by simp [cutCell,hi]⟩
        apply Finset.mem_filter.mpr
        refine ⟨sup.symm ▸ Finset.mem_image_of_mem _ hmem, ?_, ?_⟩
        · rw [dirs_shiftWordEquiv]
          exact dirs_native _ _
        · apply usesClosingEdges_of_tiles
          intro i x hx
          rw [shiftWordEquiv_tiles] at hx
          by_cases hi : i ∈ I.val
          · simp only [cutCell,native,tiles_four,hi,ite_true,shiftTile,sub_add_cancel,Tile.edge.injEq] at hx
            rw [← hx]
            have pos := Nat.pos_of_ne_zero (NeZero.ne L)
            change L-1+1 = L
            omega
          · simp [cutCell,native,hi,shiftTile] at hx
    change (doubleCutFaces I T).card = if I = I then 1 else 0
    rw [eq_single,if_pos rfl,Finset.card_singleton]
  · have empty : doubleCutFaces I T = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro v hv
      obtain ⟨w,hw,rfl,eq,_⟩ := wind_support hv
      rw [dirs_shiftWordEquiv] at eq
      exact same (Subtype.ext (eq.symm.trans ((coordinateMembraneClass_mem_support_iff J w).mp hw).1))
    simpa only [T,if_neg same,Finset.card_empty] using congrArg Finset.card empty

theorem shifted_coordinateMembraneClass_coefficient (I J : MembraneDirection) (s : Vertex L) :
    (torusP 4 (recode (shiftWordEquiv s) (coordinateMembraneClass (L := L) J))) (membraneRepresentative I.val) =
      if I = J then 1 else 0 := by
  rw [membrane_coefficient_eq_doubleCut,projected_plane_cut_card]
  split <;> simp

end
end PaperA.LowTemperature
-/
-- P1 END PaperA.NativeLowTemperatureMembraneCuts

-- P1 SOURCE PaperA.NativeLowTemperaturePaperCoefficient block
/-
module

public import PaperA.NativeLowTemperatureCoefficient
public import PaperA.NativeLowTemperatureSheetEnergy
public import PaperA.NativeLowTemperatureSheetEndpoints

/-! The manuscript's iterated low-temperature coefficient for the
actual homogeneous periodic face code and its prescribed thermal frame. -/

@[expose] public section
namespace PaperA.LowTemperature
noncomputable section

open scoped ENNReal Topology
open Filter PaperA.Targets PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.CompletePauliLift PaperA.PauliQuotient PaperA.LogicalFiber
open PaperA.LogicalSignDecomposition PaperA.PauliSlabPotential

variable {L : ℕ} [NeZero L]

/-- The lower rate bound is imposed at every realized single-face Bohr frequency. -/
def NativeHomogeneousBathFloor (hL : 5 ≤ L) (F : NativeLowTemperatureData hL)
    (w g : ℝ) : Prop :=
  ∀ (a : SingleFaceLabel L) (s : Syndrome (L := L)),
    g ≤ F.rates.rate a (bohrDrop hL (fun _ => w) (fun _ => w) a s)

theorem native_homogeneous_bath_floor_of_five_frequencies (hL : 5 ≤ L)
    (F : NativeLowTemperatureData hL) (w g : ℝ)
    (floor : ∀ (a : SingleFaceLabel L) (j : Fin 5),
      g ≤ F.rates.rate a (w * (2*(j.val : ℝ)-4))) :
    NativeHomogeneousBathFloor hL F w g := by
  intro a s
  obtain ⟨j,eq⟩ := native_homogeneous_bohr_on_five_frequencies hL w a s
  rw [eq]
  exact floor a j

theorem native_homogeneous_membrane_gap (hL : 5 ≤ L) (F : NativeLowTemperatureData hL)
    {w g : ℝ} (hw : 0 ≤ w) (hg : 0 < g) (floor : NativeHomogeneousBathFloor hL F w g) :
    NativeHomogeneousFiberGap hL F w g := by
  intro f center
  have positive : 0 < L^2 := pow_pos (by omega : 0 < L) 2
  have actualFloor (x : PauliClass L) (a : SingleFaceLabel L) :
      g ≤ CompletePauliLift.rate hL (fun _ => w) (fun _ => w) F.rates.rate x a :=
    floor a (syndrome hL x)
  have spans : Submodule.span (ZMod 2)
      (Set.range (logicalMembraneBasis hL : SlabDirection → logicalKernel hL)) = ⊤ :=
    (logicalMembraneBasis hL).span_eq
  have gap := native_fiber_gap_of_face_words hL (fun _ => w) (fun _ => w) F.rates.rate
    g (2*w*((L : ℝ)+1)) hg actualFloor (logicalMembraneBasis hL) spans
    (membraneLabel hL) (L^2) positive (membrane_word_ends hL) (membraneLabel_unique hL)
    (fun j i _ x => membrane_prefix_energy_rise_le hL w hw j i x) f center
  simpa only [nativeLowTemperatureGapBound,Nat.cast_pow,
    show -(2*w*((L : ℝ)+1)) = -2*w*((L : ℝ)+1) by ring] using gap

theorem native_low_temperature_coefficient
    (F : NativeLowTemperatureFamily) (clock g : ℝ → ℝ)
    {ε : ℝ} (hε : admissible ε)
    (floor_pos : ∀ w > Real.log 7, 0 < g w)
    (cap_eq : ∀ w > Real.log 7, ∀ L [NeZero L] (hL : 5 ≤ L), (F w L hL).rates.gamma0 = clock w)
    (bath_floor : ∀ w > Real.log 7, ∀ L [NeZero L] (hL : 5 ≤ L),
      NativeHomogeneousBathFloor hL (F w L hL) w (g w))
    (X : Readout) :
    let time (w : ℝ) (L : ℕ) := ENNReal.ofReal (clock w) * nativeLowTemperatureLife F w ε X L
    (∀ w > Real.log 7,
      2 * (w - Real.log 7) ≤ liminf (sizeRate (time w)) atTop ∧
        liminf (sizeRate (time w)) atTop ≤ limsup (sizeRate (time w)) atTop ∧
        limsup (sizeRate (time w)) atTop ≤ 2 * w) ∧
    Tendsto (fun w : ℝ => liminf (sizeRate (time w)) atTop / w) atTop (𝓝 2) ∧
    Tendsto (fun w : ℝ => limsup (sizeRate (time w)) atTop / w) atTop (𝓝 2) := by
  refine native_low_temperature_coefficient_of_gap F clock g hε floor_pos cap_eq ?_ X
  intro w hw L _ hL
  have positive : 0 < w := (Real.log_pos (by norm_num : (1 : ℝ) < 7)).trans hw
  exact native_homogeneous_membrane_gap hL (F w L hL) positive.le (floor_pos w hw)
    (bath_floor w hw L hL)

end
end PaperA.LowTemperature
-/
-- P1 END PaperA.NativeLowTemperaturePaperCoefficient

-- P1 SOURCE PaperA.NativeLowTemperaturePaperCover block
/-
module

public import PaperA.NativeLowTemperatureCandidateCover
public import PaperA.NativeLowTemperatureWitnessGroups

/-! Legal witness coverage for the paper's actual two-sector bad event.
The assigned dynamic implication is left as a one-sided safety premise. -/

@[expose] public section
namespace PaperA.LowTemperature
noncomputable section

open scoped BigOperators Classical Matrix
open Matrix PaperA.Cubical PaperA.Cubical.Grid PaperA.Components PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.ThermalFrameBridge PaperA.CompletePauliLift
open PaperA.NativePauli PaperA.NativeDavies PaperA.NativeCheckAlgebra PaperA.PauliQuotient
open PaperA.DiamondNorm PaperA.Relay PaperA.LogicalFiber

private theorem biUnion_mem_orderedComponentUnions {I E : Type*} [Fintype E]
    (T : ℕ → Finset (Finset E)) (A : I → Finset E) (G : Finset I) (nonempty : G.Nonempty)
    (positive : ∀ i ∈ G, 0 < (A i).card) (member : ∀ i ∈ G, A i ∈ T (A i).card) :
    G.biUnion A ∈ orderedComponentUnions T (G.card-1) (∑ i ∈ G, (A i).card) := by
  induction G using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty nonempty).elim
  | @insert i G hi ih =>
    rw [Finset.biUnion_insert,Finset.card_insert_of_notMem hi,Finset.sum_insert hi]
    have hi_mem : i ∈ insert i G := Finset.mem_insert_self _ _
    have hiPos := positive i hi_mem
    have hiT := member i hi_mem
    by_cases nonemptyG : G.Nonempty
    · have hGpos := Finset.card_pos.mpr nonemptyG
      have hG := ih nonemptyG
        (fun j hj => positive j (Finset.mem_insert_of_mem hj))
        (fun j hj => member j (Finset.mem_insert_of_mem hj))
      have steps : G.card+1-1 = (G.card-1)+1 := by omega
      rw [steps,orderedComponentUnions]
      let j := (A i).card-1
      have length : j+1 = (A i).card := by omega
      refine Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr (by omega),?_⟩
      rw [length,Nat.add_sub_cancel_left]
      exact Finset.mem_image.mpr ⟨(A i,G.biUnion A),Finset.mem_product.mpr ⟨hiT,hG⟩,rfl⟩
    · have emp := Finset.not_nonempty_iff_eq_empty.mp nonemptyG
      simpa [emp,orderedComponentUnions] using hiT

variable {L : ℕ} [NeZero L]

theorem raw_edgeChain_support (A : Finset (Edge (Fin L))) : (edgeChain A).support = A := by
  ext e
  rw [Finsupp.mem_support_iff]
  have entry : edgeChain A e = if e ∈ A then 1 else 0 := by
    rw [edgeChain,Finsupp.finsetSum_apply]
    simp only [atom,Finsupp.single_apply,Finset.sum_ite_eq']
  rw [entry]
  split <;> simp_all

private theorem readBondSupport_card_of_legal (A : Finset (Edge (Fin L))) (hA : ∀ e ∈ A, legalEdge e) :
    (readBondSupport A).card = A.card := by
  have h := congrArg Finset.card (readBondSupport_projects A hA)
  simpa only [Finset.card_map] using h

theorem rawComponent_mem_nativeTrailCandidates {s : EC L} (hs : FillableSector s)
    {C : Finset (Edge (Fin L))} (mem : C ∈ allParts meet s.support) :
    readBondSupport C ∈ nativeTrailCandidates L C.card := by
  obtain ⟨u,reach⟩ := raw_component_has_bond_root s hs C mem
  have hTrail := mem_trailSupports_of_even_rooted (graph L) u (rawComponent_bondEven hs mem) reach
  rw [readBondSupport_card_of_legal C (rawComponent_legal hs mem)] at hTrail
  have positive := Finset.card_pos.mpr (raw_part_nonempty mem)
  cases eq : C.card with
  | zero => omega
  | succ n =>
    rw [eq] at hTrail
    rw [nativeTrailCandidates]
    exact Finset.mem_biUnion.mpr ⟨u,Finset.mem_univ _,hTrail⟩

private theorem oneSectorWitness_of_actual_group (hL : 5 ≤ L) (s : Syndrome (L := L))
    (side : Bool) (G : Finset (Finset (Edge (Fin L))))
    (sub : G ⊆ allParts meet (if side then s.val.1 else s.val.2).support)
    (nonempty : G.Nonempty) (few : G.card ≤ 5)
    (hw : groupWinding componentWindingVector G = 0)
    (large : 2*L ≤ ∑ C ∈ G, C.card) :
    ∃ (j : Fin (Fintype.card (Edge (Fin L)) + 1)) (u : Syndrome (L := L)),
      u ∈ nativeLegalWitnessCandidates L (2*L+(j : ℕ)) ∧ containsWitness u s := by
  let c := if side then s.val.1 else s.val.2
  have hc : FillableSector c := by cases side <;> first | exact s.property.1 | exact s.property.2
  let U := G.biUnion id
  let k := ∑ C ∈ G, C.card
  have hSub : U ⊆ c.support := by
    intro e he
    obtain ⟨C,hC,heC⟩ := Finset.mem_biUnion.mp he
    exact raw_part_subset (sub hC) heC
  have hlegal (e : Edge (Fin L)) (he : e ∈ U) : legalEdge e :=
    (fillable_sector_geometry hc).1 e (hSub he)
  have length : U.card = k :=
    Finset.card_biUnion (fun C hC D hD hne => raw_parts_disjoint (sub hC) (sub hD) hne)
  have fit : k ≤ Fintype.card (Edge (Fin L)) := by rw [← length]; exact Finset.card_le_univ U
  let j : Fin (Fintype.card (Edge (Fin L)) + 1) := ⟨k-2*L,by omega⟩
  have hj : 2*L+(j : ℕ) = k := by dsimp [j]; omega
  let A := readBondSupport U
  letI : DecidableEq (Bond L) := Classical.decEq _
  have read_eq : G.biUnion readBondSupport = A := by
    ext e
    simp [A,U,Finset.mem_biUnion]
  have candidate : A ∈ nativeWitnessBitUnions L k := by
    have hmem := biUnion_mem_orderedComponentUnions (nativeTrailCandidates L) readBondSupport G nonempty
      (fun C hC => by
        rw [readBondSupport_card_of_legal C (rawComponent_legal hc (sub hC))]
        exact Finset.card_pos.mpr (raw_part_nonempty (sub hC)))
      (fun C hC => by
        rw [readBondSupport_card_of_legal C (rawComponent_legal hc (sub hC))]
        exact rawComponent_mem_nativeTrailCandidates hc (sub hC))
    rw [read_eq,Finset.sum_congr rfl (fun C hC =>
      readBondSupport_card_of_legal C (rawComponent_legal hc (sub hC)))] at hmem
    unfold nativeWitnessBitUnions componentUnionCandidates
    refine Finset.mem_biUnion.mpr ⟨G.card-1,Finset.mem_range.mpr ?_,hmem⟩
    have hp := Finset.card_pos.mpr nonempty
    omega
  let u := oneSectorWitnessOfBondSet (A,side)
  have hproject : A.map ⟨Subtype.val,Subtype.val_injective⟩ = U := readBondSupport_projects U hlegal
  have hfill : FillableSector (edgeChain U) := by
    rw [← componentGroupChain_eq_union sub]
    exact componentGroup_fillable hL c hc G sub hw
  have val : u.val = if side then (edgeChain U,0) else (0,edgeChain U) := by
    simp only [u,oneSectorWitnessOfBondSet,hproject,dite_eq_left hfill]
    cases side <;> rfl
  have hlen : witnessLength u = k := by
    unfold witnessLength
    rw [val]
    cases side <;> simp [raw_edgeChain_support,length]
  have hcontains : containsWitness u s := by
    unfold containsWitness
    rw [val]
    cases side <;> simp_all [c,raw_edgeChain_support]
  refine ⟨j,u,?_ ,hcontains⟩
  rw [hj]
  exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _
    (Finset.mem_product.mpr ⟨candidate,Finset.mem_univ side⟩),hlen⟩

/-- The static covering hypothesis is proved for the actual bad event. -/
theorem nativeLowTemperatureCovered_paperBad (hL : 5 ≤ L) :
    NativeLowTemperatureCovered (nativeLowTemperatureBad (L := L))
      (Fintype.card (Edge (Fin L)) + 1) := by
  intro s bad
  rcases bad with primal | dual
  · obtain ⟨G,sub,ne,few,zero,large⟩ := lowTemperature_sector_has_witness_group hL s.val.1 s.property.1 primal
    exact oneSectorWitness_of_actual_group hL s true G sub ne few zero large
  · obtain ⟨G,sub,ne,few,zero,large⟩ := lowTemperature_sector_has_witness_group hL s.val.2 s.property.2 dual
    exact oneSectorWitness_of_actual_group hL s false G sub ne few zero large

theorem native_explicit_low_temperature_tail_of_paper_safety (hL : 5 ≤ L)
    (wX wZ : Edge (Fin L) → ℝ) {w : ℝ} (hw : Real.log 7 < w)
    (hX : ∀ e, w ≤ wX e) (hZ : ∀ e, w ≤ wZ e)
    (rates : SingleFaceKMSRates (L := L))
    (HLS : NativeOperator L) (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : nativeSyndromeProjector hL zeroSyndrome * V = V)
    (safe : ∀ s a, ¬ nativeLowTemperatureBad s →
      sectionIncrement hL (correctionRepresentative hL (canonicalR1BFullData hL)) s a = 0)
    (t : ℝ) (ht : 0 ≤ t) :
    let R := canonicalR1BFullData hL
    diamondNorm ((nativePrescribedRecovery hL R V hV hCode).val.comp
        (encodedEvolution hL wX wZ rates.rate HLS R V t) - LinearMap.id) ≤
      min 2 (explicitLowTemperatureConstant w * rates.gamma0 * t * (L : ℝ)^28 *
        Real.exp (-2*(w - Real.log 7)*(L : ℝ))) :=
  native_explicit_low_temperature_tail_of_candidate_cover hL wX wZ hw hX hZ rates HLS ha hs
    V hV hCode nativeLowTemperatureBad safe (nativeLowTemperatureCovered_paperBad hL) t ht

end
end PaperA.LowTemperature
-/
-- P1 END PaperA.NativeLowTemperaturePaperCover

-- P1 SOURCE PaperA.NativeLowTemperatureSafetyReduction block
/-
module

public import PaperA.NativeLowTemperatureIncidentBudget

/-! The area estimate for the actual incident decoder fillings is
sufficient for one-sided safety of the physical primal and dual labels. -/

@[expose] public section
namespace PaperA.LowTemperature
noncomputable section

open scoped BigOperators Classical Matrix
open PaperA.Cubical PaperA.Cubical.Grid PaperA.Components PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.ThermalFrameBridge PaperA.CompletePauliLift PaperA.NativePauli PaperA.PauliQuotient
open PaperA.Relay PaperA.LogicalFiber PaperA.NativeDavies PaperA.NativeCheckAlgebra PaperA.DiamondNorm

variable {L : ℕ} [NeZero L]

/-- The outstanding numerical estimate is entirely in the incident
components, evaluated with the original prescribed decoder. -/
def NativeLowTemperatureIncidentArea (hL : 5 ≤ L) : Prop :=
  ∀ (kind : PauliKind) (s : EC L) (f : PhysicalFace (L := L)),
    FillableSector s → ¬ lowTemperatureSectorBad s →
    ∀ (old : FillableSector (incidentSectorChain s f.val))
      (new : FillableSector (incidentSectorChain (s + boundaryFace f.val) f.val)),
      (r1bFullSectorCorrection physicalEdgeOrder (r1bSectorFaceOrder hL kind)
          (incidentSectorChain s f.val) old).support.card +
        (r1bFullSectorCorrection physicalEdgeOrder (r1bSectorFaceOrder hL kind)
          (incidentSectorChain (s + boundaryFace f.val) f.val) new).support.card + 1 < L^2

private def decodedSectorClass (hL : 5 ≤ L) (kind : PauliKind)
    (s : EC L) (hs : FillableSector s) : SectorClass L :=
  let ord := r1bSectorFaceOrder hL kind
  legalFaceClass hL (r1bFullSectorCorrection physicalEdgeOrder ord s hs)
    (r1bFullSectorCorrection_fills hL physicalEdgeOrder ord s hs).1

private theorem decodedSectorClass_congr (hL : 5 ≤ L) (kind : PauliKind)
    {s t : EC L} (hs : FillableSector s) (ht : FillableSector t) (eq : s = t) :
    decodedSectorClass hL kind s hs = decodedSectorClass hL kind t ht := by
  subst t
  rfl

theorem native_low_temperature_safe_of_incident_area (hL : 5 ≤ L)
    (area : NativeLowTemperatureIncidentArea hL) (s : Syndrome (L := L))
    (a : SingleFaceLabel L) (good : ¬ nativeLowTemperatureBad s) :
    sectionIncrement hL (correctionRepresentative hL (canonicalR1BFullData hL)) s a = 0 := by
  let f := selectedPhysicalFace hL a
  let c := selectedRawSyndrome a.kind s
  let t := updateSyndrome hL a s
  have selectedFillable (kind : PauliKind) (y : Syndrome (L := L)) :
      FillableSector (selectedRawSyndrome kind y) := by
    cases kind with
    | z => exact y.property.1
    | x => exact y.property.2
  have hc : FillableSector c := selectedFillable _ _
  have act : selectedRawSyndrome a.kind t = c + boundaryFace f.val := selectedRawSyndrome_update hL s a
  have ht₀ : FillableSector (selectedRawSyndrome a.kind t) := selectedFillable _ _
  have ht : FillableSector (c + boundaryFace f.val) := act ▸ ht₀
  have good_c : ¬ lowTemperatureSectorBad c := by
    intro bad
    apply good
    cases hk : a.kind with
    | z => exact Or.inl (by simpa [c,selectedRawSyndrome,hk] using bad)
    | x => exact Or.inr (by simpa [c,selectedRawSyndrome,hk] using bad)
  have noWind : ∀ C ∈ allParts meet c.support, componentZeroWinding C := by
    intro C hC
    by_contra wind
    exact good_c (Or.inl ⟨C,hC,wind⟩)
  have sector :
      decodedSectorClass hL a.kind c hc + sectorClass (faceChain hL f) +
        decodedSectorClass hL a.kind (selectedRawSyndrome a.kind t) ht₀ = 0 := by
    rw [decodedSectorClass_congr hL a.kind ht₀ ht act]
    exact full_sector_correction_safe_of_incident_area hL (r1bSectorFaceOrder hL a.kind)
      c f hc ht noWind (area a.kind c f hc good_c)
  have repr (y : Syndrome (L := L)) :
      (correctionRepresentative hL (canonicalR1BFullData hL) y).val =
        (decodedSectorClass hL .z y.val.1 y.property.1,
          decodedSectorClass hL .x y.val.2 y.property.2) := rfl
  apply Subtype.ext
  change (correctionRepresentative hL (canonicalR1BFullData hL) s).val + labelClass hL a -
    (correctionRepresentative hL (canonicalR1BFullData hL) t).val = (0 : PauliClass L)
  rw [sub_eq_add_neg,ZModModule.neg_eq_self,repr s,repr t,selectedPhysicalFace_labelClass]
  cases hk : a.kind with
  | z =>
    have inactive : s.val.2 = t.val.2 := by simp [t,updateSyndrome,singleFaceSyndromeDelta,hk]
    apply Prod.ext
    · change decodedSectorClass hL .z s.val.1 s.property.1 + sectorClass (faceChain hL f) +
        decodedSectorClass hL .z t.val.1 t.property.1 = 0
      simpa [c,selectedRawSyndrome,hk] using sector
    · change decodedSectorClass hL .x s.val.2 s.property.2 + 0 +
        decodedSectorClass hL .x t.val.2 t.property.2 = 0
      rw [add_zero,decodedSectorClass_congr hL .x s.property.2 t.property.2 inactive]
      exact ZModModule.add_self _
  | x =>
    have inactive : s.val.1 = t.val.1 := by simp [t,updateSyndrome,singleFaceSyndromeDelta,hk]
    apply Prod.ext
    · change decodedSectorClass hL .z s.val.1 s.property.1 + 0 +
        decodedSectorClass hL .z t.val.1 t.property.1 = 0
      rw [add_zero,decodedSectorClass_congr hL .z s.property.1 t.property.1 inactive]
      exact ZModModule.add_self _
    · change decodedSectorClass hL .x s.val.2 s.property.2 + sectorClass (faceChain hL f) +
        decodedSectorClass hL .x t.val.2 t.property.2 = 0
      simpa [c,selectedRawSyndrome,hk] using sector

theorem native_explicit_low_temperature_tail_of_incident_area (hL : 5 ≤ L)
    (wX wZ : Edge (Fin L) → ℝ) {w : ℝ} (hw : Real.log 7 < w)
    (hX : ∀ e, w ≤ wX e) (hZ : ∀ e, w ≤ wZ e)
    (rates : SingleFaceKMSRates (L := L))
    (HLS : NativeOperator L) (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : nativeSyndromeProjector hL zeroSyndrome * V = V)
    (area : NativeLowTemperatureIncidentArea hL) (t : ℝ) (ht : 0 ≤ t) :
    let R := canonicalR1BFullData hL
    diamondNorm ((nativePrescribedRecovery hL R V hV hCode).val.comp
        (encodedEvolution hL wX wZ rates.rate HLS R V t) - LinearMap.id) ≤
      min 2 (explicitLowTemperatureConstant w * rates.gamma0 * t * (L : ℝ)^28 *
        Real.exp (-2*(w - Real.log 7)*(L : ℝ))) :=
  native_explicit_low_temperature_tail_of_paper_safety hL wX wZ hw hX hZ rates HLS ha hs
    V hV hCode (native_low_temperature_safe_of_incident_area hL area) t ht

end
end PaperA.LowTemperature
-/
-- P1 END PaperA.NativeLowTemperatureSafetyReduction

-- P1 SOURCE PaperA.NativeLowTemperatureSheetPrefixes block
/-
module

public import PaperA.NativeLowTemperatureFiberPaths
public import PaperA.BoxHomotopy

/-! Row-major prefixes of a physical coordinate sheet. One completed
strip and one partial row have at most 2L+2 boundary edges. -/

@[expose] public section
namespace PaperA.LowTemperature
noncomputable section

open scoped BigOperators Classical Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid Tile

variable {L : ℕ} [NeZero L]

def sheetFaceWord (z : Word L 2) (n : ℕ) : Word L 4 :=
  (edge ((n/L : ℕ) : Fin L), edge ((n%L : ℕ) : Fin L), z)

def sheetPrefix (z : Word L 2) (n : ℕ) : Chain (Word L 4) :=
  sweep (0 : Fin L) (n/L) (sweep 0 L (atom z)) +
    cons (edge ((n/L : ℕ) : Fin L)) (sweep 0 (n%L) (atom z))

private theorem sweep_split {n : ℕ} (o : Fin L) (a b : ℕ) (c : Chain (Word L n)) :
    sweep o (a+b) c = sweep o a c + sweep (o+(a : Fin L)) b c := by
  simp only [sweep,LinearMap.sum_apply]
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.cast_add,add_assoc]

@[simp] theorem sheetPrefix_zero (z : Word L 2) : sheetPrefix z 0 = 0 := by
  simp [sheetPrefix,sweep]

theorem sheetPrefix_succ (z : Word L 2) (n : ℕ) :
    sheetPrefix z (n+1) = sheetPrefix z n + atom (sheetFaceWord z n) := by
  have hp : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  let q := n/L
  let r := n%L
  have b : r < L := Nat.mod_lt n hp
  have decomp : n+1 = L*q+(r+1) := by
    have eq := Nat.div_add_mod n L
    dsimp [q,r]
    omega
  have div : (n+1)/L = q + (r+1)/L := by
    conv_lhs => rw [decomp]
    exact Nat.mul_add_div hp q (r+1)
  have rem : (n+1)%L = (r+1)%L := by
    conv_lhs => rw [decomp]
    exact Nat.mul_add_mod L q (r+1)
  unfold sheetPrefix sheetFaceWord
  change _ = sweep (0 : Fin L) q (sweep 0 L (atom z)) +
    cons (edge (q : Fin L)) (sweep 0 r (atom z)) +
    atom (edge (q : Fin L),edge (r : Fin L),z)
  rw [div,rem]
  have next : (sweep (0 : Fin L) (r+1) (atom z)) =
      sweep 0 r (atom z) + atom (edge (r : Fin L),z) := by
    rw [sweep_succ,zero_add,cons_atom (n := 2)]
  have split : (sweep (0 : Fin L) (q+1) (sweep 0 L (atom z))) =
      sweep 0 q (sweep 0 L (atom z)) + cons (edge (q : Fin L)) (sweep 0 L (atom z)) := by
    rw [sweep_succ,zero_add]
  by_cases noWrap : r+1 < L
  · rw [Nat.div_eq_of_lt noWrap,Nat.mod_eq_of_lt noWrap,add_zero,next,map_add,cons_atom (n := 3)]
    ac_rfl
  · have wraps : r+1 = L := by omega
    rw [wraps,Nat.div_self hp,Nat.mod_self,split,show sweep (0 : Fin L) 0 (atom z) = 0 by simp [sweep],
      map_zero,add_zero]
    rw [wraps] at next
    rw [next]
    simp only [map_add,cons_atom (n := 3),add_assoc]

theorem sheetPrefix_eq_sum (z : Word L 2) (n : ℕ) :
    sheetPrefix z n = ∑ i ∈ Finset.range n, atom (sheetFaceWord z i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sheetPrefix_succ,Finset.sum_range_succ,ih]

theorem sheetPrefix_full (z : Word L 2) :
    sheetPrefix z (L^2) = sweep (0 : Fin L) L (sweep 0 L (atom z)) := by
  have hp : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hdiv : L^2/L = L := by
    rw [pow_two]
    exact Nat.mul_div_cancel_left _ hp
  have hmod : L^2%L = 0 := by simp [pow_two]
  simp [sheetPrefix,hdiv,hmod,sweep]

private theorem prefix_support_add_le {A : Type*} (c e : Chain A) :
    (c+e).support.card ≤ c.support.card + e.support.card :=
  (Finset.card_le_card Finsupp.support_add).trans (Finset.card_union_le _ _)

omit [NeZero L] in
private theorem prefix_cons_card_le {n : ℕ} (a : Tile L) (c : Chain (Word L n)) :
    (cons a c).support.card ≤ c.support.card :=
  (Finset.card_le_card Finsupp.mapDomain_support).trans Finset.card_image_le

private theorem prefix_sweep_atom_card_le {n : ℕ} (o : Fin L) (j : ℕ) (z : Word L n) :
    (sweep o j (atom z)).support.card ≤ j := by
  induction j with
  | zero => simp [sweep]
  | succ j ih =>
    rw [sweep_succ,cons_atom]
    have unit : (atom (edge (o+(j : Fin L)),z) : Chain (Word L (n+1))).support.card ≤ 1 :=
      (Finset.card_le_card Finsupp.support_single_subset).trans_eq (Finset.card_singleton _)
    exact (prefix_support_add_le _ _).trans (Nat.add_le_add ih unit)

/-- The actual binary boundary has at most 2L+2 edges at every prefix,
including prefixes ending at a periodic seam. -/
theorem sheetPrefix_boundary_card (z : Word L 2) (hz : degree z = 0) (n : ℕ) :
    (d 4 (sheetPrefix z n)).support.card ≤ 2*L+2 := by
  let q := n/L
  let r := n%L
  let R := sweep (0 : Fin L) L (atom z)
  let P := sweep (0 : Fin L) r (atom z)
  have root : d 2 (atom z) = 0 := d_vertex_atom _ hz
  have rc : d 3 R = 0 := by
    have wraps : (L : Fin L) = 0 := by apply Fin.ext; simp
    dsimp [R]
    rw [d_sweep,root,map_zero,zero_add,wraps,add_zero,ZModModule.add_self]
  have pc : d 3 P = cons (vertex (0 : Fin L)) (atom z) +
      cons (vertex (r : Fin L)) (atom z) := by
    dsimp [P]
    rw [d_sweep,root,map_zero,zero_add,zero_add]
  let s₀ := cons (vertex (0 : Fin L)) R
  let s₁ := cons (vertex (q : Fin L)) (R + P)
  let s₂ := cons (vertex ((q : Fin L)+1)) P
  let e₀ := cons (edge (q : Fin L)) (cons (vertex (0 : Fin L)) (atom z))
  let e₁ := cons (edge (q : Fin L)) (cons (vertex (r : Fin L)) (atom z))
  have eq : d 4 (sheetPrefix z n) = s₀+s₁+s₂+e₀+e₁ := by
    change d 4 (sweep 0 q R + cons (edge (q : Fin L)) P) = _
    rw [map_add,d_sweep,d_edge,rc,pc,map_zero,zero_add,zero_add]
    simp only [map_add,s₀,s₁,s₂,e₀,e₁]
    ac_rfl
  have rL : r ≤ L := (Nat.mod_lt n (Nat.pos_of_ne_zero (NeZero.ne L))).le
  have complement : R+P = sweep (r : Fin L) (L-r) (atom z) := by
    dsimp [R,P]
    have split := sweep_split (0 : Fin L) r (L-r) (atom z)
    rw [Nat.add_sub_of_le rL,zero_add] at split
    rw [split,add_right_comm,ZModModule.add_self,zero_add]
  have h₀ : s₀.support.card ≤ L :=
    (prefix_cons_card_le _ _).trans (prefix_sweep_atom_card_le _ _ _)
  have h₁ : s₁.support.card ≤ L-r := by
    apply (prefix_cons_card_le _ _).trans
    rw [complement]
    exact prefix_sweep_atom_card_le _ _ _
  have h₂ : s₂.support.card ≤ r :=
    (prefix_cons_card_le _ _).trans (prefix_sweep_atom_card_le _ _ _)
  have edges (v : Fin L) : (cons (edge (q : Fin L)) (cons (vertex v) (atom z))).support.card ≤ 1 := by
    rw [cons_atom (n := 2),cons_atom (n := 3)]
    exact (Finset.card_le_card Finsupp.support_single_subset).trans_eq (Finset.card_singleton _)
  have sum₀ := prefix_support_add_le s₀ s₁
  have sum₁ := prefix_support_add_le (s₀+s₁) s₂
  have sum₂ := prefix_support_add_le (s₀+s₁+s₂) e₀
  have sum₃ := prefix_support_add_le (s₀+s₁+s₂+e₀) e₁
  have he₀ : e₀.support.card ≤ 1 := edges 0
  have he₁ : e₁.support.card ≤ 1 := edges (r : Fin L)
  rw [eq]
  omega

end
end PaperA.LowTemperature
-/
-- P1 END PaperA.NativeLowTemperatureSheetPrefixes

-- P1 SOURCE PaperA.NativeLowTemperatureTrailCount block
/-
module

public import PaperA.IsingTorusPaths

/-! Counting edge-trail supports, allowing repeated vertices. This is
the counting bound needed for Euler circuits of occupied components. -/

@[expose] public section
namespace PaperA.LowTemperature
noncomputable section

open scoped BigOperators Classical
open PaperA.FK PaperA.Ising

variable {V E : Type*} [Fintype V] [Fintype E]

def trailDestination (G : Graph V E) (v : V) (e : E) : V :=
  if G.src e = v then G.dst e else G.src e

/-- All edge supports of trails of a given length. Each step deletes
its chosen edge from the allowed set. -/
def trailSupports (G : Graph V E) (A : Finset E) (u : V) (n : ℕ) : Finset (Finset E) :=
  match n with
  | 0 => {∅}
  | n+1 => (A ∩ incidentEdges G u).biUnion fun e =>
      (trailSupports G (A.erase e) (trailDestination G u e) n).image (insert e)

private theorem card_trailSupports_succ_le (G : Graph V E) (A : Finset E) (u : V) (n : ℕ) :
    (trailSupports G A u (n+1)).card ≤
      ∑ e ∈ A ∩ incidentEdges G u, (trailSupports G (A.erase e) (trailDestination G u e) n).card := by
  rw [trailSupports]
  exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun e _ => Finset.card_image_le)

private theorem next_incident (G : Graph V E) (u : V) (e : E) :
    e ∈ incidentEdges G (trailDestination G u e) := by
  unfold trailDestination
  split <;> simp [incidentEdges]

theorem card_trailSupports_le_seven (G : Graph V E)
    (degree : ∀ u, (incidentEdges G u).card ≤ 8) (n : ℕ) (u : V)
    (previous : E) (incident : previous ∈ incidentEdges G u) (A : Finset E) (absent : previous ∉ A) :
    (trailSupports G A u n).card ≤ 7^n := by
  induction n generalizing u previous A with
  | zero => simp [trailSupports]
  | succ n ih =>
    have choices : (A ∩ incidentEdges G u).card ≤ 7 := by
      have sub : A ∩ incidentEdges G u ⊆ (incidentEdges G u).erase previous := by
        intro e he
        obtain ⟨heA,heu⟩ := Finset.mem_inter.mp he
        exact Finset.mem_erase.mpr ⟨fun h => absent (h ▸ heA),heu⟩
      have h := Finset.card_le_card sub
      rw [Finset.card_erase_of_mem incident] at h
      have hd := degree u
      omega
    refine (card_trailSupports_succ_le G A u n).trans ?_
    calc
      _ ≤ ∑ _e ∈ A ∩ incidentEdges G u, 7^n := by
        apply Finset.sum_le_sum
        intro e _
        exact ih _ e (next_incident G u e) _ (Finset.notMem_erase e A)
      _ = (A ∩ incidentEdges G u).card * 7^n := by simp
      _ ≤ 7*7^n := Nat.mul_le_mul_right _ choices
      _ = _ := by rw [pow_succ,Nat.mul_comm]

theorem card_trailSupports_le_eight_seven (G : Graph V E)
    (degree : ∀ u, (incidentEdges G u).card ≤ 8) (u : V) (A : Finset E) (n : ℕ) :
    (trailSupports G A u (n+1)).card ≤ 8*7^n := by
  refine (card_trailSupports_succ_le G A u n).trans ?_
  calc
    _ ≤ ∑ _e ∈ A ∩ incidentEdges G u, 7^n := by
      apply Finset.sum_le_sum
      intro e _
      exact card_trailSupports_le_seven G degree n _ e (next_incident G u e) _ (Finset.notMem_erase e A)
    _ = (A ∩ incidentEdges G u).card * 7^n := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ ((Finset.card_le_card Finset.inter_subset_right).trans (degree u))

theorem card_cycle_support_family_le (G : Graph V E)
    (degree : ∀ u, (incidentEdges G u).card ≤ 8) (n : ℕ) (C : Finset (Finset E))
    (trace : ∀ A ∈ C, ∃ u, A ∈ trailSupports G Finset.univ u (n+1)) :
    C.card ≤ Fintype.card V * (8*7^n) := by
  have sub : C ⊆ (Finset.univ : Finset V).biUnion (fun u => trailSupports G Finset.univ u (n+1)) := by
    intro A hA
    obtain ⟨u,hu⟩ := trace A hA
    exact Finset.mem_biUnion.mpr ⟨u,Finset.mem_univ _,hu⟩
  calc
    _ ≤ ((Finset.univ : Finset V).biUnion (fun u => trailSupports G Finset.univ u (n+1))).card :=
      Finset.card_le_card sub
    _ ≤ ∑ u : V, (trailSupports G Finset.univ u (n+1)).card := Finset.card_biUnion_le
    _ ≤ ∑ _u : V, 8*7^n := Finset.sum_le_sum fun u _ => card_trailSupports_le_eight_seven G degree u _ n
    _ = _ := by simp

section Torus
open PaperA.Cubical PaperA.FK.Torus

theorem card_native_cycle_support_family_le {L : ℕ} [NeZero L] (hL : 5 ≤ L)
    (n : ℕ) (C : Finset (Finset (Bond L)))
    (trace : ∀ A ∈ C, ∃ u, A ∈ trailSupports (graph L) Finset.univ u (n+1)) :
    C.card ≤ L^4 * (8*7^n) := by
  have count : Fintype.card (Vertex L) = L^4 := by simp [Vertex,Axis]
  rw [← count]
  exact card_cycle_support_family_le (graph L) (PaperA.Ising.Torus.torus_degree_le_eight hL) n C trace

end Torus


section OrderedUnions
variable {E : Type*} [Fintype E]

/-- At stage zero take one component. Each further stage chooses the
positive length of one new component before adding the remaining union. -/
def orderedComponentUnions (T : ℕ → Finset (Finset E)) : ℕ → ℕ → Finset (Finset E)
  | 0, k => T k
  | r+1, k => (Finset.range k).biUnion fun j =>
      ((T (j+1)) ×ˢ (orderedComponentUnions T r (k-(j+1)))).image fun p => p.1 ∪ p.2

theorem orderedComponentUnions_count (T : ℕ → Finset (Finset E)) {a : ℝ} (ha : 0 ≤ a)
    (hT : ∀ k, ((T k).card : ℝ) ≤ a * 7^k) (r k : ℕ) :
    ((orderedComponentUnions T r k).card : ℝ) ≤ a^(r+1) * (k : ℝ)^r * 7^k := by
  induction r generalizing k with
  | zero => simpa [orderedComponentUnions] using hT k
  | succ r ih =>
    let B (j : ℕ) := ((T (j+1)) ×ˢ (orderedComponentUnions T r (k-(j+1)))).image fun p => p.1 ∪ p.2
    have H (j : ℕ) (hj : j ∈ Finset.range k) :
        ((B j).card : ℝ) ≤ a^(r+2) * (k : ℝ)^r * 7^k := by
      have hk : j+1 ≤ k := by simpa only [Finset.mem_range,Nat.succ_le_iff] using hj
      let q := k-(j+1)
      have hq : (q : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k (j+1)
      have hcost : ((orderedComponentUnions T r q).card : ℝ) ≤ a^(r+1) * (k : ℝ)^r * 7^q :=
        (ih q).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq _) (by positivity)) (by positivity))
      have split : j+1+q = k := Nat.add_sub_of_le hk
      have card_prod : ((B j).card : ℝ) ≤
          ((T (j+1)).card : ℝ) * ((orderedComponentUnions T r q).card : ℝ) := by
        have hn : (B j).card ≤ (T (j+1)).card * (orderedComponentUnions T r q).card :=
          Finset.card_image_le.trans_eq (Finset.card_product _ _)
        exact_mod_cast hn
      calc
        _ ≤ _ := card_prod
        _ ≤ (a*7^(j+1)) * (a^(r+1)*(k : ℝ)^r*7^q) :=
          mul_le_mul (hT _) hcost (by positivity) (by positivity)
        _ = a^(r+2) * (k : ℝ)^r * 7^(j+1+q) := by rw [pow_add,pow_succ a (r+1)]; ring
        _ = _ := by rw [split]
    have hn : (orderedComponentUnions T (r+1) k).card ≤ ∑ j ∈ Finset.range k, (B j).card :=
      Finset.card_biUnion_le
    calc
      _ ≤ ∑ j ∈ Finset.range k, ((B j).card : ℝ) := by exact_mod_cast hn
      _ ≤ ∑ _j ∈ Finset.range k, a^(r+2) * (k : ℝ)^r * 7^k := Finset.sum_le_sum H
      _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,pow_succ (k : ℝ)]; ring

def componentUnionCandidates (T : ℕ → Finset (Finset E)) (k : ℕ) : Finset (Finset E) :=
  (Finset.range 5).biUnion fun r => orderedComponentUnions T r k

theorem at_most_five_component_union_count (T : ℕ → Finset (Finset E)) {a : ℝ} (ha : 1 ≤ a)
    (hT : ∀ k, ((T k).card : ℝ) ≤ a * 7^k) {k : ℕ} (hk : 1 ≤ k) :
    ((componentUnionCandidates T k).card : ℝ) ≤
      5 * a^5 * (k : ℝ)^4 * 7^k := by
  unfold componentUnionCandidates
  have ha0 : 0 ≤ a := zero_le_one.trans ha
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn : ((Finset.range 5).biUnion (fun r => orderedComponentUnions T r k)).card ≤
      ∑ r ∈ Finset.range 5, (orderedComponentUnions T r k).card := Finset.card_biUnion_le
  calc
    _ ≤ ∑ r ∈ Finset.range 5, ((orderedComponentUnions T r k).card : ℝ) := by exact_mod_cast hn
    _ ≤ ∑ _r ∈ Finset.range 5, a^5 * (k : ℝ)^4 * 7^k := by
      apply Finset.sum_le_sum
      intro r hr
      have h : r < 5 := Finset.mem_range.mp hr
      apply (orderedComponentUnions_count T ha0 hT r k).trans
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul (pow_le_pow_right₀ ha (by omega)) (pow_le_pow_right₀ hk1 (by omega))
        (by positivity) (by positivity)
    _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_ofNat]; ring

end OrderedUnions


section NativeWitnessCandidates
open PaperA.Cubical PaperA.FK.Torus

def nativeTrailCandidates (L : ℕ) [NeZero L] : ℕ → Finset (Finset (Bond L))
  | 0 => ∅
  | n+1 => (Finset.univ : Finset (Vertex L)).biUnion fun u =>
      trailSupports (graph L) Finset.univ u (n+1)

theorem nativeTrailCandidates_count {L : ℕ} [NeZero L] (hL : 5 ≤ L) (k : ℕ) :
    ((nativeTrailCandidates L k).card : ℝ) ≤ ((8 / 7 : ℝ) * (L : ℝ)^4) * 7^k := by
  cases k with
  | zero => simp [nativeTrailCandidates]
  | succ n =>
    have h := card_native_cycle_support_family_le hL n (nativeTrailCandidates L (n+1)) (by
      intro A hA
      rw [nativeTrailCandidates] at hA
      obtain ⟨u,_,hu⟩ := Finset.mem_biUnion.mp hA
      exact ⟨u,hu⟩)
    calc
      _ ≤ (L : ℝ)^4 * (8*7^n) := by exact_mod_cast h
      _ = _ := by rw [pow_succ (7 : ℝ)]; ring

set_option maxHeartbeats 300000 in
theorem native_four_dimensional_witness_candidate_count {L : ℕ} [NeZero L] (hL : 5 ≤ L)
    {k : ℕ} (hk : 1 ≤ k) :
    ((componentUnionCandidates (nativeTrailCandidates L) k).card : ℝ) ≤
      5 * ((8 / 7 : ℝ) * (L : ℝ)^4)^5 * (k : ℝ)^4 * 7^k := by
  have oneL : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  let a : ℝ := (8/7 : ℝ) * (L : ℝ)^4
  have hLpow : (1 : ℝ) ≤ (L : ℝ)^4 := one_le_pow₀ (n := 4) oneL
  have hA : (1 : ℝ) ≤ a := by
    calc
      1 ≤ (L : ℝ)^4 := hLpow
      _ = 1 * (L : ℝ)^4 := (one_mul _).symm
      _ ≤ a := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 8/7)
        (pow_nonneg (Nat.cast_nonneg L) 4)
  let T : ℕ → Finset (Finset (Bond L)) := nativeTrailCandidates L
  have hc : ∀ n : ℕ, ((T n).card : ℝ) ≤ a * 7^n :=
    fun n => nativeTrailCandidates_count (L := L) hL n
  have bound := @at_most_five_component_union_count (Bond L) (inferInstance : Fintype (Bond L)) T a hA hc k hk
  exact bound

end NativeWitnessCandidates


end
end PaperA.LowTemperature
-/
-- P1 END PaperA.NativeLowTemperatureTrailCount

-- P1 SOURCE PaperA.NativeProtectionLiftBox block
/-
module

public import PaperA.NativeProtectionLiftSpan
public import PaperA.R1BFullCorrection

/-! A connected even lifted support with fewer than L bonds lies in a
short cyclic box. The span estimate uses the actual integer lift. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.FK.Torus
open PaperA.Ising PaperA.ThermalFrameBridge

variable {L : ℕ} [NeZero L]

private theorem liftCoordinate_residue (sheets : Vertex L → Axis → ℤ) (v : Vertex L) (j : Axis) :
    (liftCoordinate sheets v j : ZMod L) = ZMod.finEquiv L (v j) := by
  have hL : ((L : ℤ) : ZMod L) = 0 := by rw [Int.cast_natCast,ZMod.natCast_self]
  rw [liftCoordinate,Int.cast_add,Int.cast_mul,hL,zero_mul,add_zero,Int.cast_natCast]
  have hv : (ZMod.finEquiv L (v j)).val = (v j).val := by
    cases L with
    | zero => exact Fin.elim0 (v j)
    | succ L => rfl
  rw [← hv,ZMod.natCast_zmod_val]

private theorem lift_coordinate_difference_fin_val (sheets : Vertex L → Axis → ℤ)
    (u v : Vertex L) (j : Axis)
    (h₀ : liftCoordinate sheets u j ≤ liftCoordinate sheets v j)
    (hL : (liftCoordinate sheets v j-liftCoordinate sheets u j).toNat < L) :
    (v j-u j).val = (liftCoordinate sheets v j-liftCoordinate sheets u j).toNat := by
  let d := liftCoordinate sheets v j-liftCoordinate sheets u j
  have he : (d : ZMod L) = ZMod.finEquiv L (v j-u j) := by
    rw [show d = _ from rfl, Int.cast_sub, map_sub, liftCoordinate_residue, liftCoordinate_residue]
  have hd : (d.toNat : ZMod L) = (d : ZMod L) := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr h₀)]
  have hf : ZMod.finEquiv L (v j-u j) = (d.toNat : ZMod L) := he.symm.trans hd.symm
  have hVal := congrArg ZMod.val hf
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt hL] at hVal
  cases L with
  | zero => exact Fin.elim0 (u j)
  | succ L => exact hVal

private theorem reverse_reach (A : Finset (Bond L)) {u v : Vertex L} (h : Reach (graph L) A u v) :
    Reach (graph L) A v u := by
  induction h with
  | refl => exact .refl
  | tail _ hv ih => exact (Relation.ReflTransGen.single (step_symm _ _ hv)).trans ih

/-- Each occupied bond belongs to the projection of one short box in
the original coordinate torus, with the original seam convention. -/
theorem shortBox_of_small_consistentLift (hL : 5 ≤ L) (A : Finset (Bond L))
    (hEven : even (graph L) (edgeBits A)) (hSize : A.card < L)
    (sheets : Vertex L → Axis → ℤ) (hLift : ConsistentBondLift A sheets)
    (root : Vertex L) (hRoot : ∀ e ∈ A, Reach (graph L) A root ((graph L).src e)) :
    ∃ B : ShortBox L, covers B (A.map ⟨Subtype.val,Subtype.val_injective⟩) := by
  let S : Set (Vertex L) := {v | Reach (graph L) A root v}
  have hS : S.Nonempty := ⟨root,Relation.ReflTransGen.refl⟩
  have hMin (j : Axis) : ∃ u ∈ S, ∀ v ∈ S,
      liftCoordinate sheets u j ≤ liftCoordinate sheets v j :=
    Set.exists_min_image S (fun u => liftCoordinate sheets u j) (Set.toFinite _) hS
  have hMax (j : Axis) : ∃ u ∈ S, ∀ v ∈ S,
      liftCoordinate sheets v j ≤ liftCoordinate sheets u j :=
    Set.exists_max_image S (fun u => liftCoordinate sheets u j) (Set.toFinite _) hS
  choose lo hlo hLow using hMin
  choose hi hhi hHigh using hMax
  let width (j : Axis) := (liftCoordinate sheets (hi j) j-liftCoordinate sheets (lo j) j).toNat
  have span (j : Axis) : (width j : ℤ) =
      liftCoordinate sheets (hi j) j-liftCoordinate sheets (lo j) j :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (hLow j (hi j) (hhi j)))
  have short (j : Axis) : 2*width j < L := by
    have hr : Reach (graph L) A (lo j) (hi j) := (reverse_reach A (hlo j)).trans (hhi j)
    have hh := lifted_coordinate_span_le_half_edges hL A hEven sheets hLift j hr (hLow j _ (hhi j))
    rw [← span j] at hh
    have hh' : 2*width j ≤ A.card := by exact_mod_cast hh
    exact hh'.trans_lt hSize
  let B : ShortBox L := ⟨fun j => lo j j,width,short⟩
  have inside (v : Vertex L) (hv : v ∈ S) (j : Axis) : B.inside j (v j) := by
    let d := (liftCoordinate sheets v j-liftCoordinate sheets (lo j) j).toNat
    have hd : d ≤ width j := Int.toNat_le_toNat (sub_le_sub_right (hHigh j v hv) _)
    have hdL : d < L := hd.trans_lt (by have := short j; omega)
    change (v j-lo j j).val ≤ width j
    rw [lift_coordinate_difference_fin_val sheets (lo j) v j (hLow j v hv) hdL]
    exact hd
  refine ⟨B,?_⟩
  intro f hf j
  obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp hf
  have hSrc := hRoot e he
  have hDst := hSrc.trans (.single ⟨e,he,.inl ⟨rfl,rfl⟩⟩ :
    Reach (graph L) A ((graph L).src e) ((graph L).dst e))
  exact ⟨inside ((graph L).src e) hSrc j,inside ((graph L).dst e) hDst j⟩

theorem r1b_small_lift_selects_local_minimum (hL : 5 ≤ L) (A : Finset (Bond L))
    (hEven : even (graph L) (edgeBits A)) (hSize : A.card < L)
    (sheets : Vertex L → Axis → ℤ) (hLift : ConsistentBondLift A sheets)
    (root : Vertex L) (hRoot : ∀ e ∈ A, Reach (graph L) A root ((graph L).src e))
    (ord : LinearOrder (Face (Fin L))) :
    letI := ord
    let C := A.map (⟨Subtype.val,Subtype.val_injective⟩ : Bond L ↪ Edge (Fin L))
    r1bSingletonFill ord C = localFill C := by
  dsimp only
  unfold r1bSingletonFill
  rw [ite_eq_left (shortBox_of_small_consistentLift hL A hEven hSize sheets hLift root hRoot)]

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.NativeProtectionLiftBox

-- P1 SOURCE PaperA.NativeProtectionLiftSpan block
/-
module

public import PaperA.IsingStaticLiftConsistency
public import PaperA.IsingStaticTorusWalkDistance
public import Mathlib.Data.Int.Interval

/-! A connected even component with a consistent lift crosses each
intermediate integer coordinate level at least twice. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped BigOperators Classical
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.FK.Torus.IsingGeometry
open PaperA.Ising PaperA.Ising.Torus

def occupiedCut (G : Graph V E) (A : Finset E) (P : V → Prop) : Finset E :=
  A.filter fun e => (P (G.src e) ∧ ¬ P (G.dst e)) ∨ (P (G.dst e) ∧ ¬ P (G.src e))

@[simp] theorem mem_occupiedCut (G : Graph V E) (A : Finset E) (P : V → Prop) (e : E) :
    e ∈ occupiedCut G A P ↔ e ∈ A ∧
      ((P (G.src e) ∧ ¬ P (G.dst e)) ∨ (P (G.dst e) ∧ ¬ P (G.src e))) :=
  Finset.mem_filter

theorem occupiedCut_card_mod₂_zero [Fintype V] [Fintype E] (G : Graph V E)
    (A : Finset E) (P : V → Prop) (hEven : even G (edgeBits A)) :
    ((occupiedCut G A P).card : Bit) = 0 := by
  let p (v : V) : Bit := if P v then 1 else 0
  let f (e : E) := edgeBits A e * (p (G.src e) + p (G.dst e))
  have hpoint (e : E) : f e = if e ∈ occupiedCut G A P then 1 else 0 := by
    by_cases hA : e ∈ A <;> by_cases hs : P (G.src e) <;> by_cases hd : P (G.dst e) <;>
      simp [f,p,occupiedCut,edgeBits,hA,hs,hd, show (1 : Bit)+1=0 by decide]
  have hsum : (∑ e, f e) = ∑ v, p v * (incident G).mulVecLin (edgeBits A) v := by
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    simp only [f,incident,add_mul,mul_add,Finset.sum_add_distrib,ite_mul,mul_ite,
      one_mul,zero_mul,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    ring
  have hzero : (incident G).mulVecLin (edgeBits A) = 0 := hEven
  calc
    _ = ∑ e, f e := by
      have hF : (Finset.univ.filter fun e => e ∈ occupiedCut G A P) = occupiedCut G A P := by
        ext e
        simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      simp only [hpoint,← Finset.sum_filter,hF,Finset.sum_const,nsmul_one]
    _ = _ := by rw [hsum,hzero]; simp

theorem occupiedCut_nonempty_of_reach (G : Graph V E) (A : Finset E) (P : V → Prop)
    {u v : V} (hR : Reach G A u v) (hu : P u) (hv : ¬ P v) :
    (occupiedCut G A P).Nonempty := by
  by_contra hn
  have stable {x y : V} (h : Step G A x y) : P x ↔ P y := by
    obtain ⟨e,he,hEnds⟩ := h
    have hc : e ∉ occupiedCut G A P := fun he => hn ⟨e,he⟩
    rw [occupiedCut,Finset.mem_filter] at hc
    rcases hEnds with ⟨hs,hd⟩ | ⟨hs,hd⟩
    · simp only [hs,hd,he,true_and] at hc
      tauto
    · simp only [hs,hd,he,true_and] at hc
      tauto
  have h (x y : V) (path : Reach G A x y) : P x ↔ P y := by
    induction path with
    | refl => rfl
    | tail _ h ih => exact ih.trans (stable h)
  exact hv ((h u v hR).mp hu)

variable {L : ℕ} [NeZero L]

private theorem level_of_lifted_cut (hL : 5 ≤ L) (A : Finset (Bond L))
    (sheets : Vertex L → Axis → ℤ) (hLift : ConsistentBondLift A sheets)
    (j : Axis) {t : ℤ} {e : Bond L}
    (he : e ∈ occupiedCut (graph L) A (fun v => liftCoordinate sheets v j ≤ t)) :
    t = liftCoordinate sheets (bondAnchor e).2 j := by
  obtain ⟨hA,hCross⟩ := (mem_occupiedCut _ _ _ _).mp he
  let d := (bondAnchor e).1
  let a := (bondAnchor e).2
  let b := forwardVertex d a
  have hStep := hLift e hA j
  change liftCoordinate sheets b j - liftCoordinate sheets a j = if j=d then 1 else 0 at hStep
  have hEnds : OrientedEnds (graph L) e a b := by
    have heq : bondOfAnchor hL d a = e := bondOfAnchor_bondAnchor hL e
    simpa only [heq] using anchoredBond_ends hL d a
  have hC : (liftCoordinate sheets a j ≤ t ∧ ¬liftCoordinate sheets b j ≤ t) ∨
      (liftCoordinate sheets b j ≤ t ∧ ¬liftCoordinate sheets a j ≤ t) := by
    rcases hEnds with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · simpa only [h1,h2] using hCross
    · rw [h1,h2] at hCross
      exact hCross.symm
  change t = liftCoordinate sheets a j
  split at hStep <;> rcases hC with hC | hC <;> omega

/-- The factor two uses evenness of the entire component, and the lift
ensures each occupied edge is counted at at most one coordinate level. -/
theorem lifted_coordinate_span_le_half_edges (hL : 5 ≤ L) (A : Finset (Bond L))
    (hEven : even (graph L) (edgeBits A)) (sheets : Vertex L → Axis → ℤ)
    (hLift : ConsistentBondLift A sheets) (j : Axis) {u v : Vertex L}
    (hR : Reach (graph L) A u v) (hUV : liftCoordinate sheets u j ≤ liftCoordinate sheets v j) :
    2*(liftCoordinate sheets v j-liftCoordinate sheets u j) ≤ (A.card : ℤ) := by
  let a := liftCoordinate sheets u j
  let b := liftCoordinate sheets v j
  let cuts (t : ℤ) := occupiedCut (graph L) A (fun v => liftCoordinate sheets v j ≤ t)
  let levels := Finset.Ico a b
  have each (t : ℤ) (ht : t ∈ levels) : 2 ≤ (cuts t).card := by
    obtain ⟨ha,hb⟩ := Finset.mem_Ico.mp ht
    have hne := occupiedCut_nonempty_of_reach (graph L) A (fun v => liftCoordinate sheets v j ≤ t)
      hR ha hb.not_ge
    have h0 := occupiedCut_card_mod₂_zero (graph L) A (fun v => liftCoordinate sheets v j ≤ t) hEven
    change ((cuts t).card : Bit) = 0 at h0
    by_contra! hLt
    have hpos : 0 < (cuts t).card := Finset.card_pos.mpr hne
    have heq : (cuts t).card = 1 := by omega
    rw [heq,Nat.cast_one] at h0
    exact one_ne_zero h0
  have disjoint : (levels : Set ℤ).PairwiseDisjoint cuts := by
    intro t ht k hk hne
    apply Finset.disjoint_left.mpr
    intro e ht' hk'
    exact hne ((level_of_lifted_cut hL A sheets hLift j ht').trans
      (level_of_lifted_cut hL A sheets hLift j hk').symm)
  have incl : levels.biUnion cuts ⊆ A := by
    intro e he
    obtain ⟨t,_,ht⟩ := Finset.mem_biUnion.mp he
    exact ((mem_occupiedCut _ _ _ _).mp ht).1
  have hsum : (∑ t ∈ levels, (cuts t).card) ≤ A.card := by
    rw [← Finset.card_biUnion disjoint]
    exact Finset.card_le_card incl
  have htwo : 2*(b-a).toNat ≤ A.card := by
    calc
      _ = ∑ _t ∈ levels, (2 : ℕ) := by simp [levels,Int.card_Ico,mul_comm]
      _ ≤ _ := (Finset.sum_le_sum each).trans hsum
  change 2*(b-a) ≤ (A.card : ℤ)
  have htwo' : 2*((b-a).toNat : ℤ) ≤ (A.card : ℤ) := by exact_mod_cast htwo
  rw [Int.toNat_of_nonneg (sub_nonneg.mpr hUV)] at htwo'
  exact htwo'

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.NativeProtectionLiftSpan

-- P1 SOURCE PaperA.NativeProtectionMismatch block
/-
module

public import PaperA.NativeProtectionMismatchGeometry
public import PaperA.NativeProtectionNativeResidual
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The two physical CSS sectors give the stretched-exponential mismatch
envelope once the decoder geometry places every mismatch in a large component. -/

@[expose] public section
namespace PaperA.CompletePauliLift
noncomputable section
open scoped BigOperators Classical Topology
open Filter PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.LogicalFiber
open PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.StaticWinding PaperA.Ising.Xi
open PaperA.Relay PaperA.Relay.Current PaperA.FiniteBadEvents

variable {L : ℕ} [NeZero L]

def NativeFillingMismatchSupport (hL : 5 ≤ L) (D : R1BData (L := L)) (K : SyndromeSection hL) : Prop :=
  ∀ s, sectionMismatch hL (correctionRepresentative hL D) K s →
    LargeOccupiedComponent (nativeSectorSupport .z s) ∨ LargeOccupiedComponent (nativeSectorSupport .x s)

private theorem syndromeEventMass_le_one (wX wZ : Edge (Fin L) → ℝ)
    (event : Syndrome (L := L) → Prop) : syndromeEventMass wX wZ event ≤ 1 := by
  refine (Finset.sum_le_sum (fun s _ => ?_)).trans_eq (syndromeGibbsLaw wX wZ).normalized
  split
  · rw [mul_one,syndromeGibbsLaw_weight]
  · rw [mul_zero]
    exact (syndromeGibbsLaw wX wZ).weight_nonneg s

private theorem syndromeEventMass_or_le (wX wZ : Edge (Fin L) → ℝ)
    (A B : Syndrome (L := L) → Prop) :
    syndromeEventMass wX wZ (fun s => A s ∨ B s) ≤
      syndromeEventMass wX wZ A + syndromeEventMass wX wZ B := by
  unfold syndromeEventMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro s _
  have hs := (syndromeGibbsLaw wX wZ).weight_nonneg s
  rw [syndromeGibbsLaw_weight] at hs
  by_cases ha : A s <;> by_cases hb : B s <;> simp [ha,hb] <;> linarith

def mismatchScale (L : ℕ) : ℝ := (L : ℝ)^(1/4 : ℝ)

def mismatchRadius (L : ℕ) : ℕ := ⌊mismatchScale L / 10⌋₊

def nativeMismatchEnvelope (C c : ℝ) (L : ℕ) : ℝ :=
  min 1 (C*(L : ℝ)^8*Real.exp (-(c*mismatchScale L)))

theorem mismatchScale_pow_four (L : ℕ) : mismatchScale L ^ (4 : ℕ) = (L : ℝ) := by
  unfold mismatchScale
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg L)]
  norm_num

theorem mismatchScale_tendsto : Tendsto mismatchScale atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/4)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))

theorem mismatchRadius_eventually :
    ∀ᶠ L : ℕ in atTop, 2*mismatchRadius L < L ∧ 4*(2*mismatchRadius L+1)^4 < L := by
  filter_upwards [mismatchScale_tendsto.eventually_ge_atTop (4 : ℝ),eventually_ge_atTop (1 : ℕ)]
    with L hL hpos
  let R := mismatchRadius L
  let q := mismatchScale L
  have hf : (R : ℝ) ≤ q/10 := Nat.floor_le (by linarith)
  have he : 2*(R : ℝ)+1 ≤ q/2 := by linarith
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast hpos
  have hvol : 4*(2*R+1)^4 < L := by
    have hvolR : 4*(2*(R : ℝ)+1)^4 < (L : ℝ) := by
      calc
        _ ≤ 4*(q/2)^4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 4) (by norm_num)
        _ = (L : ℝ) / 4 := by
          calc
            _ = q^4 / 4 := by ring
            _ = _ := by rw [mismatchScale_pow_four]
        _ < _ := by linarith
    exact_mod_cast hvolR
  have hpow : 2*R+1 ≤ (2*R+1)^4 := by
    simpa only [pow_one] using
      Nat.pow_le_pow_right (by omega : 0 < 2*R+1) (show 1 ≤ 4 by decide)
  exact ⟨by omega,hvol⟩

theorem nativeMismatchEnvelope_tendsto {C c : ℝ} (hc : 0 < c) :
    Tendsto (nativeMismatchEnvelope C c) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (32 : ℝ) c hc).comp mismatchScale_tendsto
  have he (L : ℕ) : mismatchScale L^(32 : ℝ) = (L : ℝ)^8 := by
    rw [show (32 : ℝ) = ((32 : ℕ) : ℝ) by norm_num,Real.rpow_natCast]
    calc
      _ = (mismatchScale L ^ (4 : ℕ)) ^ (8 : ℕ) := by ring
      _ = _ := by rw [mismatchScale_pow_four]
  have h' : Tendsto (fun L : ℕ => C*(L : ℝ)^8*Real.exp (-(c*mismatchScale L))) atTop (𝓝 0) := by
    have hh := h.const_mul C
    simpa only [Function.comp_apply,he,mul_assoc,neg_mul,mul_zero] using hh
  change Tendsto (fun L : ℕ => min 1 (C*(L : ℝ)^8*Real.exp (-(c*mismatchScale L)))) atTop (𝓝 0)
  simpa only [min_eq_right (by norm_num : (0 : ℝ) ≤ 1)] using
    (tendsto_const_nhds (x := (1 : ℝ))).min h'

theorem native_filling_mismatch_le_of_correlations (hL : 5 ≤ L) (w : ℝ) (hw : 0 ≤ w)
    (D : R1BData (L := L)) (K : SyndromeSection hL) (support : NativeFillingMismatchSupport hL D K)
    {C c : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c) {R : ℕ}
    (hR : 2*R < L) (hvol : 4*(2*R+1)^4 < L)
    (decay : ∀ u v : Vertex L, sourceCorrelation (graph L) (fun _ => Real.exp (-w)) u v ≤
      C*Real.exp (-c*(supDistance u v : ℝ))) :
    syndromeEventMass (fun _ => w) (fun _ => w) (sectionMismatch hL (correctionRepresentative hL D) K) ≤
      32*C*(L : ℝ)^8*Real.exp (-c*((R+1 : ℕ) : ℝ)) := by
  let Z (s : Syndrome (L := L)) := LargeOccupiedComponent (nativeSectorSupport .z s)
  let X (s : Syndrome (L := L)) := LargeOccupiedComponent (nativeSectorSupport .x s)
  have h1 := syndromeEventMass_mono (fun _ => w) (fun _ => w) support
  have h2 := syndromeEventMass_or_le (fun _ => w) (fun _ => w) Z X
  have h3 := physical_component_mass_le_of_correlations hL w hw hC hc hR hvol decay
  have hEq (kind : PauliKind) :
      syndromeEventMass (L := L) (fun _ => w) (fun _ => w)
        (fun s => LargeOccupiedComponent (nativeSectorSupport kind s)) =
      physicalGibbs (fun _ : Bond L => w) (fun s => LargeOccupiedComponent (edgeSupport s)) := by
    rw [syndromeEventMass_nativeSector_eq_zeroClass hL w,physicalGibbs_support_eq_zeroClass hL w]
  apply h1.trans (h2.trans _)
  rw [show syndromeEventMass (fun _ => w) (fun _ => w) Z = _ from hEq .z,
    show syndromeEventMass (fun _ => w) (fun _ => w) X = _ from hEq .x]
  exact (add_le_add h3 h3).trans_eq (by ring)

theorem native_filling_mismatch_eventually_of_free_limit {w : ℝ} (hw : 0 < w)
    (hDecay : FreeLimitSubcriticalDecay (Real.exp (-w))) :
    ∃ C > 0, ∃ c > 0, ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] (hL : 5 ≤ L) (D : R1BData (L := L))
      (K : SyndromeSection hL), NativeFillingMismatchSupport hL D K →
        syndromeEventMass (fun _ => w) (fun _ => w)
          (sectionMismatch hL (correctionRepresentative hL D) K) ≤ nativeMismatchEnvelope C c L := by
  obtain ⟨C,hC,c,hc,L₀,hDec⟩ := PaperA.Relay.Tube.deleted_torus_two_point_of_free_limit
    (Real.exp_pos _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le)) hDecay
  refine ⟨32*C, by positivity, c/10, by positivity, ?_⟩
  filter_upwards [mismatchRadius_eventually,eventually_ge_atTop L₀] with L hrad hL₀
  intro _ hL D K hSupport
  let R := mismatchRadius L
  have hCorr := hDec L hL₀ (fun _ => Real.exp (-w)) (fun _ => Real.exp_nonneg _) (fun _ => le_rfl)
  have h := native_filling_mismatch_le_of_correlations hL w hw.le D K hSupport hC.le hc.le hrad.1 hrad.2 hCorr
  refine le_min (syndromeEventMass_le_one _ _ _) (h.trans ?_)
  rw [Nat.cast_add,Nat.cast_one]
  have hFloor : mismatchScale L/10 ≤ (R : ℝ)+1 := (Nat.lt_floor_add_one _).le
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have hb := mul_le_mul_of_nonneg_left hFloor hc.le
  linarith only [hb]

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.NativeProtectionMismatch

-- P1 SOURCE PaperA.NativeProtectionReadout block
/-
module

public import PaperA.NativeProtectionNativeResidual

/-! The two operational readouts for the physical six-logical-qubit
source. Optimal recovery ranges over every terminal CPTP map. -/

@[expose] public section
namespace PaperA.CompletePauliLift
noncomputable section
open scoped Classical ENNReal Matrix
open Matrix PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.NativePauli
open PaperA.NativeCheckAlgebra PaperA.NativeDavies PaperA.Relay
open PaperA.AllDecoderConverse PaperA.DiamondNorm PaperA.Targets

variable {L : ℕ} [NeZero L]

structure NativeProtectionData (hL : 5 ≤ L) where
  correction : R1BData (L := L)
  basis : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ
  basis_isometry : basisᴴ * basis = 1
  basis_code : nativeSyndromeProjector hL zeroSyndrome * basis = basis
  lambShift : NativeOperator L
  lambShift_allowed : lambShift ∈ nativeStabilizerAlgebra hL
  lambShift_selfAdjoint : lambShiftᴴ = lambShift
  filling : SyndromeSection hL

abbrev NativeProtectionFamily :=
  ∀ (L : ℕ) [NeZero L] (hL : 5 ≤ L), NativeProtectionData hL

def nativeReferenceEncoded (hL : 5 ≤ L) (F : NativeProtectionData hL)
    (w : ℝ) {γ : ℝ} (hγ : 0 < γ) (t : ℝ) :
    Matrix (Fin 64) (Fin 64) ℂ →ₗ[ℂ] NativeOperator L :=
  encodedEvolution hL (fun _ => w) (fun _ => w) (referenceRelayRates γ hγ).rate
    F.lambShift F.correction F.basis t

def nativeReferenceRecovery (hL : 5 ≤ L) (F : NativeProtectionData hL) :
    Decoder (PhysicalConfig (L := L)) 64 :=
  nativePrescribedRecovery hL F.correction F.basis F.basis_isometry F.basis_code

def nativeReferenceError (hL : 5 ≤ L) (F : NativeProtectionData hL)
    (w : ℝ) {γ : ℝ} (hγ : 0 < γ) (X : Readout) (t : ℝ) : ℝ :=
  match X with
  | .prescribed => diamondNorm ((nativeReferenceRecovery hL F).val.comp
        (nativeReferenceEncoded hL F w hγ t) - LinearMap.id)
  | .optimal => optimalDecoderError 64 (nativeReferenceEncoded hL F w hγ t)

/-- Positivity of the actual diamond-norm errors makes the infimum
over all terminal recovery channels bounded below. -/
theorem native_reference_error_le_prescribed (hL : 5 ≤ L) (F : NativeProtectionData hL)
    (w : ℝ) {γ : ℝ} (hγ : 0 < γ) (X : Readout) (t : ℝ) :
    nativeReferenceError hL F w hγ X t ≤ nativeReferenceError hL F w hγ .prescribed t := by
  cases X
  · exact le_rfl
  · unfold nativeReferenceError optimalDecoderError
    apply ciInf_le _ (nativeReferenceRecovery hL F)
    refine ⟨0,?_⟩
    rintro _ ⟨D,rfl⟩
    exact protectionDiamond_nonneg _

def nativeReferenceLife (F : NativeProtectionFamily) (w : ℝ) {γ : ℝ}
    (hγ : 0 < γ) (ε : ℝ) (X : Readout) (L : ℕ) : ℝ≥0∞ :=
  if hL : 5 ≤ L then
    letI : NeZero L := ⟨by omega⟩
    lifetime (nativeReferenceError hL (F L hL) w hγ X) ε
  else 0

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.NativeProtectionReadout

-- P1 SOURCE PaperA.NativeProtectionSectorMass block
/-
module

public import PaperA.NativeProtectionActivity
public import PaperA.IsingSyndromeMass
public import PaperA.IsingStaticProtectionFromLocality

/-! The selected CSS sector of the physical Gibbs syndrome has exactly
the normalized zero-winding support law of Appendix T. -/

@[expose] public section
namespace PaperA.CompletePauliLift
noncomputable section
open scoped BigOperators Classical
open PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus PaperA.Ising.StaticWinding
open PaperA.Relay.Current

variable {L : ℕ} [NeZero L]

def physicalSectorSupportEquiv (hL : 5 ≤ L) :
    PhysicalSector L ≃ EvenHomologyClass (graph L) h 0 where
  toFun s := ⟨edgeSupport s.val,by
    change even (graph L) (edgeBits (edgeSupport s.val)) ∧ h (edgeBits (edgeSupport s.val)) = 0
    rw [edgeBits_edgeSupport]
    exact (physical_iff hL _).mp s.property⟩
  invFun A := ⟨edgeBits A.val, (physical_iff hL _).mpr A.property⟩
  left_inv s := Subtype.ext (edgeBits_edgeSupport s.val)
  right_inv A := Subtype.ext (edgeSupport_edgeBits A.val)

theorem physicalGibbs_support_eq_zeroClass (hL : 5 ≤ L) (w : ℝ) (P : Finset (Bond L) → Prop) :
    physicalGibbs (fun _ => w) (fun s => P (edgeSupport s)) = zeroClassSupportProbability L w P := by
  have hZ : physicalMass (L := L) (fun _ => w) (fun _ => True) =
      classPartition (graph L) (fun _ => w) h 0 := by
    unfold physicalMass classPartition
    apply Finset.sum_congr (by ext; simp)
    intro s _
    by_cases hs : physical s <;> simp [← physical_iff hL,hs]
  rw [physicalGibbs_eq_sectorLaw, ← Equiv.sum_comp (physicalSectorSupportEquiv hL).symm,
    zeroClassSupportProbability, Finset.sum_div]
  apply Finset.sum_congr (by ext; simp)
  intro A _
  change (if P (edgeSupport (edgeBits A.val)) then
    FK.gibbsWeight (fun _ => w) (edgeBits A.val) / physicalMass (fun _ => w) (fun _ => True) else 0) =
    (if P A.val then Real.exp (-w)^A.val.card else 0) / classPartition (graph L) (fun _ => w) h 0
  have hW : FK.gibbsWeight (fun _ => w) (edgeBits A.val) = Real.exp (-w)^A.val.card := by
    rw [gibbsWeight_const_pow]
    change Real.exp (-w)^(edgeSupport (edgeBits A.val)).card = _
    rw [edgeSupport_edgeBits]
  rw [hW,edgeSupport_edgeBits,hZ]
  split <;> simp_all

def nativeSectorSupport (kind : PauliKind) (s : Syndrome (L := L)) : Finset (Bond L) :=
  let p := (physicalSectorsEquiv (L := L)).symm s
  match kind with
  | .z => edgeSupport p.1.val
  | .x => edgeSupport p.2.val

theorem syndromeEventMass_nativeSector_eq_zeroClass (hL : 5 ≤ L) (w : ℝ)
    (kind : PauliKind) (P : Finset (Bond L) → Prop) :
    syndromeEventMass (L := L) (fun _ => w) (fun _ => w) (fun s => P (nativeSectorSupport kind s)) =
      zeroClassSupportProbability L w P := by
  let μ : PhysicalSector L → ℝ := PaperA.Ising.Torus.sectorLaw (fun _ => w)
  let e := physicalSectorsEquiv (L := L)
  have hμ : ∑ p, μ p = 1 := sectorLaw_sum _
  have law (a b : PhysicalSector L) : syndromeGibbsWeight (fun _ => w) (fun _ => w) (e (a,b)) =
      μ a * μ b := syndromeLaw_eq_twoSector (fun _ => w) (fun _ => w) a b
  have hG : (∑ p : PhysicalSector L, μ p * (if P (edgeSupport p.val) then 1 else 0)) =
      zeroClassSupportProbability L w P := by
    rw [← physicalGibbs_support_eq_zeroClass hL w P,physicalGibbs_eq_sectorLaw]
    apply Finset.sum_congr rfl
    intro p _
    change _ = if P (edgeSupport p.val) then μ p else 0
    split <;> simp_all
  unfold syndromeEventMass
  rw [← Equiv.sum_comp e,Fintype.sum_prod_type]
  cases kind with
  | z =>
    have hZ (a b : PhysicalSector L) :
        nativeSectorSupport .z (e (a,b)) = edgeSupport a.val := by
      unfold nativeSectorSupport e
      rw [Equiv.symm_apply_apply]
    simp_rw [law,hZ,mul_right_comm (μ _) (μ _) _,← Finset.mul_sum,hμ,mul_one]
    exact hG
  | x =>
    have hX (a b : PhysicalSector L) :
        nativeSectorSupport .x (e (a,b)) = edgeSupport b.val := by
      unfold nativeSectorSupport e
      rw [Equiv.symm_apply_apply]
    simp_rw [law,hX,mul_assoc,← Finset.mul_sum,← Finset.sum_mul,hμ,one_mul]
    exact hG

theorem selected_nonliftable_mass_eq_nativeResidual (hL : 5 ≤ L) (w : ℝ) (a : SingleFaceLabel L) :
    syndromeEventMass (L := L) (fun _ => w) (fun _ => w)
      (fun s => NonliftableSupport (nativeSectorSupport a.kind s)) = nativeProtectionResidual w L := by
  rw [syndromeEventMass_nativeSector_eq_zeroClass hL w]
  unfold nativeProtectionResidual
  rw [dif_pos (show 0 < L by omega)]

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.NativeProtectionSectorMass

-- P1 SOURCE PaperA.RelayCylinderSweepPlan block
/-
module

public import PaperA.RelayLayerBatches
public import PaperA.RelayLongitudinalSections

/-! Assemble a full-period scan of a closed exchange chain from its
transverse connectors, and track all intra-layer prefixes. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical BigOperators Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid Tile

variable {L : ℕ} [NeZero L]

structure CylinderSweepInput (o p : Fin L) (j k : ℕ) (hj : j < L) (hk : k < L)
    (tail : Fin 1 → Arc L) (E : Chain (Grid.Word L 4)) (S : Fin L → Chain (Grid.Word L 3)) (H : ℕ) : Prop where
  closed : d 4 E = 0
  incoming : ∀ x, d 3 (S x) = outgoingSection E (x-1)
  sections_local : ∀ x, transverseSection E x ∈ localChains (leadingArc o j hj (leadingArc p k hk tail)) 1
  connectors_local : ∀ x, S x ∈ localChains (leadingArc o j hj (leadingArc p k hk tail)) 1
  sections_small : ∀ x, (transverseSection E x).support.card ≤ H
  connectors_small : ∀ x, (S x).support.card ≤ H

def cylinderLayerBatches (o p : Fin L) (j k : ℕ) (E : Chain (Grid.Word L 4))
    (S : Fin L → Chain (Grid.Word L 3)) (x : Fin L) : List (Chain (Grid.Word L 4)) :=
  layerBatches x o p j k (transverseSection E x + S x) (S (x+1))

def completedCylinder (o₀ o p : Fin L) (j k : ℕ) (E : Chain (Grid.Word L 4))
    (S : Fin L → Chain (Grid.Word L 3)) (t : ℕ) : Chain (Grid.Word L 4) :=
  ∑ r ∈ Finset.range t, (cylinderLayerBatches o p j k E S (o₀+(r : Fin L))).sum

theorem list_sum_card_le (xs : List ℕ) (H : ℕ) (bound : ∀ x ∈ xs, x ≤ H) :
    xs.sum ≤ xs.length * H := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h := ih (fun y hy => bound y (List.mem_cons_of_mem _ hy))
    simpa only [List.sum_cons,List.length_cons,Nat.add_mul,one_mul,Nat.add_comm] using
      Nat.add_le_add (bound x List.mem_cons_self) h

variable {o p : Fin L} {j k : ℕ} {hj : j < L} {hk : k < L} {tail : Fin 1 → Arc L}
  {E : Chain (Grid.Word L 4)} {S : Fin L → Chain (Grid.Word L 3)} {H : ℕ}

theorem CylinderSweepInput.transport (input : CylinderSweepInput o p j k hj hk tail E S H)
    (x : Fin L) : d 3 (transverseSection E x + S x) = outgoingSection E x :=
  closed_exchange_matching_equation E input.closed x (S x) (input.incoming x)

theorem CylinderSweepInput.layer_local_and_size (input : CylinderSweepInput o p j k hj hk tail E S H)
    (x : Fin L) :
    let bs := cylinderLayerBatches o p j k E S x
    (∀ F ∈ bs, ∀ w ∈ F.support, degree w = 2 ∧
      insideWord (leadingArc o j hj (leadingArc p k hk tail)) w.2) ∧
      (bs.map (fun F => F.support.card)).sum ≤ (j+k+1)*(5*H) := by
  intro bs
  let P := transverseSection E x + S x
  have localP : P ∈ localChains (leadingArc o j hj (leadingArc p k hk tail)) 1 :=
    Submodule.add_mem _ (input.sections_local x) (input.connectors_local x)
  have out := input.transport x
  have incoming : d 3 (S (x+1)) = outgoingSection E x := by rw [input.incoming,add_sub_cancel_right]
  obtain ⟨len,properties⟩ := layerBatches_size x o p j k hj hk tail P (S (x+1)) _
    localP (input.connectors_local _) out incoming
  refine ⟨fun F hF => (properties F hF).1,?_⟩
  have countP := (chainSupport_card_add_le (transverseSection E x) (S x)).trans
    (Nat.add_le_add (input.sections_small x) (input.connectors_small x))
  change P.support.card ≤ H + H at countP
  have countR := chainSupport_card_add_le P (S (x+1))
  have countNext := input.connectors_small (x+1)
  have each : ∀ q ∈ bs.map (fun F => F.support.card), q ≤ 5*H := by
    intro q hq
    obtain ⟨F,mem,rfl⟩ := List.mem_map.mp hq
    have cap := (properties F mem).2
    omega
  have cap := list_sum_card_le (bs.map (fun F => F.support.card)) (5*H) each
  rw [List.length_map, show bs.length = j+k+1 from len] at cap
  exact cap

theorem CylinderSweepInput.completed_boundary (input : CylinderSweepInput o p j k hj hk tail E S H)
    (o₀ : Fin L) (t : ℕ) :
    d 4 (completedCylinder o₀ o p j k E S t) =
      (∑ r ∈ Finset.range t, relaySweepEdge (n := 3) o₀
        (fun a => transverseSection E (o₀+(a : Fin L))) (fun a => outgoingSection E (o₀+(a : Fin L))) r) +
        cons (vertex o₀) (S o₀) + cons (vertex (o₀+(t : Fin L))) (S (o₀+(t : Fin L))) := by
  let matchAt := fun a : ℕ => S (o₀+(a : Fin L))
  let tr := fun a : ℕ => transverseSection E (o₀+(a : Fin L))
  let out := fun a : ℕ => outgoingSection E (o₀+(a : Fin L))
  let clean (a : ℕ) := layerCleanupChain (o₀+(a : Fin L)) o p j k (tr a + matchAt a) (matchAt (a+1))
  have next (a : ℕ) : o₀ + ((a + 1 : ℕ) : Fin L) = o₀ + (a : Fin L) + 1 := by rw [Nat.cast_succ,add_assoc]
  have layerEq (a : ℕ) :
      (cylinderLayerBatches o p j k E S (o₀+(a : Fin L))).sum = relaySweepFace o₀ matchAt tr clean a := by
    unfold cylinderLayerBatches relaySweepFace clean
    rw [layerBatches_sum]
    dsimp only [matchAt,tr]
    rw [next]
  have fills (r : ℕ) (_hr : r < t) :
      d 4 (clean r) = cons (vertex (o₀+((r+1 : ℕ) : Fin L))) ((tr r + matchAt r) + matchAt (r+1)) := by
    let x := o₀+(r : Fin L)
    have eq : d 3 (S (x+1)) = outgoingSection E x := by rw [input.incoming,add_sub_cancel_right]
    dsimp only [clean,tr,matchAt]
    rw [next]
    exact layerCleanupChain_boundary x o p j k hj hk tail _ _ _
      (Submodule.add_mem _ (input.sections_local x) (input.connectors_local x))
      (input.connectors_local (x+1)) (input.transport x) eq
  unfold completedCylinder
  simp_rw [layerEq]
  have h := relay_sweep_boundary_after_layers o₀ matchAt tr out clean t
    (fun r _ => input.transport (o₀+(r : Fin L))) fills
  simpa only [matchAt,tr,out,Nat.cast_zero,add_zero] using h

theorem CylinderSweepInput.period_boundary (input : CylinderSweepInput o p j k hj hk tail E S H)
    (o₀ : Fin L) : d 4 (completedCylinder o₀ o p j k E S L) = E := by
  rw [input.completed_boundary, longitudinal_layer_reconstruct]
  have zero : (L : Fin L) = 0 := Fin.ext (by simp)
  rw [zero,add_zero,carried_matching_cancels]

set_option maxHeartbeats 1500000 in
theorem CylinderSweepInput.layer_prefix_outside (input : CylinderSweepInput o p j k hj hk tail E S H)
    (o₀ : Fin L) (r : ℕ) :
    let x := o₀+(r : Fin L)
    let bs := cylinderLayerBatches o p j k E S x
    ∀ i (hi : i < bs.length) F, F.support ⊆ bs[i].support →
      ((d 4 (completedCylinder o₀ o p j k E S r + (bs.take i).sum + F)).support \ E.support).card ≤ 20 * H := by
  intro x bs i hi F sub
  let tr := fun a : ℕ => transverseSection E (o₀+(a : Fin L))
  let out := fun a : ℕ => outgoingSection E (o₀+(a : Fin L))
  let past := ∑ a ∈ Finset.range r, relaySweepEdge (n := 3) o₀ tr out a
  let T := transverseSection E x
  let P := T + S x
  have earlier : past.support ⊆ E.support := completed_layers_sub_exchange E o₀ r
  have through : (past + outgoingLayerEdges x T (outgoingSection E x)).support ⊆ E.support := by
    have h := completed_layers_sub_exchange E o₀ (r+1)
    rw [Finset.sum_range_succ] at h
    exact h
  have outgoing := input.transport x
  have incoming : d 3 (S (x+1)) = outgoingSection E x := by rw [input.incoming, add_sub_cancel_right]
  have loc : P ∈ localChains (leadingArc o j hj (leadingArc p k hk tail)) 1 :=
    Submodule.add_mem _ (input.sections_local x) (input.connectors_local x)
  have cap := layerBatches_prefix_outside o₀ x o p j k hj hk tail past (S o₀) (S x) (S (x+1)) T
    (outgoingSection E x) E.support loc (input.connectors_local _) outgoing incoming earlier through i hi F sub
  have h₀ := input.connectors_small o₀
  have h₁ := input.connectors_small x
  have h₂ := input.connectors_small (x+1)
  have hT := input.sections_small x
  have pCount : P.support.card ≤ T.support.card + (S x).support.card := chainSupport_card_add_le _ _
  have rCount := chainSupport_card_add_le P (S (x+1))
  change T.support.card ≤ H at hT
  change (T + S x).support.card ≤ T.support.card + (S x).support.card at pCount
  change (T + S x + S (x+1)).support.card ≤ (T + S x).support.card + (S (x+1)).support.card at rCount
  rw [map_add,map_add,input.completed_boundary,add_assoc _ (d 4 _) (d 4 _),← map_add]
  exact cap.trans (by omega)

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayCylinderSweepPlan

-- P1 SOURCE PaperA.RelayLayerMatching block
/-
module

public import PaperA.RelayPrismBoundary
public import Mathlib.Data.List.Lex
public import Mathlib.Data.List.Permutation
public import Mathlib.Order.Prod.Lex.Basic

/-! Canonical minimum-cost endpoint matching in a lifted layer, and the
one-cross-pair competitor that controls its cost. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical

variable {V : Type*}

def adjacentPairs : List V → List (V × V)
  | a :: b :: rest => (a,b) :: adjacentPairs rest
  | _ => []

def pairCost (dist : V → V → ℕ) (vertices : List V) : ℕ :=
  ((adjacentPairs vertices).map fun p => dist p.1 p.2).sum

theorem adjacentPairs_cover (vertices : List V) (parity : Even vertices.length) :
    (adjacentPairs vertices).flatMap (fun p => [p.1,p.2]) = vertices := by
  induction vertices using adjacentPairs.induct with
  | case1 a b rest ih =>
    have evenRest : Even rest.length := by
      rw [Nat.even_iff] at parity ⊢
      simp only [List.length_cons] at parity
      omega
    simp only [adjacentPairs,List.flatMap_cons,ih evenRest,List.cons_append,List.nil_append]
  | case2 vertices unusable =>
    cases vertices with
    | nil => rfl
    | cons a rest =>
      cases rest with
      | nil => simp at parity
      | cons b rest => exact (unusable a b rest rfl).elim

private theorem pairCost_append (dist : V → V → ℕ) (A B : List V) (evenA : Even A.length) :
    pairCost dist (A ++ B) = pairCost dist A + pairCost dist B := by
  induction A using adjacentPairs.induct with
  | case1 a b rest ih =>
    have evenRest : Even rest.length := by
      rw [Nat.even_iff] at evenA ⊢
      simp only [List.length_cons] at evenA
      omega
    simp only [List.cons_append,pairCost,adjacentPairs,List.map_cons,List.sum_cons]
    rw [show ((adjacentPairs (rest ++ B)).map fun p => dist p.1 p.2).sum =
        ((adjacentPairs rest).map fun p => dist p.1 p.2).sum + pairCost dist B from ih evenRest]
    simp [pairCost,Nat.add_assoc]
  | case2 A unusable =>
    cases A with
    | nil => simp [pairCost,adjacentPairs]
    | cons a rest =>
      cases rest with
      | nil => simp at evenA
      | cons b rest => exact (unusable a b rest rfl).elim

private theorem pairCost_le_of_diam (dist : V → V → ℕ) (A : List V) (D : ℕ)
    (diam : ∀ a ∈ A, ∀ b ∈ A, dist a b ≤ D) :
    pairCost dist A ≤ (A.length / 2) * D := by
  induction A using adjacentPairs.induct with
  | case1 a b rest ih =>
    have cost := diam a List.mem_cons_self b (List.mem_cons_of_mem _ List.mem_cons_self)
    have old := ih (fun u hu v hv => diam u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu))
      v (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv)))
    have q : (a :: b :: rest).length / 2 = rest.length / 2 + 1 := by simp; omega
    rw [q,Nat.add_mul,one_mul]
    change dist a b + pairCost dist rest ≤ _
    omega
  | case2 A unusable =>
    cases A with
    | nil => simp [pairCost,adjacentPairs]
    | cons a rest =>
      cases rest with
      | nil => simp [pairCost,adjacentPairs]
      | cons b rest => exact (unusable a b rest rfl).elim

section Canonical
variable [LinearOrder V]

def layerMatchingKeys (S : Finset V) (dist : V → V → ℕ) : Finset (Lex (ℕ × List V)) :=
  S.toList.permutations.toFinset.image fun xs => toLex (pairCost dist xs,xs)

theorem layerMatchingKeys_nonempty (S : Finset V) (dist : V → V → ℕ) :
    (layerMatchingKeys S dist).Nonempty :=
  ⟨toLex (pairCost dist S.toList,S.toList),Finset.mem_image_of_mem _
    (List.mem_toFinset.mpr (List.mem_permutations.mpr (List.Perm.refl _)))⟩

def canonicalLayerMatching (S : Finset V) (dist : V → V → ℕ) : List V :=
  (ofLex ((layerMatchingKeys S dist).min' (layerMatchingKeys_nonempty S dist))).2

theorem canonicalLayerMatching_spec (S : Finset V) (dist : V → V → ℕ) :
    List.Perm (canonicalLayerMatching S dist) S.toList ∧
      ∀ xs : List V, List.Perm xs S.toList → pairCost dist (canonicalLayerMatching S dist) ≤ pairCost dist xs ∧
        (pairCost dist (canonicalLayerMatching S dist) = pairCost dist xs → canonicalLayerMatching S dist ≤ xs) := by
  let F := layerMatchingKeys S dist
  let k := F.min' (layerMatchingKeys_nonempty S dist)
  obtain ⟨ys,hy,key⟩ := Finset.mem_image.mp (Finset.min'_mem F (layerMatchingKeys_nonempty S dist))
  have chosen : canonicalLayerMatching S dist = ys :=
    (congrArg (fun (t : Lex (ℕ × List V)) => (ofLex t).2) key).symm
  rw [chosen]
  refine ⟨List.mem_permutations.mp (List.mem_toFinset.mp hy),?_⟩
  intro xs hxs
  have allowed : toLex (pairCost dist xs,xs) ∈ F :=
    Finset.mem_image_of_mem _ (List.mem_toFinset.mpr (List.mem_permutations.mpr hxs))
  have less : toLex (pairCost dist ys,ys) ≤ toLex (pairCost dist xs,xs) := key ▸ F.min'_le _ allowed
  exact Prod.Lex.toLex_le_toLex'.mp less

theorem canonicalLayerMatching_cost_of_two_odd_sets (A B : Finset V) (dist : V → V → ℕ)
    (apart : Disjoint A B) (oddA : Odd A.card) (oddB : Odd B.card)
    {a b : V} (ha : a ∈ A) (hb : b ∈ B) {D₁ D₂ : ℕ}
    (diamA : ∀ u ∈ A, ∀ v ∈ A, dist u v ≤ D₁)
    (diamB : ∀ u ∈ B, ∀ v ∈ B, dist u v ≤ D₂) :
    pairCost dist (canonicalLayerMatching (A ∪ B) dist) ≤
      dist a b + ((A.card - 1) / 2) * D₁ + ((B.card - 1) / 2) * D₂ := by
  let A' := (A.erase a).toList
  let B' := (B.erase b).toList
  let competitor := a :: b :: A' ++ B'
  have leftMem : ∀ v ∈ A', v ∈ A := fun _ h => (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
  have rightMem : ∀ v ∈ B', v ∈ B := fun _ h => (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
  have noneA : a ∉ A' := by simp [A']
  have noneB : b ∉ B' := by simp [B']
  have distinct : a ≠ b := fun h => Finset.disjoint_left.mp apart ha (h ▸ hb)
  have tail : (A' ++ B').Nodup := List.nodup_append'.mpr
    ⟨Finset.nodup_toList _,Finset.nodup_toList _,
      fun z hz₁ hz₂ => Finset.disjoint_left.mp apart (leftMem z hz₁) (rightMem z hz₂)⟩
  have allDistinct : competitor.Nodup := by
    change (a :: b :: (A' ++ B')).Nodup
    refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨?_,tail⟩⟩
    · have nb : a ∉ B' := fun h => Finset.disjoint_left.mp apart ha (rightMem a h)
      simp [List.mem_append,distinct,noneA,nb]
    · have na : b ∉ A' := fun h => Finset.disjoint_left.mp apart (leftMem b h) hb
      simp [List.mem_append,na,noneB]
  have listed : competitor.toFinset = A ∪ B := by
    change (a :: b :: A' ++ B').toFinset = _
    simp only [List.toFinset_cons,List.toFinset_append,A',B',Finset.toList_toFinset]
    ext v
    by_cases pa : v = a <;> by_cases pb : v = b <;> simp_all
  have perm : List.Perm competitor (A ∪ B).toList :=
    List.perm_of_nodup_nodup_toFinset_eq allDistinct (Finset.nodup_toList _) (by simpa using listed)
  have alen : A'.length = A.card - 1 := by simp [A',Finset.card_erase_of_mem ha]
  have blen : B'.length = B.card - 1 := by simp [B',Finset.card_erase_of_mem hb]
  have evenA : Even A'.length := by
    rw [alen,Nat.even_iff]
    rw [Nat.odd_iff] at oddA
    omega
  have x := pairCost_le_of_diam dist A' D₁ (fun a ha b hb => diamA a (leftMem a ha) b (leftMem b hb))
  have y := pairCost_le_of_diam dist B' D₂ (fun a ha b hb => diamB a (rightMem a ha) b (rightMem b hb))
  refine ((canonicalLayerMatching_spec (A ∪ B) dist).2 competitor perm).1.trans ?_
  change dist a b + pairCost dist (A' ++ B') ≤ _
  rw [pairCost_append _ _ _ evenA]
  rw [alen] at x
  rw [blen] at y
  omega

end Canonical
end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayLayerMatching

-- P1 SOURCE PaperA.RelayStageSweep block
/-
module

public import PaperA.RelayLayerRecurrence

/-! Telescope the native prism and cleanup chains for one complete
longitudinal turn of a relay stage. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical BigOperators Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid Tile

variable {L n : ℕ} [NeZero L]

def relaySweepFace (o : Fin L) (matching transverse : ℕ → Chain (Word L n))
    (cleanup : ℕ → Chain (Word L (n + 1))) (j : ℕ) : Chain (Word L (n + 1)) :=
  cons (edge (o + (j : Fin L))) (transverse j + matching j) + cleanup j

def relaySweepEdge (o : Fin L) (transverse outgoing : ℕ → Chain (Word L n))
    (j : ℕ) : Chain (Word L (n + 1)) :=
  outgoingLayerEdges (o + (j : Fin L)) (transverse j) (outgoing j)

theorem relay_sweep_boundary_after_layers (o : Fin L) (matching transverse outgoing : ℕ → Chain (Word L n))
    (cleanup : ℕ → Chain (Word L (n + 1))) (t : ℕ)
    (ends : ∀ j < t, d n (transverse j + matching j) = outgoing j)
    (fills : ∀ j < t, d (n + 1) (cleanup j) =
      cons (vertex (o + ((j + 1 : ℕ) : Fin L))) ((transverse j + matching j) + matching (j + 1))) :
    d (n + 1) (∑ j ∈ Finset.range t, relaySweepFace o matching transverse cleanup j) =
      (∑ j ∈ Finset.range t, relaySweepEdge o transverse outgoing j) +
        cons (vertex o) (matching 0) + cons (vertex (o + (t : Fin L))) (matching t) := by
  induction t with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty,map_zero,Nat.cast_zero,add_zero,zero_add]
    exact (ZModModule.add_self (cons (n := n) (vertex o) (matching 0))).symm
  | succ t ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,map_add,
      ih (fun j hj => ends j (by omega)) (fun j hj => fills j (by omega))]
    have x : o + ((t + 1 : ℕ) : Fin L) = (o + (t : Fin L)) + 1 := by rw [Nat.cast_succ,add_assoc]
    have step := relay_layer_after_cleanup o (o + (t : Fin L))
      (∑ j ∈ Finset.range t, relaySweepEdge o transverse outgoing j)
      (cleanup t) (matching 0) (matching t) (matching (t + 1)) (transverse t) (outgoing t)
      (ends t (by omega)) (by rw [← x]; exact fills t (by omega))
    rw [x]
    exact step

theorem relay_sweep_boundary_one_period (o : Fin L) (matching transverse outgoing : ℕ → Chain (Word L n))
    (cleanup : ℕ → Chain (Word L (n + 1)))
    (periodic : matching L = matching 0)
    (ends : ∀ j < L, d n (transverse j + matching j) = outgoing j)
    (fills : ∀ j < L, d (n + 1) (cleanup j) =
      cons (vertex (o + ((j + 1 : ℕ) : Fin L))) ((transverse j + matching j) + matching (j + 1))) :
    d (n + 1) (∑ j ∈ Finset.range L, relaySweepFace o matching transverse cleanup j) =
      ∑ j ∈ Finset.range L, relaySweepEdge o transverse outgoing j := by
  rw [relay_sweep_boundary_after_layers o matching transverse outgoing cleanup L ends fills,periodic]
  have zero : (L : Fin L) = 0 := by
    apply Fin.ext
    simp
  rw [zero,add_zero,carried_matching_cancels]

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayStageSweep

-- P1 SOURCE PaperA.RelayWindingCutCharges block
/-
module

public import PaperA.RelayFluxTranslation
public import PaperA.RelayStageTypes

/-! Each separate winding part contributes an odd endpoint set to every
longitudinal cut, on both adjacent transverse layers. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical BigOperators symmDiff
open PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus PaperA.Cubical
open PaperA.FK.Torus.IsingGeometry
open PaperA.Relay.Tube PaperA.Relay.Exchange PaperA.Relay.Marked

variable {L : ℕ} [NeZero L]

def cutEndpoint (i : Axis) (upper : Bool) (e : Bond L) : Vertex L :=
  if upper then forwardVertex i (bondAnchor e).2 else (bondAnchor e).2

def cutEndpointSet (i : Axis) (k : Fin L) (upper : Bool) (A : Finset (Bond L)) : Finset (Vertex L) :=
  (A.filter (crossesLayer i k)).image (cutEndpoint i upper)

theorem cutEndpoint_eq_of_same_axis (hL : 5 ≤ L) (i : Axis) {e f : Bond L}
    (ei : (bondAnchor e).1 = i) (fi : (bondAnchor f).1 = i) (upper : Bool)
    (endpoints : cutEndpoint i upper e = cutEndpoint i upper f) : e = f := by
  have val : (bondAnchor e).2 = (bondAnchor f).2 := by
    cases upper
    · exact endpoints
    · funext j
      have he := congrFun endpoints j
      by_cases ji : j = i
      · subst j
        simpa [cutEndpoint,forwardVertex] using he
      · simpa [cutEndpoint,forwardVertex,Function.update_of_ne ji] using he
  have b : bondAnchor e = bondAnchor f := Prod.ext (ei.trans fi.symm) val
  exact (bondAnchorEquiv hL).injective b

theorem cutEndpointSet_card (hL : 5 ≤ L) (i : Axis) (k : Fin L) (upper : Bool) (A : Finset (Bond L)) :
    (cutEndpointSet i k upper A).card = (A.filter (crossesLayer i k)).card := by
  apply Finset.card_image_of_injOn
  intro e he f hf eq
  exact cutEndpoint_eq_of_same_axis hL i (Finset.mem_filter.mp he).2.1 (Finset.mem_filter.mp hf).2.1 upper eq

theorem cutEndpointSet_disjoint (hL : 5 ≤ L) (i : Axis) (k : Fin L) (upper : Bool)
    {A B : Finset (Bond L)} (apart : Disjoint A B) :
    Disjoint (cutEndpointSet i k upper A) (cutEndpointSet i k upper B) := by
  apply Finset.disjoint_left.mpr
  intro v hvA hvB
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hvA
  obtain ⟨f,hf,eq⟩ := Finset.mem_image.mp hvB
  obtain ⟨ha,hei⟩ := Finset.mem_filter.mp he
  obtain ⟨hb,hfi⟩ := Finset.mem_filter.mp hf
  have ef := cutEndpoint_eq_of_same_axis hL i hei.1 hfi.1 upper eq.symm
  exact Finset.disjoint_left.mp apart ha (ef ▸ hb)

theorem cutEndpointSet_odd_of_winding (hL : 5 ≤ L) (i : Axis) (k : Fin L) (upper : Bool)
    (A : Finset (Bond L)) (even : (incident (graph L)).mulVecLin (edgeBits A) = 0)
    (winds : h (edgeBits A) i = 1) : Odd (cutEndpointSet i k upper A).card := by
  have flux := (layerFlux_constant hL i A even k (-1)).trans ((winding_eq_layerFlux hL i A).symm.trans winds)
  have count : ((A.filter (crossesLayer i k)).card : Bit) = 1 := by
    rw [← flux]
    simp [layerFlux]
  rw [cutEndpointSet_card hL, Nat.odd_iff]
  have val := congrArg ZMod.val count
  simpa only [ZMod.val_natCast, ZMod.val_one] using val

theorem cutEndpointSet_in_region (hL : 5 ≤ L) (i : Axis) (k : Fin L) (upper : Bool)
    {A : Finset (Bond L)} {U : Set (Vertex L)} (inside : ∀ e ∈ A, Inside (graph L) U e) :
    ∀ v ∈ cutEndpointSet i k upper A, v ∈ U := by
  intro v hv
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨mem,cut⟩ := Finset.mem_filter.mp he
  have ends := graph_endpoints_bondOfAnchor hL i (bondAnchor e).2
  have fromAnchor : bondOfAnchor hL i (bondAnchor e).2 = e := by
    have eq : (i,(bondAnchor e).2) = bondAnchor e := Prod.ext cut.1.symm rfl
    change (bondAnchorEquiv hL).symm (i,(bondAnchor e).2) = e
    rw [eq]
    exact (bondAnchorEquiv hL).symm_apply_apply e
  rw [fromAnchor,← forwardVertex_eq] at ends
  obtain ⟨src,dst⟩ := inside e mem
  rcases ordered_or_swapped_of_pair_eq ends with ⟨hs,hd⟩ | ⟨hs,hd⟩ <;>
    cases upper <;> simp only [cutEndpoint,Bool.false_eq_true,ite_false,ite_true] <;> first
      | exact hs ▸ src
      | exact hd ▸ dst

theorem selected_closed_for_cut {P : Finset (Bond L) × Finset (Bond L)}
    (U : Set (Vertex L)) (b₁ : (incident (graph L)).mulVecLin (edgeBits P.1) = 0)
    (b₂ : (incident (graph L)).mulVecLin (edgeBits P.2) = 0) :
    (incident (graph L)).mulVecLin (edgeBits (selected (graph L) P U)) = 0 := by
  apply boundary_of_closed_subset (touching_subset _ _ _) (fun _ he _ hf adj => touching_closed he hf adj)
  rw [@edgeBits_xor _ (Classical.decEq _),map_add,b₁,b₂,add_zero]

theorem tube_exchange_cut_endpoints (hL : 5 ≤ L) (i : Axis) (k : Fin L) (upper : Bool)
    {P : Finset (Bond L) × Finset (Bond L)} {U W otherU otherW : Set (Vertex L)}
    {τ : ℕ} {wind : Bits (Fin 4)} (exchange : TubeExchange P U W otherU otherW τ wind)
    (nonzero : wind i = 1) (phys₁ : physical (edgeBits P.1)) (phys₂ : physical (edgeBits P.2)) :
    let A := cutEndpointSet i k upper (selected (graph L) P U)
    let B := cutEndpointSet i k upper (selected (graph L) P W)
    Disjoint A B ∧ Odd A.card ∧ Odd B.card ∧
      (∀ a ∈ A, a ∈ neighbourhood U (τ + 3)) ∧ (∀ b ∈ B, b ∈ neighbourhood W (τ + 3)) := by
  intro A B
  have b₁ := ((physical_iff hL _).mp phys₁).1
  have b₂ := ((physical_iff hL _).mp phys₂).1
  exact ⟨cutEndpointSet_disjoint hL i k upper exchange.partsDisjoint,
    cutEndpointSet_odd_of_winding hL i k upper _ (selected_closed_for_cut U b₁ b₂)
      ((congrFun exchange.leftWinding i).trans nonzero),
    cutEndpointSet_odd_of_winding hL i k upper _ (selected_closed_for_cut W b₁ b₂)
      ((congrFun exchange.rightWinding i).trans nonzero),
    cutEndpointSet_in_region hL i k upper exchange.leftInside,
    cutEndpointSet_in_region hL i k upper exchange.rightInside⟩

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayWindingCutCharges
