module

public import PaperA.RelayLaneFourPointBound
public import PaperA.RelayPaperColdEstimates

/-!
# K.6 · Weight of the good schedule

Paper label: relay:lem:good.

Checked Lean declarations:
- `PaperA.Relay.Tube.lane_good_probability_from_four_point`
- `PaperA.Relay.Tube.relay_good_schedule_weight_of_strict_cold_coupling`

The following Lean source blocks belong to this result. The build restores each
block to its original module so that shared imports and private declarations
retain their original scope.
-/

-- P1 SOURCE PaperA.BernoulliHaloConditioning block
/-
module

public import PaperA.FiniteBernoulliFields
public import Mathlib.Data.Finset.Sum

/-! The retained sprinkling and its exterior have a product law. In
particular conditioning on any exposed exterior leaves the whole local
sprinkling unchanged. -/

@[expose] public section
namespace PaperA.FK

noncomputable section
open scoped BigOperators Classical
open PaperA.FiniteBadEvents

variable {E : Type*} [Fintype E]

/-- Restriction to one part of a partition of the edge labels. -/
def restrictTo (p : E → Prop) (ω : Finset E) : Finset {e // p e} :=
  restrictEdges ⟨Subtype.val, Subtype.val_injective⟩ ω

omit [Fintype E] in
@[simp] theorem mem_restrictTo (p : E → Prop) (ω : Finset E) (e : {e // p e}) :
    e ∈ restrictTo p ω ↔ e.val ∈ ω := mem_restrictEdges _ _ _

private def splitHalo (p : E → Prop) : Finset E ≃ Finset {e // p e} × Finset {e // ¬ p e} :=
  (Equiv.finsetCongr (Equiv.sumCompl p).symm).trans Finset.sumEquiv.toEquiv

omit [Fintype E] in
private theorem splitHalo_apply (p : E → Prop) (ω : Finset E) :
    splitHalo p ω = (restrictTo p ω, restrictTo (fun e => ¬ p e) ω) := by
  apply Prod.ext
  · ext e
    change e ∈ (ω.map (Equiv.sumCompl p).symm.toEmbedding).toLeft ↔ e ∈ restrictTo p ω
    rw [Finset.mem_toLeft, Finset.mem_map_equiv, mem_restrictTo]
    rfl
  · ext e
    change e ∈ (ω.map (Equiv.sumCompl p).symm.toEmbedding).toRight ↔ e ∈ restrictTo (fun e => ¬ p e) ω
    rw [Finset.mem_toRight, Finset.mem_map_equiv, mem_restrictTo]
    rfl

/-- Inside and outside events factor even when each predicate uses all
of its edges. This includes an exact outside configuration. -/
theorem bernoulli_halo_exterior_factor (p : E → Prop) (σ : ℝ)
    (A : Finset {e // p e} → Prop) (C : Finset {e // ¬ p e} → Prop) :
    eventMass (bernoulliMass σ) (fun ω => A (restrictTo p ω) ∧ C (restrictTo (fun e => ¬ p e) ω)) =
      eventMass (bernoulliMass σ) A * eventMass (bernoulliMass σ) C := by
  let e := splitHalo p
  have hmass (ω : Finset E) : bernoulliMass σ ω =
      bernoulliMass σ (restrictTo p ω) * bernoulliMass σ (restrictTo (fun a => ¬ p a) ω) := by
    unfold bernoulliMass selected
    rw [← Fintype.prod_subtype_mul_prod_subtype p]
    simp only [mem_restrictTo]
  have hinside (u : Finset {e // p e} × Finset {e // ¬ p e}) : restrictTo p (e.symm u) = u.1 :=
    (congrArg Prod.fst (splitHalo_apply p (e.symm u))).symm.trans
      (congrArg Prod.fst (e.apply_symm_apply u))
  have houtside (u : Finset {e // p e} × Finset {e // ¬ p e}) : restrictTo (fun a => ¬ p a) (e.symm u) = u.2 :=
    (congrArg Prod.snd (splitHalo_apply p (e.symm u))).symm.trans
      (congrArg Prod.snd (e.apply_symm_apply u))
  unfold eventMass
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_mul]
  simp_rw [hmass (e.symm (_, _)), hinside, houtside]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : A a
  · simp only [ha, true_and, ite_true, Finset.mul_sum, mul_ite, mul_zero]
  · simp [ha]

end
end PaperA.FK
-/
-- P1 END PaperA.BernoulliHaloConditioning

-- P1 SOURCE PaperA.IsingStaticBoundaryResponse block
/-
module

public import PaperA.IsingStaticBondCoupling
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Linear response of the finite Ising magnetization in an exterior
field. Concavity along the field is the explicit GHS input. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.Ising

variable {V E : Type*} [Fintype V] [Fintype E]

def fieldSpinScore (b : V → ℝ) (s : Bits V) : ℝ :=
  ∑ z, b z * spinSign (s z)

def fieldIsingWeight (G : Graph V E) (K : E → ℝ) (b : V → ℝ) (t : ℝ) (s : Bits V) : ℝ :=
  isingWeight G K s * Real.exp (t*fieldSpinScore b s)

def fieldIsingPartition (G : Graph V E) (K : E → ℝ) (b : V → ℝ) (t : ℝ) : ℝ :=
  ∑ s : Bits V, fieldIsingWeight G K b t s

def fieldIsingMagnetization (G : Graph V E) (K : E → ℝ) (b : V → ℝ) (u : V) (t : ℝ) : ℝ :=
  (∑ s : Bits V, spinSign (s u) * fieldIsingWeight G K b t s) / fieldIsingPartition G K b t

theorem fieldIsingPartition_pos (G : Graph V E) (K : E → ℝ) (b : V → ℝ) (t : ℝ) :
    0 < fieldIsingPartition G K b t := by
  have hw (s : Bits V) : 0 < fieldIsingWeight G K b t s := by
    unfold fieldIsingWeight isingWeight
    positivity
  apply Finset.sum_pos' (fun s _ => (hw s).le)
  exact ⟨0,Finset.mem_univ _,hw 0⟩

private theorem hasDerivAt_fieldIsingWeight (G : Graph V E) (K : E → ℝ) (b : V → ℝ)
    (s : Bits V) (t : ℝ) :
    HasDerivAt (fun t => fieldIsingWeight G K b t s)
      (fieldIsingWeight G K b t s * fieldSpinScore b s) t := by
  unfold fieldIsingWeight
  simpa only [id_eq,one_mul,mul_assoc] using
    (((hasDerivAt_id t).mul_const (fieldSpinScore b s)).exp).const_mul (isingWeight G K s)

private theorem ising_weighted_spin_sum_zero (G : Graph V E) (K : E → ℝ) (u : V) :
    (∑ s : Bits V, spinSign (s u)*isingWeight G K s) = 0 := by
  have h := isingSpinMean_zero G K u
  unfold isingSpinMass at h
  simp_rw [← mul_div_assoc] at h
  rw [← Finset.sum_div] at h
  have hz : (∑ s : Bits V, isingWeight G K s) ≠ 0 := by
    have hpos := fieldIsingPartition_pos G K (fun _ => 0) 0
    simpa [fieldIsingPartition,fieldIsingWeight] using hpos.ne'
  simpa only [zero_mul] using (div_eq_iff hz).mp h

theorem fieldIsingMagnetization_zero (G : Graph V E) (K : E → ℝ) (b : V → ℝ) (u : V) :
    fieldIsingMagnetization G K b u 0 = 0 := by
  simp only [fieldIsingMagnetization,fieldIsingWeight,zero_mul,Real.exp_zero,mul_one,
    ising_weighted_spin_sum_zero,zero_div]

private theorem field_response_numerator (G : Graph V E) (K : E → ℝ) (b : V → ℝ) (u : V) :
    (∑ s : Bits V, spinSign (s u)*isingWeight G K s*fieldSpinScore b s) =
      ∑ z : V, b z * ∑ s : Bits V, spinSign (s u+s z)*isingWeight G K s := by
  unfold fieldSpinScore
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro s _
  rw [spinSign_add]
  ring

theorem hasDerivAt_fieldIsingMagnetization_zero (G : Graph V E) (K : E → ℝ)
    (b : V → ℝ) (u : V) :
    HasDerivAt (fieldIsingMagnetization G K b u)
      (∑ z, b z*isingCorrelation G K u z) 0 := by
  let N (t : ℝ) := ∑ s : Bits V, spinSign (s u)*fieldIsingWeight G K b t s
  let D := fieldIsingPartition G K b
  let dN := ∑ s : Bits V, spinSign (s u)*(fieldIsingWeight G K b 0 s * fieldSpinScore b s)
  let dD := ∑ s : Bits V, fieldIsingWeight G K b 0 s * fieldSpinScore b s
  have hN : HasDerivAt N dN 0 :=
    HasDerivAt.fun_sum fun s _ => (hasDerivAt_fieldIsingWeight G K b s 0).const_mul _
  have hD : HasDerivAt D dD 0 :=
    HasDerivAt.fun_sum fun s _ => hasDerivAt_fieldIsingWeight G K b s 0
  have hNz : N 0 = 0 := by simp [N,fieldIsingWeight,ising_weighted_spin_sum_zero]
  have hDz : 0 < D 0 := fieldIsingPartition_pos G K b 0
  have hResponse : dN / D 0 = ∑ z, b z*isingCorrelation G K u z := by
    simp only [dN,D,fieldIsingPartition,fieldIsingWeight,zero_mul,Real.exp_zero,mul_one,← mul_assoc]
    rw [field_response_numerator,Finset.sum_div]
    simp only [isingCorrelation,mul_div_assoc]
  have hQuot : (dN*D 0-N 0*dD)/(D 0)^2 = dN / D 0 := by
    rw [hNz,zero_mul,sub_zero]
    field_simp
  have h := hN.div hD hDz.ne'
  rw [hQuot,hResponse] at h
  exact h

theorem fieldIsingMagnetization_one_le_response (G : Graph V E) (K : E → ℝ)
    (b : V → ℝ) (u : V)
    (hConcave : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fieldIsingMagnetization G K b u)) :
    fieldIsingMagnetization G K b u 1 ≤ ∑ z, b z*isingCorrelation G K u z := by
  have h := hConcave.slope_le_of_hasDerivAt (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by norm_num)
    (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by norm_num) (by norm_num)
    (hasDerivAt_fieldIsingMagnetization_zero G K b u)
  simpa [slope_def_field,fieldIsingMagnetization_zero] using h

theorem fieldIsingMagnetization_boundary_bound (G : Graph V E) (K : E → ℝ)
    (b : V → ℝ) (u : V) (B : Finset V) {H g : ℝ} (hg : 0 ≤ g)
    (hConcave : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fieldIsingMagnetization G K b u))
    (hSupport : ∀ z ∉ B, b z = 0)
    (hField : ∀ z ∈ B, 0 ≤ b z ∧ b z ≤ H)
    (hPair : ∀ z ∈ B, isingCorrelation G K u z ≤ g) :
    fieldIsingMagnetization G K b u 1 ≤ (B.card : ℝ)*H*g := by
  apply (fieldIsingMagnetization_one_le_response G K b u hConcave).trans
  rw [← Finset.sum_subset (Finset.subset_univ B)
    (fun z _ hz => show b z*isingCorrelation G K u z = 0 by rw [hSupport z hz,zero_mul])]
  calc
    _ ≤ ∑ _z ∈ B, H*g := by
      apply Finset.sum_le_sum
      intro z hz
      exact (mul_le_mul_of_nonneg_left (hPair z hz) (hField z hz).1).trans
        (mul_le_mul_of_nonneg_right (hField z hz).2 hg)
    _ = _ := by simp [Finset.sum_const,nsmul_eq_mul,mul_assoc]

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticBoundaryResponse

-- P1 SOURCE PaperA.IsingStaticCollisionPathMass block
/-
module

public import PaperA.IsingStaticMatchedCurrents
public import PaperA.RelayCavitySwitchBound

/-! On a fixed collision observation, recolour the first unit of each
positive edge of the collision path. The resulting bound is the free
two-point correlation times the two sourceless partition functions. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators ENNReal NNReal
open PaperA.FK PaperA.Relay.Current

variable {V W E : Type*} [Fintype V] [Fintype W] [Fintype E]

def firstCopies (q : E → ℕ) (P : Finset E) (hpos : ∀ e ∈ P, 0 < q e) : Finset (Copies q) :=
  P.attach.map ⟨fun e => ⟨e.val, ⟨0,hpos e.val e.property⟩⟩,
    fun _ _ h => Subtype.ext (congrArg Sigma.fst h)⟩

omit [Fintype E] in theorem mem_firstCopies (q : E → ℕ) (P : Finset E) (hpos : ∀ e ∈ P, 0 < q e) (i : Copies q) :
    i ∈ firstCopies q P hpos ↔ i.1 ∈ P ∧ i.2.val = 0 := by
  rcases i with ⟨e,i⟩
  constructor
  · intro hm
    obtain ⟨a, _, he⟩ := Finset.mem_map.mp hm
    have h : (⟨a.val, ⟨0,hpos a.val a.property⟩⟩ : Copies q) = ⟨e,i⟩ := he
    cases h
    exact ⟨a.property,rfl⟩
  · rintro ⟨he,hz⟩
    refine Finset.mem_map.mpr ⟨⟨e,he⟩, Finset.mem_attach _ _, ?_⟩
    have hi : (⟨0,hpos e he⟩ : Fin (q e)) = i := Fin.ext hz.symm
    exact congrArg (Sigma.mk e) hi

theorem counts_firstCopies (q : E → ℕ) (P : Finset E) (hpos : ∀ e ∈ P, 0 < q e) (e : E) :
    counts (firstCopies q P hpos) e = if e ∈ P then 1 else 0 := by
  by_cases he : e ∈ P
  · have hs : slice (firstCopies q P hpos) e = {⟨0,hpos e he⟩} := by
      ext i
      simp [mem_slice, mem_firstCopies, he, Fin.ext_iff]
    rw [counts, hs, Finset.card_singleton, ite_eq_left he]
  · have hs : slice (firstCopies q P hpos) e = ∅ := by
      ext i
      simp [mem_slice, mem_firstCopies, he]
    rw [counts, hs, Finset.card_empty, ite_eq_right he]

theorem firstCopies_boundary (G : Graph V E) (q : E → ℕ) (P : Finset E)
    (hpos : ∀ e ∈ P, 0 < q e) :
    colourBoundary G (firstCopies q P hpos) = (incident G).mulVecLin (edgeBits P) := by
  rw [colourBoundary_counts, multiplicityBoundary]
  congr 1
  funext e
  by_cases h : e ∈ P <;> simp [counts_firstCopies, edgeBits, h]

theorem currentPartition_eq_cosh_sourceSum (G : Graph V E) (H : Finset E) (K : E → ℝ≥0) (a : Bits V) :
    currentPartition G H K a = coshFactor H K * ENNReal.ofReal (sourceSum G (maskedTanh H K) a) := by
  have h := currentEventMass_eq_paritySubgraphMass G H K a (fun _ => True)
  simp only [currentEventMass, paritySubgraphMass, ite_true, and_true] at h
  unfold currentPartition
  rw [h]
  congr 1
  unfold sourceSum
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by
    split
    · exact Finset.prod_nonneg (fun e _ => maskedTanh_nonneg H K e)
    · rfl)]
  apply Finset.sum_congr rfl
  intro A _
  by_cases hA : (incident G).mulVecLin (edgeBits A) = a <;> simp only [hA, ite_true, ite_false, ENNReal.ofReal_zero]

theorem currentPartition_two_source_factorization (G : Graph V E) (H : Finset E) (K : E → ℝ≥0) (u v : V) :
    currentPartition G H K (twoSource u v) =
      ENNReal.ofReal (sourceCorrelation G (maskedTanh H K) u v) * currentPartition G H K 0 := by
  let x := maskedTanh H K
  let A := ENNReal.ofReal (sourceSum G x (twoSource u v))
  let B := ENNReal.ofReal (sourceSum G x 0)
  have hx : 0 < sourceSum G x 0 := sourceSum_zero_pos G x (maskedTanh_nonneg H K)
  have hB : B ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hx
  have hFin : B ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [currentPartition_eq_cosh_sourceSum, currentPartition_eq_cosh_sourceSum,
    sourceCorrelation, ENNReal.ofReal_div_of_pos hx]
  change coshFactor H K * A = A / B * (coshFactor H K * B)
  rw [mul_left_comm (A / B), ENNReal.div_mul_cancel hB hFin]

theorem matched_collision_path_mass_le_correlation (G : Graph V E) (J : Graph W E)
    (H₁ H₂ : Finset E) (K : E → ℝ≥0) (u v : V) (observed : (E → ℕ) → Prop)
    (hPath : ∀ q, observed q → ∃ P S,
      (∀ e ∈ P, e ∈ H₁ ∩ H₂ ∧ 0 < q e) ∧ SimplePath G u v P S ∧
      (incident J).mulVecLin (edgeBits P) = 0) :
    (∑' p : TwoGraphCurrent G J H₁ H₂ 0 0,
      if observed (twoGraphTotal p) then currentWeight K p.1.val * currentWeight K p.2.val else 0) ≤
      ENNReal.ofReal (sourceCorrelation G (maskedTanh H₁ K) u v) *
        (currentPartition G H₁ K 0 * currentPartition J H₂ K 0) := by
  have hs : ∀ q, observed q → ∃ P : Finset (Copies q), (∀ i ∈ P, i.1 ∈ H₁ ∩ H₂) ∧
      colourBoundary G P = twoSource u v ∧ colourBoundary J P = 0 := by
    intro q hq
    obtain ⟨P,S,hP,hG,hJ⟩ := hPath q hq
    let hpos (e) (he : e ∈ P) := (hP e he).2
    refine ⟨firstCopies q P hpos, ?_, ?_, ?_⟩
    · intro i hi
      exact (hP i.1 ((mem_firstCopies q P hpos i).mp hi).1).1
    · rw [firstCopies_boundary]
      exact hG.boundary
    · rw [firstCopies_boundary]
      exact hJ
  have h := matched_observed_mass_le_partition G J H₁ H₂ K 0 (twoSource u v) 0 observed hs
  rw [zero_add, currentPartition_two_source_factorization, mul_assoc] at h
  exact h

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticCollisionPathMass

-- P1 SOURCE PaperA.IsingStaticCoverLocalDeletion block
/-
module

public import PaperA.IsingStaticCoverLocalChart
public import PaperA.IsingStaticFarCavity

/-! Projection identifies all incident bonds and the deletion prefix in
small neighborhoods of the paired endpoints of each cut bond. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.FK.Torus
open PaperA.FK.Torus.IsingGeometry PaperA.Ising.Torus PaperA.Relay.Marked PaperA.Relay.Exchange

variable {L : ℕ} [NeZero L] [NeZero (2*L)]

omit [NeZero (2*L)] in
theorem bond_endpoints_distance_le (hL : 5 ≤ L) (e : Bond L) {u v : Vertex L}
    (hu : Hits (graph L) {u} e) (hv : Hits (graph L) {v} e) : distance u v ≤ 1 := by
  have hself (v : Vertex L) : distance v v = 0 := by simp [distance]
  rcases hu with hs | hd <;> rcases hv with ht | hc
  · have h : u = v := hs.symm.trans ht
    rw [h,hself]
    omega
  · exact step_distance_le_one hL ⟨e,Finset.mem_univ _,.inl ⟨hs,hc⟩⟩
  · exact step_distance_le_one hL ⟨e,Finset.mem_univ _,.inr ⟨ht,hd⟩⟩
  · have h : u = v := hd.symm.trans hc
    rw [h,hself]
    omega

theorem cover_ball_incident_bijective (hL : 5 ≤ L) (u : Vertex (2*L)) {R : ℕ}
    (hR : 2*(R+1) < L) :
    Set.BijOn (coverBondBase hL)
      {e | Hits (graph (2*L)) (graphBall u R) e}
      {e | Hits (graph L) (graphBall (coverBase u) R) e} := by
  refine ⟨?_,?_,?_⟩
  · intro e he
    have h := coverBond_oriented_projection hL e ((graph (2*L)).src e) ((graph (2*L)).dst e)
      (.inl ⟨rfl,rfl⟩)
    have hm := (cover_ball_bijective hL u (R := R) (by omega)).mapsTo
    change Hits (graph L) (graphBall (coverBase u) R) (coverBondBase hL e)
    rcases h with h | h
    · simpa only [Hits,h.1,h.2] using
        (he.elim (fun h => Or.inl (hm h)) (fun h => Or.inr (hm h)) :
          coverBase ((graph (2*L)).src e) ∈ graphBall (coverBase u) R ∨
            coverBase ((graph (2*L)).dst e) ∈ graphBall (coverBase u) R)
    · simpa only [Hits,h.1,h.2,or_comm] using
        (he.elim (fun h => Or.inl (hm h)) (fun h => Or.inr (hm h)) :
          coverBase ((graph (2*L)).src e) ∈ graphBall (coverBase u) R ∨
            coverBase ((graph (2*L)).dst e) ∈ graphBall (coverBase u) R)
  · intro e he f hf hpf
    have inBig (e : Bond (2*L)) (he : Hits (graph (2*L)) (graphBall u R) e) :
        (bondAnchor e).2 ∈ graphBall u (R+1) := by
      have ha : Hits (graph (2*L)) {(bondAnchor e).2} e :=
        (hits_iff_anchored (by omega) e _).mpr (.inl rfl)
      rcases he with h | h
      · have hb := bond_endpoints_distance_le (by omega : 5 ≤ 2*L) e (.inl rfl) ha
        exact (distance_triangle _ _ _).trans (Nat.add_le_add h hb)
      · have hb := bond_endpoints_distance_le (by omega : 5 ≤ 2*L) e (.inr rfl) ha
        exact (distance_triangle _ _ _).trans (Nat.add_le_add h hb)
    have hh := congrArg bondAnchor hpf
    rw [coverBondBase_anchor,coverBondBase_anchor] at hh
    have ha := (cover_ball_bijective hL u hR).injOn (inBig e he) (inBig f hf) (congrArg Prod.snd hh)
    have hd : (bondAnchor e).1 = (bondAnchor f).1 :=
      congrArg (fun p : Axis × Vertex L => p.1) hh
    exact (bondAnchorEquiv (L := 2*L) (by omega)).injective (Prod.ext hd ha)
  · intro e he
    have hl := (cover_ball_bijective hL u (R := R) (by omega)).surjOn
    have liftFrom (v w : Vertex L) (hv : v ∈ graphBall (coverBase u) R)
        (hEnds : OrientedEnds (graph L) e v w) : ∃ f,
          Hits (graph (2*L)) (graphBall u R) f ∧ coverBondBase hL f = e := by
      obtain ⟨z,hz,hbase⟩ := hl hv
      obtain ⟨f,w,hf,_,h⟩ := coverBond_lift_oriented hL e hEnds z hbase
      exact ⟨f,h.elim (fun h => .inl (h.1.symm ▸ hz)) (fun h => .inr (h.2.symm ▸ hz)),hf⟩
    exact he.elim (fun h => liftFrom _ _ h (.inl ⟨rfl,rfl⟩))
      (fun h => liftFrom _ _ h (.inr ⟨rfl,rfl⟩))

theorem local_bond_mem_paired_deletions (hL : 5 ≤ L) (A : Finset (Bond L)) (a : Vertex L)
    (s : Vertex L → Bits Axis) (hS : DoubleSection (componentBondSet A a) s)
    (hC : (componentBondSet A a).Nonempty) {r R : ℕ} (hR : R+2 ≤ r)
    (hFar : ¬ deckCopiesNear A a s r)
    {T : Finset (Bond (2*L))}
    (hT : T ⊆ componentCut (graph (2*L)) (coverSectionEdges hL s 0 (componentBondSet A a)))
    {e : Bond (2*L)} (he : e ∈ T) {u : Vertex (2*L)} (hu : Hits (graph (2*L)) {u} e)
    {f : Bond (2*L)} (hf : Hits (graph (2*L)) (graphBall u R) f) :
    f ∈ T ↔ coverBondBase hL f ∈ T.image (coverBondBase hL) := by
  let C := componentBondSet A a
  let C₂ := coverSectionEdges hL s 0 C
  let U := markedVertices (graph L) C
  let U₂ := markedVertices (graph (2*L)) C₂
  let p := coverBondBase hL
  have hBij := cover_cut_projection_bijective hL A a s hS hC (by omega : 1 ≤ r) hFar
  constructor
  · exact fun h => Finset.mem_image_of_mem p h
  · intro hp
    obtain ⟨f',hf',hff⟩ := Finset.mem_image.mp hp
    have heCut : Hits (graph (2*L)) U₂ e := (mem_componentCut _ _ _).mp (hT he)
    obtain ⟨c,hc,hcHit⟩ : ∃ c ∈ U₂, Hits (graph (2*L)) {c} e := by
      exact heCut.elim (fun h => ⟨_,h,.inl rfl⟩) (fun h => ⟨_,h,.inr rfl⟩)
    have hcu := bond_endpoints_distance_le (by omega : 5 ≤ 2*L) e hcHit hu
    have hδ (v : Vertex (2*L)) (hv : Hits (graph (2*L)) {v} f) : distance c v ≤ r := by
      obtain ⟨b,hb,hHit⟩ : ∃ b ∈ graphBall u R, Hits (graph (2*L)) {b} f :=
        hf.elim (fun h => ⟨_,h,.inl rfl⟩) (fun h => ⟨_,h,.inr rfl⟩)
      have hbv := bond_endpoints_distance_le (by omega : 5 ≤ 2*L) f hHit hv
      have hub : distance u b ≤ R := hb
      have h₁ := distance_triangle c u b
      have h₂ := distance_triangle c b v
      omega
    have hbase : p f ∈ componentCut (graph L) C := by
      change coverBondBase hL f ∈ componentCut (graph L) C
      rw [← hff]
      exact hBij.mapsTo (hT hf')
    have hs : Hits (graph L) U (p f) := (mem_componentCut _ _ _).mp hbase
    have ho := coverBond_oriented_projection hL f ((graph (2*L)).src f) ((graph (2*L)).dst f)
      (.inl ⟨rfl,rfl⟩)
    have hv (v : Vertex (2*L)) (hv : Hits (graph (2*L)) {v} f) (hm : coverBase v ∈ U) :
        v ∈ U₂ := far_vertex_mem_own_deck hL hS hC hFar hc (hδ v hv) hm
    have hfCut : f ∈ componentCut (graph (2*L)) C₂ := by
      apply (mem_componentCut _ _ _).mpr
      rcases ho with h | h <;> rcases hs with hs | hs
      · exact .inl (hv _ (.inl rfl) (h.1 ▸ hs))
      · exact .inr (hv _ (.inr rfl) (h.2 ▸ hs))
      · exact .inr (hv _ (.inr rfl) (h.1 ▸ hs))
      · exact .inl (hv _ (.inl rfl) (h.2 ▸ hs))
    exact hBij.injOn (hT hf') hfCut hff ▸ hf'

/-- Local match of the two ambient neighborhoods and the deletion status.
The projection preserves incidence by `coverBond_oriented_projection`. -/
def PairedBondNeighborhood (hL : 5 ≤ L) (R : ℕ) (T : Finset (Bond (2*L)))
    (e : Bond (2*L)) : Prop :=
  ∀ u : Vertex (2*L), Hits (graph (2*L)) {u} e →
    Set.BijOn (coverBase (L := L)) (graphBall u R) (graphBall (coverBase u) R) ∧
      Set.BijOn (coverBondBase hL) {f | Hits (graph (2*L)) (graphBall u R) f}
        {f | Hits (graph L) (graphBall (coverBase u) R) f} ∧
      ∀ f, Hits (graph (2*L)) (graphBall u R) f →
        (f ∈ T ↔ coverBondBase hL f ∈ T.image (coverBondBase hL))

def FiniteBondLocalityInput (hL : 5 ≤ L) (R : ℕ) (x δ : ℝ) : Prop :=
  ∀ (T : Finset (Bond (2*L))) (e : Bond (2*L)), e ∈ T → PairedBondNeighborhood hL R T e →
    |cavityBondCorrelation (graph L) (Finset.univ \ T.image (coverBondBase hL)) x (coverBondBase hL e) -
      cavityBondCorrelation (graph (2*L)) (Finset.univ \ T) x e| ≤ δ

theorem farCavityLocality_of_matched_neighborhoods (hL : 5 ≤ L) {r R : ℕ}
    (hr : R+2 ≤ r) (hR : 2*(R+1) < L) {x δ : ℝ}
    (hLocal : FiniteBondLocalityInput hL R x δ) : FarCavityLocality hL r x δ := by
  intro A a s hN hS hFar T hT e he
  apply hLocal T e he
  intro u hu
  refine ⟨cover_ball_bijective hL u (by omega),cover_ball_incident_bijective hL u hR,?_⟩
  intro f hf
  exact local_bond_mem_paired_deletions hL A a s hS (nonliftable_component_nonempty hN)
    hr hFar hT he hu hf

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticCoverLocalDeletion

-- P1 SOURCE PaperA.IsingStaticCurrentReindex block
/-
module

public import PaperA.IsingStaticMatchedCurrents

/-! Extending an edge set by empty coordinates preserves the source and
weight of a current. Two graphs can therefore share exactly the tested
coordinates of a given exploration history. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical ENNReal NNReal BigOperators
open PaperA.FK PaperA.Relay.Current

variable {V E F α : Type*}

def extendCurrentEdge (i : E ↪ F) (z : F → α) (f : E → α) : F → α :=
  Function.extend i f z

@[simp] theorem extendCurrentEdge_image (i : E ↪ F) (z : F → α) (f : E → α) (e : E) :
    extendCurrentEdge i z f (i e) = f e :=
  i.injective.extend_apply f z e

theorem extendCurrentEdge_outside (i : E ↪ F) (z : F → α) (f : E → α)
    {e : F} (he : e ∉ Set.range i) : extendCurrentEdge i z f e = z e :=
  Function.extend_apply' f z e he

def extendCurrentGraph (G : Graph V E) (i : E ↪ F) (default : V) : Graph V F where
  src := extendCurrentEdge i (fun _ => default) G.src
  dst := extendCurrentEdge i (fun _ => default) G.dst

@[simp] theorem extendCurrentGraph_src (G : Graph V E) (i : E ↪ F) (default : V) (e : E) :
    (extendCurrentGraph G i default).src (i e) = G.src e :=
  extendCurrentEdge_image i (fun _ => default) G.src e

@[simp] theorem extendCurrentGraph_dst (G : Graph V E) (i : E ↪ F) (default : V) (e : E) :
    (extendCurrentGraph G i default).dst (i e) = G.dst e :=
  extendCurrentEdge_image i (fun _ => default) G.dst e

variable [Fintype E] [Fintype F]

def currentEdgeRange (i : E ↪ F) : Finset F := Finset.univ.map i

theorem mem_currentEdgeRange (i : E ↪ F) (f : F) :
    f ∈ currentEdgeRange i ↔ f ∈ Set.range i := by
  simp [currentEdgeRange, Finset.mem_map, Set.mem_range]

theorem supported_extendCurrentEdge (i : E ↪ F) (n : E → ℕ) :
    Supported (currentEdgeRange i) (extendCurrentEdge (α := ℕ) i (fun _ => 0) n) := by
  intro f hf
  exact extendCurrentEdge_outside (α := ℕ) i (fun _ => 0) n ((mem_currentEdgeRange i f).not.mp hf)

theorem extendCurrentEdge_restrict (i : E ↪ F) (n : F → ℕ) (hn : Supported (currentEdgeRange i) n) :
    extendCurrentEdge (α := ℕ) i (fun _ => 0) (n ∘ i) = n := by
  funext f
  by_cases hf : f ∈ currentEdgeRange i
  · obtain ⟨e,rfl⟩ := (mem_currentEdgeRange i f).mp hf
    simp
  · rw [extendCurrentEdge_outside (α := ℕ) i (fun _ => 0) (n ∘ i) ((mem_currentEdgeRange i f).not.mp hf), hn f hf]

theorem multiplicityBoundary_extend (G : Graph V E) (i : E ↪ F) (default : V)
    (n : E → ℕ) :
    multiplicityBoundary (extendCurrentGraph G i default) (extendCurrentEdge (α := ℕ) i (fun _ => 0) n) =
      multiplicityBoundary G n := by
  funext v
  let g (f : F) := incident (extendCurrentGraph G i default) v f * ((extendCurrentEdge (α := ℕ) i (fun _ => 0) n f : ℕ) : Bit)
  change ∑ f, g f = ∑ e, incident G v e * (n e : Bit)
  rw [← Finset.sum_subset (Finset.subset_univ (currentEdgeRange i))
    (fun f _ hf => show g f = 0 by
      have hh := supported_extendCurrentEdge i n f hf
      simp only [g, hh, Nat.cast_zero, mul_zero])]
  rw [currentEdgeRange, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro e _
  simp [g,incident]

theorem currentWeight_extend (i : E ↪ F) (k : ℝ≥0) (n : E → ℕ) :
    currentWeight (fun _ => k) (extendCurrentEdge (α := ℕ) i (fun _ => 0) n) = currentWeight (fun _ => k) n := by
  let f (z : F) := (k : ℝ≥0∞) ^ extendCurrentEdge (α := ℕ) i (fun _ => 0) n z / ↑(extendCurrentEdge (α := ℕ) i (fun _ => 0) n z).factorial
  change (∏ z, f z) = ∏ e, (k : ℝ≥0∞) ^ n e / ↑(n e).factorial
  rw [← Finset.prod_subset (Finset.subset_univ (currentEdgeRange i))
    (fun e _ he => show f e = 1 by
      have hz := supported_extendCurrentEdge i n e he
      simp [f,hz])]
  rw [currentEdgeRange, Finset.prod_map]
  simp [f]

def extendCurrentEquiv (G : Graph V E) (i : E ↪ F) (default : V) (a : Bits V) :
    CurrentOn G Finset.univ a ≃
      CurrentOn (extendCurrentGraph G i default) (currentEdgeRange i) a where
  toFun n := ⟨extendCurrentEdge (α := ℕ) i (fun _ => 0) n.val,supported_extendCurrentEdge i n.val,
    (multiplicityBoundary_extend G i default n.val).trans n.property.2⟩
  invFun n := ⟨n.val ∘ i, (fun e he => (he (Finset.mem_univ e)).elim), by
    rw [← multiplicityBoundary_extend G i default (n.val ∘ i),extendCurrentEdge_restrict i n.val n.property.1]
    exact n.property.2⟩
  left_inv n := by
    apply Subtype.ext
    funext e
    exact extendCurrentEdge_image i (fun _ => 0) n.val e
  right_inv n := Subtype.ext (extendCurrentEdge_restrict i n.val n.property.1)

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticCurrentReindex

-- P1 SOURCE PaperA.IsingStaticCylinderRectangle block
/-
module

public import PaperA.IsingStaticFreeAxisBoxes
public import PaperA.IsingStaticCylinder

/-! The free cylinder is precisely a rectangular lattice graph. A
positive anchor produces an internal bond exactly when it has no wrap. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.FK.Torus
open PaperA.FK.Torus.IsingGeometry PaperA.Ising.FreeLatticeBox PaperA.Ising.Torus

variable {L : ℕ} [NeZero L]

omit [NeZero L] in
theorem cylinderMax_lt (hL : 5 ≤ L) (axis j : Axis) : cylinderMax L axis j < L := by
  unfold cylinderMax
  split <;> omega

def cylinderVertexOfRect (hL : 5 ≤ L) (axis : Axis) :
    RectVertex (cylinderMax L axis) ≃ CylinderVertex L axis where
  toFun u := ⟨fun j => ⟨(u j).val, (Nat.lt_succ_iff.mp (u j).isLt).trans_lt
      (cylinderMax_lt hL axis j)⟩,
    fun j => Nat.lt_succ_iff.mp (u j).isLt⟩
  invFun u j := ⟨(u.val j).val,Nat.lt_succ_iff.mpr (u.property j)⟩
  left_inv u := by funext j; exact Fin.ext rfl
  right_inv u := by apply Subtype.ext; funext j; exact Fin.ext rfl

theorem finNegOne_val (d : Axis) : (-1 : Fin L).val = L-1 := by
  simpa [cylinderEnd] using cylinderEnd_axis_value (L := L) d

theorem anchor_bond_src_of_nonwrap (hL : 5 ≤ L) (d : Axis) (x : Vertex L)
    (h : (x d).val+1 < L) :
    (graph L).src (bondOfAnchor hL d x) = x := by
  have hl : x d ≤ x d + 1 := by
    change (x d).val ≤ (x d + 1).val
    rw [Fin.val_add_one_of_lt' h]
    omega
  rw [graph_src_bondOfAnchor, min_eq_left hl, Function.update_eq_self]

theorem anchor_bond_dst_of_nonwrap (hL : 5 ≤ L) (d : Axis) (x : Vertex L)
    (h : (x d).val+1 < L) :
    (graph L).dst (bondOfAnchor hL d x) = Function.update x d ⟨(x d).val+1,h⟩ := by
  have hl : x d ≤ x d + 1 := by
    change (x d).val ≤ (x d + 1).val
    rw [Fin.val_add_one_of_lt' h]
    omega
  have he : x d + 1 = ⟨(x d).val+1, h⟩ := Fin.ext (Fin.val_add_one_of_lt' h)
  rw [graph_dst_bondOfAnchor, max_eq_right hl, he]

theorem anchor_bond_cut_zero_iff_nonwrap (hL : 5 ≤ L) (d : Axis) (x : Vertex L) :
    cutValue d (bondOfAnchor hL d x).val = 0 ↔ (x d).val+1 < L := by
  have hp : (bondOfAnchor hL d x).val.shape d = (min (x d) (x d+1), max (x d) (x d+1)) := by
    simp [bondOfAnchor, cellShape]
  have hd : (bondOfAnchor hL d x).val.axis = d := rfl
  by_cases h : (x d).val+1 < L
  · have hl : x d ≤ x d + 1 := by
      change (x d).val ≤ (x d+1).val
      rw [Fin.val_add_one_of_lt' h]
      omega
    have hn : (x d, x d+1) ≠ ((0 : Fin L),(-1 : Fin L)) := by
      intro he
      have h0 := congrArg Prod.fst he
      have h1 := congrArg Prod.snd he
      have hv : (x d+1).val = (x d).val+1 := Fin.val_add_one_of_lt' h
      have h0' : (x d).val = 0 := congrArg Fin.val h0
      have h1' : (x d+1).val = L-1 := (congrArg Fin.val h1).trans (finNegOne_val d)
      omega
    simp [cutValue, hd, hp, min_eq_left hl, max_eq_right hl, hn, h]
  · have hx : x d = -1 := by
      apply Fin.ext
      rw [finNegOne_val d]
      have := (x d).isLt
      omega
    simp [cutValue, hd, hp, hx, finNegOne_val d] <;> omega

def cylinderBondOfRect (hL : 5 ≤ L) (axis : Axis) (e : RectBond (cylinderMax L axis)) :
    CylinderBond L axis :=
  let d := e.val.1
  let x := (cylinderVertexOfRect hL axis e.val.2).val
  have hw : (x d).val+1 < L := by
    have h : (e.val.2 d).val < cylinderMax L axis d := e.property
    have hi := cylinderMax_lt hL axis d
    change (e.val.2 d).val + 1 < L
    omega
  ⟨bondOfAnchor hL d x, by
    refine ⟨?_, ?_, ?_⟩
    · rw [anchor_bond_src_of_nonwrap hL d x hw]
      exact (cylinderVertexOfRect hL axis e.val.2).property
    · rw [anchor_bond_dst_of_nonwrap hL d x hw]
      intro j
      by_cases hj : j=d
      · subst j
        have h := e.property
        simpa [x, cylinderVertexOfRect, d] using Nat.succ_le_of_lt h
      · rw [Function.update_of_ne hj]
        exact (cylinderVertexOfRect hL axis e.val.2).property j
    · intro k
      by_cases hk : k=d
      · subst k
        exact (anchor_bond_cut_zero_iff_nonwrap hL d x).mpr hw
      · have hd : (bondOfAnchor hL d x).val.axis = d := rfl
        simp [cutValue, hd, Ne.symm hk]⟩

theorem cylinderBondOfRect_src (hL : 5 ≤ L) (axis : Axis) (e : RectBond (cylinderMax L axis)) :
    (cylinderGraph L axis).src (cylinderBondOfRect hL axis e) =
      cylinderVertexOfRect hL axis ((rectGraph (cylinderMax L axis)).src e) := by
  apply Subtype.ext
  change (graph L).src (bondOfAnchor hL e.val.1 (cylinderVertexOfRect hL axis e.val.2).val) =
    (cylinderVertexOfRect hL axis e.val.2).val
  apply anchor_bond_src_of_nonwrap
  have h := e.property
  have hi := cylinderMax_lt hL axis e.val.1
  change (e.val.2 e.val.1).val + 1 < L
  omega

theorem cylinderBondOfRect_dst (hL : 5 ≤ L) (axis : Axis) (e : RectBond (cylinderMax L axis)) :
    (cylinderGraph L axis).dst (cylinderBondOfRect hL axis e) =
      cylinderVertexOfRect hL axis ((rectGraph (cylinderMax L axis)).dst e) := by
  apply Subtype.ext
  let x := (cylinderVertexOfRect hL axis e.val.2).val
  have hw : (x e.val.1).val+1 < L := by
    have h := e.property
    have hi := cylinderMax_lt hL axis e.val.1
    change (e.val.2 e.val.1).val + 1 < L
    omega
  change (graph L).dst (bondOfAnchor hL e.val.1 x) = _
  rw [anchor_bond_dst_of_nonwrap hL _ _ hw]
  funext j
  apply Fin.ext
  change (Function.update x e.val.1 ⟨(x e.val.1).val+1,hw⟩ j).val =
    ((rectGraph (cylinderMax L axis)).dst e j).val
  rw [rectGraph_dst_val]
  by_cases hj : j=e.val.1
  · subst j
    simp [x, cylinderVertexOfRect]
  · simp [hj,x,cylinderVertexOfRect]

theorem cylinderBondOfRect_injective (hL : 5 ≤ L) (axis : Axis) :
    Function.Injective (cylinderBondOfRect hL axis) := by
  intro u v huv
  have h := congrArg (fun e : CylinderBond L axis => bondAnchor e.val) huv
  change bondAnchor (bondOfAnchor hL u.val.1 (cylinderVertexOfRect hL axis u.val.2).val) =
    bondAnchor (bondOfAnchor hL v.val.1 (cylinderVertexOfRect hL axis v.val.2).val) at h
  rw [bondAnchor_bondOfAnchor, bondAnchor_bondOfAnchor] at h
  refine Subtype.ext (Prod.ext (congrArg (fun p : Axis × Vertex L => p.1) h) ?_)
  apply (cylinderVertexOfRect hL axis).injective
  exact Subtype.ext (congrArg (fun p : Axis × Vertex L => p.2) h)

theorem cylinderBondOfRect_surjective (hL : 5 ≤ L) (axis : Axis) :
    Function.Surjective (cylinderBondOfRect hL axis) := by
  intro e
  obtain ⟨⟨d,x⟩, he⟩ := (bondAnchorEquiv hL).symm.surjective e.val
  change bondOfAnchor hL d x = e.val at he
  have hw : (x d).val+1 < L := (anchor_bond_cut_zero_iff_nonwrap hL d x).mp (he.symm ▸ e.property.2.2 d)
  have hx : ∀ j, (x j).val ≤ cylinderMax L axis j := by
    rw [← anchor_bond_src_of_nonwrap hL d x hw, he]
    exact e.property.1
  let u := (cylinderVertexOfRect hL axis).symm ⟨x,hx⟩
  have hd := e.property.2.1 d
  rw [← he, anchor_bond_dst_of_nonwrap hL d x hw] at hd
  have ht : (x d).val+1 ≤ cylinderMax L axis d := by
    simpa only [Function.update_self] using hd
  have hu : (u d).val = (x d).val := rfl
  refine ⟨⟨(d,u), by change (u d).val < cylinderMax L axis d; omega⟩, Subtype.ext ?_⟩
  change bondOfAnchor hL d (cylinderVertexOfRect hL axis u).val = e.val
  rw [Equiv.apply_symm_apply]
  exact he

def nativeCylinderRelabel (hL : 5 ≤ L) (axis : Axis) :
    GraphRelabel (rectGraph (cylinderMax L axis)) (cylinderGraph L axis) where
  vertex := cylinderVertexOfRect hL axis
  edge := Equiv.ofBijective (cylinderBondOfRect hL axis)
    ⟨cylinderBondOfRect_injective hL axis, cylinderBondOfRect_surjective hL axis⟩
  ends e := Or.inl ⟨cylinderBondOfRect_src hL axis e, cylinderBondOfRect_dst hL axis e⟩

def cylinderRectLane (axis : Axis) (a : ℕ) (ha : a ≤ L-1) : RectVertex (cylinderMax L axis) :=
  fun j => ⟨if j = axis then a else (L-2)/2, by
    by_cases hj : j = axis <;> simp [cylinderMax, hj] <;> omega⟩

theorem nativeCylinderConnection_eq_rect (hL : 5 ≤ L) (w : ℝ) (hw : 0 ≤ w) (axis : Axis) :
    cylinderConnection (L := L) w axis =
      rectCorrelation (cylinderMax L axis) (Real.exp (-w))
        (cylinderRectLane axis 0 (Nat.zero_le _)) (cylinderRectLane axis (L-1) le_rfl) := by
  let x := Real.exp (-w)
  have hx : 0 ≤ x ∧ x ≤ 1 := ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw)⟩
  let f := nativeCylinderRelabel hL axis
  let u := cylinderRectLane (L := L) axis 0 (Nat.zero_le _)
  let v := cylinderRectLane (L := L) axis (L-1) le_rfl
  have hR : f.vertex u = cylinderRoot axis := by
    apply Subtype.ext
    funext j
    apply Fin.ext
    by_cases hj : j=axis
    · subst j
      simp [u, f, nativeCylinderRelabel, cylinderVertexOfRect, cylinderRectLane, cylinderRoot_axis]
    · have h := (cylinderEndpoints_transverse_value (L := L) axis j hj).1
      change (u j).val = ((cylinderRoot (L := L) axis).val j).val
      simp [h, u, cylinderRectLane, hj]
  have hE : f.vertex v = cylinderEnd axis := by
    apply Subtype.ext
    funext j
    apply Fin.ext
    by_cases hj : j=axis
    · subst j
      change (v axis).val = ((cylinderEnd (L := L) axis).val axis).val
      simp [v, cylinderRectLane, cylinderEnd_axis_value]
    · have h := (cylinderEndpoints_transverse_value (L := L) axis j hj).2
      change (v j).val = ((cylinderEnd (L := L) axis).val j).val
      simp [h, v, cylinderRectLane, hj]
  have he := f.sourceCorrelationOn_map (fun _ => x) Finset.univ u v
  rw [Finset.map_univ_equiv, sourceCorrelationOn_univ, sourceCorrelationOn_univ, hR, hE] at he
  change graphEvent (cylinderGraph L axis) (bondFromActivity (fun _ => x))
    (fun A => Reach (cylinderGraph L axis) A (cylinderRoot axis) (cylinderEnd axis)) = _
  rw [← sourceCorrelation_eq_fk_connected (cylinderGraph L axis) (fun _ => x) (fun _ => hx)]
  exact he

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticCylinderRectangle

-- P1 SOURCE PaperA.IsingStaticNonliftable block
/-
module

public import PaperA.IsingStaticNativeCollisionMass

/-! The same collision estimate applies to a nonliftable support, including
supports whose binary homology is zero. The current parity law transfers
the estimate to the normalized all-homology even-chain measure. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical ENNReal NNReal BigOperators
open PaperA.FK PaperA.FK.Torus PaperA.Ising.Xi PaperA.Relay.Current

variable {L : ℕ} [NeZero L]

def NonliftableSupport (A : Finset (Bond L)) : Prop :=
  ¬ ∃ sheets, ConsistentBondLift A sheets

theorem NonliftableSupport.mono {A B : Finset (Bond L)} (hAB : A ⊆ B)
    (h : NonliftableSupport A) : NonliftableSupport B := by
  rintro ⟨sheets,hs⟩
  exact h ⟨sheets,fun e he => hs e (hAB he)⟩

theorem native_nonliftable_current_mass_bound (hL : 5 ≤ L) {w : ℝ} (hw : 0 < w)
    (hDecay : FreeLimitSubcriticalDecay (Real.exp (-w))) :
    let m := nativeAxialMass (Real.exp_pos (-w)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le))
    (∑' n : CollisionTorusCurrent L,
      if NonliftableSupport (currentSupport n.val) then currentWeight (fun _ => isingCoupling w) n.val else 0) ≤
      ENNReal.ofReal (currentCollisionPrefactor L * Real.exp (-(m * (L : ℝ)))) * collisionTorusPartition L w :=
  current_collision_mass_of_observations hw hDecay _
    (native_collision_event_input hL hw _ (fun _ hn => hn))

theorem parity_subset_currentSupport (n : Bond L → ℕ) : parity n ⊆ currentSupport n := by
  intro e he
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  have hh := mem_parity.mp he
  omega

def nonliftableEvenMass (L : ℕ) [NeZero L] (w : ℝ) : ℝ :=
  ∑ A : Finset (Bond L),
    if (incident (graph L)).mulVecLin (edgeBits A) = 0 ∧ NonliftableSupport A then
      sourceWeight (fun _ => Real.exp (-w)) A else 0

def nonliftableEvenProbability (L : ℕ) [NeZero L] (w : ℝ) : ℝ :=
  nonliftableEvenMass L w / sourceSum (graph L) (fun _ => Real.exp (-w)) 0

theorem native_nonliftable_even_probability_bound (hL : 5 ≤ L) {w : ℝ} (hw : 0 < w)
    (hDecay : FreeLimitSubcriticalDecay (Real.exp (-w))) :
    let m := nativeAxialMass (Real.exp_pos (-w)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le))
    nonliftableEvenProbability L w ≤ currentCollisionPrefactor L * Real.exp (-(m * (L : ℝ))) := by
  let k : Bond L → ℝ≥0 := fun _ => isingCoupling w
  let x : Bond L → ℝ := fun _ => Real.exp (-w)
  let Z := sourceSum (graph L) x 0
  let C := coshFactor (Finset.univ : Finset (Bond L)) k
  let m := nativeAxialMass (Real.exp_pos (-w)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le))
  let bound := currentCollisionPrefactor L * Real.exp (-(m * (L : ℝ)))
  have hnonneg : 0 ≤ bound := by unfold bound currentCollisionPrefactor windingPrefactor; positivity
  have hK : maskedTanh Finset.univ k = x := by
    funext e
    simp [maskedTanh,k,x,isingCoupling_activity hw]
  have hC :
      currentEventMass (graph L) Finset.univ k 0 NonliftableSupport ≤
        ENNReal.ofReal bound * collisionTorusPartition L w := by
    refine le_trans ?_ (native_nonliftable_current_mass_bound hL hw hDecay)
    apply tsum_le_tsum
    intro n
    by_cases h : NonliftableSupport (parity n.val)
    · simp [k,h,h.mono (parity_subset_currentSupport n.val)]
    · simp [h]
  rw [currentEventMass_eq_paritySubgraphMass] at hC
  change C * paritySubgraphMass (graph L) Finset.univ k 0 NonliftableSupport ≤
    ENNReal.ofReal bound * currentPartition (graph L) Finset.univ k 0 at hC
  rw [currentPartition_eq_cosh_sourceSum, hK] at hC
  change C * _ ≤ ENNReal.ofReal bound * (C * ENNReal.ofReal Z) at hC
  rw [mul_left_comm (ENNReal.ofReal bound) C] at hC
  have hRaw := (ENNReal.mul_le_mul_iff_right (coshFactor_ne_zero _ _) (coshFactor_ne_top _ _)).mp hC
  have hReal : ENNReal.ofReal (nonliftableEvenMass L w) =
      paritySubgraphMass (graph L) Finset.univ k 0 NonliftableSupport := by
    unfold nonliftableEvenMass paritySubgraphMass
    rw [hK, ENNReal.ofReal_sum_of_nonneg]
    · apply Finset.sum_congr rfl
      intro A _
      rw [apply_ite ENNReal.ofReal, ENNReal.ofReal_zero]
      by_cases h : (incident (graph L)).mulVecLin (edgeBits A) = 0 ∧ NonliftableSupport A <;>
        simp only [h,ite_true,ite_false,x]
    · intro A _
      split
      · exact Finset.prod_nonneg (fun _ _ => (Real.exp_pos _).le)
      · rfl
  rw [← hReal, ← ENNReal.ofReal_mul hnonneg] at hRaw
  have hZ : 0 < Z := sourceSum_zero_pos _ _ (fun _ => (Real.exp_pos _).le)
  exact (div_le_iff₀ hZ).mpr ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg hnonneg hZ.le)).mp hRaw)

theorem doubled_torus_nonliftable_even_probability_bound {N : ℕ} (hN : 5 ≤ N) {w : ℝ}
    (hw : 0 < w) (hDecay : FreeLimitSubcriticalDecay (Real.exp (-w))) :
    letI : NeZero (2*N) := ⟨by omega⟩
    let m := nativeAxialMass (Real.exp_pos (-w)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le))
    nonliftableEvenProbability (2*N) w ≤ currentCollisionPrefactor (2*N) * Real.exp (-(2*m*(N : ℝ))) := by
  letI : NeZero (2*N) := ⟨by omega⟩
  have h := native_nonliftable_even_probability_bound (L := 2*N) (by omega) hw hDecay
  let m := nativeAxialMass (Real.exp_pos (-w)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le))
  have he : -(m * ((2*N : ℕ) : ℝ)) = -(2*m*(N : ℝ)) := by push_cast; ring
  change nonliftableEvenProbability (2*N) w ≤ currentCollisionPrefactor (2*N) *
    Real.exp (-(m * ((2*N : ℕ) : ℝ))) at h
  rw [he] at h
  exact h

theorem native_nonzero_class_ratio_le_collision (hL : 5 ≤ L) {w : ℝ} (hw : 0 < w)
    (hDecay : FreeLimitSubcriticalDecay (Real.exp (-w))) (b : Bits (Fin 4)) (hb : b ≠ 0) :
    let m := nativeAxialMass (Real.exp_pos (-w)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le))
    classPartition (graph L) (fun _ => w) h b / classPartition (graph L) (fun _ => w) h 0 ≤
      windingPrefactor L * Real.exp (-(m * (L : ℝ))) := by
  let m := nativeAxialMass (Real.exp_pos (-w)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le))
  let C := currentCollisionPrefactor L * Real.exp (-(m * (L : ℝ)))
  have hC : 0 ≤ C := by unfold C currentCollisionPrefactor windingPrefactor; positivity
  have hEvent (n : CollisionTorusCurrent L) (hn : h (edgeBits (parity n.val)) = b) :
      NonliftableSupport (currentSupport n.val) := by
    rintro ⟨sheets,hLift⟩
    let s : cycles (graph L) (currentSupport n.val) := ⟨edgeBits (parity n.val), by
      change ((incident (graph L)).mulVecLin (edgeBits (parity n.val)) = 0) ∧ _
      constructor
      · rw [boundary_parity,n.property.2]
      · intro e he
        have hno : e ∉ parity n.val := fun hm => he (parity_subset_currentSupport n.val hm)
        simp [edgeBits,hno]⟩
    exact hb (hn.symm.trans (supported_winding_eq_zero_of_consistent_lift hL _ sheets hLift s))
  have hi := class_ratio_le_of_current_event_bound (graph L) w hw.le
    (isingCoupling w) (isingCoupling_activity hw) h b
    (fun n => NonliftableSupport (currentSupport n)) hEvent C hC
    (native_nonliftable_current_mass_bound hL hw hDecay)
  exact hi.trans_eq (by unfold C currentCollisionPrefactor; ring)

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticNonliftable

-- P1 SOURCE PaperA.RelayCriticalArmLocality block
/-
module

public import PaperA.RelayCriticalFaceArmMass
public import PaperA.RelayShortIncidentDecoder

/-! No internal arm from any update-face corner confines both old and
new incident components to a common short box on the physical torus. -/

@[expose] public section
namespace PaperA.CompletePauliLift
noncomputable section
open scoped Classical Fin.NatCast
open PaperA.Cubical PaperA.Components PaperA.FK PaperA.FK.Torus
open PaperA.Ising PaperA.Ising.Torus PaperA.Ising.StaticWinding PaperA.NativePauli
open PaperA.Relay PaperA.ThermalFrame PaperA.ThermalFrameBridge PaperA.ThermalDynamics PaperA.LogicalFiber

variable {L : ℕ} [NeZero L]

private theorem coordinate_on_side {o v : Fin L} {n : ℕ} (size : n < L)
    (dist : coordDistance o v = n) : ∃ positive, v = sideCoordinate positive o n := by
  let d := v-o
  have eq : min d.val (-d).val = n := dist
  have cast : ((n : Fin L)).val = n := by rw [Fin.val_natCast,Nat.mod_eq_of_lt size]
  by_cases pos : d.val ≤ (-d).val
  · rw [min_eq_left pos] at eq
    have dEq : d = (n : Fin L) := Fin.ext (eq.trans cast.symm)
    refine ⟨true,?_⟩
    simp only [sideCoordinate,signedCoordinate,ite_true]
    rw [← dEq]
    dsimp [d]
    abel
  · rw [min_eq_right (le_of_not_ge pos)] at eq
    have dEq : -d = (n : Fin L) := Fin.ext (eq.trans cast.symm)
    refine ⟨false,?_⟩
    simp only [sideCoordinate,signedCoordinate,Bool.false_eq_true,ite_false]
    rw [← dEq,neg_neg]
    dsimp [d]
    abel

theorem no_face_arm_reach_stays_inside (hL : 5 ≤ L) (o : Vertex L) (n : ℕ)
    (hn : 0 < n) (size : n < L) (A : Finset (Bond L))
    (no : ∀ i σ, ¬faceArm o n i σ A) {v : Vertex L} (reach : Reach (graph L) A o v) :
    v ∈ supBall o (n-1) := by
  have keep : v ∈ supBall o (n-1) ∧ Reach (graph L) (A ∩ boxBonds o n) o v := by
    induction reach with
    | refl => exact ⟨mem_supBall.mpr (by simp),.refl⟩
    | @tail x y px step ih =>
      have atMost (i : Axis) : coordDistance (o i) (y i) ≤ n := by
        have h₁ := mem_supBall.mp ih.1 i
        have h₂ := (coordDistance_le_distance x y i).trans (step_distance_le_one hL step)
        exact (coordDistance_triangle (o i) (x i) (y i)).trans (by omega)
      have inX : x ∈ supBall o n := mem_supBall.mpr fun i => (mem_supBall.mp ih.1 i).trans (by omega)
      have inY : y ∈ supBall o n := mem_supBall.mpr atMost
      have inside : Step (graph L) (A ∩ boxBonds o n) x y := by
        obtain ⟨e,he,ends⟩ := step
        refine ⟨e,Finset.mem_inter.mpr ⟨he,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩,ends⟩
        rcases ends with ⟨hx,hy⟩ | ⟨hy,hx⟩
        · exact ⟨hx.symm ▸ inX,hy.symm ▸ inY⟩
        · exact ⟨hy.symm ▸ inY,hx.symm ▸ inX⟩
      have arrived := ih.2.tail inside
      refine ⟨mem_supBall.mpr (fun i => ?_),arrived⟩
      by_contra beyond
      have dist : coordDistance (o i) (y i) = n := by have := atMost i; omega
      obtain ⟨σ,face⟩ := coordinate_on_side size dist
      exact no i σ ⟨y,Finset.mem_filter.mpr ⟨inY,face⟩,arrived⟩
  exact keep.1

set_option maxHeartbeats 1500000 in
theorem critical_incident_short_boxes_of_no_arm (hL : 5 ≤ L) (large : 16 ≤ L)
    (s : Syndrome (L := L)) (a : SingleFaceLabel L) (no : ¬criticalLabelArm hL a s) :
    let f := (selectedPhysicalFace hL a).val
    ∃ B : ShortBox L,
      (∀ C ∈ faceIncidentRawComponents (selectedRawSyndrome a.kind s) f, covers B C) ∧
      (∀ C ∈ faceIncidentRawComponents (selectedRawSyndrome a.kind (updateSyndrome hL a s)) f, covers B C) := by
  intro f
  let n := L/16
  let u := selectedRawSyndrome a.kind s
  let A := nativeSectorSupport a.kind s
  let o₀ : Vertex L := fun i => (f.shape i).1
  let B : ShortBox L := ⟨fun i => o₀ i-(n : Fin L),fun _ => 2*n,by intro i; dsimp [n]; omega⟩
  have hn : 0 < n := by dsimp [n]; omega
  have size : n < L := by dsimp [n]; omega
  have thin : 2*n < L := by dsimp [n]; omega
  have cornerDist {o : Vertex L} (ho : corner f.shape o) (i : Axis) :
      coordDistance (o₀ i) (o i) ≤ 1 := by
    rcases ho i with eq | eq
    · simp [o₀,eq]
    · change coordDistance (f.shape i).1 _ ≤ 1
      rw [eq]
      by_cases active : i = f.first ∨ i = f.second
      · exact coordDistance_of_neighbor hL (((selectedPhysicalFace hL a).property i).2.1 active).2
      · rw [((selectedPhysicalFace hL a).property i).2.2 active,coordDistance_self]
        decide
  have fill : FillableSector u := selectedRawSyndrome_fillable _ _
  have coveredOld (C) (hC : C ∈ faceIncidentRawComponents u f) : covers B C := by
    obtain ⟨part,hit⟩ := Finset.mem_filter.mp hC
    obtain ⟨d,hd,o,ho,hdo⟩ := hit
    let d' : Bond L := ⟨d,rawComponent_legal fill part d hd⟩
    have d'mem : d' ∈ readBondSupport C := (mem_readBondSupport _ _).mpr hd
    have included : readBondSupport C ⊆ A := by
      intro b hb
      rw [show A = readBondSupport u.support from selectedRawSyndrome_bondSupport a.kind s]
      apply (mem_readBondSupport _ _).mpr
      obtain ⟨e,he,eq⟩ := Finset.mem_image.mp part
      exact Finset.filter_subset _ _ (eq.symm ▸ (mem_readBondSupport _ _).mp hb)
    obtain ⟨r,reachRoot⟩ := raw_component_has_bond_root u fill C part
    have fromRoot (b : Bond L) (hb : b ∈ readBondSupport C) :
        Reach (graph L) (readBondSupport C) r ((graph L).src b) ∧
        Reach (graph L) (readBondSupport C) r ((graph L).dst b) :=
      ⟨reachRoot b hb,(reachRoot b hb).tail ⟨b,hb,.inl ⟨rfl,rfl⟩⟩⟩
    have hitO : Reach (graph L) (readBondSupport C) r o := by
      rcases (bond_corner_iff d' o).mp hdo with h | h
      · exact (Set.mem_singleton_iff.mp h) ▸ (fromRoot d' d'mem).1
      · exact (Set.mem_singleton_iff.mp h) ▸ (fromRoot d' d'mem).2
    have oRoot : Reach (graph L) (readBondSupport C) o r :=
      (componentOf_eq_iff_reach _ _ _ _).mp ((componentOf_eq_iff_reach _ _ _ _).mpr hitO).symm
    let o' : ↥(physicalFaceCorners (selectedPhysicalFace hL a)) :=
      ⟨o,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ho⟩⟩
    have noArm (i : Axis) (σ : Bool) : ¬faceArm o n i σ A := fun arm => no ⟨o',i,σ,arm⟩
    have inside {v : Vertex L} (rv : Reach (graph L) (readBondSupport C) r v) (i : Axis) :
        B.inside i (v i) := by
      have rch : Reach (graph L) A o v := reach_mono _ included (oRoot.trans rv)
      have bound := mem_supBall.mp (no_face_arm_reach_stays_inside hL o n hn size A noArm rch) i
      have dist := (coordDistance_triangle (o₀ i) (o i) (v i)).trans
        (show coordDistance (o₀ i) (o i) + coordDistance (o i) (v i) ≤ n by
          have h := cornerDist ho i
          omega)
      exact (coordDistance_le_iff_offset _ _ thin).mp dist
    intro e he i
    let b : Bond L := ⟨e,rawComponent_legal fill part e he⟩
    have hb : b ∈ readBondSupport C := (mem_readBondSupport _ _).mpr he
    exact ⟨inside (fromRoot b hb).1 i,inside (fromRoot b hb).2 i⟩
  have bdLocal (e : Edge (Fin L)) (he : e ∈ (boundaryFace f).support) : localized B e.shape := by
    let v : Vertex L := fun i => (e.shape i).1
    let z : Vertex L := fun i => (e.shape i).2
    have cv : corner f.shape v := boundary_corners f he v (fun _ => .inl rfl)
    have cz : corner f.shape z := boundary_corners f he z (fun _ => .inr rfl)
    intro i
    exact ⟨(coordDistance_le_iff_offset _ _ thin).mp ((cornerDist cv i).trans hn),
      (coordDistance_le_iff_offset _ _ thin).mp ((cornerDist cz i).trans hn)⟩
  have oldChain (e : Edge (Fin L)) (he : e ∈ (faceIncidentRawChain u f).support) : localized B e.shape := by
    rw [faceIncidentRawChain_support] at he
    obtain ⟨C,hC,mem⟩ := Finset.mem_biUnion.mp he
    exact coveredOld C hC e mem
  refine ⟨B,coveredOld,?_⟩
  intro C hC e he
  have em : e ∈ (faceIncidentRawChain (selectedRawSyndrome a.kind (updateSyndrome hL a s)) f).support := by
    rw [faceIncidentRawChain_support]
    exact Finset.mem_biUnion.mpr ⟨C,hC,he⟩
  rw [selectedRawSyndrome_update,faceIncidentRawChain_update] at em
  rcases Finset.mem_union.mp (Finsupp.support_add em) with old | new
  · exact oldChain e old
  · exact bdLocal e new

theorem canonicalR1B_increment_zero_of_no_critical_arm (hL : 5 ≤ L) (large : 16 ≤ L)
    (s : Syndrome (L := L)) (a : SingleFaceLabel L) (no : ¬criticalLabelArm hL a s) :
    sectionIncrement hL (correctionRepresentative hL (canonicalR1BFullData hL)) s a = 0 := by
  obtain ⟨B,before,after⟩ := critical_incident_short_boxes_of_no_arm hL large s a no
  exact canonicalR1B_increment_zero_of_incident_short_boxes hL s a
    (fun C hC => ⟨B,before C hC⟩) (fun C hC => ⟨B,after C hC⟩)

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.RelayCriticalArmLocality

-- P1 SOURCE PaperA.RelayCriticalProtectionAtPlusBox block
/-
module

public import PaperA.RelayCriticalPlusCenters
public import PaperA.RelayCriticalProtectionAtPair

/-! The two coordinate boxes in the critical-protection proof are separated
on the periodic lattice. Their plus-boundary center magnetization bound
is the external input to the cold-side protection estimate. -/

@[expose] public section
namespace PaperA.CompletePauliLift
noncomputable section
open scoped Classical NNReal Fin.NatCast Matrix
open Matrix PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus
open PaperA.Ising.StaticWinding PaperA.ThermalFrame PaperA.ThermalFrameBridge PaperA.ThermalDynamics
open PaperA.NativePauli PaperA.NativeCheckAlgebra PaperA.NativeDavies PaperA.DiamondNorm
open PaperA.Relay.Current

variable {L : ℕ} [NeZero L]

def criticalBoxRadius (L : ℕ) : ℕ := L / 16 / 3

def criticalBoxPartner (L : ℕ) [NeZero L] : Vertex L :=
  axialDisplacement (0 : Axis) ((2 * (L / 16) : ℕ) : Fin L)

def criticalBoxCenter (u : Vertex L) : ↥(supBall u (criticalBoxRadius L)) :=
  ⟨u,mem_supBall.mpr fun i => by rw [coordDistance_self]; exact Nat.zero_le _⟩

def criticalBoxPlus (K : ℝ≥0) (u : Vertex L) : ℝ :=
  conditionalCenterMean (graph L) (supBall u (criticalBoxRadius L))
    (fun _ => (K : ℝ)) (criticalBoxCenter u) 0

private theorem critical_box_gap (large : 16 ≤ L) :
    coordDistance ((0 : Vertex L) 0) (criticalBoxPartner L 0) = 2 * (L / 16) := by
  let d := 2 * (L / 16)
  have hlo : 0 < d := by dsimp [d]; omega
  have hhi : 2*d < L := by dsimp [d]; omega
  have val : (d : Fin L).val = d := by rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
  have hn : (d : Fin L) ≠ 0 := by
    intro h
    rw [h,Fin.val_zero] at val
    omega
  change coordDistance (0 : Fin L) (Function.update (0 : Vertex L) (0 : Axis) (d : Fin L) (0 : Axis)) = d
  rw [Function.update_self,coordDistance,sub_zero,cycleNorm,Fin.val_neg,if_neg hn,val]
  exact min_eq_left (by omega)

private theorem critical_boxes_separation (large : 16 ≤ L)
    {x y : Vertex L} (hx : x ∈ supBall 0 (criticalBoxRadius L))
    (hy : y ∈ supBall (criticalBoxPartner L) (criticalBoxRadius L)) :
    ¬ coordDistance (x 0) (y 0) ≤ 1 := by
  intro hStep
  have h1 := mem_supBall.mp hx (0 : Axis)
  have h2 := mem_supBall.mp hy (0 : Axis)
  rw [coordDistance_symm] at h2
  have h3 := coordDistance_triangle ((0 : Vertex L) 0) (x 0) (criticalBoxPartner L 0)
  have h4 := coordDistance_triangle (x 0) (y 0) (criticalBoxPartner L 0)
  rw [critical_box_gap large] at h3
  unfold criticalBoxRadius at h1 h2
  omega

theorem criticalAxialPair_le_plus_centers (large : 16 ≤ L) (K : ℝ≥0) :
    criticalAxialPair L K ≤ criticalBoxPlus K (0 : Vertex L) *
      criticalBoxPlus K (criticalBoxPartner L) := by
  have hD : Disjoint (supBall (0 : Vertex L) (criticalBoxRadius L))
      (supBall (criticalBoxPartner L) (criticalBoxRadius L)) := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact critical_boxes_separation large hu hv (by simp)
  have hb (e : Bond L) :
      coordDistance ((graph L).src e 0) ((graph L).dst e 0) ≤ 1 := by
    rcases bond_coord_step e (0 : Axis) with he | he
    · simp [he]
    · exact coordDistance_of_neighbor (by omega) he
  have h := isingCorrelation_abs_le_plus_centers (graph L) _ _ (fun _ => (K : ℝ))
    (fun _ => K.property) (criticalBoxCenter (0 : Vertex L)) (criticalBoxCenter (criticalBoxPartner L))
    hD (fun e he hv => critical_boxes_separation large he hv (hb e))
    (fun e he hv => critical_boxes_separation large he hv (by rw [coordDistance_symm]; exact hb e))
  exact (le_abs_self _).trans h

private theorem criticalBoxPlus_nonneg (K : ℝ≥0) (u : Vertex L) :
    0 ≤ criticalBoxPlus K u := by
  exact (abs_nonneg _).trans
    (abs_conditionalCenterMean_le_plus (graph L) _ _ (fun _ => K.property) (criticalBoxCenter u) 0)

omit [NeZero L] in
private theorem critical_box_log_ratio (large : 96 ≤ L) :
    Real.sqrt ((Real.log (criticalBoxRadius L : ℝ))^5) / (criticalBoxRadius L : ℝ) ≤
      96 * Real.sqrt ((Real.log L)^5) / (L : ℝ) := by
  let r := criticalBoxRadius L
  have hr : 1 ≤ r := by dsimp [r,criticalBoxRadius]; omega
  have hrL : r ≤ L := by dsimp [r,criticalBoxRadius]; omega
  have hLr : L ≤ 96*r := by dsimp [r,criticalBoxRadius]; omega
  have hrR : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hLR : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hLogr : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (by exact_mod_cast hr)
  have hLog : Real.log (r : ℝ) ≤ Real.log (L : ℝ) := Real.log_le_log hrR (by exact_mod_cast hrL)
  have hSqrt := Real.sqrt_le_sqrt (pow_le_pow_left₀ hLogr hLog 5)
  change Real.sqrt ((Real.log (r : ℝ))^5) / (r : ℝ) ≤ 96*Real.sqrt ((Real.log L)^5)/(L : ℝ)
  apply (div_le_div_iff₀ hrR hLR).mpr
  refine (mul_le_mul_of_nonneg_right hSqrt hLR.le).trans ?_
  have hScale : (L : ℝ) ≤ 96*(r : ℝ) := by exact_mod_cast hLr
  calc
    _ ≤ Real.sqrt ((Real.log L)^5) * (96*(r : ℝ)) :=
      mul_le_mul_of_nonneg_left hScale (Real.sqrt_nonneg _)
    _ = _ := by ring

/-- A radius-dependent plus-boundary cap gives the squared logarithmic
estimate at the true axial displacement, including the integer floors. -/
theorem criticalAxialPair_le_of_plus_box_cap (large : 96 ≤ L) (K : ℝ≥0) {A : ℝ}
    (hA : 0 ≤ A)
    (plusCap : ∀ u : Vertex L, criticalBoxPlus K u ≤
      A * Real.sqrt ((Real.log (criticalBoxRadius L : ℝ))^5) / (criticalBoxRadius L : ℝ)) :
    criticalAxialPair L K ≤ (96*A)^2 * (Real.log L)^5 / (L : ℝ)^2 := by
  have hBound (u : Vertex L) : criticalBoxPlus K u ≤
      96*A*Real.sqrt ((Real.log L)^5) / (L : ℝ) := by
    refine (plusCap u).trans ?_
    have h := mul_le_mul_of_nonneg_left (critical_box_log_ratio large) hA
    simpa only [← mul_div_assoc,← mul_assoc,mul_comm A (96 : ℝ)] using h
  have hLog : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ L by omega))
  calc
    _ ≤ criticalBoxPlus K (0 : Vertex L) * criticalBoxPlus K (criticalBoxPartner L) :=
      criticalAxialPair_le_plus_centers (by omega) K
    _ ≤ (96*A*Real.sqrt ((Real.log L)^5) / (L : ℝ))^2 := by
      rw [pow_two]
      exact mul_le_mul (hBound _) (hBound _) (criticalBoxPlus_nonneg _ _)
        ((criticalBoxPlus_nonneg _ _).trans (hBound (0 : Vertex L)))
    _ = _ := by rw [div_pow,mul_pow,Real.sq_sqrt (pow_nonneg hLog _)]

/-- Critical protection from the plus-boundary center magnetization
estimate on the embedded boxes of radius floor(floor(L/16)/3). -/
theorem native_critical_protection_of_plus_box_cap (hL : 5 ≤ L) (large : 96 ≤ L)
    {w : ℝ} {Kc : ℝ≥0} (hK : 0 < (Kc : ℝ)) (cold : -Real.log (Real.tanh (Kc : ℝ)) ≤ w)
    (rates : SingleFaceKMSRates (L := L)) (HLS : NativeOperator L)
    (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : nativeSyndromeProjector hL zeroSyndrome * V = V)
    (A : ℝ) (hA : 0 ≤ A)
    (plusCap : ∀ u : Vertex L, criticalBoxPlus Kc u ≤
      A * Real.sqrt ((Real.log (criticalBoxRadius L : ℝ))^5) / (criticalBoxRadius L : ℝ))
    (t : ℝ) (ht : 0 ≤ t) :
    let R := canonicalR1BFullData hL
    let W := (fun _ : Edge (Fin L) => w)
    let E := encodedEvolution hL W W rates.rate HLS R V t
    let cap := min 2 ((12288*(96*A)^2)*rates.gamma0*t*(L : ℝ)^2*(Real.log L)^5)
    diamondNorm (E - thermalEncoder hL R W W V) ≤ cap ∧
      diamondNorm ((nativePrescribedRecovery hL R V hV hCode).val.comp E - LinearMap.id) ≤ cap := by
  exact native_critical_protection_of_critical_pair hL (by omega) hK cold rates HLS ha hs
    V hV hCode ((96*A)^2) (criticalAxialPair_le_of_plus_box_cap large Kc hA plusCap) t ht

end
end PaperA.CompletePauliLift


-/
-- P1 END PaperA.RelayCriticalProtectionAtPlusBox

-- P1 SOURCE PaperA.RelayCylinderMaskLocality block
/-
module

public import PaperA.RelayFramedNativeSweep
public import PaperA.RelayPhysicalCylinderGeometry
public import PaperA.ProductChainRetraction
public import PaperA.PauliSlabFilling
public import PaperA.RelayMarkedStages

/-! Every prefix of the framed native scan stays inside its transverse
box, including prefixes that end at an idle slot. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical BigOperators Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid Tile
open PaperA.FK PaperA.FK.Torus PaperA.FK.Torus.IsingGeometry PaperA.Ising PaperA.Ising.Torus
open PaperA.PauliSlabFilling PaperA.Relay.Tube PaperA.Relay.Marked

variable {L : ℕ} [NeZero L]

def cylinderProduct (B : Fin 3 → Arc L) : Axis → Option (Arc L) :=
  Fin.cons none (fun i => some (B i))

theorem insideCylinderProduct (B : Fin 3 → Arc L) (w : Grid.Word L 4) :
    insideProduct (cylinderProduct B) w ↔ insideWord B w.2 := by
  obtain ⟨a,b,c,e,⟨⟩⟩ := w
  change (True ∧ (insideTile (B 0) b ∧ insideTile (B 1) c ∧ insideTile (B 2) e ∧ True)) ↔
    (insideTile (B 0) b ∧ insideTile (B 1) c ∧ insideTile (B 2) e ∧ True)
  exact ⟨And.right,fun h => ⟨trivial,h⟩⟩

theorem cylinderProduct_boundary (B : Fin 3 → Arc L) (q : ℕ)
    {C : Chain (Grid.Word L 4)} (localC : C ∈ productChains (cylinderProduct B) (q+1)) :
    d 4 C ∈ productChains (cylinderProduct B) q := by
  have hg : C ∈ grade (q+1) := fun _ h => (localC h).2
  have cap := productRetraction_mem (cylinderProduct B) (d_grade hg)
  rwa [← d_productRetraction,productRetraction_eq_of_mem _ localC] at cap

theorem frameBondWord_endpoints_in_cylinder (hL : 5 ≤ L) (f : Equiv.Perm Axis) (B : Fin 3 → Arc L) (e : Bond L)
    (localTail : insideWord B (frameBondWord f e).2) :
    Inside (graph L) (cylinderVertexRegion f B) e := by
  have inside := (insideCylinderProduct B _).mpr localTail
  have indexed : ∀ i, insideAxis (cylinderProduct B i) (tiles (frameBondWord f e) i) := by
    rw [← four_tiles (frameBondWord f e),insideProduct_four_iff] at inside
    exact inside
  have anchors (i : Fin 3) : (B i).contains ((bondAnchor e).2 (f i.succ)) ∧
      (B i).contains (forwardVertex (bondAnchor e).1 (bondAnchor e).2 (f i.succ)) := by
    have h := indexed i.succ
    change insideTile (B i) (tiles (frameBondWord f e) i.succ) at h
    rw [frameBondWord_tiles hL] at h
    by_cases active : f i.succ = (bondAnchor e).1
    · rw [ite_eq_left active] at h
      let a := (bondAnchor e).2 (f i.succ)
      have hw : (a - (B i).start).val + 1 ≤ (B i).width := h
      have right : (a + 1 - (B i).start).val ≤ (B i).width := by
        have span := (B i).width_lt
        rw [show a+1-(B i).start = (a-(B i).start)+1 by abel,
          Fin.val_add_one_of_lt' (by omega)]
        exact hw
      constructor
      · change (a - (B i).start).val ≤ (B i).width
        omega
      · change (forwardVertex (bondAnchor e).1 (bondAnchor e).2 (f i.succ) -
          (B i).start).val ≤ (B i).width
        rw [← active,forwardVertex,Function.update_self]
        exact right
    · rw [ite_eq_right active] at h
      refine ⟨h,?_⟩
      rw [forwardVertex,Function.update_of_ne active]
      exact h
  have left : (bondAnchor e).2 ∈ cylinderVertexRegion f B := fun i => (anchors i).1
  have right : forwardVertex (bondAnchor e).1 (bondAnchor e).2 ∈ cylinderVertexRegion f B := fun i => (anchors i).2
  have eq := graph_endpoints_bondOfAnchor hL (bondAnchor e).1 (bondAnchor e).2
  have inv : bondOfAnchor hL (bondAnchor e).1 (bondAnchor e).2 = e := bondOfAnchor_bondAnchor hL e
  rw [inv,← forwardVertex_eq] at eq
  rcases ordered_or_swapped_of_pair_eq eq with ⟨a,b⟩ | ⟨a,b⟩
  · exact ⟨a.symm ▸ left,b.symm ▸ right⟩
  · exact ⟨a.symm ▸ right,b.symm ▸ left⟩

variable {o p : Fin L} {j k : ℕ} {hj : j < L} {hk : k < L} {tail : Fin 1 → Arc L}
  {E : Chain (Grid.Word L 4)} {S : Fin L → Chain (Grid.Word L 3)} {H : ℕ}

omit [NeZero L] in
private theorem chain_sum_mem (G : Submodule (ZMod 2) (Chain (Grid.Word L 4)))
    (bs : List (Chain (Grid.Word L 4))) (mem : ∀ F ∈ bs, F ∈ G) : bs.sum ∈ G := by
  induction bs with
  | nil => exact G.zero_mem
  | cons F bs ih =>
    exact G.add_mem (mem F List.mem_cons_self) (ih (fun _ hw => mem _ (List.mem_cons_of_mem _ hw)))

theorem CylinderSweepInput.batch_in_product (input : CylinderSweepInput o p j k hj hk tail E S H)
    (x : Fin L) {F : Chain (Grid.Word L 4)} (mem : F ∈ cylinderLayerBatches o p j k E S x) :
    F ∈ productChains (cylinderProduct (leadingArc o j hj (leadingArc p k hk tail))) 2 := by
  intro w hw
  have loc := (input.layer_local_and_size x).1 F mem w hw
  exact ⟨(insideCylinderProduct _ _).mpr loc.2,loc.1⟩

theorem CylinderSweepInput.completed_in_product (input : CylinderSweepInput o p j k hj hk tail E S H)
    (o₀ : Fin L) (r : ℕ) :
    completedCylinder o₀ o p j k E S r ∈
      productChains (cylinderProduct (leadingArc o j hj (leadingArc p k hk tail))) 2 := by
  unfold completedCylinder
  exact Submodule.sum_mem _ (fun x _ => chain_sum_mem _ _ (fun _ hw => input.batch_in_product _ hw))

theorem CylinderSweepInput.native_prefix_in_product (input : CylinderSweepInput o p j k hj hk tail E S H)
    (hL : 5 ≤ L) (origin : Vertex L) (o₀ : Fin L) (t : ℕ) :
    recode faceKey (faceWordChain ((cylinderFaceWord origin o₀ o p j k E S).take t)) ∈
      productChains (cylinderProduct (leadingArc o j hj (leadingArc p k hk tail))) 2 := by
  let w := cylinderLayerWord origin o₀ o p j k E S
  rcases concatFaceLayers_prefix_chain L L w t with full | ⟨r,_,q,parts⟩
  · change faceWordChain ((cylinderFaceWord origin o₀ o p j k E S).take t) =
      faceWordChain (cylinderFaceWord origin o₀ o p j k E S) at full
    rw [full,cylinderFaceWord,input.layers_word_lift hL origin o₀ L]
    exact input.completed_in_product o₀ L
  · change faceWordChain ((cylinderFaceWord origin o₀ o p j k E S).take t) =
      faceWordChain (concatFaceLayers r L w) + faceWordChain ((w r).take q) at parts
    rw [parts,map_add,input.layers_word_lift hL origin o₀ r]
    apply Submodule.add_mem _ (input.completed_in_product o₀ r)
    let x := o₀+(r : Fin L)
    let bs := cylinderLayerBatches o p j k E S x
    let M := productChains (cylinderProduct (leadingArc o j hj (leadingArc p k hk tail))) 2
    have deg : ∀ F ∈ bs, ∀ a ∈ F.support, degree a = 2 := fun F hF a ha =>
      ((input.layer_local_and_size x).1 F hF a ha).1
    change recode faceKey (faceWordChain ((serializeBatches origin bs).take q)) ∈ M
    rcases serializeBatches_prefix_lift hL origin bs deg q with all | ⟨i,hi,F,sub,first⟩
    · rw [all]
      exact chain_sum_mem _ _ (fun _ hm => input.batch_in_product x hm)
    · rw [first]
      refine Submodule.add_mem _ (chain_sum_mem _ _ (fun _ hm => input.batch_in_product x (List.mem_of_mem_take hm))) ?_
      intro a ha
      exact (input.batch_in_product x (List.getElem_mem hi)) (sub ha)

theorem framedCylinderFaceWord_inside (hL : 5 ≤ L) (frame : Equiv.Perm Axis) (origin : Vertex L) (o₀ : Fin L)
    (A : Finset (Bond L)) (input : CylinderSweepInput o p j k hj hk tail (framedMaskChain frame A) S H)
    (t : ℕ) :
    let w := framedCylinderFaceWord frame origin o₀ o p j k A S
    ∀ e ∈ faceWordMask (w.take t),
      Inside (graph L) (cylinderVertexRegion frame (leadingArc o j hj (leadingArc p k hk tail))) e := by
  intro w e he
  have mem := input.native_prefix_in_product hL (origin ∘ frame) o₀ t
  have boundary := cylinderProduct_boundary _ 1 mem
  change d 4 (recode faceKey (faceWordChain ((cylinderFaceWord (origin ∘ frame) o₀ o p j k
    (framedMaskChain frame A) S).take t))) ∈ _ at boundary
  rw [← framedRelabeledPrefix hL frame] at boundary
  have present : frameBondWord frame e ∈ (framedMaskChain frame (faceWordMask (w.take t))).support := by
    rw [framedMaskChain_support hL frame]
    exact Finset.mem_map.mpr ⟨e,he,rfl⟩
  exact frameBondWord_endpoints_in_cylinder hL frame _ _
    ((insideCylinderProduct _ _).mp (boundary present).1)

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayCylinderMaskLocality

-- P1 SOURCE PaperA.RelayDeletionTelescoping block
/-
module

public import PaperA.RelayPairDeletion

/-! Sum the one-edge log-ratio costs over two finite blocks. The proof
uses only products and ratios of positive partition functions. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators

variable {E : Type*} [DecidableEq E]

def insertionRatio (Z : Finset E → ℝ) (e : E) (A : Finset E) : ℝ :=
  Z (insert e A) / Z A

theorem insertionRatio_le_of_block (Z : Finset E → ℝ) {δ : ℝ} {a : E} {A B : Finset E}
    (ha : a ∉ A ∪ B) (ab : Disjoint A B)
    (atom : ∀ b ∈ B, ∀ T, a ∉ T → b ∉ T →
      insertionRatio Z a (insert b T) ≤ Real.exp δ * insertionRatio Z a T) :
    insertionRatio Z a (A ∪ B) ≤ Real.exp ((B.card : ℝ) * δ) * insertionRatio Z a A := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert b S hb ih =>
    have aOutside : a ∉ A ∪ S := fun ha' =>
      ha (Finset.mem_union.mpr ((Finset.mem_union.mp ha').imp id Finset.mem_insert_of_mem))
    have no_bA : b ∉ A := fun h => Finset.disjoint_left.mp ab h (Finset.mem_insert_self _ _)
    have bOutside : b ∉ A ∪ S := by simp [no_bA,hb]
    have disj : Disjoint A S := ab.mono_right (Finset.subset_insert _ _)
    have subAtom (t : E) (ht : t ∈ S) := atom t (Finset.mem_insert_of_mem ht)
    have first := atom b (Finset.mem_insert_self _ _) (A ∪ S) aOutside bOutside
    rw [Finset.union_insert,Finset.card_insert_of_notMem hb,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
      Real.exp_add]
    calc
      _ ≤ Real.exp δ * insertionRatio Z a (A ∪ S) := first
      _ ≤ Real.exp δ * (Real.exp ((S.card : ℝ) * δ) * insertionRatio Z a A) :=
        mul_le_mul_of_nonneg_left (ih aOutside disj subAtom) (Real.exp_pos _).le
      _ = _ := by ring

theorem deletionRectangle_le_of_local_ratios (Z : Finset E → ℝ) (positive : ∀ A, 0 < Z A)
    (A B : Finset E) (apart : Disjoint A B) (δ : ℝ)
    (atom : ∀ a ∈ A, ∀ b ∈ B, ∀ T, a ∉ T → b ∉ T →
      insertionRatio Z a (insert b T) ≤ Real.exp δ * insertionRatio Z a T) :
    Z (A ∪ B) / Z A ≤ Real.exp ((A.card : ℝ) * B.card * δ) * (Z B / Z ∅) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have notB : a ∉ B := fun h => Finset.disjoint_left.mp apart (Finset.mem_insert_self _ _) h
    have notAB : a ∉ S ∪ B := by simp [ha,notB]
    have disj : Disjoint S B := apart.mono_left (Finset.subset_insert _ _)
    have one := insertionRatio_le_of_block Z notAB disj (atom a (Finset.mem_insert_self _ _))
    have prev := ih disj (fun b hb => atom b (Finset.mem_insert_of_mem hb))
    have nonneg : 0 ≤ insertionRatio Z a (S ∪ B) := div_nonneg (positive _).le (positive _).le
    have identity : Z (insert a (S ∪ B)) / Z (insert a S) =
        insertionRatio Z a (S ∪ B) * (Z (S ∪ B) / Z S) / insertionRatio Z a S := by
      unfold insertionRatio
      field_simp [(positive (S ∪ B)).ne',(positive S).ne',(positive (insert a S)).ne']
    rw [Finset.insert_union,identity]
    have denom : 0 < insertionRatio Z a S := div_pos (positive _) (positive _)
    apply (div_le_iff₀ denom).mpr
    have hZ : 0 ≤ Z B / Z ∅ := div_nonneg (positive _).le (positive _).le
    rw [Finset.card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one,add_mul,add_mul,one_mul,Real.exp_add]
    calc
      _ ≤ insertionRatio Z a (S ∪ B) * (Real.exp ((S.card : ℝ) * B.card * δ) * (Z B / Z ∅)) :=
        mul_le_mul_of_nonneg_left prev nonneg
      _ ≤ (Real.exp ((B.card : ℝ) * δ) * insertionRatio Z a S) *
          (Real.exp ((S.card : ℝ) * B.card * δ) * (Z B / Z ∅)) :=
        mul_le_mul_of_nonneg_right one (mul_nonneg (Real.exp_pos _).le hZ)
      _ = _ := by ring

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayDeletionTelescoping

-- P1 SOURCE PaperA.RelayDensity block
/-
module

public import PaperA.RelayExchange
public import PaperA.RelayGoodSchedule
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Fixed-slot reconstruction and the finite marginal comparison. The
geometric scan supplies its mask and the bound on edges outside the exchange. -/

@[expose] public section
namespace PaperA.Relay.Density
noncomputable section
open scoped Classical BigOperators symmDiff
open PaperA.Relay.Exchange PaperA.FiniteBadEvents

variable {E I : Type*}

abbrev Tuple (E I : Type*) := Finset E × (I → Finset E)

/-- Use the same mask on the physical coordinate and the selected partner.
The map on the other partners is the identity. -/
def slot (j : I) (mask : Finset E → Finset E) (t : Tuple E I) : Tuple E I :=
  let pair := toggle mask (t.1,t.2 j)
  (pair.1,Function.update t.2 j pair.2)

theorem slot_involutive (j : I) (mask : Finset E → Finset E) :
    Function.Involutive (slot j mask) := by
  intro t
  have pairAgain :
      ((slot j mask t).1,(slot j mask t).2 j) = toggle mask (t.1,t.2 j) := by
    simp [slot]
  have pair := toggle_involutive mask (t.1,t.2 j)
  apply Prod.ext
  · change (toggle mask ((slot j mask t).1,(slot j mask t).2 j)).1 = t.1
    rw [pairAgain,pair]
  · funext i
    by_cases h : i = j
    · subst i
      simpa only [slot,Function.update_self] using congrArg Prod.snd pair
    · simp [slot,Function.update_of_ne h]

def applyPrefix (steps : List (I × (Finset E → Finset E))) (t : Tuple E I) : Tuple E I :=
  steps.foldl (fun u step => slot step.1 step.2 u) t

theorem prefix_injective (steps : List (I × (Finset E → Finset E))) :
    Function.Injective (applyPrefix steps) := by
  induction steps with
  | nil => exact fun _ _ h => h
  | cons step steps ih =>
    exact ih.comp (slot_involutive step.1 step.2).injective

theorem fixed_slot_injective (steps : List (I × (Finset E → Finset E)))
    (j : I) (mask : Finset E → Finset E) :
    Function.Injective (slot j mask ∘ applyPrefix steps) :=
  (slot_involutive j mask).injective.comp (prefix_injective steps)

theorem count_penalty [Fintype E] (X Y D : Finset E) :
    ((X ∆ D).card : ℤ) + (Y ∆ D).card - X.card - Y.card =
      2 * ((D \ (X ∪ Y)).card : ℤ) - 2 * (D ∩ X ∩ Y).card := by
  let indicator (A : Finset E) (e : E) : ℤ := if e ∈ A then 1 else 0
  have cardSum (A : Finset E) : (A.card : ℤ) = ∑ e, indicator A e := by
    unfold indicator
    rw [← Finset.sum_filter]
    have eqn : (Finset.univ.filter fun e => e ∈ A) = A := by ext e; simp
    rw [eqn]
    simp
  simp only [cardSum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hx : e ∈ X <;> by_cases hy : e ∈ Y <;> by_cases hd : e ∈ D <;>
    norm_num [indicator,Finset.mem_symmDiff,Finset.mem_sdiff,Finset.mem_union,Finset.mem_inter,hx,hy,hd]

def pairWeight (w : ℝ) (P : Finset E × Finset E) : ℝ :=
  Real.exp (-w * ((P.1.card : ℝ) + P.2.card))

theorem pair_weight_ratio [Fintype E] (w : ℝ) (X Y D : Finset E) :
    pairWeight w (X ∆ D,Y ∆ D) / pairWeight w (X,Y) =
      Real.exp (-w * (2 * ((D \ (X ∪ Y)).card : ℝ) - 2 * (D ∩ X ∩ Y).card)) := by
  have hc : ((X ∆ D).card : ℝ) + (Y ∆ D).card - X.card - Y.card =
      2 * ((D \ (X ∪ Y)).card : ℝ) - 2 * (D ∩ X ∩ Y).card := by
    exact_mod_cast count_penalty X Y D
  rw [pairWeight,pairWeight,← Real.exp_sub]
  congr 1
  calc
    _ = -w * (((X ∆ D).card : ℝ) + (Y ∆ D).card - X.card - Y.card) := by ring
    _ = _ := by rw [hc]

theorem pair_weight_lower [Fintype E] {w : ℝ} (hw : 0 ≤ w) (X Y D A : Finset E)
    (hA : A ⊆ X ∆ Y) :
    Real.exp (-2 * w * (D \ A).card) * pairWeight w (X,Y) ≤ pairWeight w (X ∆ D,Y ∆ D) := by
  have sub : D \ (X ∪ Y) ⊆ D \ A := by
    intro e he
    obtain ⟨hd,hxy⟩ := Finset.mem_sdiff.mp he
    refine Finset.mem_sdiff.mpr ⟨hd, fun h => hxy ?_⟩
    exact (Finset.mem_symmDiff.mp (hA h)).elim
      (fun z => Finset.mem_union.mpr (.inl z.1)) (fun z => Finset.mem_union.mpr (.inr z.1))
  have hc : ((D \ (X ∪ Y)).card : ℝ) ≤ (D \ A).card :=
    Nat.cast_le.mpr (Finset.card_le_card sub)
  have hn : (0 : ℝ) ≤ (D ∩ X ∩ Y).card := by positivity
  have hcard : (2 * ((D \ (X ∪ Y)).card : ℝ) - 2 * (D ∩ X ∩ Y).card) ≤
      2 * (D \ A).card := by linarith
  have pos : 0 < pairWeight w (X,Y) := Real.exp_pos _
  apply (le_div_iff₀ pos).mp
  rw [pair_weight_ratio]
  apply Real.exp_le_exp.mpr
  convert mul_le_mul_of_nonpos_left hcard (neg_nonpos.mpr hw) using 1
  ring

variable {Ω σ τ : Type*} [Fintype Ω] [Fintype σ] [Fintype τ] [Fintype I]

theorem finite_product_marginal (m : σ → ℝ) (p : I → τ → ℝ)
    (allowed : I → τ → Prop) (s : σ) :
    eventMass (fun t : σ × (I → τ) => m t.1 * ∏ j, p j (t.2 j))
      (fun t => t.1 = s ∧ ∀ j, allowed j (t.2 j)) =
      m s * ∏ j, eventMass (p j) (allowed j) := by
  unfold eventMass
  rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
  · have step (a : I → τ) :
        (if s = s ∧ ∀ j, allowed j (a j) then m s * ∏ j, p j (a j) else 0) =
          m s * ∏ j, if allowed j (a j) then p j (a j) else 0 := by
      by_cases good : ∀ j, allowed j (a j)
      · simp [good]
      · obtain ⟨j,hj⟩ := not_forall.mp good
        have zero : (∏ k : I, if allowed k (a k) then p k (a k) else 0) = 0 := by
          apply Finset.prod_eq_zero (Finset.mem_univ j)
          exact ite_eq_right hj
        simp [zero,good]
    calc
      _ = ∑ a : I → τ, m s * ∏ j, if allowed j (a j) then p j (a j) else 0 :=
        Finset.sum_congr rfl fun a _ => by
          by_cases h : ∀ j, allowed j (a j)
          · simpa only [h,eq_self,and_self,ite_true] using step a
          · simpa only [h,and_false,ite_false] using step a
      _ = _ := by
        rw [← Finset.mul_sum]
        congr 1
        simpa using Finset.sum_prod_piFinset (ι := I) (Finset.univ : Finset τ)
          (fun j k => if allowed j k then p j k else 0)
  · intro j _ hj
    simp [hj]
  · exact fun h => (h (Finset.mem_univ s)).elim

/-- Density of the first coordinate in a fixed-slot image after conditioning.
The output factors can be bounded independently, with the input law paid
only once through the weight correction and conditioning denominator. -/
theorem conditioned_marginal_le (μ : Ω → ℝ)
    (D : Ω → Prop) (T : Ω → σ × (I → τ)) (s : σ)
    (m : σ → ℝ) (p : I → τ → ℝ) (hm : ∀ u, 0 ≤ m u) (hp : ∀ j z, 0 ≤ p j z)
    (allowed : I → τ → Prop) (κ : ℝ) (hκ : 0 ≤ κ) (norm : 0 < eventMass μ D)
    (inj : Function.Injective T)
    (weight : ∀ ω, D ω → μ ω ≤ κ * (m (T ω).1 * ∏ j, p j ((T ω).2 j)))
    (types : ∀ ω, D ω → (T ω).1 = s → ∀ j, allowed j ((T ω).2 j)) :
    eventMass μ (fun ω => D ω ∧ (T ω).1 = s) / eventMass μ D ≤
      (κ * (∏ j, eventMass (p j) (allowed j)) / eventMass μ D) * m s := by
  let A := Finset.univ.filter (fun ω => D ω ∧ (T ω).1 = s)
  let B := Finset.univ.filter (fun t : σ × (I → τ) => t.1 = s ∧ ∀ j, allowed j (t.2 j))
  let ν (t : σ × (I → τ)) := m t.1 * ∏ j, p j (t.2 j)
  have massA : eventMass μ (fun ω => D ω ∧ (T ω).1 = s) = ∑ ω ∈ A, μ ω := by
    unfold eventMass A
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro ω _
    by_cases h : D ω ∧ (T ω).1 = s <;> simp [h]
  have massB : (∑ t ∈ B, ν t) = eventMass ν (fun t => t.1 = s ∧ ∀ j, allowed j (t.2 j)) := by
    unfold eventMass B
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro t _
    by_cases h : t.1 = s ∧ ∀ j, allowed j (t.2 j) <;> simp [h]
  have sub : A.image T ⊆ B := by
    intro t ht
    obtain ⟨ω,hω,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hd,hs⟩ := (Finset.mem_filter.mp hω).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs,types ω hd hs⟩
  have hmass : eventMass μ (fun ω => D ω ∧ (T ω).1 = s) ≤
      κ * (m s * ∏ j, eventMass (p j) (allowed j)) := by
    calc
      _ = ∑ ω ∈ A, μ ω := massA
      _ ≤ ∑ ω ∈ A, κ * ν (T ω) := by
        apply Finset.sum_le_sum
        exact fun ω hω => weight ω (Finset.mem_filter.mp hω).2.1
      _ = ∑ t ∈ A.image T, κ * ν t :=
        (Finset.sum_image (s := A) (f := fun t => κ * ν t) inj.injOn).symm
      _ ≤ ∑ t ∈ B, κ * ν t := by
        apply Finset.sum_le_sum_of_subset_of_nonneg sub
        exact fun t _ _ => mul_nonneg hκ (mul_nonneg (hm _) (Finset.prod_nonneg fun j _ => hp j _))
      _ = κ * (m s * ∏ j, eventMass (p j) (allowed j)) := by
        rw [← Finset.mul_sum,massB,finite_product_marginal m p allowed s]
  convert div_le_div_of_nonneg_right hmass norm.le using 1
  ring

/-- Cancel the type masses common to a fixed-slot partner bound and the
unconditioned type restriction. -/
theorem cancel_partner_mass {Z C P mass factor : ℝ} (hZ : 0 < Z)
    (hfactor : 0 ≤ factor) (hD : P ≤ C * Z) (hMass : mass ≤ factor * P) :
    mass / Z ≤ C * factor := by
  apply (div_le_iff₀ hZ).mpr
  calc
    mass ≤ factor * P := hMass
    _ ≤ factor * (C * Z) := mul_le_mul_of_nonneg_left hD hfactor
    _ = _ := by ring

theorem endpoint_density_le {Z C pN P partners m : ℝ} (hZ : 0 < Z)
    (hm : 0 ≤ m) (hD : pN * P ≤ C * Z) (hpartners : partners ≤ pN * P) :
    (partners / Z) * m ≤ C * m := by
  apply mul_le_mul_of_nonneg_right _ hm
  simpa only [mul_one] using cancel_partner_mass hZ (factor := 1) (by norm_num) hD
    (by simpa only [one_mul] using hpartners)

/-- In the relay scan, the only active partner is bounded by the mass of
configurations with a spectator. The other relay partner masses cancel. -/
theorem relay_slot_density_le {Z C κ pN pm Prest N partners m : ℝ} (hZ : 0 < Z)
    (hκ : 0 ≤ κ) (hN : 0 ≤ N) (hm : 0 ≤ m)
    (hpN : 0 < pN) (hpm : 0 < pm)
    (hD : pN * pm * Prest ≤ C * Z) (hpartners : partners ≤ N * Prest) :
    (κ * partners / Z) * m ≤ (C * κ * N / (pN * pm)) * m := by
  apply mul_le_mul_of_nonneg_right _ hm
  have hr : κ * partners ≤ (κ * N / (pN * pm)) * (pN * pm * Prest) := by
    calc
      _ ≤ κ * (N * Prest) := mul_le_mul_of_nonneg_left hpartners hκ
      _ = _ := by field_simp
  have bound := cancel_partner_mass hZ (by positivity) hD hr
  convert bound using 1
  ring

theorem other_slots_le_relay {C κ pN pm N : ℝ} (hC : 0 ≤ C) (hκ : 1 ≤ κ)
    (hpN : 0 < pN) (hpN₁ : pN ≤ 1) (hpm : 0 < pm) (hN : pm ≤ N) :
    C ≤ C * κ * N / (pN * pm) ∧ C / pN ≤ C * κ * N / (pN * pm) ∧
      C * κ / pN ≤ C * κ * N / (pN * pm) := by
  have κpos : 0 ≤ κ := (by norm_num : (0 : ℝ) ≤ 1).trans hκ
  have one : C ≤ C / pN := (le_div_iff₀ hpN).mpr (by nlinarith)
  have two : C / pN ≤ C * κ / pN := div_le_div_of_nonneg_right
    (by simpa using mul_le_mul_of_nonneg_left hκ hC) hpN.le
  have three : C * κ / pN ≤ C * κ * N / (pN * pm) := by
    apply (le_div_iff₀ (mul_pos hpN hpm)).mpr
    have eqn : C * κ / pN * (pN * pm) = C * κ * pm := by field_simp
    rw [eqn]
    exact mul_le_mul_of_nonneg_left hN (mul_nonneg hC κpos)
  exact ⟨one.trans (two.trans three),two.trans three,three⟩

theorem relay_density_of_pair_mass {C κ pN pm N c W : ℝ} (hC : 0 ≤ C) (hκ : 0 ≤ κ)
    (hN : 0 ≤ N) (hc : 0 < c) (hW : 0 < W)
    (hpN : c * W ^ 2 ≤ pN) (hpm : c * W ^ 2 ≤ pm) :
    C * κ * N / (pN * pm) ≤ (C * κ / c ^ 2) * (N / W ^ 4) := by
  have pos : 0 < c * W ^ 2 := by positivity
  have den : (c * W ^ 2) * (c * W ^ 2) ≤ pN * pm :=
    mul_le_mul hpN hpm pos.le (pos.le.trans hpN)
  calc
    _ ≤ C * κ * N / ((c * W ^ 2) * (c * W ^ 2)) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos pos pos) den
    _ = _ := by ring

end
end PaperA.Relay.Density
-/
-- P1 END PaperA.RelayDensity

-- P1 SOURCE PaperA.RelayDensityConditioning block
/-
module

public import PaperA.RelayDensityUniform

/-! Normalize the fixed-slot density with the actual good-schedule event. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical
open PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Cubical PaperA.FiniteBadEvents
open PaperA.Relay.Current PaperA.Relay.Marked PaperA.Relay.Exchange PaperA.Relay.Density

variable {L m : ℕ} [NeZero L] {w C c A : ℝ}

def scheduleLoss (L M r : ℕ) (C c : ℝ) : ℝ :=
  let ratio : ℝ := 257 / (1 / 512)
  individualTail L r C c + cavityTail L r C c * (2 * ratio + M * L * ratio ^ 2)

def scheduleLossConstant (C : ℝ) : ℝ :=
  let K := 32 * C + 256 * C ^ 2
  let ratio : ℝ := 257 / (1 / 512)
  K + K * (2 * ratio + ratio ^ 2)

theorem ColdScale.density_pairs (scale : ColdScale L m w C c A)
    (hw : 0 < w) (hC : 0 ≤ C) (hc : 0 ≤ c) (f : Directions) (a : Vertex L) :
    let lane := laneOfSizes f a scale.sizes
    let x := Real.exp (-w)
    let W := windingWeight x (tube f.long (m + logRadius A L) a) (Pi.single f.long 1)
    lane.PairEstimates x (1 / 512) 257 W := by
  intro lane x W
  let τ := logRadius A L - 1
  have size := scale.sizes
  have cut : 4 * τ + 2 < L := size.room_box
  have room : 2 * τ < L := by omega
  have gap : τ + 2 < 3 * lane.b := size.separation_margin
  have small : 4 * (2 * τ + 1)^4 < L :=
    (boxEdgeBound_mono (Nat.sub_le _ _)).trans_lt size.background_smaller
  have tail : individualTail L (τ + 1) C c ≤ 1 / 32 := by
    rw [show τ + 1 = logRadius A L from scale.radius_eq]
    exact scale.tail_small
  have rect := lane_even_rectangle_upper_from_four_point lane size.torus gap hw hC hc scale.homogeneous_decay
    (fourPointCrossBound_of_nonneg (Real.exp_pos _).le) tail
  exact lane_pair_estimates_from_even_upper lane size.torus (by omega) room small hw hC hc
    scale.homogeneous_decay rect (tail.trans (by norm_num))

theorem ColdScale.density_loss_le (scale : ColdScale L m w C c A)
    (hw : 0 < w) (hC : 0 ≤ C) (hc : 0 ≤ c) (hA : 40 ≤ c * A) (f : Directions) (a : Vertex L) :
    let lane := laneOfSizes f a scale.sizes
    let r := logRadius A L
    let ε := scheduleLoss L lane.M r C c
    (1 - ε) * eventMass (tupleLaw (Real.exp (-w))) (lane.typeAt 0) ≤
      eventMass (tupleLaw (Real.exp (-w))) (lane.densityDomain (r - 1)) ∧
      ε ≤ 3 * scheduleLossConstant C / (L : ℝ) ^ 28 := by
  intro lane r ε
  let x := Real.exp (-w)
  let K := scheduleLossConstant C
  have hn : 5 ≤ L := scale.sizes.torus
  have radius : r - 1 + 1 = logRadius A L := scale.radius_eq
  have lp : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have one : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have len : (lane.M : ℝ) ≤ L := by
    change (stationCount L : ℝ) ≤ L
    exact_mod_cast (Nat.ceil_le.mpr (Real.sqrt_le_iff.mpr ⟨lp.le,by nlinarith only [mul_nonneg lp.le (sub_nonneg.mpr one)]⟩))
  have loss := scale.good_schedule hw hC hc hA f a
  constructor
  · refine loss.1.trans ?_
    unfold eventMass
    apply Finset.sum_le_sum
    intro t _
    split
    · rename_i good
      by_cases phys : physicalTuple t
      · rw [ite_eq_left (show lane.densityDomain (r - 1) t from
          ⟨phys,good.1,good.2.1,by rw [radius]; exact good.2.2.1⟩)]
      · have zero : tupleLaw x t = 0 := le_antisymm
          (le_of_not_gt fun pos => phys (physicalTuple_of_pos_mass hn x t pos))
          (tupleLaw_nonneg (Real.exp_pos _).le t)
        change tupleLaw x t ≤ (if lane.densityDomain (r - 1) t then tupleLaw x t else 0)
        simp only [zero,ite_self,le_rfl]
    · split
      · exact tupleLaw_nonneg (Real.exp_pos _).le t
      · exact le_rfl
  · have kn : 0 ≤ K := by dsimp [K,scheduleLossConstant]; positivity
    have intermediate : ε ≤ K * ((lane.M : ℝ) + 2) / (L : ℝ) ^ 29 := loss.2
    calc
      _ ≤ K * (3 * L) / (L : ℝ) ^ 29 :=
        intermediate.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith only [len,one]) kn) (by positivity))
      _ = _ := by field_simp [lp.ne']; ring

theorem conditioning_constant_bounds {ε : ℝ} (nonneg : 0 ≤ ε) (small : ε ≤ 1 / 2) :
    0 < 1 - ε ∧ 0 < (1 - ε)⁻¹ ∧ (1 - ε)⁻¹ ≤ 2 ∧ (1 - ε)⁻¹ - 1 ≤ 2 * ε := by
  have pos : 0 < 1 - ε := by linarith
  have cap : (1 - ε)⁻¹ ≤ 2 := by
    rw [← one_div]
    exact (div_le_iff₀ pos).mpr (by linarith : 1 ≤ 2 * (1 - ε))
  refine ⟨pos,inv_pos.mpr pos,cap,?_⟩
  have identity : (1 - ε)⁻¹ - 1 = ε * (1 - ε)⁻¹ := by field_simp [pos.ne']; ring
  rw [identity]
  linarith only [mul_le_mul_of_nonneg_left cap nonneg]

omit [NeZero L] in
theorem scheduleLoss_nonneg {M r : ℕ} (hC : 0 ≤ C) : 0 ≤ scheduleLoss L M r C c := by
  unfold scheduleLoss cavityTail individualTail
  positivity

theorem ColdScale.density_conditioning (scale : ColdScale L m w C c A)
    (hw : 0 < w) (hC : 0 ≤ C) (hc : 0 ≤ c) (hA : 40 ≤ c * A) (f : Directions) (a : Vertex L)
    (positive : 0 < windingWeight (Real.exp (-w)) (tube f.long (m + logRadius A L) a) (Pi.single f.long 1))
    (large : 6 * scheduleLossConstant C ≤ (L : ℝ)) :
    let lane := laneOfSizes f a scale.sizes
    let r := logRadius A L
    let ε := scheduleLoss L lane.M r C c
    let C₀ := (1 - ε)⁻¹
    let Z := eventMass (tupleLaw (Real.exp (-w))) (lane.densityDomain (r - 1))
    0 < Z ∧ eventMass (tupleLaw (Real.exp (-w))) (lane.typeAt 0) ≤ C₀ * Z ∧
      0 < C₀ ∧ C₀ ≤ 2 ∧ C₀ - 1 ≤ 6 * scheduleLossConstant C / (L : ℝ) ^ 28 := by
  intro lane r ε C₀ Z
  let x := Real.exp (-w)
  let K := scheduleLossConstant C
  have hn := scale.sizes.torus
  have lp : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have one : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have lepow : (L : ℝ) ≤ (L : ℝ) ^ 28 := by
    simpa only [pow_one] using (pow_le_pow_right₀ one (by decide : 1 ≤ (28 : ℕ)))
  obtain ⟨prob,loss⟩ := scale.density_loss_le hw hC hc hA f a
  have lossSmall : ε ≤ 1 / 2 := loss.trans ((div_le_iff₀ (pow_pos lp _)).mpr (by
    have key : 6 * K ≤ (L : ℝ) ^ 28 := large.trans lepow
    linarith only [key]))
  obtain ⟨avoidZero,invPos,invBound,invNear⟩ := conditioning_constant_bounds
    (scheduleLoss_nonneg (L := L) (M := lane.M) (r := r) (c := c) hC) lossSmall
  have init := lane_initial_type_mass_pos_of_pairs lane (Real.exp_pos _).le (by norm_num)
    positive (scale.density_pairs hw hC hc f a)
  have normalize : eventMass (tupleLaw x) (lane.typeAt 0) ≤ C₀ * Z := by
    change _ ≤ (1 - ε)⁻¹ * Z
    rw [mul_comm,← div_eq_mul_inv]
    exact (le_div_iff₀ avoidZero).mpr (by simpa only [mul_comm] using prob)
  refine ⟨(mul_pos avoidZero init).trans_le prob,normalize,invPos,invBound,invNear.trans ?_⟩
  calc
    _ ≤ 2 * (3 * scheduleLossConstant C / (L : ℝ)^28) :=
      mul_le_mul_of_nonneg_left loss (by norm_num)
    _ = _ := by ring

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayDensityConditioning

-- P1 SOURCE PaperA.RelayDensityExponent block
/-
module

public import PaperA.RelayDensityUniform
public import PaperA.IsingStaticRateLimits

/-! The squared winding bound divided by the fourth power of the
tube weight gives the rate in the fixed-slot density estimate. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical Topology
open Filter PaperA.Ising.StaticWinding

theorem windingPrefactor_le_poly {L : ℕ} (hL : (1 : ℝ) ≤ L) :
    windingPrefactor L ≤ (16 * 3^8) * (L : ℝ)^36 := by
  have h4 : 1 ≤ (L : ℝ)^4 := one_le_pow₀ hL
  unfold windingPrefactor
  calc
    _ ≤ 16 * (L : ℝ)^4 * (3 * (L : ℝ)^4)^8 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
    _ = _ := by ring

theorem slot_density_cap_le_exp_poly {t V w τ α C c k W N : ℝ}
    (ht : 1 ≤ t) (hV : 0 ≤ V) (Vbound : V ≤ (16 * 3^8) * t^36)
    (hC : 0 ≤ C) (Cbound : C ≤ 2) (hc : 0 < c) (hk : 0 < k)
    (hN : N ≤ 15 * (V * Real.exp (-(τ * t)))^2)
    (weight : k * Real.exp (-(τ + α) * t) ≤ W) :
    slotDensityCap C (Real.exp (2 * w)) c W N ≤
      ((30 * (16 * 3^8)^2) / (c^2 * k^4)) * t^72 *
        Real.exp (2 * w + (2 * τ + 4 * α) * t) := by
  let e := Real.exp (2 * w)
  let a := Real.exp (-(τ * t))
  let b := Real.exp (-(τ + α) * t)
  let p : ℝ := 16 * 3^8
  have hp : 0 < p := by norm_num [p]
  have hb : 0 < b := Real.exp_pos _
  have ke : 0 < k * b := mul_pos hk hb
  have Wpos : 0 < W := ke.trans_le weight
  have Vpow : V^2 ≤ (p * t^36)^2 := pow_le_pow_left₀ hV Vbound _
  have Nbound : N ≤ 15 * (p * t^36)^2 * a^2 := by
    refine hN.trans ?_
    rw [mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right Vpow (sq_nonneg _)) (by norm_num)
  have top : C * e / c^2 ≤ 2 * e / c^2 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right Cbound (Real.exp_pos _).le) (sq_nonneg _)
  have Nnonneg : 0 ≤ 15 * (p * t^36)^2 * a^2 := by positivity
  have expIdentity :
      e * a^2 / b^4 = Real.exp (2 * w + (2 * τ + 4 * α) * t) := by
    dsimp only [e,a,b]
    rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_sub]
    congr 1
    push_cast
    ring
  unfold slotDensityCap
  change C * e / c^2 * (N / W^4) ≤ _
  calc
    _ ≤ (C * e / c^2) * ((15 * (p * t^36)^2 * a^2) / W^4) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right Nbound (by positivity)) (by positivity)
    _ ≤ (2 * e / c^2) * ((15 * (p * t^36)^2 * a^2) / (k * b)^4) :=
      mul_le_mul top (div_le_div_of_nonneg_left Nnonneg (pow_pos ke _) (pow_le_pow_left₀ ke.le weight _))
        (by positivity) (by positivity)
    _ = ((30 * p^2) / (c^2 * k^4)) * t^72 * (e * a^2 / b^4) := by ring
    _ = _ := by rw [expIdentity]

private theorem eventually_poly_le_exp {K δ : ℝ} (hK : 0 < K) (hδ : 0 < δ) :
    ∀ᶠ L : ℕ in atTop, K * (L : ℝ)^72 ≤ Real.exp (δ * L) := by
  have logOver : Tendsto (fun u : ℝ => Real.log u / u) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
  have logL := (logOver.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (72 : ℝ)
  have const : Tendsto (fun L : ℕ => Real.log K / (L : ℝ)) atTop (𝓝 0) := by
    exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have total : Tendsto (fun L : ℕ => Real.log K / (L : ℝ) +
      72 * (Real.log (L : ℝ) / (L : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero, add_zero] using const.add logL
  filter_upwards [total.eventually (gt_mem_nhds hδ),eventually_ge_atTop (1 : ℕ)] with L near positive
  have lp : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L from positive)
  have near' : (Real.log K + 72 * Real.log (L : ℝ)) / (L : ℝ) < δ := by
    convert near using 1
    ring
  have polyPos : 0 < K * (L : ℝ)^72 := by positivity
  rw [← Real.exp_log polyPos]
  apply Real.exp_le_exp.mpr
  rw [Real.log_mul hK.ne' (pow_pos lp _).ne',Real.log_pow]
  exact ((div_lt_iff₀ lp).mp near').le

theorem eventually_density_poly_absorbed {K w R δ : ℝ} (hK : 0 < K) (hw : 0 < w)
    (hδ : 0 < δ) {B : ℕ → ℕ} {S : ℝ} (hS : 0 ≤ S)
    (budget : ∀ᶠ L : ℕ in atTop, (B L : ℝ) ≤ S * Real.sqrt L) :
    ∀ᶠ L : ℕ in atTop, K * (L : ℝ)^72 * Real.exp (2 * w * (B L : ℝ) + R * L) ≤
      Real.exp ((R + δ) * L) := by
  let q := δ / 2
  have qpos : 0 < q := by dsimp [q]; positivity
  let T := 2 * w * S
  have Tnonneg : 0 ≤ T := by dsimp [T]; positivity
  have eventuallyLarge : ∀ᶠ L : ℕ in atTop, (T / q)^2 ≤ (L : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [eventually_poly_le_exp hK qpos,budget,eventuallyLarge] with L poly cap large
  have sqrtBig : T / q ≤ Real.sqrt L := (Real.le_sqrt (by positivity) (by positivity)).mpr large
  have Tbound := (div_le_iff₀ qpos).mp sqrtBig
  have expBudget : 2 * w * (B L : ℝ) ≤ q * L := by
    have sqrt2 : (Real.sqrt (L : ℝ))^2 = (L : ℝ) := Real.sq_sqrt (by positivity)
    calc
      _ ≤ (2 * w) * (S * Real.sqrt L) :=
        mul_le_mul_of_nonneg_left cap (show 0 ≤ 2 * w by positivity)
      _ = T * Real.sqrt L := (mul_assoc _ _ _).symm
      _ ≤ (Real.sqrt L * q) * Real.sqrt L :=
        mul_le_mul_of_nonneg_right Tbound (Real.sqrt_nonneg _)
      _ = q * (Real.sqrt L)^2 := by ring
      _ = _ := congrArg (q * ·) sqrt2
  calc
    _ ≤ Real.exp (q * L) * Real.exp (2 * w * (B L : ℝ) + R * L) :=
      mul_le_mul_of_nonneg_right poly (Real.exp_pos _).le
    _ = Real.exp (q * L + (2 * w * (B L : ℝ) + R * L)) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by dsimp only [q] at *; linarith only [expBudget])

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayDensityExponent

-- P1 SOURCE PaperA.RelayFKFiniteEnergy block
/-
module

public import PaperA.FKFiniteEnergyUpper

/-! Lower finite energy for the q=2 FK law. Adding one equality of
endpoint spins removes at most one degree of freedom. -/

@[expose] public section
namespace PaperA.FK
noncomputable section
open scoped Classical BigOperators

variable {V E : Type*} [Fintype V] [Fintype E]

omit [Fintype E] in
private theorem clusters_le_insert_succ (G : Graph V E) (e : E) (ω : Finset E) :
    clusters G ω ≤ clusters G (insert e ω) + 1 := by
  let eval : Bits V →ₗ[Bit] Bit :=
    LinearMap.proj (R := Bit) (φ := fun _ : V => Bit) (G.src e) -
      LinearMap.proj (R := Bit) (φ := fun _ : V => Bit) (G.dst e)
  let delta : spins G ω →ₗ[Bit] Bit := eval.comp (spins G ω).subtype
  have hker : LinearMap.ker delta ≃ₗ[Bit] spins G (insert e ω) :=
    LinearEquiv.ofLinearMap
      { toFun := fun s => ⟨s.val.val, fun f hf => by
          rcases Finset.mem_insert.mp hf with rfl | hf
          · exact sub_eq_zero.mp (LinearMap.mem_ker.mp s.property)
          · exact s.val.property f hf⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      { toFun := fun s => ⟨⟨s.val, fun f hf => s.property f (Finset.mem_insert_of_mem hf)⟩,
          LinearMap.mem_ker.mpr (sub_eq_zero.mpr (s.property e (Finset.mem_insert_self _ _)))⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      (by ext; rfl) (by ext; rfl)
  have dim := delta.finrank_range_add_finrank_ker
  rw [hker.finrank_eq,spin_dimension,spin_dimension] at dim
  have bound := (LinearMap.range delta).finrank_le
  rw [Module.finrank_self] at bound
  omega

/-- Pointwise lower finite energy for inserting one closed edge. -/
theorem graphLaw_insert_lower (G : Graph V E) {p : E → ℝ} (hp : admissible p)
    (e : E) (ω : Finset E) (he : e ∉ ω) :
    p e * (graphLaw G p ω + graphLaw G p (insert e ω)) ≤
      (2-p e) * graphLaw G p (insert e ω) := by
  let U := ∏ b ∈ Finset.univ.erase e, bondFactor p ω b
  have hU : 0 ≤ U := by
    apply Finset.prod_nonneg
    intro b _
    unfold bondFactor
    split
    · exact (hp b).1
    · exact sub_nonneg.mpr (hp b).2
  have closed : (∏ b, bondFactor p ω b) = (1-p e)*U := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e),bondFactor,ite_eq_right he]
  have common : (∏ b ∈ Finset.univ.erase e, bondFactor p (insert e ω) b) = U := by
    apply Finset.prod_congr rfl
    intro b hb
    simp [bondFactor,Finset.mem_insert,(Finset.mem_erase.mp hb).1]
  have opened : (∏ b, bondFactor p (insert e ω) b) = p e*U := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e),common]
    simp [bondFactor]
  simp only [graphLaw,← add_div,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (partition_pos G hp).le
  simp only [weight,closed,opened]
  have hcount : (2 : ℝ)^clusters G ω ≤ 2*2^clusters G (insert e ω) := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (clusters_le_insert_succ G e ω)
  have hs := mul_le_mul_of_nonneg_left hcount
    (mul_nonneg (mul_nonneg (hp e).1 (sub_nonneg.mpr (hp e).2)) hU)
  linarith only [hs]

/-- Every edge has marginal occupation at least its free two-vertex
occupation (p/(2-p)), also for a graph with parallel edges or loops. -/
theorem graphEvent_occupied_ge_two_vertex (G : Graph V E) {p : E → ℝ}
    (hp : admissible p) (e : E) :
    p e/(2-p e) ≤ graphEvent G p (fun ω => e ∈ ω) := by
  let toggle (ω : Finset E) := if e ∈ ω then ω.erase e else insert e ω
  have inv : Function.Involutive toggle := by
    intro ω
    by_cases h : e ∈ ω <;> simp [toggle,h]
  let σ := inv.toPerm toggle
  let g := graphLaw G p
  let f (ω : Finset E) := @ite ℝ (e ∈ ω) (Classical.propDecidable _) (g ω) 0
  have pair (ω : Finset E) (h : e ∉ ω) :
      p e*(g ω + g (insert e ω)) ≤ (2-p e)*(f ω + f (insert e ω)) := by
    simpa [f,g,h] using graphLaw_insert_lower G hp e ω h
  have pointwise (ω : Finset E) : p e*(g ω + g (σ ω)) ≤ (2-p e)*(f ω + f (σ ω)) := by
    change p e*(g ω + g (toggle ω)) ≤ (2-p e)*(f ω + f (toggle ω))
    by_cases h : e ∈ ω
    · simp only [toggle,h,ite_true]
      rw [add_comm (f ω),add_comm (g ω)]
      simpa only [Finset.insert_erase h] using pair (ω.erase e) (Finset.notMem_erase e ω)
    · simp only [toggle,h,ite_false]
      exact pair ω h
  have total := Finset.sum_le_sum (s := (Finset.univ : Finset (Finset E))) (fun ω _ => pointwise ω)
  have mass : (∑ ω, g ω) = 1 := graphLaw_sum G hp
  rw [← Finset.mul_sum,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Equiv.sum_comp σ f,Equiv.sum_comp σ g,mass] at total
  have z : 0 < 2-p e := by linarith [(hp e).2]
  apply (div_le_iff₀ z).mpr
  change p e ≤ (∑ ω, f ω)*(2-p e)
  linarith only [total]

end
end PaperA.FK

-/
-- P1 END PaperA.RelayFKFiniteEnergy

-- P1 SOURCE PaperA.RelayFKPivotalResponse block
/-
module

public import PaperA.RelayFKFiniteEnergy
public import PaperA.FKSurfaceResponse

/-! A finite q=2 FK logarithmic derivative bound in terms of closed
pivotal configurations. The response retains the single-edge variance. -/

@[expose] public section
namespace PaperA.FK
noncomputable section
open scoped Classical BigOperators

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Probability of closed pivotal configurations for the decreasing
failure event D. -/
def closedPivotalMass (G : Graph V E) (p : E → ℝ) (D : Finset E → Prop) (e : E) : ℝ :=
  graphEvent G p fun ω => D ω ∧ ¬D (insert e ω)

omit [Fintype V] in
private theorem graphEvent_split_by (G : Graph V E) (p : E → ℝ)
    (A B : Finset E → Prop) :
    graphEvent G p A = graphEvent G p (fun ω => A ω ∧ B ω) +
      graphEvent G p (fun ω => A ω ∧ ¬B ω) := by
  unfold graphEvent
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ω _ => by by_cases h : A ω <;> by_cases k : B ω <;> simp [h,k]

omit [Fintype V] in
private theorem graphEvent_nonnegative (G : Graph V E) {p : E → ℝ}
    (hp : admissible p) (A : Finset E → Prop) : 0 ≤ graphEvent G p A := by
  unfold graphEvent
  exact Finset.sum_nonneg fun ω _ => ite_nonneg (graphLaw_nonneg G hp ω) le_rfl

theorem closedPivotalMass_le_occupation_covariance (G : Graph V E) {p : E → ℝ}
    (hp : admissible p) (D : Finset E → Prop) (hD : ∀ a b, a ⊆ b → D b → D a) (e : E) :
    let a := graphEvent G p (fun ω => e ∈ ω)
    let d := graphEvent G p D
    let u := graphEvent G p (fun ω => D ω ∧ e ∈ ω)
    (p e*(1-p e)/2) * closedPivotalMass G p D e ≤ a*d-u := by
  intro a d u
  let Dplus (ω : Finset E) := D (insert e ω)
  let Dminus (ω : Finset E) := D (ω.erase e)
  let dPlus := graphEvent G p Dplus
  let dMinus := graphEvent G p Dminus
  have ha0 : 0 ≤ a := graphEvent_nonnegative G hp _
  have ha1 : a ≤ 1 := (graphEvent_occupied_le_parameter G hp e).trans (hp e).2
  have splitD := graphEvent_split_by G p D (fun ω => e ∈ ω)
  have hePlus : (fun ω : Finset E => Dplus ω ∧ e ∈ ω) = (fun ω => D ω ∧ e ∈ ω) := by
    funext ω
    by_cases h : e ∈ ω <;> simp [Dplus,h,Finset.insert_eq_of_mem]
  have heMinus : (fun ω : Finset E => Dminus ω ∧ e ∉ ω) = (fun ω => D ω ∧ e ∉ ω) := by
    funext ω
    by_cases h : e ∈ ω <;> simp [Dminus,h,Finset.erase_eq_of_notMem]
  have downPlus : ∀ s t, s ⊆ t → Dplus t → Dplus s :=
    fun s t h => hD _ _ (Finset.insert_subset_insert e h)
  have downMinus : ∀ s t, s ⊆ t → Dminus t → Dminus s :=
    fun s t h => hD _ _ (Finset.erase_subset_erase _ h)
  have plusTilt := graphEvent_decreasing_occupied_le_mul G hp Dplus downPlus e
  have minusTilt := graphEvent_decreasing_occupied_le_mul G hp Dminus downMinus e
  rw [hePlus] at plusTilt
  have lowerClose : dMinus*(1-a) ≤ d-u := by
    have splitMinus := graphEvent_split_by G p Dminus (fun ω => e ∈ ω)
    rw [heMinus] at splitMinus
    dsimp only [dMinus,a,d,u] at *
    linarith only [minusTilt,splitD,splitMinus]
  have pivotLe : closedPivotalMass G p D e ≤ dMinus-dPlus := by
    have jump := graphEvent_split_by G p Dminus Dplus
    have subset (ω : Finset E) (h : Dplus ω) : Dminus ω :=
      hD _ _ ((Finset.erase_subset e ω).trans (Finset.subset_insert e ω)) h
    have eq : (fun ω => Dminus ω ∧ Dplus ω) = Dplus := by
      funext ω
      exact propext ⟨And.right, fun h => ⟨subset ω h,h⟩⟩
    rw [eq] at jump
    have covers : closedPivotalMass G p D e ≤ graphEvent G p (fun ω => Dminus ω ∧ ¬Dplus ω) :=
      graphEvent_mono_event G hp fun ω h =>
        ⟨hD _ _ (Finset.erase_subset e ω) h.1,h.2⟩
    dsimp only [dMinus,dPlus]
    linarith only [covers,jump]
  have lo : p e/2 ≤ a := by
    refine le_trans ?_ (graphEvent_occupied_ge_two_vertex G hp e)
    have hpos : 0 < 2-p e := by linarith [(hp e).2]
    apply (le_div_iff₀ hpos).mpr
    nlinarith only [sq_nonneg (p e)]
  have scale : p e*(1-p e)/2 ≤ a*(1-a) := by
    rw [show p e*(1-p e)/2 = (p e/2)*(1-p e) by ring]
    exact mul_le_mul lo (sub_le_sub_left (graphEvent_occupied_le_parameter G hp e) 1)
      (sub_nonneg.mpr (hp e).2) ha0
  calc
    _ ≤ (a*(1-a))*closedPivotalMass G p D e :=
      mul_le_mul_of_nonneg_right scale (graphEvent_nonnegative G hp _)
    _ ≤ (a*(1-a))*(dMinus-dPlus) :=
      mul_le_mul_of_nonneg_left pivotLe (mul_nonneg ha0 (sub_nonneg.mpr ha1))
    _ ≤ a*d-u := by
      have lo := mul_le_mul_of_nonneg_left lowerClose ha0
      have hi := mul_le_mul_of_nonneg_right (show u ≤ dPlus*a from plusTilt) (sub_nonneg.mpr ha1)
      linarith only [lo,hi]

set_option maxHeartbeats 700000 in
theorem deriv_log_graphEvent_le_closed_pivotal (G : Graph V E) (D : Finset E → Prop)
    (hD : ∀ a b, a ⊆ b → D b → D a) {p : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    (positive : 0 < graphEvent G (fun _ => p) D) :
    deriv (fun t => Real.log (graphEvent G (fun _ => t) D)) p ≤
      -(∑ e, closedPivotalMass G (fun _ => p) D e)/(2*graphEvent G (fun _ => p) D) := by
  let d := graphEvent G (fun _ => p) D
  let q := p*(1-p)
  have hq : 0 < q := mul_pos hp (sub_pos.mpr hp₁)
  have unmark (t : ℝ) : markedParameter (Finset.univ : Finset E) (fun _ => p) t = (fun _ => t) := by
    funext e
    unfold markedParameter
    rw [ite_eq_left (Finset.mem_univ e)]
  have proof := hasDerivAt_log_graphEvent_marked G Finset.univ (fun _ => p)
    (fun _ => ⟨hp.le,hp₁.le⟩) D hp hp₁ (by rwa [unmark])
  simp_rw [unmark] at proof
  rw [proof.deriv]
  change (∑ e, (graphConditionalOccupied G (fun _ => p) D e -
      graphEvent G (fun _ => p) (fun ω => e ∈ ω)))/q ≤ _
  apply (div_le_iff₀ hq).mpr
  calc
    _ ≤ ∑ e, -(q/2)*closedPivotalMass G (fun _ => p) D e/d := by
      apply Finset.sum_le_sum
      intro e _
      have h := closedPivotalMass_le_occupation_covariance G (fun _ => ⟨hp.le,hp₁.le⟩) D hD e
      change (q/2)*closedPivotalMass G (fun _ => p) D e ≤ _ at h
      unfold graphConditionalOccupied
      change _ / d - _ ≤ _
      apply (le_div_iff₀ positive).mpr
      rw [sub_mul,div_mul_cancel₀ _ positive.ne']
      linarith only [h]
    _ = _ := by
      rw [← Finset.sum_div,← Finset.mul_sum]
      change _ = -(∑ e, closedPivotalMass G (fun _ => p) D e)/(2*d)*q
      ring

end
end PaperA.FK



-/
-- P1 END PaperA.RelayFKPivotalResponse

-- P1 SOURCE PaperA.RelayGoodFromPairs block
/-
module

public import PaperA.RelayInactiveMass

/-! The good-schedule estimate with the separated winding-pair estimates
and full-torus two-point decay as explicit inputs. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Cubical PaperA.FiniteBadEvents
open PaperA.Relay.Current PaperA.Relay.Marked PaperA.Relay.Density

variable {L : ℕ} [NeZero L]

structure Lane.PairEstimates (lane : Lane L) (x c C W : ℝ) : Prop where
  lowerNucleation : c * W ^ 2 ≤ lane.nucleationMass x
  lowerSpectator : ∀ m ≤ lane.M, ∀ t : Fin L, c * W ^ 2 ≤
    eventMass (sectorLaw L x) (PairType (lane.moving m) (lane.spectator t) lane.class)
  upperPark : ∀ m ≤ lane.M, lane.parkMarkSum x m ≤ C * W ^ 2
  upperSpectator : ∀ m ≤ lane.M, ∀ t : Fin L, lane.spectatorMarkSum x m t ≤ C * W ^ 2

theorem Lane.PairEstimates.lowerRelay {lane : Lane L} {x c C W : ℝ}
    (pairs : lane.PairEstimates x c C W) (hx : 0 ≤ x) (m : ℕ) (hm : m ≤ lane.M) :
    c * W ^ 2 ≤ lane.relayMass x m := by
  let t : Fin L := ⟨0,Nat.pos_of_ne_zero (NeZero.ne L)⟩
  exact (pairs.lowerSpectator m hm t).trans
    (eventMass_mono (sectorLaw_nonneg L hx) (fun _ h => ⟨t,h⟩))

set_option maxHeartbeats 1500000 in
theorem lane_stage_mass_from_pairs (lane : Lane L) (hL : 5 ≤ L) (positiveB : 0 < lane.b)
    {w Cw cw c C W : ℝ} (hw : 0 < w) (hCw : 0 ≤ Cw) (hcw : 0 ≤ cw)
    (hc : 0 < c) (hC : 0 ≤ C) (hW : 0 < W)
    (decay : ∀ u v : Vertex L, sourceCorrelation (graph L) (fun _ => Real.exp (-w)) u v ≤
      Cw * Real.exp (-cw * supDistance u v))
    (pairs : lane.PairEstimates (Real.exp (-w)) c C W) (τ : ℕ) (i : Fin (lane.M + 2)) :
    eventMass (tupleLaw (Real.exp (-w))) (fun t => lane.typeAt i.val t ∧ ¬lane.goodAt τ i t) ≤
      scheduleStageError lane.M L (cavityTail L (τ + 1) Cw cw) (C / c) i *
        eventMass (tupleLaw (Real.exp (-w))) (lane.typeAt 0) := by
  let x := Real.exp (-w)
  let η := cavityTail L (τ + 1) Cw cw
  let ratio := C / c
  let err := scheduleStageError lane.M L η ratio i
  have hx : 0 ≤ x := (Real.exp_pos _).le
  have hη : 0 ≤ η := by unfold η cavityTail individualTail; positivity
  have pn : 0 < lane.nucleationMass x := (mul_pos hc (pow_pos hW _)).trans_le pairs.lowerNucleation
  have cap : lane.activeMarkSum x i * η ≤ err * lane.stageDenominator x i := by
    by_cases ends : i.val = 0 ∨ i.val = lane.M + 1
    · have r := markedPairRatio_le hc hC hW (pairs.upperPark 0 (Nat.zero_le _)) pairs.lowerNucleation
      have bd := (div_le_iff₀ pn).mp r
      simp only [Lane.activeMarkSum,Lane.stageDenominator,err,scheduleStageError,ends,ite_true]
      calc
        _ ≤ ratio * lane.nucleationMass x * η := mul_le_mul_of_nonneg_right bd hη
        _ = _ := by ring
    · have notStart := (not_or.mp ends).1
      have notClose := (not_or.mp ends).2
      have idx : i.val ≤ lane.M := by have := i.isLt; omega
      have prev : i.val - 1 ≤ lane.M := by omega
      have pr := pairs.lowerRelay hx i.val idx
      have prPos : 0 < lane.relayMass x i.val := (mul_pos hc (pow_pos hW _)).trans_le pr
      have r := relaySpectatorRatio_le L (lane.spectatorMarkSum x i.val) hc hC hW
        (pairs.upperPark _ prev) (fun t => pairMarkSum_nonneg hx _ _ _)
        (pairs.upperSpectator _ idx) pairs.lowerNucleation pr
      have bd := (div_le_iff₀ (mul_pos pn prPos)).mp r
      simp only [Lane.activeMarkSum,Lane.stageDenominator,err,scheduleStageError,ends,ite_false]
      calc
        _ ≤ ((L : ℝ) * ratio ^ 2) * (lane.nucleationMass x * lane.relayMass x i.val) * η :=
          mul_le_mul_of_nonneg_right bd hη
        _ = _ := by ring
  change eventMass (tupleLaw x) _ ≤ err * eventMass (tupleLaw x) (lane.typeAt 0)
  rw [stage_failure_mass_factor,lane_initial_mass_eq_stage_denominator lane hL x hx i]
  calc
    _ ≤ (lane.activeMarkSum x i * η) * lane.inactiveMass x i :=
      mul_le_mul_of_nonneg_right (active_stage_failure_le lane hL positiveB hw hCw hcw τ decay i)
        (lane.inactiveMass_nonneg hx i)
    _ ≤ (err * lane.stageDenominator x i) * lane.inactiveMass x i :=
      mul_le_mul_of_nonneg_right cap (lane.inactiveMass_nonneg hx i)
    _ = _ := mul_assoc _ _ _

set_option maxHeartbeats 1500000 in
/-- The finite inequality in relay:eq:good, with no stage-mass assumption. -/
theorem lane_good_probability_from_pairs (lane : Lane L) (hL : 5 ≤ L) {τ : ℕ}
    (cut : 4 * τ + 2 < L) (gap : τ + 2 < 3 * lane.b)
    {w Cw cw c C W : ℝ} (hw : 0 < w) (hCw : 0 ≤ Cw) (hcw : 0 ≤ cw)
    (hc : 0 < c) (hC : 0 ≤ C) (hW : 0 < W)
    (decay : ∀ u v : Vertex L, sourceCorrelation (graph L) (fun _ => Real.exp (-w)) u v ≤
      Cw * Real.exp (-cw * supDistance u v))
    (pairs : lane.PairEstimates (Real.exp (-w)) c C W) :
    let x := Real.exp (-w)
    let T := individualTail L (τ + 1) Cw cw
    let η := cavityTail L (τ + 1) Cw cw
    let ratio := C / c
    let bad := Large (graph L) supDistance (τ + 1)
    (1 - (T + η * (2 * ratio + lane.M * L * ratio ^ 2))) *
      eventMass (tupleLaw x) (lane.typeAt 0) ≤ eventMass (tupleLaw x)
      (fun t => lane.typeAt 0 t ∧ (∀ i, lane.goodAt τ i (lane.run i.val t)) ∧
        ¬bad (lane.run (lane.M + 2) t).1) := by
  intro x T η ratio bad
  exact lane_good_probability lane hL cut gap x (Real.exp_pos _).le η ratio T bad
    (lane_stage_mass_from_pairs lane hL (by omega) hw hCw hcw hc hC hW decay pairs τ)
    (single_sector_diameter_tail hw.le hCw hcw (τ + 1) decay)

/-- Uniform explicit coefficient of the logarithmic error bound. -/
theorem lane_good_logarithmic_error (L M : ℕ) (hL : 0 < L)
    {Cw cw A ratio : ℝ} (hCw : 0 ≤ Cw) (hcw : 0 ≤ cw) (hA : 40 ≤ cw * A) (hr : 0 ≤ ratio) :
    let r := ⌈A * Real.log (L : ℝ)⌉₊
    let K := 32 * Cw + 256 * Cw ^ 2
    individualTail L r Cw cw + cavityTail L r Cw cw * (2 * ratio + M * L * ratio ^ 2) ≤
      (K + K * (2 * ratio + ratio ^ 2)) * ((M : ℝ) + 2) / (L : ℝ) ^ 29 := by
  intro r K
  have tail : cavityTail L r Cw cw ≤ K / (L : ℝ) ^ 30 :=
    cavityTail_logarithmic L hL hCw hcw hA
  have single : individualTail L r Cw cw ≤ cavityTail L r Cw cw := by
    unfold cavityTail
    have a : 0 ≤ individualTail L r Cw cw := by unfold individualTail; positivity
    have b : 0 ≤ 256 * Cw ^ 2 * (L : ℝ) ^ 8 * Real.exp (-2 * cw * r) := by positivity
    linarith only [a,b]
  exact schedule_error_envelope M L hL (by dsimp [K]; positivity)
    (by dsimp [K]; positivity) hr tail (single.trans tail)

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayGoodFromPairs

-- P1 SOURCE PaperA.RelayInactiveMass block
/-
module

public import PaperA.RelayActiveFailure
public import PaperA.RelayStageCancellation

/-! Split out the physical and current-partner coordinates. This isolates
the product of the unused and already translated partner masses. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.FK.Torus PaperA.FiniteBadEvents PaperA.Relay.Marked PaperA.Relay.Density

section ProductCoordinates
variable {I Ω : Type*} [DecidableEq I]

def activeCoordinates (i : I) :
    (Ω × (I → Ω)) ≃ (Ω × Ω) × ({j : I // j ≠ i} → Ω) where
  toFun t := ((t.1,t.2 i),fun j => t.2 j.val)
  invFun q := (q.1.1,fun j => if h : j = i then q.1.2 else q.2 ⟨j,h⟩)
  left_inv t := by
    apply Prod.ext
    · rfl
    · funext j
      by_cases hj : j = i
      · subst j
        simp
      · simp [hj]
  right_inv q := by
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · simp
    · funext j
      simp [j.property]

theorem activeCoordinates_active (i : I) (q : (Ω × Ω) × ({j : I // j ≠ i} → Ω)) :
    (((activeCoordinates i).symm q).1,((activeCoordinates i).symm q).2 i) = q.1 := by
  change (q.1.1,_) = q.1
  apply Prod.ext
  · rfl
  · simp [activeCoordinates]

theorem activeCoordinates_inactive (i : I) (q : (Ω × Ω) × ({j : I // j ≠ i} → Ω))
    (j : I) (hj : j ≠ i) : ((activeCoordinates i).symm q).2 j = q.2 ⟨j,hj⟩ := by
  simp [activeCoordinates,hj]

end ProductCoordinates

variable {L : ℕ} [NeZero L]

theorem tupleLaw_active_event_mass {I : Type*} [Fintype I] [DecidableEq I]
    (x : ℝ) (i : I) (A : SupportPair L → Prop) (types : I → Finset (Bond L) → Prop) :
    eventMass (tupleLaw x) (fun t : Tuple (Bond L) I =>
        A (t.1,t.2 i) ∧ ∀ j, j ≠ i → types j (t.2 j)) =
      eventMass (productLaw (sectorLaw L x) (sectorLaw L x)) A *
        ∏ j ∈ Finset.univ.erase i, eventMass (sectorLaw L x) (types j) := by
  let μ := sectorLaw L x
  let J := {j : I // j ≠ i}
  have memOther (j : I) : j ∈ Finset.univ.erase i ↔ j ≠ i := by simp
  let H : (J → Finset (Bond L)) → ℝ := fun f => ∏ j, μ (f j)
  let allowed (f : J → Finset (Bond L)) := ∀ j : J, types j.val (f j)
  let F (t : Tuple (Bond L) I) :=
    if A (t.1,t.2 i) ∧ (∀ j, j ≠ i → types j (t.2 j)) then tupleLaw x t else 0
  let e : Tuple (Bond L) I ≃ SupportPair L × (J → Finset (Bond L)) := activeCoordinates i
  have pair (q : SupportPair L × (J → Finset (Bond L))) :
      ((e.symm q).1,(e.symm q).2 i) = q.1 := activeCoordinates_active i q
  have other (q : SupportPair L × (J → Finset (Bond L))) (j : I) (hj : j ≠ i) :
      (e.symm q).2 j = q.2 ⟨j,hj⟩ := activeCoordinates_inactive i q j hj
  have w (q : SupportPair L × (J → Finset (Bond L))) :
      tupleLaw x (e.symm q) = productLaw μ μ q.1 * H q.2 := by
    have split : (∏ j, μ ((e.symm q).2 j)) =
        μ ((e.symm q).2 i) * ∏ j ∈ Finset.univ.erase i, μ ((e.symm q).2 j) :=
      (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm
    have act : μ (e.symm q).1 * μ ((e.symm q).2 i) = productLaw μ μ q.1 :=
      congrArg (productLaw μ μ) (pair q)
    change μ (e.symm q).1 * (∏ j, μ ((e.symm q).2 j)) = _
    rw [split,← mul_assoc,act]
    congr 1
    calc
      (∏ j ∈ Finset.univ.erase i, sectorLaw L x ((e.symm q).2 j)) =
          ∏ j : J, μ ((e.symm q).2 j.val) :=
        Finset.prod_subtype (Finset.univ.erase i) memOther _
      _ = H q.2 := Finset.prod_congr rfl fun j _ => congrArg μ (other q j.val j.property)
  have pred (q : SupportPair L × (J → Finset (Bond L))) :
      (A ((e.symm q).1,(e.symm q).2 i) ∧ (∀ j, j ≠ i → types j ((e.symm q).2 j))) ↔
        A q.1 ∧ allowed q.2 := by
    rw [pair q]
    constructor
    · rintro ⟨a,b⟩
      exact ⟨a,fun j => (other q j.val j.property) ▸ b j.val j.property⟩
    · rintro ⟨a,b⟩
      exact ⟨a,fun j hj => (other q j hj).symm ▸ b ⟨j,hj⟩⟩
  have mass : (∑ t, F t) = eventMass (productLaw (productLaw μ μ) H)
      (fun q => A q.1 ∧ allowed q.2) := by
    rw [← Equiv.sum_comp e.symm F]
    unfold eventMass
    apply Finset.sum_congr rfl
    intro q _
    unfold F productLaw
    by_cases b : A q.1 ∧ allowed q.2
    · rw [ite_eq_left b,ite_eq_left ((pred q).mpr b),w q]
      rfl
    · rw [ite_eq_right b,ite_eq_right (fun k => b ((pred q).mp k))]
  have sumEq : eventMass (tupleLaw x) (fun t : Tuple (Bond L) I =>
      A (t.1,t.2 i) ∧ ∀ j, j ≠ i → types j (t.2 j)) = ∑ t, F t := by
    unfold eventMass
    apply Finset.sum_congr rfl
    intro t _
    by_cases h : A (t.1,t.2 i) ∧ ∀ j, j ≠ i → types j (t.2 j)
    · simp only [F,h]
    · simp only [F,h,ite_false]
  rw [sumEq,mass]
  have product := eventMass_product (productLaw μ μ) H A allowed
  have coords : eventMass H allowed = ∏ j : J, eventMass μ (types j.val) :=
    eventMass_independent_coords μ (fun j : J => types j.val)
  exact product.trans (by
    rw [coords]
    congr 1
    exact (Finset.prod_subtype (Finset.univ.erase i) memOther
      (fun j => eventMass μ (types j))).symm)

theorem Lane.inactiveMass_nonneg (lane : Lane L) {x : ℝ} (hx : 0 ≤ x) (i : Fin (lane.M + 2)) :
    0 ≤ lane.inactiveMass x i :=
  Finset.prod_nonneg fun _ _ => eventMass_nonneg_sector hx _

theorem stage_failure_mass_factor (lane : Lane L) (x : ℝ) (τ : ℕ) (i : Fin (lane.M + 2)) :
    eventMass (tupleLaw x) (fun t => lane.typeAt i.val t ∧ ¬lane.goodAt τ i t) =
      eventMass (productLaw (sectorLaw L x) (sectorLaw L x)) (lane.activeFailure τ i) *
        lane.inactiveMass x i := by
  have shape : (fun t => lane.typeAt i.val t ∧ ¬lane.goodAt τ i t) =
      (fun t : LaneTuple lane => lane.activeFailure τ i (t.1,t.2 i) ∧
        ∀ j, j ≠ i → lane.partnerTypeAt i.val j (t.2 j)) := by
    funext t
    apply propext
    constructor
    · rintro ⟨⟨a,all⟩,bad⟩
      exact ⟨⟨a,all i,bad⟩,fun j _ => all j⟩
    · rintro ⟨⟨a,b,bad⟩,others⟩
      refine ⟨⟨a,?_⟩,bad⟩
      intro j
      by_cases hj : j = i
      · subst j
        exact b
      · exact others j hj
  rw [shape]
  exact tupleLaw_active_event_mass (L := L) (I := Fin (lane.M + 2)) x i (lane.activeFailure τ i)
    (lane.partnerTypeAt i.val)

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayInactiveMass

-- P1 SOURCE PaperA.RelayLaneFourPointBound block
/-
module

public import PaperA.RelayLanePairEstimates
public import PaperA.RelayDeletionCovariance

/-! Reduce the separated-pair and good-schedule estimates to the two-point
decay and the four-source covariance inequality on deleted subgraphs. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Cubical PaperA.FiniteBadEvents
open PaperA.FK.Torus.IsingGeometry
open PaperA.Relay.Current PaperA.Relay.Marked PaperA.Relay.Exchange

variable {L : ℕ} [NeZero L]

def FourPointCrossBound (x : ℝ) : Prop :=
  ∀ (H : Finset (Bond L)) (e f : Bond L), e ∉ H → f ∉ H →
    (∀ u v : Vertex L, Hits (graph L) {u} e → Hits (graph L) {v} f → u ≠ v) →
    let G := graph L
    let y : Bond L → ℝ := fun _ => x
    sourceMomentOn G y H (bondCharge G e + bondCharge G f) -
        sourceMomentOn G y H (bondCharge G e) * sourceMomentOn G y H (bondCharge G f) ≤
      sourceCorrelationOn G y H (G.src e) (G.src f) * sourceCorrelationOn G y H (G.dst e) (G.dst f) +
        sourceCorrelationOn G y H (G.src e) (G.dst f) * sourceCorrelationOn G y H (G.dst e) (G.src f)

theorem endpoint_near_hit_tube (hL : 5 ≤ L) {U : Set (Vertex L)} {u : Vertex L} {e : Bond L}
    (endpoint : Hits (graph L) {u} e) (near : Hits (graph L) U e) :
    ∃ a ∈ U, supDistance u a ≤ 1 := by
  have forward := supDistance_bond_le_one hL e
  have backward := (supDistance_symm ((graph L).dst e) ((graph L).src e)).trans_le forward
  rcases endpoint with endpoint | endpoint
  · have eq := Set.mem_singleton_iff.mp endpoint
    rcases near with near | near
    · exact ⟨_,near,by rw [← eq,supDistance_self]; decide⟩
    · exact ⟨_,near,eq ▸ forward⟩
  · have eq := Set.mem_singleton_iff.mp endpoint
    rcases near with near | near
    · exact ⟨_,near,eq ▸ backward⟩
    · exact ⟨_,near,by rw [← eq,supDistance_self]; decide⟩

theorem separated_cut_endpoints (hL : 5 ≤ L) {r : ℕ} {U W : Set (Vertex L)}
    (apart : ∀ a ∈ U, ∀ b ∈ W, r + 2 ≤ supDistance a b)
    {u v : Vertex L} {e f : Bond L} (left : Hits (graph L) U e) (right : Hits (graph L) W f)
    (eu : Hits (graph L) {u} e) (fv : Hits (graph L) {v} f) :
    r ≤ supDistance u v := by
  obtain ⟨a,ha,da⟩ := endpoint_near_hit_tube hL eu left
  obtain ⟨b,hb,db⟩ := endpoint_near_hit_tube hL fv right
  have ab := apart a ha b hb
  have reverse := (supDistance_symm a u).trans_le da
  have tri := supDistance_triangle a u b
  have tri' := supDistance_triangle u v b
  omega

theorem sourceCorrelationOn_full_upper (H : Finset (Bond L)) {x : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1)
    (u v : Vertex L) :
    sourceCorrelationOn (graph L) (fun _ => x) H u v ≤ sourceCorrelation (graph L) (fun _ => x) u v := by
  let y := cavityActivity H (fun _ : Bond L => x)
  have nn (e : Bond L) : 0 ≤ y e := cavityActivity_nonneg H (fun _ => hx) e
  have capped (e : Bond L) : y e ≤ x := by
    dsimp only [y,cavityActivity]
    split <;> first | exact hx | rfl
  have compare (S : Finset (Bond L)) (z : Bond L → ℝ) :
      sourceCorrelationOn (graph L) z S u v = sourceCorrelation (graph L) (cavityActivity S z) u v := by
    unfold sourceCorrelationOn sourceCorrelation
    exact congrArg₂ (fun a b : ℝ => a / b)
      (sourceSumOn_eq_zero_extension (graph L) z S (twoSource u v))
      (sourceSumOn_eq_zero_extension (graph L) z S 0)
  have univ (z : Bond L → ℝ) : sourceCorrelationOn (graph L) z Finset.univ u v =
      sourceCorrelation (graph L) z u v := by
    rw [compare]
    have same : cavityActivity (Finset.univ : Finset (Bond L)) z = z := by
      funext e
      exact ite_eq_left (Finset.mem_univ e)
    rw [same]
  calc
    _ = sourceCorrelation (graph L) y u v := compare H _
    _ = sourceCorrelationOn (graph L) y Finset.univ u v := (univ y).symm
    _ ≤ sourceCorrelationOn (graph L) (fun _ => x) Finset.univ u v :=
      sourceCorrelationOn_mono (graph L) Finset.univ nn (fun _ => hx₁) capped u v
    _ = _ := univ _

theorem deletedEdges_card_le (hL : 5 ≤ L) (H : Finset (Bond L)) :
    ((deletedEdges H).card : ℝ) ≤ 4 * (L : ℝ) ^ 4 := by
  have n : Fintype.card (Bond L) = 4 * L ^ 4 := by
    rw [Fintype.card_congr (bondAnchorEquiv hL)]
    simp [Fintype.card_prod,Axis,Vertex]
  have k := Finset.card_le_univ (deletedEdges H)
  rw [n] at k
  exact_mod_cast k

set_option maxHeartbeats 1300000 in
theorem evenDeletionRectangle_le_tail_square (hL : 5 ≤ L) {U W : Set (Vertex L)}
    {wind : Bits (Fin 4)} {P : SupportPair L} (mem : P ∈ pairCatalogue U W wind)
    {r : ℕ} (hr : 0 < r) (apart : ∀ u ∈ U, ∀ v ∈ W, r + 2 ≤ supDistance u v)
    {x C c : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (decay : ∀ u v : Vertex L, sourceCorrelation (graph L) (fun _ => x) u v ≤ C * Real.exp (-c * supDistance u v))
    (fourPoint : FourPointCrossBound (L := L) x) :
    evenDeletionRectangle (graph L) (fun _ => x) P ≤ Real.exp (individualTail L r C c ^ 2) := by
  let H₁ := cavity (graph L) P.1
  let H₂ := cavity (graph L) P.2
  let K := C * Real.exp (-c * r)
  let δ := 2 * K ^ 2
  have hk : 0 ≤ K := mul_nonneg hC (Real.exp_pos _).le
  have hδ : 0 ≤ δ := mul_nonneg (by norm_num) (sq_nonneg K)
  have fits := (mem_pairCatalogue.mp mem).1
  have cover := separated_cavities_cover hL (P := P) fits.insideLeft fits.insideRight
    (fun u hu v hv => (by omega : 1 < r + 2).trans_le (apart u hu v hv))
  have cov (e : Bond L) (he : e ∈ deletedEdges H₁) (f : Bond L) (hf : f ∈ deletedEdges H₂)
      (H : Finset (Bond L)) (en : e ∉ H) (fn : f ∉ H) :
      sourceMomentOn (graph L) (fun _ => x) H (bondCharge (graph L) e + bondCharge (graph L) f) -
        sourceMomentOn (graph L) (fun _ => x) H (bondCharge (graph L) e) *
        sourceMomentOn (graph L) (fun _ => x) H (bondCharge (graph L) f) ≤ δ := by
    have left := hits_tube_of_not_mem_cavity fits.insideLeft (mem_deletedEdges.mp he)
    have right := hits_tube_of_not_mem_cavity fits.insideRight (mem_deletedEdges.mp hf)
    have dist (u v : Vertex L) (eu : Hits (graph L) {u} e) (fv : Hits (graph L) {v} f) :=
      separated_cut_endpoints hL apart left right eu fv
    have nonzero (u v : Vertex L) (eu : Hits (graph L) {u} e) (fv : Hits (graph L) {v} f) : u ≠ v := by
      rintro rfl
      have h := dist u u eu fv
      rw [supDistance_self] at h
      omega
    have bound (u v : Vertex L) (eu : Hits (graph L) {u} e) (fv : Hits (graph L) {v} f) :
        sourceCorrelationOn (graph L) (fun _ => x) H u v ≤ K :=
      (sourceCorrelationOn_full_upper H hx hx₁ u v).trans ((decay u v).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr (dist u v eu fv)) (neg_nonpos.mpr hc))) hC))
    have leftSrc (e : Bond L) : Hits (graph L) {(graph L).src e} e := .inl rfl
    have rightDst (e : Bond L) : Hits (graph L) {(graph L).dst e} e := .inr rfl
    have combine {u u' v v' : Vertex L} (eu : Hits (graph L) {u} e) (eu' : Hits (graph L) {u'} e)
        (fv : Hits (graph L) {v} f) (fv' : Hits (graph L) {v'} f) :
        sourceCorrelationOn (graph L) (fun _ => x) H u v *
          sourceCorrelationOn (graph L) (fun _ => x) H u' v' ≤ K * K :=
      mul_le_mul (bound u v eu fv) (bound u' v' eu' fv')
        (sourceCorrelationOn_nonneg (graph L) _ (fun _ => hx) H u' v') hk
    refine (fourPoint H e f en fn nonzero).trans ?_
    calc
      _ ≤ K * K + K * K := add_le_add (combine (leftSrc e) (rightDst e) (leftSrc f) (rightDst f))
        (combine (leftSrc e) (rightDst e) (rightDst f) (leftSrc f))
      _ = δ := by unfold δ; ring
  have bound := even_rectangle_le_exp_of_covariance (graph L) hx hδ H₁ H₂ cover cov
  unfold evenDeletionRectangle
  rw [cavity_union_eq_inter]
  apply bound.trans
  apply Real.exp_le_exp.mpr
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have pow₄ : (1 : ℝ) ≤ (L : ℝ) ^ 4 := one_le_pow₀ hL₁
  have lk : (L : ℝ) ^ 4 ≤ (L : ℝ) ^ 8 := by
    rw [show (L : ℝ) ^ 8 = ((L : ℝ) ^ 4) ^ 2 by ring,pow_two]
    exact le_mul_of_one_le_right (by positivity) pow₄
  have c₄ : (4 : ℝ) * (L : ℝ) ^ 4 ≤ 4 * (L : ℝ) ^ 8 :=
    mul_le_mul_of_nonneg_left lk (by norm_num)
  have trim (H : Finset (Bond L)) : ((deletedEdges H).card : ℝ) ≤ 4 * (L : ℝ) ^ 8 :=
    (deletedEdges_card_le hL H).trans c₄
  have cs : ((deletedEdges H₁).card : ℝ) * (deletedEdges H₂).card ≤ (4 * (L : ℝ) ^ 8) ^ 2 := by
    rw [pow_two]
    exact mul_le_mul (trim H₁) (trim H₂) (by positivity) (by positivity)
  have xx : x * x * δ ≤ δ := by
    have xx : x * x ≤ 1 := by simpa using mul_le_mul hx₁ hx₁ hx (by norm_num : (0 : ℝ) ≤ 1)
    simpa using mul_le_mul_of_nonneg_right xx hδ
  calc
    _ ≤ (4 * (L : ℝ) ^ 8) ^ 2 * δ :=
      mul_le_mul cs xx (mul_nonneg (mul_nonneg hx hx) hδ) (by positivity)
    _ ≤ (16 * (L : ℝ) ^ 8 * K) ^ 2 := by
      unfold δ
      nlinarith only [sq_nonneg ((L : ℝ) ^ 8 * K)]
    _ = _ := by unfold individualTail K; ring

theorem exp_individualTail_sq_le_257 (L r : ℕ) {C c : ℝ} (hC : 0 ≤ C)
    (tail : individualTail L r C c ≤ 1 / 32) :
    Real.exp (individualTail L r C c ^ 2) ≤ 257 / 256 := by
  have tn : 0 ≤ individualTail L r C c := by unfold individualTail; positivity
  have pow : individualTail L r C c ^ 2 ≤ 1 / 1024 := by
    have b := pow_le_pow_left₀ tn tail 2
    norm_num at b ⊢
    exact b
  have exp := (Real.exp_le_exp.mpr pow).trans
    (Real.exp_bound_div_one_sub_of_interval (by norm_num : (0 : ℝ) ≤ 1 / 1024) (by norm_num))
  exact exp.trans (by norm_num)

theorem lane_even_rectangle_upper_from_four_point (lane : Lane L) (hL : 5 ≤ L)
    {τ : ℕ} (gap : τ + 2 < 3 * lane.b) {w C c : ℝ} (hw : 0 < w) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (decay : ∀ u v : Vertex L, sourceCorrelation (graph L) (fun _ => Real.exp (-w)) u v ≤ C * Real.exp (-c * supDistance u v))
    (fourPoint : FourPointCrossBound (L := L) (Real.exp (-w)))
    (tail : individualTail L (τ + 1) C c ≤ 1 / 32) :
    lane.evenRectangleUpper (Real.exp (-w)) (257 / 256) := by
  have expSmall := exp_individualTail_sq_le_257 L (τ + 1) hC tail
  have hx : 0 ≤ Real.exp (-w) := (Real.exp_pos _).le
  have hx₁ : Real.exp (-w) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le)
  have dist : τ + 1 + 2 ≤ 3 * lane.b := by omega
  constructor
  · intro m _ P mem
    exact (evenDeletionRectangle_le_tail_square hL mem (by omega)
      (fun _ a _ b => dist.trans (lane.parked_moving m a b)) hx hx₁ hC hc decay fourPoint).trans expSmall
  · intro m _ t P mem
    exact (evenDeletionRectangle_le_tail_square hL mem (by omega)
      (fun _ a _ b => dist.trans (lane.moving_spectator m t a b)) hx hx₁ hC hc decay fourPoint).trans expSmall

theorem individualTail_small_at_log_radius (L : ℕ) (hL : 0 < L) {C c A : ℝ}
    (hC : 0 ≤ C) (hc : 0 ≤ c) (hA : 40 ≤ c * A)
    (size : 32 * (32 * C + 256 * C ^ 2) ≤ (L : ℝ) ^ 30) :
    individualTail L ⌈A * Real.log (L : ℝ)⌉₊ C c ≤ 1 / 32 := by
  let r := ⌈A * Real.log (L : ℝ)⌉₊
  have single : individualTail L r C c ≤ cavityTail L r C c := by
    unfold cavityTail
    have a : 0 ≤ individualTail L r C c := by unfold individualTail; positivity
    have b : 0 ≤ 256 * C ^ 2 * (L : ℝ) ^ 8 * Real.exp (-2 * c * r) := by positivity
    linarith only [a,b]
  have full := cavityTail_logarithmic L hL hC hc hA
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  have bound : (32 * C + 256 * C ^ 2) / (L : ℝ) ^ 30 ≤ 1 / 32 :=
    (div_le_iff₀ (pow_pos hL' _)).mpr (by linarith only [size])
  exact single.trans (full.trans bound)

/-- At the manuscript's constants, the schedule bound follows from the
two-point decay and the deleted-subgraph four-point inequality. -/
theorem lane_good_probability_from_four_point (lane : Lane L) (hL : 5 ≤ L) {τ : ℕ}
    (cut : 4 * τ + 2 < L) (gap : τ + 2 < 3 * lane.b) (small : 4 * (2 * τ + 1) ^ 4 < L)
    {w C c : ℝ} (hw : 0 < w) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (decay : ∀ u v : Vertex L, sourceCorrelation (graph L) (fun _ => Real.exp (-w)) u v ≤ C * Real.exp (-c * supDistance u v))
    (fourPoint : FourPointCrossBound (L := L) (Real.exp (-w)))
    (tail : individualTail L (τ + 1) C c ≤ 1 / 32) :
    let x := Real.exp (-w)
    let T := individualTail L (τ + 1) C c
    let η := cavityTail L (τ + 1) C c
    let ratio : ℝ := 257 / (1 / 512)
    (1 - (T + η * (2 * ratio + lane.M * L * ratio ^ 2))) *
      eventMass (tupleLaw x) (lane.typeAt 0) ≤ eventMass (tupleLaw x)
      (fun t => lane.typeAt 0 t ∧ (∀ i, lane.goodAt τ i (lane.run i.val t)) ∧
        ¬Large (graph L) supDistance (τ + 1) (lane.run (lane.M + 2) t).1) :=
  lane_good_probability_from_even_upper lane hL cut gap small hw hC hc decay
    (lane_even_rectangle_upper_from_four_point lane hL gap hw hC hc decay fourPoint tail)
    (tail.trans (by norm_num))

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayLaneFourPointBound

-- P1 SOURCE PaperA.RelayLatticeSharpness block
/-
module

public import PaperA.IsingXiFiniteCriterion

/-! Any finite free-set certificate, with its original neighbourhood
shape, implies decay of the canonical infinite-volume free correlation.
No periodic-to-infinite correlation comparison is assumed. -/

@[expose] public section
namespace PaperA.Ising.Xi
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising.FreeLatticeBox

theorem freeLimit_axis_le_exp_of_free_certificate {x α : ℝ} {R : ℕ}
    (C : FreeCertificate x R α) (hx : 0 ≤ x) (hx₁ : x ≤ 1) (hR : 0 < R)
    (hα : 0 < α) (hα₁ : α < 1) (n : ℕ) (d : Axis) :
    freeLimitCorrelation x (latticeAxisPoint d (n : ℤ)) ≤
      α⁻¹ * Real.exp (-(GibbsRegional.isingDecay α R * (n : ℝ))) := by
  unfold freeLimitCorrelation freeLimitPair
  apply ciSup_le
  intro r
  let z := latticeAxisPoint d (n : ℤ)
  have origin : InFreeCube r (0 : LatticeVertex) := by intro j; simp
  by_cases inside : InFreeCube r z
  · have hc : vertexOfLatticePoint origin = center r := by
      apply cubeLatticePoint_injective r
      rw [cubeLatticePoint_vertexOfLatticePoint, cubeLatticePoint_center]
    rw [freeVolumePair_eq origin inside, hc]
    let L := max (4*r+5) (4*R+4)
    have hL : 5 ≤ L := (by omega : 5 ≤ 4*r+5).trans (le_max_left _ _)
    let _ : NeZero L := ⟨by omega⟩
    have hroom : 4*r+4 ≤ L := (by omega : 4*r+4 ≤ 4*r+5).trans (le_max_left _ _)
    have hbox : 2*r+1 ≤ L := by omega
    let i := boxEmbedding hL hbox
    let u := i.vertex (center r)
    let v := i.vertex (vertexOfLatticePoint inside)
    have hdist : Torus.distance u v = n :=
      (distance_center_box_embedding hroom hbox _).trans (radialDistance_vertexOf_axis r n d inside)
    exact (sourceCorrelation_le_embedding i (fun _ => x) (fun _ => ⟨hx,hx₁⟩) _ _).trans (by
      have h := (torus_source_correlation_of_free_certificate hL (le_max_right _ _) C hR
        hα hα₁ hx₁ (fun _ => x) (fun _ => hx) (fun _ => le_rfl) u v).2
      simpa only [hdist,neg_mul] using h)
  · unfold freeVolumePair
    rw [dite_eq_right (fun h => inside h.2)]
    positivity

theorem freeLimitSubcriticalDecay_of_free_certificate {x α : ℝ} {R : ℕ}
    (C : FreeCertificate x R α) (hx : 0 ≤ x) (hx₁ : x ≤ 1) (hR : 0 < R)
    (hα : 0 < α) (hα₁ : α < 1) : FreeLimitSubcriticalDecay x :=
  ⟨GibbsRegional.isingDecay α R, GibbsRegional.isingDecay_pos hα hα₁ hR,
    α⁻¹, inv_pos.mpr hα, fun n => freeLimit_axis_le_exp_of_free_certificate C hx hx₁ hR hα hα₁ n 0⟩

theorem latticeSharpnessInput_iff_freeLimitSubcriticalDecay {K : ℝ} (hK : 0 < K) :
    LatticeSharpnessInput K ↔ FreeLimitSubcriticalDecay (Real.tanh K) := by
  have hx : 0 < Real.tanh K := by
    rw [Real.tanh_eq]
    exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith)))
      (add_pos (Real.exp_pos _) (Real.exp_pos _))
  have hx₁ : Real.tanh K ≤ 1 := (Real.tanh_lt_one _).le
  constructor
  · rintro ⟨R,α,hR,hα,hα₁,⟨C⟩⟩
    exact freeLimitSubcriticalDecay_of_free_certificate C hx.le hx₁ hR hα hα₁
  · intro h
    exact latticeSharpnessInput_of_free_limit hK (canonicalFreeIsingLimit hx hx₁ h)

theorem freeLimitSubcriticalDecay_of_paper_sharpness {w : ℝ} (hw : 0 < w)
    (sharpness : LatticeSharpnessInput (Real.artanh (Real.exp (-w)))) :
    FreeLimitSubcriticalDecay (Real.exp (-w)) := by
  have hpos : 0 < Real.exp (-w) := Real.exp_pos _
  have hlt : Real.exp (-w) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hw)
  have hx : Real.exp (-w) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith,hlt⟩
  have coupling : 0 < Real.artanh (Real.exp (-w)) := by
    have h := (Real.artanh_lt_artanh_iff
      (show (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 by constructor <;> norm_num) hx).mpr hpos
    simpa only [Real.artanh_zero] using h
  simpa only [Real.tanh_artanh hx] using
    (latticeSharpnessInput_iff_freeLimitSubcriticalDecay coupling).mp sharpness

end
end PaperA.Ising.Xi


-/
-- P1 END PaperA.RelayLatticeSharpness

-- P1 SOURCE PaperA.RelayPairCleanEvents block
/-
module

public import PaperA.RelayPairCatalogueProduct

/-! Small exterior components make the marked-pair contributions disjoint.
Their loss is the single-cavity diameter tail. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators NNReal
open PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Cubical PaperA.FiniteBadEvents
open PaperA.Relay.Current PaperA.Relay.Marked PaperA.Relay.Exchange

variable {L : ℕ} [NeZero L]

def smallExteriorPair (τ : ℕ) (P : SupportPair L) (X : Finset (Bond L)) : Prop :=
  HasMarks (graph L) (pairFamily P) X ∧
    ¬Large (graph L) supDistance (τ + 1) (removeMark X (markUnion (pairFamily P)))

theorem smallExteriorPair_pairType {U W : Set (Vertex L)} {wind : Bits (Fin 4)}
    {τ : ℕ} {P : SupportPair L} {X : Finset (Bond L)}
    (mem : P ∈ pairCatalogue U W wind) (good : smallExteriorPair τ P X) :
    PairType U W wind X := by
  have fits := (mem_pairCatalogue.mp mem).1
  exact ⟨⟨⟨P.1,good.1 _ (by simp [pairFamily]),fits.insideLeft,fits.classLeft⟩,
    ⟨P.2,good.1 _ (by simp [pairFamily]),fits.insideRight,fits.classRight⟩⟩⟩

theorem whole_large_is_mark (hL : 5 ≤ L) {τ : ℕ} (room : 2 * τ < L)
    (small : 4 * (2 * τ + 1) ^ 4 < L) {P : SupportPair L} {X A : Finset (Bond L)}
    (good : smallExteriorPair τ P X) (whole : Whole (graph L) X A) (size : L ≤ A.card) :
    A = P.1 ∨ A = P.2 := by
  by_contra absent
  obtain ⟨notLeft,notRight⟩ := not_or.mp absent
  have left := good.1 P.1 (by simp [pairFamily])
  have right := good.1 P.2 (by simp [pairFamily])
  have extSmall : ¬Large (graph L) supDistance (τ + 1) (removeMark X (unionEdges P)) := by
    simpa only [pairFamily,markUnion_two] using good.2
  have bound := non_mark_component_edges_le hL room whole left right notLeft notRight extSmall
  exact (not_lt_of_ge (size.trans bound)) small

theorem smallExteriorPair_unique (hL : 5 ≤ L) {τ : ℕ} (room : 2 * τ < L)
    (small : 4 * (2 * τ + 1) ^ 4 < L) {U W : Set (Vertex L)} (apart : Disjoint U W)
    {wind : Bits (Fin 4)} (i : Axis) (nonzero : wind i ≠ 0)
    {X : Finset (Bond L)} {P Q : SupportPair L}
    (p : P ∈ pairCatalogue U W wind) (q : Q ∈ pairCatalogue U W wind)
    (hp : smallExteriorPair τ P X) (hq : smallExteriorPair τ Q X) : P = Q := by
  have pData := (mem_pairCatalogue.mp p).1
  have ps := Finset.mem_product.mp (pairCatalogue_eq_product apart ▸ p)
  have qa := mem_windingCatalogue.mp ps.1
  have qb := mem_windingCatalogue.mp ps.2
  have ca := winding_support_ge_period hL i qa.2.2.1 (by rw [qa.2.2.2]; exact nonzero)
  have cb := winding_support_ge_period hL i qb.2.2.1 (by rw [qb.2.2.2]; exact nonzero)
  have qData := (mem_pairCatalogue.mp q).1
  have left := whole_large_is_mark hL room small hq (hp.1 P.1 (by simp [pairFamily])) ca
  have right := whole_large_is_mark hL room small hq (hp.1 P.2 (by simp [pairFamily])) cb
  apply Prod.ext
  · refine left.resolve_right fun eq => ?_
    obtain ⟨e,he⟩ := qa.1.nonempty
    exact Set.disjoint_left.mp apart (pData.insideLeft e he).1 (qData.insideRight e (eq ▸ he)).1
  · refine right.resolve_left fun eq => ?_
    obtain ⟨e,he⟩ := qb.1.nonempty
    exact Set.disjoint_left.mp apart (qData.insideLeft e (eq ▸ he)).1 (pData.insideRight e he).1

theorem sum_smallExteriorPair_le_pairType (hL : 5 ≤ L) {τ : ℕ} (room : 2 * τ < L)
    (small : 4 * (2 * τ + 1) ^ 4 < L) {x : ℝ} (hx : 0 ≤ x)
    {U W : Set (Vertex L)} (apart : Disjoint U W) {wind : Bits (Fin 4)} (i : Axis)
    (nonzero : wind i ≠ 0) :
    (∑ P ∈ pairCatalogue U W wind, eventMass (sectorLaw L x) (smallExteriorPair τ P)) ≤
      eventMass (sectorLaw L x) (PairType U W wind) := by
  unfold eventMass
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro X _
  by_cases some : ∃ P ∈ pairCatalogue U W wind, smallExteriorPair τ P X
  · obtain ⟨P,mem,good⟩ := some
    rw [Finset.sum_eq_single_of_mem P mem]
    · rw [ite_eq_left good,ite_eq_left (smallExteriorPair_pairType mem good)]
    · intro Q hQ ne
      exact ite_eq_right (fun cmp => ne (smallExteriorPair_unique hL room small apart i nonzero hQ mem cmp good))
  · have zero : (∑ P ∈ pairCatalogue U W wind,
        if smallExteriorPair τ P X then sectorLaw L x X else 0) = 0 :=
      Finset.sum_eq_zero fun P mem => ite_eq_right (fun good => some ⟨P,mem,good⟩)
    rw [zero]
    split
    · exact sectorLaw_nonneg L hx X
    · rfl

theorem cavity_single_diameter_tail (H : Finset (Bond L)) {w C c : ℝ}
    (hw : 0 < w) (hC : 0 ≤ C) (hc : 0 ≤ c) (radius : ℕ)
    (decay : ∀ u v : Vertex L, sourceCorrelation (graph L) (fun _ => Real.exp (-w)) u v ≤
      C * Real.exp (-c * supDistance u v)) :
    eventMass (nullSubgraphLaw (graph L) (cavityActivity H (fun _ => Real.exp (-w))) h)
        (Large (graph L) supDistance radius) ≤ individualTail L radius C c := by
  rw [cavityActivity_exp_eq H hw]
  let K : Bond L → ℝ≥0 := fun _ => currentCoupling w
  let y := maskedTanh H K
  have masked (u v : Vertex L) : sourceCorrelation (graph L) y u v ≤ C * Real.exp (-c * supDistance u v) :=
    (masked_correlation_le (graph L) H K u v).trans (by simpa only [K,tanh_currentCoupling hw] using decay u v)
  let μ := nullSubgraphLaw (graph L) y h
  have b := far_pair_event_le μ (nullSubgraphLaw_nonneg (graph L) y (maskedTanh_nonneg H K) h)
    supDistance radius (fun u v A => Reach (graph L) A u v) (16 * C * Real.exp (-c * radius))
    (by positivity) (fun u v dist => by
      refine (single_connection_null_le (graph L) y (maskedTanh_mem H K) h u v).trans ?_
      have weak : Real.exp (-c * supDistance u v) ≤ Real.exp (-c * radius) := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr dist) (neg_nonpos.mpr hc))
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((masked u v).trans (mul_le_mul_of_nonneg_left weak hC)) (by norm_num))
  have card : (Fintype.card (Vertex L) : ℝ) ^ 2 = (L : ℝ) ^ 8 := by
    have v : Fintype.card (Vertex L) = L ^ 4 := by simp [Vertex,Axis]
    rw [v,Nat.cast_pow,← pow_mul]
  rw [card] at b
  calc
    _ ≤ (L : ℝ) ^ 8 * (16 * C * Real.exp (-c * radius)) := b
    _ = _ := by unfold individualTail; ring

theorem smallExteriorPair_mass_ge {U W : Set (Vertex L)} {wind : Bits (Fin 4)} {P : SupportPair L}
    (mem : P ∈ pairCatalogue U W wind) {w C c : ℝ}
    (hw : 0 < w) (hC : 0 ≤ C) (hc : 0 ≤ c) (τ : ℕ)
    (decay : ∀ u v : Vertex L, sourceCorrelation (graph L) (fun _ => Real.exp (-w)) u v ≤
      C * Real.exp (-c * supDistance u v)) :
    (1 - individualTail L (τ + 1) C c) *
      eventMass (sectorLaw L (Real.exp (-w))) (HasMarks (graph L) (pairFamily P)) ≤
      eventMass (sectorLaw L (Real.exp (-w))) (smallExteriorPair τ P) := by
  let μ := sectorLaw L (Real.exp (-w))
  let H := cavity (graph L) (markUnion (pairFamily P))
  let y : Bond L → ℝ := cavityActivity H (fun _ => Real.exp (-w))
  let ν := nullSubgraphLaw (graph L) y h
  let D := Large (graph L) supDistance (τ + 1)
  have hn := (mem_pairCatalogue.mp mem).2
  have mass := marked_background_event_eq (graph L) h (pairFamily P) hn.1 hn.2
    (fun _ => (Real.exp_pos (-w)).le) (fun X => ¬D X)
  change eventMass μ (smallExteriorPair τ P) = eventMass μ (HasMarks (graph L) (pairFamily P)) *
    eventMass ν (fun X => ¬D X) at mass
  rw [mass,mul_comm (1 - individualTail L (τ + 1) C c)]
  apply mul_le_mul_of_nonneg_left _ (eventMass_nonneg_sector (Real.exp_pos (-w)).le _)
  have comp : eventMass ν D + eventMass ν (fun X => ¬D X) = 1 :=
    (eventMass_compl ν D).trans (nullSubgraphLaw_sum (graph L) y
      (cavityActivity_nonneg H (fun _ => (Real.exp_pos (-w)).le)) h)
  have bad : eventMass ν D ≤ individualTail L (τ + 1) C c := cavity_single_diameter_tail H hw hC hc _ decay
  linarith only [comp,bad]

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayPairCleanEvents

-- P1 SOURCE PaperA.RelaySeparatedPairs block
/-
module

public import PaperA.RelayPairCleanEvents

/-! The finite separated-pair inequalities. The even-model deletion
rectangle is the input supplied by the Ising covariance estimate. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Cubical PaperA.FiniteBadEvents
open PaperA.Relay.Current PaperA.Relay.Marked PaperA.Relay.Exchange

variable {L : ℕ} [NeZero L]

theorem oneMarkSummand_nonneg {x : ℝ} (hx : 0 ≤ x) (A : Finset (Bond L)) :
    0 ≤ oneMarkSummand (graph L) (fun _ => x) h A := by
  have hw : 0 ≤ sourceWeight (fun _ : Bond L => x) A :=
    Finset.prod_nonneg fun _ _ => hx
  have hZ (B : Finset (Bond L)) : 0 < nullPartition (graph L)
      (cavityActivity (cavity (graph L) B) (fun _ => x)) h :=
    nullPartition_pos _ (cavityActivity_nonneg _ (fun _ => hx)) _
  exact div_nonneg (mul_nonneg hw (hZ A).le) (nullPartition_pos (graph L) (fun _ => hx) h).le

theorem windingWeight_nonneg {x : ℝ} (hx : 0 ≤ x) (U : Set (Vertex L)) (wind : Bits (Fin 4)) :
    0 ≤ windingWeight x U wind := Finset.sum_nonneg fun A _ => oneMarkSummand_nonneg hx A

theorem pairMarkSum_bounds_of_even_rectangle {x R : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1)
    {U W : Set (Vertex L)} (apart : Disjoint U W) {wind : Bits (Fin 4)}
    (rectangle : ∀ P ∈ pairCatalogue U W wind,
      1 ≤ evenDeletionRectangle (graph L) (fun _ => x) P ∧
        evenDeletionRectangle (graph L) (fun _ => x) P ≤ R) :
    (1 / 256 : ℝ) * (windingWeight x U wind * windingWeight x W wind) ≤ pairMarkSum x U W wind ∧
      pairMarkSum x U W wind ≤ (256 * R) * (windingWeight x U wind * windingWeight x W wind) := by
  let F (A : Finset (Bond L)) := oneMarkSummand (graph L) (fun _ => x) h A
  let product (P : SupportPair L) := F P.1 * F P.2
  have productSum : (∑ P ∈ pairCatalogue U W wind, product P) =
      windingWeight x U wind * windingWeight x W wind := winding_pair_product_sum x U W wind apart
  have point (P : SupportPair L) (mem : P ∈ pairCatalogue U W wind) :
      (1 / 256 : ℝ) * product P ≤ eventMass (sectorLaw L x) (HasMarks (graph L) (pairFamily P)) ∧
      eventMass (sectorLaw L x) (HasMarks (graph L) (pairFamily P)) ≤ (256 * R) * product P := by
    obtain ⟨fit,cyc,whole⟩ := mem_pairCatalogue.mp mem
    have disj := inside_disjoint_supports apart fit.insideLeft fit.insideRight
    have exactMass : eventMass (sectorLaw L x) (HasMarks (graph L) (pairFamily P)) =
        product P * nullDeletionRectangle (graph L) (fun _ => x) h P :=
      pair_mark_probability_eq_rectangle (graph L) _ (fun _ => hx) h P disj cyc whole
    have cmp := null_even_deletion_rectangle (graph L) (fun _ => x) (fun _ => ⟨hx,hx₁⟩) h P
    have lo := (div_le_div_of_nonneg_right (rectangle P mem).1 (by norm_num : (0 : ℝ) ≤ 256)).trans cmp.1
    have hi := cmp.2.trans (mul_le_mul_of_nonneg_left (rectangle P mem).2 (by norm_num : (0 : ℝ) ≤ 256))
    have hp : 0 ≤ product P := mul_nonneg (oneMarkSummand_nonneg hx _) (oneMarkSummand_nonneg hx _)
    rw [exactMass,mul_comm (product P)]
    exact ⟨mul_le_mul_of_nonneg_right lo hp,mul_le_mul_of_nonneg_right hi hp⟩
  rw [← productSum,Finset.mul_sum,Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun P h => (point P h).1,Finset.sum_le_sum fun P h => (point P h).2⟩

theorem separated_pairs_from_even_rectangle (hL : 5 ≤ L) {τ : ℕ} (room : 2 * τ < L)
    (small : 4 * (2 * τ + 1) ^ 4 < L) {U W : Set (Vertex L)} (apart : Disjoint U W)
    {wind : Bits (Fin 4)} (i : Axis) (nonzero : wind i ≠ 0)
    {w C c R : ℝ} (hw : 0 < w) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (decay : ∀ u v : Vertex L, sourceCorrelation (graph L) (fun _ => Real.exp (-w)) u v ≤
      C * Real.exp (-c * supDistance u v))
    (rectangle : ∀ P ∈ pairCatalogue U W wind,
      1 ≤ evenDeletionRectangle (graph L) (fun _ => Real.exp (-w)) P ∧
        evenDeletionRectangle (graph L) (fun _ => Real.exp (-w)) P ≤ R)
    (tail : individualTail L (τ + 1) C c ≤ 1) :
    let x := Real.exp (-w)
    let T := individualTail L (τ + 1) C c
    let weights := windingWeight x U wind * windingWeight x W wind
    let probability := eventMass (sectorLaw L x) (PairType U W wind)
    (1 - T) / 256 * weights ≤ probability ∧ probability ≤ pairMarkSum x U W wind ∧
      pairMarkSum x U W wind ≤ (256 * R) * weights := by
  intro x T weights probability
  have hx : 0 ≤ x := (Real.exp_pos _).le
  have hx₁ : x ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le)
  have hT : 0 ≤ 1 - T := sub_nonneg.mpr tail
  have interval := pairMarkSum_bounds_of_even_rectangle hx hx₁ apart rectangle
  have total : (1 - T) * pairMarkSum x U W wind ≤ probability := by
    calc
      _ = ∑ P ∈ pairCatalogue U W wind,
          (1 - T) * eventMass (sectorLaw L x) (HasMarks (graph L) (pairFamily P)) := by
        unfold pairMarkSum
        rw [Finset.mul_sum]
      _ ≤ ∑ P ∈ pairCatalogue U W wind, eventMass (sectorLaw L x) (smallExteriorPair τ P) :=
        Finset.sum_le_sum fun P h => smallExteriorPair_mass_ge h hw hC hc τ decay
      _ ≤ _ := sum_smallExteriorPair_le_pairType hL room small hx apart i nonzero
  refine ⟨?_,pairType_mass_le_pairMarkSum hL hx apart,interval.2⟩
  calc
    _ = (1 - T) * ((1 / 256 : ℝ) * weights) := by ring
    _ ≤ (1 - T) * pairMarkSum x U W wind := mul_le_mul_of_nonneg_left interval.1 hT
    _ ≤ probability := total

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelaySeparatedPairs

-- P1 SOURCE PaperA.RelayWindingWeightTranslation block
/-
module

public import PaperA.RelayPairCatalogueProduct

/-! Translation preserves the winding list and its one-mark weights,
including the zero-winding partition function of the deleted graph. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus PaperA.Cubical
open PaperA.FK.Torus.IsingGeometry
open PaperA.Relay.Current PaperA.Relay.Marked PaperA.Relay.Exchange

variable {L : ℕ} [NeZero L]

theorem translated_markedVertices_iff (hL : 5 ≤ L) (s : Vertex L)
    (A : Finset (Bond L)) (v : Vertex L) :
    v + s ∈ markedVertices (graph L) (translated hL s A) ↔ v ∈ markedVertices (graph L) A := by
  let f := translationRelabel hL s
  constructor
  · rintro ⟨e,he,hit⟩
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp he
    exact ⟨a,ha,(relabel_hits_singleton f v a).mp hit⟩
  · rintro ⟨a,ha,hit⟩
    exact ⟨f.edge a,Finset.mem_map.mpr ⟨a,ha,rfl⟩,(relabel_hits_singleton f v a).mpr hit⟩

theorem translated_cavity_iff (hL : 5 ≤ L) (s : Vertex L)
    (A : Finset (Bond L)) (e : Bond L) :
    (translationRelabel hL s).edge e ∈ cavity (graph L) (translated hL s A) ↔ e ∈ cavity (graph L) A := by
  have hit : Hits (graph L) (markedVertices (graph L) (translated hL s A)) ((translationRelabel hL s).edge e) ↔
      Hits (graph L) (markedVertices (graph L) A) e := by
    have vtx (v : Vertex L) : (translationRelabel hL s).vertex v = v + s := rfl
    rcases (translationRelabel hL s).ends e with ⟨a,b⟩ | ⟨a,b⟩
    · simpa only [Hits,a,b,vtx] using (or_congr
        (translated_markedVertices_iff hL s A ((graph L).src e))
        (translated_markedVertices_iff hL s A ((graph L).dst e)))
    · have eq := or_congr
        (translated_markedVertices_iff hL s A ((graph L).dst e))
        (translated_markedVertices_iff hL s A ((graph L).src e))
      simpa only [Hits,a,b,vtx,or_comm] using eq
  exact mem_cavity.trans ((not_congr hit).trans mem_cavity.symm)

theorem translated_subset_cavity_iff (hL : 5 ≤ L) (s : Vertex L) (A B : Finset (Bond L)) :
    translated hL s B ⊆ cavity (graph L) (translated hL s A) ↔ B ⊆ cavity (graph L) A := by
  constructor
  · intro sub e he
    exact (translated_cavity_iff hL s A e).mp (sub (Finset.mem_map.mpr ⟨e,he,rfl⟩))
  · intro sub e he
    obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp he
    exact (translated_cavity_iff hL s A d).mpr (sub hd)

theorem translated_null_iff (hL : 5 ≤ L) (s : Vertex L) (B : Finset (Bond L)) :
    NullSubgraph (graph L) h (translated hL s B) ↔ NullSubgraph (graph L) h B := by
  constructor
  · rintro ⟨ev,win⟩
    have ev' := (translated_even_iff hL s B).mp ev
    exact ⟨ev',(winding_translate_even hL s B ev').symm.trans win⟩
  · rintro ⟨ev,win⟩
    exact ⟨(translated_even_iff hL s B).mpr ev,(winding_translate_even hL s B ev).trans win⟩

theorem translated_cavity_nullPartition (hL : 5 ≤ L) (s : Vertex L) (x : ℝ) (A : Finset (Bond L)) :
    nullPartition (graph L) (cavityActivity (cavity (graph L) (translated hL s A)) (fun _ => x)) h =
      nullPartition (graph L) (cavityActivity (cavity (graph L) A) (fun _ => x)) h := by
  let y := cavityActivity (cavity (graph L) (translated hL s A)) (fun _ : Bond L => x)
  let z := cavityActivity (cavity (graph L) A) (fun _ : Bond L => x)
  change (∑ B, nullPoint (graph L) y h B) = ∑ B, nullPoint (graph L) z h B
  rw [← Equiv.sum_comp (translatedEquiv hL s) (nullPoint (graph L) y h)]
  apply Finset.sum_congr rfl
  intro B _
  change nullPoint (graph L) y h (translated hL s B) = nullPoint (graph L) z h B
  dsimp only [y,z]
  rw [nullPoint_cavity_eq_weight_ite,nullPoint_cavity_eq_weight_ite]
  have hw : sourceWeight (fun _ => x) (translated hL s B) = sourceWeight (fun _ => x) B :=
    (translationRelabel hL s).sourceWeight_map B (fun _ => x)
  have compare : NullSubgraph (graph L) h (translated hL s B) ∧
      translated hL s B ⊆ cavity (graph L) (translated hL s A) ↔
      NullSubgraph (graph L) h B ∧ B ⊆ cavity (graph L) A :=
    and_congr (translated_null_iff hL s B) (translated_subset_cavity_iff hL s A B)
  by_cases yes : NullSubgraph (graph L) h B ∧ B ⊆ cavity (graph L) A
  · rw [ite_eq_left (compare.mpr yes),ite_eq_left yes,hw]
  · rw [ite_eq_right (fun left => yes (compare.mp left)),ite_eq_right yes]

theorem oneMarkSummand_translate (hL : 5 ≤ L) (s : Vertex L) (x : ℝ) (A : Finset (Bond L)) :
    oneMarkSummand (graph L) (fun _ => x) h (translated hL s A) = oneMarkSummand (graph L) (fun _ => x) h A := by
  have hw : sourceWeight (fun _ => x) (translated hL s A) = sourceWeight (fun _ => x) A :=
    (translationRelabel hL s).sourceWeight_map A (fun _ => x)
  unfold oneMarkSummand
  rw [hw,translated_cavity_nullPartition]

theorem windingCatalogue_translate (hL : 5 ≤ L) (s : Vertex L) (i : Axis) (r : ℕ)
    (a : Vertex L) (wind : Bits (Fin 4)) {A : Finset (Bond L)}
    (mem : A ∈ windingCatalogue (tube i r a) wind) :
    translated hL s A ∈ windingCatalogue (tube i r (a + s)) wind := by
  obtain ⟨whole,inside,ev,wi⟩ := mem_windingCatalogue.mp mem
  let comp : TubeComponent A (tube i r a) wind := ⟨A,whole,inside,wi⟩
  let moved := translateMark hL s i r ev comp
  exact mem_windingCatalogue.mpr ⟨moved.whole,moved.contained,(translated_even_iff hL s A).mpr ev,moved.winding⟩

theorem windingCatalogue_translate_iff (hL : 5 ≤ L) (s : Vertex L) (i : Axis) (r : ℕ)
    (a : Vertex L) (wind : Bits (Fin 4)) (A : Finset (Bond L)) :
    translated hL s A ∈ windingCatalogue (tube i r (a + s)) wind ↔
      A ∈ windingCatalogue (tube i r a) wind := by
  constructor
  · intro mem
    have back := windingCatalogue_translate hL (-s) i r (a + s) wind mem
    simpa only [translated_cancel,add_neg_cancel_right] using back
  · exact windingCatalogue_translate hL s i r a wind

theorem windingWeight_axis_independent (hL : 5 ≤ L) (x : ℝ) (i : Axis) (r : ℕ)
    (a b : Vertex L) (wind : Bits (Fin 4)) :
    windingWeight x (tube i r a) wind = windingWeight x (tube i r b) wind := by
  let s := b - a
  have shift : a + s = b := by simp [s]
  let move := (translatedEquiv hL s).toEmbedding
  have map : (windingCatalogue (tube i r a) wind).map move = windingCatalogue (tube i r b) wind := by
    ext B
    obtain ⟨A,rfl⟩ := (translatedEquiv hL s).surjective B
    change (translatedEquiv hL s) A ∈ (windingCatalogue (tube i r a) wind).map move ↔
      translated hL s A ∈ windingCatalogue (tube i r b) wind
    rw [← shift,windingCatalogue_translate_iff]
    simpa only [Equiv.symm_apply_apply] using
      (Finset.mem_map_equiv (s := windingCatalogue (tube i r a) wind)
        (f := translatedEquiv hL s) (b := translatedEquiv hL s A))
  rw [windingWeight,windingWeight,← map,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro A _
  exact (oneMarkSummand_translate hL s x A).symm

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayWindingWeightTranslation
