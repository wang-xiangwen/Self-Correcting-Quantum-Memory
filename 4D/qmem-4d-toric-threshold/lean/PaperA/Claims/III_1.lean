module

public import PaperA.NativeTorusMagneticCurvature

/-!
# III.1 · Quantum memory threshold

Paper label: core:thm:threshold.

Checked Lean declarations:
- `PaperA.LowTemperature.native_thermal_frame_threshold`

The following Lean source blocks belong to this result. The build restores each
block to its original module so that shared imports and private declarations
retain their original scope.
-/

-- P1 SOURCE PaperA.IsingCriticalFieldInterpolation block
/-
module

public import PaperA.IsingStaticFieldOrder
public import PaperA.IsingTwoFaceAffineResponse

/-! Finite-volume response to an affine change in bond couplings and
site fields. The interpolation sign uses a three-spin GHS bound along
the interpolation. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section

open scoped Classical
open PaperA.FK PaperA.Ising

variable {V E : Type*} [Fintype V] [Fintype E]

def fieldIsingAverage (G : Graph V E) (K : E → ℝ) (b : V → ℝ) (f : Bits V → ℝ) : ℝ :=
  (∑ σ, f σ * fieldIsingWeight G K b 1 σ) / fieldIsingPartition G K b 1

def fieldIsingCovariance (G : Graph V E) (K : E → ℝ) (b : V → ℝ) (f g : Bits V → ℝ) : ℝ :=
  fieldIsingAverage G K b (fun σ => f σ * g σ) -
    fieldIsingAverage G K b f * fieldIsingAverage G K b g

def siteSpin (x : V) (σ : Bits V) : ℝ := spinSign (σ x)

def bondSpin (G : Graph V E) (e : E) (σ : Bits V) : ℝ :=
  spinSign (σ (G.src e) + σ (G.dst e))

private theorem fieldIsingAverage_add (G : Graph V E) (K : E → ℝ) (b : V → ℝ)
    (f g : Bits V → ℝ) :
    fieldIsingAverage G K b (fun σ => f σ + g σ) =
      fieldIsingAverage G K b f + fieldIsingAverage G K b g := by
  simp only [fieldIsingAverage, add_mul, Finset.sum_add_distrib, add_div]

private theorem fieldIsingAverage_sum {I : Type*} [Fintype I] (G : Graph V E) (K : E → ℝ)
    (b : V → ℝ) (a : I → ℝ) (f : I → Bits V → ℝ) :
    fieldIsingAverage G K b (fun σ => ∑ i, a i * f i σ) =
      ∑ i, a i * fieldIsingAverage G K b (f i) := by
  unfold fieldIsingAverage
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, Finset.sum_div, mul_div_assoc]

private theorem fieldIsingCovariance_add (G : Graph V E) (K : E → ℝ) (b : V → ℝ)
    (f g₁ g₂ : Bits V → ℝ) :
    fieldIsingCovariance G K b f (fun σ => g₁ σ + g₂ σ) =
      fieldIsingCovariance G K b f g₁ + fieldIsingCovariance G K b f g₂ := by
  unfold fieldIsingCovariance
  simp only [mul_add, fieldIsingAverage_add]
  ring

private theorem fieldIsingCovariance_sum {I : Type*} [Fintype I] (G : Graph V E) (K : E → ℝ)
    (b : V → ℝ) (f : Bits V → ℝ) (a : I → ℝ) (g : I → Bits V → ℝ) :
    fieldIsingCovariance G K b f (fun σ => ∑ i, a i * g i σ) =
      ∑ i, a i * fieldIsingCovariance G K b f (g i) := by
  have arrange (σ : Bits V) : f σ * (∑ i, a i * g i σ) = ∑ i, a i * (f σ * g i σ) := by
    simp only [Finset.mul_sum, mul_left_comm (f σ)]
  unfold fieldIsingCovariance
  simp only [arrange, fieldIsingAverage_sum, Finset.mul_sum, mul_left_comm (fieldIsingAverage G K b f),
    ← Finset.sum_sub_distrib, mul_sub]

/-- The response in each bond and each site is its truncated expectation
with the observable. Both paths use the same affine parameter. -/
theorem hasDerivAt_fieldIsingAverage_affine (G : Graph V E) (K J : E → ℝ)
    (b h : V → ℝ) (f : Bits V → ℝ) (t : ℝ) :
    let Kt := isingAffineCouplings K J t
    let bt := fun x => b x + t * h x
    HasDerivAt (fun s => fieldIsingAverage G (isingAffineCouplings K J s)
      (fun x => b x + s * h x) f)
      ((∑ e, J e * fieldIsingCovariance G Kt bt f (bondSpin G e)) +
        ∑ x, h x * fieldIsingCovariance G Kt bt f (siteSpin x)) t := by
  intro Kt bt
  let score (σ : Bits V) := (∑ e, J e * bondSpin G e σ) + ∑ x, h x * siteSpin x σ
  let W (s : ℝ) := fieldIsingWeight G (isingAffineCouplings K J s) (fun x => b x + s * h x) 1
  have changeWeight (σ : Bits V) (s : ℝ) :
      W s σ = fieldIsingWeight G K b 1 σ * Real.exp (s * score σ) := by
    have site (s : ℝ) :
        fieldSpinScore (fun x => b x + s * h x) σ =
          fieldSpinScore b σ + s * fieldSpinScore h σ := by
      simp only [fieldSpinScore, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    unfold W fieldIsingWeight
    rw [isingWeight_affine, site]
    simp only [one_mul, score, bondSpin, siteSpin, fieldSpinScore, mul_add, Real.exp_add]
    ring
  have response (σ : Bits V) : HasDerivAt (fun s => W s σ) (W t σ * score σ) t := by
    simp only [changeWeight]
    convert (((hasDerivAt_id t).mul_const (score σ)).exp.const_mul (fieldIsingWeight G K b 1 σ)) using 1
    · rfl
    · simp only [id_eq, one_mul]
      exact mul_assoc _ _ _
  let N (s : ℝ) := ∑ σ, f σ * W s σ
  let Z (s : ℝ) := ∑ σ, W s σ
  have hN : HasDerivAt N (∑ σ, f σ * (W t σ * score σ)) t := by
    apply HasDerivAt.fun_sum
    intro σ _
    exact (response σ).const_mul _
  have hZ : HasDerivAt Z (∑ σ, W t σ * score σ) t :=
    HasDerivAt.fun_sum (fun σ _ => response σ)
  have hZpos : 0 < Z t := fieldIsingPartition_pos _ _ _ _
  have raw : HasDerivAt (fun s => N s / Z s) (fieldIsingCovariance G Kt bt f score) t := by
    convert hN.div hZ hZpos.ne' using 1
    unfold fieldIsingCovariance fieldIsingAverage
    change (∑ σ, f σ * score σ * W t σ) / Z t -
      (∑ σ, f σ * W t σ) / Z t * ((∑ σ, score σ * W t σ) / Z t) = _
    have hnum (σ : Bits V) : f σ * score σ * W t σ = f σ * (W t σ * score σ) := by ring
    have hscore (σ : Bits V) : score σ * W t σ = W t σ * score σ := mul_comm _ _
    simp only [hnum, hscore, N]
    field_simp [hZpos.ne']
  have split : fieldIsingCovariance G Kt bt f score =
      (∑ e, J e * fieldIsingCovariance G Kt bt f (bondSpin G e)) +
        ∑ x, h x * fieldIsingCovariance G Kt bt f (siteSpin x) := by
    simp only [score, fieldIsingCovariance_add, fieldIsingCovariance_sum]
  rw [split] at raw
  exact raw

theorem fieldIsingAverage_site_mono (G : Graph V E) (K : E → ℝ) (ferro : ∀ e, 0 ≤ K e)
    {a b : V → ℝ} (le : ∀ x, a x ≤ b x) (u : V) :
    fieldIsingAverage G K a (siteSpin u) ≤ fieldIsingAverage G K b (siteSpin u) := by
  change fieldIsingMagnetization G K a u 1 ≤ fieldIsingMagnetization G K b u 1
  obtain ⟨M, hM⟩ := fieldOrderedBondCouplings_of_nonneg G K ferro a b u u le
  rw [← fieldIsingBondMarginal_first_mean G K a 1 u u, ← fieldIsingBondMarginal_first_mean G K b 1 u u]
  unfold spinPairExpectation
  calc
    _ = ∑ x, ∑ y, spinSign x.1 * M x y := by simp only [← Finset.mul_sum, hM.lowerMarginal]
    _ ≤ ∑ x, ∑ y, spinSign y.1 * M x y := by
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
      rcases (hM.nonneg x y).eq_or_lt with hz | hp
      · rw [← hz, mul_zero, mul_zero]
      · exact mul_le_mul_of_nonneg_right (hM.ordered x y hp).1 hp.le
    _ = _ := by rw [Finset.sum_comm]; simp only [← Finset.mul_sum, hM.upperMarginal]

theorem fieldIsingCovariance_site_nonneg (G : Graph V E) (K : E → ℝ) (ferro : ∀ e, 0 ≤ K e)
    (b : V → ℝ) (u v : V) :
    0 ≤ fieldIsingCovariance G K b (siteSpin u) (siteSpin v) := by
  let d (x : V) : ℝ := if x = v then 1 else 0
  let μ (t : ℝ) := fieldIsingAverage G K (fun x => b x + t * d x) (siteSpin u)
  have dpos (x : V) : 0 ≤ d x := by dsimp only [d]; split <;> norm_num
  have monotone : Monotone μ := fun _ _ hab => fieldIsingAverage_site_mono G K ferro
    (fun x => add_le_add_right (mul_le_mul_of_nonneg_right hab (dpos x)) (b x)) u
  have fixed (t : ℝ) : isingAffineCouplings K (fun _ => 0) t = K := by
    funext e
    simp only [isingAffineCouplings, mul_zero, add_zero]
  have atZero : (fun x => b x + (0 : ℝ)) = b := funext fun _ => add_zero _
  have response := hasDerivAt_fieldIsingAverage_affine G K (fun _ => 0) b d (siteSpin u) 0
  dsimp only at response
  have dh : HasDerivAt μ (fieldIsingCovariance G K b (siteSpin u) (siteSpin v)) 0 := by
    simp only [fixed, zero_mul, Finset.sum_const_zero, zero_add, d, ite_mul, one_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at response
    rw [atZero] at response
    exact response
  have h : 0 ≤ deriv μ 0 := monotone.deriv_nonneg
  rwa [dh.deriv] at h

def changedBondSlope (S : Finset E) (e : E) : ℝ :=
  if e ∈ S then 1 else 0

omit [Fintype E] in
private theorem incident_sum_le (G : Graph V E) (S : Finset E) (D : ℕ) {c : V → ℝ}
    (nonneg : ∀ x, 0 ≤ c x)
    (degree : ∀ x, (S.filter fun e => G.src e = x).card +
      (S.filter fun e => G.dst e = x).card ≤ D) :
    (∑ e ∈ S, (c (G.src e) + c (G.dst e))) ≤ (D : ℝ) * ∑ x, c x := by
  have fibers (g : E → V) :
      (∑ e ∈ S, c (g e)) = ∑ x, ((S.filter fun e => g e = x).card : ℝ) * c x := by
    rw [← Finset.sum_fiberwise S g (fun e => c (g e))]
    apply Finset.sum_congr rfl
    intro x _
    calc
      _ = ∑ _e ∈ S.filter (fun e => g e = x), c x := by
        apply Finset.sum_congr rfl
        intro e he
        rw [(Finset.mem_filter.mp he).2]
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_add_distrib, fibers G.src, fibers G.dst, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast degree x) (nonneg x)

/-- Along the shift in field and selected bond couplings, the center
magnetization decreases when the field slope dominates the GHS bound.
The degree counts the two incidences of a self-loop separately. -/
theorem fieldIsingMagnetization_antitone_of_interpolation
    (G : Graph V E) (K : E → ℝ) (b : V → ℝ) (u : V) (S : Finset E) (D : ℕ)
    {M a t₀ t₁ : ℝ} (hM : 0 ≤ M) (slope : (D : ℝ) * M ≤ a)
    (degree : ∀ x, (S.filter fun e => G.src e = x).card +
      (S.filter fun e => G.dst e = x).card ≤ D) :
    let Kt t := isingAffineCouplings K (changedBondSlope S) t
    let bt (t : ℝ) (x : V) := b x + t * (-a)
    (∀ t ∈ Set.Icc t₀ t₁, ∀ e, 0 ≤ Kt t e) →
    (∀ t ∈ Set.Icc t₀ t₁, ∀ e ∈ S,
      let μ := fieldIsingAverage G (Kt t) (bt t)
      μ (siteSpin (G.src e)) ≤ M ∧ μ (siteSpin (G.dst e)) ≤ M) →
    (∀ t ∈ Set.Icc t₀ t₁, ∀ e ∈ S,
      let μ := fieldIsingAverage G (Kt t) (bt t)
      let cov := fieldIsingCovariance G (Kt t) (bt t) (siteSpin u)
      cov (bondSpin G e) ≤ cov (siteSpin (G.src e)) * μ (siteSpin (G.dst e)) +
        cov (siteSpin (G.dst e)) * μ (siteSpin (G.src e))) →
    AntitoneOn (fun t => fieldIsingMagnetization G (Kt t) (bt t) u 1) (Set.Icc t₀ t₁) := by
  intro Kt bt ferro means ghs
  let μ (t : ℝ) := fieldIsingAverage G (Kt t) (bt t)
  let cov (t : ℝ) := fieldIsingCovariance G (Kt t) (bt t) (siteSpin u)
  let m (t : ℝ) := μ t (siteSpin u)
  have response (t : ℝ) :
      HasDerivAt m ((∑ e ∈ S, cov t (bondSpin G e)) - a * ∑ x, cov t (siteSpin x)) t := by
    have h := hasDerivAt_fieldIsingAverage_affine G K (changedBondSlope S) b (fun _ => -a) (siteSpin u) t
    change HasDerivAt m ((∑ e, changedBondSlope S e * cov t (bondSpin G e)) +
      ∑ x, (-a) * cov t (siteSpin x)) t at h
    rw [← Finset.mul_sum, neg_mul, ← sub_eq_add_neg] at h
    simpa only [changedBondSlope, ite_mul, one_mul, zero_mul, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter] using h
  change AntitoneOn m (Set.Icc t₀ t₁)
  apply antitoneOn_of_deriv_nonpos (convex_Icc t₀ t₁)
    (fun t _ => (response t).continuousAt.continuousWithinAt)
    (fun t _ => (response t).differentiableAt.differentiableWithinAt)
  intro t ht
  have within : t ∈ Set.Icc t₀ t₁ := interior_subset ht
  let c (x : V) := cov t (siteSpin x)
  have nonneg (x : V) : 0 ≤ c x := fieldIsingCovariance_site_nonneg G _ (ferro t within) _ _ _
  have bondBound : (∑ e ∈ S, cov t (bondSpin G e)) ≤ M * ∑ e ∈ S, (c (G.src e) + c (G.dst e)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e he
    obtain ⟨src, dst⟩ := means t within e he
    have bound := add_le_add (mul_le_mul_of_nonneg_left dst (nonneg (G.src e)))
      (mul_le_mul_of_nonneg_left src (nonneg (G.dst e)))
    exact (ghs t within e he).trans (bound.trans_eq (by ring))
  rw [(response t).deriv]
  apply sub_nonpos.mpr
  calc
    _ ≤ M * ∑ e ∈ S, (c (G.src e) + c (G.dst e)) := bondBound
    _ ≤ M * ((D : ℝ) * ∑ x, c x) := mul_le_mul_of_nonneg_left (incident_sum_le G S D nonneg degree) hM
    _ = ((D : ℝ) * M) * ∑ x, c x := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right slope (Finset.sum_nonneg fun x _ => nonneg x)

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingCriticalFieldInterpolation

-- P1 SOURCE PaperA.IsingCurrentClosedCutFactorization block
/-
module

public import PaperA.RelayCurrentFactor
public import PaperA.IsingFirstExit

/-! Factorization of integer-current mass across a closed cut. The
outside event may depend on the full integer counts. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Relay.Current

noncomputable section
open scoped Classical BigOperators ENNReal NNReal
open PaperA.FK PaperA.Ising

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Keep the multiplicities of the selected edges only. -/
def restrictCounts (H : Finset E) (n : E → ℕ) : E → ℕ :=
  fun e => if e ∈ H then n e else 0

/-- The part of a source vector carried by a given vertex set. -/
def restrictSources (S : Finset V) (a : Bits V) : Bits V :=
  fun v => if v ∈ S then a v else 0

private theorem restrictCounts_supported (H : Finset E) (n : E → ℕ) :
    Supported H (restrictCounts H n) :=
  fun _ h => ite_eq_right h

private theorem outside_internal_boundary_zero (G : Graph V E) (S : Finset V)
    {n : E → ℕ} (support : Supported (internalEdges G S) n) {v : V} (hv : v ∉ S) :
    multiplicityBoundary G n v = 0 := by
  simp only [multiplicityBoundary,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct]
  apply Finset.sum_eq_zero
  intro e _
  by_cases he : e ∈ internalEdges G S
  · have ends := (Finset.mem_filter.mp he).2
    have ns : G.src e ≠ v := fun eq => hv (eq ▸ ends.1)
    have nd : G.dst e ≠ v := fun eq => hv (eq ▸ ends.2)
    simp [incident,ns,nd,Ne.symm ns,Ne.symm nd]
  · simp [support e he]

private theorem boundary_add_counts (G : Graph V E) (n m : E → ℕ) :
    multiplicityBoundary G (n+m) = multiplicityBoundary G n + multiplicityBoundary G m := by
  unfold multiplicityBoundary
  have cast : (fun e => ((n+m) e : Bit)) = (fun e => (n e : Bit)) + (fun e => (m e : Bit)) := by
    funext e
    simp only [Pi.add_apply,Nat.cast_add]
  rw [cast,map_add]

private theorem internalOutside_disjoint (G : Graph V E) (S : Finset V) :
    Disjoint (internalEdges G S) (internalEdges G (Finset.univ \ S)) := by
  apply Finset.disjoint_left.mpr
  intro e left right
  exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp right).2.1).2 (Finset.mem_filter.mp left).2.1

private theorem restrictCounts_sum_of_support {H J : Finset E} (disj : Disjoint H J)
    {n : E → ℕ} (support : Supported (H ∪ J) n) :
    restrictCounts H n + restrictCounts J n = n := by
  funext e
  by_cases h : e ∈ H
  · have hn : e ∉ J := fun hj => Finset.disjoint_left.mp disj h hj
    simp [restrictCounts,h,hn]
  · by_cases j : e ∈ J
    · simp [restrictCounts,h,j]
    · have hz := support e (by simp [h,j])
      simp [restrictCounts,h,j,hz]

private theorem currentWeight_add_of_disjoint {H J : Finset E} (disj : Disjoint H J)
    (K : E → ℝ≥0) {n m : E → ℕ} (hn : Supported H n) (hm : Supported J m) :
    currentWeight K (n+m) = currentWeight K n * currentWeight K m := by
  simp only [currentWeight,totalWeight,← Finset.prod_mul_distrib,Pi.add_apply]
  apply Finset.prod_congr rfl
  intro e _
  by_cases he : e ∈ H
  · have hz := hm e (fun hj => Finset.disjoint_left.mp disj he hj)
    simp [hz]
  · simp [hn e he]

private def currentCutEquiv (G : Graph V E) (S : Finset V) (a : Bits V) :
    CurrentOn G (internalEdges G S ∪ internalEdges G (Finset.univ \ S)) a ≃
      CurrentOn G (internalEdges G S) (restrictSources S a) ×
        CurrentOn G (internalEdges G (Finset.univ \ S)) (restrictSources (Finset.univ \ S) a) := by
  let I := internalEdges G S
  let J := internalEdges G (Finset.univ \ S)
  have disj : Disjoint I J := internalOutside_disjoint G S
  refine
    { toFun := ?_
      invFun := ?_
      left_inv := ?_
      right_inv := ?_ }
  · intro n
    let l := restrictCounts I n.val
    let r := restrictCounts J n.val
    have lSupport : Supported I l := restrictCounts_supported _ _
    have rSupport : Supported J r := restrictCounts_supported _ _
    have charge : multiplicityBoundary G l + multiplicityBoundary G r = a :=
      (boundary_add_counts G l r).symm.trans (congrArg (multiplicityBoundary G)
        (restrictCounts_sum_of_support disj n.property.1) |>.trans n.property.2)
    have lCharge : multiplicityBoundary G l = restrictSources S a := by
      funext v
      by_cases hv : v ∈ S
      · have zero := outside_internal_boundary_zero G (Finset.univ \ S) rSupport (by simp [hv] :
          v ∉ Finset.univ \ S)
        have eq := congrFun charge v
        simpa only [Pi.add_apply,zero,add_zero,restrictSources,ite_eq_left hv] using eq
      · simp only [restrictSources,ite_eq_right hv]
        exact outside_internal_boundary_zero G S lSupport hv
    have rCharge : multiplicityBoundary G r = restrictSources (Finset.univ \ S) a := by
      funext v
      by_cases hv : v ∈ S
      · have mem : v ∉ Finset.univ \ S := by simp [hv]
        simp only [restrictSources,ite_eq_right mem]
        exact outside_internal_boundary_zero G _ rSupport mem
      · have zero := outside_internal_boundary_zero G S lSupport hv
        have eq := congrFun charge v
        have mem : v ∈ Finset.univ \ S := by simp [hv]
        simpa only [Pi.add_apply,zero,zero_add,restrictSources,ite_eq_left mem] using eq
    exact (⟨l,lSupport,lCharge⟩,⟨r,rSupport,rCharge⟩)
  · rintro ⟨l,r⟩
    refine ⟨l.val+r.val,?_,?_⟩
    · intro e he
      simp only [Finset.mem_union,not_or] at he
      simp only [Pi.add_apply,l.property.1 e he.1,r.property.1 e he.2,add_zero]
    · rw [boundary_add_counts,l.property.2,r.property.2]
      funext v
      by_cases hv : v ∈ S <;> simp [restrictSources,hv]
  · intro n
    apply Subtype.ext
    exact restrictCounts_sum_of_support disj n.property.1
  · rintro ⟨l,r⟩
    apply Prod.ext
    · apply Subtype.ext
      funext e
      by_cases he : e ∈ I
      · have hz := r.property.1 e (fun hj => Finset.disjoint_left.mp disj he hj)
        simp only [restrictCounts,ite_eq_left he,Pi.add_apply,hz,add_zero]
      · simp only [restrictCounts,ite_eq_right he,l.property.1 e he]
    · apply Subtype.ext
      funext e
      by_cases he : e ∈ J
      · have hz := l.property.1 e (fun hi => Finset.disjoint_left.mp disj hi he)
        simp only [restrictCounts,ite_eq_left he,Pi.add_apply,hz,zero_add]
      · simp only [restrictCounts,ite_eq_right he,r.property.1 e he]

/-- The inside and outside counts can be recombined with the product
of their weights. -/
theorem exists_currentCutEquiv_merge (G : Graph V E) (S : Finset V) (a : Bits V) (K : E → ℝ≥0) :
    let I := internalEdges G S
    let T := Finset.univ \ S
    let J := internalEdges G T
    ∃ c : CurrentOn G (I ∪ J) a ≃
        CurrentOn G I (restrictSources S a) × CurrentOn G J (restrictSources T a),
      ∀ p : CurrentOn G I (restrictSources S a) × CurrentOn G J (restrictSources T a),
        (c.symm p).val = p.1.val + p.2.val ∧
        currentWeight K (c.symm p).val = currentWeight K p.1.val * currentWeight K p.2.val := by
  intro I T J
  refine ⟨currentCutEquiv G S a,fun p => ⟨rfl,?_⟩⟩
  change currentWeight K (p.1.val+p.2.val) = _
  exact currentWeight_add_of_disjoint (internalOutside_disjoint G S) K p.1.property.1 p.2.property.1

/-- A multiplicity event summed in the specified current partition. -/
def currentCountEventMass (G : Graph V E) (H : Finset E) (K : E → ℝ≥0)
    (a : Bits V) (A : (E → ℕ) → Prop) : ℝ≥0∞ :=
  ∑' n : CurrentOn G H a, if A n.val then currentWeight K n.val else 0

/-- A closed cut separates any event of the inside counts from any
event of the outside counts. -/
theorem closedCutCountMass_factor_both (G : Graph V E) (S : Finset V) (a : Bits V)
    (K : E → ℝ≥0) (A B : (E → ℕ) → Prop) :
    let I := internalEdges G S
    let J := internalEdges G (Finset.univ \ S)
    currentCountEventMass G (I ∪ J) K a (fun n => A (restrictCounts I n) ∧ B (restrictCounts J n)) =
      currentCountEventMass G I K (restrictSources S a) A *
        currentCountEventMass G J K (restrictSources (Finset.univ \ S) a) B := by
  intro I J
  unfold currentCountEventMass
  let e := currentCutEquiv G S a
  rw [← e.symm.tsum_eq,← tsum_pair_mul]
  apply tsum_congr
  intro p
  have hi : restrictCounts I (e.symm p).val = p.1.val :=
    congrArg (fun z => z.1.val) (e.apply_symm_apply p)
  have hj : restrictCounts J (e.symm p).val = p.2.val :=
    congrArg (fun z => z.2.val) (e.apply_symm_apply p)
  have w : currentWeight K (e.symm p).val =
      currentWeight K p.1.val * currentWeight K p.2.val :=
    currentWeight_add_of_disjoint (internalOutside_disjoint G S) K p.1.property.1 p.2.property.1
  dsimp only
  by_cases ha : A p.1.val <;> by_cases hb : B p.2.val
  all_goals
    have ha' : A (restrictCounts I (e.symm p).val) ↔ A p.1.val := hi ▸ Iff.rfl
    have hb' : B (restrictCounts J (e.symm p).val) ↔ B p.2.val := hj ▸ Iff.rfl
    simp [ha',hb',ha,hb,w]

/-- Passing to the restricted current does not change a mass that
vanishes whenever a bond outside the restriction is occupied. -/
theorem currentCountEventMass_restrict (G : Graph V E) (H : Finset E)
    (K : E → ℝ≥0) (a : Bits V) (A : (E → ℕ) → Prop)
    (hA : ∀ n : CurrentOn G Finset.univ a, A n.val → Supported H n.val) :
    currentCountEventMass G Finset.univ K a A = currentCountEventMass G H K a A := by
  let T : Set (CurrentOn G Finset.univ a) := {n | Supported H n.val}
  let W (n : CurrentOn G Finset.univ a) := if A n.val then currentWeight K n.val else 0
  let i : CurrentOn G H a ≃ T :=
    { toFun := fun n => ⟨⟨n.val,(fun e h => (h (Finset.mem_univ e)).elim),n.property.2⟩,n.property.1⟩
      invFun := fun n => ⟨n.val.val,n.property,n.val.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change (∑' n, W n) = ∑' n : CurrentOn G H a, W (i n).val
  rw [i.tsum_eq (fun n : T => W n.val),tsum_subtype T W]
  apply tsum_congr
  intro n
  by_cases h : n ∈ T
  · rw [Set.indicator_of_mem h]
  · have absent : ¬ A n.val := fun ha => h (hA n ha)
    rw [Set.indicator_of_notMem h]
    exact ite_eq_right absent

/-- The sum over currents with every crossing edge closed factors into
the inside partition and the outside mass. The outside event only
sees multiplicities of edges with both endpoints outside. -/
theorem closedCutCountMass_factor (G : Graph V E) (S : Finset V) (a : Bits V)
    (K : E → ℝ≥0) (A : (E → ℕ) → Prop) :
    let I := internalEdges G S
    let J := internalEdges G (Finset.univ \ S)
    currentCountEventMass G (I ∪ J) K a (fun n => A (restrictCounts J n)) =
      currentPartition G I K (restrictSources S a) *
        currentCountEventMass G J K (restrictSources (Finset.univ \ S) a) A := by
  intro I J
  unfold currentCountEventMass
  let e := currentCutEquiv G S a
  rw [← e.symm.tsum_eq]
  unfold currentPartition
  rw [← tsum_pair_mul]
  apply tsum_congr
  intro p
  have h : restrictCounts J (e.symm p).val = p.2.val := by
    exact congrArg (fun z => z.2.val) (e.apply_symm_apply p)
  have w : currentWeight K (e.symm p).val =
      currentWeight K p.1.val * currentWeight K p.2.val :=
    currentWeight_add_of_disjoint (internalOutside_disjoint G S) K p.1.property.1 p.2.property.1
  dsimp only
  by_cases hA : A p.2.val
  · have yes : A (restrictCounts J (e.symm p).val) := h.symm ▸ hA
    simp only [ite_eq_left yes,ite_eq_left hA,w]
  · have no : ¬ A (restrictCounts J (e.symm p).val) := h.symm ▸ hA
    simp only [ite_eq_right no,ite_eq_right hA,mul_zero]

/-- Changing sources contained inside a closed cut only changes the
inside partition factor. This is the cross-multiplied form of the
source replacement under an arbitrary outside event. -/
theorem closedCutCountMass_replace_interior_sources (G : Graph V E) (S : Finset V)
    (K : E → ℝ≥0) (A : (E → ℕ) → Prop) {o x : V} (ho : o ∈ S) (hx : x ∈ S) :
    let I := internalEdges G S
    let J := internalEdges G (Finset.univ \ S)
    let M (a : Bits V) := currentCountEventMass G (I ∪ J) K a (fun n => A (restrictCounts J n))
    M 0 * currentPartition G I K (twoSource o x) =
      M (twoSource o x) * currentPartition G I K 0 := by
  intro I J M
  have inside : restrictSources S (twoSource o x) = twoSource o x := by
    funext v
    by_cases h : v ∈ S
    · simp [restrictSources,h]
    · have hvo : v ≠ o := fun eq => h (eq ▸ ho)
      have hvx : v ≠ x := fun eq => h (eq ▸ hx)
      simp [restrictSources,h,twoSource,Pi.single,Function.update,hvo,hvx,Ne.symm hvo,Ne.symm hvx]
  have outside : restrictSources (Finset.univ \ S) (twoSource o x) = 0 := by
    funext v
    by_cases h : v ∈ S
    · simp [restrictSources,h]
    · have h' := congrFun inside v
      simpa only [restrictSources,Finset.mem_sdiff,Finset.mem_univ,true_and,h,not_false_eq_true,
        ite_true,ite_false,Pi.zero_apply] using h'.symm
  have zero (T : Finset V) : restrictSources T (0 : Bits V) = 0 := by
    funext v
    simp [restrictSources]
  dsimp only [M]
  rw [closedCutCountMass_factor,closedCutCountMass_factor,inside,outside,zero,zero]
  dsimp only [I]
  ac_rfl

end
end PaperA.Relay.Current

-/
-- P1 END PaperA.IsingCurrentClosedCutFactorization

-- P1 SOURCE PaperA.IsingCurrentMask block
/-
module

public import PaperA.IsingCurrentClosedCutFactorization

/-! A zero coupling deletes an edge from the integer-current sum.
The identification preserves any event of the multiplicities. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Relay.Current

noncomputable section
open scoped Classical BigOperators ENNReal NNReal
open PaperA.FK PaperA.Ising

variable {V E : Type*} [Fintype V] [Fintype E]

def maskCurrentCoupling (H : Finset E) (K : E → ℝ≥0) : E → ℝ≥0 :=
  fun e => if e ∈ H then K e else 0

theorem currentWeight_mask (H : Finset E) (K : E → ℝ≥0) (n : E → ℕ) :
    currentWeight (maskCurrentCoupling H K) n =
      if Supported H n then currentWeight K n else 0 := by
  by_cases hs : Supported H n
  · rw [ite_eq_left hs]
    unfold currentWeight totalWeight
    apply Finset.prod_congr rfl
    intro e _
    by_cases h : e ∈ H
    · simp [maskCurrentCoupling,h]
    · simp [maskCurrentCoupling,h,hs e h]
  · rw [ite_eq_right hs]
    unfold Supported at hs
    push Not at hs
    obtain ⟨e,he,hne⟩ := hs
    unfold currentWeight totalWeight
    apply Finset.prod_eq_zero (Finset.mem_univ e)
    simp [maskCurrentCoupling,he,zero_pow hne]

theorem currentCountEventMass_mask (G : Graph V E) (H : Finset E) (K : E → ℝ≥0)
    (a : Bits V) (A : (E → ℕ) → Prop) :
    currentCountEventMass G Finset.univ (maskCurrentCoupling H K) a A =
      currentCountEventMass G H K a A := by
  calc
    _ = currentCountEventMass G Finset.univ K a (fun n => Supported H n ∧ A n) := by
      unfold currentCountEventMass
      apply tsum_congr
      intro n
      by_cases hs : Supported H n.val <;> by_cases ha : A n.val <;>
        simp [currentWeight_mask,hs,ha]
    _ = currentCountEventMass G H K a (fun n => Supported H n ∧ A n) :=
      currentCountEventMass_restrict G H K a _ (fun _ h => h.1)
    _ = _ := by
      unfold currentCountEventMass
      apply tsum_congr
      intro n
      simp only [n.property.1,true_and]

theorem currentPartition_mask (G : Graph V E) (H : Finset E) (K : E → ℝ≥0) (a : Bits V) :
    currentPartition G Finset.univ (maskCurrentCoupling H K) a =
      currentPartition G H K a := by
  simpa only [currentCountEventMass,currentPartition,ite_true] using
    currentCountEventMass_mask G H K a (fun _ => True)

end
end PaperA.Relay.Current

-/
-- P1 END PaperA.IsingCurrentMask

-- P1 SOURCE PaperA.IsingFieldPlusDomain block
/-
module

public import PaperA.RelayPlusMagnetizationLimit
public import PaperA.NativeProtectionGhostBoundary
public import PaperA.IsingStaticFieldRelabel

/-! Domain comparison for the plus-boundary finite Ising model with
a uniform nonnegative magnetic field. The fixed ghost is outside both
variable domains, so the existing zero-field comparison applies. -/

@[expose] public section
namespace PaperA.LowTemperature
noncomputable section

open scoped Classical
open PaperA.FK PaperA.Ising PaperA.Ising.StaticWinding

/-- Uniform magnetic field in the variable region, with the exterior
spins held at plus. -/
def plusBoxField {V E : Type*} [Fintype V] [Fintype E]
    (G : Graph V E) (B : Finset V) (J : E → ℝ) (u : ↥B) (h : ℝ) : ℝ :=
  fieldIsingMagnetization (interiorGraph G B) (fun e => J e.val)
    (fun x => exteriorSpinField G B J 0 x + h) u 1

end
end PaperA.LowTemperature

namespace PaperA.Ising.StaticWinding
noncomputable section

open scoped Classical
open PaperA.FK PaperA.Ising PaperA.LowTemperature

variable {V E : Type*} [Fintype V] [Fintype E]

private def liftSet (A : Finset V) : Finset (Option V) := A.map internalSiteEmbedding

omit [Fintype V] in
private theorem some_mem_liftSet (A : Finset V) (x : V) :
    some x ∈ liftSet A ↔ x ∈ A := by
  simp [liftSet, internalSiteEmbedding]

omit [Fintype V] in
private theorem none_not_mem_liftSet (A : Finset V) : (none : Option V) ∉ liftSet A := by
  simp [liftSet, internalSiteEmbedding, Finset.mem_map]

omit [Fintype V] in
private def liftSites (A : Finset V) : ↥A ≃ ↥(liftSet A) :=
  Equiv.ofBijective
    (fun x => ⟨some x.val, (some_mem_liftSet A x.val).mpr x.property⟩) (by
      constructor
      · intro x y he
        exact Subtype.ext (Option.some_injective V (congrArg Subtype.val he))
      · intro x
        obtain ⟨y, hy, eq⟩ := Finset.mem_map.mp x.property
        exact ⟨⟨y,hy⟩, Subtype.ext eq⟩)

omit [Fintype V] in
private theorem fill_liftSites (A : Finset V) (s : Bits (↥A)) :
    fillInteriorSpins (liftSet A) 0 (spinConfigurationRelabel (liftSites A) s) =
      ghostSpinEquiv V (0, fillInteriorSpins A 0 s) := by
  funext x
  cases x with
  | none => simp [fillInteriorSpins, none_not_mem_liftSet, ghostSpinEquiv]
  | some x =>
    by_cases hx : x ∈ A
    · have h : some x ∈ liftSet A := (some_mem_liftSet A x).mpr hx
      have rel : (⟨some x, h⟩ : ↥(liftSet A)) = liftSites A ⟨x, hx⟩ := rfl
      simp only [fillInteriorSpins, dite_eq_left h, dite_eq_left hx, ghostSpinEquiv, Equiv.coe_fn_mk, add_zero]
      rw [rel, spinConfigurationRelabel_apply]
    · have h : some x ∉ liftSet A := fun hy => hx ((some_mem_liftSet A x).mp hy)
      simp only [fillInteriorSpins, dite_eq_right h, dite_eq_right hx, ghostSpinEquiv, Equiv.coe_fn_mk, add_zero]
      rfl

private theorem plus_field_weight_factor (G : Graph V E) (A : Finset V) (K : E → ℝ)
    (h : ℝ) (s : Bits (↥A)) :
    fieldIsingWeight G K (fun _ => h) 1 (fillInteriorSpins A 0 s) =
      Real.exp (exteriorSpinEnergy G A K 0 + ∑ x ∈ Finset.univ \ A, h) *
        fieldIsingWeight (interiorGraph G A) (fun e => K e.val)
          (fun x => exteriorSpinField G A K 0 x + h) 1 s := by
  have field :
      fieldSpinScore (fun _ => h) (fillInteriorSpins A 0 s) =
        fieldSpinScore (fun _ => h) s + ∑ x ∈ Finset.univ \ A, h := by
    let f (x : V) := h * spinSign (fillInteriorSpins A 0 s x)
    have inside : (∑ x ∈ A, f x) = fieldSpinScore (fun _ => h) s := by
      rw [Finset.sum_subtype (p := fun v => v ∈ A) A (fun _ => Iff.rfl)]
      unfold fieldSpinScore
      apply Finset.sum_congr rfl
      intro x _
      simp [f, fillInteriorSpins, x.property]
    have outside : (∑ x ∈ Finset.univ \ A, f x) = ∑ x ∈ Finset.univ \ A, h := by
      apply Finset.sum_congr rfl
      intro x hx
      simp [f, fillInteriorSpins, (Finset.mem_sdiff.mp hx).2]
    have join := Finset.sum_sdiff (Finset.subset_univ A) (f := f)
    rw [inside, outside] at join
    exact join.symm.trans (add_comm _ _)
  have addField :
      fieldSpinScore (fun x => exteriorSpinField G A K 0 x + h) s =
        fieldSpinScore (exteriorSpinField G A K 0) s + fieldSpinScore (fun _ => h) s := by
    simp only [fieldSpinScore, add_mul, Finset.sum_add_distrib]
  unfold fieldIsingWeight isingWeight
  rw [exteriorSpinField_ising_energy, one_mul, one_mul, field, addField]
  simp only [Real.exp_add]
  ring

private theorem plusBoxField_eq_ghost (G : Graph V E) (A : Finset V) (K : E → ℝ)
    (u : ↥A) (h : ℝ) :
    plusBoxField G A K u h =
      conditionalCenterMean (fieldGhostGraph G) (liftSet A) (Sum.elim K (fun _ => h)) (liftSites A u) 0 := by
  let relabel := spinConfigurationRelabel (liftSites A)
  let W := fieldIsingWeight (interiorGraph G A) (fun e => K e.val)
    (fun x => exteriorSpinField G A K 0 x + h) 1
  let c := Real.exp (exteriorSpinEnergy G A K 0 + ∑ x ∈ Finset.univ \ A, h)
  have constant : 0 < c := Real.exp_pos _
  have weight (s : Bits (↥A)) :
      isingWeight (fieldGhostGraph G) (Sum.elim K (fun _ => h))
        (fillInteriorSpins (liftSet A) 0 (relabel s)) = c * W s := by
    rw [show fillInteriorSpins (liftSet A) 0 (relabel s) =
        ghostSpinEquiv V (0, fillInteriorSpins A 0 s) from fill_liftSites A s, ghost_weight]
    exact plus_field_weight_factor G A K h s
  have denominator :
      (∑ t : Bits (↥(liftSet A)),
        isingWeight (fieldGhostGraph G) (Sum.elim K (fun _ => h)) (fillInteriorSpins (liftSet A) 0 t)) =
        c * ∑ s, W s := by
    rw [← Equiv.sum_comp relabel]
    simp only [weight, Finset.mul_sum]
  let f (t : Bits (↥(liftSet A))) := spinSign (t (liftSites A u)) *
    exteriorConditionalSpinMass (fieldGhostGraph G) (liftSet A) (Sum.elim K (fun _ => h)) 0 t
  have align : conditionalCenterMean (fieldGhostGraph G) (liftSet A)
      (Sum.elim K (fun _ => h)) (liftSites A u) 0 = ∑ t, f t := by
    unfold conditionalCenterMean
    exact Finset.sum_congr (by ext t; simp) fun _ _ => rfl
  have eval : plusBoxField G A K u h = (∑ s, spinSign (s u) * W s) / (∑ s, W s) := by
    unfold plusBoxField fieldIsingMagnetization fieldIsingPartition
    apply congrArg₂ (· / ·) <;> exact Finset.sum_congr (by ext t; simp) (fun _ _ => rfl)
  rw [eval, align, ← Equiv.sum_comp relabel f, Finset.sum_div]
  apply Finset.sum_congr (by ext t; simp)
  intro s _
  have norm : exteriorConditionalSpinMass (fieldGhostGraph G) (liftSet A)
      (Sum.elim K (fun _ => h)) 0 (relabel s) = W s / (∑ t, W t) := by
    unfold exteriorConditionalSpinMass
    calc
      _ = (c * W s) / (c * ∑ t, W t) := by
        apply congrArg₂ (· / ·)
        · exact weight s
        · exact (Finset.sum_congr (by ext t; simp) fun _ _ => rfl).trans denominator
      _ = _ := mul_div_mul_left _ _ constant.ne'
  unfold f
  rw [norm, show relabel s (liftSites A u) = s u from spinConfigurationRelabel_apply (liftSites A) s u,
    mul_div_assoc]

/-- Enlarging the variable set decreases plus-boundary magnetization in
a fixed nonnegative field. -/
theorem plusBoxField_le_of_subset (G : Graph V E) (A B : Finset V) (sub : A ⊆ B)
    (K : E → ℝ) (hK : ∀ e, 0 ≤ K e) (u : ↥A) {h : ℝ} (hh : 0 ≤ h) :
    plusBoxField G B K ⟨u.val, sub u.property⟩ h ≤ plusBoxField G A K u h := by
  rw [plusBoxField_eq_ghost, plusBoxField_eq_ghost]
  have incl : liftSet A ⊆ liftSet B := Finset.map_subset_map.mpr sub
  have hK' (e : E ⊕ V) : 0 ≤ Sum.elim K (fun _ => h) e := by
    cases e with
    | inl e => exact hK e
    | inr v => exact hh
  have order := conditionalCenterMean_plus_le_of_subset (fieldGhostGraph G)
    (liftSet A) (liftSet B) incl (Sum.elim K (fun _ => h)) hK' (liftSites A u)
  exact order

private def liftGraphVertices {W : Type*} (i : V ↪ W) : Option V ↪ Option W where
  toFun := Option.map i
  inj' := by
    intro a b eq
    cases a <;> cases b <;> simp_all [i.injective.eq_iff]

/-- The incident-edge embedding also preserves the fixed ghost and its
uniform field, so it transports plus-boundary magnetization in a field. -/
theorem plusBoxField_eq_incident_embedding {W F : Type*} [Fintype W] [Fintype F]
    {G : Graph V E} {J : Graph W F} (i : G.Embedding J) (A : Finset V)
    (K : E → ℝ) (K' : F → ℝ) (agree : ∀ e, K' (i.edge e) = K e)
    (cover : ∀ e, J.src e ∈ A.map i.vertex ∨ J.dst e ∈ A.map i.vertex → e ∈ Set.range i.edge)
    (u : ↥A) (h : ℝ) :
    plusBoxField J (A.map i.vertex) K' (mapInteriorVerts i.vertex A u) h =
      plusBoxField G A K u h := by
  let vi := liftGraphVertices i.vertex
  let ei := i.edge.sumMap i.vertex
  let G' := fieldGhostGraph G
  let J' := fieldGhostGraph J
  let K₁ : E ⊕ V → ℝ := Sum.elim K (fun _ => h)
  let K₂ : F ⊕ W → ℝ := Sum.elim K' (fun _ => h)
  have sets : liftSet (A.map i.vertex) = (liftSet A).map vi := by
    unfold liftSet
    rw [Finset.map_map, Finset.map_map]
    rfl
  have hWeights (e : E ⊕ V) : K₂ (ei e) = K₁ e := by
    cases e with
    | inl e => exact agree e
    | inr v => rfl
  have ends (e : E ⊕ V) :
      (J'.src (ei e) = vi (G'.src e) ∧ J'.dst (ei e) = vi (G'.dst e)) ∨
        (J'.src (ei e) = vi (G'.dst e) ∧ J'.dst (ei e) = vi (G'.src e)) := by
    left
    cases e with
    | inl e =>
      exact ⟨congrArg some (i.src_eq e), congrArg some (i.dst_eq e)⟩
    | inr v => exact ⟨rfl, rfl⟩
  have covered (f : F ⊕ W) (hf : J'.src f ∈ (liftSet A).map vi ∨ J'.dst f ∈ (liftSet A).map vi) :
      f ∈ Set.range ei := by
    rw [← sets] at hf
    cases f with
    | inl e =>
      have he : J.src e ∈ A.map i.vertex ∨ J.dst e ∈ A.map i.vertex :=
        hf.elim (fun h => Or.inl ((some_mem_liftSet _ _).mp h))
          (fun h => Or.inr ((some_mem_liftSet _ _).mp h))
      obtain ⟨e', he'⟩ := cover e he
      exact ⟨Sum.inl e', congrArg Sum.inl he'⟩
    | inr v =>
      have hv : v ∈ A.map i.vertex := (some_mem_liftSet _ _).mp
        (hf.elim id (fun h => False.elim (none_not_mem_liftSet _ h)))
      obtain ⟨v', _, hv'⟩ := Finset.mem_map.mp hv
      exact ⟨Sum.inr v', congrArg Sum.inr hv'⟩
  have identity := conditionalCenterMean_allPlus_of_incident_embedding G' J' (liftSet A)
    vi ei K₁ K₂ hWeights ends covered (liftSites A u)
  have atCenter (T : Finset (Option W)) (hT : (liftSet A).map vi = T) (v : ↥T)
      (hv : v.val = vi (liftSites A u).val) :
      conditionalCenterMean J' T K₂ v 0 = conditionalCenterMean G' (liftSet A) K₁ (liftSites A u) 0 := by
    subst T
    have eq : v = mapInteriorVerts vi (liftSet A) (liftSites A u) := Subtype.ext hv
    rw [eq]
    exact identity
  rw [plusBoxField_eq_ghost, plusBoxField_eq_ghost]
  exact atCenter _ sets.symm (liftSites (A.map i.vertex) (mapInteriorVerts i.vertex A u)) rfl

/-- In the nonnegative regime, increasing either field or bond
couplings increases finite-site magnetization. -/
theorem fieldIsingMagnetization_le_of_weights (G : Graph V E) {K J : E → ℝ} {a b : V → ℝ}
    (hK : ∀ e, 0 ≤ K e) (ha : ∀ x, 0 ≤ a x) (hKJ : ∀ e, K e ≤ J e)
    (hab : ∀ x, a x ≤ b x) (u : V) :
    fieldIsingMagnetization G K a u 1 ≤ fieldIsingMagnetization G J b u 1 := by
  let i : G.Embedding G :=
    ⟨Function.Embedding.refl _, Function.Embedding.refl _, fun _ => rfl, fun _ => rfl⟩
  exact field_magnetization_le_of_embedding i hK (fun e => (hK e).trans (hKJ e))
    ha (fun x => (ha x).trans (hab x)) hKJ hab u

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingFieldPlusDomain

-- P1 SOURCE PaperA.IsingFiniteGHS block
/-
module

public import PaperA.IsingGHSReplicaExpansion

/-! The four-copy estimate yields the three-spin GHS inequality for
arbitrary finite ferromagnetic bond couplings and nonnegative site fields. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section

open scoped Classical
open PaperA.FK PaperA.Ising

variable {V E : Type*} [Fintype V] [Fintype E]

private theorem replica_dot (a b : Fin 4 → Bit) :
    (∑ i, replicaMode i a * replicaMode i b) / 4 = ∑ i, spinSign (a i) * spinSign (b i) := by
  simp only [Fin.sum_univ_four, replicaMode]
  norm_num
  ring

private theorem replica_weight (G : Graph V E) (K : E → ℝ) (b : V → ℝ)
    (σ : V → Fin 4 → Bit) :
    (∏ i : Fin 4, fieldIsingWeight G K b 1 (fun x => σ x i)) =
      (∏ x, replicaSiteWeight (b x) (σ x)) * Real.exp (replicaBondEnergy G K σ) := by
  have bond : (∑ i : Fin 4, ∑ e, K e * spinSign (σ (G.src e) i + σ (G.dst e) i)) =
      replicaBondEnergy G K σ := by
    rw [Finset.sum_comm]
    unfold replicaBondEnergy
    apply Finset.sum_congr rfl
    intro e _
    simp only [spinSign_add, ← Finset.mul_sum, ← replica_dot]
    ring
  have site : (∑ i : Fin 4, ∑ x, b x * spinSign (σ x i)) =
      ∑ x, b x * replicaMode 0 (σ x) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.mul_sum]
    simp [Fin.sum_univ_four, replicaMode]
  simp_rw [fieldIsingWeight, isingWeight, fieldSpinScore, one_mul, ← Real.exp_add, ← Real.exp_sum]
  rw [Finset.sum_add_distrib, bond, site, add_comm]
  simp only [replicaSiteWeight, Real.exp_add, Real.exp_sum]

private def differenceCoeff (i j : Fin 4) : ℝ :=
  if i = 1 then (if j = 0 ∨ j = 1 then 1 else -1)
  else if i = 2 then (if j = 0 ∨ j = 2 then 1 else -1)
  else if j = 0 ∨ j = 3 then 1 else -1

private theorem differenceMode_shift (i : Fin 4) (hi : i ≠ 0) (q : Fin 4 → Bit) (a : ℝ) :
    replicaMode i q = ∑ j, differenceCoeff i j * (spinSign (q j) - a) := by
  fin_cases i
  · exact (hi rfl).elim
  all_goals
    norm_num [Fin.sum_univ_four, replicaMode, differenceCoeff]
    ring

private theorem differenceCoeff_joint_sum : (∑ i : Fin 4,
    differenceCoeff 1 i * differenceCoeff 2 i * differenceCoeff 3 i) = 4 := by
  norm_num [Fin.sum_univ_four, differenceCoeff]

private theorem independent_centered_term {S : Type*} [Fintype S] (p f g h : S → ℝ)
    (hp : (∑ s, p s) = 1) (hf : (∑ s, f s * p s) = 0)
    (hg : (∑ s, g s * p s) = 0) (hh : (∑ s, h s * p s) = 0) (i j k : Fin 4) :
    (∑ τ : Fin 4 → S, (f (τ i) * g (τ j) * h (τ k)) * ∏ r, p (τ r)) =
      if i = j ∧ j = k then ∑ s, f s * g s * h s * p s else 0 := by
  let factor (r : Fin 4) (s : S) :=
    (if r = i then f s else 1) * (if r = j then g s else 1) * (if r = k then h s else 1) * p s
  calc
    _ = ∑ τ : Fin 4 → S, ∏ r, factor r (τ r) := by
      apply Finset.sum_congr rfl
      intro τ _
      simp only [factor, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
    _ = ∏ r, ∑ s, factor r s := (Fintype.prod_sum factor).symm
    _ = _ := by
      by_cases hij : i = j
      · subst j
        by_cases hik : i = k
        · subst k
          rw [ite_eq_left ⟨rfl, rfl⟩]
          have atSite (r : Fin 4) : (∑ s, factor r s) =
              if r = i then ∑ s, f s * g s * h s * p s else 1 := by
            by_cases hr : r = i <;> simp [factor, hr, hp]
          simp only [atSite, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
        · rw [ite_eq_right (fun h => hik h.2)]
          apply Finset.prod_eq_zero (Finset.mem_univ k)
          simpa [factor, Ne.symm hik] using hh
      · rw [ite_eq_right (fun h => hij h.1)]
        by_cases hik : i = k
        · subst k
          apply Finset.prod_eq_zero (Finset.mem_univ j)
          simpa [factor, Ne.symm hij] using hg
        · apply Finset.prod_eq_zero (Finset.mem_univ i)
          simpa [factor, hij, hik] using hf

private theorem replica_centered_sum {S : Type*} [Fintype S] (p f g h : S → ℝ)
    (hp : (∑ s, p s) = 1) (hf : (∑ s, f s * p s) = 0)
    (hg : (∑ s, g s * p s) = 0) (hh : (∑ s, h s * p s) = 0) :
    (∑ τ : Fin 4 → S,
      (∑ i, differenceCoeff 1 i * f (τ i)) *
        (∑ j, differenceCoeff 2 j * g (τ j)) * (∑ k, differenceCoeff 3 k * h (τ k)) *
          (∏ r, p (τ r))) =
      4 * (∑ s, f s * g s * h s * p s) := by
  let C (i j k : Fin 4) := differenceCoeff 1 i * differenceCoeff 2 j * differenceCoeff 3 k
  let X (i j k : Fin 4) (τ : Fin 4 → S) := (f (τ i) * g (τ j) * h (τ k)) * ∏ r, p (τ r)
  have term (τ : Fin 4 → S) :
      (∑ i, differenceCoeff 1 i * f (τ i)) *
        (∑ j, differenceCoeff 2 j * g (τ j)) * (∑ k, differenceCoeff 3 k * h (τ k)) * (∏ r, p (τ r)) =
        ∑ i, ∑ j, ∑ k, C i j k * X i j k τ := by
    let a (i : Fin 4) := differenceCoeff 1 i * f (τ i)
    let b (j : Fin 4) := differenceCoeff 2 j * g (τ j)
    let c (k : Fin 4) := differenceCoeff 3 k * h (τ k)
    let W := ∏ r, p (τ r)
    change (∑ i, a i) * (∑ j, b j) * (∑ k, c k) * W = _
    calc
      _ = ∑ i, a i * (∑ j, b j) * (∑ k, c k) * W := by simp only [Finset.sum_mul]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        calc
          _ = (∑ j, a i * b j) * (∑ k, c k) * W := by rw [← Finset.mul_sum]
          _ = ∑ j, (a i * b j) * (∑ k, c k) * W := by simp only [Finset.sum_mul]
          _ = _ := by
            apply Finset.sum_congr rfl
            intro j _
            calc
              _ = (∑ k, (a i * b j) * c k) * W := by rw [← Finset.mul_sum]
              _ = ∑ k, (a i * b j) * c k * W := by rw [Finset.sum_mul]
              _ = _ := by
                refine Finset.sum_congr rfl fun k _ => ?_
                dsimp only [a, b, c, W, C, X]
                ring
  simp_rw [term]
  rw [Finset.sum_comm]
  have shift (i : Fin 4) : (∑ τ, ∑ j, ∑ k, C i j k * X i j k τ) =
      ∑ j, ∑ k, C i j k * (∑ τ, X i j k τ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  simp only [shift, X, independent_centered_term p f g h hp hf hg hh]
  have diagonal (i j k : Fin 4) :
      C i j k * (if i = j ∧ j = k then ∑ s, f s * g s * h s * p s else 0) =
        if j = i then if k = i then C i i i * (∑ s, f s * g s * h s * p s) else 0 else 0 := by
    by_cases hj : j = i
    · subst j
      by_cases hk : k = i
      · subst k
        simp
      · simp [hk, Ne.symm hk]
    · simp [hj, Ne.symm hj]
  let T := ∑ s, f s * g s * h s * p s
  simp only [diagonal]
  calc
    _ = ∑ i : Fin 4, C i i i * T := by
      apply Finset.sum_congr rfl
      intro i _
      simp [T]
    _ = _ := by
      rw [← Finset.sum_mul, show (∑ i, C i i i) = 4 from differenceCoeff_joint_sum]

private def fieldSpinLaw (G : Graph V E) (K : E → ℝ) (b : V → ℝ) (σ : Bits V) : ℝ :=
  fieldIsingWeight G K b 1 σ / fieldIsingPartition G K b 1

private theorem fieldIsingAverage_eq_sum_law (G : Graph V E) (K : E → ℝ) (b : V → ℝ) (f : Bits V → ℝ) :
    fieldIsingAverage G K b f = ∑ σ, f σ * fieldSpinLaw G K b σ := by
  simp only [fieldIsingAverage, fieldSpinLaw, Finset.sum_div, mul_div_assoc]

private theorem fieldSpinLaw_sum (G : Graph V E) (K : E → ℝ) (b : V → ℝ) :
    (∑ σ, fieldSpinLaw G K b σ) = 1 := by
  unfold fieldSpinLaw
  rw [← Finset.sum_div]
  exact div_self (fieldIsingPartition_pos G K b 1).ne'

/-- The third centered moment of site spins is nonpositive under
nonnegative bonds and external fields. -/
theorem centeredSpin_triple_nonpos (G : Graph V E) (K : E → ℝ) (hK : ∀ e, 0 ≤ K e)
    (b : V → ℝ) (hb : ∀ x, 0 ≤ b x) (x y z : V) :
    let m u := fieldIsingAverage G K b (siteSpin u)
    fieldIsingAverage G K b (fun σ => (siteSpin x σ - m x) * (siteSpin y σ - m y) *
      (siteSpin z σ - m z)) ≤ 0 := by
  intro m
  let p := fieldSpinLaw G K b
  let f (u : V) (σ : Bits V) := siteSpin u σ - m u
  have hp : (∑ σ, p σ) = 1 := fieldSpinLaw_sum G K b
  have zero (u : V) : (∑ σ, f u σ * p σ) = 0 := by
    simp only [f, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hp, mul_one]
    rw [show (∑ σ, siteSpin u σ * p σ) = m u from (fieldIsingAverage_eq_sum_law G K b _).symm,
      sub_self]
  let Z := fieldIsingPartition G K b 1
  have hZ : 0 < Z := fieldIsingPartition_pos G K b 1
  have transform :=
    replica_centered_sum p (f x) (f y) (f z) hp (zero x) (zero y) (zero z)
  have weighed : (∑ τ : Fin 4 → Bits V,
      (∑ i, differenceCoeff 1 i * f x (τ i)) *
        (∑ j, differenceCoeff 2 j * f y (τ j)) * (∑ k, differenceCoeff 3 k * f z (τ k)) *
          (∏ r, p (τ r))) ≤ 0 := by
    let switch : (V → Fin 4 → Bit) ≃ (Fin 4 → Bits V) :=
      ⟨fun σ i v => σ v i, fun τ v i => τ i v, fun _ => rfl, fun _ => rfl⟩
    rw [← Equiv.sum_comp switch (fun τ => (∑ i, differenceCoeff 1 i * f x (τ i)) *
      (∑ j, differenceCoeff 2 j * f y (τ j)) * (∑ k, differenceCoeff 3 k * f z (τ k)) *
        (∏ r, p (τ r)))]
    have eq (σ : V → Fin 4 → Bit) :
        (∑ i, differenceCoeff 1 i * f x (switch σ i)) *
          (∑ j, differenceCoeff 2 j * f y (switch σ j)) * (∑ k, differenceCoeff 3 k * f z (switch σ k)) *
          (∏ r, p (switch σ r)) =
        ((replicaMode 1 (σ x) * replicaMode 2 (σ y) * replicaMode 3 (σ z)) *
          ((∏ v, replicaSiteWeight (b v) (σ v)) * Real.exp (replicaBondEnergy G K σ))) / Z^4 := by
      rw [show (∑ i, differenceCoeff 1 i * f x (switch σ i)) = replicaMode 1 (σ x) from
        (differenceMode_shift 1 (by decide) (σ x) (m x)).symm,
        show (∑ j, differenceCoeff 2 j * f y (switch σ j)) = replicaMode 2 (σ y) from
          (differenceMode_shift 2 (by decide) (σ y) (m y)).symm,
        show (∑ k, differenceCoeff 3 k * f z (switch σ k)) = replicaMode 3 (σ z) from
          (differenceMode_shift 3 (by decide) (σ z) (m z)).symm]
      change (replicaMode 1 (σ x) * replicaMode 2 (σ y) * replicaMode 3 (σ z)) *
        (∏ r : Fin 4, fieldIsingWeight G K b 1 (fun v => σ v r) / Z) = _
      rw [Finset.prod_div_distrib, replica_weight, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        mul_div_assoc]
      ring
    simp_rw [eq]
    rw [← Finset.sum_div]
    exact div_nonpos_of_nonpos_of_nonneg (replicaThreeDifference_sum_nonpos G K hK b hb x y z) (by positivity)
  rw [transform] at weighed
  rw [fieldIsingAverage_eq_sum_law]
  exact nonpos_of_mul_nonpos_right weighed (by norm_num)

/-- Finite GHS in the covariance form used by the critical box
interpolation. No distinctness of the sites is needed. -/
theorem fieldIsingCovariance_bond_le_of_nonneg (G : Graph V E) (K : E → ℝ) (hK : ∀ e, 0 ≤ K e)
    (b : V → ℝ) (hb : ∀ x, 0 ≤ b x) (x : V) (e : E) :
    let μ := fieldIsingAverage G K b
    let cov := fieldIsingCovariance G K b (siteSpin x)
    cov (bondSpin G e) ≤ cov (siteSpin (G.src e)) * μ (siteSpin (G.dst e)) +
      cov (siteSpin (G.dst e)) * μ (siteSpin (G.src e)) := by
  intro μ cov
  let y := G.src e
  let z := G.dst e
  let a := μ (siteSpin x)
  let c := μ (siteSpin y)
  let d := μ (siteSpin z)
  let p := fieldSpinLaw G K b
  have hp : (∑ σ, p σ) = 1 := fieldSpinLaw_sum G K b
  have linear (F : Bits V → ℝ) : (∑ σ, F σ * p σ) = μ F :=
    (fieldIsingAverage_eq_sum_law G K b F).symm
  have const : μ (fun _ => a * c * d) = a * c * d := by
    rw [← linear, ← Finset.mul_sum, hp, mul_one]
  have bond (σ : Bits V) : bondSpin G e σ = siteSpin y σ * siteSpin z σ :=
    spinSign_add _ _
  have h := centeredSpin_triple_nonpos G K hK b hb x y z
  change μ (fun σ => (siteSpin x σ - a) * (siteSpin y σ - c) * (siteSpin z σ - d)) ≤ 0 at h
  have expand : μ (fun σ => (siteSpin x σ - a) * (siteSpin y σ - c) * (siteSpin z σ - d)) =
      μ (fun σ => siteSpin x σ * bondSpin G e σ) -
        a * μ (bondSpin G e) -
        d * μ (fun σ => siteSpin x σ * siteSpin y σ) -
        c * μ (fun σ => siteSpin x σ * siteSpin z σ) + 2 * a * c * d := by
    rw [← linear]
    have term (σ : Bits V) :
        ((siteSpin x σ - a) * (siteSpin y σ - c) * (siteSpin z σ - d)) * p σ =
          ((siteSpin x σ * bondSpin G e σ) * p σ) -
            a * (bondSpin G e σ * p σ) -
            d * ((siteSpin x σ * siteSpin y σ) * p σ) -
            c * ((siteSpin x σ * siteSpin z σ) * p σ) +
            (a * c) * (siteSpin z σ * p σ) + (a * d) * (siteSpin y σ * p σ) +
            (c * d) * (siteSpin x σ * p σ) - (a * c * d) * p σ := by rw [bond]; ring
    simp_rw [term]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, linear, const]
    change μ _ - a * μ _ - d * μ _ - c * μ _ + a * c * d + a * d * c + c * d * a - a * c * d = _
    ring
  rw [expand] at h
  change μ (fun σ => siteSpin x σ * bondSpin G e σ) - a * μ (bondSpin G e) ≤
    (μ (fun σ => siteSpin x σ * siteSpin y σ) - a * c) * d +
      (μ (fun σ => siteSpin x σ * siteSpin z σ) - a * d) * c
  linarith only [h]

/-- On the affine interpolation with nonnegative bond and field weights,
the site magnetization decreases when the field slope dominates the
maximum incident degree times the endpoint magnetization bound. -/
theorem fieldIsingMagnetization_antitone_nonnegative_interpolation
    (G : Graph V E) (K : E → ℝ) (b : V → ℝ) (u : V) (S : Finset E) (D : ℕ)
    {M a t₀ t₁ : ℝ} (hM : 0 ≤ M) (slope : (D : ℝ) * M ≤ a)
    (degree : ∀ x, (S.filter fun e => G.src e = x).card +
      (S.filter fun e => G.dst e = x).card ≤ D) :
    let Kt t := isingAffineCouplings K (changedBondSlope S) t
    let bt (t : ℝ) (x : V) := b x + t * (-a)
    (∀ t ∈ Set.Icc t₀ t₁, ∀ e, 0 ≤ Kt t e) →
    (∀ t ∈ Set.Icc t₀ t₁, ∀ x, 0 ≤ bt t x) →
    (∀ t ∈ Set.Icc t₀ t₁, ∀ e ∈ S,
      let μ := fieldIsingAverage G (Kt t) (bt t)
      μ (siteSpin (G.src e)) ≤ M ∧ μ (siteSpin (G.dst e)) ≤ M) →
    AntitoneOn (fun t => fieldIsingMagnetization G (Kt t) (bt t) u 1) (Set.Icc t₀ t₁) := by
  intro Kt bt hK hb means
  exact fieldIsingMagnetization_antitone_of_interpolation G K b u S D hM slope degree hK means
    (fun t ht e _ => fieldIsingCovariance_bond_le_of_nonneg G (Kt t) (hK t ht) (bt t) (hb t ht) u e)

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingFiniteGHS

-- P1 SOURCE PaperA.IsingFoldedBoundaryMass block
/-
module

public import PaperA.IsingFoldedClosedRegion
public import PaperA.IsingCurrentMask
public import PaperA.NativeFourDimensionalFoldedBoundarySum

/-! Factor the two event masses needed for the reflected boundary
estimate. For the no-arm region only the outside current determines
the region. For the root cluster the roles of the inside and outside
counts are separate. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.Folded.FoldedCutGeometry

noncomputable section
open scoped Classical BigOperators ENNReal NNReal
open PaperA.FK PaperA.Ising PaperA.Ising.FreeLatticeBox PaperA.Relay.Current

variable {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E} (C : FoldedCutGeometry G)

theorem countMass_le_partition (H : Finset E) (K : E → ℝ≥0) (a : Bits V) (A : (E → ℕ) → Prop) :
    currentCountEventMass G H K a A ≤ currentPartition G H K a := by
  apply tsum_le_tsum
  intro n
  by_cases h : A n.val <;> simp [h]

theorem countMass_fiberwise {S : Type*} (H : Finset E) (K : E → ℝ≥0) (a : Bits V)
    (map : (E → ℕ) → S) (A : (E → ℕ) → Prop) :
    currentCountEventMass G H K a A =
      ∑' s : S, currentCountEventMass G H K a (fun n => map n = s ∧ A n) := by
  let f (n : CurrentOn G H a) := if A n.val then currentWeight K n.val else 0
  unfold currentCountEventMass
  change (∑' n, f n) = _
  rw [← tsum_fiberwise f (fun n => map n.val)]
  apply tsum_congr
  intro s
  rw [tsum_subtype]
  apply tsum_congr
  intro n
  by_cases h : map n.val = s <;> simp [f,h]

private theorem weighted_fiberwise (K : E → ℝ≥0) (a : Bits V) (map : (E → ℕ) → Finset V)
    (B : Finset V → Prop) (weight : Finset V → ℝ≥0∞) :
    (∑' n : CurrentOn G Finset.univ a,
      if B (map n.val) then currentWeight K n.val * weight (map n.val) else 0) =
      ∑' s : Finset V, if B s then
        currentCountEventMass G Finset.univ K a (fun n => map n = s) * weight s else 0 := by
  let f (n : CurrentOn G Finset.univ a) :=
    if B (map n.val) then currentWeight K n.val * weight (map n.val) else 0
  change (∑' n, f n) = _
  rw [← tsum_fiberwise f (fun n => map n.val)]
  apply tsum_congr
  intro s
  rw [tsum_subtype]
  by_cases h : B s
  · rw [ite_eq_left h,currentCountEventMass,← ENNReal.tsum_mul_right]
    apply tsum_congr
    intro n
    by_cases hs : map n.val = s <;> simp [Set.indicator,f,hs,h]
  · rw [ite_eq_right h]
    apply tsum_eq_zero_iff.mpr
    intro n
    by_cases hs : map n.val = s <;> simp [Set.indicator,f,hs,h]

private theorem away_localize (K : E → ℝ≥0) (a : Bits V) (S : Finset V)
    (mirrorS : ∀ v, C.reflection.vertex v ∈ S ↔ v ∈ S) (disj : Disjoint S C.plane) :
    let I := internalEdges G S
    let J := internalEdges G (Finset.univ \ S)
    currentCountEventMass G Finset.univ K a (fun n => C.away n = S) =
      currentCountEventMass G (I ∪ J) K a (fun n => C.away (restrictCounts J n) = S) := by
  intro I J
  have supported (n : CurrentOn G Finset.univ a) (h : C.away n.val = S) : Supported (I ∪ J) n.val := by
    have cut := C.away_closed n.val
    rwa [h] at cut
  rw [currentCountEventMass_restrict G (I ∪ J) K a _ supported]
  unfold currentCountEventMass
  apply tsum_congr
  intro n
  have eq := C.away_restrictOutside S mirrorS disj n.property.1
  dsimp only
  by_cases h : C.away n.val = S
  · rw [ite_eq_left h,ite_eq_left (eq.trans h)]
  · rw [ite_eq_right h,ite_eq_right (fun hs => h (eq.symm.trans hs))]

theorem away_correlation_insertion (K : E → ℝ≥0) (o x : V) (B : Finset V → Prop)
    (interior : ∀ S, B S → o ∈ S ∧ x ∈ S) :
    let g (S : Finset V) := ENNReal.ofReal (sourceCorrelationOn G
      (fun e => Real.tanh (K e)) (internalEdges G S) o x)
    (∑' n : CurrentOn G Finset.univ 0,
      if B (C.away n.val) then currentWeight K n.val * g (C.away n.val) else 0) =
      currentCountEventMass G Finset.univ K (twoSource o x) (fun n => B (C.away n)) := by
  intro g
  let a := twoSource o x
  rw [weighted_fiberwise K 0 C.away B g,countMass_fiberwise Finset.univ K a C.away]
  apply tsum_congr
  intro S
  by_cases h : B S
  · have byFiber : currentCountEventMass G Finset.univ K a (fun n => C.away n = S ∧ B (C.away n)) =
        currentCountEventMass G Finset.univ K a (fun n => C.away n = S) := by
      unfold currentCountEventMass
      apply tsum_congr
      intro n
      by_cases hs : C.away n.val = S <;> simp [hs,h]
    rw [ite_eq_left h,byFiber]
    by_cases valid : (∀ v, C.reflection.vertex v ∈ S ↔ v ∈ S) ∧ Disjoint S C.plane
    · obtain ⟨ho,hx⟩ := interior S h
      let I := internalEdges G S
      let M (b : Bits V) := currentCountEventMass G Finset.univ K b (fun n => C.away n = S)
      have replace : M 0 * currentPartition G I K a = M a * currentPartition G I K 0 := by
        unfold M
        rw [C.away_localize K 0 S valid.1 valid.2,C.away_localize K a S valid.1 valid.2]
        exact closedCutCountMass_replace_interior_sources G S K (fun n => C.away n = S) ho hx
      change M 0 * g S = M a
      rw [show g S = currentPartition G I K a / currentPartition G I K 0 from
        (currentPartition_ratio_eq_restricted_correlation G I K o x).symm,
        ← mul_div_assoc,replace,ENNReal.mul_div_cancel_right
          (currentPartition_zero_ne_zero G I K) (currentPartition_ne_top G I K 0)]
    · have impossible (b : Bits V) : currentCountEventMass G Finset.univ K b (fun n => C.away n = S) = 0 := by
        apply tsum_eq_zero_iff.mpr
        intro n
        apply ite_eq_right
        intro hs
        exact valid (hs ▸ ⟨C.away_reflect n.val,C.away_disjoint_plane n.val⟩)
      rw [impossible,impossible,zero_mul]
  · rw [ite_eq_right h]
    symm
    apply tsum_eq_zero_iff.mpr
    intro n
    have hn : ¬ (C.away n.val = S ∧ B (C.away n.val)) := fun hn => h (hn.1 ▸ hn.2)
    exact ite_eq_right hn

theorem cluster_countMass_factor (K : E → ℝ≥0) (a : Bits V) (S : Finset V)
    (mirrorS : ∀ v, C.reflection.vertex v ∈ S ↔ v ∈ S) (disj : Disjoint S C.plane)
    {o : V} (ho : ¬ C.right o) (oS : o ∈ S) (B : (E → ℕ) → Prop)
    (outside : ∀ n : E → ℕ,
      Supported (internalEdges G S ∪ internalEdges G (Finset.univ \ S)) n →
      (B (restrictCounts (internalEdges G (Finset.univ \ S)) n) ↔ B n)) :
    let I := internalEdges G S
    let J := internalEdges G (Finset.univ \ S)
    currentCountEventMass G Finset.univ K a (fun n => C.cluster n o = S ∧ B n) =
      currentCountEventMass G I K (restrictSources S a) (fun n => C.cluster n o = S) *
        currentCountEventMass G J K (restrictSources (Finset.univ \ S) a) B := by
  intro I J
  have hs (n : CurrentOn G Finset.univ a) (h : C.cluster n.val o = S ∧ B n.val) : Supported (I ∪ J) n.val := by
    have hd : Disjoint (C.cluster n.val o) C.plane := h.1.symm ▸ disj
    have cut := C.cluster_closed ho (C.noArm_of_cluster_disjoint hd)
    rwa [h.1] at cut
  rw [currentCountEventMass_restrict G (I ∪ J) K a _ hs,← closedCutCountMass_factor_both G S a K]
  unfold currentCountEventMass
  apply tsum_congr
  intro n
  have eq := C.cluster_restrictInside S mirrorS n.property.1 oS
  have out := outside n.val n.property.1
  have event : (C.cluster n.val o = S ∧ B n.val) ↔
      (C.cluster (restrictCounts I n.val) o = S ∧ B (restrictCounts J n.val)) := by rw [eq,out]
  by_cases h : C.cluster n.val o = S ∧ B n.val
  · rw [ite_eq_left h,ite_eq_left (event.mp h)]
  · rw [ite_eq_right h,ite_eq_right (fun hr => h (event.mpr hr))]

theorem restricted_arm_eq_partition (H : Finset E)
    (mirrorH : ∀ e, C.reflection.edge e ∈ H ↔ e ∈ H) (K : ℝ≥0) {y : V} (hy : ¬ C.right y) :
    currentCountEventMass G H (fun _ => K) 0 (fun n => C.arm n y) =
      currentPartition G H (fun _ => K) (twoSource y (C.reflection.vertex y)) := by
  by_cases h : y ∈ C.plane
  · rw [C.fixes_plane y h,show twoSource y y = 0 from ZModModule.add_self _]
    unfold currentCountEventMass currentPartition
    apply tsum_congr
    intro n
    exact ite_eq_left (show C.arm n.val y from ⟨y,h,.refl⟩)
  let K' : E → ℝ≥0 := maskCurrentCoupling H (fun _ => K)
  have symm : ∀ e ∈ C.half, K' (C.reflection.edge e) = K' e := by
    intro e _
    simp only [K',maskCurrentCoupling,mirrorH]
  have arm := symmetricCountEventMass_arm_eq_partition G C.half C.reflection C.half_disjoint
    C.plane C.fixes_plane C.right C.right_side K' symm y hy ((C.flip_right y).mpr ⟨hy,h⟩)
  change currentCountEventMass G Finset.univ K' 0 (fun n => C.arm n y) =
      currentPartition G Finset.univ K' (twoSource y (C.reflection.vertex y)) at arm
  rw [currentCountEventMass_mask,currentPartition_mask] at arm
  exact arm

theorem restricted_arm_le_correlation (H : Finset E)
    (mirrorH : ∀ e, C.reflection.edge e ∈ H ↔ e ∈ H) (K : ℝ≥0) {y : V} (hy : ¬ C.right y) :
    currentCountEventMass G H (fun _ => K) 0 (fun n => C.arm n y) ≤
      currentPartition G H (fun _ => K) 0 *
        ENNReal.ofReal (isingCorrelation G (fun _ => (K : ℝ)) y (C.reflection.vertex y)) := by
  let x := fun _ : E => Real.tanh (K : ℝ)
  let Z := currentPartition G H (fun _ => K) 0
  let N := currentPartition G H (fun _ => K) (twoSource y (C.reflection.vertex y))
  have range (e : E) : 0 ≤ x e ∧ x e ≤ 1 :=
    ⟨by simpa only [x,maskedTanh,Finset.mem_univ,ite_true] using maskedTanh_nonneg Finset.univ (fun _ => K) e,
      (Real.tanh_lt_one _).le⟩
  have bound : sourceCorrelationOn G x H y (C.reflection.vertex y) ≤
      isingCorrelation G (fun _ => (K : ℝ)) y (C.reflection.vertex y) := by
    rw [isingCorrelation_eq_source G (fun _ => (K : ℝ)) (fun _ => K.property)]
    have mono := sourceCorrelationOn_mono_support G x range (Finset.subset_univ H) y (C.reflection.vertex y)
    simpa [sourceCorrelationOn,sourceCorrelation,sourceSumOn_eq_zero_extension] using mono
  rw [C.restricted_arm_eq_partition H mirrorH K hy]
  change N ≤ Z * _
  calc
    N = Z * (N/Z) := by rw [mul_comm,ENNReal.div_mul_cancel
      (currentPartition_zero_ne_zero G H (fun _ => K)) (currentPartition_ne_top G H (fun _ => K) 0)]
    _ ≤ _ := by
      rw [currentPartition_ratio_eq_restricted_correlation]
      gcongr

theorem cluster_arm_le_correlation (S : Finset V)
    (mirrorS : ∀ v, C.reflection.vertex v ∈ S ↔ v ∈ S) (disj : Disjoint S C.plane)
    (K : ℝ≥0) {o x y : V} (ho : ¬ C.right o) (hy : ¬ C.right y) (oS : o ∈ S) (xS : x ∈ S) :
    currentCountEventMass G Finset.univ (fun _ => K) (twoSource o x) (fun n => C.cluster n o = S ∧ C.arm n y) ≤
      currentCountEventMass G Finset.univ (fun _ => K) (twoSource o x) (fun n => C.cluster n o = S) *
        ENNReal.ofReal (isingCorrelation G (fun _ => (K : ℝ)) y (C.reflection.vertex y)) := by
  let I := internalEdges G S
  let T := Finset.univ \ S
  let J := internalEdges G T
  let a := twoSource o x
  let Z := currentCountEventMass G I (fun _ => K) (restrictSources S a) (fun n => C.cluster n o = S)
  have outZero : restrictSources T a = 0 := by
    funext v
    by_cases hv : v ∈ S
    · simp [T,restrictSources,hv]
    · have n₀ : v ≠ o := fun h => hv (h ▸ oS)
      have n₁ : v ≠ x := fun h => hv (h ▸ xS)
      simp [T,a,restrictSources,hv,twoSource,Pi.single,Function.update,n₀,n₁]
  have joint := C.cluster_countMass_factor (fun _ => K) a S mirrorS disj ho oS
    (fun n => C.arm n y) (fun _ supp => C.arm_restrictOutside S mirrorS disj supp y)
  change _ = Z * currentCountEventMass G J (fun _ => K) (restrictSources T a) _ at joint
  rw [outZero] at joint
  have marginal := C.cluster_countMass_factor (fun _ => K) a S mirrorS disj ho oS
    (fun _ => True) (fun _ _ => Iff.rfl)
  change _ = Z * currentCountEventMass G J (fun _ => K) (restrictSources T a) (fun _ => True) at marginal
  rw [outZero] at marginal
  have marginal' : currentCountEventMass G Finset.univ (fun _ => K) a (fun n => C.cluster n o = S) =
      Z * currentPartition G J (fun _ => K) 0 := by
    have same : (fun n : E → ℕ => C.cluster n o = S ∧ True) = (fun n => C.cluster n o = S) := by
      funext n
      exact and_true _
    rw [same] at marginal
    simpa only [currentCountEventMass,currentPartition,ite_true] using marginal
  rw [joint,marginal',mul_assoc]
  have mirrorT (v : V) : C.reflection.vertex v ∈ T ↔ v ∈ T := by simpa [T] using not_congr (mirrorS v)
  have arm := C.restricted_arm_le_correlation J (C.internal_reflect T mirrorT) K hy
  exact mul_le_mul_right arm Z

end
end PaperA.Ising.Folded.FoldedCutGeometry
-/
-- P1 END PaperA.IsingFoldedBoundaryMass

-- P1 SOURCE PaperA.IsingFoldedPositiveSwitch block
/-
module

public import PaperA.IsingFoldedAssembly

/-! Exact switching on the positive folded support. The event is
determined by the total counts on each reflected pair, so it survives
the exchange of labelled copies at arbitrary sources. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.Folded

noncomputable section
open scoped Classical BigOperators ENNReal NNReal
open PaperA.FK PaperA.Relay.Current

variable {V E F : Type*} [Fintype V] [Fintype E] [Fintype F]

/-- The path uses positive total multiplicities, even or odd, from
the two sides of the reflected pair. -/
def foldedPositiveArm (G : Graph V E) (plane : Finset V) (q : E → ℕ) (u : V) : Prop :=
  ∃ v ∈ plane, Reach G (commonPositive q Finset.univ Finset.univ) u v

private def labelEventTrueEquiv (G : Graph V E) (r : V ↪ V)
    (fixed a : Bits V) (q : E → ℕ) :
    LabelEvent G r fixed a q (fun _ => True) ≃ Fibre G r fixed q a where
  toFun R := ⟨R.val,R.property.1⟩
  invFun R := ⟨R.val,R.property,trivial⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem foldedPositiveArm_fibre_card (G : Graph V E) (r : V ↪ V)
    (plane : Finset V) (hplane : ∀ v ∈ plane, r v = v)
    (fixed a : Bits V) (q : E → ℕ) (u : V) (arm : foldedPositiveArm G plane q u) :
    Nat.card (Fibre G r fixed q a) = Nat.card (Fibre G r fixed q (a+twoSource u (r u))) := by
  obtain ⟨v,hv,path⟩ := arm
  obtain ⟨P,S,_,simple⟩ := (reach_copies path).exists_simplePath
  exact Nat.card_congr (switchEquiv G r fixed a simple (hplane v hv))

/-- Regroup the two halves by the pair totals while retaining any event
on those totals. -/
theorem folded_pair_count_mass_eq_fibres (G : Graph V E) (r : V ↪ V)
    (fixed a : Bits V) (K : E → ℝ≥0) (A : (E → ℕ) → Prop) :
    (∑' p : CurrentPairEvent G r fixed a (fun _ => True),
      if A (countTotal p) then currentWeight K p.val.1 * currentWeight K p.val.2 else 0) =
      ∑' q, if A q then currentWeight K q * Nat.card (Fibre G r fixed q a) else 0 := by
  let W (p : CurrentPairEvent G r fixed a (fun _ => True)) : ℝ≥0∞ :=
    if A (countTotal p) then currentWeight K p.val.1 * currentWeight K p.val.2 else 0
  change (∑' p, W p) = _
  rw [← tsum_fiberwise W countTotal]
  apply tsum_congr
  intro q
  change (∑' p : {p : CurrentPairEvent G r fixed a (fun _ => True) // countTotal p = q}, W p.val) = _
  rw [← (splitCountEquiv G r fixed a q (fun _ => True)).tsum_eq (fun p => W p.val),tsum_fintype]
  by_cases h : A q
  · rw [ite_eq_left h,← Nat.card_congr (labelEventTrueEquiv G r fixed a q),
      folded_total_eq_unlabelled G r fixed a q K (fun _ => True)]
    apply Finset.sum_congr (by ext s; simp)
    intro s _
    unfold W
    rw [((splitCountEquiv G r fixed a q (fun _ => True)) s).property,ite_eq_left h]
    rfl
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro s _
    unfold W
    rw [((splitCountEquiv G r fixed a q (fun _ => True)) s).property,ite_eq_right h]

/-- Pair multiplicities read directly from the assembled full current. -/
def assembledFoldedTotals (n : AssembledEdges E F → ℕ) : E → ℕ :=
  fun e => n (.inl e)+n (.inr (.inl e))

def assembledFoldedCountMass (G : Graph V E) (r : V ↪ V) (free : Graph V F)
    (K : E → ℝ≥0) (Kfree : F → ℝ≥0) (a : Bits V) (A : (E → ℕ) → Prop) : ℝ≥0∞ :=
  ∑' n : CurrentOn (assembledGraph G r free) Finset.univ a,
    if A (assembledFoldedTotals n.val) then currentWeight (assembledCoupling K Kfree) n.val else 0

private def assembledCurrentAsEvent (G : Graph V E) (r : V ↪ V) (free : Graph V F) (a : Bits V) :
    CurrentOn (assembledGraph G r free) Finset.univ a ≃ AssembledEvent G r free a (fun _ => True) where
  toFun n := ⟨n.val,n.property.2,trivial⟩
  invFun n := ⟨n.val,(fun e h => (h (Finset.mem_univ e)).elim),n.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem assembledFoldedCountMass_eq_pair_sums (G : Graph V E) (r : V ↪ V) (free : Graph V F)
    (K : E → ℝ≥0) (Kfree : F → ℝ≥0) (a : Bits V) (A : (E → ℕ) → Prop) :
    assembledFoldedCountMass G r free K Kfree a A =
      ∑' f : F → ℕ, currentWeight Kfree f *
        (∑' q : E → ℕ, if A q then currentWeight K q *
          Nat.card (Fibre G r (multiplicityBoundary free f) q a) else 0) := by
  let i := (assembledCurrentAsEvent G r free a).trans (currentAssemblyEquiv G r free a (fun _ => True))
  unfold assembledFoldedCountMass
  rw [← i.symm.tsum_eq,tsum_sigma']
  apply tsum_congr
  intro f
  rw [← folded_pair_count_mass_eq_fibres,← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro p
  change (if A (countTotal p) then
      currentWeight (assembledCoupling K Kfree) (assembleCounts p.val.1 p.val.2 f) else 0) =
    currentWeight Kfree f *
      (if A (countTotal p) then currentWeight K p.val.1 * currentWeight K p.val.2 else 0)
  rw [assembled_weight]
  by_cases h : A (countTotal p) <;> simp only [h,ite_true,ite_false,mul_zero]

/-- Reflected-current switching with any starting source vector and
any additional condition determined by the folded totals. -/
theorem assembledFoldedCountMass_switch (G : Graph V E) (r : V ↪ V) (free : Graph V F)
    (plane : Finset V) (hplane : ∀ v ∈ plane, r v = v)
    (K : E → ℝ≥0) (Kfree : F → ℝ≥0) (a : Bits V) (u : V)
    (A : (E → ℕ) → Prop) (hA : ∀ q, A q → foldedPositiveArm G plane q u) :
    assembledFoldedCountMass G r free K Kfree a A =
      assembledFoldedCountMass G r free K Kfree (a+twoSource u (r u)) A := by
  rw [assembledFoldedCountMass_eq_pair_sums,assembledFoldedCountMass_eq_pair_sums]
  apply tsum_congr
  intro f
  congr 1
  apply tsum_congr
  intro q
  by_cases h : A q
  · simp only [ite_eq_left h]
    rw [foldedPositiveArm_fibre_card G r plane hplane _ a q u (hA q h)]
  · simp only [ite_eq_right h]

theorem assembledFoldedCountMass_add_complement (G : Graph V E) (r : V ↪ V) (free : Graph V F)
    (K : E → ℝ≥0) (Kfree : F → ℝ≥0) (a : Bits V) (A : (E → ℕ) → Prop) :
    assembledFoldedCountMass G r free K Kfree a A +
      assembledFoldedCountMass G r free K Kfree a (fun q => ¬ A q) =
      currentPartition (assembledGraph G r free) Finset.univ (assembledCoupling K Kfree) a := by
  unfold assembledFoldedCountMass currentPartition
  rw [← tsum_add]
  apply tsum_congr
  intro n
  by_cases h : A (assembledFoldedTotals n.val) <;> simp [h]

/-- The reflected-charge mass is the part removed by conditioning on
absence of the arm, whenever each reflected-source configuration
forces the arm. -/
theorem assembledFoldedCountMass_cancel (G : Graph V E) (r : V ↪ V) (free : Graph V F)
    (plane : Finset V) (hplane : ∀ v ∈ plane, r v = v)
    (K : E → ℝ≥0) (Kfree : F → ℝ≥0) (a : Bits V) (u : V)
    (forces : ∀ n : AssembledEdges E F → ℕ,
      multiplicityBoundary (assembledGraph G r free) n = a+twoSource u (r u) →
      foldedPositiveArm G plane (assembledFoldedTotals n) u) :
    assembledFoldedCountMass G r free K Kfree a (fun q => ¬ foldedPositiveArm G plane q u) +
      currentPartition (assembledGraph G r free) Finset.univ (assembledCoupling K Kfree)
        (a+twoSource u (r u)) =
      currentPartition (assembledGraph G r free) Finset.univ (assembledCoupling K Kfree) a := by
  have restrict :
      assembledFoldedCountMass G r free K Kfree (a+twoSource u (r u))
        (fun q => foldedPositiveArm G plane q u) =
      currentPartition (assembledGraph G r free) Finset.univ (assembledCoupling K Kfree)
        (a+twoSource u (r u)) := by
    unfold assembledFoldedCountMass currentPartition
    apply tsum_congr
    intro n
    exact ite_eq_left (forces n.val n.property.2)
  rw [← restrict,← assembledFoldedCountMass_switch G r free plane hplane K Kfree a u _ (fun _ h => h),
    add_comm,assembledFoldedCountMass_add_complement]

end
end PaperA.Ising.Folded

-/
-- P1 END PaperA.IsingFoldedPositiveSwitch

-- P1 SOURCE PaperA.IsingMagneticDifferentialIntegration block
/-
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-! The integration of the magnetic differential inequality at fixed
subcritical coupling, in a form uniform in the finite periodic volume. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.Xi

noncomputable section

/-- Twice integrating the susceptibility inequality gives the cubic
small-field estimate, with an explicit coefficient. -/
theorem magnetization_le_cubic_of_response {m : ℝ → ℝ} {a b : ℝ}
    (aPos : 0 < a) (bPos : 0 < b) (atZero : m 0 = 0)
    (diff : ∀ t ∈ Set.Icc (0 : ℝ) b, DifferentiableAt ℝ m t)
    (χPos : ∀ t ∈ Set.Icc (0 : ℝ) b, 0 < deriv m t)
    (χDiff : ∀ t ∈ Set.Icc (0 : ℝ) b, DifferentiableAt ℝ (deriv m) t)
    (slope : ∀ t ∈ Set.Ioo (0 : ℝ) b,
      a*t*(deriv m t)^4 ≤ -deriv (deriv m) t) :
    m b ≤ 3*(2/(3*a))^(1/3 : ℝ)*b^(1/3 : ℝ) := by
  let χ := deriv m
  let D := (2/(3*a))^(1/3 : ℝ)
  have DPos : 0 < D := by unfold D; positivity
  have DCube : D^3 = 2/(3*a) := by
    unfold D
    rw [← Real.rpow_natCast _ 3,← Real.rpow_mul (by positivity : 0 ≤ 2/(3*a))]
    norm_num
  let f (t : ℝ) := (χ t)⁻¹^3-(3*a/2)*t^2
  have fDeriv (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) b) :
      HasDerivAt f (3*(-deriv χ t)/(χ t)^4-3*a*t) t := by
    have d := (((χDiff t ht).hasDerivAt.inv (χPos t ht).ne').pow 3).sub
      (((hasDerivAt_id t).pow 2).const_mul (3*a/2))
    convert d using 1 <;> try rfl
    simp only [id_eq]
    change 3*(-deriv χ t)/(χ t)^4-3*a*t =
      3*(χ t)⁻¹^2*(-deriv χ t/(χ t)^2) - (3*a/2)*(2*t^1*1)
    field_simp [(χPos t ht).ne']
    <;> ring
  have mono : MonotoneOn f (Set.Icc (0 : ℝ) b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 b)
      (fun t ht => (fDeriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (fDeriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    intro t ht
    have ht' : t ∈ Set.Ioo (0 : ℝ) b := by simpa only [interior_Icc] using ht
    have positive : 0 < χ t := χPos t (interior_subset ht)
    rw [(fDeriv t (interior_subset ht)).deriv]
    have aux : a*t ≤ -deriv χ t/(χ t)^4 := (le_div_iff₀ (pow_pos positive 4)).mpr (slope t ht')
    rw [mul_div_assoc,sub_nonneg]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left aux (by norm_num : (0 : ℝ) ≤ 3)
  have zeroMem : (0 : ℝ) ∈ Set.Icc 0 b := ⟨le_rfl,bPos.le⟩
  have bMem : b ∈ Set.Icc 0 b := ⟨bPos.le,le_rfl⟩
  have responseCap (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) b) :
      χ t ≤ D*(t^( (1/3 : ℝ)-1)) := by
    have hmem : t ∈ Set.Icc (0 : ℝ) b := ⟨ht.1.le,ht.2.le⟩
    have positive := χPos t hmem
    have compare := mono zeroMem hmem ht.1.le
    have fZero : 0 ≤ f 0 := by
      unfold f
      simp only [zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero,sub_zero]
      exact pow_nonneg (inv_nonneg.mpr (χPos 0 zeroMem).le) _
    have integrate : (3*a/2)*t^2 ≤ (χ t)⁻¹^3 := by
      exact sub_nonneg.mp (fZero.trans compare)
    have tpow : (t^(2/3 : ℝ))^3 = t^2 := by
      rw [← Real.rpow_natCast _ 3,← Real.rpow_mul ht.1.le]
      norm_num
    have tPowPos : 0 < t^(2/3 : ℝ) := Real.rpow_pos_of_pos ht.1 _
    have invBound : (χ t)^3 * t^2 ≤ 2/(3*a) := by
      have mul := mul_le_mul_of_nonneg_right integrate (pow_nonneg positive.le 3)
      have cancel : (χ t)⁻¹^3*(χ t)^3 = 1 := by rw [← mul_pow,inv_mul_cancel₀ positive.ne',one_pow]
      rw [cancel] at mul
      apply (le_div_iff₀ (by positivity : 0 < 3*a)).mpr
      nlinarith only [mul]
    have cubed : (χ t * t^(2/3 : ℝ))^3 ≤ D^3 := by rw [mul_pow,tpow,DCube]; exact invBound
    have uncubed : χ t * t^(2/3 : ℝ) ≤ D := le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) DPos.le cubed
    have rearrange := (le_div_iff₀ tPowPos).mpr uncubed
    have expIdentity : (1/3 : ℝ)-1 = -(2/3) := by norm_num
    rw [expIdentity,Real.rpow_neg ht.1.le,← div_eq_mul_inv]
    exact rearrange
  let F (t : ℝ) := 3*D*t^(1/3 : ℝ)-m t
  have FDerivative (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) b) :
      HasDerivAt F (D*t^((1/3 : ℝ)-1)-χ t) t := by
    have d := ((Real.hasDerivAt_rpow_const (p := (1/3 : ℝ)) (Or.inl ht.1.ne')).const_mul (3*D)).sub
      (diff t ⟨ht.1.le,ht.2.le⟩).hasDerivAt
    convert d using 1 <;> try rfl
    ring
  have monoF : MonotoneOn F (Set.Icc (0 : ℝ) b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 b)
      (fun t ht => (((Real.continuousAt_rpow_const t (1/3 : ℝ) (Or.inr (by norm_num))).const_mul
        (3*D)).sub (diff t ht).continuousAt).continuousWithinAt)
    · intro t ht
      rw [interior_Icc] at ht
      exact (FDerivative t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      change 0 ≤ deriv F t
      rw [(FDerivative t ht).deriv]
      exact sub_nonneg.mpr (responseCap t ht)
  have small := monoF zeroMem bMem bPos.le
  have FZero : F 0 = 0 := by
    unfold F
    rw [atZero,Real.zero_rpow (by norm_num : (1/3 : ℝ) ≠ 0),mul_zero,sub_zero]
  rw [FZero] at small
  exact sub_nonneg.mp small

end
end PaperA.Ising.Xi

-/
-- P1 END PaperA.IsingMagneticDifferentialIntegration

-- P1 SOURCE PaperA.IsingReflectedExitDecomposition block
/-
module

public import PaperA.NativeFourDimensionalFoldedBoundarySum
public import PaperA.NativeCriticalSharpCut

/-! The finite intersection argument for a family of reflected cuts.
A boundary bond of the simultaneous no-arm region leaves at least
one directional region. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.Xi

noncomputable section
open scoped Classical BigOperators ENNReal NNReal
open PaperA.FK PaperA.Ising PaperA.Ising.FreeLatticeBox PaperA.Relay.Current

variable {V E I : Type*} [Fintype V] [Fintype E] [Fintype I]

/-- The vertices belonging to every directional no-arm region. -/
def simultaneousNoArmRegion (T : I → Finset V) : Finset V :=
  Finset.univ.filter fun v => ∀ i, v ∈ T i

theorem mem_simultaneousNoArmRegion (T : I → Finset V) (v : V) :
    v ∈ simultaneousNoArmRegion T ↔ ∀ i, v ∈ T i := by
  simp only [simultaneousNoArmRegion,Finset.mem_filter,Finset.mem_univ,true_and]

/-- Exit weight for one direction. The correlation is evaluated
inside the clipped region, and the exit condition uses the full
directional region. -/
def directionalClippedExitWeight (G : Graph V E) (K : ℝ)
    (D S : Finset V) (o : V) (j : E × V × V) : ℝ :=
  if o ∈ D ∩ S ∧ j.2.1 ∈ D ∧ Crosses G S j.1 j.2.1 j.2.2 then
    K * sourceCorrelationOn G (fun _ => Real.tanh K) (internalEdges G (D ∩ S)) o j.2.1
  else 0

private theorem reflected_tanh_nonneg {K : ℝ} (hK : 0 ≤ K) : 0 ≤ Real.tanh K := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.mpr hK) (Real.cosh_pos _).le

private theorem directionalClippedExitWeight_nonneg (G : Graph V E) {K : ℝ}
    (hK : 0 ≤ K) (D S : Finset V) (o : V) (j : E × V × V) :
    0 ≤ directionalClippedExitWeight G K D S o j := by
  unfold directionalClippedExitWeight
  split
  · exact mul_nonneg hK (sourceCorrelationOn_nonneg G _ (fun _ => reflected_tanh_nonneg hK) _ _ _)
  · exact le_rfl

/-- Charging each crossing bond to a direction in which it exits
gives the deterministic inequality before averaging the currents. -/
theorem simultaneousNoArm_linearExit_le_directions (G : Graph V E) {K : ℝ}
    (hK : 0 ≤ K) (D : Finset V) (T : I → Finset V) (o : V)
    (clip : simultaneousNoArmRegion T ⊆ D) (root : o ∈ simultaneousNoArmRegion T) :
    linearExitCoefficient G K (simultaneousNoArmRegion T) o ≤
      ∑ i, ∑ j : E × V × V, directionalClippedExitWeight G K D (T i) o j := by
  let S := simultaneousNoArmRegion T
  have act (_e : E) : 0 ≤ Real.tanh K ∧ Real.tanh K ≤ 1 :=
    ⟨reflected_tanh_nonneg hK,(Real.tanh_lt_one _).le⟩
  unfold linearExitCoefficient
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  by_cases h : Crosses G S j.1 j.2.1 j.2.2
  · have missing : ∃ i, j.2.2 ∉ T i :=
      Classical.not_forall.mp (fun all => h.2.1 ((mem_simultaneousNoArmRegion T _).mpr all))
    obtain ⟨i,hi⟩ := missing
    have owns : S ⊆ T i := fun _ h => (mem_simultaneousNoArmRegion T _).mp h i
    have sub : S ⊆ D ∩ T i := fun _ hz => Finset.mem_inter.mpr ⟨clip hz,owns hz⟩
    have localCross : Crosses G (T i) j.1 j.2.1 j.2.2 := ⟨owns h.1,hi,h.2.2⟩
    have ok : o ∈ D ∩ T i ∧ j.2.1 ∈ D ∧ Crosses G (T i) j.1 j.2.1 j.2.2 :=
      ⟨sub root,clip h.1,localCross⟩
    rw [ite_eq_left h]
    calc
      _ ≤ directionalClippedExitWeight G K D (T i) o j := by
        unfold directionalClippedExitWeight
        rw [ite_eq_left ok]
        exact mul_le_mul_of_nonneg_left
          (sourceCorrelationOn_mono_support G _ act (subset_internalEdges G sub) o j.2.1) hK
      _ ≤ _ := Finset.single_le_sum
        (fun l _ => directionalClippedExitWeight_nonneg G hK D (T l) o j) (Finset.mem_univ i)
  · rw [ite_eq_right h]
    exact Finset.sum_nonneg fun l _ => directionalClippedExitWeight_nonneg G hK D (T l) o j

/-- Averaging the intersection inequality against a current law
gives the directional exit lower bound from an explicit no-cut
threshold. The geometric clipping applies to every realization. -/
theorem simultaneousNoArm_exit_lower_mass {Ω : Type*}
    (G : Graph V E) {K θ : ℝ} (hK : 0 ≤ K) (D boundary : Finset V)
    (o : V) (T : Ω → I → Finset V) (w : Ω → ℝ≥0∞)
    (clip : ∀ ω, simultaneousNoArmRegion (T ω) ⊆ D)
    (interior : ∀ ω, Disjoint (simultaneousNoArmRegion (T ω)) boundary)
    (noCut : ∀ S : Finset V, o ∈ S → Disjoint S boundary → θ ≤ linearExitCoefficient G K S o) :
    ENNReal.ofReal θ * (∑' ω, if o ∈ simultaneousNoArmRegion (T ω) then w ω else 0) ≤
      ∑' ω, w ω * ENNReal.ofReal
        (∑ i, ∑ j : E × V × V, directionalClippedExitWeight G K D (T ω i) o j) := by
  rw [← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro ω
  dsimp only
  by_cases root : o ∈ simultaneousNoArmRegion (T ω)
  · rw [ite_eq_left root,mul_comm (ENNReal.ofReal θ)]
    have lower := (noCut _ root (interior ω)).trans
      (simultaneousNoArm_linearExit_le_directions G hK D (T ω) o (clip ω) root)
    gcongr
  · rw [ite_eq_right root,mul_zero]
    exact bot_le

end
end PaperA.Ising.Xi

-/
-- P1 END PaperA.IsingReflectedExitDecomposition

-- P1 SOURCE PaperA.IsingSusceptibilityIntegration block
/-
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The integration and inversion of the inverse-susceptibility
inequality at the logarithmic bubble scale. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.Xi

noncomputable section

/-- An antiderivative of 1 - log on the positive half-line. -/
def susceptibilityPrimitive (x : ℝ) : ℝ := x*(2-Real.log x)

private theorem hasDerivAt_susceptibilityPrimitive {x : ℝ} (hx : 0 < x) :
    HasDerivAt susceptibilityPrimitive (1-Real.log x) x := by
  unfold susceptibilityPrimitive
  have h := (hasDerivAt_id x).mul ((hasDerivAt_const x (2 : ℝ)).sub (Real.hasDerivAt_log hx.ne'))
  convert h using 1 <;> try rfl
  simp only [Pi.sub_apply,id_eq,one_mul,zero_sub,mul_neg,mul_inv_cancel₀ hx.ne']
  ring

theorem susceptibilityPrimitive_nonneg {x : ℝ} (hx : 0 ≤ x) (h₁ : x ≤ 1) :
    0 ≤ susceptibilityPrimitive x := by
  unfold susceptibilityPrimitive
  exact mul_nonneg hx (by linarith only [Real.log_nonpos hx h₁])

theorem susceptibilityPrimitive_monoOn :
    MonotoneOn susceptibilityPrimitive (Set.Ioc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 1)
    (fun x hx => (hasDerivAt_susceptibilityPrimitive hx.1).continuousAt.continuousWithinAt)
    (fun x hx => (hasDerivAt_susceptibilityPrimitive
      (show x ∈ Set.Ioc (0 : ℝ) 1 from interior_subset hx).1).differentiableAt.differentiableWithinAt)
  intro x hx
  have inside : x ∈ Set.Ioc (0 : ℝ) 1 := interior_subset hx
  rw [(hasDerivAt_susceptibilityPrimitive inside.1).deriv]
  linarith only [Real.log_nonpos inside.1.le inside.2]

/-- Integrating the finite-volume inverse-susceptibility inequality
needs no estimate on the upper-end susceptibility. -/
theorem inverse_susceptibility_gap_le_primitive (χ : ℝ → ℝ)
    {a b rate : ℝ} (ab : a ≤ b) (ratePos : 0 < rate)
    (one : ∀ t ∈ Set.Icc a b, 1 ≤ χ t)
    (diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ χ t)
    (lower : ∀ t ∈ Set.Icc a b,
      rate ≤ (1+Real.log (χ t)) * (-deriv (fun s => (χ s)⁻¹) t)) :
    rate*(b-a) ≤ susceptibilityPrimitive ((χ a)⁻¹) := by
  let u (t : ℝ) := (χ t)⁻¹
  let f (t : ℝ) := -susceptibilityPrimitive (u t)-rate*t
  have pos (t : ℝ) (ht : t ∈ Set.Icc a b) : 0 < χ t := zero_lt_one.trans_le (one t ht)
  have response (t : ℝ) (ht : t ∈ Set.Icc a b) :
      HasDerivAt f ((1+Real.log (χ t))*(-deriv u t)-rate) t := by
    have hu := ((diff t ht).inv (pos t ht).ne').hasDerivAt
    have deriv := ((hasDerivAt_susceptibilityPrimitive (inv_pos.mpr (pos t ht))).comp t hu).neg.sub
      ((hasDerivAt_id t).const_mul rate)
    convert deriv using 1 <;> try rfl
    change (1+Real.log (χ t))*(-_root_.deriv u t)-rate = -((1-Real.log (χ t)⁻¹)*_root_.deriv u t)-rate*1
    rw [Real.log_inv]
    ring
  have inc : MonotoneOn f (Set.Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun t ht => (response t ht).continuousAt.continuousWithinAt)
      (fun t ht => (response t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    intro t ht
    have ht' : t ∈ Set.Icc a b := interior_subset ht
    rw [(response t ht').deriv]
    exact sub_nonneg.mpr (lower t ht')
  have compare := inc (show a ∈ Set.Icc a b from ⟨le_rfl,ab⟩)
    (show b ∈ Set.Icc a b from ⟨ab,le_rfl⟩) ab
  have bPos := pos b ⟨ab,le_rfl⟩
  have rhsNonneg : 0 ≤ susceptibilityPrimitive (u b) :=
    susceptibilityPrimitive_nonneg (inv_nonneg.mpr bPos.le)
      ((inv_le_one₀ bPos).mpr (one b ⟨ab,le_rfl⟩))
  dsimp only [f] at compare
  change _ ≤ susceptibilityPrimitive (u a)
  linarith only [compare,rhsNonneg]

/-- Inverting the primitive bound preserves one logarithm in the
distance to the critical coupling. -/
theorem susceptibility_le_log_over_deficit {χ δ D : ℝ}
    (chiOne : 1 ≤ χ) (δpos : 0 < δ) (DOne : 1 ≤ D)
    (bound : δ ≤ D*susceptibilityPrimitive χ⁻¹) :
    χ ≤ (2*D*(1+Real.log (2*D)))*(1+|Real.log δ|)/δ := by
  have chiPos : 0 < χ := zero_lt_one.trans_le chiOne
  have Dpos : 0 < D := zero_lt_one.trans_le DOne
  let y := δ*χ
  have yPos : 0 < y := mul_pos δpos chiPos
  have mass : y ≤ D*(2+Real.log χ) := by
    unfold susceptibilityPrimitive at bound
    rw [Real.log_inv,sub_neg_eq_add,← mul_assoc,← div_eq_mul_inv,div_mul_eq_mul_div] at bound
    exact (le_div_iff₀ chiPos).mp bound
  have separate : Real.log χ = Real.log y-Real.log δ := by
    dsimp only [y]
    rw [Real.log_mul δpos.ne' chiPos.ne']
    ring
  have scale := Real.log_le_sub_one_of_pos (div_pos yPos (by positivity : 0 < 2*D))
  rw [Real.log_div yPos.ne' (by positivity : 2*D ≠ 0)] at scale
  have weighted := mul_le_mul_of_nonneg_left scale Dpos.le
  have simplify : D*(y/(2*D)-1) = y/2-D := by field_simp [Dpos.ne']
  rw [simplify] at weighted
  rw [separate] at mass
  have yBound : y ≤ 2*D*(1+Real.log (2*D)+|Real.log δ|) := by
    have logNeg : -(Real.log δ) ≤ |Real.log δ| := neg_le_abs _
    nlinarith only [mass,weighted,mul_le_mul_of_nonneg_left logNeg Dpos.le]
  have logD : 0 ≤ Real.log (2*D) := Real.log_nonneg (by linarith only [DOne])
  have absorb : 1+Real.log (2*D)+|Real.log δ| ≤ (1+Real.log (2*D))*(1+|Real.log δ|) := by
    nlinarith only [mul_nonneg logD (abs_nonneg (Real.log δ))]
  apply (le_div_iff₀ δpos).mpr
  rw [mul_comm χ δ]
  exact yBound.trans (by
    convert mul_le_mul_of_nonneg_left absorb (by positivity : 0 ≤ 2*D) using 1
    ring)

end
end PaperA.Ising.Xi
-/
-- P1 END PaperA.IsingSusceptibilityIntegration

-- P1 SOURCE PaperA.IsingTorusFoldedBoundary block
/-
module

public import PaperA.IsingTorusFoldedHalf
public import PaperA.IsingFoldedBoundaryEstimate
public import PaperA.NativeFourDimensionalFoldedCutTransfer

/-! The reflected boundary estimate on the same even native torus
used for the simultaneous no-arm lower bound. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.Torus

noncomputable section
open scoped Classical BigOperators ENNReal NNReal Fin.NatCast
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising.FreeLatticeBox PaperA.Ising.Xi
open PaperA.Ising.Folded PaperA.Relay.Current PaperA.FK.Torus.IsingGeometry

variable {M : ℕ} [NeZero (2*M)]

def torusFoldedCutGeometry (hL : 5 ≤ 2*M) (d : Axis) (positive : Bool) (p : Fin (2*M)) :
    FoldedCutGeometry (graph (2*M)) where
  reflection := reflectionRelabel hL d p
  half := foldedLeftBonds d positive p
  plane := foldedAxisPlanes d positive p
  right := foldedStrictRight d positive p
  vertex_inv := axisReflection_same d p
  edge_inv e := by
    change (reflectBond hL d p) ((reflectBond hL d p) e) = e
    nth_rw 1 [← reflectBond_inverse hL d p]
    exact Equiv.symm_apply_apply _ _
  fixes_plane := fun _ => axisReflection_fixes_foldedAxisPlanes d positive p
  flip_right v := by
    change foldedStrictRight d positive p (axisReflection d p v) ↔
      ¬ foldedStrictRight d positive p v ∧ v ∉ foldedAxisPlanes d positive p
    have same := foldedStrictLeft_reflect_iff d positive p (axisReflection d p v)
    rw [axisReflection_same] at same
    rw [← same]
    simp only [foldedStrictLeft,foldedStrictRight,foldedAxisPlanes,Finset.mem_filter,Finset.mem_univ,true_and]
    omega
  half_nonright e he := by
    have absent : ¬ (foldedStrictRight d positive p ((graph (2*M)).src e) ∨
        foldedStrictRight d positive p ((graph (2*M)).dst e)) := by
      intro h
      have reflected := (reflect_mem_foldedLeftBonds_iff hL d positive p e).mpr h
      have back : e ∈ (foldedLeftBonds d positive p).map (reflectBond hL d p).toEmbedding := by
        rw [Finset.mem_map_equiv,reflectBond_inverse hL d p]
        exact reflected
      exact Finset.disjoint_left.mp (foldedLeftBonds_disjoint hL d positive p) he back
    exact not_or.mp absent
  exterior_plane e he hr := by
    have noLeft : ¬ (foldedStrictLeft d positive p ((graph (2*M)).src e) ∨
        foldedStrictLeft d positive p ((graph (2*M)).dst e)) := by
      simpa only [foldedLeftBonds,Finset.mem_filter,Finset.mem_univ,true_and] using he
    have noRight := not_or.mp (fun h => hr ((reflect_mem_foldedLeftBonds_iff hL d positive p e).mpr h))
    have plane (v : Vertex (2*M)) (hl : ¬ foldedStrictLeft d positive p v) (hr : ¬ foldedStrictRight d positive p v) :
        v ∈ foldedAxisPlanes d positive p := by
      simp only [foldedStrictLeft,foldedStrictRight,foldedAxisPlanes,Finset.mem_filter,Finset.mem_univ,true_and] at *
      omega
    exact ⟨plane _ (not_or.mp noLeft).1 noRight.1,plane _ (not_or.mp noLeft).2 noRight.2⟩
  half_disjoint := foldedLeftBonds_disjoint hL d positive p
  right_side := torusFoldedRightSide hL d positive p

theorem torusFoldedCutGeometry_arm (hL : 5 ≤ 2*M) (d : Axis) (positive : Bool) (p : Fin (2*M))
    (n : Bond (2*M) → ℕ) (u : Vertex (2*M)) :
    (torusFoldedCutGeometry hL d positive p).arm n u ↔ torusFoldedPositiveArm hL d positive p n u := Iff.rfl

private theorem coordDistance_side (positive : Bool) (x : Fin (2*M)) {r : ℕ} (size : 2*r < M) :
    coordDistance x (sideCoordinate positive x r) = r := by
  unfold coordDistance sideCoordinate
  rw [add_sub_cancel_left]
  have val : ((r : ℕ) : Fin (2*M)).val = r := (Fin.val_natCast _ _).trans (Nat.mod_eq_of_lt (by omega))
  have small : r ≤ (-((r : ℕ) : Fin (2*M))).val := by
    rw [Fin.val_neg,val]
    split
    · rename_i h
      have he := congrArg Fin.val h
      rw [val,Fin.val_zero] at he
      omega
    · omega
  have same : cycleNorm ((r : ℕ) : Fin (2*M)) = r := by unfold cycleNorm; rw [val,min_eq_left small]
  cases positive
  · simpa only [signedCoordinate,Bool.false_eq_true,ite_false,cycleNorm,neg_neg,min_comm] using same
  · exact same

private theorem window_not_right {r : ℕ} (size : 2*r < M) (d : Axis) (positive : Bool)
    (o v : Vertex (2*M)) (hv : v ∈ supBall o r) :
    ¬ foldedStrictRight d positive (sideCoordinate positive (o d) r) v := by
  rcases foldedStrictLeft_or_on_face size d positive o v hv with h | h
  · exact fun hr => (not_lt_of_ge hr.2.le) h
  · simp [foldedStrictRight,foldedAxisOffset,h,signedCoordinate]

private theorem innerWindow_strict_left {r : ℕ} (size : 2*r < M) (hr : 0 < r) (d : Axis) (positive : Bool)
    (o v : Vertex (2*M)) (hv : v ∈ supBall o (r-1)) :
    foldedStrictLeft d positive (sideCoordinate positive (o d) r) v := by
  have outer : v ∈ supBall o r := mem_supBall.mpr fun j => (mem_supBall.mp hv j).trans (by omega)
  apply (foldedStrictLeft_or_on_face size d positive o v outer).resolve_right
  intro h
  have b := mem_supBall.mp hv d
  rw [h,coordDistance_side positive (o d) size] at b
  omega

abbrev OrientedTorusBond (M : ℕ) [NeZero (2*M)] := Bond (2*M) × Vertex (2*M) × Vertex (2*M)

def orientedEndpoints (j : OrientedTorusBond M) : Prop :=
    ((graph (2*M)).src j.1 = j.2.1 ∧ (graph (2*M)).dst j.1 = j.2.2) ∨
      ((graph (2*M)).src j.1 = j.2.2 ∧ (graph (2*M)).dst j.1 = j.2.1)

/-- The deterministic oriented bonds that can contribute to a clipped
exit. The inner endpoint stays strictly inside the root window. -/
def foldedWindowBonds (o : Vertex (2*M)) (r : ℕ) : Finset (OrientedTorusBond M) :=
  Finset.univ.filter fun j => j.2.1 ∈ supBall o (r-1) ∧ orientedEndpoints j

private theorem foldedTorus_bond_coordDistance_le_one (hL : 5 ≤ 2*M) (e : Bond (2*M)) (d : Axis) :
    coordDistance ((graph (2*M)).src e d) ((graph (2*M)).dst e d) ≤ 1 := by
  obtain ⟨⟨a,v⟩,rfl⟩ := (bondAnchorEquiv hL).symm.surjective e
  change coordDistance ((graph (2*M)).src (bondOfAnchor hL a v) d)
    ((graph (2*M)).dst (bondOfAnchor hL a v) d) ≤ 1
  have pair := ordered_or_swapped_of_pair_eq (graph_endpoints_bondOfAnchor hL a v)
  have step : coordDistance (v d) (Function.update v a (v a+1) d) ≤ 1 := by
    by_cases h : d = a
    · subst d
      rw [Function.update_self]
      exact coordDistance_of_neighbor hL (Or.inl rfl)
    · simp [Function.update_of_ne h]
  rcases pair with ⟨s,t⟩ | ⟨s,t⟩ <;> rw [s,t]
  · exact step
  · simpa only [coordDistance_symm] using step

private theorem foldedWindowBonds_dst_mem (hL : 5 ≤ 2*M) {r : ℕ} (hr : 0 < r) {o : Vertex (2*M)}
    {j : OrientedTorusBond M} (hj : j ∈ foldedWindowBonds o r) : j.2.2 ∈ supBall o r := by
  have h := (Finset.mem_filter.mp hj).2
  apply mem_supBall.mpr
  intro d
  have step : coordDistance (j.2.1 d) (j.2.2 d) ≤ 1 := by
    have e := foldedTorus_bond_coordDistance_le_one hL j.1 d
    rcases h.2 with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a,b] at e
    · exact e
    · rwa [coordDistance_symm] at e
  exact (coordDistance_triangle (o d) (j.2.1 d) (j.2.2 d)).trans (by have := mem_supBall.mp h.1 d; omega)

def windowFold (hL : 5 ≤ 2*M) (o : Vertex (2*M)) (r : ℕ) (i : FoldDirection) :=
  torusFoldedCutGeometry hL i.1 i.2 (sideCoordinate i.2 (o i.1) r)

def torusWindowBoundarySum (hL : 5 ≤ 2*M) (K : ℝ≥0) (o : Vertex (2*M)) (r : ℕ) : ℝ :=
  ∑ i : FoldDirection, ∑ j ∈ foldedWindowBonds o r,
    (K : ℝ) * (windowFold hL o r i).boundaryProduct K o j.2.1 j.2.2

private theorem windowFold_sides (hL : 5 ≤ 2*M) {r : ℕ} (size : 2*r < M) (hr : 0 < r)
    (o : Vertex (2*M)) (i : FoldDirection) (j : OrientedTorusBond M) (hj : j ∈ foldedWindowBonds o r) :
    let C := windowFold hL o r i
    ¬ C.right o ∧ C.right (C.reflection.vertex j.2.1) ∧ ¬ C.right j.2.2 := by
  intro C
  let p := sideCoordinate i.2 (o i.1) r
  have root : o ∈ supBall o r := mem_supBall.mpr (by intro d; simp)
  have rootSide := window_not_right size i.1 i.2 o o root
  have xSide := innerWindow_strict_left size hr i.1 i.2 o j.2.1 (Finset.mem_filter.mp hj).2.1
  have ySide := window_not_right size i.1 i.2 o j.2.2 (foldedWindowBonds_dst_mem hL hr hj)
  have reflected := (foldedStrictLeft_reflect_iff i.1 i.2 p (axisReflection i.1 p j.2.1))
  rw [axisReflection_same] at reflected
  exact ⟨rootSide,reflected.mp xSide,ySide⟩

set_option maxHeartbeats 1000000 in
private theorem windowExitTerm_le (hL : 5 ≤ 2*M) {r : ℕ} (size : 2*r < M) (hr : 0 < r) (K : ℝ≥0)
    (o : Vertex (2*M)) (i : FoldDirection) (j : OrientedTorusBond M) (hj : j ∈ foldedWindowBonds o r) :
    (∑' n : CurrentOn (graph (2*M)) Finset.univ 0,
      currentWeight (fun _ => K) n.val * ENNReal.ofReal (directionalClippedExitWeight (graph (2*M)) (K : ℝ)
        (supBall o (r-1)) (directionalNoArmWindow hL o r n.val i) o j)) ≤
      currentPartition (graph (2*M)) Finset.univ (fun _ => K) 0 *
        ENNReal.ofReal ((K : ℝ) * (windowFold hL o r i).boundaryProduct K o j.2.1 j.2.2) := by
  let : DecidableEq (Vertex (2*M)) := fun a b => Classical.propDecidable (a=b)
  let C := windowFold hL o r i
  let G := graph (2*M)
  let D := supBall o (r-1)
  let T (n : Bond (2*M) → ℕ) := directionalNoArmWindow hL o r n i
  let clip (n : Bond (2*M) → ℕ) := D ∩ T n
  let x := j.2.1
  let y := j.2.2
  let g (S : Finset (Vertex (2*M))) :=
    ENNReal.ofReal (sourceCorrelationOn G (fun _ => Real.tanh (K : ℝ)) (internalEdges G S) o x)
  let A (n : CurrentOn G Finset.univ 0) := if o ∈ clip n.val ∧ x ∈ clip n.val ∧ C.arm n.val y then
    currentWeight (fun _ => K) n.val * g (clip n.val) else 0
  have sides := windowFold_sides hL size hr o i j hj
  have sub (n : Bond (2*M) → ℕ) : clip n ⊆ C.away n := by
    intro v hv
    have ht := (Finset.mem_inter.mp hv).2
    have loc := (Finset.mem_filter.mp ht).2
    have notRight := window_not_right size i.1 i.2 o v (Finset.mem_filter.mp ht).1
    exact (C.mem_away_nonright notRight).mpr loc
  have upper := C.clippedBoundary_le_partition_mul K sides.1 sides.2.1 sides.2.2 clip sub
  have outer := foldedWindowBonds_dst_mem hL hr hj
  have scale (u : ℝ) : ENNReal.ofReal ((K : ℝ)*u) = ENNReal.ofReal (K : ℝ) * ENNReal.ofReal u :=
    ENNReal.ofReal_mul K.property
  change _ ≤ currentPartition G Finset.univ (fun _ => K) 0 * ENNReal.ofReal ((K : ℝ) * C.boundaryProduct K o x y)
  calc
    _ ≤ ∑' n, ENNReal.ofReal (K : ℝ) * A n := by
      apply tsum_le_tsum
      intro n
      dsimp only
      unfold directionalClippedExitWeight
      by_cases h : o ∈ D ∩ T n.val ∧ x ∈ D ∧ Crosses G (T n.val) j.1 x y
      · have arm : C.arm n.val y := Classical.byContradiction
          fun miss => h.2.2.2.1 (Finset.mem_filter.mpr ⟨outer,miss⟩)
        have h' : o ∈ clip n.val ∧ x ∈ clip n.val ∧ C.arm n.val y :=
          ⟨h.1,Finset.mem_inter.mpr ⟨h.2.1,h.2.2.1⟩,arm⟩
        change currentWeight (fun _ => K) n.val * ENNReal.ofReal
          (if o ∈ D ∩ T n.val ∧ x ∈ D ∧ Crosses G (T n.val) j.1 x y then
             (K : ℝ) * sourceCorrelationOn G (fun _ => Real.tanh (K : ℝ)) (internalEdges G (clip n.val)) o x
           else 0) ≤ _
        rw [ite_eq_left h]
        unfold A
        rw [ite_eq_left h',scale]
        exact le_of_eq (mul_left_comm _ _ _)
      · rw [ite_eq_right h,ENNReal.ofReal_zero,mul_zero]
        exact bot_le
    _ = ENNReal.ofReal (K : ℝ) * ∑' n, A n := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (K : ℝ) * (currentPartition G Finset.univ (fun _ => K) 0 *
        ENNReal.ofReal (C.boundaryProduct K o x y)) := mul_le_mul_right upper _
    _ = _ := by rw [scale,mul_left_comm]

theorem native_torus_directionalNoArmExitMass_le_boundarySum (hL : 5 ≤ 2*M) {r : ℕ} (size : 2*r < M)
    (hr : 0 < r) (K : ℝ≥0) (o : Vertex (2*M)) :
    directionalNoArmExitMass hL K o r ≤
      currentPartition (graph (2*M)) Finset.univ (fun _ => K) 0 * ENNReal.ofReal (torusWindowBoundarySum hL K o r) := by
  let G := graph (2*M)
  let Z := currentPartition G Finset.univ (fun _ => K) 0
  let F := foldedWindowBonds o r
  let D := supBall o (r-1)
  let W (n : CurrentOn G Finset.univ 0) (i : FoldDirection) (j : OrientedTorusBond M) :=
    directionalClippedExitWeight G (K : ℝ) D (directionalNoArmWindow hL o r n.val i) o j
  let H (i : FoldDirection) (j : OrientedTorusBond M) :=
    (K : ℝ) * (windowFold hL o r i).boundaryProduct K o j.2.1 j.2.2
  have nonneg (n : CurrentOn G Finset.univ 0) (i : FoldDirection) (j : OrientedTorusBond M) : 0 ≤ W n i j := by
    unfold W directionalClippedExitWeight
    split
    · apply mul_nonneg K.property
      apply sourceCorrelationOn_nonneg
      intro e
      simpa only [maskedTanh,Finset.mem_univ,ite_true] using maskedTanh_nonneg Finset.univ (fun _ => K) e
    · exact le_rfl
  have reduce (n : CurrentOn G Finset.univ 0) (i : FoldDirection) : ∑ j, W n i j = ∑ j ∈ F, W n i j := by
    symm
    apply Finset.sum_subset (Finset.subset_univ F)
    intro j _ hj
    unfold W directionalClippedExitWeight
    apply ite_eq_right
    intro h
    exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.2.1,h.2.2.2.2⟩)
  have separate (n : CurrentOn G Finset.univ 0) :
      ENNReal.ofReal (∑ i, ∑ j, W n i j) = ∑ i, ∑ j ∈ F, ENNReal.ofReal (W n i j) := by
    simp_rw [reduce n,ENNReal.ofReal_sum_of_nonneg
      (fun i _ => Finset.sum_nonneg fun j _ => nonneg n i j),
      ENNReal.ofReal_sum_of_nonneg (fun j _ => nonneg n _ j)]
  have productNonneg (i : FoldDirection) (j : OrientedTorusBond M) (hj : j ∈ F) : 0 ≤ H i j := by
    have side := windowFold_sides hL size hr o i j hj
    exact mul_nonneg K.property ((windowFold hL o r i).boundaryProduct_nonneg K side.1 side.2.1)
  change (∑' n, currentWeight (fun _ => K) n.val * ENNReal.ofReal (∑ i, ∑ j, W n i j)) ≤
    Z * ENNReal.ofReal (∑ i, ∑ j ∈ F, H i j)
  simp_rw [separate,Finset.mul_sum]
  rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable),
    ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun j hj => productNonneg i j hj),
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable),
    ENNReal.ofReal_sum_of_nonneg (fun j hj => productNonneg i j hj),Finset.mul_sum]
  exact Finset.sum_le_sum (fun j hj => windowExitTerm_le hL size hr K o i j hj)

/-- The finite-periodic correlation-product lower bound under the
original free-cube no-small-cut premise. -/
theorem native_torus_boundarySum_lower_of_box_noSmallCut (hL : 5 ≤ 2*M) {r : ℕ} (size : 2*r < M)
    (hr : 0 < r) (K : ℝ≥0) (hK : 0 < (K : ℝ))
    (noCut : ∀ S : Finset (BoxVertex r), center r ∈ S → Disjoint S (boxOuterBoundary r) →
      (1 : ℝ)/10 < linearExitCoefficient (boxGraph r) (K : ℝ) S (center r)) :
    let fit : 2*r+1 ≤ 2*M := by omega
    let o := (boxEmbedding hL fit).vertex (center r)
    (1 : ℝ)/10 * Real.exp (-72*(K : ℝ)) ≤ torusWindowBoundarySum hL K o r := by
  intro fit o
  let Z := currentPartition (graph (2*M)) Finset.univ (fun _ => K) 0
  let a := (1 : ℝ)/10 * Real.exp (-72*(K : ℝ))
  let b := torusWindowBoundarySum hL K o r
  have two := (native_torus_foldedExit_lower_of_box_noSmallCut hL size hr K hK noCut).trans
    (native_torus_directionalNoArmExitMass_le_boundarySum hL size hr K o)
  have Zfinite : Z ≠ ⊤ := currentPartition_ne_top (graph (2*M)) _ _ 0
  have Zpos : 0 < Z.toReal := ENNReal.toReal_pos (currentPartition_zero_ne_zero (graph (2*M)) _ _) Zfinite
  have both := ENNReal.toReal_mono (ENNReal.mul_ne_top Zfinite ENNReal.ofReal_ne_top) two
  change (ENNReal.ofReal a * Z).toReal ≤ (Z * ENNReal.ofReal b).toReal at both
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (show 0 ≤ a by unfold a; positivity)] at both
  have le : a ≤ (ENNReal.ofReal b).toReal := by
    apply (mul_le_mul_iff_right₀ Zpos).mp
    simpa [mul_comm] using both
  have b0 : 0 ≤ b := by
    by_contra! h
    rw [ENNReal.ofReal_of_nonpos h.le,ENNReal.toReal_zero] at le
    exact (not_le_of_gt (show 0 < a by unfold a; positivity)) le
  simpa only [ENNReal.toReal_ofReal b0] using le

end
end PaperA.Ising.Torus
-/
-- P1 END PaperA.IsingTorusFoldedBoundary

-- P1 SOURCE PaperA.NativeCriticalFieldBoxInterpolation block
/-
module

public import PaperA.NativeCriticalFieldRecursion
public import PaperA.IsingFiniteGHS
public import PaperA.IsingXiBoxOffsets
public import PaperA.RelayLatticeSharpnessBoxes

/-! Field interpolation on the four-dimensional plus box in the
critical-lifetime argument. -/

@[expose] public section
namespace PaperA.LowTemperature
noncomputable section

open scoped Classical NNReal
open PaperA.FK PaperA.Cubical PaperA.CompletePauliLift
open PaperA.Ising PaperA.Ising.Xi PaperA.Ising.FreeLatticeBox PaperA.Ising.StaticWinding

private theorem latticeBoxPlusField_eq_small_box (K : ℝ≥0) (r : ℕ) (h : ℝ) :
    latticeBoxPlusField K r h =
      plusBoxField (boxGraph (r+1)) (variableInterior (boxOuterBoundary (r+1)))
        (fun _ => (K : ℝ)) (boxArmCenter r) h := by
  let S := variableInterior (boxOuterBoundary (r+1))
  let R := 4*r+1
  have fit : r+1 ≤ R := by dsimp [R]; omega
  let i := centerEmbedding fit
  have localBox : S = centeredCube (Nat.le_succ r) := by
    ext u
    rw [mem_variableInterior, not_mem_boxOuterBoundary_iff, mem_centeredCube]
    constructor <;> intro hz j <;> have := hz j <;> omega
  have mapSet : S.map i.vertex = latticePlusInterior r := by
    change S.map (centerVertices fit) = _
    rw [localBox, centeredCube_nested]
    ext u
    rw [mem_centeredCube]
    simp only [latticePlusInterior, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> intro hz j <;> have := hz j <;> dsimp [R] at * <;> omega
  have cover (e : BoxBond R) :
      (boxGraph R).src e ∈ S.map i.vertex ∨ (boxGraph R).dst e ∈ S.map i.vertex →
        e ∈ Set.range i.edge :=
    centerEmbedding_covers_interior fit S
      (fun v hv => (not_mem_boxOuterBoundary_iff v).mp ((mem_variableInterior _ v).mp hv)) e
  have relocate := plusBoxField_eq_incident_embedding i S (fun _ => (K : ℝ))
    (fun _ => (K : ℝ)) (fun _ => rfl) cover (boxArmCenter r) h
  have transport (T : Finset (BoxVertex R)) (hT : S.map i.vertex = T) (v : ↥T)
      (hv : v.val = center R) :
      plusBoxField (boxGraph R) T (fun _ => (K : ℝ)) v h =
        plusBoxField (boxGraph (r+1)) S (fun _ => (K : ℝ)) (boxArmCenter r) h := by
    subst T
    have hc : i.vertex (boxArmCenter r).val = center R := centerVertices_center fit
    rw [show v = mapInteriorVerts i.vertex S (boxArmCenter r) from Subtype.ext (hv.trans hc.symm)]
    exact relocate
  exact transport _ mapSet (latticePlusCenter r) rfl

/-- In the inner cube of radius r, magnetization in the plus cube of
radius 2r is bounded by the plus magnetization at the center of the cube
of radius r, at the same coupling and field. -/
theorem latticeBoxPlusField_inner_le (K : ℝ≥0) (r : ℕ) {h : ℝ} (hh : 0 ≤ h)
    (u : ↥(latticePlusInterior (2*r)))
    (hu : ∀ j : Axis, 7*r+1 ≤ (u.val j).val ∧ (u.val j).val ≤ 9*r+1) :
    plusBoxField (boxGraph (4*(2*r)+1)) (latticePlusInterior (2*r)) (fun _ => (K : ℝ)) u h ≤
      latticeBoxPlusField K r h := by
  let S := variableInterior (boxOuterBoundary (r+1))
  let R := 4*(2*r)+1
  let off (j : Axis) := (u.val j).val - (r+1)
  have fit (j : Axis) : off j + 2*(r+1) ≤ 2*R := by
    have := hu j
    dsimp [off,R]
    omega
  let i := offsetEmbedding off fit
  have sub : S.map i.vertex ⊆ latticePlusInterior (2*r) := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hv
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, fun j => ?_⟩
    change 3*(2*r)+1 ≤ (offsetVertices off fit w j).val ∧
      (offsetVertices off fit w j).val ≤ 5*(2*r)+1
    have hwj := (not_mem_boxOuterBoundary_iff w).mp ((mem_variableInterior _ w).mp hw) j
    have huj := hu j
    rw [offsetVertices_val]
    dsimp [off]
    omega
  have cover (e : BoxBond R) :
      (boxGraph R).src e ∈ S.map i.vertex ∨ (boxGraph R).dst e ∈ S.map i.vertex →
        e ∈ Set.range i.edge :=
    offsetEmbedding_covers_interior off fit S
      (fun v hv => (not_mem_boxOuterBoundary_iff v).mp ((mem_variableInterior _ v).mp hv)) e
  let v := mapInteriorVerts i.vertex S (boxArmCenter r)
  have centerEq : v.val = u.val := by
    funext j
    apply Fin.ext
    change (offsetVertices off fit (center (r+1)) j).val = _
    rw [offsetVertices_val]
    change r+1 + ((u.val j).val - (r+1)) = _
    have := hu j
    omega
  have order := plusBoxField_le_of_subset (boxGraph R) (S.map i.vertex)
    (latticePlusInterior (2*r)) sub (fun _ => (K : ℝ)) (fun _ => K.property) v hh
  have eq : (⟨v.val, sub v.property⟩ : ↥(latticePlusInterior (2*r))) = u := Subtype.ext centerEq
  rw [eq, plusBoxField_eq_incident_embedding i S _ _ (fun _ => rfl) cover] at order
  rw [latticeBoxPlusField_eq_small_box]
  exact order

private theorem interiorBox_incident_le {R : ℕ} (T : Finset (BoxVertex R))
    (S : Finset (InteriorBond (boxGraph R) T)) (u : ↥T) :
    (S.filter fun e => (interiorGraph (boxGraph R) T).src e = u).card +
      (S.filter fun e => (interiorGraph (boxGraph R) T).dst e = u).card ≤ 8 := by
  let axis (e : InteriorBond (boxGraph R) T) : Axis := e.val.val.1
  have src : (S.filter fun e => (interiorGraph (boxGraph R) T).src e = u).card ≤
      (Finset.univ : Finset Axis).card := by
    apply Finset.card_le_card_of_injOn axis (fun _ _ => Finset.mem_univ _)
    intro a ha b hb ab
    have as : a.val.val.2 = u.val := congrArg Subtype.val (Finset.mem_filter.mp ha).2
    have bs : b.val.val.2 = u.val := congrArg Subtype.val (Finset.mem_filter.mp hb).2
    exact Subtype.ext (Subtype.ext (Prod.ext ab (as.trans bs.symm)))
  have dst : (S.filter fun e => (interiorGraph (boxGraph R) T).dst e = u).card ≤
      (Finset.univ : Finset Axis).card := by
    apply Finset.card_le_card_of_injOn axis (fun _ _ => Finset.mem_univ _)
    intro a ha b hb ab
    have ad : (boxGraph R).dst a.val = u.val := congrArg Subtype.val (Finset.mem_filter.mp ha).2
    have bd : (boxGraph R).dst b.val = u.val := congrArg Subtype.val (Finset.mem_filter.mp hb).2
    refine Subtype.ext (Subtype.ext (Prod.ext ab ?_))
    funext j
    apply Fin.ext
    have eq := congrArg (fun x : BoxVertex R => (x j).val) (ad.trans bd.symm)
    simp only [boxGraph_dst_val, show a.val.val.1 = b.val.val.1 from ab] at eq
    exact Nat.add_right_cancel eq
  exact (Nat.add_le_add src dst).trans (by norm_num [Axis])

def criticalInnerSite {r : ℕ} (u : ↥(latticePlusInterior (2*r))) : Prop :=
  ∀ j : Axis, 7*r+1 ≤ (u.val j).val ∧ (u.val j).val ≤ 9*r+1

def criticalInnerBonds (r : ℕ) : Finset (InteriorBond (boxGraph (4*(2*r)+1)) (latticePlusInterior (2*r))) :=
  Finset.univ.filter fun e =>
    criticalInnerSite ((interiorGraph _ _).src e) ∧ criticalInnerSite ((interiorGraph _ _).dst e)

def criticalInnerCouplings (K : ℝ≥0) (r : ℕ) (drop : ℝ)
    (e : InteriorBond (boxGraph (4*(2*r)+1)) (latticePlusInterior (2*r))) : ℝ :=
  (K : ℝ) - drop * changedBondSlope (criticalInnerBonds r) e

set_option maxHeartbeats 1500000 in
/-- The first comparison of the dyadic recursion, on the paper's actual
plus box. The exterior field stays fixed while the inner bonds grow from
K minus drop to K and the uniform field decreases from high to low. -/
theorem latticeBoxPlusField_le_criticalInnerModel (K : ℝ≥0) (r : ℕ)
    {drop low high M : ℝ} (drop_pos : 0 < drop) (drop_le : drop ≤ (K : ℝ))
    (low_nonneg : 0 ≤ low) (fields : low ≤ high) (M_nonneg : 0 ≤ M)
    (bound : latticeBoxPlusField K r high ≤ M) (slope : (8 : ℝ) * M ≤ (high-low)/drop) :
    latticeBoxPlusField K (2*r) low ≤
      fieldIsingMagnetization (interiorGraph (boxGraph (4*(2*r)+1)) (latticePlusInterior (2*r)))
        (criticalInnerCouplings K r drop)
        (fun x => exteriorSpinField (boxGraph (4*(2*r)+1)) (latticePlusInterior (2*r))
          (fun _ => (K : ℝ)) 0 x + high) (latticePlusCenter (2*r)) 1 := by
  let J := boxGraph (4*(2*r)+1)
  let T := latticePlusInterior (2*r)
  let G := interiorGraph J T
  let S := criticalInnerBonds r
  let a := (high-low)/drop
  let B (x : ↥T) := exteriorSpinField J T (fun _ => (K : ℝ)) 0 x
  let b (x : ↥T) := B x + high
  let K₀ := criticalInnerCouplings K r drop
  let Kt t := isingAffineCouplings K₀ (changedBondSlope S) t
  let bt (t : ℝ) (x : ↥T) := b x + t * (-a)
  have apos : 0 ≤ a := div_nonneg (sub_nonneg.mpr fields) drop_pos.le
  have endpoint : drop*a = high-low := by
    dsimp only [a]
    field_simp [drop_pos.ne']
  have bond (t : ℝ) (e : InteriorBond J T) :
      Kt t e = (K : ℝ) - (drop-t) * changedBondSlope S e := by
    change (K : ℝ) - drop * changedBondSlope S e + t * changedBondSlope S e = _
    ring
  have hK (t : ℝ) (ht : t ∈ Set.Icc 0 drop) (e : InteriorBond J T) :
      0 ≤ Kt t e ∧ Kt t e ≤ (K : ℝ) := by
    rw [bond]
    by_cases he : e ∈ S
    · rw [changedBondSlope, ite_eq_left he, mul_one]
      exact ⟨by linarith only [drop_le, ht.1], by linarith only [ht.2]⟩
    · rw [changedBondSlope, ite_eq_right he, mul_zero, sub_zero]
      exact ⟨K.property, le_rfl⟩
  have hb (t : ℝ) (ht : t ∈ Set.Icc 0 drop) (x : ↥T) :
      0 ≤ bt t x ∧ bt t x ≤ b x := by
    have ext : 0 ≤ B x := exteriorSpinField_all_plus_nonneg J T _ (fun _ => K.property) x
    have upper := mul_le_mul_of_nonneg_right ht.2 apos
    have lower := mul_nonneg ht.1 apos
    change 0 ≤ B x + high + t * (-a) ∧ B x + high + t * (-a) ≤ B x + high
    rw [mul_neg]
    exact ⟨by linarith only [ext, upper, endpoint, low_nonneg], by linarith only [lower]⟩
  have siteBound (t : ℝ) (ht : t ∈ Set.Icc 0 drop) (x : ↥T) (hx : criticalInnerSite x) :
      fieldIsingAverage G (Kt t) (bt t) (siteSpin x) ≤ M := by
    change fieldIsingMagnetization G (Kt t) (bt t) x 1 ≤ M
    have compare := fieldIsingMagnetization_le_of_weights G
      (K := Kt t) (J := fun _ => (K : ℝ)) (a := bt t) (b := b)
      (fun e => (hK t ht e).1) (fun u => (hb t ht u).1)
      (fun e => (hK t ht e).2) (fun u => (hb t ht u).2) x
    have same : fieldIsingMagnetization G (fun _ => (K : ℝ)) b x 1 =
        plusBoxField J T (fun _ => (K : ℝ)) x high := by
      unfold plusBoxField b B G
      congr!
    rw [same] at compare
    have centerCompare := latticeBoxPlusField_inner_le K r (low_nonneg.trans fields) x hx
    exact compare.trans (centerCompare.trans bound)
  have derivative := fieldIsingMagnetization_antitone_nonnegative_interpolation
    G K₀ b (latticePlusCenter (2*r)) S 8 (M := M) (a := a) (t₀ := 0) (t₁ := drop)
    M_nonneg slope
    (fun x => by
      convert (interiorBox_incident_le T S x) using 1 <;> congr!)
    (fun t ht e => (hK t ht e).1) (fun t ht x => (hb t ht x).1)
    (fun t ht e he =>
      let h := (Finset.mem_filter.mp he).2
      ⟨siteBound t ht _ h.1, siteBound t ht _ h.2⟩)
  have comp := derivative (show 0 ∈ Set.Icc 0 drop from ⟨le_rfl,drop_pos.le⟩)
    (show drop ∈ Set.Icc 0 drop from ⟨drop_pos.le,le_rfl⟩) drop_pos.le
  have bonds₀ : Kt 0 = K₀ := by funext e; simp [Kt, isingAffineCouplings]
  have bonds₁ : Kt drop = fun _ => (K : ℝ) := by funext e; rw [bond]; simp
  have fields₀ : bt 0 = b := by funext x; simp [bt]
  have fields₁ : bt drop = fun x => B x + low := by
    funext x
    change B x + high + drop * (-a) = _
    rw [mul_neg, endpoint]
    ring
  change fieldIsingMagnetization G (Kt drop) (bt drop) (latticePlusCenter (2*r)) 1 ≤
    fieldIsingMagnetization G (Kt 0) (bt 0) (latticePlusCenter (2*r)) 1 at comp
  rw [bonds₀,bonds₁,fields₀,fields₁] at comp
  calc
    _ = fieldIsingMagnetization G (fun _ => (K : ℝ)) (fun x => B x + low)
        (latticePlusCenter (2*r)) 1 := by
      unfold latticeBoxPlusField plusBoxField B G J T
      congr!
    _ ≤ _ := comp
    _ = _ := by unfold G J T K₀ b B; congr!

end
end PaperA.LowTemperature
-/
-- P1 END PaperA.NativeCriticalFieldBoxInterpolation

-- P1 SOURCE PaperA.NativeCriticalProtectionFiniteInputs block
/-
module

public import PaperA.NativeCriticalFieldDyadicStep
public import PaperA.NativeCriticalProtectionFieldClosure

/-! Appendix O.3 from the two quantitative Ising estimates that enter
the native finite-box proof: sharp length and bulk small-field
magnetization. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.CompletePauliLift

noncomputable section
open PaperA.Ising.Xi PaperA.LowTemperature

theorem native_critical_protection_of_sharpCut_and_bulk
    {C hMax : ℝ} (hC : 1 ≤ C) (hMaxPos : 0 < hMax) (hMaxOne : hMax ≤ 1)
    (sharp : NativeNearCriticalSharpCut) (bulk : CriticalBulkSmallFieldUpper C hMax) :
    UniformNativeCriticalProtection := by
  obtain ⟨H₀,hH₀,n₀,step⟩ := criticalDyadicFieldStep_of_nativeSharpCut sharp hC
  exact native_critical_protection_of_bulk_and_dyadic_step hC hH₀ hMaxPos hMaxOne n₀ bulk
    (fun H hH k hk hr _ => step H hH k hk hr)

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.NativeCriticalProtectionFiniteInputs

-- P1 SOURCE PaperA.NativeCriticalProtectionPaper block
/-
module

public import PaperA.FKWiredInfiniteLaw
public import PaperA.RelayCriticalProtectionAtLatticeBox
public import PaperA.OrderedCriticalPlusExistence
public import PaperA.RelayPaperStrictCold

/-! Appendix O.3, with a single input on the wired FK-Ising cube at
the actual critical parameter. The finite Edwards–Sokal identification
adds one to the radius of the variable-spin box. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.CompletePauliLift

noncomputable section
open scoped Matrix Topology NNReal
open Filter PaperA.Cubical PaperA.FK PaperA.Ising.Xi PaperA.Ising.FreeLatticeBox
open PaperA.ThermalFrame PaperA.ThermalFrameBridge PaperA.ThermalDynamics
open PaperA.NativePauli PaperA.NativeCheckAlgebra PaperA.NativeDavies PaperA.DiamondNorm

/-- The upper estimate of van Engelenburg, Garban, Panis and
Severo, Theorem 1.4, stated for the native wired cube law. -/
def CriticalWiredOneArmUpper : Prop :=
  ∃ A > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    wiredCubeConnection n wiredInfiniteCriticalProbability ≤
      A * Real.sqrt (Real.log (n : ℝ)^5) / (n : ℝ)

private theorem criticalWiredRadius_shift {r : ℕ} (hr : 2 ≤ r) :
    Real.sqrt (Real.log ((r+1 : ℕ) : ℝ)^5) / ((r+1 : ℕ) : ℝ) ≤
      8 * Real.sqrt (Real.log (r : ℝ)^5) / (r : ℝ) := by
  let x : ℝ := r
  have hx : 2 ≤ x := by
    change (2 : ℝ) ≤ (r : ℝ)
    exact_mod_cast hr
  have xPos : 0 < x := by linarith
  have logPos : 0 < Real.log x := Real.log_pos (by linarith)
  have size : x+1 ≤ x^2 := by nlinarith only [mul_nonneg (show 0 ≤ x-2 by linarith) xPos.le, hx]
  have logSize : Real.log (x+1) ≤ 2*Real.log x := by
    have le := Real.log_le_log (show 0 < x+1 by linarith) size
    rw [Real.log_pow] at le
    norm_num at le
    exact le
  have root : Real.sqrt (Real.log (x+1)^5) ≤ 8*Real.sqrt (Real.log x^5) := by
    have logNonneg : 0 ≤ Real.log (x+1) := Real.log_nonneg (by linarith)
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (pow_nonneg logNonneg _), mul_pow, Real.sq_sqrt (pow_nonneg logPos.le _)]
    refine (pow_le_pow_left₀ logNonneg logSize 5).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg logPos.le _)
  push_cast
  change Real.sqrt (Real.log (x+1)^5)/(x+1) ≤ 8*Real.sqrt (Real.log x^5)/x
  exact (div_le_div_of_nonneg_right root (by linarith : 0 ≤ x+1)).trans
    (div_le_div_of_nonneg_left (by positivity) xPos (by linarith))

theorem criticalLatticePlus_of_wired_one_arm (arm : CriticalWiredOneArmUpper) :
    ∃ A > (0 : ℝ), ∀ᶠ r : ℕ in atTop,
      latticeBoxPlus ⟨plusCriticalCoupling,plusCriticalCoupling_pos.le⟩ r ≤
        A * Real.sqrt (Real.log (r : ℝ)^5) / (r : ℝ) := by
  obtain ⟨A,hA,h⟩ := arm
  obtain ⟨n₀,ready⟩ := eventually_atTop.mp h
  refine ⟨8*A,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (max 2 n₀)] with r hr
  have input := ready (r+1) (by omega)
  rw [wiredInfiniteCriticalProbability_eq_wiredCubeCriticalProbability,
    wiredCubeCriticalProbability_eq_isingBondIntens positivePlusCouplings_nonempty] at input
  have identify := wiredCubeConnection_eq_latticeBoxPlus
    (⟨plusCriticalCoupling,plusCriticalCoupling_pos.le⟩ : ℝ≥0) r
  refine identify.symm.le.trans (input.trans ?_)
  have shift := mul_le_mul_of_nonneg_left (criticalWiredRadius_shift (by omega : 2 ≤ r)) hA.le
  refine (by simpa only [← mul_div_assoc] using shift :
    A * Real.sqrt (Real.log ((r+1 : ℕ) : ℝ)^5) / ((r+1 : ℕ) : ℝ) ≤
      A*(8*Real.sqrt (Real.log (r : ℝ)^5))/(r : ℝ)).trans_eq ?_
  ring

/-- The physical and prescribed decoded inequalities in Appendix O.3,
with the same constant and size threshold over all cold penalties. -/
def UniformNativeCriticalProtection : Prop :=
    ∃ C > (0 : ℝ), ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ hL : 5 ≤ L,
      ∀ w ≥ plusCriticalPenalty,
      ∀ (rates : SingleFaceKMSRates (L := L)) (HLS : NativeOperator L),
        HLS ∈ nativeStabilizerAlgebra hL → HLSᴴ = HLS →
      ∀ (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
        (hV : Vᴴ * V = 1) (hCode : nativeSyndromeProjector hL zeroSyndrome * V = V),
      ∀ t ≥ 0,
        let R := canonicalR1BFullData hL
        let W := (fun _ : Edge (Fin L) => w)
        let E := encodedEvolution hL W W rates.rate HLS R V t
        let cap := min 2 (C*rates.gamma0*t*(L : ℝ)^2*(Real.log L)^5)
        diamondNorm (E - thermalEncoder hL R W W V) ≤ cap ∧
          diamondNorm ((nativePrescribedRecovery hL R V hV hCode).val.comp E - LinearMap.id) ≤ cap

theorem native_critical_protection_of_eventual_lattice_plus
    (plus : ∃ A > (0 : ℝ), ∀ᶠ r : ℕ in atTop,
      latticeBoxPlus ⟨plusCriticalCoupling,plusCriticalCoupling_pos.le⟩ r ≤
        A * Real.sqrt (Real.log (r : ℝ)^5) / (r : ℝ)) : UniformNativeCriticalProtection := by
  unfold UniformNativeCriticalProtection
  obtain ⟨A,hA,plus⟩ := plus
  obtain ⟨r₀,ready⟩ := eventually_atTop.mp plus
  refine ⟨12288*(96*A)^2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (max 96 (48*r₀))] with L large
  intro nz hL w hw rates HLS hAlg hSelf V hV hCode t ht
  exact native_critical_protection_of_lattice_plus_estimate hL large
    (Kc := ⟨plusCriticalCoupling,plusCriticalCoupling_pos.le⟩)
    plusCriticalCoupling_pos (by change plusCriticalPenalty ≤ w; exact hw)
    rates HLS hAlg hSelf V hV hCode A hA.le ready t ht

/-- Appendix O.3 with the cited wired critical one-arm upper bound as
its sole analytic input. -/
theorem native_critical_protection_of_wired_one_arm (arm : CriticalWiredOneArmUpper) :
    UniformNativeCriticalProtection :=
  native_critical_protection_of_eventual_lattice_plus (criticalLatticePlus_of_wired_one_arm arm)

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.NativeCriticalProtectionPaper

-- P1 SOURCE PaperA.NativeCriticalSharpCut block
/-
module

public import PaperA.RelayLatticeSharpnessBoxes
public import PaperA.OrderedCriticalPlusExistence
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! The quantitative finite-set input needed by the critical field
interpolation, evaluated at its native dyadic coupling deficit. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.Xi

noncomputable section
open scoped Classical Topology BigOperators
open Filter PaperA.FK PaperA.Ising PaperA.Ising.FreeLatticeBox

/-- A small exit coefficient of an actual set with all its incident
bonds present in the free cube. The coefficient uses tanh(K). -/
def HasNativeSmallExitCut (K : ℝ) (r : ℕ) : Prop :=
  ∃ S : Finset (BoxVertex r), center r ∈ S ∧ Disjoint S (boxOuterBoundary r) ∧
    finiteExitCoefficient (boxGraph r) (Real.tanh K) S (center r) ≤ (1 : ℝ)/10

private theorem tanh_le_coupling {K : ℝ} (hK : 0 ≤ K) : Real.tanh K ≤ K := by
  let f (z : ℝ) := z*Real.cosh z-Real.sinh z
  have derivative (z : ℝ) : HasDerivAt f (z*Real.sinh z) z := by
    have d := ((hasDerivAt_id z).mul (Real.hasDerivAt_cosh z)).sub (Real.hasDerivAt_sinh z)
    change HasDerivAt f ((1 : ℝ)*Real.cosh z + z*Real.sinh z - Real.cosh z) z at d
    rwa [show (1 : ℝ)*Real.cosh z + z*Real.sinh z - Real.cosh z = z*Real.sinh z by ring] at d
  have inc : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun z _ => (derivative z).continuousAt.continuousWithinAt)
      (fun z _ => (derivative z).differentiableAt.differentiableWithinAt)
    intro z hz
    have hz' : 0 ≤ z := show z ∈ Set.Ici 0 from interior_subset hz
    rw [(derivative z).deriv]
    exact mul_nonneg hz' (Real.sinh_nonneg_iff.mpr hz')
  have lower := inc (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hK hK
  rw [Real.tanh_eq_sinh_div_cosh]
  apply (div_le_iff₀ (Real.cosh_pos _)).mpr
  apply sub_nonneg.mp
  simpa only [f,zero_mul,Real.sinh_zero,sub_zero] using lower

/-- The linear crossing prefactor in the near-critical spatial result.
The correlations still use the Ising activity tanh(K). -/
def linearExitCoefficient {V E : Type*} [Fintype V] [Fintype E]
    (G : Graph V E) (K : ℝ) (S : Finset V) (u : V) : ℝ :=
  ∑ j : E × V × V, if Crosses G S j.1 j.2.1 j.2.2 then
    K * sourceCorrelationOn G (fun _ => Real.tanh K) (internalEdges G S) u j.2.1 else 0

theorem finiteExitCoefficient_le_linear_exit {V E : Type*} [Fintype V] [Fintype E]
    (G : Graph V E) {K : ℝ} (hK : 0 ≤ K) (S : Finset V) (u : V) :
    finiteExitCoefficient G (Real.tanh K) S u ≤ linearExitCoefficient G K S u := by
  unfold finiteExitCoefficient linearExitCoefficient exitWeight
  apply Finset.sum_le_sum
  intro j _
  split_ifs with h
  · have nonneg : 0 ≤ Real.tanh K := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_nonneg (Real.sinh_nonneg_iff.mpr hK) (Real.cosh_pos _).le
    exact mul_le_mul_of_nonneg_right (tanh_le_coupling hK)
      (sourceCorrelationOn_nonneg G (fun _ => Real.tanh K) (fun _ => nonneg) _ _ _)
  · rfl

/-- The near-critical sharp-length input in four dimensions, restricted
to couplings near the critical point. -/
def NativeNearCriticalSharpCut : Prop :=
  ∃ A > (0 : ℝ), ∃ K₀ ∈ Set.Ioo 0 plusCriticalCoupling,
    ∀ K ∈ Set.Ioo K₀ plusCriticalCoupling, ∀ r : ℕ,
      2 ≤ r → A/Real.sqrt (plusCriticalCoupling-K)*|Real.log (plusCriticalCoupling-K)| ≤ (r : ℝ) →
      HasNativeSmallExitCut K r

/-- Coupling in the smaller box entered by the field interpolation. -/
def criticalDyadicCutCoupling (B : ℝ) (r : ℕ) : ℝ :=
  plusCriticalCoupling - (B*Real.log (2*(r : ℝ))/(2*(r : ℝ)))^2

private theorem eventually_cutDeficit_small (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, (B*Real.log (2*(r : ℝ))/(2*(r : ℝ)))^2 < ε := by
  have scale : Tendsto (fun r : ℕ => 2*(r : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have decrease : Tendsto (fun x : ℝ => Real.log x/x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
  have q := ((decrease.comp scale).const_mul B).pow 2
  have decay : Tendsto (fun r : ℕ => (B*Real.log (2*(r : ℝ))/(2*(r : ℝ)))^2) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),Function.comp_apply,mul_div_assoc] using q
  exact decay.eventually (Iio_mem_nhds hε)

/-- The quantitative length estimate gives the small exit coefficient
in the inner half of the box at all sufficiently large dyadic scales,
with the same constant B in the field interpolation deficit. -/
theorem criticalDyadicCutCoupling_hasSmallExitCut_of_sharpCut (sharp : NativeNearCriticalSharpCut) :
    ∃ B₀ ≥ (1 : ℝ), ∀ B ≥ B₀, ∀ᶠ r : ℕ in atTop,
      plusCriticalCoupling/2 ≤ criticalDyadicCutCoupling B r ∧
      criticalDyadicCutCoupling B r < plusCriticalCoupling ∧
      HasNativeSmallExitCut (criticalDyadicCutCoupling B r) r := by
  obtain ⟨A,hA,K₀,hK₀,cut⟩ := sharp
  refine ⟨max 1 (4*A),le_max_left _ _,?_⟩
  intro B hB
  have Bone : 1 ≤ B := (le_max_left _ _).trans hB
  have enough : 4*A ≤ B := (le_max_right _ _).trans hB
  have Bpos : 0 < B := by linarith
  let δ₀ := min 1 (min (plusCriticalCoupling/2) (plusCriticalCoupling-K₀))
  have δ₀pos : 0 < δ₀ := lt_min (by norm_num)
    (lt_min (by positivity [plusCriticalCoupling_pos]) (sub_pos.mpr hK₀.2))
  have logReady : ∀ᶠ r : ℕ in atTop, Real.exp 1 ≤ (r : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop 2, logReady, eventually_cutDeficit_small B δ₀pos]
    with r atLeastTwo large small
  let x := 2*(r : ℝ)
  let q := B*Real.log x/x
  let J := criticalDyadicCutCoupling B r
  have rPos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have xpos : 0 < x := by dsimp [x]; positivity
  have lowerX : Real.exp 1 ≤ x := large.trans (by dsimp [x]; linarith)
  have logOne : 1 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) lowerX
  have logPos : 0 < Real.log x := by linarith
  have qPos : 0 < q := by dsimp only [q]; positivity
  have drop : plusCriticalCoupling - J = q^2 := by dsimp [J,criticalDyadicCutCoupling,q,x]; ring
  have dropSmall : q^2 < δ₀ := small
  have Khalf : plusCriticalCoupling/2 ≤ J := by
    have d := dropSmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    linarith only [drop,d]
  have Kstrict : J < plusCriticalCoupling := by linarith only [drop,sq_pos_of_pos qPos]
  have Klower : K₀ < J := by
    have d := dropSmall.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    linarith only [drop,d]
  refine ⟨Khalf,Kstrict,cut J ⟨Klower,Kstrict⟩ r atLeastTwo ?_⟩
  have qLower : x⁻¹ ≤ q := by
    rw [← one_div]
    refine div_le_div_of_nonneg_right ?_ xpos.le
    exact (one_mul (1 : ℝ)).symm.le.trans (mul_le_mul Bone logOne (by norm_num) Bpos.le)
  have qSqLe : q^2 ≤ 1 := (dropSmall.trans_le (min_le_left _ _)).le
  have logQ : |Real.log (q^2)| ≤ 2*Real.log x := by
    have logs := Real.log_le_log (inv_pos.mpr xpos) qLower
    rw [Real.log_inv] at logs
    rw [abs_of_nonpos (Real.log_nonpos (sq_nonneg q) qSqLe),Real.log_pow]
    norm_num
    linarith only [logs]
  rw [drop,Real.sqrt_sq qPos.le]
  calc
    _ ≤ (A/q)*(2*Real.log x) := mul_le_mul_of_nonneg_left logQ (by positivity)
    _ = (4*A/B)*(r : ℝ) := by
      rw [show q = B*Real.log x/x by rfl]
      have scale : x = 2*(r : ℝ) := rfl
      field_simp [Bpos.ne', logPos.ne', xpos.ne']
      rw [scale]
      ring
    _ ≤ (r : ℝ) := by
      have frac : 4*A/B ≤ 1 := (div_le_one Bpos).mpr enough
      simpa only [one_mul] using mul_le_mul_of_nonneg_right frac rPos.le

end
end PaperA.Ising.Xi
-/
-- P1 END PaperA.NativeCriticalSharpCut

-- P1 SOURCE PaperA.NativeCurrentFirstExitResponse block
/-
module

public import PaperA.NativeCurrentPairClusterCut

/-! In a current pair whose second graph excludes a bond, removing
one unit on that bond from the first current shifts exactly its two
sources and costs at most the coupling of the removed bond. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Relay.Current

noncomputable section
open scoped Classical BigOperators ENNReal NNReal
open PaperA.FK PaperA.Ising

variable {V E : Type*} [Fintype V] [Fintype E]

private def removeCount (n : E → ℕ) (e : E) : E → ℕ := Function.update n e (n e-1)

omit [Fintype E] in
private theorem removeCount_add_single (n : E → ℕ) (e : E) (pos : 0 < n e) :
    removeCount n e + Pi.single e 1 = n := by
  funext f
  by_cases same : f = e
  · subst f
    simp only [removeCount,Pi.add_apply,Function.update_self,Pi.single_eq_same]
    omega
  · simp [removeCount,Function.update_of_ne same,Pi.single_eq_of_ne same]

omit [Fintype V] in
private theorem removeCount_boundary (G : Graph V E) (n : E → ℕ) (e : E) (pos : 0 < n e) :
    multiplicityBoundary G (removeCount n e) =
      multiplicityBoundary G n + twoSource (G.src e) (G.dst e) := by
  have addCounts (l r : E → ℕ) : multiplicityBoundary G (l+r) =
      multiplicityBoundary G l + multiplicityBoundary G r := by
    unfold multiplicityBoundary
    have cast : (fun f => ((l+r) f : Bit)) = (fun f => (l f : Bit)) + (fun f => (r f : Bit)) := by
      funext f
      simp only [Pi.add_apply,Nat.cast_add]
    rw [cast,map_add]
  have source : multiplicityBoundary G (Pi.single e 1) = twoSource (G.src e) (G.dst e) := by
    unfold multiplicityBoundary
    have cast : (fun f => (↑((Pi.single e 1 : E → ℕ) f) : Bit)) = edgeBits ({e} : Finset E) := by
      funext f
      by_cases h : f = e <;> simp [h,edgeBits]
    rw [cast]
    exact boundary_singleton G e
  have h := addCounts (removeCount n e) (Pi.single e 1)
  rw [removeCount_add_single n e pos,source] at h
  rw [h,add_assoc,ZModModule.add_self,add_zero]

private theorem currentWeight_le_removeCount (K : E → ℝ≥0) (n : E → ℕ) (e : E) (pos : 0 < n e) :
    currentWeight K n ≤ (K e : ℝ≥0∞) * currentWeight K (removeCount n e) := by
  let m := removeCount n e
  have mE : m e + 1 = n e := by
    change (Function.update n e (n e-1)) e + 1 = _
    rw [Function.update_self]
    omega
  unfold currentWeight totalWeight
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ e),← Finset.mul_prod_erase _ _ (Finset.mem_univ e),
    ← mul_assoc]
  change ((K e : ℝ≥0∞)^n e / ↑(n e).factorial) * _ ≤
    ((K e : ℝ≥0∞)*((K e : ℝ≥0∞)^m e / ↑(m e).factorial)) * _
  apply mul_le_mul'
  · rw [← mE,pow_succ,mul_comm ((K e : ℝ≥0∞)^m e),div_eq_mul_inv,div_eq_mul_inv,← mul_assoc]
    exact ENNReal.div_le_div le_rfl (by exact_mod_cast Nat.factorial_le (Nat.le_succ (m e)))
  · apply le_of_eq
    apply Finset.prod_congr rfl
    intro f hf
    have different := (Finset.mem_erase.mp hf).1
    simp [removeCount,Function.update_of_ne different]

theorem totalCurrentEventMass_exclusive_positive_le_partition (G : Graph V E) (H : Finset E)
    (K : E → ℝ≥0) (a b : Bits V) (e : E) (outside : e ∉ H) :
    totalCurrentEventMass G Finset.univ H K a b (fun q => 0 < q e) ≤
      (K e : ℝ≥0∞) * (currentPartition G Finset.univ K (a + twoSource (G.src e) (G.dst e)) *
        currentPartition G H K b) := by
  let P := CurrentOn G Finset.univ a × CurrentOn G H b
  let T : Set P := {p | 0 < p.1.val e}
  let Q := CurrentOn G Finset.univ (a + twoSource (G.src e) (G.dst e)) × CurrentOn G H b
  let f (p : P) := currentWeight K p.1.val * currentWeight K p.2.val
  let g (p : Q) := currentWeight K p.1.val * currentWeight K p.2.val
  let transport (p : T) : Q := (⟨removeCount p.val.1.val e,
    fun _ h => (h (Finset.mem_univ _)).elim,
    (removeCount_boundary G p.val.1.val e p.property).trans (congrArg (fun c =>
      c + twoSource (G.src e) (G.dst e)) p.val.1.property.2)⟩,p.val.2)
  have injective : Function.Injective transport := by
    intro p r eq
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      have same := congrArg (fun z : Q => z.1.val + Pi.single e 1) eq
      simpa only [transport,removeCount_add_single _ _ p.property,removeCount_add_single _ _ r.property] using same
    · exact congrArg (fun z : Q => z.2) eq
  have eventEq : totalCurrentEventMass G Finset.univ H K a b (fun q => 0 < q e) =
      ∑' p : T, f p.val := by
    unfold totalCurrentEventMass
    rw [totalMass_eq_pair_tsum,tsum_subtype T f]
    apply tsum_congr
    intro p
    have noBlue := p.2.property.1 e outside
    have total : pairTotal p e = p.1.val e := by
      change p.1.val e+p.2.val e = _
      rw [noBlue,add_zero]
    rw [total]
    by_cases h : p ∈ T
    · rw [Set.indicator_of_mem h f]
      exact ite_eq_left (show 0 < p.1.val e from h)
    · rw [Set.indicator_of_notMem h f]
      exact ite_eq_right (show ¬ 0 < p.1.val e from h)
  rw [eventEq,show currentPartition G Finset.univ K (a + twoSource (G.src e) (G.dst e)) *
    currentPartition G H K b = ∑' p : Q, g p from (tsum_pair_mul _ _).symm]
  calc
    _ ≤ ∑' p : T, (K e : ℝ≥0∞) * g (transport p) := by
      apply tsum_le_tsum
      intro p
      change currentWeight K p.val.1.val * currentWeight K p.val.2.val ≤
        (K e : ℝ≥0∞) * (currentWeight K (removeCount p.val.1.val e) * currentWeight K p.val.2.val)
      rw [← mul_assoc]
      exact mul_le_mul' (currentWeight_le_removeCount K _ e p.property) le_rfl
    _ = (K e : ℝ≥0∞) * ∑' p : T, g (transport p) := ENNReal.tsum_mul_left
    _ ≤ _ := mul_le_mul' le_rfl (tsum_comp_le_tsum_of_injective injective g)

/-- Candidate exits from the restricted set of bonds, with the
endpoint in the reachable component listed first. -/
def currentFirstExitIndex (G : Graph V E) (H : Finset E) : Finset (E × V × V) :=
  Finset.univ.filter fun p => p.1 ∉ H ∧
    ((G.src p.1 = p.2.1 ∧ G.dst p.1 = p.2.2) ∨ (G.src p.1 = p.2.2 ∧ G.dst p.1 = p.2.1))

private theorem find_currentFirstExit (G : Graph V E) (H : Finset E) (q : E → ℕ) {x v : V}
    (full : Reach G (commonPositive q Finset.univ Finset.univ) x v)
    (blocked : ¬ Reach G (commonPositive q Finset.univ H) x v) :
    ∃ p ∈ currentFirstExitIndex G H, 0 < q p.1 ∧ Reach G (commonPositive q Finset.univ H) x p.2.1 := by
  induction full with
  | refl => exact (blocked .refl).elim
  | tail _ step ih =>
    rename_i w v path
    by_cases earlier : Reach G (commonPositive q Finset.univ H) x w
    · obtain ⟨e,he,ends⟩ := step
      have pos := (Finset.mem_filter.mp he).2
      have out : e ∉ H := fun h =>
        blocked (earlier.tail ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_univ _,h⟩,pos⟩,ends⟩)
      exact ⟨(e,w,v),Finset.mem_filter.mpr ⟨Finset.mem_univ _,out,ends⟩,pos,earlier⟩
    · exact ih earlier

theorem disconnected_currentMass_le_firstExit (G : Graph V E) (H : Finset E)
    (K : E → ℝ≥0) (v x : V) :
    totalCurrentEventMass G Finset.univ H K (twoSource v x) 0
      (fun q => ¬ Reach G (commonPositive q Finset.univ H) x v) ≤
      ∑ p ∈ currentFirstExitIndex G H,
        (K p.1 : ℝ≥0∞) *
          (currentPartition G Finset.univ K (twoSource v p.2.2) * currentPartition G H K (twoSource x p.2.1)) := by
  let candidates := currentFirstExitIndex G H
  let event (p : E × V × V) (q : E → ℕ) :=
    0 < q p.1 ∧ Reach G (commonPositive q Finset.univ H) x p.2.1
  have covering : totalCurrentEventMass G Finset.univ H K (twoSource v x) 0
      (fun q => ¬ Reach G (commonPositive q Finset.univ H) x v) ≤
      ∑ p ∈ candidates, totalCurrentEventMass G Finset.univ H K (twoSource v x) 0 (event p) := by
    unfold totalCurrentEventMass
    simp only [totalMass_eq_pair_tsum]
    let P := CurrentOn G Finset.univ (twoSource v x) × CurrentOn G H 0
    have interchange (I : Finset (E × V × V)) (F : (E × V × V) → P → ℝ≥0∞) :
        (∑ j ∈ I, ∑' p : P, F j p) = ∑' p : P, ∑ j ∈ I, F j p := by
      induction I using Finset.induction_on with
      | empty => simp
      | insert j I fresh ih => simp only [Finset.sum_insert fresh,tsum_add,ih]
    rw [interchange]
    apply tsum_le_tsum
    intro p
    by_cases h : Reach G (commonPositive (pairTotal p) Finset.univ H) x v
    · simp [h]
    · have redPath : Reach G (parity p.1.val) x v := by
        have boundary := (boundary_parity G p.1.val).trans p.1.property.2
        exact reach_of_boundary (boundary.trans (show twoSource v x = twoSource x v from add_comm _ _))
      have full : Reach G (commonPositive (pairTotal p) Finset.univ Finset.univ) x v := by
        apply reach_mono G _ redPath
        intro e he
        have odd := mem_parity.mp he
        refine Finset.mem_filter.mpr ⟨by simp,?_⟩
        change 0 < p.1.val e + p.2.val e
        omega
      obtain ⟨j,hj,hpos,hpath⟩ := find_currentFirstExit G H (pairTotal p) full h
      have term := Finset.single_le_sum (f := fun j =>
        @ite ℝ≥0∞ (event j (pairTotal p)) (Classical.propDecidable _) (currentWeight K p.1.val * currentWeight K p.2.val) 0)
        (fun _ _ => bot_le) hj
      simpa only [h,not_false_eq_true,ite_true,show event j (pairTotal p) from ⟨hpos,hpath⟩] using term
  refine covering.trans (Finset.sum_le_sum (fun p hp => ?_))
  have bounds := (Finset.mem_filter.mp hp).2
  have shifted : twoSource v x + twoSource x p.2.1 = twoSource v p.2.1 := by
    unfold twoSource
    rw [add_assoc,← add_assoc (Pi.single x 1),ZModModule.add_self,zero_add]
  have bond : twoSource (G.src p.1) (G.dst p.1) = twoSource p.2.1 p.2.2 := by
    rcases bounds.2 with forward | backward
    · rw [forward.1,forward.2]
    · rw [backward.1,backward.2,twoSource,twoSource,add_comm]
  have exitShift : twoSource v p.2.1 + twoSource p.2.1 p.2.2 = twoSource v p.2.2 := by
    unfold twoSource
    rw [add_assoc,← add_assoc (Pi.single p.2.1 1),ZModModule.add_self,zero_add]
  change totalCurrentEventMass G Finset.univ H K (twoSource v x) 0
    (fun q => 0 < q p.1 ∧ Reach G (commonPositive q Finset.univ H) x p.2.1) ≤ _
  rw [totalCurrentEventMass_insert_pair G H K _ x p.2.1 (fun q => 0 < q p.1),shifted]
  simpa only [bond,exitShift] using
    totalCurrentEventMass_exclusive_positive_le_partition G H K (twoSource v p.2.1) (twoSource x p.2.1) p.1 bounds.1

/-- A comparison of the full two-source partition to the restricted
one, with the difference paid by the first unavailable bond. -/
theorem currentPartition_twoSource_le_restricted_add_firstExit (G : Graph V E) (H : Finset E)
    (K : E → ℝ≥0) (v x : V) :
    currentPartition G Finset.univ K (twoSource v x) * currentPartition G H K 0 ≤
      currentPartition G Finset.univ K 0 * currentPartition G H K (twoSource v x) +
      ∑ p ∈ currentFirstExitIndex G H,
        (K p.1 : ℝ≥0∞) *
          (currentPartition G Finset.univ K (twoSource v p.2.2) * currentPartition G H K (twoSource x p.2.1)) := by
  have symm : twoSource x v = twoSource v x := add_comm _ _
  have connected := currentPartition_product_eq_connectedMass G H K 0 x v
  rw [zero_add,symm] at connected
  have parts := totalCurrentEventMass_add_complement G Finset.univ H K (twoSource v x) 0 (fun _ => True)
    (fun q => Reach G (commonPositive q Finset.univ H) x v)
  simp only [true_and,totalCurrentEventMass_true] at parts
  rw [← parts,← connected]
  exact add_le_add_right (disconnected_currentMass_le_firstExit G H K v x) _

/-- In the difference between the full and restricted correlations,
the factor after crossing the first excluded bond is the correlation
in the restricted graph. -/
theorem sourceCorrelationOn_le_restricted_add_firstExit (G : Graph V E) (H : Finset E)
    (K : E → ℝ≥0) (v x : V) :
    let activity := fun e => Real.tanh (K e)
    sourceCorrelationOn G activity Finset.univ v x ≤ sourceCorrelationOn G activity H v x +
      ∑ p ∈ currentFirstExitIndex G H, (K p.1 : ℝ) *
        (sourceCorrelationOn G activity Finset.univ v p.2.2 * sourceCorrelationOn G activity H x p.2.1) := by
  intro activity
  let Z := currentPartition G Finset.univ K 0
  let ZH := currentPartition G H K 0
  let W (p : E × V × V) := (K p.1 : ℝ≥0∞) *
    (currentPartition G Finset.univ K (twoSource v p.2.2) * currentPartition G H K (twoSource x p.2.1))
  have finiteW (p : E × V × V) : W p ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top (currentPartition_ne_top _ _ _ _)
      (currentPartition_ne_top _ _ _ _))
  have finite₁ := ENNReal.mul_ne_top (currentPartition_ne_top G Finset.univ K (twoSource v x))
    (currentPartition_ne_top G H K 0)
  have finite₂ := ENNReal.mul_ne_top (currentPartition_ne_top G Finset.univ K 0)
    (currentPartition_ne_top G H K (twoSource v x))
  have finiteSum : (∑ p ∈ currentFirstExitIndex G H, W p) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr (fun p _ => finiteW p)
  have bound := (ENNReal.toReal_le_toReal finite₁ (ENNReal.add_ne_top.mpr ⟨finite₂,finiteSum⟩)).mpr
    (currentPartition_twoSource_le_restricted_add_firstExit G H K v x)
  rw [ENNReal.toReal_add finite₂ finiteSum, ENNReal.toReal_sum (fun p _ => finiteW p),
    ENNReal.toReal_mul, ENNReal.toReal_mul] at bound
  have zpos : 0 < Z.toReal := ENNReal.toReal_pos (currentPartition_zero_ne_zero G Finset.univ K)
    (currentPartition_ne_top G Finset.univ K 0)
  have zhpos : 0 < ZH.toReal := ENNReal.toReal_pos (currentPartition_zero_ne_zero G H K)
    (currentPartition_ne_top G H K 0)
  have ratio (A : Finset E) (a b : V) :
      (currentPartition G A K (twoSource a b)).toReal / (currentPartition G A K 0).toReal =
        sourceCorrelationOn G activity A a b := by
    have h := congrArg ENNReal.toReal (currentPartition_ratio_eq_restricted_correlation G A K a b)
    have nonneg : 0 ≤ sourceCorrelationOn G activity A a b := by
      rw [sourceCorrelationOn,sourceSumOn_eq_zero_extension,sourceSumOn_eq_zero_extension]
      exact sourceCorrelation_nonneg G (maskedTanh A K) (maskedTanh_nonneg A K) a b
    change (currentPartition G A K (twoSource a b) / currentPartition G A K 0).toReal =
      (ENNReal.ofReal (sourceCorrelationOn G activity A a b)).toReal at h
    rwa [ENNReal.toReal_div,ENNReal.toReal_ofReal nonneg] at h
  have normalized := div_le_div_of_nonneg_right bound (mul_nonneg zpos.le zhpos.le)
  have left : (currentPartition G Finset.univ K (twoSource v x)).toReal * ZH.toReal /
      (Z.toReal * ZH.toReal) = sourceCorrelationOn G activity Finset.univ v x := by
    rw [← ratio]
    dsimp only [Z,ZH] at zpos zhpos ⊢
    field_simp [zpos.ne',zhpos.ne']
  have restricted : Z.toReal * (currentPartition G H K (twoSource v x)).toReal /
      (Z.toReal * ZH.toReal) = sourceCorrelationOn G activity H v x := by
    rw [← ratio]
    dsimp only [Z,ZH] at zpos zhpos ⊢
    field_simp [zpos.ne',zhpos.ne']
  rw [add_div,left,restricted,Finset.sum_div] at normalized
  refine normalized.trans ?_
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro p _
  apply le_of_eq
  change (W p).toReal/(Z.toReal*ZH.toReal) = _
  rw [← ratio,← ratio]
  simp only [W,ENNReal.toReal_mul,ENNReal.coe_toReal]
  dsimp only [Z,ZH] at zpos zhpos ⊢
  field_simp [zpos.ne',zhpos.ne']

end
end PaperA.Relay.Current
-/
-- P1 END PaperA.NativeCurrentFirstExitResponse

-- P1 SOURCE PaperA.NativeCurrentPairClusterCut block
/-
module

public import PaperA.NativeZeroFieldCurrentCovariance

/-! Condition on the component in the sum of two finite-graph currents.
The component depends on the inside counts, and each outside source
assignment contributes its own restricted partition function. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Relay.Current

noncomputable section
open scoped Classical ENNReal NNReal
open PaperA.FK PaperA.Ising

variable {V E : Type*} [Fintype V] [Fintype E]

def totalCurrentRootCluster (G : Graph V E) (q : E → ℕ) (o : V) : Finset V :=
  Finset.univ.filter fun v => Reach G (commonPositive q Finset.univ Finset.univ) o v

theorem mem_totalCurrentRootCluster (G : Graph V E) (q : E → ℕ) (o v : V) :
    v ∈ totalCurrentRootCluster G q o ↔
      Reach G (commonPositive q Finset.univ Finset.univ) o v := by
  simp [totalCurrentRootCluster]

private theorem mem_positiveCounts (q : E → ℕ) (e : E) :
    e ∈ commonPositive q Finset.univ Finset.univ ↔ 0 < q e := by
  simp [commonPositive]

private theorem closed_at_totalCurrentRootCluster (G : Graph V E) (q : E → ℕ) (o : V) :
    let S := totalCurrentRootCluster G q o
    Supported (internalEdges G S ∪ internalEdges G (Finset.univ \ S)) q := by
  intro S e outside
  by_contra active
  have pos := (mem_positiveCounts q e).mpr (Nat.pos_of_ne_zero active)
  have links : G.src e ∈ S ↔ G.dst e ∈ S := by
    rw [mem_totalCurrentRootCluster,mem_totalCurrentRootCluster]
    exact ⟨fun h => h.tail ⟨e,pos,.inl ⟨rfl,rfl⟩⟩,fun h => h.tail ⟨e,pos,.inr ⟨rfl,rfl⟩⟩⟩
  apply outside
  by_cases inside : G.src e ∈ S
  · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,inside,links.mp inside⟩))
  · have other : G.dst e ∉ S := fun h => inside (links.mpr h)
    exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by simp [inside],by simp [other]⟩))

private theorem totalCurrentRootCluster_add_outside (G : Graph V E) (S : Finset V) {o : V}
    (ho : o ∈ S) {n m : E → ℕ} (hn : Supported (internalEdges G S) n)
    (hm : Supported (internalEdges G (Finset.univ \ S)) m) :
    totalCurrentRootCluster G (n+m) o = totalCurrentRootCluster G n o := by
  ext v
  simp only [mem_totalCurrentRootCluster]
  refine ⟨?_,reach_mono G ?_⟩
  · intro reaches
    have inside (v : V) (path : Reach G (commonPositive (n+m) Finset.univ Finset.univ) o v) :
        v ∈ S ∧ Reach G (commonPositive n Finset.univ Finset.univ) o v := by
      induction path with
      | refl => exact ⟨ho,.refl⟩
      | tail _ step ih =>
        obtain ⟨e,he,ends⟩ := step
        have hasEnd : G.src e ∈ S ∨ G.dst e ∈ S := by
          rcases ends with left | right
          · exact .inl (by rw [left.1]; exact ih.1)
          · exact .inr (by rw [right.2]; exact ih.1)
        have mzero : m e = 0 := by
          apply hm e
          intro out
          obtain ⟨left,right⟩ := (Finset.mem_filter.mp out).2
          exact hasEnd.elim (fun h => (Finset.mem_sdiff.mp left).2 h)
            (fun h => (Finset.mem_sdiff.mp right).2 h)
        have npos : 0 < n e := by
          simpa only [Pi.add_apply,mzero,add_zero] using (mem_positiveCounts (n+m) e).mp he
        have endsIn := (Finset.mem_filter.mp (show e ∈ internalEdges G S from
          by_contra fun out => npos.ne' (hn e out))).2
        refine ⟨?_,ih.2.tail ⟨e,(mem_positiveCounts n e).mpr npos,ends⟩⟩
        rcases ends with left | right
        · rw [← left.2]; exact endsIn.2
        · rw [← right.1]; exact endsIn.1
    exact (inside v reaches).2
  · intro e he
    exact (mem_positiveCounts (n+m) e).mpr (Nat.lt_of_lt_of_le ((mem_positiveCounts n e).mp he) (Nat.le_add_right _ _))

private theorem totalRootMass_restrict_cut (G : Graph V E) (S : Finset V) (K : E → ℝ≥0)
    (a b : Bits V) (o : V) (A : (E → ℕ) → Prop) :
    let D := internalEdges G S ∪ internalEdges G (Finset.univ \ S)
    totalCurrentEventMass G Finset.univ Finset.univ K a b (fun q => totalCurrentRootCluster G q o = S ∧ A q) =
      totalCurrentEventMass G D D K a b (fun q => totalCurrentRootCluster G q o = S ∧ A q) := by
  intro D
  let P := CurrentOn G Finset.univ a × CurrentOn G Finset.univ b
  let T : Set P := {p | Supported D p.1.val ∧ Supported D p.2.val}
  let i : (CurrentOn G D a × CurrentOn G D b) ≃ T :=
    { toFun := fun p => ⟨(⟨p.1.val,fun e he => (he (Finset.mem_univ e)).elim,p.1.property.2⟩,
        ⟨p.2.val,fun e he => (he (Finset.mem_univ e)).elim,p.2.property.2⟩),p.1.property.1,p.2.property.1⟩
      invFun := fun p => (⟨p.val.1.val,p.property.1,p.val.1.property.2⟩,
        ⟨p.val.2.val,p.property.2,p.val.2.property.2⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let W (p : P) := if totalCurrentRootCluster G (pairTotal p) o = S ∧ A (pairTotal p)
    then currentWeight K p.1.val * currentWeight K p.2.val else 0
  unfold totalCurrentEventMass
  rw [totalMass_eq_pair_tsum,totalMass_eq_pair_tsum]
  trans (∑' p : P, W p)
  · apply tsum_congr
    intro p
    by_cases h : totalCurrentRootCluster G (pairTotal p) o = S ∧ A (pairTotal p) <;> simp [W,h]
  calc
    _ = ∑' p : T, W p.val := by
      rw [tsum_subtype T W]
      apply tsum_congr
      intro p
      by_cases hit : p ∈ T
      · exact (Set.indicator_of_mem hit W).symm
      · rw [Set.indicator_of_notMem hit]
        have absent : totalCurrentRootCluster G (pairTotal p) o ≠ S := by
          intro eq
          have closed := closed_at_totalCurrentRootCluster G (pairTotal p) o
          dsimp only at closed
          rw [eq] at closed
          apply hit
          constructor <;> intro e he <;> have zero := closed e he
          all_goals change p.1.val e + p.2.val e = 0 at zero; omega
        exact ite_eq_right (fun h => absent h.1)
    _ = ∑' p, W (i p).val := (i.tsum_eq (fun p : T => W p.val)).symm
    _ = _ := by
      apply tsum_congr
      intro p
      have total : pairTotal (i p).val = pairTotal p := by
        funext e
        rfl
      dsimp only [W]
      rw [total]
      by_cases h : totalCurrentRootCluster G (pairTotal p) o = S ∧ A (pairTotal p) <;> simp [h,i]

/-- Fixing the root component factors an exterior event into a second,
independent pair of currents on the complementary vertex set. -/
theorem totalCurrentRootCluster_exteriorEvent_factor (G : Graph V E) (S : Finset V) (K : E → ℝ≥0)
    (a b : Bits V) {o : V} (ho : o ∈ S) (A : (E → ℕ) → Prop) :
    let I := internalEdges G S
    let T := Finset.univ \ S
    let J := internalEdges G T
    totalCurrentEventMass G Finset.univ Finset.univ K a b
      (fun q => totalCurrentRootCluster G q o = S ∧ A (restrictCounts J q)) =
      totalCurrentEventMass G I I K (restrictSources S a) (restrictSources S b)
        (fun q => totalCurrentRootCluster G q o = S) *
        totalCurrentEventMass G J J K (restrictSources T a) (restrictSources T b) A := by
  intro I T J
  let IL := CurrentOn G I (restrictSources S a)
  let IR := CurrentOn G I (restrictSources S b)
  let JL := CurrentOn G J (restrictSources T a)
  let JR := CurrentOn G J (restrictSources T b)
  obtain ⟨left,hleft⟩ := exists_currentCutEquiv_merge G S a K
  obtain ⟨right,hright⟩ := exists_currentCutEquiv_merge G S b K
  let i : (CurrentOn G (I ∪ J) a × CurrentOn G (I ∪ J) b) ≃ ((IL × IR) × (JL × JR)) :=
    (Equiv.prodCongr left right).trans
      { toFun := fun p => ((p.1.1,p.2.1),(p.1.2,p.2.2))
        invFun := fun p => ((p.1.1,p.2.1),(p.1.2,p.2.2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [totalRootMass_restrict_cut G S K a b o]
  unfold totalCurrentEventMass
  simp only [totalMass_eq_pair_tsum]
  rw [← tsum_pair_mul]
  let W (p : CurrentOn G (I ∪ J) a × CurrentOn G (I ∪ J) b) :=
    if totalCurrentRootCluster G (pairTotal p) o = S ∧ A (restrictCounts J (pairTotal p))
      then currentWeight K p.1.val * currentWeight K p.2.val else 0
  trans (∑' p, W p)
  · apply tsum_congr
    intro p
    by_cases h : totalCurrentRootCluster G (pairTotal p) o = S ∧
      A (restrictCounts J (pairTotal p)) <;> simp [W,h]
  trans (∑' p, W (i.symm p))
  · exact (i.symm.tsum_eq W).symm
  apply tsum_congr
  intro p
  have mergeL : (i.symm p).1.val = p.1.1.val+p.2.1.val :=
    (hleft (p.1.1,p.2.1)).1
  have mergeR : (i.symm p).2.val = p.1.2.val+p.2.2.val :=
    (hright (p.1.2,p.2.2)).1
  have hq : pairTotal (i.symm p) = pairTotal p.1 + pairTotal p.2 := by
    change (i.symm p).1.val + (i.symm p).2.val = _
    rw [mergeL,mergeR]
    funext e
    simp only [pairTotal,Pi.add_apply]
    abel
  have iSupp : Supported I (pairTotal p.1) := by
    intro e he
    change p.1.1.val e + p.1.2.val e = 0
    rw [p.1.1.property.1 e he,p.1.2.property.1 e he,add_zero]
  have jSupp : Supported J (pairTotal p.2) := by
    intro e he
    change p.2.1.val e + p.2.2.val e = 0
    rw [p.2.1.property.1 e he,p.2.2.property.1 e he,add_zero]
  have wL : currentWeight K (i.symm p).1.val =
      currentWeight K p.1.1.val * currentWeight K p.2.1.val :=
    (hleft (p.1.1,p.2.1)).2
  have wR : currentWeight K (i.symm p).2.val =
      currentWeight K p.1.2.val * currentWeight K p.2.2.val :=
    (hright (p.1.2,p.2.2)).2
  have exterior : restrictCounts J (pairTotal p.1 + pairTotal p.2) = pairTotal p.2 := by
    funext e
    by_cases he : e ∈ J
    · have hnot : e ∉ I := by
        intro h
        have hi := (Finset.mem_filter.mp h).2.1
        have hj := (Finset.mem_filter.mp he).2.1
        exact (Finset.mem_sdiff.mp hj).2 hi
      simp [restrictCounts,he,iSupp e hnot]
    · simp [restrictCounts,he,jSupp e he]
  dsimp only [W]
  rw [hq,totalCurrentRootCluster_add_outside G S ho iSupp jSupp,exterior,wL,wR]
  by_cases h : totalCurrentRootCluster G (pairTotal p.1) o = S <;>
    by_cases hA : A (pairTotal p.2) <;> simp [h,hA] <;> ac_rfl

/-- In the notation of two independent currents, fixing the root
component factors the joint mass into an inside event and two
outside partition functions. -/
theorem totalCurrentRootCluster_mass_factor (G : Graph V E) (S : Finset V) (K : E → ℝ≥0)
    (a b : Bits V) {o : V} (ho : o ∈ S) :
    let I := internalEdges G S
    let T := Finset.univ \ S
    let J := internalEdges G T
    totalCurrentEventMass G Finset.univ Finset.univ K a b (fun q => totalCurrentRootCluster G q o = S) =
      totalCurrentEventMass G I I K (restrictSources S a) (restrictSources S b)
        (fun q => totalCurrentRootCluster G q o = S) *
        (currentPartition G J K (restrictSources T a) * currentPartition G J K (restrictSources T b)) := by
  simpa only [and_true,totalCurrentEventMass_true] using
    totalCurrentRootCluster_exteriorEvent_factor G S K a b ho (fun _ => True)

omit [Fintype V] in
theorem restrictSources_outside_pair (S : Finset V) {u v : V} (hu : u ∉ S) (hv : v ∉ S) :
    restrictSources S (twoSource u v) = 0 := by
  funext w
  by_cases hw : w ∈ S
  · have hwu : w ≠ u := fun h => hu (h ▸ hw)
    have hwv : w ≠ v := fun h => hv (h ▸ hw)
    simp [restrictSources,hw,twoSource,Pi.single,Function.update,hwu,hwv]
  · simp [restrictSources,hw]

omit [Fintype V] in
theorem restrictSources_inside_pair (S : Finset V) {u v : V} (hu : u ∈ S) (hv : v ∈ S) :
    restrictSources S (twoSource u v) = twoSource u v := by
  funext w
  by_cases hw : w ∈ S
  · simp [restrictSources,hw]
  · have hwu : w ≠ u := fun h => hw (h ▸ hu)
    have hwv : w ≠ v := fun h => hw (h ▸ hv)
    simp [restrictSources,hw,twoSource,Pi.single,Function.update,hwu,hwv]

/-- Inserting a source pair wholly outside the prescribed component
multiplies its mass by the correlation on the induced exterior graph. -/
theorem totalCurrentRootCluster_insert_outside (G : Graph V E) (S : Finset V) (K : E → ℝ≥0)
    (a : Bits V) {o u v : V} (ho : o ∈ S) (hu : u ∉ S) (hv : v ∉ S) :
    totalCurrentEventMass G Finset.univ Finset.univ K a (twoSource u v)
      (fun q => totalCurrentRootCluster G q o = S) =
    totalCurrentEventMass G Finset.univ Finset.univ K a 0 (fun q => totalCurrentRootCluster G q o = S) *
      ENNReal.ofReal (sourceCorrelationOn G (fun e => Real.tanh (K e)) (internalEdges G (Finset.univ \ S)) u v) := by
  let T := Finset.univ \ S
  let J := internalEdges G T
  have zero (A : Finset V) : restrictSources A (0 : Bits V) = 0 := by funext w; simp [restrictSources]
  have outside : restrictSources T (twoSource u v) = twoSource u v :=
    restrictSources_inside_pair T (by simp [T,hu]) (by simp [T,hv])
  have swap := totalCurrentRootCluster_mass_factor G S K a (twoSource u v) ho
  have base := totalCurrentRootCluster_mass_factor G S K a 0 ho
  dsimp only at swap base
  rw [swap,base,restrictSources_outside_pair S hu hv,outside,zero,zero,
    ← currentPartition_ratio_eq_restricted_correlation]
  have pos := currentPartition_zero_ne_zero G J K
  have finite := currentPartition_ne_top G J K 0
  let X := totalCurrentEventMass G (internalEdges G S) (internalEdges G S) K (restrictSources S a) 0
    (fun q => totalCurrentRootCluster G q o = S)
  let Y := currentPartition G J K (restrictSources T a)
  let Z := currentPartition G J K 0
  let W := currentPartition G J K (twoSource u v)
  change X*(Y*W) = X*(Y*Z)*(W/Z)
  calc
    _ = (X*Y)*(W/Z*Z) := by rw [ENNReal.div_mul_cancel pos finite]; ac_rfl
    _ = _ := by ac_rfl

/-- Disintegrate a total-current event that reads only the root
component, summing over the finite possible vertex sets. -/
theorem totalCurrentEventMass_sum_over_clusters (G : Graph V E) (K : E → ℝ≥0)
    (a b : Bits V) (o : V) (A : Finset V → Prop) :
    totalCurrentEventMass G Finset.univ Finset.univ K a b
      (fun q => A (totalCurrentRootCluster G q o)) =
    ∑ S : Finset V, if A S then
      totalCurrentEventMass G Finset.univ Finset.univ K a b (fun q => totalCurrentRootCluster G q o = S)
      else 0 := by
  unfold totalCurrentEventMass
  let cluster := totalCurrentRootCluster G
  let w (q : E → ℕ) := totalMass G Finset.univ Finset.univ (fun e => ↑(K e)) a b q
  let F (q : E → ℕ) := if A (cluster q o) then w q else 0
  change (∑' q, F q) = _
  rw [← tsum_fiberwise F (fun q => cluster q o),tsum_fintype]
  apply Finset.sum_congr rfl
  intro S _
  rw [tsum_subtype]
  by_cases eligible : A S
  · rw [ite_eq_left eligible]
    apply tsum_congr
    intro q
    by_cases h : cluster q o = S
    · have hp : q ∈ {q | cluster q o = S} := h
      simp [F,cluster,h,eligible,w]
    · have hp : q ∉ {q | cluster q o = S} := h
      simp [cluster,h]
  · rw [ite_eq_right eligible]
    apply tsum_eq_zero_iff.mpr
    intro q
    by_cases h : cluster q o = S
    · have hp : q ∈ {q | cluster q o = S} := h
      simp [F,cluster,h,eligible]
    · have hp : q ∉ {q | cluster q o = S} := h
      exact Set.indicator_of_notMem hp F

theorem totalCurrent_crossPair_disconnected_eq_sum_outside (G : Graph V E) (K : E → ℝ≥0)
    (a b u v : V) :
    totalCurrentEventMass G Finset.univ Finset.univ K (twoSource a b) (twoSource u v)
      (fun q => ¬ Reach G (commonPositive q Finset.univ Finset.univ) a u) =
    ∑ S : Finset V, if a ∈ S ∧ u ∉ S ∧ v ∉ S then
      totalCurrentEventMass G Finset.univ Finset.univ K (twoSource a b) 0 (fun q => totalCurrentRootCluster G q a = S) *
        ENNReal.ofReal (sourceCorrelationOn G (fun e => Real.tanh (K e)) (internalEdges G (Finset.univ \ S)) u v)
      else 0 := by
  have refineEvent :
      totalCurrentEventMass G Finset.univ Finset.univ K (twoSource a b) (twoSource u v)
        (fun q => ¬ Reach G (commonPositive q Finset.univ Finset.univ) a u) =
      totalCurrentEventMass G Finset.univ Finset.univ K (twoSource a b) (twoSource u v)
        (fun q => a ∈ totalCurrentRootCluster G q a ∧ u ∉ totalCurrentRootCluster G q a ∧
          v ∉ totalCurrentRootCluster G q a) := by
    unfold totalCurrentEventMass
    rw [totalMass_eq_pair_tsum,totalMass_eq_pair_tsum]
    apply tsum_congr
    intro p
    have member : a ∈ totalCurrentRootCluster G (pairTotal p) a :=
      (mem_totalCurrentRootCluster G _ _ _).mpr .refl
    have uv := currentPair_blue_sources_connected G Finset.univ (twoSource a b) u v p
    have vu := (componentOf_eq_iff_reach G _ v u).mp ((componentOf_eq_iff_reach G _ u v).mpr uv).symm
    by_cases linked : Reach G (commonPositive (pairTotal p) Finset.univ Finset.univ) a u
    · simp [member,mem_totalCurrentRootCluster,linked]
    · have other : ¬ Reach G (commonPositive (pairTotal p) Finset.univ Finset.univ) a v :=
        fun h => linked (h.trans vu)
      simp [member,mem_totalCurrentRootCluster,linked,other]
  rw [refineEvent,totalCurrentEventMass_sum_over_clusters G K (twoSource a b) (twoSource u v) a
    (fun S => a ∈ S ∧ u ∉ S ∧ v ∉ S)]
  apply Finset.sum_congr rfl
  intro S _
  by_cases h : a ∈ S ∧ u ∉ S ∧ v ∉ S
  · simp only [h]
    exact totalCurrentRootCluster_insert_outside G S K _ h.1 h.2.1 h.2.2
  · simp only [h,ite_false]

end
end PaperA.Relay.Current
-/
-- P1 END PaperA.NativeCurrentPairClusterCut

-- P1 SOURCE PaperA.NativeCurrentSusceptibilityPairBound block
/-
module

public import PaperA.NativeCurrentFirstExitResponse
public import PaperA.NativeCurrentSusceptibilityFeedback

/-! Compare a product of two two-point functions with its disconnected
two-current part. The correction terms record which vertices lie in
the root component and the cost of the first deleted bond. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Relay.Current

noncomputable section
open scoped Classical BigOperators ENNReal NNReal
open PaperA.FK PaperA.Ising PaperA.Ising.FreeLatticeBox

variable {V E : Type*} [Fintype V] [Fintype E]

private theorem sourceCorrelationOn_nonneg' (G : Graph V E) (H : Finset E) (K : E → ℝ≥0)
    (u v : V) : 0 ≤ sourceCorrelationOn G (fun e => Real.tanh (K e)) H u v := by
  rw [sourceCorrelationOn,sourceSumOn_eq_zero_extension,sourceSumOn_eq_zero_extension]
  exact sourceCorrelation_nonneg G (maskedTanh H K) (maskedTanh_nonneg H K) u v

private theorem exterior_correlation_zero (G : Graph V E) (K : E → ℝ≥0) (S : Finset V) {l x : V}
    (hl : l ∈ S) (hx : x ∉ S) :
    sourceCorrelationOn G (fun e => Real.tanh (K e)) (internalEdges G (Finset.univ \ S)) x l = 0 := by
  let H := internalEdges G (Finset.univ \ S)
  have isolated : ¬ Reach G H l x := by
    intro p
    have same (w : V) (path : Reach G H l w) : w = l := by
      induction path with
      | refl => rfl
      | tail _ step ih =>
        obtain ⟨e,he,ends⟩ := step
        have bounded := (Finset.mem_filter.mp he).2
        rcases ends with forward | backward
        · exact ((Finset.mem_sdiff.mp bounded.1).2 (by rw [forward.1,ih]; exact hl)).elim
        · exact ((Finset.mem_sdiff.mp bounded.2).2 (by rw [backward.2,ih]; exact hl)).elim
    rw [same x p] at hx
    exact hx hl
  unfold sourceCorrelationOn sourceSumOn
  rw [Finset.sum_eq_zero,zero_div]
  intro A _
  split
  · rename_i h
    have hlx : twoSource x l = twoSource l x := add_comm _ _
    exact (isolated (reach_mono G h.1 (reach_of_boundary (h.2.trans hlx)))).elim
  · rfl

private theorem root_mass_eq_zero_of_missing (G : Graph V E) (K : E → ℝ≥0)
    (S : Finset V) (o u : V) (missing : o ∉ S ∨ u ∉ S) :
    totalCurrentEventMass G Finset.univ Finset.univ K (twoSource o u) 0 (fun q => totalCurrentRootCluster G q o = S) = 0 := by
  unfold totalCurrentEventMass
  rw [totalMass_eq_pair_tsum]
  apply tsum_eq_zero_iff.mpr
  intro p
  have insideRoot : o ∈ totalCurrentRootCluster G (pairTotal p) o :=
    (mem_totalCurrentRootCluster G _ _ _).mpr .refl
  have insideOther : u ∈ totalCurrentRootCluster G (pairTotal p) o := by
    have swapped : pairTotal (p.2,p.1) = pairTotal p := funext fun _ => Nat.add_comm _ _
    have conn := currentPair_blue_sources_connected G Finset.univ (0 : Bits V) o u (p.2,p.1)
    rw [swapped] at conn
    exact (mem_totalCurrentRootCluster G _ _ _).mpr conn
  have miss : totalCurrentRootCluster G (pairTotal p) o ≠ S := fun eq =>
    missing.elim (fun h => h (eq ▸ insideRoot)) (fun h => h (eq ▸ insideOther))
  exact ite_eq_right miss

private theorem root_mass_sum_of_member (G : Graph V E) (K : E → ℝ≥0) (o u k : V) :
    (∑ S : Finset V, if k ∈ S then totalCurrentEventMass G Finset.univ Finset.univ K
      (twoSource o u) 0 (fun q => totalCurrentRootCluster G q o = S) else 0) =
    currentPartition G Finset.univ K (twoSource u k) * currentPartition G Finset.univ K (twoSource o k) := by
  have switch := currentPartition_product_eq_connectedMass G Finset.univ K (twoSource u k) o k
  have shifted : twoSource u k + twoSource o k = twoSource o u := by
    unfold twoSource
    calc
      _ = (Pi.single k 1 + Pi.single k 1) + (Pi.single o 1 + Pi.single u 1) := by abel
      _ = _ := by rw [ZModModule.add_self,zero_add]
  rw [shifted] at switch
  have member : (fun q => Reach G (commonPositive q Finset.univ Finset.univ) o k) =
      (fun q => k ∈ totalCurrentRootCluster G q o) :=
    funext fun q => propext (mem_totalCurrentRootCluster G q o k).symm
  rw [member,totalCurrentEventMass_sum_over_clusters G K (twoSource o u) 0 o (fun S => k ∈ S)] at switch
  refine Eq.trans ?_ switch.symm
  apply Finset.sum_congr rfl
  intro S _
  by_cases h : k ∈ S <;> simp only [h,ite_true,ite_false]

def fullCurrentCorrelation (G : Graph V E) (K : E → ℝ≥0) (u v : V) : ℝ≥0∞ :=
  ENNReal.ofReal (sourceCorrelationOn G (fun e => Real.tanh (K e)) Finset.univ u v)

def exteriorCurrentCorrelation (G : Graph V E) (K : E → ℝ≥0) (S : Finset V) (u v : V) : ℝ≥0∞ :=
  ENNReal.ofReal (sourceCorrelationOn G (fun e => Real.tanh (K e)) (internalEdges G (Finset.univ \ S)) u v)

def rootedPairMass (G : Graph V E) (K : E → ℝ≥0) (o u : V) (S : Finset V) : ℝ≥0∞ :=
  totalCurrentEventMass G Finset.univ Finset.univ K (twoSource o u) 0 (fun q => totalCurrentRootCluster G q o = S)

private theorem exteriorCurrentCorrelation_comm (G : Graph V E) (K : E → ℝ≥0) (S : Finset V) (u v : V) :
    exteriorCurrentCorrelation G K S u v = exteriorCurrentCorrelation G K S v u := by
  unfold exteriorCurrentCorrelation sourceCorrelationOn
  rw [show twoSource u v = twoSource v u from add_comm _ _]

private theorem rootedPair_firstExit_bound (G : Graph V E) (K : E → ℝ≥0) (o u v x : V) (S : Finset V) :
    rootedPairMass G K o u S * fullCurrentCorrelation G K v x ≤
      (if o ∈ S ∧ v ∉ S ∧ x ∉ S then
        rootedPairMass G K o u S * exteriorCurrentCorrelation G K S v x else 0) +
      (if v ∈ S then rootedPairMass G K o u S * fullCurrentCorrelation G K v x else 0) +
      (if x ∈ S then rootedPairMass G K o u S * fullCurrentCorrelation G K v x else 0) +
      ∑ p ∈ currentFirstExitIndex G ∅,
        ((K p.1 : ℝ≥0∞) * fullCurrentCorrelation G K v p.2.2) *
          (if o ∈ S ∧ u ∈ S ∧ p.2.2 ∈ S ∧ p.2.1 ∉ S ∧ x ∉ S then
            rootedPairMass G K o u S * exteriorCurrentCorrelation G K S p.2.1 x else 0) := by
  by_cases vS : v ∈ S
  · simp only [vS,not_true_eq_false,false_and,and_false,ite_false,ite_true,zero_add]
    exact le_self_add.trans le_self_add
  by_cases xS : x ∈ S
  · simp only [vS,xS,not_true_eq_false,and_false,ite_false,ite_true,add_zero,zero_add]
    exact le_self_add
  by_cases oS : o ∈ S
  · by_cases uS : u ∈ S
    · let H := internalEdges G (Finset.univ \ S)
      simp only [vS,xS,oS,not_false_eq_true,and_self,ite_true,ite_false,add_zero]
      have noZero (p : E × V × V) :
          0 ≤ (K p.1 : ℝ) *
            (sourceCorrelationOn G (fun e => Real.tanh (K e)) Finset.univ v p.2.2 *
              sourceCorrelationOn G (fun e => Real.tanh (K e)) H x p.2.1) :=
        mul_nonneg (K p.1).property (mul_nonneg (sourceCorrelationOn_nonneg' G Finset.univ K v p.2.2)
          (sourceCorrelationOn_nonneg' G H K x p.2.1))
      have compare := ENNReal.ofReal_le_ofReal (sourceCorrelationOn_le_restricted_add_firstExit G H K v x)
      rw [ENNReal.ofReal_add (sourceCorrelationOn_nonneg' G H K v x)
        (Finset.sum_nonneg fun p _ => noZero p),ENNReal.ofReal_sum_of_nonneg (fun p _ => noZero p)] at compare
      refine (mul_le_mul' le_rfl compare).trans ?_
      rw [mul_add,Finset.mul_sum]
      apply add_le_add_right
      let weighted (p : E × V × V) :=
        ((K p.1 : ℝ≥0∞) * fullCurrentCorrelation G K v p.2.2) *
          (if p.2.2 ∈ S ∧ p.2.1 ∉ S then
            rootedPairMass G K o u S * exteriorCurrentCorrelation G K S p.2.1 x else 0)
      trans (∑ p ∈ currentFirstExitIndex G H, weighted p)
      · apply Finset.sum_le_sum
        intro p hp
        have h := (Finset.mem_filter.mp hp).2
        unfold weighted
        by_cases lS : p.2.1 ∈ S
        · have vanished : sourceCorrelationOn G (fun e => Real.tanh (K e)) H x p.2.1 = 0 :=
            exterior_correlation_zero G K S lS xS
          rw [vanished,mul_zero,mul_zero,ENNReal.ofReal_zero,mul_zero]
          exact bot_le
        · have kS : p.2.2 ∈ S := by
            by_contra outside
            apply h.1
            rcases h.2 with forward | backward
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [forward.1,lS],
                by simp [forward.2,outside]⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [backward.1,outside],
                by simp [backward.2,lS]⟩
          have coefficient :
              ENNReal.ofReal ((K p.1 : ℝ) *
                (sourceCorrelationOn G (fun e => Real.tanh (K e)) Finset.univ v p.2.2 *
                  sourceCorrelationOn G (fun e => Real.tanh (K e)) H x p.2.1)) =
                (K p.1 : ℝ≥0∞) * (fullCurrentCorrelation G K v p.2.2 * exteriorCurrentCorrelation G K S x p.2.1) := by
            unfold fullCurrentCorrelation exteriorCurrentCorrelation
            simp only [H,ENNReal.ofReal_mul (show 0 ≤ (K p.1 : ℝ) from (K p.1).property),
              ENNReal.ofReal_mul (sourceCorrelationOn_nonneg' G Finset.univ K v p.2.2),ENNReal.ofReal_coe_nnreal]
          rw [coefficient,ite_eq_left ⟨kS,lS⟩]
          rw [exteriorCurrentCorrelation_comm G K S p.2.1 x]
          exact le_of_eq (by ac_rfl)
      · trans (∑ p ∈ currentFirstExitIndex G ∅, weighted p)
        · apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro p hp
            have h := (Finset.mem_filter.mp hp).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp,h.2⟩
          · intro _ _ _; exact bot_le
        · apply le_of_eq
          apply Finset.sum_congr rfl
          intro p _
          by_cases h : p.2.2 ∈ S ∧ p.2.1 ∉ S
          · simp [weighted,uS,h.1,h.2]
          · simp [weighted,uS,h]
    · have hzero := root_mass_eq_zero_of_missing G K S o u (Or.inr uS)
      change rootedPairMass G K o u S = 0 at hzero
      rw [hzero,zero_mul]
      exact bot_le
  · have hzero := root_mass_eq_zero_of_missing G K S o u (Or.inl oS)
    change rootedPairMass G K o u S = 0 at hzero
    rw [hzero,zero_mul]
    exact bot_le

def separatedCurrentMass (G : Graph V E) (K : E → ℝ≥0) (o u x v : V) : ℝ≥0∞ :=
  totalCurrentEventMass G Finset.univ Finset.univ K (twoSource o u) (twoSource x v)
    (fun q => x ∉ totalCurrentRootCluster G q o)

private theorem product_eq_sum_rootedMass (G : Graph V E) (K : E → ℝ≥0) (o u v x : V) :
    currentPartition G Finset.univ K (twoSource o u) * currentPartition G Finset.univ K (twoSource v x) =
      ∑ S : Finset V, rootedPairMass G K o u S * fullCurrentCorrelation G K v x := by
  have sum := totalCurrentEventMass_sum_over_clusters G K (twoSource o u) 0 o (fun _ => True)
  simp only [ite_true,totalCurrentEventMass_true] at sum
  rw [← Finset.sum_mul]
  unfold rootedPairMass fullCurrentCorrelation
  rw [← sum,← currentPartition_ratio_eq_restricted_correlation]
  let Z := currentPartition G Finset.univ K 0
  change _ = _*Z*(_/Z)
  calc
    _ = _ * (currentPartition G Finset.univ K (twoSource v x)/Z*Z) := by
      rw [ENNReal.div_mul_cancel (currentPartition_zero_ne_zero G Finset.univ K)
        (currentPartition_ne_top G Finset.univ K 0)]
    _ = _ := by ac_rfl

private theorem separatedCurrentMass_eq_sum_rootedExterior (G : Graph V E) (K : E → ℝ≥0) (o u x v : V) :
    separatedCurrentMass G K o u x v = ∑ S : Finset V, if o ∈ S ∧ v ∉ S ∧ x ∉ S then
      rootedPairMass G K o u S * exteriorCurrentCorrelation G K S v x else 0 := by
  unfold separatedCurrentMass
  simp only [mem_totalCurrentRootCluster,totalCurrent_crossPair_disconnected_eq_sum_outside]
  apply Finset.sum_congr rfl
  intro S _
  change (if o ∈ S ∧ x ∉ S ∧ v ∉ S then
    rootedPairMass G K o u S * exteriorCurrentCorrelation G K S x v else 0) = _
  rw [exteriorCurrentCorrelation_comm G K S x v]
  have equivalent : (o ∈ S ∧ x ∉ S ∧ v ∉ S) ↔ (o ∈ S ∧ v ∉ S ∧ x ∉ S) := by tauto
  by_cases h : o ∈ S ∧ v ∉ S ∧ x ∉ S
  · rw [ite_eq_left (equivalent.mpr h),ite_eq_left h]
  · rw [ite_eq_right (fun k => h (equivalent.mp k)),ite_eq_right h]

private theorem isolated_root_sum (G : Graph V E) (K : E → ℝ≥0) (o u v x k : V) :
    (∑ S : Finset V, if k ∈ S then rootedPairMass G K o u S * fullCurrentCorrelation G K v x else 0) =
      (currentPartition G Finset.univ K (twoSource u k) * currentPartition G Finset.univ K (twoSource o k)) *
        fullCurrentCorrelation G K v x := by
  rw [← root_mass_sum_of_member G K o u k,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro S _
  by_cases h : k ∈ S <;> simp [rootedPairMass,h]

private theorem separatedCurrentMass_reverse_root (G : Graph V E) (K : E → ℝ≥0) (o k l x : V) :
    totalCurrentEventMass G Finset.univ Finset.univ K (twoSource o k) (twoSource l x)
      (fun q => o ∉ totalCurrentRootCluster G q x) = separatedCurrentMass G K o k x l := by
  have event : (fun q => o ∉ totalCurrentRootCluster G q x) = (fun q => x ∉ totalCurrentRootCluster G q o) := by
    funext q
    simp only [mem_totalCurrentRootCluster,← componentOf_eq_iff_reach]
    exact propext (not_congr eq_comm)
  unfold separatedCurrentMass
  rw [event,show twoSource l x = twoSource x l from add_comm _ _]

/-- The source product is bounded by the disconnected part plus
two endpoint losses and a sum of first-exit costs. In the latter sum
the only current mass is again a disconnected pair. -/
theorem currentPartition_product_le_separated_add_losses (G : Graph V E) (K : E → ℝ≥0) (o u v x : V) :
    currentPartition G Finset.univ K (twoSource o u) * currentPartition G Finset.univ K (twoSource v x) ≤
      separatedCurrentMass G K o u x v +
      ((currentPartition G Finset.univ K (twoSource u v) * currentPartition G Finset.univ K (twoSource o v)) *
        fullCurrentCorrelation G K v x) +
      ((currentPartition G Finset.univ K (twoSource u x) * currentPartition G Finset.univ K (twoSource o x)) *
        fullCurrentCorrelation G K v x) +
      ∑ p ∈ currentFirstExitIndex G ∅,
        ((K p.1 : ℝ≥0∞) * fullCurrentCorrelation G K v p.2.2 * fullCurrentCorrelation G K u p.2.2) *
          separatedCurrentMass G K o p.2.2 x p.2.1 := by
  rw [product_eq_sum_rootedMass G K o u v x]
  have sum := Finset.sum_le_sum (s := (Finset.univ : Finset (Finset V)))
    (fun S _ => rootedPair_firstExit_bound G K o u v x S)
  simp only [Finset.sum_add_distrib] at sum
  have grouped (p : E × V × V) :
      (∑ S : Finset V, if o ∈ S ∧ u ∈ S ∧ p.2.2 ∈ S ∧ p.2.1 ∉ S ∧ x ∉ S then
        rootedPairMass G K o u S * exteriorCurrentCorrelation G K S p.2.1 x else 0) ≤
        fullCurrentCorrelation G K u p.2.2 * separatedCurrentMass G K o p.2.2 x p.2.1 := by
    rw [← separatedCurrentMass_reverse_root G K o p.2.2 p.2.1 x]
    exact currentRootCluster_feedback_le_disconnected G K o u p.2.2 p.2.1 x
  rw [← separatedCurrentMass_eq_sum_rootedExterior G K o u x v,
    isolated_root_sum G K o u v x v,isolated_root_sum G K o u v x x,
    Finset.sum_comm (s := Finset.univ) (t := currentFirstExitIndex G ∅)] at sum
  refine sum.trans ?_
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro p _
  rw [← Finset.mul_sum]
  exact (mul_le_mul' le_rfl (grouped p)).trans (le_of_eq (mul_assoc _ _ _).symm)

end
end PaperA.Relay.Current
-/
-- P1 END PaperA.NativeCurrentSusceptibilityPairBound

-- P1 SOURCE PaperA.NativeFourDimensionalAxialInfrared block
/-
module

public import PaperA.NativeFourDimensionalAxialComparison
public import PaperA.NativeFourDimensionalBulkBoundarySum
public import PaperA.NativeFourDimensionalBulkRows
public import Mathlib.NumberTheory.Harmonic.Bounds

/-! The truncated susceptibility bound and the diagonal comparison
give a pointwise axial infrared upper bound. Its weighted axial sum
is at most logarithmic in the window radius. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.Xi

noncomputable section
open scoped Classical BigOperators NNReal
open PaperA.Cubical PaperA.Ising.FreeLatticeBox PaperA.Ising.Torus PaperA.Ising.GaussianReflection

private def evenPositiveSector (r : ℕ) : (Axis → Fin (r+1)) ↪ BoxVertex (2*r) where
  toFun j a := ⟨2*r+2*(j a).val,by have := (j a).isLt; omega⟩
  inj' := by
    intro j k eq
    funext a
    apply Fin.ext
    have h := congrArg (fun v : BoxVertex (2*r) => (v a).val) eq
    change 2*r+2*(j a).val = 2*r+2*(k a).val at h
    omega

private theorem evenPositiveSector_latticePoint (r : ℕ) (j : Axis → Fin (r+1)) (a : Axis) :
    cubeLatticePoint (2*r) (evenPositiveSector r j) a = 2*((j a).val : ℤ) := by
  change ((2*r+2*(j a).val : ℕ) : ℤ) - ((2*r : ℕ) : ℤ) = _
  push_cast
  omega

theorem native_subcritical_axial_count_bound {K : ℝ}
    (hK : K ∈ Set.Ioo (plusCriticalCoupling/2) plusCriticalCoupling) {r : ℕ} (hr : 0 < r) (a : Axis) :
    ((r : ℝ)+1)^4 * freeAxisCorrelation K a (8*r) ≤
      infraredFirstRowConstant criticalRowInfraredAmplitude * ((2*r : ℕ) : ℝ)^2 := by
  have Kpos : 0 < K := by linarith only [hK.1,plusCriticalCoupling_pos]
  let k : ℝ≥0 := ⟨K,Kpos.le⟩
  let J := Axis → Fin (r+1)
  let e := evenPositiveSector r
  have cmp (j : J) : freeAxisCorrelation K a (8*r) ≤ nativeBulkTwoPoint K (e j) := by
    let m := 2*∑ b : Axis, (j b).val
    have total : m ≤ 8*r := by
      have count : (∑ b : Axis, (j b).val) ≤ 4*r := by
        calc
          _ ≤ ∑ _b : Axis, r := Finset.sum_le_sum (fun b _ => by have := (j b).isLt; omega)
          _ = _ := by simp [Axis]
      dsimp [m]
      omega
    have parity : (8*r-m)%2 = 0 := by dsimp [m]; omega
    let z := cubeLatticePoint (2*r) (e j)
    have length : (∑ b : Axis, |z b|) = (m : ℤ) := by
      unfold m
      push_cast
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      change |cubeLatticePoint (2*r) (evenPositiveSector r j) b| = _
      rw [evenPositiveSector_latticePoint,abs_of_nonneg (by positivity)]
    have reflected := freeLimitCorrelation_latticeLength_axis_le k a z
    rw [length] at reflected
    rw [bulkTwoPoint_eq_freeLimit Kpos]
    exact (freeAxisCorrelation_le_of_even_difference k a total parity).trans reflected
  have mass : (∑ _j : J, freeAxisCorrelation K a (8*r)) ≤ ∑ v : BoxVertex (2*r), nativeBulkTwoPoint K v := by
    calc
      _ ≤ ∑ j : J, nativeBulkTwoPoint K (e j) := Finset.sum_le_sum (fun j _ => cmp j)
      _ = ∑ v ∈ Finset.univ.map e, nativeBulkTwoPoint K v := (Finset.sum_map ..).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun v _ _ => by
        rw [bulkTwoPoint_eq_freeLimit Kpos]
        exact freeLimitPair_nonneg (native_xi_positive_tanh Kpos).le (Real.tanh_lt_one _).le _ _)
  have card : (Fintype.card J : ℝ) = ((r : ℝ)+1)^4 := by
    dsimp only [J]
    rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_add,Nat.cast_one,show Fintype.card Axis = 4 from rfl]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card] at mass
  exact mass.trans (native_subcritical_bulk_window_rows hK (show 0 < 2*r by omega)).1

private theorem axial_tanh_monotone {x y : ℝ} (h : x ≤ y) : Real.tanh x ≤ Real.tanh y := by
  apply (Real.artanh_le_artanh_iff
    (Set.mem_Ioo.mpr ⟨Real.neg_one_lt_tanh x,Real.tanh_lt_one x⟩)
    (Set.mem_Ioo.mpr ⟨Real.neg_one_lt_tanh y,Real.tanh_lt_one y⟩)).mp
  simpa only [Real.artanh_tanh] using h

theorem native_subcritical_axial_infrared_upper :
    ∃ C > (0 : ℝ), ∀ K ∈ Set.Ioo (plusCriticalCoupling/2) plusCriticalCoupling,
      ∀ (a : Axis) (n : ℕ), freeAxisCorrelation K a n ≤ C/((n : ℝ)+1)^2 := by
  let A := infraredFirstRowConstant criticalRowInfraredAmplitude
  have A0 : 0 ≤ A := by
    unfold A infraredFirstRowConstant
    have := criticalRowInfraredAmplitude_pos
    positivity
  let x₀ := Real.tanh (plusCriticalCoupling/2)
  have x₀Pos : 0 < x₀ := native_xi_positive_tanh (by linarith only [plusCriticalCoupling_pos])
  have x₀One : x₀ ≤ 1 := (Real.tanh_lt_one _).le
  let N := max (64 : ℝ) (256*A)
  have NPos : 0 < N := (by norm_num : (0 : ℝ) < 64).trans_le (le_max_left _ _)
  refine ⟨N/x₀,div_pos NPos x₀Pos,?_⟩
  intro K hK a n
  have Kpos : 0 < K := by linarith only [hK.1,plusCriticalCoupling_pos]
  let k : ℝ≥0 := ⟨K,Kpos.le⟩
  let g := freeAxisCorrelation K a
  have gPos (m : ℕ) : 0 ≤ g m := freeLimitPair_nonneg (native_xi_positive_tanh Kpos).le (Real.tanh_lt_one _).le _ _
  have nPos : 0 < ((n : ℝ)+1)^2 := by positivity
  change g n ≤ (N/x₀)/((n : ℝ)+1)^2
  apply (le_div_iff₀ nPos).mpr
  apply (le_div_iff₀ x₀Pos).mpr
  by_cases small : n < 8
  · have g1 : g n ≤ 1 := freeLimitPair_le_one (native_xi_positive_tanh Kpos).le (Real.tanh_lt_one _).le _ _
    have steps : ((n : ℝ)+1)^2 ≤ 64 := by
      have hn : (n : ℝ)+1 ≤ 8 := by exact_mod_cast (show n+1 ≤ 8 by omega)
      exact (pow_le_pow_left₀ (by positivity) hn 2).trans_eq (by norm_num)
    calc
      _ ≤ 1*((n : ℝ)+1)^2*1 := by gcongr
      _ ≤ N := by
        rw [one_mul,mul_one]
        exact steps.trans (le_max_left (64 : ℝ) (256*A))
  · let r := n/8
    have rPos : 0 < r := by dsimp [r]; omega
    have nr : 8*r ≤ n := by dsimp [r]; omega
    have compare : x₀*g n ≤ g (8*r) := by
      have xle : x₀ ≤ Real.tanh K := axial_tanh_monotone hK.1.le
      exact (mul_le_mul_of_nonneg_right xle (gPos n)).trans (freeAxisCorrelation_scaled_le_of_le k a nr)
    let s := (r : ℝ)+1
    have sPos : 0 < s := by unfold s; positivity
    have row : s^4*g (8*r) ≤ A*(2*(r : ℝ))^2 := by
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using native_subcritical_axial_count_bound hK rPos a
    have row' : g (8*r)*s^2 ≤ 4*A := by
      apply (mul_le_mul_iff_right₀ (sq_pos_of_pos sPos)).mp
      calc
        _ = s^4*g (8*r) := by ring
        _ ≤ A*(2*(r : ℝ))^2 := row
        _ ≤ 4*A*s^2 := by
          have rs : (r : ℝ)^2 ≤ s^2 := pow_le_pow_left₀ (by positivity) (by unfold s; linarith) 2
          nlinarith only [mul_le_mul_of_nonneg_left rs A0]
        _ = _ := by ring
    have size : (n : ℝ)+1 ≤ 8*s := by unfold s; exact_mod_cast (show n+1 ≤ 8*(r+1) by dsimp [r]; omega)
    have sizeSq : ((n : ℝ)+1)^2 ≤ (8*s)^2 := pow_le_pow_left₀ (by positivity) size 2
    calc
      _ = (x₀*g n)*((n : ℝ)+1)^2 := by ring
      _ ≤ g (8*r)*((n : ℝ)+1)^2 := mul_le_mul_of_nonneg_right compare nPos.le
      _ ≤ g (8*r)*(8*s)^2 := mul_le_mul_of_nonneg_left sizeSq (gPos _)
      _ = 64*(g (8*r)*s^2) := by ring
      _ ≤ 64*(4*A) := mul_le_mul_of_nonneg_left row' (by norm_num)
      _ ≤ N := by unfold N; convert le_max_right (64 : ℝ) (256*A) using 1 <;> ring

theorem native_subcritical_axial_weighted_sum_upper :
    ∃ C > (0 : ℝ), ∀ K ∈ Set.Ioo (plusCriticalCoupling/2) plusCriticalCoupling,
      ∀ (a : Axis) (N : ℕ),
        (∑ n ∈ Finset.range N, ((n : ℝ)+1)*freeAxisCorrelation K a n) ≤ C*(1+Real.log (N : ℝ)) := by
  obtain ⟨C,Cpos,corr⟩ := native_subcritical_axial_infrared_upper
  refine ⟨C,Cpos,?_⟩
  intro K hK a N
  calc
    _ ≤ ∑ n ∈ Finset.range N, C*(((n : ℝ)+1)⁻¹) := by
      apply Finset.sum_le_sum
      intro n _
      have p : 0 < (n : ℝ)+1 := by positivity
      calc
        _ ≤ ((n : ℝ)+1)*(C/((n : ℝ)+1)^2) := mul_le_mul_of_nonneg_left (corr K hK a n) p.le
        _ = _ := by field_simp [p.ne']
    _ = C*(harmonic N : ℝ) := by
      rw [← Finset.mul_sum,harmonic]
      push_cast
      rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) Cpos.le

end
end PaperA.Ising.Xi
-/
-- P1 END PaperA.NativeFourDimensionalAxialInfrared

-- P1 SOURCE PaperA.NativeFourDimensionalBulkBoundarySum block
/-
module

public import PaperA.NativeFourDimensionalFoldedBoundaryIndex
public import PaperA.NativeFourDimensionalPeriodicFreeLimit
public import PaperA.IsingXiCanonicalFreeLimit
public import Mathlib.Data.ZMod.Basic

/-! The finite periodic reflected sum has a fixed free-cube index.
Each of its three correlations at a bond is a periodic two-point
function evaluated at a bounded integer displacement. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.Torus

noncomputable section
open scoped Classical BigOperators NNReal Fin.NatCast Topology
open Filter PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising.FreeLatticeBox PaperA.Ising.Xi
open PaperA.Ising.Folded

private def integerResidue (L : ℕ) [NeZero L] (z : ℤ) : Fin L := (ZMod.finEquiv L).symm (z : ZMod L)

private theorem integerResidue_nat (L : ℕ) [NeZero L] (n : ℕ) :
    integerResidue L n = (n : Fin L) := by
  rw [integerResidue,Int.cast_natCast]
  cases L with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ L => rfl

private theorem integerResidue_neg (L : ℕ) [NeZero L] (z : ℤ) :
    integerResidue L (-z) = -integerResidue L z := by simp [integerResidue]

private theorem integerResidue_sub (L : ℕ) [NeZero L] (a b : ℤ) :
    integerResidue L (a-b) = integerResidue L a - integerResidue L b := by simp [integerResidue]

private theorem integerResidue_mul_two (L : ℕ) [NeZero L] (z : ℤ) :
    integerResidue L (2*z) = integerResidue L z + integerResidue L z := by simp [two_mul,integerResidue]

private def residueVertex (L : ℕ) [NeZero L] (z : LatticeVertex) : Vertex L := fun d => integerResidue L (z d)

private theorem residueVertex_sub (L : ℕ) [NeZero L] (u v : LatticeVertex) :
    residueVertex L (u-v) = residueVertex L u - residueVertex L v := by
  funext d
  exact integerResidue_sub L (u d) (v d)

private theorem residueVertex_zero (L : ℕ) [NeZero L] : residueVertex L 0 = 0 := by
  funext d
  simp [residueVertex,integerResidue]

private theorem boxVertexEmbedding_eq_residue {L r : ℕ} [NeZero L] (fit : 2*r+1 ≤ L) (v : BoxVertex r) :
    boxVertexEmbedding fit v = residueVertex L (cubeLatticePoint r v) + boxVertexEmbedding fit (center r) := by
  funext d
  change (v d).castLE fit = integerResidue L ((v d).val-(r : ℤ)) + (⟨r,by omega⟩ : Fin L)
  rw [integerResidue_sub,integerResidue_nat,integerResidue_nat]
  have root : (⟨r,by omega⟩ : Fin L) = (r : Fin L) := by
    apply Fin.ext
    rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
  rw [root,sub_add_cancel]
  apply Fin.ext
  rw [Fin.val_castLE,Fin.val_natCast,Nat.mod_eq_of_lt (by have := (v d).isLt; omega)]

def signedRadius (positive : Bool) (r : ℕ) : ℤ := if positive then r else -(r : ℤ)

def latticeWindowMirror (i : FoldDirection) (r : ℕ) (v : LatticeVertex) : LatticeVertex :=
  Function.update v i.1 (2 * signedRadius i.2 r - v i.1)

private theorem reflected_residue {L : ℕ} [NeZero L] (i : FoldDirection) (r : ℕ)
    (o : Vertex L) (v : LatticeVertex) :
    axisReflection i.1 (sideCoordinate i.2 (o i.1) r) (residueVertex L v + o) =
      residueVertex L (latticeWindowMirror i r v) + o := by
  have sign : signedCoordinate i.2 (r : Fin L) = integerResidue L (signedRadius i.2 r) := by
    cases i.2 <;> simp [signedCoordinate,signedRadius,integerResidue_nat,integerResidue_neg]
  funext d
  by_cases h : d = i.1
  · subst d
    simp only [axisReflection_apply,Function.update_self,latticeWindowMirror,residueVertex,Pi.add_apply,sideCoordinate]
    rw [sign,integerResidue_sub,integerResidue_mul_two]
    abel
  · simp [axisReflection_apply,latticeWindowMirror,residueVertex,h]

private theorem periodic_pair_eq_displacement {L : ℕ} [NeZero L] (hL : 5 ≤ L) {K : ℝ} (hK : 0 ≤ K)
    (o : Vertex L) (u v : LatticeVertex) :
    isingCorrelation (graph L) (fun _ => K) (residueVertex L u+o) (residueVertex L v+o) =
      isingCorrelation (graph L) (fun _ => K) 0 (residueVertex L (v-u)) := by
  rw [isingCorrelation_translation hL hK]
  have shifted := isingCorrelation_translation hL hK (-residueVertex L u) (residueVertex L u) (residueVertex L v)
  rw [add_neg_cancel,← sub_eq_add_neg,← residueVertex_sub] at shifted
  exact shifted.symm

private theorem periodic_residue_congr {L₁ L₂ : ℕ} [NeZero L₁] [NeZero L₂] (h : L₁ = L₂)
    (K : ℝ) (u : LatticeVertex) :
    isingCorrelation (graph L₁) (fun _ => K) 0 (residueVertex L₁ u) =
      isingCorrelation (graph L₂) (fun _ => K) 0 (residueVertex L₂ u) := by
  subst L₂
  rfl

private theorem latticePoint_centerVertices {r R : ℕ} (fit : r ≤ R) (v : BoxVertex r) :
    cubeLatticePoint R (centerVertices fit v) = cubeLatticePoint r v := by
  funext d
  simp only [cubeLatticePoint,centerVertices_val]
  omega

theorem bulkTwoPoint_eq_freeLimit {K : ℝ} (hK : 0 < K) {r : ℕ} (v : BoxVertex r) :
    nativeBulkTwoPoint K v = freeLimitCorrelation (Real.tanh K) (cubeLatticePoint r v) := by
  let x := Real.tanh K
  let R (n : ℕ) := n+r
  let z := cubeLatticePoint r v
  let g (n : ℕ) := isingCorrelation (boxGraph (R n)) (fun _ => K) (center (R n))
    (centerVertices (by dsimp [R]; omega) v)
  have hfree := centeredBulkFree_tendsto hK v R (fun n => by dsimp [R]; omega)
    (fun _ _ h => Nat.add_le_add_right h r) (fun n => Nat.le_add_right n r)
  have bulk : Tendsto (fun n => freeVolumePair x (R n) 0 z) atTop (𝓝 (freeLimitCorrelation x z)) :=
    (freeVolumePair_tendsto (native_xi_positive_tanh hK).le (Real.tanh_lt_one K).le 0 z).comp
      (tendsto_add_atTop_nat r)
  have eq (n : ℕ) : freeVolumePair x (R n) 0 z = g n := by
    let b := centerVertices (show r ≤ R n by dsimp [R]; omega) v
    have eu : InFreeCube (R n) 0 := cubeLatticePoint_center (R n) ▸ cubeLatticePoint_mem (R n) (center (R n))
    have ev : InFreeCube (R n) z := by
      change InFreeCube (R n) (cubeLatticePoint r v)
      rw [← latticePoint_centerVertices (show r ≤ R n by dsimp [R]; omega) v]
      exact cubeLatticePoint_mem (R n) b
    have aEq : vertexOfLatticePoint eu = center (R n) := by
      apply cubeLatticePoint_injective (R n)
      rw [cubeLatticePoint_vertexOfLatticePoint,cubeLatticePoint_center]
    have bEq : vertexOfLatticePoint ev = b := by
      apply cubeLatticePoint_injective (R n)
      rw [cubeLatticePoint_vertexOfLatticePoint,latticePoint_centerVertices]
    rw [freeVolumePair_eq eu ev,aEq,bEq]
    exact (isingCorrelation_eq_source (boxGraph (R n)) (fun _ => K) (fun _ => hK.le) _ _).symm
  exact tendsto_nhds_unique hfree (bulk.congr' (Eventually.of_forall eq))

private theorem periodicWindowTwoPoint_eq_residue (K : ℝ≥0) {s : ℕ} (v : BoxVertex s)
    (q : ℕ) (hq : 0 < q) (n : ℕ) :
    let L := 8*((n+s+1)*q)
    have major : n+s+1 ≤ (n+s+1)*q := Nat.le_mul_of_pos_right _ hq
    letI : NeZero L := ⟨by dsimp [L]; omega⟩
    periodicWindowTwoPoint (K : ℝ) v q hq n =
      isingCorrelation (graph L) (fun _ => (K : ℝ)) 0 (residueVertex L (cubeLatticePoint s v)) := by
  intro L major
  let : NeZero L := ⟨by dsimp [L]; omega⟩
  let R := (n+s+1)*q
  have hR : s ≤ R := by dsimp [R]; omega
  have fits : 2*R+1 ≤ L := by dsimp [L,R]; omega
  have hL : 5 ≤ L := by dsimp [L]; omega
  let i := boxEmbedding hL fits
  change isingCorrelation (graph L) (fun _ => (K : ℝ)) (i.vertex (center R))
    (i.vertex (centerVertices hR v)) = _
  change isingCorrelation (graph L) (fun _ => (K : ℝ)) (boxVertexEmbedding fits (center R))
    (boxVertexEmbedding fits (centerVertices hR v)) = _
  rw [boxVertexEmbedding_eq_residue fits (centerVertices hR v),latticePoint_centerVertices]
  have eq := isingCorrelation_translation hL K.property (boxVertexEmbedding fits (center R)) 0
    (residueVertex L (cubeLatticePoint s v))
  rwa [zero_add] at eq

private theorem residue_window_tendsto (K : ℝ≥0) (hK : 0 < (K : ℝ)) (cold : (K : ℝ) < plusCriticalCoupling) :
    ∃ (q : ℕ) (hq : 0 < q), ∀ (s : ℕ) (z : LatticeVertex), InFreeCube s z →
      Tendsto (fun n : ℕ =>
        let L := 8*((n+s+1)*q)
        have major : n+s+1 ≤ (n+s+1)*q := Nat.le_mul_of_pos_right _ hq
        letI : NeZero L := ⟨by dsimp [L]; omega⟩
        isingCorrelation (graph L) (fun _ => (K : ℝ)) 0 (residueVertex L z)) atTop
          (𝓝 (freeLimitCorrelation (Real.tanh (K : ℝ)) z)) := by
  obtain ⟨q,hq,limit⟩ := native_subcritical_periodic_window_tendsto_bulk hK cold
  refine ⟨q,hq,?_⟩
  intro s z hz
  let v := vertexOfLatticePoint hz
  have seq := limit s v
  rw [bulkTwoPoint_eq_freeLimit hK,cubeLatticePoint_vertexOfLatticePoint] at seq
  refine seq.congr' (Eventually.of_forall fun n => ?_)
  have eq := periodicWindowTwoPoint_eq_residue K v q hq n
  rwa [cubeLatticePoint_vertexOfLatticePoint] at eq

private theorem torusWindowBoundarySum_eq_residue_sum {M r : ℕ} [NeZero (2*M)]
    (hL : 5 ≤ 2*M) (fit : 2*r+1 ≤ 2*M) (hr : 0 < r) (K : ℝ≥0) :
    let b := boxEmbedding hL fit
    let g (z : LatticeVertex) := isingCorrelation (graph (2*M)) (fun _ => (K : ℝ)) 0 (residueVertex (2*M) z)
    torusWindowBoundarySum hL K (b.vertex (center r)) r =
      ∑ i : FoldDirection, ∑ j ∈ cubeWindowBondIndex r,
        let x := cubeLatticePoint r j.2.1
        let y := cubeLatticePoint r j.2.2
        (K : ℝ) * ((g x - g (latticeWindowMirror i r x)) * g (latticeWindowMirror i r y - y)) := by
  intro b g
  let o := b.vertex (center r)
  rw [torusWindowBoundarySum_eq_cube_sum hL fit hr K]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  let x := cubeLatticePoint r j.2.1
  let y := cubeLatticePoint r j.2.2
  have xEq : b.vertex j.2.1 = residueVertex (2*M) x + o := boxVertexEmbedding_eq_residue fit j.2.1
  have yEq : b.vertex j.2.2 = residueVertex (2*M) y + o := boxVertexEmbedding_eq_residue fit j.2.2
  have relative (z : LatticeVertex) :
      isingCorrelation (graph (2*M)) (fun _ => (K : ℝ)) o (residueVertex (2*M) z+o) = g z := by
    have eq := isingCorrelation_translation hL K.property o 0 (residueVertex (2*M) z)
    rwa [zero_add] at eq
  change (K : ℝ) * ((isingCorrelation (graph (2*M)) (fun _ => (K : ℝ)) o (b.vertex j.2.1) -
    isingCorrelation (graph (2*M)) (fun _ => (K : ℝ)) o
      (axisReflection i.1 (sideCoordinate i.2 (o i.1) r) (b.vertex j.2.1))) *
    isingCorrelation (graph (2*M)) (fun _ => (K : ℝ)) (b.vertex j.2.2)
      (axisReflection i.1 (sideCoordinate i.2 (o i.1) r) (b.vertex j.2.2))) = _
  rw [xEq,yEq,reflected_residue,reflected_residue,relative,relative]
  exact congrArg (fun t => (K : ℝ) * ((g x - g (latticeWindowMirror i r x)) * t))
    (periodic_pair_eq_displacement hL K.property o y (latticeWindowMirror i r y))

private theorem latticeMirror_mem_cube {r : ℕ} {u : LatticeVertex} (hu : InFreeCube r u) (i : FoldDirection) :
    InFreeCube (4*r) (latticeWindowMirror i r u) := by
  intro d
  have bounds := hu d
  by_cases h : d = i.1
  · subst d
    simp only [latticeWindowMirror,Function.update_self,signedRadius]
    split <;> omega
  · simp only [latticeWindowMirror,Function.update_of_ne h]
    omega

private theorem latticeMirror_diff_mem_cube {r : ℕ} {u : LatticeVertex} (hu : InFreeCube r u) (i : FoldDirection) :
    InFreeCube (4*r) (latticeWindowMirror i r u-u) := by
  intro d
  have bounds := hu d
  by_cases h : d = i.1
  · subst d
    simp only [latticeWindowMirror,Pi.sub_apply,Function.update_self,signedRadius]
    split <;> omega
  · simp only [latticeWindowMirror,Pi.sub_apply,Function.update_of_ne h,sub_self]
    omega

def bulkWindowBoundarySum (K : ℝ) (r : ℕ) : ℝ :=
  ∑ i : FoldDirection, ∑ j ∈ cubeWindowBondIndex r,
    let g := freeLimitCorrelation (Real.tanh K)
    let x := cubeLatticePoint r j.2.1
    let y := cubeLatticePoint r j.2.2
    K * ((g x - g (latticeWindowMirror i r x)) * g (latticeWindowMirror i r y-y))

/-- The reflected correlation sum retains its positive lower bound in
the infinite-volume limit at each fixed subcritical coupling. -/
theorem native_bulk_boundarySum_lower_of_box_noSmallCut {r : ℕ} (hr : 0 < r) (K : ℝ≥0)
    (hK : 0 < (K : ℝ)) (cold : (K : ℝ) < plusCriticalCoupling)
    (noCut : ∀ S : Finset (BoxVertex r), center r ∈ S → Disjoint S (boxOuterBoundary r) →
      (1 : ℝ)/10 < linearExitCoefficient (boxGraph r) (K : ℝ) S (center r)) :
    (1 : ℝ)/10 * Real.exp (-72*(K : ℝ)) ≤ bulkWindowBoundarySum (K : ℝ) r := by
  obtain ⟨q,hq,lim⟩ := residue_window_tendsto K hK cold
  let s := 4*r
  let R (n : ℕ) := (n+s+1)*q
  let L (n : ℕ) := 8*R n
  have large (n : ℕ) : n+s+1 ≤ R n := Nat.le_mul_of_pos_right _ hq
  let g (n : ℕ) (u : LatticeVertex) : ℝ :=
    let : NeZero (L n) := ⟨by have := large n; dsimp [L]; omega⟩
    isingCorrelation (graph (L n)) (fun _ => (K : ℝ)) 0 (residueVertex (L n) u)
  let bulk := freeLimitCorrelation (Real.tanh (K : ℝ))
  let sum (f : LatticeVertex → ℝ) := ∑ i : FoldDirection, ∑ j ∈ cubeWindowBondIndex r,
    let x := cubeLatticePoint r j.2.1
    let y := cubeLatticePoint r j.2.2
    (K : ℝ) * ((f x - f (latticeWindowMirror i r x)) * f (latticeWindowMirror i r y-y))
  have limit (u : LatticeVertex) (hu : InFreeCube s u) : Tendsto (fun n => g n u) atTop (𝓝 (bulk u)) := lim s u hu
  have sumLimit : Tendsto (fun n => sum (g n)) atTop (𝓝 (sum bulk)) := by
    unfold sum
    apply tendsto_finsetSum
    intro i _
    apply tendsto_finsetSum
    intro j _
    let x := cubeLatticePoint r j.2.1
    let y := cubeLatticePoint r j.2.2
    have intX : InFreeCube r x := cubeLatticePoint_mem _ _
    have intY : InFreeCube r y := cubeLatticePoint_mem _ _
    have xLim := limit x (inFreeCube_mono (by dsimp [s]; omega) intX)
    have mxLim := limit (latticeWindowMirror i r x) (latticeMirror_mem_cube intX i)
    have yLim := limit (latticeWindowMirror i r y-y) (latticeMirror_diff_mem_cube intY i)
    exact ((xLim.sub mxLim).mul yLim).const_mul (K : ℝ)
  change _ ≤ sum bulk
  apply ge_of_tendsto' sumLimit
  intro n
  let M := 4*R n
  have same : 2*M = L n := by dsimp [M,L]; omega
  have size : 2*r < M := by have := large n; dsimp [M,s] at *; omega
  have hL : 5 ≤ 2*M := by have := large n; dsimp [M]; omega
  let : NeZero (2*M) := ⟨by omega⟩
  have fit : 2*r+1 ≤ 2*M := by omega
  have bound := native_torus_boundarySum_lower_of_box_noSmallCut hL size hr K hK noCut
  change _ ≤ torusWindowBoundarySum hL K ((boxEmbedding hL fit).vertex (center r)) r at bound
  rw [torusWindowBoundarySum_eq_residue_sum hL fit hr K] at bound
  have values (u : LatticeVertex) :
      isingCorrelation (graph (2*M)) (fun _ => (K : ℝ)) 0 (residueVertex (2*M) u) = g n u := by
    let : NeZero (L n) := ⟨by have := large n; dsimp [L]; omega⟩
    unfold g
    exact periodic_residue_congr same (K : ℝ) u
  simpa only [sum,values] using bound

theorem native_bulk_boundarySum_uniform_lower_of_box_noSmallCut {r : ℕ} (hr : 0 < r) (K : ℝ≥0)
    (hK : 0 < (K : ℝ)) (cold : (K : ℝ) < plusCriticalCoupling)
    (noCut : ∀ S : Finset (BoxVertex r), center r ∈ S → Disjoint S (boxOuterBoundary r) →
      (1 : ℝ)/10 < linearExitCoefficient (boxGraph r) (K : ℝ) S (center r)) :
    (1 : ℝ)/10 * Real.exp (-72*plusCriticalCoupling) ≤ bulkWindowBoundarySum (K : ℝ) r := by
  have compare : Real.exp (-72*plusCriticalCoupling) ≤ Real.exp (-72*(K : ℝ)) :=
    Real.exp_le_exp.mpr (by linarith only [cold])
  exact (mul_le_mul_of_nonneg_left compare (by norm_num)).trans
    (native_bulk_boundarySum_lower_of_box_noSmallCut hr K hK cold noCut)

end
end PaperA.Ising.Torus
-/
-- P1 END PaperA.NativeFourDimensionalBulkBoundarySum

-- P1 SOURCE PaperA.NativeFourDimensionalBulkDiagonal block
/-
module

public import PaperA.IsingFreeBoxDiagonalReflection
public import PaperA.NativeFourDimensionalBulkReflection

/-! Diagonal comparison of infinite-volume correlations and the
resulting comparison with a displacement concentrated on one axis. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.Xi

noncomputable section
open scoped Classical BigOperators Topology NNReal
open Filter PaperA.Cubical PaperA.Ising.FreeLatticeBox

private theorem bulk_tanh_nonneg (K : ℝ≥0) : 0 ≤ Real.tanh (K : ℝ) := by
  rw [Real.tanh_eq]
  exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith [K.property])))
    (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)

theorem freeLimitPair_reflect_origin_diagonal_le (K : ℝ≥0) (a b : Axis) (u v : LatticeVertex)
    (hu : u a ≤ u b) (hv : v a < v b) :
    freeLimitPair (Real.tanh (K : ℝ)) u (permLattice (Equiv.swap a b) v) ≤
      freeLimitPair (Real.tanh (K : ℝ)) u v := by
  let x := Real.tanh (K : ℝ)
  let w := permLattice (Equiv.swap a b) v
  have limit (z : LatticeVertex) := freeVolumePair_tendsto (bulk_tanh_nonneg K) (Real.tanh_lt_one _).le u z
  apply le_of_tendsto_of_tendsto (limit w) (limit v)
  filter_upwards [eventually_in_free_cube u,eventually_in_free_cube v,eventually_in_free_cube w]
    with R huR hvR hwR
  rw [freeVolumePair_eq huR hwR,freeVolumePair_eq huR hvR]
  let U := vertexOfLatticePoint huR
  let V := vertexOfLatticePoint hvR
  have coordU (j : Axis) : ((U j).val : ℤ) - R = u j :=
    congrFun (cubeLatticePoint_vertexOfLatticePoint huR) j
  have coordV (j : Axis) : ((V j).val : ℤ) - R = v j :=
    congrFun (cubeLatticePoint_vertexOfLatticePoint hvR) j
  have leftU : (U a).val ≤ (U b).val := by have := coordU a; have := coordU b; omega
  have leftV : (V a).val < (V b).val := by have := coordV a; have := coordV b; omega
  have reflected : vertexOfLatticePoint hwR = (diagonalBoxRelabel R a b).vertex V := by
    apply cubeLatticePoint_injective R
    rw [cubeLatticePoint_vertexOfLatticePoint]
    funext j
    change (w j) = (((diagonalBoxRelabel R a b).vertex V j).val : ℤ) - R
    rw [diagonalBoxRelabel_vertex,coordV]
    simp [w,permLattice]
  rw [reflected]
  have compared := freeCube_diagonalReflection_correlation_le a b K U V leftU leftV
  rw [isingCorrelation_eq_source (boxGraph R) (fun _ => (K : ℝ)) (fun _ => K.property),
    isingCorrelation_eq_source (boxGraph R) (fun _ => (K : ℝ)) (fun _ => K.property)] at compared
  exact compared

def shiftedDiagonalMirror (a b : Axis) (p : ℤ) (v : LatticeVertex) : LatticeVertex :=
  permLattice (Equiv.swap a b) (v - latticeAxisPoint a p) + latticeAxisPoint a p

theorem freeLimitPair_reflect_shifted_diagonal_le (K : ℝ≥0) {a b : Axis} (ab : a ≠ b) (p : ℤ)
    (u v : LatticeVertex) (hu : u a-u b ≤ p) (hv : v a-v b < p) :
    freeLimitPair (Real.tanh (K : ℝ)) u (shiftedDiagonalMirror a b p v) ≤
      freeLimitPair (Real.tanh (K : ℝ)) u v := by
  let s := latticeAxisPoint a p
  have hu' : (u-s) a ≤ (u-s) b := by simp [s,latticeAxisPoint,ab.symm]; omega
  have hv' : (v-s) a < (v-s) b := by simp [s,latticeAxisPoint,ab.symm]; omega
  have cmp := freeLimitPair_reflect_origin_diagonal_le K a b (u-s) (v-s) hu' hv'
  have range := (Real.tanh_lt_one (K : ℝ)).le
  have first := freeLimitPair_translate (bulk_tanh_nonneg K) range (u-s)
    (permLattice (Equiv.swap a b) (v-s)) s
  have second := freeLimitPair_translate (bulk_tanh_nonneg K) range (u-s) (v-s) s
  rw [sub_add_cancel] at first
  rw [sub_add_cancel,sub_add_cancel] at second
  exact first.le.trans (cmp.trans second.ge)

/-- Moving an entire nonnegative coordinate onto another nonnegative
coordinate cannot increase the two-point function. -/
theorem freeLimitCorrelation_merge_axis_le (K : ℝ≥0) {a b : Axis} (ab : a ≠ b) (v : LatticeVertex)
    (ha : 0 ≤ v a) (hb : 0 ≤ v b) :
    freeLimitCorrelation (Real.tanh (K : ℝ)) (Function.update (Function.update v a (v a+v b)) b 0) ≤
      freeLimitCorrelation (Real.tanh (K : ℝ)) v := by
  by_cases zero : v b = 0
  · have same : Function.update (Function.update v a (v a+v b)) b 0 = v := by
      rw [zero,add_zero,Function.update_eq_self,← zero,Function.update_eq_self]
    rw [same]
  have reflected : shiftedDiagonalMirror a b (v a) v =
      Function.update (Function.update v a (v a+v b)) b 0 := by
    funext j
    by_cases h : j = a
    · subst j
      simp [shiftedDiagonalMirror,permLattice,latticeAxisPoint,ab,ab.symm,add_comm]
    · by_cases h' : j = b
      · subst j
        simp [shiftedDiagonalMirror,permLattice,latticeAxisPoint,ab.symm]
      · simp [shiftedDiagonalMirror,permLattice,latticeAxisPoint,h,h',Equiv.swap_apply_of_ne_of_ne h h']
  have cmp := freeLimitPair_reflect_shifted_diagonal_le K ab (v a) 0 v (by simpa using ha) (by omega)
  rw [reflected] at cmp
  exact cmp

private def concentrate (a : Axis) (S : Finset Axis) (v : LatticeVertex) : LatticeVertex :=
  fun j => if j = a then v a + ∑ i ∈ S, v i else if j ∈ S then 0 else v j

private theorem freeLimitCorrelation_concentrate_le (K : ℝ≥0) (a : Axis) (v : LatticeVertex)
    (nonNeg : ∀ j, 0 ≤ v j) (S : Finset Axis) (ha : a ∉ S) :
    freeLimitCorrelation (Real.tanh (K : ℝ)) (concentrate a S v) ≤
      freeLimitCorrelation (Real.tanh (K : ℝ)) v := by
  induction S using Finset.induction_on with
  | empty =>
    have same : concentrate a ∅ v = v := by
      funext j
      by_cases h : j = a <;> simp [concentrate,h]
    rw [same]
  | @insert b S hb ih =>
    have ab : a ≠ b := fun h => ha (h.symm ▸ Finset.mem_insert_self _ _)
    have aS : a ∉ S := fun h => ha (Finset.mem_insert_of_mem h)
    let w := concentrate a S v
    have ca : 0 ≤ w a := by
      simpa [w,concentrate] using add_nonneg (nonNeg a) (Finset.sum_nonneg fun j _ => nonNeg j)
    have cb : w b = v b := by simp [w,concentrate,hb,ab.symm]
    have step := freeLimitCorrelation_merge_axis_le K ab w ca (cb.symm ▸ nonNeg b)
    have eq : Function.update (Function.update w a (w a+w b)) b 0 = concentrate a (insert b S) v := by
      funext j
      by_cases hj : j = a
      · subst j
        simp [w,cb,concentrate,ab,hb,Finset.sum_insert,add_left_comm,add_comm]
      · by_cases hj' : j = b
        · subst j; simp [concentrate,ab.symm]
        · simp [w,concentrate,hj,hj']
    rw [eq] at step
    exact step.trans (ih aS)

theorem freeLimitCorrelation_abs_eq (x : ℝ) (v : LatticeVertex) :
    freeLimitCorrelation x (fun j => |v j|) = freeLimitCorrelation x v := by
  let sign (j : Axis) := decide (v j < 0)
  have wr : flipLattice sign v = fun j => |v j| := by
    funext j
    by_cases h : v j < 0
    · simp [flipLattice,sign,h,abs_of_neg h]
    · simp [flipLattice,sign,h,abs_of_nonneg (not_lt.mp h)]
  have origin : flipLattice sign (0 : LatticeVertex) = 0 := by funext j; simp [flipLattice]
  have invariance := freeLimitPair_flip x sign 0 v
  rwa [wr,origin] at invariance

/-- The four-dimensional free two-point function dominates the axial
correlation at the full lattice path length of any displacement. -/
theorem freeLimitCorrelation_latticeLength_axis_le (K : ℝ≥0) (a : Axis) (v : LatticeVertex) :
    freeLimitCorrelation (Real.tanh (K : ℝ)) (latticeAxisPoint a (∑ j : Axis, |v j|)) ≤
      freeLimitCorrelation (Real.tanh (K : ℝ)) v := by
  let w (j : Axis) := |v j|
  let S := (Finset.univ : Finset Axis).erase a
  have axes : w a + ∑ j ∈ S, w j = ∑ j, w j := by
    rw [add_comm]
    exact Finset.sum_erase_add Finset.univ w (Finset.mem_univ a)
  have eq : concentrate a S w = latticeAxisPoint a (∑ j, w j) := by
    funext j
    by_cases h : j = a
    · subst j; simp [concentrate,latticeAxisPoint,axes]
    · simp [concentrate,latticeAxisPoint,h,S]
  have mono := freeLimitCorrelation_concentrate_le K a w (fun j => abs_nonneg (v j)) S (by simp [S])
  rw [eq] at mono
  exact mono.trans_eq (freeLimitCorrelation_abs_eq _ v)

end
end PaperA.Ising.Xi
-/
-- P1 END PaperA.NativeFourDimensionalBulkDiagonal

-- P1 SOURCE PaperA.NativeFourDimensionalBulkReflection block
/-
module

public import PaperA.NativeFourDimensionalFoldedCancellation
public import PaperA.IsingXiCanonicalFreeLimit

/-! The finite reflected-current comparison passes to the actual
translation-invariant free limit. Integer coordinate planes give the
comparison for increments of even length. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.Xi

noncomputable section
open scoped Classical Topology NNReal
open Filter PaperA.Cubical PaperA.Ising.FreeLatticeBox PaperA.Ising.Folded

private theorem folded_tanh_nonneg (K : ℝ≥0) : 0 ≤ Real.tanh (K : ℝ) := by
  rw [Real.tanh_eq]
  exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith [K.property])))
    (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)

private theorem cubeLatticePoint_boxMirror {R : ℕ} (d : Axis) (v : BoxVertex R) :
    cubeLatticePoint R (boxMirror d v) = Function.update (cubeLatticePoint R v) d (-(cubeLatticePoint R v d)) := by
  funext j
  by_cases h : j = d
  · subst j
    rw [Function.update_self]
    unfold cubeLatticePoint
    rw [boxMirror_val_axis]
    have := (v d).isLt
    omega
  · simp [cubeLatticePoint,boxMirror,h]

private theorem freeLimitPair_reflect_origin_le (K : ℝ≥0) (d : Axis) (u v : LatticeVertex)
    (hu : u d ≤ 0) (hv : v d < 0) :
    freeLimitPair (Real.tanh (K : ℝ)) u (Function.update v d (-v d)) ≤
      freeLimitPair (Real.tanh (K : ℝ)) u v := by
  let x := Real.tanh (K : ℝ)
  have x0 : 0 ≤ x := folded_tanh_nonneg K
  have x1 : x ≤ 1 := (Real.tanh_lt_one _).le
  let w := Function.update v d (-v d)
  have limit (z : LatticeVertex) := freeVolumePair_tendsto x0 x1 u z
  apply le_of_tendsto_of_tendsto (limit w) (limit v)
  filter_upwards [eventually_in_free_cube u,eventually_in_free_cube v,eventually_in_free_cube w]
    with R huR hvR hwR
  rw [freeVolumePair_eq huR hwR,freeVolumePair_eq huR hvR]
  let a := vertexOfLatticePoint huR
  let b := vertexOfLatticePoint hvR
  have hleftA : (a d).val ≤ R := by
    have h := congrFun (cubeLatticePoint_vertexOfLatticePoint huR) d
    change ((a d).val : ℤ) - R = u d at h
    omega
  have hleftB : (b d).val < R := by
    have h := congrFun (cubeLatticePoint_vertexOfLatticePoint hvR) d
    change ((b d).val : ℤ) - R = v d at h
    omega
  have reflected : vertexOfLatticePoint hwR = boxMirror d b := by
    apply cubeLatticePoint_injective R
    rw [cubeLatticePoint_vertexOfLatticePoint,cubeLatticePoint_boxMirror,cubeLatticePoint_vertexOfLatticePoint]
  rw [reflected]
  unfold cubeCorrelation
  rw [← isingCorrelation_eq_source (boxGraph R) (fun _ => (K : ℝ)) (fun _ => K.property),
    ← isingCorrelation_eq_source (boxGraph R) (fun _ => (K : ℝ)) (fun _ => K.property)]
  apply sub_nonneg.mp
  rw [← native_freeCube_folded_noArm_eq_correlation_sub R d K hleftA hleftB]
  exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

theorem freeLimitPair_reflect_integerPlane_le (K : ℝ≥0) (d : Axis) (p : ℤ)
    (u v : LatticeVertex) (hu : u d ≤ p) (hv : v d < p) :
    freeLimitPair (Real.tanh (K : ℝ)) u (Function.update v d (2*p-v d)) ≤
      freeLimitPair (Real.tanh (K : ℝ)) u v := by
  let x := Real.tanh (K : ℝ)
  have x0 : 0 ≤ x := folded_tanh_nonneg K
  have x1 : x ≤ 1 := (Real.tanh_lt_one _).le
  let s := latticeAxisPoint d (-p)
  have u' : (u+s) d ≤ 0 := by simp [s,latticeAxisPoint]; omega
  have v' : (v+s) d < 0 := by simp [s,latticeAxisPoint]; omega
  have translated : Function.update (v+s) d (-(v+s) d) = Function.update v d (2*p-v d) + s := by
    funext j
    by_cases h : j = d
    · subst j
      simp [s,latticeAxisPoint]
      omega
    · simp [h]
  have cmp := freeLimitPair_reflect_origin_le K d (u+s) (v+s) u' v'
  rw [translated,freeLimitPair_translate x0 x1,freeLimitPair_translate x0 x1] at cmp
  exact cmp

/-- Moving an even number of steps farther from the source along a
coordinate direction decreases the bulk two-point function. -/
theorem freeLimitCorrelation_coordinate_evenStep_le (K : ℝ≥0) (d : Axis) (v : LatticeVertex)
    (hv : 0 ≤ v d) {m : ℤ} (hm : 0 < m) :
    freeLimitCorrelation (Real.tanh (K : ℝ)) (v+latticeAxisPoint d (2*m)) ≤
      freeLimitCorrelation (Real.tanh (K : ℝ)) v := by
  have cmp := freeLimitPair_reflect_integerPlane_le K d (v d+m) 0 v (by simp; omega) (by omega)
  have endpoint : Function.update v d (2*(v d+m)-v d) = v+latticeAxisPoint d (2*m) := by
    funext j
    by_cases j_eq : j = d
    · subst j; simp [latticeAxisPoint]; omega
    · simp [j_eq,latticeAxisPoint]
  rw [endpoint] at cmp
  exact cmp

end
end PaperA.Ising.Xi
-/
-- P1 END PaperA.NativeFourDimensionalBulkReflection

-- P1 SOURCE PaperA.NativeFourDimensionalCutFromSusceptibility block
/-
module

public import PaperA.NativeFourDimensionalSusceptibility
public import PaperA.NativeCriticalProtectionFiniteInputs

/-! A susceptibility criterion for the native small-cut estimate, and
its consequence for the decoded critical protection statement. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.Xi

noncomputable section
open scoped Classical
open PaperA.Ising.GaussianReflection

/-- If the native radius-r cube contains no small exit cut, the
susceptibility in a larger free cube reaches the four-dimensional
quadratic scale divided by one logarithm. -/
def NativeNoCutSusceptibilityLower : Prop :=
  ∃ c > (0 : ℝ), ∃ K₀ ∈ Set.Ioo 0 plusCriticalCoupling,
    ∀ K ∈ Set.Ioo K₀ plusCriticalCoupling, ∀ r : ℕ, 2 ≤ r →
      ¬ HasNativeSmallExitCut K r →
      ∃ R : ℕ, c*((r : ℝ)^2/(1+Real.log (r : ℝ))) ≤ freeCubeSusceptibility K R

private theorem radiusRatio_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    a^2/(1+Real.log a) ≤ b^2/(1+Real.log b) := by
  have aPos : 0 < a := zero_lt_one.trans_le ha
  have bPos := aPos.trans_le hab
  have la := Real.log_nonneg ha
  have lb := Real.log_nonneg (ha.trans hab)
  let q := b/a
  have qOne : 1 ≤ q := (le_div_iff₀ aPos).mpr (by simpa using hab)
  have qPos := zero_lt_one.trans_le qOne
  have qA : q*a = b := div_mul_cancel₀ _ aPos.ne'
  have logQ := Real.log_le_sub_one_of_pos qPos
  have s : 0 ≤ q^2-1 := by nlinarith only [qOne,mul_nonneg (sub_nonneg.mpr qOne) (sub_nonneg.mpr qOne)]
  have logarithm : Real.log b = Real.log q+Real.log a := by
    rw [← qA, Real.log_mul qPos.ne' aPos.ne']
  have scale : 1+Real.log b ≤ q^2*(1+Real.log a) := by
    rw [logarithm]
    have square : q ≤ q^2 := by nlinarith only [mul_nonneg qPos.le (sub_nonneg.mpr qOne)]
    nlinarith only [logQ,square,mul_nonneg s la]
  apply (div_le_div_iff₀ (by linarith only [la]) (by linarith only [lb])).mpr
  calc
    a^2*(1+Real.log b) ≤ a^2*(q^2*(1+Real.log a)) :=
      mul_le_mul_of_nonneg_left scale (sq_nonneg _)
    _ = (q*a)^2*(1+Real.log a) := by ring
    _ = _ := by rw [qA]

/-- At the near-critical scale, the no-cut lower bound contradicts
the susceptibility upper bound. -/
theorem nativeNearCriticalSharpCut_of_susceptibility
    (upper : ∃ C > (0 : ℝ), ∀ K ∈ Set.Ioo (plusCriticalCoupling/2) plusCriticalCoupling,
      ∀ R : ℕ, freeCubeSusceptibility K R ≤
        C*(1+|Real.log (plusCriticalCoupling-K)|)/(plusCriticalCoupling-K))
    (noCut : NativeNoCutSusceptibilityLower) : NativeNearCriticalSharpCut := by
  obtain ⟨C,Cpos,upper⟩ := upper
  obtain ⟨c,cPos,K₀,hK₀,noCut⟩ := noCut
  let A := max 1 (12*C/c)
  have AOne : 1 ≤ A := le_max_left _ _
  have APos := zero_lt_one.trans_le AOne
  have large : 12*C ≤ c*A := by
    have := (div_le_iff₀ cPos).mp (le_max_right 1 (12*C/c))
    linarith only [this]
  let K₁ := max K₀ (max (plusCriticalCoupling/2) (plusCriticalCoupling-Real.exp (-1)))
  have halfPos : 0 < plusCriticalCoupling/2 := by linarith only [plusCriticalCoupling_pos]
  have cutoff : K₁ ∈ Set.Ioo 0 plusCriticalCoupling := by
    dsimp only [K₁]
    exact ⟨hK₀.1.trans_le (le_max_left _ _),
      max_lt hK₀.2 (max_lt (by linarith only [plusCriticalCoupling_pos]) (by
        linarith only [Real.exp_pos (-1)]))⟩
  refine ⟨A,APos,K₁,cutoff,?_⟩
  intro K hK r hr size
  let δ := plusCriticalCoupling-K
  have dPos : 0 < δ := sub_pos.mpr hK.2
  have near : δ < Real.exp (-1) := by
    have lower : plusCriticalCoupling-Real.exp (-1) ≤ K₁ :=
      (le_max_right (plusCriticalCoupling/2) _).trans (le_max_right K₀ _)
    dsimp only [δ]
    linarith only [lower,hK.1]
  have logSmall : Real.log δ < -1 := (Real.log_lt_iff_lt_exp dPos).mpr near
  let L := |Real.log δ|
  have logId : L = -Real.log δ := abs_of_neg (by linarith only [logSmall])
  have LOne : 1 ≤ L := by linarith only [logSmall,logId]
  have LPos := zero_lt_one.trans_le LOne
  have dLeOne : δ ≤ 1 := by
    have := Real.exp_le_exp.mpr (show (-1 : ℝ) ≤ 0 by norm_num)
    rw [Real.exp_zero] at this
    exact near.le.trans this
  have rootPos := Real.sqrt_pos.mpr dPos
  have rootSq := Real.sq_sqrt dPos.le
  let a := A/Real.sqrt δ*L
  have aOne : 1 ≤ a := by
    have rootLe := Real.sqrt_le_sqrt dLeOne
    rw [Real.sqrt_one] at rootLe
    have scaled : 1 ≤ A/Real.sqrt δ :=
      (le_div_iff₀ rootPos).mpr (by simpa using rootLe.trans AOne)
    calc
      1 = 1*1 := by norm_num
      _ ≤ a := mul_le_mul scaled LOne zero_le_one ((zero_le_one : (0 : ℝ) ≤ 1).trans scaled)
  have logA : Real.log A ≤ A := Real.log_le_self APos.le
  have logL : Real.log L ≤ L := Real.log_le_self LPos.le
  have loga : 1+Real.log a ≤ 4*A*L := by
    have expanded : Real.log a = Real.log A + L/2 + Real.log L := by
      unfold a
      rw [Real.log_mul (div_pos APos rootPos).ne' LPos.ne',Real.log_div APos.ne' rootPos.ne',
        Real.log_sqrt dPos.le,logId]
      ring
    have alA : A ≤ A*L := by simpa using mul_le_mul_of_nonneg_left LOne APos.le
    have alL : L ≤ A*L := by simpa using mul_le_mul_of_nonneg_right AOne LPos.le
    nlinarith only [expanded,logA,logL,alA,alL,LOne]
  have logaPos : 0 < 1+Real.log a := by
    linarith only [Real.log_nonneg aOne]
  have sizeSq : a^2 = (A^2*L^2)/δ := by
    unfold a
    rw [mul_pow,div_pow,rootSq]
    ring
  have lowerScale : A*L/(4*δ) ≤ a^2/(1+Real.log a) := by
    apply (div_le_div_iff₀ (by positivity) logaPos).mpr
    calc
      A*L*(1+Real.log a) ≤ A*L*(4*A*L) :=
        mul_le_mul_of_nonneg_left loga (mul_nonneg APos.le LPos.le)
      _ = a^2*(4*δ) := by rw [sizeSq]; field_simp [dPos.ne']
  by_contra absent
  obtain ⟨R,lwr⟩ := noCut K ⟨(le_max_left _ _).trans_lt hK.1,hK.2⟩ r hr absent
  have up := upper K ⟨((le_max_left _ _).trans (le_max_right K₀ _)).trans_lt hK.1,hK.2⟩ R
  change _ ≤ C*(1+L)/δ at up
  have rad : a ≤ (r : ℝ) := size
  have comp : c*(A*L/(4*δ)) ≤ C*(1+L)/δ :=
    (mul_le_mul_of_nonneg_left (lowerScale.trans (radiusRatio_mono aOne rad)) cPos.le).trans (lwr.trans up)
  have comp' : c*A*L ≤ 4*C*(1+L) := by
    have h := (le_div_iff₀ dPos).mp comp
    have eq : c*(A*L/(4*δ))*δ = c*A*L/4 := by field_simp [dPos.ne']
    rw [eq] at h
    linarith only [h]
  have lower : 12*C*L ≤ c*A*L := mul_le_mul_of_nonneg_right large LPos.le
  nlinarith only [comp',lower,Cpos,mul_nonneg Cpos.le (sub_nonneg.mpr LOne)]

end
end PaperA.Ising.Xi

namespace PaperA.CompletePauliLift
open PaperA.Ising.Xi PaperA.Ising.GaussianReflection PaperA.LowTemperature

theorem native_critical_protection_of_susceptibility_inputs_and_bulk
    {C hMax : ℝ} (hC : 1 ≤ C) (hMaxPos : 0 < hMax) (hMaxOne : hMax ≤ 1)
    (inverseSlope : NativeInverseSusceptibilityLower)
    (noCut : NativeNoCutSusceptibilityLower)
    (bulk : CriticalBulkSmallFieldUpper C hMax) : UniformNativeCriticalProtection :=
  native_critical_protection_of_sharpCut_and_bulk hC hMaxPos hMaxOne
    (nativeNearCriticalSharpCut_of_susceptibility
      (native_freeCubeSusceptibility_le_log_over_deficit inverseSlope) noCut) bulk

end PaperA.CompletePauliLift

-/
-- P1 END PaperA.NativeFourDimensionalCutFromSusceptibility

-- P1 SOURCE PaperA.NativeFourDimensionalFoldedBoundary block
/-
module

public import PaperA.NativeFourDimensionalFoldedClusterFactor

/-! The finite reflected-current boundary estimate. The current is
partitioned by the unfolded root cluster before the exterior
correlation is bounded by the full-cube correlation. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.FreeLatticeBox

noncomputable section
open scoped Classical BigOperators ENNReal NNReal
open PaperA.Cubical PaperA.FK PaperA.Ising PaperA.Ising.Folded PaperA.Relay.Current

local instance boundaryVertexDecidableEq (R : ℕ) : DecidableEq (BoxVertex R) := fun _ _ => Classical.propDecidable _
local instance boundaryBondDecidableEq (R : ℕ) : DecidableEq (BoxBond R) := fun _ _ => Classical.propDecidable _

variable {R : ℕ} (d : Axis)

private theorem fiberCountEventMass {V E S : Type*} [Fintype V] [Fintype E]
    (G : Graph V E) (H : Finset E) (K : E → ℝ≥0) (a : Bits V)
    (map : (E → ℕ) → S) (s : S) (A : (E → ℕ) → Prop) :
    (∑' n : {n : CurrentOn G H a // map n.val = s},
      if A n.val.val then currentWeight K n.val.val else 0) =
      currentCountEventMass G H K a (fun n => map n = s ∧ A n) := by
  let T : Set (CurrentOn G H a) := {n | map n.val = s}
  let W (n : CurrentOn G H a) := if A n.val then currentWeight K n.val else 0
  change (∑' n : T, W n.val) = _
  unfold currentCountEventMass
  rw [tsum_subtype T W]
  apply tsum_congr
  intro n
  by_cases h : map n.val = s <;> simp [T,W,h]

/-- The two-source mass in which both sources avoid the plane and
another vertex reaches it is bounded by a single no-arm mass times
the reflected Ising correlation of the other vertex. -/
theorem native_freeCube_foldedBoundary_countMass_le (K : ℝ≥0)
    {o x y : BoxVertex R} (ho : (o d).val ≤ R) (hy : (y d).val ≤ R) :
    let G := boxGraph R
    let a := twoSource o x
    currentCountEventMass G Finset.univ (fun _ => K) a
      (fun n => ¬ boxFoldedArm d n o ∧ ¬ boxFoldedArm d n x ∧ boxFoldedArm d n y) ≤
      currentCountEventMass G Finset.univ (fun _ => K) a (fun n => ¬ boxFoldedArm d n x) *
        ENNReal.ofReal (isingCorrelation G (fun _ => (K : ℝ)) y (boxMirror d y)) := by
  intro G a
  let map (n : BoxBond R → ℕ) := boxFoldedRootCluster d n o
  let q := ENNReal.ofReal (isingCorrelation G (fun _ => (K : ℝ)) y (boxMirror d y))
  let C := CurrentOn G Finset.univ a
  let f (n : C) :=
    @ite ℝ≥0∞ (¬ boxFoldedArm d n.val o ∧ ¬ boxFoldedArm d n.val x ∧ boxFoldedArm d n.val y)
      (Classical.propDecidable _) (currentWeight (fun _ => K) n.val) 0
  let g (n : C) := @ite ℝ≥0∞ (¬ boxFoldedArm d n.val x)
    (Classical.propDecidable _) (currentWeight (fun _ => K) n.val) 0
  change (∑' n, f n) ≤ (∑' n, g n)*q
  rw [← tsum_fiberwise f (fun n => map n.val),← tsum_fiberwise g (fun n => map n.val),
    ← ENNReal.tsum_mul_right]
  apply tsum_le_tsum
  intro S
  change (∑' n : {n : C // map n.val = S}, f n.val) ≤
    (∑' n : {n : C // map n.val = S}, g n.val)*q
  by_cases valid : (∀ v, boxMirror d v ∈ S ↔ v ∈ S) ∧ Disjoint S (boxMirrorPlane R d) ∧ o ∈ S ∧ x ∈ S
  · have noArmX (n : {n : C // map n.val = S}) : ¬ boxFoldedArm d n.val.val x := by
      have supp := boxFoldedRootCluster_closed d ho (no_boxFoldedArm_of_cluster_eq d valid.2.1 n.property)
      have clusterEq : boxFoldedRootCluster d n.val.val o = S := n.property
      dsimp only at supp
      rw [clusterEq] at supp
      exact no_boxFoldedArm_of_mem_closed d S valid.1 valid.2.1 supp valid.2.2.2
    have right :
        (∑' n : {n : C // map n.val = S}, g n.val) =
          currentCountEventMass G Finset.univ (fun _ => K) a (fun n => map n = S) := by
      have eq := fiberCountEventMass G Finset.univ (fun _ => K) a map S (fun _ => True)
      simp only [ite_true,and_true] at eq
      refine Eq.trans ?_ eq
      apply tsum_congr
      intro n
      simp only [g,ite_eq_left (noArmX n)]
    have left :
        (∑' n : {n : C // map n.val = S}, f n.val) ≤
          currentCountEventMass G Finset.univ (fun _ => K) a (fun n => map n = S ∧ boxFoldedArm d n y) := by
      rw [← fiberCountEventMass G Finset.univ (fun _ => K) a map S]
      apply tsum_le_tsum
      intro n
      dsimp only [f]
      split
      · rename_i h
        rw [ite_eq_left h.2.2]
      · exact bot_le
    rw [right]
    exact left.trans (native_freeCube_foldedCluster_arm_le d S valid.1 valid.2.1 K ho hy valid.2.2.1 valid.2.2.2)
  · have none :
        (∑' n : {n : C // map n.val = S}, f n.val) = 0 := by
      apply tsum_eq_zero_iff.mpr
      intro n
      unfold f
      apply ite_eq_right
      intro h
      have supp := boxFoldedRootCluster_closed d ho h.1
      have xmem := second_source_mem_closed (boxFoldedRootCluster d n.val.val o) supp
        (root_mem_boxFoldedRootCluster d n.val.val o) n.val.property.2
      apply valid
      rw [← n.property]
      exact ⟨boxFoldedRootCluster_reflection d n.val.val o,boxFoldedRootCluster_disjoint_plane d h.1,
        root_mem_boxFoldedRootCluster d n.val.val o,xmem⟩
    rw [none]
    exact bot_le

/-- Finite-volume reflected boundary estimate with the source
partition normalized by the sourceless mass. -/
theorem native_freeCube_foldedBoundary_normalized_le (K : ℝ≥0)
    {o x y : BoxVertex R} (ho : (o d).val ≤ R) (hx : (x d).val < R) (hy : (y d).val ≤ R) :
    let G := boxGraph R
    let a := twoSource o x
    (currentCountEventMass G Finset.univ (fun _ => K) a
      (fun n => ¬ boxFoldedArm d n o ∧ ¬ boxFoldedArm d n x ∧ boxFoldedArm d n y)).toReal /
      (currentPartition G Finset.univ (fun _ => K) 0).toReal ≤
      (isingCorrelation G (fun _ => (K : ℝ)) o x -
        isingCorrelation G (fun _ => (K : ℝ)) o (boxMirror d x)) *
          isingCorrelation G (fun _ => (K : ℝ)) y (boxMirror d y) := by
  intro G a
  let X := fun _ : BoxBond R => Real.tanh (K : ℝ)
  let Y := isingCorrelation G (fun _ => (K : ℝ)) y (boxMirror d y)
  let Z := currentPartition G Finset.univ (fun _ => K) 0
  let M := currentCountEventMass G Finset.univ (fun _ => K) a
    (fun n => ¬ boxFoldedArm d n o ∧ ¬ boxFoldedArm d n x ∧ boxFoldedArm d n y)
  let N := currentCountEventMass G Finset.univ (fun _ => K) a (fun n => ¬ boxFoldedArm d n x)
  have noTop : N ≠ ⊤ := by
    refine ne_top_of_le_ne_top (currentPartition_ne_top G Finset.univ (fun _ => K) a) ?_
    unfold N currentCountEventMass currentPartition
    apply tsum_le_tsum
    intro n
    dsimp only
    split <;> first | exact le_rfl | exact bot_le
  have yNonneg : 0 ≤ Y := by
    unfold Y
    rw [isingCorrelation_eq_source G (fun _ => (K : ℝ)) (fun _ => K.property)]
    exact sourceCorrelation_nonneg G X
      (fun e => by simpa [X,maskedTanh] using maskedTanh_nonneg Finset.univ (fun _ => K) e) _ _
  have mass : M ≤ N * ENNReal.ofReal Y := native_freeCube_foldedBoundary_countMass_le d K ho hy
  have realBound := ENNReal.toReal_mono (ENNReal.mul_ne_top noTop ENNReal.ofReal_ne_top) mass
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal yNonneg] at realBound
  have normalize : N.toReal / Z.toReal =
      isingCorrelation G (fun _ => (K : ℝ)) o x -
        isingCorrelation G (fun _ => (K : ℝ)) o (boxMirror d x) :=
    native_freeCube_folded_noArm_eq_correlation_sub R d K ho hx
  change M.toReal/Z.toReal ≤ _
  calc
    _ ≤ (N.toReal*Y)/Z.toReal := div_le_div_of_nonneg_right realBound ENNReal.toReal_nonneg
    _ = _ := by rw [mul_div_right_comm,normalize]

/-- The weighted sourceless boundary estimate, using the restricted
two-point function of the selected no-arm region. -/
theorem native_freeCube_foldedBoundary_correlation_le (K : ℝ≥0)
    {o x y : BoxVertex R} (ho : (o d).val ≤ R) (hx : (x d).val < R) (hy : (y d).val ≤ R) :
    let G := boxGraph R
    let g (S : Finset (BoxVertex R)) :=
      ENNReal.ofReal (sourceCorrelationOn G (fun _ => Real.tanh (K : ℝ)) (internalEdges G S) o x)
    (∑' n : CurrentOn G Finset.univ 0,
      if o ∈ boxFoldedAway R d n.val ∧ x ∈ boxFoldedAway R d n.val ∧
          y ∉ boxFoldedAway R d n.val
      then currentWeight (fun _ => K) n.val * g (boxFoldedAway R d n.val) else 0).toReal /
      (currentPartition G Finset.univ (fun _ => K) 0).toReal ≤
      (isingCorrelation G (fun _ => (K : ℝ)) o x -
        isingCorrelation G (fun _ => (K : ℝ)) o (boxMirror d x)) *
          isingCorrelation G (fun _ => (K : ℝ)) y (boxMirror d y) := by
  intro G g
  let B (S : Finset (BoxVertex R)) := o ∈ S ∧ x ∈ S ∧ y ∉ S
  have sources (S : Finset (BoxVertex R)) (h : B S) : o ∈ S ∧ x ∈ S := ⟨h.1,h.2.1⟩
  have insertion := native_freeCube_foldedAway_correlation_insertion d (K := fun _ => K) o x B sources
  let scale (v : ℝ≥0∞) := v.toReal / (currentPartition G Finset.univ (fun _ => K) 0).toReal
  let M := currentCountEventMass G Finset.univ (fun _ => K) (twoSource o x)
    (fun n => B (boxFoldedAway R d n))
  have lift := congrArg scale insertion
  suffices remaining : scale M ≤
      (isingCorrelation G (fun _ => (K : ℝ)) o x -
        isingCorrelation G (fun _ => (K : ℝ)) o (boxMirror d x)) *
          isingCorrelation G (fun _ => (K : ℝ)) y (boxMirror d y) by
    refine le_trans (le_of_eq (Eq.trans (congrArg scale ?_) lift)) remaining
    apply tsum_congr
    intro n
    by_cases h : o ∈ boxFoldedAway R d n.val ∧ x ∈ boxFoldedAway R d n.val ∧
        y ∉ boxFoldedAway R d n.val
    · have h' : B (boxFoldedAway R d n.val) := h
      simp only [ite_eq_left h,ite_eq_left h']
      rfl
    · have h' : ¬ B (boxFoldedAway R d n.val) := h
      simp only [ite_eq_right h,ite_eq_right h']
  unfold scale M
  have event (n : BoxBond R → ℕ) : B (boxFoldedAway R d n) ↔
      ¬ boxFoldedArm d n o ∧ ¬ boxFoldedArm d n x ∧ boxFoldedArm d n y := by
    unfold B
    simp only [mem_boxFoldedAway_of_nonright d ho,mem_boxFoldedAway_of_nonright d hx.le,
      mem_boxFoldedAway_of_nonright d hy,not_not]
  have eq : (fun n : BoxBond R → ℕ => B (boxFoldedAway R d n)) =
      (fun n => ¬ boxFoldedArm d n o ∧ ¬ boxFoldedArm d n x ∧ boxFoldedArm d n y) :=
    funext fun n => propext (event n)
  rw [eq]
  exact native_freeCube_foldedBoundary_normalized_le d K ho hx hy

end
end PaperA.Ising.FreeLatticeBox

-/
-- P1 END PaperA.NativeFourDimensionalFoldedBoundary

-- P1 SOURCE PaperA.NativeFourDimensionalFoldedBoundarySum block
/-
module

public import PaperA.NativeFourDimensionalFoldedBoundary

/-! Sum the finite reflected estimates over the oriented bonds of a
clipped left region. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.FreeLatticeBox

noncomputable section
open scoped Classical BigOperators ENNReal NNReal
open PaperA.Cubical PaperA.FK PaperA.Ising PaperA.Ising.Folded PaperA.Relay.Current

local instance (R : ℕ) : DecidableEq (BoxVertex R) :=
  fun _ _ => Classical.propDecidable _
local instance (R : ℕ) : DecidableEq (BoxBond R) :=
  fun _ _ => Classical.propDecidable _

variable {R : ℕ} (d : Axis)

theorem subset_internalEdges {V E : Type*} [Fintype V] [Fintype E]
    (G : Graph V E) {S T : Finset V} (h : S ⊆ T) : internalEdges G S ⊆ internalEdges G T := by
  intro e he
  have pair := (Finset.mem_filter.mp he).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h pair.1,h pair.2⟩

theorem sourceCorrelationOn_mono_support {V E : Type*} [Fintype V] [Fintype E]
    (G : Graph V E) (x : E → ℝ) (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1) {H J : Finset E}
    (h : H ⊆ J) (o v : V) :
    sourceCorrelationOn G x H o v ≤ sourceCorrelationOn G x J o v := by
  let xH (e : E) := if e ∈ H then x e else 0
  let xJ (e : E) := if e ∈ J then x e else 0
  have hH (e : E) : 0 ≤ xH e := by
    unfold xH
    split <;> first | exact (hx e).1 | exact le_rfl
  have hJ (e : E) : xJ e ≤ 1 := by
    unfold xJ
    split <;> first | exact (hx e).2 | exact zero_le_one
  have mono (e : E) : xH e ≤ xJ e := by
    by_cases he : e ∈ H
    · simp [xH,xJ,he,h he]
    · by_cases ej : e ∈ J
      · simpa [xH,xJ,he,ej] using (hx e).1
      · simp [xH,xJ,he,ej]
  have result := sourceCorrelationOn_mono G Finset.univ hH hJ mono o v
  simpa only [sourceCorrelationOn,sourceSumOn_eq_zero_extension,Finset.mem_univ,ite_true,xH,xJ] using result

private theorem sourceCorrelationOn_le_one_support {V E : Type*} [Fintype V] [Fintype E]
    (G : Graph V E) (x : E → ℝ) (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1) (H : Finset E) (o v : V) :
    sourceCorrelationOn G x H o v ≤ 1 := by
  simp only [sourceCorrelationOn,sourceSumOn_eq_zero_extension]
  exact sourceCorrelation_le_one G _
    (fun e => by by_cases h : e ∈ H <;> simp [h,hx e]) o v

/-- The expected restricted two-point function of a clipped no-arm
region, across one oriented exit bond. -/
def foldedClippedBoundaryTerm (K : ℝ≥0) (o x y : BoxVertex R)
    (clip : (BoxBond R → ℕ) → Finset (BoxVertex R)) : ℝ :=
  let G := boxGraph R
  (∑' n : CurrentOn G Finset.univ 0,
    if o ∈ clip n.val ∧ x ∈ clip n.val ∧ boxFoldedArm d n.val y
    then currentWeight (fun _ => K) n.val *
      ENNReal.ofReal (sourceCorrelationOn G (fun _ => Real.tanh (K : ℝ))
        (internalEdges G (clip n.val)) o x)
    else 0).toReal / (currentPartition G Finset.univ (fun _ => K) 0).toReal

theorem native_freeCube_foldedClippedBoundaryTerm_le (K : ℝ≥0)
    {o x y : BoxVertex R} (ho : (o d).val ≤ R) (hx : (x d).val < R) (hy : (y d).val ≤ R)
    (clip : (BoxBond R → ℕ) → Finset (BoxVertex R))
    (sub : ∀ n, clip n ⊆ boxFoldedAway R d n) :
    foldedClippedBoundaryTerm d K o x y clip ≤
      (isingCorrelation (boxGraph R) (fun _ => (K : ℝ)) o x -
        isingCorrelation (boxGraph R) (fun _ => (K : ℝ)) o (boxMirror d x)) *
          isingCorrelation (boxGraph R) (fun _ => (K : ℝ)) y (boxMirror d y) := by
  let G := boxGraph R
  let Z := currentPartition G Finset.univ (fun _ => K) 0
  let C := CurrentOn G Finset.univ (0 : Bits (BoxVertex R))
  let v := fun _ : BoxBond R => Real.tanh (K : ℝ)
  let W (S : Finset (BoxVertex R)) := sourceCorrelationOn G v (internalEdges G S) o x
  let f (n : C) := if o ∈ clip n.val ∧ x ∈ clip n.val ∧ boxFoldedArm d n.val y
    then currentWeight (fun _ => K) n.val * ENNReal.ofReal (W (clip n.val)) else 0
  let g (n : C) := if o ∈ boxFoldedAway R d n.val ∧ x ∈ boxFoldedAway R d n.val ∧
        y ∉ boxFoldedAway R d n.val
    then currentWeight (fun _ => K) n.val * ENNReal.ofReal (W (boxFoldedAway R d n.val)) else 0
  have vRange (e : BoxBond R) : 0 ≤ v e ∧ v e ≤ 1 := by
    refine ⟨?_,(Real.tanh_lt_one _).le⟩
    simpa only [v,maskedTanh,Finset.mem_univ,ite_true] using maskedTanh_nonneg Finset.univ (fun _ => K) e
  have compare : (∑' n, f n) ≤ ∑' n, g n := by
    apply tsum_le_tsum
    intro n
    unfold f
    split
    · rename_i h
      have hy' : y ∉ boxFoldedAway R d n.val :=
        fun hmem => ((mem_boxFoldedAway_of_nonright d hy).mp hmem) h.2.2
      have good : o ∈ boxFoldedAway R d n.val ∧ x ∈ boxFoldedAway R d n.val ∧
          y ∉ boxFoldedAway R d n.val := ⟨sub n.val h.1,sub n.val h.2.1,hy'⟩
      unfold g
      rw [ite_eq_left good]
      have mono : W (clip n.val) ≤ W (boxFoldedAway R d n.val) :=
        sourceCorrelationOn_mono_support G v vRange (subset_internalEdges G (sub n.val)) o x
      gcongr
    · exact bot_le
  have gFinite : (∑' n, g n) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (currentPartition_ne_top G Finset.univ (fun _ => K) 0) ?_
    unfold currentPartition
    apply tsum_le_tsum
    intro n
    unfold g
    split
    · have h : ENNReal.ofReal (W (boxFoldedAway R d n.val)) ≤ 1 := by
        exact (ENNReal.ofReal_le_ofReal (sourceCorrelationOn_le_one_support G v vRange _ o x)).trans_eq ENNReal.ofReal_one
      calc
        _ ≤ currentWeight (fun _ => K) n.val * 1 := by gcongr
        _ = _ := mul_one _
    · exact bot_le
  have real := ENNReal.toReal_mono gFinite compare
  change (∑' n, f n).toReal/Z.toReal ≤ _
  exact (div_le_div_of_nonneg_right real ENNReal.toReal_nonneg).trans
    (native_freeCube_foldedBoundary_correlation_le d K ho hx hy)

/-- Weighted finite boundary sum. The pairs can be the two orientations
of any actual set of bonds staying in the left half. -/
theorem native_freeCube_foldedClippedBoundary_sum_le (K : ℝ≥0) {o : BoxVertex R}
    (ho : (o d).val ≤ R) (F : Finset (BoxVertex R × BoxVertex R))
    (left : ∀ p ∈ F, (p.1 d).val < R ∧ (p.2 d).val ≤ R)
    (c : BoxVertex R × BoxVertex R → ℝ) (cNonneg : ∀ p ∈ F, 0 ≤ c p)
    (clip : (BoxBond R → ℕ) → Finset (BoxVertex R))
    (sub : ∀ n, clip n ⊆ boxFoldedAway R d n) :
    (∑ p ∈ F, c p * foldedClippedBoundaryTerm d K o p.1 p.2 clip) ≤
      ∑ p ∈ F, c p *
        ((isingCorrelation (boxGraph R) (fun _ => (K : ℝ)) o p.1 -
          isingCorrelation (boxGraph R) (fun _ => (K : ℝ)) o (boxMirror d p.1)) *
          isingCorrelation (boxGraph R) (fun _ => (K : ℝ)) p.2 (boxMirror d p.2)) := by
  apply Finset.sum_le_sum
  intro p hp
  exact mul_le_mul_of_nonneg_left
    (native_freeCube_foldedClippedBoundaryTerm_le d K ho (left p hp).1 (left p hp).2 clip sub)
    (cNonneg p hp)

end
end PaperA.Ising.FreeLatticeBox

-/
-- P1 END PaperA.NativeFourDimensionalFoldedBoundarySum

-- P1 SOURCE PaperA.NativeFourDimensionalFoldedCancellation block
/-
module

public import PaperA.IsingFoldedCountTransport
public import PaperA.IsingXiBoxEmbedding
public import Mathlib.Data.Fin.Rev

/-! The exact reflected correlation difference on an actual free
four-dimensional cube, using the central coordinate plane. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.FreeLatticeBox

noncomputable section
open scoped Classical ENNReal NNReal
open PaperA.Cubical PaperA.FK PaperA.Ising.Folded PaperA.Relay.Current

/-- Reflection of one coordinate across the middle site of a free cube. -/
def boxMirror {R : ℕ} (d : Axis) (v : BoxVertex R) : BoxVertex R :=
  fun i => if i = d then Fin.rev (v i) else v i

theorem boxMirror_involutive (R : ℕ) (d : Axis) : Function.Involutive (boxMirror (R := R) d) := by
  intro v
  funext i
  by_cases h : i = d <;> simp [boxMirror,h]

private theorem boxMirror_val {R : ℕ} (d : Axis) (v : BoxVertex R) (i : Axis) :
    (boxMirror d v i).val = if i = d then 2*R-(v i).val else (v i).val := by
  by_cases h : i = d
  · simp only [boxMirror,h,ite_true]
    simp [Fin.rev]
  · simp only [boxMirror,h,ite_false]

@[simp] theorem boxMirror_val_axis {R : ℕ} (d : Axis) (v : BoxVertex R) :
    (boxMirror d v d).val = 2*R-(v d).val := by simp [boxMirror_val]

/-- The reflected bond is oriented in the positive coordinate direction. -/
def boxMirrorBond {R : ℕ} (d : Axis) (e : BoxBond R) : BoxBond R :=
  ⟨(e.val.1, boxMirror d (if e.val.1 = d then (boxGraph R).dst e else (boxGraph R).src e)),by
    rcases e with ⟨⟨j,v⟩,hv⟩
    change (boxMirror d (if j = d then (boxGraph R).dst ⟨(j,v),hv⟩ else v) j).val < 2*R
    by_cases h : j = d
    · simp only [h,ite_true,boxMirror_val_axis,boxGraph_dst_val]
      have bound : 0 < 2*R := by omega
      have hd : 0 < ((boxGraph R).dst ⟨(j,v),hv⟩ d).val := by
        simp [boxGraph_dst_val,h]
      omega
    · simpa only [boxMirror_val,h,ite_false] using hv⟩

private theorem boxMirrorBond_axis {R : ℕ} (d : Axis) (e : BoxBond R) :
    (boxMirrorBond d e).val.1 = e.val.1 := rfl

private theorem boxMirrorBond_src {R : ℕ} (d : Axis) (e : BoxBond R) :
    (boxGraph R).src (boxMirrorBond d e) =
      boxMirror d (if e.val.1 = d then (boxGraph R).dst e else (boxGraph R).src e) := rfl

private theorem boxMirrorBond_dst {R : ℕ} (d : Axis) (e : BoxBond R) :
    (boxGraph R).dst (boxMirrorBond d e) =
      boxMirror d (if e.val.1 = d then (boxGraph R).src e else (boxGraph R).dst e) := by
  funext i
  apply Fin.ext
  rw [boxGraph_dst_val,boxMirrorBond_axis]
  change (((boxGraph R).src (boxMirrorBond d e)) i).val + (if i = e.val.1 then 1 else 0) = _
  rw [boxMirrorBond_src]
  by_cases ha : e.val.1 = d
  · simp only [ha,ite_true,boxMirror_val,boxGraph_src_val,boxGraph_dst_val]
    by_cases hi : i = d
    · subst i
      have h := e.property
      rw [ha] at h
      simp only [ha,ite_true]
      omega
    · simp [hi,ha]
  · simp only [ha,ite_false,boxMirror_val,boxGraph_src_val,boxGraph_dst_val]
    by_cases hi : i = d
    · subst i
      simp [Ne.symm ha]
    · simp [hi]

theorem boxMirrorBond_involutive (R : ℕ) (d : Axis) :
    Function.Involutive (boxMirrorBond (R := R) d) := by
  intro e
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · change (boxGraph R).src (boxMirrorBond d (boxMirrorBond d e)) = (boxGraph R).src e
    rw [boxMirrorBond_src,boxMirrorBond_axis]
    by_cases ha : e.val.1 = d
    · rw [ite_eq_left ha,boxMirrorBond_dst,ite_eq_left ha,boxMirror_involutive]
    · rw [ite_eq_right ha,boxMirrorBond_src,ite_eq_right ha,boxMirror_involutive]

def boxMirrorRelabel (R : ℕ) (d : Axis) : PaperA.Ising.GraphRelabel (boxGraph R) (boxGraph R) where
  vertex := (boxMirror_involutive R d).toPerm _
  edge := (boxMirrorBond_involutive R d).toPerm _
  ends e := by
    change ((boxGraph R).src (boxMirrorBond d e) = boxMirror d ((boxGraph R).src e) ∧
        (boxGraph R).dst (boxMirrorBond d e) = boxMirror d ((boxGraph R).dst e)) ∨
      ((boxGraph R).src (boxMirrorBond d e) = boxMirror d ((boxGraph R).dst e) ∧
        (boxGraph R).dst (boxMirrorBond d e) = boxMirror d ((boxGraph R).src e))
    rw [boxMirrorBond_src,boxMirrorBond_dst]
    by_cases h : e.val.1 = d
    · simp [h]
    · simp [h]

def boxMirrorPlane (R : ℕ) (d : Axis) : Finset (BoxVertex R) :=
  Finset.univ.filter fun v => (v d).val = R

theorem boxMirror_fixes_plane {R : ℕ} (d : Axis) {v : BoxVertex R} (h : v ∈ boxMirrorPlane R d) :
    boxMirror d v = v := by
  have coord := (Finset.mem_filter.mp h).2
  funext i
  apply Fin.ext
  rw [boxMirror_val]
  by_cases hi : i = d
  · subst i
    simp only [ite_true,coord]
    omega
  · simp only [hi,ite_false]

def boxMirrorLeftBonds (R : ℕ) (d : Axis) : Finset (BoxBond R) :=
  Finset.univ.filter fun e => (((boxGraph R).src e) d).val < R ∨ (((boxGraph R).dst e) d).val < R

theorem boxMirrorLeftEndpoints {R : ℕ} {d : Axis} {e : BoxBond R} (h : e ∈ boxMirrorLeftBonds R d) :
    (((boxGraph R).src e) d).val ≤ R ∧ (((boxGraph R).dst e) d).val ≤ R := by
  have h := (Finset.mem_filter.mp h).2
  simp only [boxGraph_src_val,boxGraph_dst_val] at h ⊢
  split at h <;> split <;> omega

theorem boxMirrorLeft_iff_right {R : ℕ} (d : Axis) (e : BoxBond R) :
    (boxMirrorRelabel R d).edge e ∈ boxMirrorLeftBonds R d ↔
      R < (((boxGraph R).src e) d).val ∨ R < (((boxGraph R).dst e) d).val := by
  simp only [boxMirrorLeftBonds,Finset.mem_filter,Finset.mem_univ,true_and]
  change (((boxGraph R).src (boxMirrorBond d e)) d).val < R ∨
      (((boxGraph R).dst (boxMirrorBond d e)) d).val < R ↔ _
  rw [boxMirrorBond_src,boxMirrorBond_dst,boxMirror_val_axis,boxMirror_val_axis]
  have srcBound := (((boxGraph R).src e) d).isLt
  have dstBound := (((boxGraph R).dst e) d).isLt
  by_cases ha : e.val.1 = d <;> simp only [ha,ite_true,ite_false] <;> omega

theorem boxMirrorLeftBonds_disjoint (R : ℕ) (d : Axis) :
    Disjoint (boxMirrorLeftBonds R d)
      ((boxMirrorLeftBonds R d).map (boxMirrorRelabel R d).edge.toEmbedding) := by
  apply Finset.disjoint_left.mpr
  intro e he hm
  let m := (boxMirrorRelabel R d).edge
  have hm' : m.symm e ∈ boxMirrorLeftBonds R d := by
    exact (Finset.mem_map_equiv.mp hm)
  change m e ∈ boxMirrorLeftBonds R d at hm'
  have far := (boxMirrorLeft_iff_right d e).mp hm'
  have bounds := boxMirrorLeftEndpoints he
  omega

private theorem not_reflected_mem_of_exterior {E' : Type*} [Fintype E'] {P : Finset E'}
    {m : Equiv.Perm E'} (e : exteriorBonds P m) : m.symm e.val ∉ P :=
  (Finset.mem_filter.mp e.property).2.2

theorem boxMirror_rightSide (R : ℕ) (d : Axis) :
    FoldedRightSide (restrictedGraph (boxGraph R) (boxMirrorLeftBonds R d))
      (boxMirrorRelabel R d).vertex.toEmbedding
      (restrictedGraph (boxGraph R) (exteriorBonds (boxMirrorLeftBonds R d) (boxMirrorRelabel R d).edge))
      (boxMirrorPlane R d) (fun v => R < (v d).val) := by
  rintro (e | e | e) v w ends hv
  · have hb := boxMirrorLeftEndpoints e.property
    change R < (v d).val at hv
    rcases ends with ⟨h,_⟩ | ⟨_,h⟩
    · change (boxGraph R).src e.val = v at h
      rw [← h] at hv
      omega
    · change (boxGraph R).dst e.val = v at h
      rw [← h] at hv
      omega
  · refine ⟨e,rfl,?_⟩
    have bounds := boxMirrorLeftEndpoints e.property
    have wBound : R ≤ (w d).val := by
      rcases ends with ⟨_,h⟩ | ⟨h,_⟩
      · change boxMirror d ((boxGraph R).dst e.val) = w at h
        rw [← h,boxMirror_val_axis]
        omega
      · change boxMirror d ((boxGraph R).src e.val) = w at h
        rw [← h,boxMirror_val_axis]
        omega
    rcases wBound.lt_or_eq with strict | eq
    · exact Or.inl strict
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ w,eq.symm⟩)
  · have he := not_reflected_mem_of_exterior e
    change ¬ ((boxMirrorRelabel R d).edge e.val ∈ boxMirrorLeftBonds R d) at he
    apply (he ((boxMirrorLeft_iff_right d e.val).mpr ?_)).elim
    rcases ends with ⟨h,_⟩ | ⟨_,h⟩
    · change (boxGraph R).src e.val = v at h
      exact Or.inl (h.symm ▸ hv)
    · change (boxGraph R).dst e.val = v at h
      exact Or.inr (h.symm ▸ hv)

/-- On the original free cube, conditioning the positive folded
current to avoid the middle plane gives the reflected correlation
difference. -/
theorem native_freeCube_folded_noArm_eq_correlation_sub (R : ℕ) (d : Axis)
    (K : ℝ≥0) {o x : BoxVertex R} (ho : (o d).val ≤ R) (hx : (x d).val < R) :
    let G := boxGraph R
    let P := boxMirrorLeftBonds R d
    let m := boxMirrorRelabel R d
    (reflectedCountMass G P m.edge K (PaperA.Ising.twoSource o x)
      (fun q => ¬ foldedPositiveArm (restrictedGraph G P) (boxMirrorPlane R d) q x)).toReal /
        (currentPartition G Finset.univ (fun _ => K) 0).toReal =
      PaperA.Ising.isingCorrelation G (fun _ => (K : ℝ)) o x -
        PaperA.Ising.isingCorrelation G (fun _ => (K : ℝ)) o (boxMirror d x) := by
  apply reflectedCountMass_noArm_eq_correlation_sub (boxGraph R) (boxMirrorLeftBonds R d)
    (boxMirrorRelabel R d) (boxMirrorLeftBonds_disjoint R d) (boxMirrorPlane R d)
    (fun _ => boxMirror_fixes_plane d) (fun v => R < (v d).val) (boxMirror_rightSide R d) K
    (not_lt.mpr ho)
  change R < (boxMirror d x d).val
  rw [boxMirror_val_axis]
  omega

end
end PaperA.Ising.FreeLatticeBox

-/
-- P1 END PaperA.NativeFourDimensionalFoldedCancellation

-- P1 SOURCE PaperA.NativeFourDimensionalFoldedClosedCut block
/-
module

public import PaperA.NativeFourDimensionalFoldedCancellation
public import PaperA.IsingCurrentClosedCutFactorization

/-! The vertices disconnected from the central plane in the reflected
current form a closed set of the original integer current. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.FreeLatticeBox

noncomputable section
open scoped Classical BigOperators ENNReal NNReal
open PaperA.Cubical PaperA.FK PaperA.Ising PaperA.Ising.Folded PaperA.Relay.Current

-- Use the same equality decisions as the generic cut factorization.
local instance (R : ℕ) : DecidableEq (BoxVertex R) := fun _ _ => Classical.propDecidable _
local instance (R : ℕ) : DecidableEq (BoxBond R) := fun _ _ => Classical.propDecidable _

/-- The unfolded no-arm region of the positive folded current. -/
def boxFoldedAway (R : ℕ) (d : Axis) (n : BoxBond R → ℕ) : Finset (BoxVertex R) :=
  let P := boxMirrorLeftBonds R d
  let G := restrictedGraph (boxGraph R) P
  let A := foldedPositiveArm G (boxMirrorPlane R d) (reflectedPairTotals P (boxMirrorRelabel R d).edge n)
  Finset.univ.filter fun v => ¬ A v ∧ ¬ A (boxMirror d v)

variable {R : ℕ} (d : Axis)

abbrev boxFoldedLeftGraph := restrictedGraph (boxGraph R) (boxMirrorLeftBonds R d)
abbrev boxFoldedTotals (n : BoxBond R → ℕ) :=
  reflectedPairTotals (boxMirrorLeftBonds R d) (boxMirrorRelabel R d).edge n
abbrev boxFoldedArm (n : BoxBond R → ℕ) :=
  foldedPositiveArm (boxFoldedLeftGraph (R := R) d) (boxMirrorPlane R d) (boxFoldedTotals d n)

private theorem mem_boxFoldedAway {n : BoxBond R → ℕ} {v : BoxVertex R} :
    v ∈ boxFoldedAway R d n ↔ ¬ boxFoldedArm d n v ∧ ¬ boxFoldedArm d n (boxMirror d v) := by
  simp only [boxFoldedAway,Finset.mem_filter,Finset.mem_univ,true_and]

theorem boxFoldedAway_reflection (n : BoxBond R → ℕ) (v : BoxVertex R) :
    boxMirror d v ∈ boxFoldedAway R d n ↔ v ∈ boxFoldedAway R d n := by
  simp only [mem_boxFoldedAway]
  rw [(boxMirror_involutive R d) v]
  exact and_comm

theorem boxFoldedAway_disjoint_plane (n : BoxBond R → ℕ) :
    Disjoint (boxFoldedAway R d n) (boxMirrorPlane R d) := by
  apply Finset.disjoint_left.mpr
  intro v hv hp
  exact ((mem_boxFoldedAway d).mp hv).1 ⟨v,hp,.refl⟩

private theorem right_no_boxFoldedArm (n : BoxBond R → ℕ) (v : BoxVertex R) (right : R < (v d).val) :
    ¬ boxFoldedArm d n v := by
  rintro ⟨w,hw,path⟩
  have isolated (z : BoxVertex R) (p : Reach (boxFoldedLeftGraph d)
      (commonPositive (boxFoldedTotals d n) Finset.univ Finset.univ) v z) : z = v := by
    induction p with
    | refl => rfl
    | tail _ step ih =>
      obtain ⟨f,_,ends⟩ := step
      have bounds := boxMirrorLeftEndpoints f.property
      rcases ends with ⟨h,_⟩ | ⟨_,h⟩
      · change (boxGraph R).src f.val = _ at h
        rw [← h.trans ih] at right
        omega
      · change (boxGraph R).dst f.val = _ at h
        rw [← h.trans ih] at right
        omega
  have h := isolated w path
  have eq := (Finset.mem_filter.mp hw).2
  rw [h] at eq
  omega

theorem mem_boxFoldedAway_of_nonright {n : BoxBond R → ℕ} {v : BoxVertex R}
    (h : (v d).val ≤ R) : v ∈ boxFoldedAway R d n ↔ ¬ boxFoldedArm d n v := by
  rw [mem_boxFoldedAway]
  refine ⟨And.left,fun absent => ⟨absent,?_⟩⟩
  have strict : (v d).val < R := by
    apply lt_of_le_of_ne h
    intro eq
    exact absent ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩,.refl⟩
  apply right_no_boxFoldedArm d n (boxMirror d v)
  rw [boxMirror_val_axis]
  omega

private theorem left_positive_away_iff (n : BoxBond R → ℕ) (e : boxMirrorLeftBonds R d)
    (pos : 0 < boxFoldedTotals d n e) :
    (boxGraph R).src e.val ∈ boxFoldedAway R d n ↔
      (boxGraph R).dst e.val ∈ boxFoldedAway R d n := by
  have bounds := boxMirrorLeftEndpoints e.property
  have mem : e ∈ commonPositive (boxFoldedTotals d n) Finset.univ Finset.univ := by
    simp [commonPositive,pos]
  let src := (boxGraph R).src e.val
  let dst := (boxGraph R).dst e.val
  have step : Step (boxFoldedLeftGraph d) (commonPositive (boxFoldedTotals d n) Finset.univ Finset.univ) src dst :=
    ⟨e,mem,Or.inl ⟨rfl,rfl⟩⟩
  have arms : boxFoldedArm d n src ↔ boxFoldedArm d n dst := by
    constructor
    · rintro ⟨w,hw,path⟩
      exact ⟨w,hw,(Relation.ReflTransGen.single (step_symm _ _ step)).trans path⟩
    · rintro ⟨w,hw,path⟩
      exact ⟨w,hw,(Relation.ReflTransGen.single step).trans path⟩
  rw [mem_boxFoldedAway_of_nonright d bounds.1,mem_boxFoldedAway_of_nonright d bounds.2]
  exact not_congr arms

private theorem mem_internal_iff {V E : Type*} [Fintype V] [Fintype E]
    (G : Graph V E) (S : Finset V) (e : E) :
    e ∈ internalEdges G S ↔ G.src e ∈ S ∧ G.dst e ∈ S := by
  simp only [internalEdges,Finset.mem_filter,Finset.mem_univ,true_and]

/-- A reflected vertex set disjoint from the plane is closed in the
original current when each positive left folded edge preserves it. -/
theorem boxFolded_closed_of_left (S : Finset (BoxVertex R)) (n : BoxBond R → ℕ)
    (mirrorS : ∀ v, boxMirror d v ∈ S ↔ v ∈ S)
    (disj : Disjoint S (boxMirrorPlane R d))
    (left : ∀ e : boxMirrorLeftBonds R d, 0 < boxFoldedTotals d n e →
      ((boxGraph R).src e.val ∈ S ↔ (boxGraph R).dst e.val ∈ S)) :
    Supported (internalEdges (boxGraph R) S ∪
      internalEdges (boxGraph R) (Finset.univ \ S)) n := by
  intro e he
  let m := (boxMirrorRelabel R d).edge
  by_contra zero
  have pos : 0 < n e := Nat.pos_of_ne_zero zero
  have same : (boxGraph R).src e ∈ S ↔ (boxGraph R).dst e ∈ S := by
    by_cases pe : e ∈ boxMirrorLeftBonds R d
    · exact left ⟨e,pe⟩ (by
        change 0 < n e + n (m e)
        omega)
    · by_cases pm : m e ∈ boxMirrorLeftBonds R d
      · have comp : m (m e) = e := boxMirrorBond_involutive R d e
        have reflPos : 0 < boxFoldedTotals d n ⟨m e,pm⟩ := by
          change 0 < n (m e) + n (m (m e))
          rw [comp]
          omega
        have rel := left ⟨m e,pm⟩ reflPos
        rcases (boxMirrorRelabel R d).ends e with ⟨hs,hd⟩ | ⟨hs,hd⟩
        · change (boxGraph R).src (m e) = boxMirror d ((boxGraph R).src e) at hs
          change (boxGraph R).dst (m e) = boxMirror d ((boxGraph R).dst e) at hd
          rw [hs,hd,mirrorS,mirrorS] at rel
          exact rel
        · change (boxGraph R).src (m e) = boxMirror d ((boxGraph R).dst e) at hs
          change (boxGraph R).dst (m e) = boxMirror d ((boxGraph R).src e) at hd
          rw [hs,hd,mirrorS,mirrorS] at rel
          exact rel.symm
      · have left : ¬ ((((boxGraph R).src e) d).val < R ∨ (((boxGraph R).dst e) d).val < R) :=
          fun h => pe (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
        have right := fun h => pm ((boxMirrorLeft_iff_right d e).mpr h)
        have hs : (boxGraph R).src e ∈ boxMirrorPlane R d := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
          exact le_antisymm (not_lt.mp fun h => right (Or.inl h))
            (not_lt.mp fun h => left (Or.inl h))
        have hd : (boxGraph R).dst e ∈ boxMirrorPlane R d := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
          exact le_antisymm (not_lt.mp fun h => right (Or.inr h))
            (not_lt.mp fun h => left (Or.inr h))
        have hdisj := Finset.disjoint_left.mp disj
        exact iff_of_false (fun h => hdisj h hs) (fun h => hdisj h hd)
  apply he
  by_cases src : (boxGraph R).src e ∈ S
  · exact Finset.mem_union.mpr (Or.inl ((mem_internal_iff (boxGraph R) S e).mpr ⟨src,same.mp src⟩))
  · have dst : (boxGraph R).dst e ∉ S := fun h => src (same.mpr h)
    exact Finset.mem_union.mpr (Or.inr ((mem_internal_iff (boxGraph R) (Finset.univ \ S) e).mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,src⟩,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,dst⟩⟩))

/-- An occupied bond cannot cross the boundary of the unfolded
no-arm region. -/
theorem boxFoldedAway_closed (n : BoxBond R → ℕ) :
    Supported (internalEdges (boxGraph R) (boxFoldedAway R d n) ∪
      internalEdges (boxGraph R) (Finset.univ \ boxFoldedAway R d n)) n :=
  boxFolded_closed_of_left d _ n (boxFoldedAway_reflection d n)
    (boxFoldedAway_disjoint_plane d n) (left_positive_away_iff d n)

theorem closedCut_edge_sameRegion (G : Graph (BoxVertex R) (BoxBond R))
    (S : Finset (BoxVertex R)) {n : BoxBond R → ℕ}
    (support : Supported (internalEdges G S ∪ internalEdges G (Finset.univ \ S)) n)
    {e : BoxBond R} (pos : 0 < n e) :
    G.src e ∈ S ↔ G.dst e ∈ S := by
  have he : e ∈ internalEdges G S ∪ internalEdges G (Finset.univ \ S) :=
    Classical.byContradiction fun h => pos.ne' (support e h)
  rcases Finset.mem_union.mp he with hi | hj
  · have ends := (mem_internal_iff G S e).mp hi
    exact iff_of_true ends.1 ends.2
  · have ends := (mem_internal_iff G (Finset.univ \ S) e).mp hj
    exact iff_of_false (Finset.mem_sdiff.mp ends.1).2 (Finset.mem_sdiff.mp ends.2).2

theorem leftFolded_edge_sameRegion (S : Finset (BoxVertex R))
    (mirrorS : ∀ v, boxMirror d v ∈ S ↔ v ∈ S)
    {n : BoxBond R → ℕ}
    (support : Supported (internalEdges (boxGraph R) S ∪
      internalEdges (boxGraph R) (Finset.univ \ S)) n)
    (e : boxMirrorLeftBonds R d) (pos : 0 < boxFoldedTotals d n e) :
    (boxGraph R).src e.val ∈ S ↔ (boxGraph R).dst e.val ∈ S := by
  let m := (boxMirrorRelabel R d).edge
  have pairPos : 0 < n e.val ∨ 0 < n (m e.val) := by
    change 0 < n e.val + n (m e.val) at pos
    omega
  rcases pairPos with left | right
  · exact closedCut_edge_sameRegion (boxGraph R) S support left
  · have ends := closedCut_edge_sameRegion (boxGraph R) S support right
    rcases (boxMirrorRelabel R d).ends e.val with ⟨hs,hd⟩ | ⟨hs,hd⟩
    · change (boxGraph R).src (m e.val) = boxMirror d ((boxGraph R).src e.val) at hs
      change (boxGraph R).dst (m e.val) = boxMirror d ((boxGraph R).dst e.val) at hd
      rwa [hs,hd,mirrorS,mirrorS] at ends
    · change (boxGraph R).src (m e.val) = boxMirror d ((boxGraph R).dst e.val) at hs
      change (boxGraph R).dst (m e.val) = boxMirror d ((boxGraph R).src e.val) at hd
      rw [hs,hd,mirrorS,mirrorS] at ends
      exact ends.symm

theorem boxFolded_pairTotals_restrictInside (S : Finset (BoxVertex R))
    (mirrorS : ∀ v, boxMirror d v ∈ S ↔ v ∈ S)
    (n : BoxBond R → ℕ) (e : boxMirrorLeftBonds R d)
    (hs : (boxGraph R).src e.val ∈ S) (hd : (boxGraph R).dst e.val ∈ S) :
    boxFoldedTotals d (restrictCounts (internalEdges (boxGraph R) S) n) e =
      boxFoldedTotals d n e := by
  let J := internalEdges (boxGraph R) S
  let m := (boxMirrorRelabel R d).edge
  have h₁ : e.val ∈ J := (mem_internal_iff (boxGraph R) _ _).mpr ⟨hs,hd⟩
  have h₂ : m e.val ∈ J := by
    apply (mem_internal_iff (boxGraph R) _ _).mpr
    rcases (boxMirrorRelabel R d).ends e.val with ⟨a,b⟩ | ⟨a,b⟩
    · change (boxGraph R).src (m e.val) = boxMirror d ((boxGraph R).src e.val) at a
      change (boxGraph R).dst (m e.val) = boxMirror d ((boxGraph R).dst e.val) at b
      rw [a,b]
      exact ⟨(mirrorS _).mpr hs,(mirrorS _).mpr hd⟩
    · change (boxGraph R).src (m e.val) = boxMirror d ((boxGraph R).dst e.val) at a
      change (boxGraph R).dst (m e.val) = boxMirror d ((boxGraph R).src e.val) at b
      rw [a,b]
      exact ⟨(mirrorS _).mpr hd,(mirrorS _).mpr hs⟩
  change restrictCounts J n e.val + restrictCounts J n (m e.val) = n e.val + n (m e.val)
  simp only [restrictCounts,ite_eq_left h₁,ite_eq_left h₂]

private theorem outside_pairTotals_unchanged (S : Finset (BoxVertex R))
    (mirrorS : ∀ v, boxMirror d v ∈ S ↔ v ∈ S)
    (n : BoxBond R → ℕ) (e : boxMirrorLeftBonds R d)
    (hs : (boxGraph R).src e.val ∉ S) (hd : (boxGraph R).dst e.val ∉ S) :
    boxFoldedTotals d (restrictCounts (internalEdges (boxGraph R) (Finset.univ \ S)) n) e =
      boxFoldedTotals d n e :=
  boxFolded_pairTotals_restrictInside d (Finset.univ \ S)
    (fun v => by simpa only [Finset.mem_sdiff,Finset.mem_univ,true_and] using not_congr (mirrorS v))
    n e (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hs⟩) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hd⟩)

/-- Under closure of a reflection-invariant cut disjoint from the
plane, deleting its inside currents leaves every folded plane-arm
event unchanged. -/
theorem boxFoldedArm_restrictOutside_iff (S : Finset (BoxVertex R))
    (mirrorS : ∀ v, boxMirror d v ∈ S ↔ v ∈ S) (disj : Disjoint S (boxMirrorPlane R d))
    {n : BoxBond R → ℕ}
    (support : Supported (internalEdges (boxGraph R) S ∪
      internalEdges (boxGraph R) (Finset.univ \ S)) n)
    (u : BoxVertex R) :
    boxFoldedArm d (restrictCounts (internalEdges (boxGraph R) (Finset.univ \ S)) n) u ↔ boxFoldedArm d n u := by
  let J := internalEdges (boxGraph R) (Finset.univ \ S)
  let P := boxMirrorLeftBonds R d
  let q := boxFoldedTotals d n
  let q' := boxFoldedTotals d (restrictCounts J n)
  let A := commonPositive q Finset.univ Finset.univ
  let A' := commonPositive q' Finset.univ Finset.univ
  have inside (e : P) (he : e ∈ A) :
      (boxGraph R).src e.val ∈ S ↔ (boxGraph R).dst e.val ∈ S :=
    leftFolded_edge_sameRegion d S mirrorS support e (Finset.mem_filter.mp he).2
  constructor
  · rintro ⟨v,hv,path⟩
    refine ⟨v,hv,reach_mono _ ?_ path⟩
    intro e he
    have le (f : BoxBond R) : restrictCounts J n f ≤ n f := by
      unfold restrictCounts
      split <;> omega
    have pair : q' e ≤ q e := Nat.add_le_add (le e.val) (le ((boxMirrorRelabel R d).edge e.val))
    have p : 0 < q e := ((Finset.mem_filter.mp he).2).trans_le pair
    simpa [commonPositive] using p
  · rintro ⟨v,hv,path⟩
    have base (w : BoxVertex R) (p : Reach (boxFoldedLeftGraph d) A u w) : w ∈ S ↔ u ∈ S := by
      induction p with
      | refl => exact Iff.rfl
      | tail _ step ih =>
        obtain ⟨e,he,ends⟩ := step
        have h := inside e he
        rcases ends with ⟨a,b⟩ | ⟨a,b⟩
        · change (boxGraph R).src e.val = _ at a
          change (boxGraph R).dst e.val = _ at b
          rw [a,b] at h
          exact h.symm.trans ih
        · change (boxGraph R).src e.val = _ at a
          change (boxGraph R).dst e.val = _ at b
          rw [a,b] at h
          exact h.trans ih
    have uOut : u ∉ S :=
      fun h => Finset.disjoint_left.mp disj ((base v path).mpr h) hv
    have lifted (w : BoxVertex R) (p : Reach (boxFoldedLeftGraph d) A u w) :
        w ∉ S ∧ Reach (boxFoldedLeftGraph d) A' u w := by
      induction p with
      | refl => exact ⟨uOut,.refl⟩
      | tail _ step ih =>
        obtain ⟨e,he,ends⟩ := step
        have hs := inside e he
        have out : (boxGraph R).src e.val ∉ S ∧ (boxGraph R).dst e.val ∉ S := by
          rcases ends with ⟨a,_⟩ | ⟨_,b⟩
          · change (boxGraph R).src e.val = _ at a
            have src : (boxGraph R).src e.val ∉ S := fun h => ih.1 (a ▸ h)
            exact ⟨src,fun h => src (hs.mpr h)⟩
          · change (boxGraph R).dst e.val = _ at b
            have dst : (boxGraph R).dst e.val ∉ S := fun h => ih.1 (b ▸ h)
            exact ⟨fun h => dst (hs.mp h),dst⟩
        have eq : q' e = q e := outside_pairTotals_unchanged d S mirrorS n e out.1 out.2
        have hq : 0 < q' e := eq.symm ▸ (Finset.mem_filter.mp he).2
        have he' : e ∈ A' := by simp [A',commonPositive,hq]
        refine ⟨?_,ih.2.tail ⟨e,he',ends⟩⟩
        rcases ends with ⟨_,b⟩ | ⟨a,_⟩
        · change (boxGraph R).dst e.val = _ at b
          exact fun h => out.2 (b.symm ▸ h)
        · change (boxGraph R).src e.val = _ at a
          exact fun h => out.1 (a.symm ▸ h)
    exact ⟨v,hv,(lifted v path).2⟩

theorem boxFoldedAway_restrictOutside (S : Finset (BoxVertex R))
    (mirrorS : ∀ v, boxMirror d v ∈ S ↔ v ∈ S) (disj : Disjoint S (boxMirrorPlane R d))
    {n : BoxBond R → ℕ}
    (support : Supported (internalEdges (boxGraph R) S ∪
      internalEdges (boxGraph R) (Finset.univ \ S)) n) :
    boxFoldedAway R d (restrictCounts (internalEdges (boxGraph R) (Finset.univ \ S)) n) =
      boxFoldedAway R d n := by
  ext v
  simp only [mem_boxFoldedAway,boxFoldedArm_restrictOutside_iff d S mirrorS disj support]

private theorem native_freeCube_foldedAway_mass_eq_closed (S : Finset (BoxVertex R))
    (mirrorS : ∀ v, boxMirror d v ∈ S ↔ v ∈ S) (disj : Disjoint S (boxMirrorPlane R d))
    (K : BoxBond R → ℝ≥0) (a : Bits (BoxVertex R)) :
    let G := boxGraph R
    let I := internalEdges G S
    let J := internalEdges G (Finset.univ \ S)
    currentCountEventMass G Finset.univ K a (fun n => boxFoldedAway R d n = S) =
      currentCountEventMass G (I ∪ J) K a (fun n => boxFoldedAway R d (restrictCounts J n) = S) := by
  intro G I J
  unfold currentCountEventMass
  let T : Set (CurrentOn G Finset.univ a) := {n | Supported (I ∪ J) n.val}
  let W (n : CurrentOn G Finset.univ a) : ℝ≥0∞ :=
    @ite ℝ≥0∞ (boxFoldedAway R d n.val = S) (Classical.propDecidable _) (currentWeight K n.val) 0
  let i : CurrentOn G (I ∪ J) a ≃ T :=
    { toFun := fun n => ⟨⟨n.val,(fun e h => (h (Finset.mem_univ e)).elim),n.property.2⟩,n.property.1⟩
      invFun := fun n => ⟨n.val.val,n.property,n.val.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    (∑' n, W n) = ∑' n : T, W n.val := by
      rw [tsum_subtype]
      apply tsum_congr
      intro n
      by_cases h : boxFoldedAway R d n.val = S
      · have support : n ∈ T := by
          have s := boxFoldedAway_closed d n.val
          rw [h] at s
          exact s
        rw [Set.indicator_of_mem support]
      · by_cases ht : n ∈ T
        · rw [Set.indicator_of_mem ht]
        · rw [Set.indicator_of_notMem ht]
          exact ite_eq_right h
    _ = ∑' n : CurrentOn G (I ∪ J) a,
          @ite ℝ≥0∞ (boxFoldedAway R d (restrictCounts J n.val) = S) (Classical.propDecidable _)
            (currentWeight K n.val) 0 := by
      rw [← i.tsum_eq]
      apply tsum_congr
      intro n
      change (@ite ℝ≥0∞ (boxFoldedAway R d n.val = S) (Classical.propDecidable _) (currentWeight K n.val) 0) = _
      have eq := boxFoldedAway_restrictOutside d S mirrorS disj n.property.1
      by_cases h : boxFoldedAway R d n.val = S
      · have yes : boxFoldedAway R d (restrictCounts J n.val) = S := eq.trans h
        simp only [ite_eq_left h,ite_eq_left yes]
      · have no : boxFoldedAway R d (restrictCounts J n.val) ≠ S := fun hy => h (eq.symm.trans hy)
        simp only [ite_eq_right h,ite_eq_right no]

/-- The factorization on the event that the unfolded region is S.
Only the exterior factor retains this event. -/
theorem native_freeCube_foldedAway_mass_factor (S : Finset (BoxVertex R))
    (mirrorS : ∀ v, boxMirror d v ∈ S ↔ v ∈ S) (disj : Disjoint S (boxMirrorPlane R d))
    (K : BoxBond R → ℝ≥0) (a : Bits (BoxVertex R)) :
    let G := boxGraph R
    let I := internalEdges G S
    let J := internalEdges G (Finset.univ \ S)
    currentCountEventMass G Finset.univ K a (fun n => boxFoldedAway R d n = S) =
      currentPartition G I K (restrictSources S a) *
        currentCountEventMass G J K (restrictSources (Finset.univ \ S) a)
          (fun n => boxFoldedAway R d n = S) := by
  intro G I J
  exact (native_freeCube_foldedAway_mass_eq_closed d S mirrorS disj K a).trans
    (closedCutCountMass_factor G S a K (fun n => boxFoldedAway R d n = S))

/-- Source replacement on the actual event that the unfolded set is
S, with both sources inside S. -/
theorem native_freeCube_foldedAway_mass_replace_sources (S : Finset (BoxVertex R))
    (mirrorS : ∀ v, boxMirror d v ∈ S ↔ v ∈ S) (disj : Disjoint S (boxMirrorPlane R d))
    (K : BoxBond R → ℝ≥0) {o x : BoxVertex R} (ho : o ∈ S) (hx : x ∈ S) :
    let G := boxGraph R
    let I := internalEdges G S
    let M (a : Bits (BoxVertex R)) := currentCountEventMass G Finset.univ K a (fun n => boxFoldedAway R d n = S)
    M 0 * currentPartition G I K (twoSource o x) = M (twoSource o x) * currentPartition G I K 0 := by
  intro G I M
  dsimp only [M]
  rw [native_freeCube_foldedAway_mass_eq_closed d S mirrorS disj K 0,
    native_freeCube_foldedAway_mass_eq_closed d S mirrorS disj K (twoSource o x)]
  exact closedCutCountMass_replace_interior_sources G S K (fun n => boxFoldedAway R d n = S) ho hx


/-- The probability of a positive folded arm under the sourceless
current is exactly the correlation to the reflected site. -/
theorem native_freeCube_folded_arm_eq_correlation (d : Axis) (K : ℝ≥0)
    {x : BoxVertex R} (hx : (x d).val < R) :
    let G := boxGraph R
    let P := boxMirrorLeftBonds R d
    let m := boxMirrorRelabel R d
    (currentCountEventMass G Finset.univ (fun _ => K) 0 (fun n =>
        foldedPositiveArm (restrictedGraph G P) (boxMirrorPlane R d) (reflectedPairTotals P m.edge n) x)).toReal /
      (currentPartition G Finset.univ (fun _ => K) 0).toReal =
        isingCorrelation G (fun _ => (K : ℝ)) x (boxMirror d x) := by
  intro G P m
  let A (n : BoxBond R → ℕ) := boxFoldedArm d n x
  let M := currentCountEventMass G Finset.univ (fun _ => K) 0 A
  let N := currentCountEventMass G Finset.univ (fun _ => K) 0 (fun n => ¬ A n)
  let Z := currentPartition G Finset.univ (fun _ => K) 0
  let C := ∏ _e : BoxBond R, Real.cosh (K : ℝ)
  let X := fun _ : BoxBond R => Real.tanh (K : ℝ)
  have diagonalSource : twoSource x x = 0 := by
    unfold twoSource
    exact ZModModule.add_self _
  have xNonneg (e : BoxBond R) : 0 ≤ X e := by
    simpa only [X,maskedTanh,Finset.mem_univ,ite_true] using maskedTanh_nonneg Finset.univ (fun _ => K) e
  have zReal : 0 < C*sourceSum G X 0 :=
    mul_pos (Finset.prod_pos fun _ _ => Real.cosh_pos _) (sourceSum_zero_pos G X xNonneg)
  have zEq : Z = ENNReal.ofReal (C*sourceSum G X 0) :=
    currentPartition_univ_eq_cosh_sourceSum G (fun _ => K) 0
  have zFin : Z ≠ ⊤ := by rw [zEq]; exact ENNReal.ofReal_ne_top
  have zPos : 0 < Z.toReal := by rw [zEq,ENNReal.toReal_ofReal zReal.le]; exact zReal
  have diagonal : isingCorrelation G (fun _ => (K : ℝ)) x x = 1 := by
    rw [isingCorrelation_eq_source G (fun _ => (K : ℝ)) (fun _ => K.property),
      sourceCorrelation,diagonalSource]
    exact div_self (sourceSum_zero_pos G X xNonneg).ne'
  have miss := native_freeCube_folded_noArm_eq_correlation_sub R d K hx.le hx (o := x)
  dsimp only at miss
  rw [diagonalSource,diagonal] at miss
  have missed : N.toReal/Z.toReal = 1-isingCorrelation G (fun _ => (K : ℝ)) x (boxMirror d x) := miss
  have total : M+N = Z := by
    unfold M N Z currentCountEventMass currentPartition
    rw [← tsum_add]
    apply tsum_congr
    intro n
    by_cases h : A n.val <;> simp [h]
  have finiteM : M ≠ ⊤ := ne_top_of_le_ne_top zFin (le_add_right le_rfl |>.trans_eq total)
  have finiteN : N ≠ ⊤ := ne_top_of_le_ne_top zFin (le_add_left le_rfl |>.trans_eq total)
  have totalR := congrArg ENNReal.toReal total
  rw [ENNReal.toReal_add finiteM finiteN] at totalR
  have ratios : M.toReal/Z.toReal + N.toReal/Z.toReal = 1 := by
    rw [← add_div,totalR,div_self zPos.ne']
  change M.toReal/Z.toReal = _
  linarith only [ratios,missed]

end
end PaperA.Ising.FreeLatticeBox
-/
-- P1 END PaperA.NativeFourDimensionalFoldedClosedCut

-- P1 SOURCE PaperA.NativeFourDimensionalFoldedCluster block
/-
module

public import PaperA.NativeFourDimensionalFoldedClosedCut

/-! The reflected union of the component of a specified root and its
mirror is an actual closed cut when the component avoids the plane. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.FreeLatticeBox

noncomputable section
open scoped Classical BigOperators ENNReal NNReal
open PaperA.Cubical PaperA.FK PaperA.Ising PaperA.Ising.Folded PaperA.Relay.Current

local instance clusterVertexDecidableEq (R : ℕ) : DecidableEq (BoxVertex R) := fun _ _ => Classical.propDecidable _
local instance clusterBondDecidableEq (R : ℕ) : DecidableEq (BoxBond R) := fun _ _ => Classical.propDecidable _

variable {R : ℕ} (d : Axis)

abbrev boxFoldedSupport (n : BoxBond R → ℕ) :=
  commonPositive (boxFoldedTotals d n) Finset.univ Finset.univ

/-- The unfolded component of the root. Both the component on the left
and its reflected image are included. -/
def boxFoldedRootCluster (n : BoxBond R → ℕ) (o : BoxVertex R) : Finset (BoxVertex R) :=
  Finset.univ.filter fun v =>
    Reach (boxFoldedLeftGraph d) (boxFoldedSupport d n) o v ∨
      Reach (boxFoldedLeftGraph d) (boxFoldedSupport d n) o (boxMirror d v)

theorem mem_boxFoldedRootCluster {n : BoxBond R → ℕ} {o v : BoxVertex R} :
    v ∈ boxFoldedRootCluster d n o ↔
      Reach (boxFoldedLeftGraph d) (boxFoldedSupport d n) o v ∨
        Reach (boxFoldedLeftGraph d) (boxFoldedSupport d n) o (boxMirror d v) := by
  simp only [boxFoldedRootCluster,Finset.mem_filter,Finset.mem_univ,true_and]

theorem root_mem_boxFoldedRootCluster (n : BoxBond R → ℕ) (o : BoxVertex R) :
    o ∈ boxFoldedRootCluster d n o :=
  (mem_boxFoldedRootCluster d).mpr (Or.inl .refl)

theorem boxFoldedRootCluster_reflection (n : BoxBond R → ℕ) (o v : BoxVertex R) :
    boxMirror d v ∈ boxFoldedRootCluster d n o ↔ v ∈ boxFoldedRootCluster d n o := by
  simp only [mem_boxFoldedRootCluster]
  rw [(boxMirror_involutive R d) v]
  exact or_comm

theorem boxFoldedRootCluster_disjoint_plane {n : BoxBond R → ℕ} {o : BoxVertex R}
    (noArm : ¬ boxFoldedArm d n o) :
    Disjoint (boxFoldedRootCluster d n o) (boxMirrorPlane R d) := by
  apply Finset.disjoint_left.mpr
  intro v hv hp
  have reached := (mem_boxFoldedRootCluster d).mp hv
  rw [boxMirror_fixes_plane d hp] at reached
  exact noArm ⟨v,hp,reached.elim id id⟩

private theorem foldedReach_nonright {n : BoxBond R → ℕ} {o v : BoxVertex R}
    (ho : (o d).val ≤ R) (path : Reach (boxFoldedLeftGraph d) (boxFoldedSupport d n) o v) :
    (v d).val ≤ R := by
  induction path with
  | refl => exact ho
  | tail _ step _ =>
    obtain ⟨e,_,h⟩ := step
    have bounds := boxMirrorLeftEndpoints e.property
    rcases h with ⟨_,he⟩ | ⟨he,_⟩
    · exact he ▸ bounds.2
    · exact he ▸ bounds.1

theorem mem_boxFoldedRootCluster_iff_reach {n : BoxBond R → ℕ} {o v : BoxVertex R}
    (ho : (o d).val ≤ R) (hv : (v d).val ≤ R) :
    v ∈ boxFoldedRootCluster d n o ↔ Reach (boxFoldedLeftGraph d) (boxFoldedSupport d n) o v := by
  rw [mem_boxFoldedRootCluster d]
  refine ⟨fun h => h.elim id ?_,Or.inl⟩
  intro reflected
  have bound := foldedReach_nonright d ho reflected
  rw [boxMirror_val_axis] at bound
  have onPlane : (v d).val = R := by omega
  have mem : v ∈ boxMirrorPlane R d := Finset.mem_filter.mpr ⟨Finset.mem_univ _,onPlane⟩
  rwa [boxMirror_fixes_plane d mem] at reflected

theorem boxFoldedRootCluster_closed {n : BoxBond R → ℕ} {o : BoxVertex R}
    (ho : (o d).val ≤ R) (noArm : ¬ boxFoldedArm d n o) :
    let S := boxFoldedRootCluster d n o
    Supported (internalEdges (boxGraph R) S ∪ internalEdges (boxGraph R) (Finset.univ \ S)) n := by
  intro S
  apply boxFolded_closed_of_left d S n (boxFoldedRootCluster_reflection d n o)
    (boxFoldedRootCluster_disjoint_plane d noArm)
  intro e he
  have bounds := boxMirrorLeftEndpoints e.property
  have mem : e ∈ boxFoldedSupport d n := by simpa [commonPositive] using he
  let src := (boxGraph R).src e.val
  let dst := (boxGraph R).dst e.val
  have step : Step (boxFoldedLeftGraph d) (boxFoldedSupport d n) src dst :=
    ⟨e,mem,Or.inl ⟨rfl,rfl⟩⟩
  rw [mem_boxFoldedRootCluster_iff_reach d ho bounds.1,
    mem_boxFoldedRootCluster_iff_reach d ho bounds.2]
  exact ⟨fun h => h.tail step,fun h => h.tail (step_symm _ _ step)⟩

private theorem foldedReach_sameRegion (S : Finset (BoxVertex R))
    (mirrorS : ∀ v, boxMirror d v ∈ S ↔ v ∈ S)
    {n : BoxBond R → ℕ}
    (support : Supported (internalEdges (boxGraph R) S ∪ internalEdges (boxGraph R) (Finset.univ \ S)) n)
    {o v : BoxVertex R} (p : Reach (boxFoldedLeftGraph d) (boxFoldedSupport d n) o v) :
    v ∈ S ↔ o ∈ S := by
  induction p with
  | refl => exact Iff.rfl
  | tail _ step ih =>
    obtain ⟨e,he,ends⟩ := step
    have h := leftFolded_edge_sameRegion d S mirrorS support e (Finset.mem_filter.mp he).2
    rcases ends with ⟨a,b⟩ | ⟨a,b⟩
    · change (boxGraph R).src e.val = _ at a
      change (boxGraph R).dst e.val = _ at b
      rw [a,b] at h
      exact h.symm.trans ih
    · change (boxGraph R).src e.val = _ at a
      change (boxGraph R).dst e.val = _ at b
      rw [a,b] at h
      exact h.trans ih

theorem no_boxFoldedArm_of_mem_closed (S : Finset (BoxVertex R))
    (mirrorS : ∀ v, boxMirror d v ∈ S ↔ v ∈ S) (disj : Disjoint S (boxMirrorPlane R d))
    {n : BoxBond R → ℕ}
    (support : Supported (internalEdges (boxGraph R) S ∪ internalEdges (boxGraph R) (Finset.univ \ S)) n)
    {u : BoxVertex R} (hu : u ∈ S) : ¬ boxFoldedArm d n u := by
  rintro ⟨v,hv,p⟩
  exact Finset.disjoint_left.mp disj ((foldedReach_sameRegion d S mirrorS support p).mpr hu) hv

private theorem foldedReach_restrictInside_iff (S : Finset (BoxVertex R))
    (mirrorS : ∀ v, boxMirror d v ∈ S ↔ v ∈ S) {n : BoxBond R → ℕ}
    (support : Supported (internalEdges (boxGraph R) S ∪ internalEdges (boxGraph R) (Finset.univ \ S)) n)
    {o : BoxVertex R} (ho : o ∈ S) (v : BoxVertex R) :
    Reach (boxFoldedLeftGraph d) (boxFoldedSupport d (restrictCounts (internalEdges (boxGraph R) S) n)) o v ↔
      Reach (boxFoldedLeftGraph d) (boxFoldedSupport d n) o v := by
  let I := internalEdges (boxGraph R) S
  let A := boxFoldedSupport d n
  let A' := boxFoldedSupport d (restrictCounts I n)
  constructor
  · apply reach_mono _
    intro e he
    have le (f : BoxBond R) : restrictCounts I n f ≤ n f := by
      unfold restrictCounts
      split <;> omega
    have pair : boxFoldedTotals d (restrictCounts I n) e ≤ boxFoldedTotals d n e :=
      Nat.add_le_add (le e.val) (le ((boxMirrorRelabel R d).edge e.val))
    have p := ((Finset.mem_filter.mp he).2).trans_le pair
    simpa [commonPositive] using p
  · intro p
    have lifted (w : BoxVertex R) (p : Reach (boxFoldedLeftGraph d) A o w) :
        w ∈ S ∧ Reach (boxFoldedLeftGraph d) A' o w := by
      induction p with
      | refl => exact ⟨ho,.refl⟩
      | tail _ step ih =>
        obtain ⟨e,he,ends⟩ := step
        have both : (boxGraph R).src e.val ∈ S ∧ (boxGraph R).dst e.val ∈ S := by
          have same := leftFolded_edge_sameRegion d S mirrorS support e (Finset.mem_filter.mp he).2
          rcases ends with ⟨a,_⟩ | ⟨_,b⟩
          · change (boxGraph R).src e.val = _ at a
            have src : (boxGraph R).src e.val ∈ S := a.symm ▸ ih.1
            exact ⟨src,same.mp src⟩
          · change (boxGraph R).dst e.val = _ at b
            have dst : (boxGraph R).dst e.val ∈ S := b.symm ▸ ih.1
            exact ⟨same.mpr dst,dst⟩
        have eq := boxFolded_pairTotals_restrictInside d S mirrorS n e both.1 both.2
        have pos : 0 < boxFoldedTotals d (restrictCounts I n) e :=
          eq.symm ▸ (Finset.mem_filter.mp he).2
        have he' : e ∈ A' := by simpa [A',commonPositive] using pos
        refine ⟨?_,ih.2.tail ⟨e,he',ends⟩⟩
        rcases ends with ⟨_,b⟩ | ⟨a,_⟩
        · change (boxGraph R).dst e.val = _ at b
          exact b ▸ both.2
        · change (boxGraph R).src e.val = _ at a
          exact a ▸ both.1
    exact (lifted v p).2

theorem boxFoldedRootCluster_restrictInside (S : Finset (BoxVertex R))
    (mirrorS : ∀ v, boxMirror d v ∈ S ↔ v ∈ S)
    {n : BoxBond R → ℕ}
    (support : Supported (internalEdges (boxGraph R) S ∪ internalEdges (boxGraph R) (Finset.univ \ S)) n)
    {o : BoxVertex R} (ho : o ∈ S) :
    boxFoldedRootCluster d (restrictCounts (internalEdges (boxGraph R) S) n) o =
      boxFoldedRootCluster d n o := by
  ext v
  simp only [mem_boxFoldedRootCluster,foldedReach_restrictInside_iff d S mirrorS support ho]

/-- The two sources of an ordinary current cannot lie on opposite
sides of a closed cut. -/
theorem second_source_mem_closed (S : Finset (BoxVertex R)) {n : BoxBond R → ℕ}
    (support : Supported (internalEdges (boxGraph R) S ∪ internalEdges (boxGraph R) (Finset.univ \ S)) n)
    {o x : BoxVertex R} (ho : o ∈ S)
    (charge : multiplicityBoundary (boxGraph R) n = twoSource o x) : x ∈ S := by
  have path : Reach (boxGraph R) (parity n) o x :=
    reach_of_boundary ((boundary_parity (boxGraph R) n).trans charge)
  clear charge
  induction path with
  | refl => exact ho
  | tail _ step ih =>
    obtain ⟨e,he,ends⟩ := step
    have even := mem_parity.mp he
    have positive : 0 < n e := by omega
    have same := closedCut_edge_sameRegion (boxGraph R) S support positive
    rcases ends with ⟨a,b⟩ | ⟨a,b⟩
    · rw [a,b] at same
      exact same.mp ih
    · rw [a,b] at same
      exact same.mpr ih

end
end PaperA.Ising.FreeLatticeBox

-/
-- P1 END PaperA.NativeFourDimensionalFoldedCluster

-- P1 SOURCE PaperA.NativeFourDimensionalFoldedClusterFactor block
/-
module

public import PaperA.NativeFourDimensionalFoldedCluster
public import PaperA.NativeFourDimensionalFoldedExteriorArm

/-! Localize the two-source current on the reflected cluster of the
first source. The cluster event is carried by the inside counts,
whereas the plane arm is carried by the outside counts. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.FreeLatticeBox

noncomputable section
open scoped Classical ENNReal NNReal
open PaperA.Cubical PaperA.FK PaperA.Ising PaperA.Ising.Folded PaperA.Relay.Current

local instance clusterfactorVertexDecidableEq (R : ℕ) : DecidableEq (BoxVertex R) := fun _ _ => Classical.propDecidable _
local instance clusterfactorBondDecidableEq (R : ℕ) : DecidableEq (BoxBond R) := fun _ _ => Classical.propDecidable _

variable {R : ℕ} (d : Axis)

theorem no_boxFoldedArm_of_cluster_eq {n : BoxBond R → ℕ} {o : BoxVertex R}
    {S : Finset (BoxVertex R)} (disj : Disjoint S (boxMirrorPlane R d))
    (eq : boxFoldedRootCluster d n o = S) : ¬ boxFoldedArm d n o := by
  rintro ⟨v,hv,p⟩
  exact Finset.disjoint_left.mp disj (eq ▸ (mem_boxFoldedRootCluster d).mpr (Or.inl p)) hv

/-- Factor the mass on a specified unfolded root cluster. The additional
event may depend on the outside counts through the indicated restriction. -/
theorem native_freeCube_foldedCluster_countMass_factor (S : Finset (BoxVertex R))
    (mirrorS : ∀ v, boxMirror d v ∈ S ↔ v ∈ S) (disj : Disjoint S (boxMirrorPlane R d))
    (K : BoxBond R → ℝ≥0) (a : Bits (BoxVertex R)) {o : BoxVertex R}
    (ho : (o d).val ≤ R) (oS : o ∈ S) (B : (BoxBond R → ℕ) → Prop)
    (outside : ∀ n : BoxBond R → ℕ,
      Supported (internalEdges (boxGraph R) S ∪ internalEdges (boxGraph R) (Finset.univ \ S)) n →
      (B (restrictCounts (internalEdges (boxGraph R) (Finset.univ \ S)) n) ↔ B n)) :
    let G := boxGraph R
    let I := internalEdges G S
    let J := internalEdges G (Finset.univ \ S)
    currentCountEventMass G Finset.univ K a (fun n => boxFoldedRootCluster d n o = S ∧ B n) =
      currentCountEventMass G I K (restrictSources S a) (fun n => boxFoldedRootCluster d n o = S) *
        currentCountEventMass G J K (restrictSources (Finset.univ \ S) a) B := by
  intro G I J
  have hs : ∀ n : CurrentOn G Finset.univ a, boxFoldedRootCluster d n.val o = S ∧ B n.val →
      Supported (I ∪ J) n.val := by
    intro n h
    have supp := boxFoldedRootCluster_closed d ho (no_boxFoldedArm_of_cluster_eq d disj h.1)
    rw [h.1] at supp
    exact supp
  rw [currentCountEventMass_restrict G (I ∪ J) K a _ hs,← closedCutCountMass_factor_both G S a K]
  unfold currentCountEventMass
  apply tsum_congr
  intro n
  have eq := boxFoldedRootCluster_restrictInside d S mirrorS n.property.1 oS
  have out := outside n.val n.property.1
  by_cases hn : boxFoldedRootCluster d n.val o = S ∧ B n.val
  · have hn' : boxFoldedRootCluster d (restrictCounts (internalEdges G S) n.val) o = S ∧
          B (restrictCounts (internalEdges G (Finset.univ \ S)) n.val) :=
      ⟨eq.trans hn.1,out.mpr hn.2⟩
    simp only [ite_eq_left hn,ite_eq_left hn']
  · have hn' : ¬(boxFoldedRootCluster d (restrictCounts (internalEdges G S) n.val) o = S ∧
          B (restrictCounts (internalEdges G (Finset.univ \ S)) n.val)) :=
      fun h => hn ⟨eq.symm.trans h.1,out.mp h.2⟩
    simp only [ite_eq_right hn,ite_eq_right hn']

private theorem restrictSources_outside_twoSource_zero {V : Type*} [Fintype V] (S : Finset V)
    {o x : V} (ho : o ∈ S) (hx : x ∈ S) :
    restrictSources (Finset.univ \ S) (twoSource o x) = 0 := by
  funext v
  by_cases hv : v ∈ S
  · simp [restrictSources,hv]
  · have n₀ : v ≠ o := fun h => hv (h ▸ ho)
    have n₁ : v ≠ x := fun h => hv (h ▸ hx)
    simp [restrictSources,hv,twoSource,Pi.single,Function.update,n₀,n₁]

/-- At fixed unfolded cluster, a positive exterior arm costs at most
the reflected Ising correlation of the full free cube. -/
theorem native_freeCube_foldedCluster_arm_le (S : Finset (BoxVertex R))
    (mirrorS : ∀ v, boxMirror d v ∈ S ↔ v ∈ S) (disj : Disjoint S (boxMirrorPlane R d))
    (K : ℝ≥0) {o x y : BoxVertex R}
    (ho : (o d).val ≤ R) (hy : (y d).val ≤ R) (oS : o ∈ S) (xS : x ∈ S) :
    let G := boxGraph R
    currentCountEventMass G Finset.univ (fun _ => K) (twoSource o x)
      (fun n => boxFoldedRootCluster d n o = S ∧ boxFoldedArm d n y) ≤
      currentCountEventMass G Finset.univ (fun _ => K) (twoSource o x)
        (fun n => boxFoldedRootCluster d n o = S) *
          ENNReal.ofReal (isingCorrelation G (fun _ => (K : ℝ)) y (boxMirror d y)) := by
  intro G
  let I := internalEdges G S
  let T := Finset.univ \ S
  let J := internalEdges G T
  let a := twoSource o x
  let Z := currentCountEventMass G I (fun _ => K) (restrictSources S a)
    (fun n => boxFoldedRootCluster d n o = S)
  have outZero : restrictSources T a = 0 := restrictSources_outside_twoSource_zero S oS xS
  have joint := native_freeCube_foldedCluster_countMass_factor d S mirrorS disj (fun _ => K) a ho oS
    (fun n => boxFoldedArm d n y)
    (fun n supp => boxFoldedArm_restrictOutside_iff d S mirrorS disj supp y)
  have rootOnly := native_freeCube_foldedCluster_countMass_factor d S mirrorS disj (fun _ => K) a ho oS
    (fun _ => True) (fun _ _ => Iff.rfl)
  have joint' : currentCountEventMass G Finset.univ (fun _ => K) a
      (fun n => boxFoldedRootCluster d n o = S ∧ boxFoldedArm d n y) =
      Z * currentCountEventMass G J (fun _ => K) 0 (fun n => boxFoldedArm d n y) := by
    change _ = Z * currentCountEventMass G J (fun _ => K) (restrictSources T a) _ at joint
    rwa [outZero] at joint
  have rootOnly' : currentCountEventMass G Finset.univ (fun _ => K) a
      (fun n => boxFoldedRootCluster d n o = S) = Z * currentPartition G J (fun _ => K) 0 := by
    change currentCountEventMass G Finset.univ (fun _ => K) a
        (fun n => boxFoldedRootCluster d n o = S ∧ True) =
      Z * currentCountEventMass G J (fun _ => K) (restrictSources T a) (fun _ => True) at rootOnly
    have dropTrue : (fun n : BoxBond R → ℕ => boxFoldedRootCluster d n o = S ∧ True) =
        (fun n => boxFoldedRootCluster d n o = S) := by
      funext n
      exact and_true _
    rw [dropTrue,outZero] at rootOnly
    have all : currentCountEventMass G J (fun _ => K) 0 (fun _ => True) =
        currentPartition G J (fun _ => K) 0 := by
      simp only [currentCountEventMass,ite_true,currentPartition]
    exact rootOnly.trans (congrArg (fun w : ℝ≥0∞ => Z*w) all)
  rw [joint',rootOnly',mul_assoc]
  have mirrorT (e : BoxBond R) : (boxMirrorRelabel R d).edge e ∈ J ↔ e ∈ J :=
    boxMirror_mem_internal_iff d T
      (fun v => by simpa only [T,Finset.mem_sdiff,Finset.mem_univ,true_and] using not_congr (mirrorS v)) e
  have ext := native_freeCube_restricted_foldedArm_le_correlation d J mirrorT K hy
  gcongr

end
end PaperA.Ising.FreeLatticeBox

-/
-- P1 END PaperA.NativeFourDimensionalFoldedClusterFactor

-- P1 SOURCE PaperA.NativeFourDimensionalFoldedCutTransfer block
/-
module

public import PaperA.NativeFourDimensionalSimultaneousNoArm
public import PaperA.NativeFourDimensionalPointwiseCut

/-! The free-cube no-small-cut premise gives the exit lower bound for
the folded current on a common even torus. The relevant cube is in a
seam-free coordinate chart, and an interior vertex retains all its bonds. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.Torus

noncomputable section
open scoped Classical BigOperators ENNReal NNReal Fin.NatCast
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.FK.Torus.IsingGeometry
open PaperA.Ising.FreeLatticeBox PaperA.Ising.Xi PaperA.Relay.Current

variable {L r : ℕ} [NeZero L]

theorem innerBall_has_cube_preimage (hL : 5 ≤ L) (fit : 2*r+1 ≤ L) (hr : 0 < r)
    (v : Vertex L) (hv : v ∈ supBall ((boxEmbedding hL fit).vertex (center r)) (r-1)) :
    ∃ w : BoxVertex r, w ∉ boxOuterBoundary r ∧ (boxEmbedding hL fit).vertex w = v := by
  let o := (boxEmbedding hL fit).vertex (center r)
  have valBounds (j : Axis) : 0 < (v j).val ∧ (v j).val < 2*r := by
    have off := (coordDistance_le_iff_offset (o j) (v j) (k := r-1) (by omega)).mp (mem_supBall.mp hv j)
    have centerOffset : o j - ((r-1 : ℕ) : Fin L) = 1 := by
      apply Fin.ext
      have val : (((r-1 : ℕ) : Fin L)).val = r-1 := (Fin.val_natCast _ _).trans (Nat.mod_eq_of_lt (by omega))
      have centerVal : (o j).val = r := rfl
      rw [Fin.sub_val_of_le (show ((r-1 : ℕ) : Fin L) ≤ o j from by change _ ≤ (o j).val; rw [val,centerVal]; omega),
        Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < L),centerVal,val]
      omega
    rw [centerOffset] at off
    have e : v j - 1 + 1 = v j := sub_add_cancel _ _
    have val := congrArg Fin.val e
    rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < L),Nat.mod_eq_of_lt (by omega)] at val
    omega
  let w (j : Axis) : Fin (2*r+1) := ⟨(v j).val,by have := (valBounds j).2; omega⟩
  refine ⟨w,(not_mem_boxOuterBoundary_iff _).mpr valBounds,?_⟩
  funext j
  exact Fin.ext rfl

theorem boxEmbedding_covers_interior_bond (hL : 5 ≤ L) (fit : 2*r+1 ≤ L)
    (v : BoxVertex r) (hv : v ∉ boxOuterBoundary r) (b : Bond L)
    (incident : (graph L).src b = (boxEmbedding hL fit).vertex v ∨
      (graph L).dst b = (boxEmbedding hL fit).vertex v) : b ∈ Set.range (boxEmbedding hL fit).edge := by
  let i := boxEmbedding hL fit
  obtain ⟨⟨d,x⟩,rfl⟩ := (bondAnchorEquiv hL).symm.surjective b
  change (graph L).src (bondOfAnchor hL d x) = i.vertex v ∨
    (graph L).dst (bondOfAnchor hL d x) = i.vertex v at incident
  have ends : i.vertex v ∈ ({(graph L).src (bondOfAnchor hL d x),
      (graph L).dst (bondOfAnchor hL d x)} : Finset (Vertex L)) := by
    simpa [eq_comm] using incident
  rw [graph_endpoints_bondOfAnchor,Finset.mem_insert,Finset.mem_singleton] at ends
  have bounds := (not_mem_boxOuterBoundary_iff v).mp hv d
  rcases ends with same | hit
  · refine ⟨⟨(d,v),bounds.2⟩,?_⟩
    exact congrArg (bondOfAnchor hL d) same
  · let w := Function.update v d ⟨(v d).val-1,by have := (v d).isLt; omega⟩
    have wd : (w d).val < 2*r := by simp [w]; omega
    have same : i.vertex w = x := by
      funext j
      by_cases hj : j = d
      · subst j
        have h := congrFun hit d
        change (i.vertex v) d = _ at h
        rw [Function.update_self] at h
        change ((w d).castLE fit) = x d
        apply Fin.ext
        rw [Fin.val_castLE]
        have prec : ((i.vertex v) d - 1).val = (v d).val-1 := by
          rw [Fin.sub_val_of_le (show (1 : Fin L) ≤ (i.vertex v) d from by
            change (1 : Fin L).val ≤ (v d).val
            rw [Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < L)]
            omega),Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < L)]
          rfl
        rw [h,add_sub_cancel_right] at prec
        simpa [w] using prec.symm
      · have h := congrFun hit j
        change (i.vertex v) j = _ at h
        rw [Function.update_of_ne hj] at h
        change (w j).castLE fit = x j
        rwa [show w j = v j by simp [w,hj]]
    exact ⟨⟨(d,w),wd⟩,congrArg (bondOfAnchor hL d) same⟩

private theorem linearExit_eq_scaled {V E : Type*} [Fintype V] [Fintype E]
    (G : Graph V E) {K : ℝ} (hK : 0 < K) (S : Finset V) (o : V) :
    linearExitCoefficient G K S o = K / Real.tanh K *
      ∑ j : E × V × V, exitWeight G (fun _ => Real.tanh K) S o j := by
  unfold linearExitCoefficient exitWeight
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs
  · field_simp [(native_xi_positive_tanh hK).ne']
  · exact (mul_zero _).symm

theorem native_torus_noSmallCut_of_box (hL : 5 ≤ L) (fit : 2*r+1 ≤ L) (hr : 0 < r)
    {K θ : ℝ} (hK : 0 < K)
    (noCut : ∀ S : Finset (BoxVertex r), center r ∈ S → Disjoint S (boxOuterBoundary r) →
      θ ≤ linearExitCoefficient (boxGraph r) K S (center r)) :
    ∀ T : Finset (Vertex L), (boxEmbedding hL fit).vertex (center r) ∈ T →
      T ⊆ supBall ((boxEmbedding hL fit).vertex (center r)) (r-1) →
      θ ≤ linearExitCoefficient (graph L) K T ((boxEmbedding hL fit).vertex (center r)) := by
  let i := boxEmbedding hL fit
  intro T root inside
  let S := Finset.univ.filter fun v : BoxVertex r => i.vertex v ∈ T
  have map : S.map i.vertex = T := by
    ext v
    constructor
    · intro hv
      obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hv
      exact (Finset.mem_filter.mp hz).2
    · intro hv
      obtain ⟨z,_,he⟩ := innerBall_has_cube_preimage hL fit hr v (inside hv)
      exact Finset.mem_map.mpr ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he.symm ▸ hv⟩,he⟩
  have noBoundary (z : BoxVertex r) (hz : z ∈ S) : z ∉ boxOuterBoundary r := by
    have h := inside ((Finset.mem_filter.mp hz).2)
    obtain ⟨z',int,he⟩ := innerBall_has_cube_preimage hL fit hr _ h
    exact i.vertex.injective he ▸ int
  have cover (e : Bond L) (he : (graph L).src e ∈ S.map i.vertex ∨ (graph L).dst e ∈ S.map i.vertex) :
      e ∈ Set.range i.edge := by
    rcases he with he | he <;> obtain ⟨v,hv,eq⟩ := Finset.mem_map.mp he
    · exact boxEmbedding_covers_interior_bond hL fit v (noBoundary v hv) e (Or.inl eq.symm)
    · exact boxEmbedding_covers_interior_bond hL fit v (noBoundary v hv) e (Or.inr eq.symm)
  have lower := noCut S (Finset.mem_filter.mpr ⟨Finset.mem_univ _,root⟩) (Finset.disjoint_left.mpr noBoundary)
  rw [← map,linearExit_eq_scaled _ hK,i.sum_exitWeight_map _ _ _ cover]
  simpa only [Function.comp_apply] using (linearExit_eq_scaled (boxGraph r) hK S (center r)) ▸ lower

/-- A fixed positive lower bound on the clipped directional exit mass,
under the original finite free-cube no-cut premise at that radius. -/
theorem native_torus_foldedExit_lower_of_box_noSmallCut {M : ℕ} [NeZero (2*M)] (hL : 5 ≤ 2*M)
    {r : ℕ} (size : 2*r < M) (hr : 0 < r) (K : ℝ≥0) (hK : 0 < (K : ℝ))
    (noCut : ∀ S : Finset (BoxVertex r), center r ∈ S → Disjoint S (boxOuterBoundary r) →
      (1 : ℝ)/10 < linearExitCoefficient (boxGraph r) (K : ℝ) S (center r)) :
    let fit : 2*r+1 ≤ 2*M := by omega
    let o := (boxEmbedding hL fit).vertex (center r)
    ENNReal.ofReal ((1 : ℝ)/10 * Real.exp (-72*(K : ℝ))) *
        currentPartition (graph (2*M)) Finset.univ (fun _ => K) 0 ≤
      directionalNoArmExitMass hL K o r := by
  intro fit o
  exact native_torus_simultaneousNoArm_exit_lower hL size hr K o (by norm_num)
    (native_torus_noSmallCut_of_box hL fit hr hK (fun S root int => (noCut S root int).le))

end
end PaperA.Ising.Torus
-/
-- P1 END PaperA.NativeFourDimensionalFoldedCutTransfer

-- P1 SOURCE PaperA.NativeFourDimensionalFoldedExteriorArm block
/-
module

public import PaperA.NativeFourDimensionalFoldedSourceInsertion
public import PaperA.IsingCurrentMask
public import PaperA.IsingFiniteSet

/-! The sourceless reflected arm identity on a reflection-invariant
edge restriction of the original free cube. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.FreeLatticeBox

noncomputable section
open scoped Classical ENNReal NNReal
open PaperA.Cubical PaperA.FK PaperA.Ising PaperA.Ising.Folded PaperA.Relay.Current

local instance exteriorarmVertexDecidableEq (R : ℕ) : DecidableEq (BoxVertex R) := fun _ _ => Classical.propDecidable _
local instance exteriorarmBondDecidableEq (R : ℕ) : DecidableEq (BoxBond R) := fun _ _ => Classical.propDecidable _

variable {R : ℕ} (d : Axis)

private theorem mem_internal {V E : Type*} [Fintype V] [Fintype E]
    (G : Graph V E) (S : Finset V) (e : E) :
    e ∈ internalEdges G S ↔ G.src e ∈ S ∧ G.dst e ∈ S := by
  simp only [internalEdges,Finset.mem_filter,Finset.mem_univ,true_and]

theorem boxMirror_mem_internal_iff (S : Finset (BoxVertex R))
    (mirrorS : ∀ v, boxMirror d v ∈ S ↔ v ∈ S) (e : BoxBond R) :
    (boxMirrorRelabel R d).edge e ∈ internalEdges (boxGraph R) S ↔
      e ∈ internalEdges (boxGraph R) S := by
  rw [mem_internal,mem_internal]
  rcases (boxMirrorRelabel R d).ends e with ⟨a,b⟩ | ⟨a,b⟩
  · change (boxGraph R).src ((boxMirrorRelabel R d).edge e) = boxMirror d ((boxGraph R).src e) at a
    change (boxGraph R).dst ((boxMirrorRelabel R d).edge e) = boxMirror d ((boxGraph R).dst e) at b
    rw [a,b,mirrorS,mirrorS]
  · change (boxGraph R).src ((boxMirrorRelabel R d).edge e) = boxMirror d ((boxGraph R).dst e) at a
    change (boxGraph R).dst ((boxMirrorRelabel R d).edge e) = boxMirror d ((boxGraph R).src e) at b
    rw [a,b,mirrorS,mirrorS]
    exact and_comm

theorem native_freeCube_restricted_foldedArm_eq_partition (H : Finset (BoxBond R))
    (mirrorH : ∀ e, (boxMirrorRelabel R d).edge e ∈ H ↔ e ∈ H)
    (K : ℝ≥0) {y : BoxVertex R} (hy : (y d).val ≤ R) :
    currentCountEventMass (boxGraph R) H (fun _ => K) 0 (fun n => boxFoldedArm d n y) =
      currentPartition (boxGraph R) H (fun _ => K) (twoSource y (boxMirror d y)) := by
  by_cases onPlane : (y d).val = R
  · have member : y ∈ boxMirrorPlane R d :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,onPlane⟩
    rw [boxMirror_fixes_plane d member]
    have two : twoSource y y = 0 := by unfold twoSource; exact ZModModule.add_self _
    rw [two]
    unfold currentCountEventMass currentPartition
    apply tsum_congr
    intro n
    exact ite_eq_left (show boxFoldedArm d n.val y from ⟨y,member,.refl⟩)
  let G := boxGraph R
  let P := boxMirrorLeftBonds R d
  let m := boxMirrorRelabel R d
  let K' : BoxBond R → ℝ≥0 := maskCurrentCoupling H (fun _ => K)
  have symm : ∀ e ∈ P, K' (m.edge e) = K' e := by
    intro e _
    unfold K' maskCurrentCoupling
    by_cases h : e ∈ H
    · have h' : m.edge e ∈ H := (mirrorH e).mpr h
      simp only [ite_eq_left h,ite_eq_left h']
    · have h' : m.edge e ∉ H := fun hr => h ((mirrorH e).mp hr)
      simp only [ite_eq_right h,ite_eq_right h']
  have rgt : R < (boxMirror d y d).val := by
    rw [boxMirror_val_axis]
    omega
  have arm := symmetricCountEventMass_arm_eq_partition G P m (boxMirrorLeftBonds_disjoint R d)
    (boxMirrorPlane R d) (fun _ => boxMirror_fixes_plane d) (fun v => R < (v d).val)
    (boxMirror_rightSide R d) K' symm y (not_lt.mpr hy) rgt
  change currentCountEventMass G Finset.univ K' 0 (fun n => boxFoldedArm d n y) =
    currentPartition G Finset.univ K' (twoSource y (boxMirror d y)) at arm
  rw [currentCountEventMass_mask,currentPartition_mask] at arm
  exact arm

/-- After removal of a reflection-invariant region, the normalized
exterior arm mass is bounded by the full Ising correlation. -/
theorem native_freeCube_restricted_foldedArm_le_correlation (H : Finset (BoxBond R))
    (mirrorH : ∀ e, (boxMirrorRelabel R d).edge e ∈ H ↔ e ∈ H)
    (K : ℝ≥0) {y : BoxVertex R} (hy : (y d).val ≤ R) :
    currentCountEventMass (boxGraph R) H (fun _ => K) 0 (fun n => boxFoldedArm d n y) ≤
      currentPartition (boxGraph R) H (fun _ => K) 0 *
        ENNReal.ofReal (isingCorrelation (boxGraph R) (fun _ => (K : ℝ)) y (boxMirror d y)) := by
  let G := boxGraph R
  let x := fun _ : BoxBond R => Real.tanh (K : ℝ)
  let xH := maskedTanh H (fun _ => K)
  let Z := currentPartition G H (fun _ => K) 0
  let Z' := currentPartition G H (fun _ => K) (twoSource y (boxMirror d y))
  have pos : ∀ e, 0 ≤ x e := by
    intro e
    simpa only [x,maskedTanh,Finset.mem_univ,ite_true] using maskedTanh_nonneg Finset.univ (fun _ => K) e
  have hx : ∀ e, xH e ≤ x e := by
    intro e
    by_cases he : e ∈ H
    · simp [xH,maskedTanh,he,x]
    · simpa [xH,maskedTanh,he] using pos e
  have mono := sourceCorrelationOn_mono G Finset.univ (maskedTanh_nonneg H (fun _ => K))
    (fun _ => (Real.tanh_lt_one _).le) hx y (boxMirror d y)
  have bound : sourceCorrelationOn G x H y (boxMirror d y) ≤
      isingCorrelation G (fun _ => (K : ℝ)) y (boxMirror d y) := by
    rw [isingCorrelation_eq_source G (fun _ => (K : ℝ)) (fun _ => K.property)]
    simp only [sourceCorrelationOn,sourceSumOn_eq_zero_extension,Finset.mem_univ,ite_true] at mono
    simpa only [sourceCorrelation,sourceCorrelationOn,sourceSumOn_eq_zero_extension,maskedTanh] using mono
  have ratio : Z'/Z = ENNReal.ofReal (sourceCorrelationOn G x H y (boxMirror d y)) :=
    currentPartition_ratio_eq_restricted_correlation G H (fun _ => K) y (boxMirror d y)
  rw [native_freeCube_restricted_foldedArm_eq_partition d H mirrorH K hy]
  change Z' ≤ Z * ENNReal.ofReal (isingCorrelation G (fun _ => (K : ℝ)) y (boxMirror d y))
  rw [mul_comm]
  calc
    Z' = (Z'/Z)*Z := (ENNReal.div_mul_cancel
      (currentPartition_zero_ne_zero G H (fun _ => K)) (currentPartition_ne_top G H (fun _ => K) 0)).symm
    _ ≤ _ := by
      rw [ratio]
      gcongr

end
end PaperA.Ising.FreeLatticeBox

-/
-- P1 END PaperA.NativeFourDimensionalFoldedExteriorArm

-- P1 SOURCE PaperA.NativeFourDimensionalFoldedSourceInsertion block
/-
module

public import PaperA.NativeFourDimensionalFoldedClosedCut
public import Mathlib.Basic.ENNReal.BigOperators

/-! Inserting an interior source pair in a folded-away region gives
the occupied-source event weighted by the restricted correlation. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Relay.Current

noncomputable section
open scoped Classical BigOperators ENNReal NNReal
open PaperA.FK PaperA.Ising

variable {V E : Type*} [Fintype V] [Fintype E]

theorem currentPartition_eq_cosh_masked_sourceSum (G : Graph V E)
    (H : Finset E) (K : E → ℝ≥0) (a : Bits V) :
    currentPartition G H K a = coshFactor H K * ENNReal.ofReal (sourceSum G (maskedTanh H K) a) := by
  have eq : currentPartition G H K a = currentEventMass G H K a (fun _ => True) := by
    simp only [currentPartition,currentEventMass,ite_true]
  rw [eq,currentEventMass_eq_paritySubgraphMass]
  congr 1
  unfold paritySubgraphMass sourceSum
  rw [ENNReal.ofReal_sum_of_nonneg (fun A _ => by
    split
    · exact Finset.prod_nonneg (fun e _ => maskedTanh_nonneg H K e)
    · exact le_rfl)]
  apply Finset.sum_congr rfl
  intro A _
  by_cases h : (incident G).mulVecLin (edgeBits A) = a
  · simp only [h,and_true,ite_true]
  · simp only [h,false_and,ite_false,ENNReal.ofReal_zero]

theorem currentPartition_ne_top (G : Graph V E) (H : Finset E) (K : E → ℝ≥0) (a : Bits V) :
    currentPartition G H K a ≠ ⊤ := by
  rw [currentPartition_eq_cosh_masked_sourceSum]
  exact ENNReal.mul_ne_top (ENNReal.prod_ne_top (fun _ _ => ENNReal.ofReal_ne_top)) ENNReal.ofReal_ne_top

theorem currentPartition_zero_ne_zero (G : Graph V E) (H : Finset E) (K : E → ℝ≥0) :
    currentPartition G H K 0 ≠ 0 := by
  let z : CurrentOn G H 0 := ⟨0,fun _ _ => rfl,by
    change (incident G).mulVecLin 0 = 0
    exact map_zero _⟩
  have weight : currentWeight K z.val = 1 := by simp [z,currentWeight,totalWeight]
  have summed := le_tsum (fun n : CurrentOn G H 0 => currentWeight K n.val) z
  exact ne_of_gt (zero_lt_one.trans_le (weight ▸ summed))

theorem currentPartition_ratio_eq_restricted_correlation (G : Graph V E)
    (H : Finset E) (K : E → ℝ≥0) (o x : V) :
    currentPartition G H K (twoSource o x) / currentPartition G H K 0 =
      ENNReal.ofReal (sourceCorrelationOn G (fun e => Real.tanh (K e)) H o x) := by
  have coshPositive : coshFactor H K ≠ 0 := by
    unfold coshFactor
    rw [← ofReal_finset_prod H (fun e => Real.cosh (K e)) (fun e => (Real.cosh_pos (K e)).le)]
    exact (ENNReal.ofReal_pos.mpr (Finset.prod_pos fun _ _ => Real.cosh_pos _)).ne'
  have coshFinite : coshFactor H K ≠ ⊤ :=
    ENNReal.prod_ne_top (fun _ _ => ENNReal.ofReal_ne_top)
  rw [currentPartition_eq_cosh_masked_sourceSum,currentPartition_eq_cosh_masked_sourceSum,
    ENNReal.mul_div_mul_left _ _ coshPositive coshFinite,
    ← ENNReal.ofReal_div_of_pos (sourceSum_zero_pos G _ (maskedTanh_nonneg H K))]
  simp only [sourceCorrelationOn,sourceSumOn_eq_zero_extension]
  rfl

private theorem fiber_eq_currentCountEventMass {S : Type*} (G : Graph V E)
    (H : Finset E) (K : E → ℝ≥0) (a : Bits V) (map : (E → ℕ) → S) (s : S) :
    (∑' n : {n : CurrentOn G H a // map n.val = s}, currentWeight K n.val.val) =
      currentCountEventMass G H K a (fun n => map n = s) := by
  let T : Set (CurrentOn G H a) := {n | map n.val = s}
  change (∑' n : T, currentWeight K n.val.val) = _
  unfold currentCountEventMass
  rw [tsum_subtype T (fun (n : CurrentOn G H a) => currentWeight K n.val)]
  apply tsum_congr
  intro n
  by_cases h : map n.val = s <;> simp [T,h]

end
end PaperA.Relay.Current

namespace PaperA.Ising.FreeLatticeBox

open scoped Classical BigOperators ENNReal NNReal
open PaperA.Cubical PaperA.FK PaperA.Ising PaperA.Relay.Current

noncomputable section
variable {R : ℕ}

/-- The sourceless mass weighted by insertion of a source pair
inside the unfolded region equals the corresponding sourced mass.
The event may select the unfolded regions in any way. -/
theorem native_freeCube_foldedAway_source_insertion (d : Axis) (K : BoxBond R → ℝ≥0)
    (o x : BoxVertex R) (B : Finset (BoxVertex R) → Prop)
    (interior : ∀ S, B S → o ∈ S ∧ x ∈ S) :
    let G := boxGraph R
    let a := twoSource o x
    let g (S : Finset (BoxVertex R)) :=
      currentPartition G (internalEdges G S) K a / currentPartition G (internalEdges G S) K 0
    (∑' n : CurrentOn G Finset.univ 0,
      if B (boxFoldedAway R d n.val) then currentWeight K n.val * g (boxFoldedAway R d n.val) else 0) =
      currentCountEventMass G Finset.univ K a (fun n => B (boxFoldedAway R d n)) := by
  intro G a g
  let map := boxFoldedAway R d
  let f (n : CurrentOn G Finset.univ 0) : ℝ≥0∞ :=
    if B (map n.val) then currentWeight K n.val * g (map n.val) else 0
  let f' (n : CurrentOn G Finset.univ a) : ℝ≥0∞ :=
    if B (map n.val) then currentWeight K n.val else 0
  let M (b : Bits (BoxVertex R)) (S : Finset (BoxVertex R)) :=
    currentCountEventMass G Finset.univ K b (fun n => map n = S)
  change (∑' n, f n) = ∑' n, f' n
  rw [← tsum_fiberwise f (fun n => map n.val),← tsum_fiberwise f' (fun n => map n.val)]
  apply tsum_congr
  intro S
  change (∑' n : {n : CurrentOn G Finset.univ 0 // map n.val = S}, f n.val) =
    ∑' n : {n : CurrentOn G Finset.univ a // map n.val = S}, f' n.val
  by_cases h : B S
  · have inS := interior S h
    have left :
        (∑' n : {n : CurrentOn G Finset.univ 0 // map n.val = S}, f n.val) = M 0 S * g S := by
      unfold M
      rw [← fiber_eq_currentCountEventMass G Finset.univ K 0 map S,← ENNReal.tsum_mul_right]
      apply tsum_congr
      intro n
      simp only [f,n.property,ite_eq_left h]
    have right :
        (∑' n : {n : CurrentOn G Finset.univ a // map n.val = S}, f' n.val) = M a S := by
      unfold M
      rw [← fiber_eq_currentCountEventMass G Finset.univ K a map S]
      apply tsum_congr
      intro n
      simp only [f',n.property,ite_eq_left h]
    rw [left,right]
    by_cases valid : (∀ v, boxMirror d v ∈ S ↔ v ∈ S) ∧ Disjoint S (boxMirrorPlane R d)
    · have eq := native_freeCube_foldedAway_mass_replace_sources d S valid.1 valid.2 K inS.1 inS.2
      have positive := currentPartition_zero_ne_zero G (internalEdges G S) K
      have finite := currentPartition_ne_top G (internalEdges G S) K 0
      change M 0 S * (currentPartition G (internalEdges G S) K a /
        currentPartition G (internalEdges G S) K 0) = M a S
      rw [← mul_div_assoc]
      have repl : M 0 S * currentPartition G (internalEdges G S) K a =
          M a S * currentPartition G (internalEdges G S) K 0 := eq
      rw [repl,ENNReal.mul_div_cancel_right positive finite]
    · have absent (b : Bits (BoxVertex R))
          (n : {n : CurrentOn G Finset.univ b // map n.val = S}) : False := by
        apply valid
        rw [← n.property]
        exact ⟨boxFoldedAway_reflection d n.val.val,boxFoldedAway_disjoint_plane d n.val.val⟩
      have zero (b : Bits (BoxVertex R)) : M b S = 0 := by
        unfold M
        rw [← fiber_eq_currentCountEventMass G Finset.univ K b map S]
        letI : IsEmpty {n : CurrentOn G Finset.univ b // map n.val = S} := ⟨absent b⟩
        exact tsum_empty
      rw [zero,zero,zero_mul]
  · have no : (∑' n : {n : CurrentOn G Finset.univ 0 // map n.val = S}, f n.val) = 0 := by
      apply tsum_eq_zero_iff.mpr
      intro n
      simp only [f,n.property,ite_eq_right h]
    have no' : (∑' n : {n : CurrentOn G Finset.univ a // map n.val = S}, f' n.val) = 0 := by
      apply tsum_eq_zero_iff.mpr
      intro n
      simp only [f',n.property,ite_eq_right h]
    rw [no,no']


/-- The same insertion identity written with the finite Ising
two-point function of the selected region. -/
theorem native_freeCube_foldedAway_correlation_insertion (d : Axis) (K : BoxBond R → ℝ≥0)
    (o x : BoxVertex R) (B : Finset (BoxVertex R) → Prop)
    (interior : ∀ S, B S → o ∈ S ∧ x ∈ S) :
    let G := boxGraph R
    let a := twoSource o x
    let g (S : Finset (BoxVertex R)) :=
      ENNReal.ofReal (sourceCorrelationOn G (fun e => Real.tanh (K e)) (internalEdges G S) o x)
    (∑' n : CurrentOn G Finset.univ 0,
      if B (boxFoldedAway R d n.val) then currentWeight K n.val * g (boxFoldedAway R d n.val) else 0) =
      currentCountEventMass G Finset.univ K a (fun n => B (boxFoldedAway R d n)) := by
  simpa only [currentPartition_ratio_eq_restricted_correlation] using
    native_freeCube_foldedAway_source_insertion d K o x B interior

end
end PaperA.Ising.FreeLatticeBox

-/
-- P1 END PaperA.NativeFourDimensionalFoldedSourceInsertion

-- P1 SOURCE PaperA.NativeFourDimensionalInverseSusceptibility block
/-
module

public import PaperA.NativeFourDimensionalSusceptibilityFromReflectionAverage
public import PaperA.RelayChamberCriticalMass
public import PaperA.NativeTorusSusceptibilityLosses
public import PaperA.IsingTorusPaths
public import PaperA.OrderedCriticalPlusExistence

section NativeTorusSusceptibilityDivergence

/-! Fixed-radius small cuts stay absent near the critical coupling.
The reflected-sum lower bound then forces arbitrarily large
susceptibility in every sufficiently large periodic volume. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.Xi

noncomputable section
open scoped Classical BigOperators NNReal Topology
open Filter PaperA.Cubical PaperA.FK PaperA.Ising PaperA.Ising.FreeLatticeBox PaperA.Ising.GaussianReflection

theorem noNativeSmallExitCut_at_plusCritical (r : ℕ) :
    ¬ HasNativeSmallExitCut plusCriticalCoupling r := by
  intro cut
  obtain ⟨S,root,inside,small⟩ := cut
  have certificate := latticeSharpnessInput_of_box_exit_lt_one r S root inside
    (small.trans_lt (by norm_num))
  have Kpos := plusCriticalCoupling_pos
  have decay := (latticeSharpnessInput_iff_freeLimitSubcriticalDecay Kpos).mp certificate
  have xPos := native_xi_positive_tanh Kpos
  have zero := cubeCoefficient_tendsto_zero_of_freeLimitDecay xPos (Real.tanh_lt_one _).le decay
  have bound : 1 ≤ (0 : ℝ) :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds zero cubeCoefficient_at_plusCritical_ge_one
  norm_num at bound

private theorem continuous_tanh' : Continuous Real.tanh := by
  change Continuous (fun t => Real.tanh t)
  simp_rw [Real.tanh_eq]
  exact (Real.continuous_exp.sub (Real.continuous_exp.comp continuous_neg)).div
    (Real.continuous_exp.add (Real.continuous_exp.comp continuous_neg))
    (fun t => (add_pos (Real.exp_pos t) (Real.exp_pos (-t))).ne')

private theorem sourceSumOn_continuous_coupling {V E : Type*} [Fintype V] [Fintype E]
    (G : Graph V E) (H : Finset E) (a : Bits V) :
    Continuous (fun t : ℝ => sourceSumOn G (fun _ => Real.tanh t) H a) := by
  unfold sourceSumOn
  apply continuous_finsetSum
  intro A _
  by_cases eligible : A ⊆ H ∧ (incident G).mulVecLin (edgeBits A) = a
  · simp only [eligible,sourceWeight]
    exact continuous_finsetProd _ (fun _ _ => continuous_tanh')
  · simp only [eligible,ite_false]
    exact continuous_const

private theorem exitCoefficient_continuousAt_coupling {V E : Type*} [Fintype V] [Fintype E]
    (G : Graph V E) (S : Finset V) (u : V) {K : ℝ} (Kpos : 0 < K) :
    ContinuousAt (fun t : ℝ => finiteExitCoefficient G (Real.tanh t) S u) K := by
  have each (j : E × V × V) :
      ContinuousAt (fun t => exitWeight G (fun _ => Real.tanh t) S u j) K := by
    unfold exitWeight
    by_cases h : Crosses G S j.1 j.2.1 j.2.2
    · simp only [h,ite_true,sourceCorrelationOn]
      apply continuous_tanh'.continuousAt.mul
      exact (sourceSumOn_continuous_coupling G _ _).continuousAt.div
        (sourceSumOn_continuous_coupling G _ _).continuousAt
        (sourceSumOn_zero_pos G _ (fun _ => (native_xi_positive_tanh Kpos).le) _).ne'
    · simp only [h,ite_false]
      exact continuousAt_const
  have finite (T : Finset (E × V × V)) :
      ContinuousAt (fun t => ∑ j ∈ T, exitWeight G (fun _ => Real.tanh t) S u j) K := by
    induction T using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuousAt_const
    | insert j T fresh ih =>
      simp only [Finset.sum_insert fresh]
      exact (each j).add ih
  exact finite Finset.univ

theorem eventually_noNativeSmallExitCut_near_plusCritical (r : ℕ) :
    ∀ᶠ K : ℝ in 𝓝 plusCriticalCoupling, ¬ HasNativeSmallExitCut K r := by
  have bounds (S : Finset (BoxVertex r)) : ∀ᶠ K : ℝ in 𝓝 plusCriticalCoupling,
      center r ∈ S → Disjoint S (boxOuterBoundary r) →
        (1 : ℝ)/10 < finiteExitCoefficient (boxGraph r) (Real.tanh K) S (center r) := by
    by_cases admissible : center r ∈ S ∧ Disjoint S (boxOuterBoundary r)
    · have strict : (1 : ℝ)/10 <
          finiteExitCoefficient (boxGraph r) (Real.tanh plusCriticalCoupling) S (center r) := by
        apply lt_of_not_ge
        intro small
        exact noNativeSmallExitCut_at_plusCritical r ⟨S,admissible.1,admissible.2,small⟩
      have near := (exitCoefficient_continuousAt_coupling (boxGraph r) S (center r) plusCriticalCoupling_pos).eventually
        (lt_mem_nhds strict)
      exact near.mono (fun _ h _ _ => h)
    · exact Eventually.of_forall (fun _ root inside => (admissible ⟨root,inside⟩).elim)
  filter_upwards [Filter.eventually_all.mpr bounds] with K near cut
  obtain ⟨S,root,inside,small⟩ := cut
  exact (not_lt_of_ge small) (near S root inside)

theorem exists_subcritical_freeCubeSusceptibility_ge (M : ℝ) :
    ∃ K ∈ Set.Ioo (plusCriticalCoupling/2) plusCriticalCoupling,
      ∃ R : ℕ, M ≤ freeCubeSusceptibility K R := by
  obtain ⟨c,hc,K₀,hK₀,lower⟩ := nativeNoCutSusceptibilityLower_of_reflectionAverage
  obtain ⟨s,hs⟩ := exists_nat_gt (M/c)
  let r := max s 2
  have hr : 2 ≤ r := le_max_right _ _
  have rone : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have rpos := zero_lt_one.trans_le rone
  have large : M ≤ c*(r : ℝ) := by
    have order : (s : ℝ) ≤ r := by exact_mod_cast le_max_left s 2
    exact ((div_le_iff₀ hc).mp (hs.le.trans order)).trans_eq (mul_comm _ _)
  have ratio : (r : ℝ) ≤ (r : ℝ)^2/(1+Real.log (r : ℝ)) := by
    have log0 := Real.log_nonneg rone
    have logCap := Real.log_le_sub_one_of_pos rpos
    apply (le_div_iff₀ (by linarith only [log0])).mpr
    nlinarith only [mul_le_mul_of_nonneg_left (show 1+Real.log (r : ℝ) ≤ r by linarith only [logCap]) rpos.le]
  obtain ⟨δ,hδ,ball⟩ := Metric.mem_nhds_iff.mp (eventually_noNativeSmallExitCut_near_plusCritical r)
  let low := max K₀ (plusCriticalCoupling/2)
  have low_lt : low < plusCriticalCoupling := max_lt hK₀.2 (by linarith only [plusCriticalCoupling_pos])
  let a := min δ (plusCriticalCoupling-low)/2
  have aPos : 0 < a := half_pos (lt_min hδ (sub_pos.mpr low_lt))
  have small : a < δ := by have := min_le_left δ (plusCriticalCoupling-low); dsimp [a]; linarith
  have gap : a < plusCriticalCoupling-low := by
    have := min_le_right δ (plusCriticalCoupling-low)
    dsimp [a] at aPos ⊢
    linarith
  let K := plusCriticalCoupling-a
  have lowK : low < K := by dsimp [K]; linarith only [gap]
  have cold : K < plusCriticalCoupling := sub_lt_self _ aPos
  have absent : ¬ HasNativeSmallExitCut K r := ball (show K ∈ Metric.ball plusCriticalCoupling δ from by
    rw [Metric.mem_ball,Real.dist_eq]
    change |plusCriticalCoupling-a-plusCriticalCoupling| < δ
    rw [show plusCriticalCoupling-a-plusCriticalCoupling = -a by ring,abs_neg,abs_of_pos aPos]
    exact small)
  obtain ⟨R,χ⟩ := lower K ⟨(le_max_left _ _).trans_lt lowK,cold⟩ r hr absent
  exact ⟨K,⟨(le_max_right _ _).trans_lt lowK,cold⟩,R,large.trans ((mul_le_mul_of_nonneg_left ratio hc.le).trans χ)⟩

end
end PaperA.Ising.Xi

namespace PaperA.Ising.GaussianReflection

open scoped Classical BigOperators NNReal Topology
open Filter PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising.Torus PaperA.Ising.Xi

noncomputable section

theorem torusSusceptibility_mono_coupling {L : ℕ} [NeZero L] {K J : ℝ} (hK : 0 < K)
    (order : K ≤ J) : torusSusceptibility L K ≤ torusSusceptibility L J := by
  have activity : Real.tanh K ≤ Real.tanh J := by
    apply (Real.artanh_le_artanh_iff
      ⟨Real.neg_one_lt_tanh K,Real.tanh_lt_one K⟩ ⟨Real.neg_one_lt_tanh J,Real.tanh_lt_one J⟩).mp
    simpa only [Real.artanh_tanh] using order
  unfold torusSusceptibility torusSpatialCorrelation
  apply Finset.sum_le_sum
  intro v _
  rw [isingCorrelation_eq_source _ _ (fun _ => hK.le),
    isingCorrelation_eq_source _ _ (fun _ => hK.le.trans order)]
  simpa only [sourceCorrelationOn_univ] using
    sourceCorrelationOn_mono (graph L) Finset.univ (fun _ => (native_xi_positive_tanh hK).le)
      (fun _ => (Real.tanh_lt_one J).le) (fun _ => activity) 0 v

theorem native_eventually_torusSusceptibility_ge_nearCritical (M : ℝ) :
    ∃ K ∈ Set.Ioo (plusCriticalCoupling/2) plusCriticalCoupling,
      ∀ᶠ N : ℕ in atTop, ∀ [NeZero (2*N)], 5 ≤ 2*N →
        ∀ J ≥ K, M ≤ torusSusceptibility (2*N) J := by
  obtain ⟨K,hK,R,large⟩ := exists_subcritical_freeCubeSusceptibility_ge M
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_ge_atTop (R+1)] with N hN
  intro _ size J order
  have Kpos : 0 < K := by linarith only [hK.1,plusCriticalCoupling_pos]
  exact large.trans ((freeCubeSusceptibility_le_torus size Kpos R (by omega)).trans
    (torusSusceptibility_mono_coupling Kpos order))

end
end PaperA.Ising.GaussianReflection

end
end NativeTorusSusceptibilityDivergence

section NativeTorusSusceptibilityFiniteEnergy

/-! A one-site spin flip bounds the cost of a disagreement uniformly
in the volume. This gives a strict nearest-neighbour correlation gap
on the full subcritical interval. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising

noncomputable section
open scoped Classical BigOperators NNReal
open PaperA.FK PaperA.Ising.StaticWinding

variable {V E : Type*} [Fintype V] [Fintype E]

private theorem spinSign_eq_alignment (a b : Bit) :
    spinSign (a+b) = if a = b then (1 : ℝ) else -1 := by
  rcases bit_eq_zero_or_one a with rfl | rfl <;> rcases bit_eq_zero_or_one b with rfl | rfl <;>
    simp [show (1 : Bit) + 1 = 0 by decide]

theorem isingCorrelation_le_one_sub_exp_incident (G : Graph V E) (K : E → ℝ)
    (ferro : ∀ e, 0 ≤ K e) {u v : V} (distinct : u ≠ v) :
    isingCorrelation G K u v ≤ 1 - Real.exp (-2*∑ e ∈ incidentEdges G u, K e) := by
  let d : Bits V := Pi.single u 1
  let F : Equiv.Perm (Bits V) := Equiv.addRight d
  let I := incidentEdges G u
  let S := ∑ e ∈ I, K e
  let q := Real.exp (-2*S)
  let W := isingWeight G K
  have fval (s : Bits V) : F s = s+d := rfl
  have flips (s : Bits V) : F s u = F s v ↔ s u ≠ s v := by
    rw [fval]
    simp only [Pi.add_apply,d,Pi.single_eq_same,Pi.single_eq_of_ne distinct.symm,add_zero]
    rcases bit_eq_zero_or_one (s u) with a | a <;> rcases bit_eq_zero_or_one (s v) with b | b <;>
      simp [a,b,show (1 : Bit) + 1 = 0 by decide]
  have lower (s : Bits V) : q*W s ≤ W (F s) := by
    unfold q W isingWeight
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have bond (e : E) :
        (if e ∈ I then -2*K e else 0) + K e*spinSign (s (G.src e)+s (G.dst e)) ≤
          K e*spinSign (F s (G.src e)+F s (G.dst e)) := by
      by_cases he : e ∈ I
      · simp only [ite_eq_left he,spinSign_eq_alignment]
        split <;> split <;> linarith only [ferro e]
      · have neither : G.src e ≠ u ∧ G.dst e ≠ u := by
          simpa only [I,incidentEdges,Finset.mem_filter,Finset.mem_univ,true_and,not_or] using he
        have unchanged (w : V) (ne : w ≠ u) : F s w = s w := by
          rw [fval]
          simp only [Pi.add_apply,d,Pi.single_eq_of_ne ne,add_zero]
        rw [ite_eq_right he,zero_add,unchanged _ neither.1,unchanged _ neither.2]
    have sum := Finset.sum_le_sum (s := (Finset.univ : Finset E)) (fun e _ => bond e)
    rw [Finset.sum_add_distrib,← Finset.sum_filter] at sum
    have indices : ((Finset.univ : Finset E).filter fun e => e ∈ I) = I := by
      ext e
      simp
    rw [indices,← Finset.mul_sum] at sum
    exact sum
  let A := ∑ s : Bits V, if s u = s v then W s else 0
  let B := ∑ s : Bits V, if s u ≠ s v then W s else 0
  have smaller : q*A ≤ B := by
    unfold A B
    rw [← Equiv.sum_comp F (fun s : Bits V => if s u ≠ s v then W s else 0),Finset.mul_sum]
    apply Finset.sum_le_sum
    intro s _
    have hf : F s u ≠ F s v ↔ s u = s v := by
      rw [ne_eq,flips,not_ne_iff]
    by_cases h : s u = s v
    · rw [ite_eq_left h,ite_eq_left (hf.mpr h)]
      exact lower s
    · rw [ite_eq_right h,ite_eq_right (not_congr hf |>.mpr h),mul_zero]
  have B0 : 0 ≤ B := Finset.sum_nonneg fun s _ => by
    split
    · exact (Real.exp_pos _).le
    · exact le_rfl
  have qOne : q ≤ 1 := Real.exp_le_one_iff.mpr (by
    have h : 0 ≤ S := Finset.sum_nonneg fun e _ => ferro e
    linarith)
  have partition : (∑ s, W s) = A+B := by
    unfold A B
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    by_cases h : s u = s v <;> simp [h]
  have numerator : (∑ s : Bits V, spinSign (s u+s v)*W s) = A-B := by
    unfold A B
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro s _
    rw [spinSign_eq_alignment]
    by_cases h : s u = s v <;> simp [h]
  have pos : 0 < A+B := by
    rw [← partition]
    exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  change (∑ s, spinSign (s u+s v)*W s)/(∑ s, W s) ≤ _
  rw [partition,numerator]
  change (A-B)/(A+B) ≤ 1-q
  have also : q*B ≤ B := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right qOne B0
  apply (div_le_iff₀ pos).mpr
  nlinarith only [smaller,also]

end
end PaperA.Ising

namespace PaperA.Ising.GaussianReflection

open scoped Classical BigOperators NNReal
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.FK.Torus.IsingGeometry
open PaperA.Ising PaperA.Ising.Torus PaperA.Ising.Xi PaperA.Ising.StaticWinding PaperA.Relay.Current

noncomputable section
variable {L : ℕ} [NeZero L]

theorem torusCorrelation_le_one_sub_finiteEnergy (hL : 5 ≤ L) (K : ℝ≥0)
    (cold : (K : ℝ) ≤ plusCriticalCoupling) {u v : Vertex L} (distinct : u ≠ v) :
    isingCorrelation (graph L) (fun _ => (K : ℝ)) u v ≤ 1-Real.exp (-16*plusCriticalCoupling) := by
  have localBound := isingCorrelation_le_one_sub_exp_incident (graph L) (fun _ => (K : ℝ))
    (fun _ => K.property) distinct
  have budget : (∑ _ ∈ incidentEdges (graph L) u, (K : ℝ)) ≤ 8*plusCriticalCoupling := by
    rw [Finset.sum_const,nsmul_eq_mul]
    have degree : ((incidentEdges (graph L) u).card : ℝ) ≤ 8 := by exact_mod_cast torus_degree_le_eight hL u
    exact mul_le_mul degree cold K.property (by norm_num)
  exact localBound.trans (sub_le_sub_left (Real.exp_le_exp.mpr (by linarith only [budget])) _)

theorem torusSusceptibility_summed_current_bound_finiteEnergy (hL : 5 ≤ L) (K : ℝ≥0)
    (cold : (K : ℝ) ≤ plusCriticalCoupling) :
    (8*Real.exp (-16*plusCriticalCoupling))*(torusSusceptibility L (K : ℝ))^2 ≤
      (1+8*(K : ℝ)*torusBubble L (K : ℝ))*deriv (torusSusceptibility L) (K : ℝ) +
        8*torusBubble L (K : ℝ)*torusSusceptibility L (K : ℝ) := by
  apply torusSusceptibility_summed_current_bound hL
  intro p hp
  have oriented : ((graph L).src p.1 = p.2.1 ∧ (graph L).dst p.1 = p.2.2) ∨
      ((graph L).src p.1 = p.2.2 ∧ (graph L).dst p.1 = p.2.1) := by
    simpa only [currentFirstExitIndex,Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,
      not_false_eq_true] using hp
  apply torusCorrelation_le_one_sub_finiteEnergy hL K cold
  rcases oriented with ⟨hl,hr⟩ | ⟨hr,hl⟩
  · rw [← hl,← hr]; exact torus_bond_endpoints_ne hL p.1
  · rw [← hl,← hr]; exact (torus_bond_endpoints_ne hL p.1).symm

private theorem spinCharacter_two {V : Type*} [Fintype V] (u v : V) (s : Bits V) :
    zeroFieldSpinCharacter (twoSource u v) s = spinSign (s u+s v) := by
  unfold zeroFieldSpinCharacter twoSource
  rw [add_dotProduct,single_dotProduct,single_dotProduct,one_mul,one_mul]

/-- In the derivative sum, the correlation at an actual bond incident
to the origin contributes its own bond-spin variance. -/
theorem torusSusceptibility_deriv_ge_finiteEnergy (hL : 5 ≤ L) (K : ℝ≥0)
    (cold : (K : ℝ) ≤ plusCriticalCoupling) :
    Real.exp (-16*plusCriticalCoupling) ≤ deriv (torusSusceptibility L) (K : ℝ) := by
  let e := bondOfAnchor hL 0 (0 : Vertex L)
  let G := graph L
  let v := G.dst e
  have root : G.src e = 0 := by
    change (graph L).src (bondOfAnchor hL 0 (0 : Vertex L)) = _
    rw [graph_src_bondOfAnchor]
    funext j
    by_cases h : j = 0
    · subst j
      simp [Function.update_self]
    · simp [Function.update_of_ne h]
  have distinct : (0 : Vertex L) ≠ v := by
    unfold v G at root ⊢
    rw [← root]
    exact torus_bond_endpoints_ne hL e
  let g := isingCorrelation G (fun _ => (K : ℝ)) 0 v
  have g0 : 0 ≤ g := by
    unfold g G
    exact torusSpatialCorrelation_nonneg K.property _
  let η := Real.exp (-16*plusCriticalCoupling)
  have gap : g ≤ 1-η := torusCorrelation_le_one_sub_finiteEnergy hL K cold distinct
  have ηpos : 0 < η := Real.exp_pos _
  have square : g^2 ≤ g := by
    have one : g ≤ 1 := by linarith only [gap,ηpos]
    nlinarith only [mul_le_mul_of_nonneg_left one g0]
  let b := bondSpin G e
  let Z := (currentPartition G Finset.univ (fun _ => K) 0).toReal^2
  let M (x : Vertex L) (f : Bond L) :=
    (totalCurrentEventMass G Finset.univ Finset.univ (fun _ => K)
      (twoSource 0 x + twoSource (G.src f) (G.dst f)) 0
      (fun q => ¬ Reach G (commonPositive q Finset.univ Finset.univ) (G.src f) (G.dst f))).toReal
  have localTerm : M v e/Z ≤ deriv (torusSusceptibility L) (K : ℝ) := by
    rw [deriv_torusSusceptibility_eq_currentResponse]
    change M v e/Z ≤ (∑ x : Vertex L, ∑ f : Bond L, M x f)/Z
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact (Finset.single_le_sum (f := M v) (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ e)).trans
      (Finset.single_le_sum (f := fun x => ∑ f, M x f)
        (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ v))
  have identifies : zeroFieldSpinCharacter (twoSource (0 : Vertex L) v) = b := by
    funext s
    rw [spinCharacter_two]
    change spinSign (s 0+s v) = spinSign (s (G.src e)+s (G.dst e))
    rw [root]
  have weight (s : Bits (Vertex L)) :
      fieldIsingWeight G (fun _ => (K : ℝ)) (fun _ => 0) 1 s = isingWeight G (fun _ => (K : ℝ)) s := by
    simp [fieldIsingWeight,fieldSpinScore]
  have avg : fieldIsingAverage G (fun _ => (K : ℝ)) (fun _ => 0) b = g := by
    unfold fieldIsingAverage fieldIsingPartition g b bondSpin isingCorrelation
    simp only [weight,root,show G.dst e = v from rfl]
  have product : (fun s => b s*b s) = (fun _ => (1 : ℝ)) := by
    funext s
    dsimp [b,bondSpin]
    by_cases h : s (G.src e) = s (G.dst e) <;> simp [spinSign_eq_alignment,h]
  have oneAvg : fieldIsingAverage G (fun _ => (K : ℝ)) (fun _ => 0) (fun _ => 1) = 1 := by
    unfold fieldIsingAverage
    simp only [one_mul]
    exact div_self (fieldIsingPartition_pos _ _ _ _).ne'
  have identity := zeroField_spinBondCovariance_eq_disconnectedMass G (fun _ => K) 0 v e
  dsimp only at identity
  rw [identifies] at identity
  change fieldIsingCovariance G (fun _ => (K : ℝ)) (fun _ => 0) b b = M v e/Z at identity
  rw [fieldIsingCovariance,product,oneAvg,avg,← pow_two] at identity
  rw [← identity] at localTerm
  exact (show η ≤ 1-g^2 by linarith only [gap,square]).trans localTerm

end
end PaperA.Ising.GaussianReflection

end
end NativeTorusSusceptibilityFiniteEnergy

section NativeFourDimensionalInverseSusceptibility

/-! The normalized double-current loss bound gives a common positive
inverse-susceptibility slope on the upper subcritical interval. The
logarithmic bubble estimate absorbs the remaining endpoint term
where the susceptibility is large. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.GaussianReflection

noncomputable section
open scoped Classical BigOperators NNReal Topology
open Filter PaperA.Ising.Xi

private theorem bubble_small_relative_to_large_susceptibility (A η : ℝ) (ηpos : 0 < η) :
    ∃ M ≥ (1 : ℝ), ∀ χ ≥ M, ∀ B ≤ 81+80*A^2*Real.log χ, B ≤ (η/2)*χ := by
  let C := 81+160*A^2
  let s := max 1 (2*C/η)
  have sOne : 1 ≤ s := le_max_left _ _
  have spos := zero_lt_one.trans_le sOne
  refine ⟨s^2,by nlinarith only [sOne,mul_nonneg (sub_nonneg.mpr sOne) (sub_nonneg.mpr sOne)],?_⟩
  intro χ hχ B hB
  have χpos : 0 < χ := (sq_pos_of_pos spos).trans_le hχ
  let t := Real.sqrt χ
  have st : s ≤ t := (Real.le_sqrt (by positivity) χpos.le).mpr hχ
  have tOne := sOne.trans st
  have tpos := spos.trans_le st
  have tSq : t^2 = χ := Real.sq_sqrt χpos.le
  have log : Real.log χ ≤ 2*t := by
    rw [← tSq,Real.log_pow]
    have b := Real.log_le_sub_one_of_pos tpos
    norm_num
    linarith only [b]
  have big : C ≤ (η/2)*t := by
    have div : 2*C/η ≤ t := (le_max_right _ _).trans st
    have gain := (div_le_iff₀ ηpos).mp div
    nlinarith only [gain]
  calc
    B ≤ 81+80*A^2*Real.log χ := hB
    _ ≤ 81+80*A^2*(2*t) :=
      add_le_add_right (mul_le_mul_of_nonneg_left log (by positivity : 0 ≤ 80*A^2)) 81
    _ ≤ C*t := by unfold C; nlinarith only [tOne]
    _ ≤ (η/2)*χ := by
      rw [← tSq]
      have h := mul_le_mul_of_nonneg_right big tpos.le
      nlinarith only [h]

private theorem even_torusSusceptibility_eventually_bounded {K₁ : ℝ} (hK₁ : 0 < K₁)
    (cold : K₁ < plusCriticalCoupling) :
    ∃ B ≥ (1 : ℝ), ∀ᶠ N : ℕ in atTop, ∀ [NeZero (2*N)], 5 ≤ 2*N →
      ∀ t ∈ Set.Icc 0 K₁, torusSusceptibility (2*N) t ≤ B := by
  obtain ⟨B,hB,period⟩ := torusSusceptibility_bounded_below_subcritical hK₁ cold
  have tend : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2*n by omega) tendsto_id
  exact ⟨B,hB,tend.eventually period⟩

/-- The native four-dimensional inverse-susceptibility slope, with a
constant independent of the subcritical interval's upper endpoint. -/
theorem nativeInverseSusceptibilityLower : NativeInverseSusceptibilityLower := by
  apply nativeInverseSusceptibilityLower_iff_currentSusceptibilityLower.mpr
  let η := Real.exp (-16*plusCriticalCoupling)
  let A := plusCriticalCoupling⁻¹
  let C := max 1 (8*plusCriticalCoupling)
  have ηpos : 0 < η := Real.exp_pos _
  have COne : 1 ≤ C := le_max_left _ _
  have Cpos := zero_lt_one.trans_le COne
  have KcPos := plusCriticalCoupling_pos
  obtain ⟨M,_,absorb⟩ := bubble_small_relative_to_large_susceptibility A η ηpos
  obtain ⟨Kstar,star,large⟩ := native_eventually_torusSusceptibility_ge_nearCritical M
  have halfPos : 0 < plusCriticalCoupling/2 := by linarith only [KcPos]
  obtain ⟨B₀,B₀one,compact⟩ := even_torusSusceptibility_eventually_bounded (halfPos.trans star.1) star.2
  have B₀pos := zero_lt_one.trans_le B₀one
  let c := min (η/B₀^2) (4*η/C)
  have cpos : 0 < c := lt_min (by positivity) (by positivity)
  refine ⟨c,cpos,?_⟩
  intro K₁ hK₁
  obtain ⟨B₁,_,bound⟩ := even_torusSusceptibility_eventually_bounded (halfPos.trans hK₁.1) hK₁.2
  have fits : ∀ᶠ N : ℕ in atTop, B₁ ≤ (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop B₁
  filter_upwards [large,compact,bound,fits] with N heavy bounded below fit
  intro _ size K hK Knonneg
  let t : ℝ≥0 := ⟨K,Knonneg⟩
  let χ := torusSusceptibility (2*N) K
  let B := torusBubble (2*N) K
  let R := deriv (torusSusceptibility (2*N)) K
  have Kpos := halfPos.trans_le hK.1
  have cold := hK.2.trans hK₁.2.le
  have χone : 1 ≤ χ := one_le_torusSusceptibility Knonneg
  have χ0 : 0 ≤ χ := zero_le_one.trans χone
  have B0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have Rη : η ≤ R := torusSusceptibility_deriv_ge_finiteEnergy size t cold
  have R0 := ηpos.le.trans Rη
  change c*χ^2 ≤ (1+B)*torusSusceptibilityCurrentResponse (2*N) t
  rw [← deriv_torusSusceptibility_eq_currentResponse (2*N) t]
  change c*χ^2 ≤ (1+B)*R
  by_cases near : Kstar ≤ K
  · have hA : (16*K)⁻¹ ≤ A :=
      (inv_le_inv₀ (by positivity) KcPos).mpr (by linarith only [hK.1,KcPos])
    have logBound : B ≤ 81+80*A^2*Real.log χ :=
      torusBubble_le_log_susceptibility size Kpos hA ((below size K ⟨Knonneg,hK.2⟩).trans fit)
    have small : B ≤ (η/2)*χ := absorb χ (heavy size K near) B logBound
    have total : (8*η)*χ^2 ≤ (1+8*K*B)*R+8*B*χ :=
      torusSusceptibility_summed_current_bound_finiteEnergy size t cold
    have endpoint := mul_le_mul_of_nonneg_right small χ0
    have main : (4*η)*χ^2 ≤ (1+8*K*B)*R := by nlinarith only [total,endpoint]
    have coef : 1+8*K*B ≤ C*(1+B) := by
      have scale : 8*K ≤ C := (mul_le_mul_of_nonneg_left cold (by norm_num : (0 : ℝ) ≤ 8)).trans (le_max_right _ _)
      have := mul_le_mul_of_nonneg_right scale B0
      nlinarith only [this,COne]
    calc
      _ ≤ (4*η/C)*χ^2 := mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
      _ ≤ (1+B)*R := by
        rw [div_mul_eq_mul_div]
        apply (div_le_iff₀ Cpos).mpr
        have h := main.trans (mul_le_mul_of_nonneg_right coef R0)
        simpa only [mul_assoc,mul_left_comm,mul_comm] using h
  · have cap : χ ≤ B₀ := bounded size K ⟨Knonneg,le_of_not_ge near⟩
    have sq := pow_le_pow_left₀ χ0 cap 2
    calc
      _ ≤ (η/B₀^2)*χ^2 := mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
      _ ≤ η := by
        rw [div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_pos B₀pos)]
        exact mul_le_mul_of_nonneg_left sq ηpos.le
      _ ≤ (1+B)*R := by
        have h := mul_le_mul_of_nonneg_right (by linarith only [B0] : 1 ≤ 1+B) R0
        rw [one_mul] at h
        exact Rη.trans h

end
end PaperA.Ising.GaussianReflection

namespace PaperA.CompletePauliLift

open PaperA.Ising.GaussianReflection

/-- Appendix O.3 with the positive-field differential inequality
as its sole remaining Ising input. -/
theorem native_critical_protection_of_magneticBubble
    (magneticResponse : NativeRayMagneticBubbleResponseLower) : UniformNativeCriticalProtection :=
  native_critical_protection_of_inverseSlope_and_magneticBubble nativeInverseSusceptibilityLower magneticResponse

end PaperA.CompletePauliLift

end
end NativeFourDimensionalInverseSusceptibility
-/
-- P1 END PaperA.NativeFourDimensionalInverseSusceptibility

-- P1 SOURCE PaperA.NativeFourDimensionalMagneticResponse block
/-
module

public import PaperA.NativeFourDimensionalPointwiseCut
public import PaperA.IsingMagneticDifferentialIntegration
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! The subcritical ray estimate obtained from the finite periodic
magnetic differential inequality. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.StaticWinding

noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.Ising

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Magnetization with the uniform site-field parameter. -/
def uniformFieldMagnetization (G : Graph V E) (K : E → ℝ) (u : V) (t : ℝ) : ℝ :=
  fieldIsingMagnetization G K (fun _ => 1) u t

theorem uniformFieldMagnetization_eq_average (G : Graph V E) (K : E → ℝ) (u : V) (t : ℝ) :
    uniformFieldMagnetization G K u t = fieldIsingAverage G K (fun _ => t) (siteSpin u) := by
  simp only [uniformFieldMagnetization,fieldIsingMagnetization,fieldIsingAverage,siteSpin,fieldIsingPartition,
    fieldIsingWeight,fieldSpinScore,Finset.mul_sum,one_mul]

theorem uniformFieldMagnetization_contDiff (G : Graph V E) (K : E → ℝ) (u : V) :
    ContDiff ℝ 2 (uniformFieldMagnetization G K u) := by
  have smooth (s : Bits V) : ContDiff ℝ 2 (fun t => fieldIsingWeight G K (fun _ => 1) t s) := by
    unfold fieldIsingWeight
    exact contDiff_const.mul (Real.contDiff_exp.comp (contDiff_id.mul contDiff_const))
  unfold uniformFieldMagnetization fieldIsingMagnetization fieldIsingPartition
  apply ContDiff.div
  · exact ContDiff.sum (fun s _ => contDiff_const.mul (smooth s))
  · exact ContDiff.sum (fun s _ => smooth s)
  · intro t
    exact (fieldIsingPartition_pos G K _ t).ne'

private theorem abs_uniformFieldMagnetization_lt_one (G : Graph V E) (K : E → ℝ) (u : V) (t : ℝ) :
    |uniformFieldMagnetization G K u t| < 1 := by
  let w := fieldIsingWeight G K (fun _ => 1) t
  have pos (s : Bits V) : 0 < w s := by unfold w fieldIsingWeight isingWeight; positivity
  have nonneg (s : Bits V) : 0 ≤ w s := (pos s).le
  have spinBound (s : Bits V) : -1 ≤ spinSign (s u) ∧ spinSign (s u) ≤ 1 := by
    unfold spinSign
    split <;> norm_num
  have zPos := fieldIsingPartition_pos G K (fun _ => 1) t
  apply abs_lt.mpr
  constructor
  · apply (lt_div_iff₀ zPos).mpr
    change -1*(∑ s, w s) < ∑ s, spinSign (s u)*w s
    rw [Finset.mul_sum]
    apply Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_right (spinBound s).1 (nonneg s))
    refine ⟨0,Finset.mem_univ _,?_⟩
    change -1*w 0 < spinSign 0*w 0
    rw [spinSign_zero]
    exact mul_lt_mul_of_pos_right (by norm_num) (pos _)
  · apply (div_lt_iff₀ zPos).mpr
    change (∑ s, spinSign (s u)*w s) < 1*(∑ s, w s)
    rw [Finset.mul_sum]
    apply Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_right (spinBound s).2 (nonneg s))
    refine ⟨fun _ => 1,Finset.mem_univ _,?_⟩
    rw [spinSign_one]
    exact mul_lt_mul_of_pos_right (by norm_num) (pos _)

theorem deriv_uniformFieldMagnetization_pos (G : Graph V E) (K : E → ℝ)
    (ferro : ∀ e, 0 ≤ K e) (u : V) (t : ℝ) :
    0 < deriv (uniformFieldMagnetization G K u) t := by
  have response := hasDerivAt_fieldIsingAverage_affine G K (fun _ => 0) (fun _ => 0) (fun _ => 1)
    (siteSpin u) t
  have eq (s : ℝ) : isingAffineCouplings K (fun _ => 0) s = K := by
    funext e
    simp [isingAffineCouplings]
  dsimp only at response
  simp only [eq,mul_one,one_mul,zero_mul,Finset.sum_const_zero,zero_add] at response
  simp_rw [← uniformFieldMagnetization_eq_average] at response
  rw [response.deriv]
  have self : fieldIsingCovariance G K (fun _ => t) (siteSpin u) (siteSpin u) =
      1-(uniformFieldMagnetization G K u t)^2 := by
    unfold fieldIsingCovariance
    rw [uniformFieldMagnetization_eq_average,sq]
    have square : (fun s => siteSpin u s * siteSpin u s) = fun _ => 1 := by
      funext s
      unfold siteSpin spinSign
      split <;> norm_num
    have const : fieldIsingAverage G K (fun _ => t) (fun _ => 1) = 1 := by
      simp only [fieldIsingAverage,one_mul]
      exact div_self (fieldIsingPartition_pos _ _ _ _).ne'
    rw [square,const]
  have strict : 0 < fieldIsingCovariance G K (fun _ => t) (siteSpin u) (siteSpin u) := by
    rw [self]
    have inside := abs_lt.mp (abs_uniformFieldMagnetization_lt_one G K u t)
    nlinarith only [mul_pos (sub_pos.mpr inside.2) (by linarith only [inside.1] :
      0 < 1+uniformFieldMagnetization G K u t)]
  exact strict.trans_le (Finset.single_le_sum (f := fun z =>
    fieldIsingCovariance G K (fun _ => t) (siteSpin u) (siteSpin z))
    (fun z _ => fieldIsingCovariance_site_nonneg G K ferro (fun _ => t) u z) (Finset.mem_univ u))

end
end PaperA.Ising.StaticWinding

namespace PaperA.CompletePauliLift

noncomputable section
open scoped Classical NNReal
open Filter PaperA.Ising.Xi PaperA.Ising.GaussianReflection PaperA.Ising.FreeLatticeBox
open PaperA.Cubical PaperA.FK.Torus PaperA.Ising.StaticWinding PaperA.Ising.Torus PaperA.LowTemperature

/-- The native finite-periodic magnetic differential inequality after
bounding its coefficient at the logarithmic bubble scale. For a fixed
coupling deficit the bound holds on the whole indicated field interval
for all sufficiently large even periods. -/
def NativeRayMagneticResponseLower : Prop :=
  ∃ a > (0 : ℝ), ∃ dMax > (0 : ℝ),
    ∀ δ ∈ Set.Ioo 0 dMax, δ < plusCriticalCoupling →
      ∀ᶠ N : ℕ in atTop, ∀ [NeZero (2*N)], ∀ _ : 5 ≤ 2*N,
        ∀ u : Vertex (2*N), ∀ t ∈ Set.Ioo 0 (9*δ),
          let m := uniformFieldMagnetization (graph (2*N)) (fun _ => plusCriticalCoupling-δ) u
          a/(1+|Real.log δ|)^3*t*(deriv m t)^4 ≤ -deriv (deriv m) t

theorem nativeSubcriticalRayMagnetizationUpper_of_magneticResponse
    (input : NativeRayMagneticResponseLower) :
    ∃ C ≥ (1 : ℝ), ∃ hMax > (0 : ℝ), hMax ≤ 1 ∧ hMax ≤ plusCriticalCoupling ∧
      NativeSubcriticalRayMagnetizationUpper C hMax := by
  obtain ⟨a,aPos,dMax,dMaxPos,response⟩ := input
  let hMax := min (dMax/2) (min (plusCriticalCoupling/2) (Real.exp (-1)))
  have hMaxPos : 0 < hMax := lt_min (by positivity) (lt_min (by positivity [plusCriticalCoupling_pos]) (Real.exp_pos _))
  have small : hMax ≤ Real.exp (-1) := (min_le_right _ _).trans (min_le_right _ _)
  have essentiallyCritical : hMax ≤ plusCriticalCoupling/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hMaxK : hMax < plusCriticalCoupling := essentiallyCritical.trans_lt (by linarith only [plusCriticalCoupling_pos])
  let D := (2/(3*a))^(1/3 : ℝ)
  let c := 6*D*(9 : ℝ)^(1/3 : ℝ)
  have DPos : 0 < D := by unfold D; positivity
  refine ⟨max 1 c,le_max_left _ _,hMax,hMaxPos,?_,hMaxK.le,?_⟩
  · exact small.trans (by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by norm_num))
  intro h hp hK hMax'
  have less : h < plusCriticalCoupling := hMax'.trans_lt hMaxK
  have valid : h ∈ Set.Ioo 0 dMax :=
    ⟨hp,((hMax'.trans (min_le_left _ _)).trans_lt (by linarith only [dMaxPos]))⟩
  have z : Real.log h ≤ -1 := (Real.log_le_iff_le_exp hp).mpr (hMax'.trans small)
  let L := |Real.log h|
  have LOne : (1 : ℝ) ≤ L := by
    unfold L
    rw [abs_of_nonpos (by linarith only [z] : Real.log h ≤ 0)]
    linarith only [z]
  have logPos : 0 < 1+L := by linarith only [LOne]
  have rate : 0 < a/(1+L)^3 := div_pos aPos (pow_pos logPos 3)
  unfold latticeBulkMagnetization
  apply ciSup_le
  intro r
  obtain ⟨N,hResponse,hSize⟩ := ((response h valid less).and (eventually_ge_atTop (2*r+5))).exists
  letI : NeZero (2*N) := ⟨by omega⟩
  have large : 5 ≤ 2*N := by omega
  let i := boxEmbedding large (show 2*r+1 ≤ 2*N by omega)
  let G := graph (2*N)
  let K : BoxBond r → ℝ := fun _ => plusCriticalCoupling-h
  let J : Bond (2*N) → ℝ := fun _ => plusCriticalCoupling-h
  let u := i.vertex (center r)
  let m := uniformFieldMagnetization G J u
  have ferro₁ (e : BoxBond r) : 0 ≤ K e := sub_nonneg.mpr hK
  have ferro₂ (e : Bond (2*N)) : 0 ≤ J e := sub_nonneg.mpr hK
  have comparison := field_magnetization_le_of_embedding i
    (K := K) (J := J) (b := fun _ => 9*h) (c := fun _ => 9*h)
    ferro₁ ferro₂ (fun _ => by positivity) (fun _ => by positivity) (fun _ => le_rfl) (fun _ => le_rfl) (center r)
  have coupling : latticeFreeBoxField ⟨plusCriticalCoupling-h,sub_nonneg.mpr hK⟩ r (9*h) ≤ m (9*h) := by
    exact comparison.trans_eq (uniformFieldMagnetization_eq_average G J u (9*h)).symm
  have smooth := uniformFieldMagnetization_contDiff G J u
  have integrated := magnetization_le_cubic_of_response (m := m) rate (show 0 < 9*h by positivity)
    (fieldIsingMagnetization_zero G J (fun _ => 1) u)
    (fun t _ => smooth.differentiable (by decide) t)
    (fun t _ => deriv_uniformFieldMagnetization_pos G J ferro₂ u t)
    (fun t _ => smooth.differentiable_deriv_two t)
    (hResponse large u)
  have identity : (2/(3*(a/(1+L)^3)))^(1/3 : ℝ) = D*(1+L) := by
    have split : 2/(3*(a/(1+L)^3)) = (2/(3*a))*(1+L)^3 := by
      field_simp [aPos.ne',logPos.ne']
    rw [split,Real.mul_rpow (by positivity) (by positivity),← Real.rpow_natCast _ 3,
      ← Real.rpow_mul logPos.le]
    norm_num [D]
  rw [identity,Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 9) hp.le] at integrated
  have collapse : 1+L ≤ 2*L := by linarith only [LOne]
  have weighted := mul_le_mul_of_nonneg_left collapse
    (show 0 ≤ 3*D*(9 : ℝ)^(1/3 : ℝ)*h^(1/3 : ℝ) by positivity)
  have optimize : 3*(D*(1+L))*((9 : ℝ)^(1/3 : ℝ)*h^(1/3 : ℝ)) ≤
      c*(h^(1/3 : ℝ)*L) := by
    unfold c
    nlinarith only [weighted]
  exact coupling.trans (integrated.trans (optimize.trans
    (mul_le_mul_of_nonneg_right (le_max_right 1 c) (by positivity))))

theorem native_critical_protection_of_inverseSlope_pointwise_and_magneticResponse
    (inverseSlope : NativeInverseSusceptibilityLower)
    (pointwise : NativeNoCutPointwiseLower)
    (magneticResponse : NativeRayMagneticResponseLower) : UniformNativeCriticalProtection := by
  obtain ⟨C,hC,hMax,hMaxPos,hMaxOne,hMaxK,ray⟩ :=
    nativeSubcriticalRayMagnetizationUpper_of_magneticResponse magneticResponse
  exact native_critical_protection_of_inverseSlope_pointwise_and_ray hC hMaxPos hMaxOne hMaxK inverseSlope pointwise ray

end
end PaperA.CompletePauliLift

-/
-- P1 END PaperA.NativeFourDimensionalMagneticResponse

-- P1 SOURCE PaperA.NativeFourDimensionalPointwiseCut block
/-
module

public import PaperA.NativeFourDimensionalMagnetizationRay

/-! Summing a pointwise lower bound below the native cut scale in
dimension four. The finite free cubes in the pointwise lower bound
can be exhausted simultaneously for the sites in the sum. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.Xi

noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.Ising.FreeLatticeBox PaperA.Ising.GaussianReflection

/-- Two-point function of the free exhaustion for a displacement
specified by a site in the radius-r cube. -/
def nativeBulkTwoPoint (K : ℝ) {r : ℕ} (v : BoxVertex r) : ℝ :=
  ⨆ R : {R : ℕ // r ≤ R}, isingCorrelation (boxGraph R.val) (fun _ => K)
    (center R.val) (centerVertices R.property v)

private def sectorEmbedding (r : ℕ) : (Axis → Fin (r-1)) ↪ BoxVertex r where
  toFun i a := ⟨r+2+(i a).val,by have := (i a).isLt; omega⟩
  inj' := by
    intro i j eq
    funext a
    apply Fin.ext
    have he := congrArg (fun v : BoxVertex r => (v a).val) eq
    change r+2+(i a).val = r+2+(j a).val at he
    omega

/-- Only displacements with all four coordinates between 2 and r
are needed from the pointwise lower estimate below the cut scale.
Use the 1/10 threshold with the linear crossing prefactor of the
reflected-current lower bound. -/
def NativeNoCutPointwiseLower : Prop :=
  ∃ c > (0 : ℝ), ∃ K₀ ∈ Set.Ioo 0 plusCriticalCoupling,
    ∀ K ∈ Set.Ioo K₀ plusCriticalCoupling, ∀ r : ℕ, 2 ≤ r →
      (∀ S : Finset (BoxVertex r), center r ∈ S → Disjoint S (boxOuterBoundary r) →
        (1 : ℝ)/10 < linearExitCoefficient (boxGraph r) K S (center r)) →
      ∀ v : BoxVertex r, (∀ a, r+2 ≤ (v a).val) →
        c/((r : ℝ)^2*(1+Real.log (r : ℝ))) ≤ nativeBulkTwoPoint K v

theorem centered_correlation_mono {K : ℝ} (Kpos : 0 < K)
    {r R S : ℕ} (hr : r ≤ R) (hRS : R ≤ S) (v : BoxVertex r) :
    isingCorrelation (boxGraph R) (fun _ => K) (center R) (centerVertices hr v) ≤
      isingCorrelation (boxGraph S) (fun _ => K) (center S)
        (centerVertices (hr.trans hRS) v) := by
  let i := centerEmbedding hRS
  have cmp := sourceCorrelation_le_embedding i (fun _ => Real.tanh K)
    (fun _ => ⟨(native_xi_positive_tanh Kpos).le,(Real.tanh_lt_one _).le⟩) (center R) (centerVertices hr v)
  have trans : centerVertices hRS (centerVertices hr v) = centerVertices (hr.trans hRS) v := by
    funext a
    apply Fin.ext
    simp only [centerVertices_val]
    omega
  change _ ≤ sourceCorrelation (boxGraph S) (fun _ => Real.tanh K)
    (centerVertices hRS (center R)) (centerVertices hRS (centerVertices hr v)) at cmp
  rw [centerVertices_center,trans] at cmp
  simpa only [isingCorrelation_eq_source _ _ (fun _ => Kpos.le),Function.comp_def] using cmp

/-- The factor 32 accounts for the positive sector and for taking a
common finite cube below the pointwise supremum. -/
theorem nativeNoCutSusceptibilityLower_of_pointwise
    (input : NativeNoCutPointwiseLower) : NativeNoCutSusceptibilityLower := by
  obtain ⟨c,cPos,K₀,hK₀,lower⟩ := input
  refine ⟨c/32,by positivity,K₀,hK₀,?_⟩
  intro K hK r hr absent
  have Kpos := hK₀.1.trans hK.1
  have absentLinear (S : Finset (BoxVertex r)) (root : center r ∈ S)
      (inside : Disjoint S (boxOuterBoundary r)) :
      (1 : ℝ)/10 < linearExitCoefficient (boxGraph r) K S (center r) := by
    apply lt_of_not_ge
    intro small
    exact absent ⟨S,root,inside,(finiteExitCoefficient_le_linear_exit (boxGraph r) Kpos.le S (center r)).trans small⟩
  let J := Axis → Fin (r-1)
  let v : J ↪ BoxVertex r := sectorEmbedding r
  let d := (r : ℝ)^2*(1+Real.log (r : ℝ))
  have rOne : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have rPos := zero_lt_one.trans_le rOne
  have logNonneg := Real.log_nonneg rOne
  have dPos : 0 < d := mul_pos (sq_pos_of_pos rPos) (by linarith only [logNonneg])
  let b := c/d/2
  have bPos : 0 < b := by positivity
  have point (j : J) :
      ∃ R : {R : ℕ // r ≤ R}, b ≤ isingCorrelation (boxGraph R.val) (fun _ => K)
        (center R.val) (centerVertices R.property (v j)) := by
    have h := lower K hK r hr absentLinear (v j) (fun a =>
      show r+2 ≤ r+2+(j a).val by omega)
    by_contra! contra
    have cap : nativeBulkTwoPoint K (v j) ≤ b := by
      unfold nativeBulkTwoPoint
      letI : Nonempty {R : ℕ // r ≤ R} := ⟨⟨r,le_rfl⟩⟩
      exact ciSup_le (fun R => (contra R).le)
    have bb : c/d = 2*b := by unfold b; ring
    change c/d ≤ nativeBulkTwoPoint K (v j) at h
    linarith only [h,cap,bb,bPos]
  choose R hR using point
  let Z := max r (Finset.univ.sup (fun j => (R j).val))
  have fits : r ≤ Z := le_max_left _ _
  let embedding := v.trans (centerVertices fits)
  have every (j : J) :
      b ≤ isingCorrelation (boxGraph Z) (fun _ => K) (center Z) (embedding j) := by
    have large : (R j).val ≤ Z := (Finset.le_sup (f := fun j => (R j).val)
      (Finset.mem_univ j)).trans (le_max_right _ _)
    exact (hR j).trans (centered_correlation_mono Kpos (R j).property large (v j))
  have mass : (Fintype.card J : ℝ)*b ≤ freeCubeSusceptibility K Z := by
    unfold freeCubeSusceptibility
    calc
      _ = ∑ _j : J, b := by simp
      _ ≤ ∑ j : J, isingCorrelation (boxGraph Z) (fun _ => K) (center Z) (embedding j) :=
        Finset.sum_le_sum (fun j _ => every j)
      _ = ∑ z ∈ Finset.univ.map embedding, isingCorrelation (boxGraph Z) (fun _ => K) (center Z) z :=
        (Finset.sum_map ..).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun z _ _ => by
        rw [isingCorrelation_eq_source _ _ (fun _ => Kpos.le)]
        exact sourceCorrelation_nonneg _ _ (fun _ => (native_xi_positive_tanh Kpos).le) _ _)
  have card : (Fintype.card J : ℝ) = ((r : ℝ)-1)^4 := by
    dsimp only [J]
    rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_sub (by omega : 1 ≤ r),
      Nat.cast_one,show Fintype.card Axis = 4 from rfl]
  have half : (r : ℝ)/2 ≤ (r : ℝ)-1 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have count : (r : ℝ)^4/16 ≤ (Fintype.card J : ℝ) := by
    rw [card,show (r : ℝ)^4/16 = ((r : ℝ)/2)^4 by ring]
    exact pow_le_pow_left₀ (by positivity) half 4
  refine ⟨Z,?_⟩
  apply le_trans _ ((mul_le_mul_of_nonneg_right count bPos.le).trans mass)
  apply le_of_eq
  unfold b d
  field_simp [rPos.ne', (by linarith only [logNonneg] : 1+Real.log (r : ℝ) ≠ 0)]
  <;> ring

end
end PaperA.Ising.Xi

namespace PaperA.CompletePauliLift
open PaperA.Ising.Xi PaperA.Ising.GaussianReflection PaperA.LowTemperature

theorem native_critical_protection_of_inverseSlope_pointwise_and_ray
    {C hMax : ℝ} (hC : 1 ≤ C) (hMaxPos : 0 < hMax) (hMaxOne : hMax ≤ 1)
    (hMaxK : hMax ≤ plusCriticalCoupling) (inverseSlope : NativeInverseSusceptibilityLower)
    (pointwise : NativeNoCutPointwiseLower)
    (ray : NativeSubcriticalRayMagnetizationUpper C hMax) : UniformNativeCriticalProtection :=
  native_critical_protection_of_susceptibility_inputs_and_ray hC hMaxPos hMaxOne hMaxK
    inverseSlope (nativeNoCutSusceptibilityLower_of_pointwise pointwise) ray

end PaperA.CompletePauliLift

-/
-- P1 END PaperA.NativeFourDimensionalPointwiseCut

-- P1 SOURCE PaperA.NativeFourDimensionalSusceptibilityFromReflectionAverage block
/-
module

public import PaperA.NativeFourDimensionalBulkBoundarySum
public import PaperA.NativeFourDimensionalMagneticResponse
public import PaperA.NativeFourDimensionalNearReflectionSum

section NativeFourDimensionalFoldedBoundaryScales

/-! A cut contained in the interior of a smaller centered cube has
the same linear exit weight in every larger centered cube. This lets
the reflected-sum lower bound be used simultaneously at smaller scales. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.Xi

noncomputable section
open scoped Classical BigOperators NNReal
open PaperA.FK PaperA.Ising.FreeLatticeBox PaperA.Ising.Torus

private theorem linearExit_eq_exitWeight {V E : Type*} [Fintype V] [Fintype E]
    (G : Graph V E) {K : ℝ} (hK : 0 < K) (S : Finset V) (o : V) :
    linearExitCoefficient G K S o = K / Real.tanh K *
      ∑ j : E × V × V, exitWeight G (fun _ => Real.tanh K) S o j := by
  unfold linearExitCoefficient exitWeight
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs
  · field_simp [(native_xi_positive_tanh hK).ne']
  · exact (mul_zero _).symm

theorem linearExit_centeredCube_eq_of_disjoint_boundary {r R : ℕ} (fit : r ≤ R)
    {K : ℝ} (hK : 0 < K) (S : Finset (BoxVertex r)) (int : Disjoint S (boxOuterBoundary r)) :
    linearExitCoefficient (boxGraph R) K (S.map (centerVertices fit)) (center R) =
      linearExitCoefficient (boxGraph r) K S (center r) := by
  let g := centerEmbedding fit
  have localInterior (v : BoxVertex r) (hv : v ∈ S) : ∀ j, 0 < (v j).val ∧ (v j).val < 2*r :=
    (not_mem_boxOuterBoundary_iff v).mp (Finset.disjoint_left.mp int hv)
  have cover (e : BoxBond R) (he : (boxGraph R).src e ∈ S.map g.vertex ∨ (boxGraph R).dst e ∈ S.map g.vertex) :
      e ∈ Set.range g.edge := centerEmbedding_covers_interior fit S localInterior e he
  rw [← centerVertices_center fit,linearExit_eq_exitWeight _ hK,linearExit_eq_exitWeight _ hK]
  exact congrArg (fun a : ℝ => K / Real.tanh K * a) (g.sum_exitWeight_map (fun _ => Real.tanh K) S (center r) cover)

theorem noSmallCut_centeredCube_of_larger {r R : ℕ} (fit : r ≤ R) {K θ : ℝ} (hK : 0 < K)
    (noCut : ∀ S : Finset (BoxVertex R), center R ∈ S → Disjoint S (boxOuterBoundary R) →
      θ < linearExitCoefficient (boxGraph R) K S (center R)) :
    ∀ S : Finset (BoxVertex r), center r ∈ S → Disjoint S (boxOuterBoundary r) →
      θ < linearExitCoefficient (boxGraph r) K S (center r) := by
  intro S root int
  let T := S.map (centerVertices fit)
  have center : center R ∈ T := centerVertices_center fit ▸ Finset.mem_map_of_mem (centerVertices fit) root
  have inner : Disjoint T (boxOuterBoundary R) := by
    apply Finset.disjoint_left.mpr
    intro w hw
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hw
    apply (not_mem_boxOuterBoundary_iff _).mpr
    intro j
    have bounds := (not_mem_boxOuterBoundary_iff v).mp (Finset.disjoint_left.mp int hv) j
    rw [centerVertices_val]
    omega
  have bound := noCut T center inner
  rwa [show T = S.map (centerVertices fit) from rfl,linearExit_centeredCube_eq_of_disjoint_boundary fit hK S int] at bound

/-- The reflected sum has the same positive lower bound at every
positive radius below a cube with no small cut. -/
theorem native_bulk_boundarySum_uniform_lower_at_smaller_scale {r R : ℕ} (hr : 0 < r) (fit : r ≤ R)
    (K : ℝ≥0) (hK : 0 < (K : ℝ)) (cold : (K : ℝ) < plusCriticalCoupling)
    (noCut : ∀ S : Finset (BoxVertex R), center R ∈ S → Disjoint S (boxOuterBoundary R) →
      (1 : ℝ)/10 < linearExitCoefficient (boxGraph R) (K : ℝ) S (center R)) :
    (1 : ℝ)/10 * Real.exp (-72*plusCriticalCoupling) ≤ bulkWindowBoundarySum (K : ℝ) r :=
  native_bulk_boundarySum_uniform_lower_of_box_noSmallCut hr K hK cold
    (noSmallCut_centeredCube_of_larger fit hK noCut)

end
end PaperA.Ising.Xi

end
end NativeFourDimensionalFoldedBoundaryScales

section NativeFourDimensionalMagneticBubble

/-! The three inputs to the critical protection proposition, expressed
in terms of the native zero-field and positive-field responses and the
pointwise lower bound below the cut scale. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.CompletePauliLift

noncomputable section
open scoped Classical
open Filter PaperA.Cubical PaperA.Ising.Xi PaperA.Ising.GaussianReflection PaperA.FK.Torus
open PaperA.Ising.StaticWinding PaperA.Ising.Torus PaperA.LowTemperature

/-- The subcritical magnetic differential inequality stated with the
zero-field bubble diagram on the same periodic volume. -/
def NativeRayMagneticBubbleResponseLower : Prop :=
  ∃ a > (0 : ℝ), ∃ dMax > (0 : ℝ),
    ∀ δ ∈ Set.Ioo 0 dMax, δ < plusCriticalCoupling →
      ∀ᶠ N : ℕ in atTop, ∀ [NeZero (2*N)], ∀ _ : 5 ≤ 2*N,
        ∀ u : Vertex (2*N), ∀ t ∈ Set.Ioo 0 (9*δ),
          let K := plusCriticalCoupling-δ
          let m := uniformFieldMagnetization (graph (2*N)) (fun _ => K) u
          a/(1+torusBubble (2*N) K)^3*t*(deriv m t)^4 ≤ -deriv (deriv m) t

theorem nativeRayMagneticResponseLower_of_bubble
    (inverseSlope : NativeInverseSusceptibilityLower)
    (magneticResponse : NativeRayMagneticBubbleResponseLower) :
    NativeRayMagneticResponseLower := by
  obtain ⟨B,Bpos,bubble⟩ := native_eventually_torusBubble_le_log_deficit inverseSlope
  obtain ⟨a,aPos,dMax,dMaxPos,response⟩ := magneticResponse
  have KcPos : 0 < plusCriticalCoupling := plusCriticalCoupling_pos
  refine ⟨a/B^3,by positivity,min dMax (plusCriticalCoupling/2),lt_min dMaxPos (by positivity),?_⟩
  intro δ hδ hK
  have Kmem : plusCriticalCoupling-δ ∈ Set.Ioo (plusCriticalCoupling/2) plusCriticalCoupling := by
    have lt : δ < plusCriticalCoupling/2 := hδ.2.trans_le (min_le_right _ _)
    exact ⟨by linarith only [lt],sub_lt_self _ hδ.1⟩
  have interval : δ ∈ Set.Ioo 0 dMax := ⟨hδ.1,hδ.2.trans_le (min_le_left _ _)⟩
  set K := plusCriticalCoupling-δ
  filter_upwards [bubble K Kmem,response δ interval hK] with N estimate derivative
  intro _ hL u t ht
  let m := uniformFieldMagnetization (graph (2*N)) (fun _ => K) u
  let L := 1+|Real.log δ|
  have Lpos : 0 < L := by unfold L; positivity
  have bNonneg : 0 ≤ torusBubble (2*N) K := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have bPos : 0 < 1+torusBubble (2*N) K := by linarith only [bNonneg]
  have upper := estimate hL
  rw [show plusCriticalCoupling-K = δ by unfold K; ring] at upper
  have denominator : (1+torusBubble (2*N) K)^3 ≤ (B*L)^3 :=
    pow_le_pow_left₀ bPos.le upper 3
  have ratio := div_le_div_of_nonneg_left aPos.le (pow_pos bPos 3) denominator
  rw [mul_pow,← div_div] at ratio
  have bound : a/B^3/L^3*t*(deriv m t)^4 ≤ a/(1+torusBubble (2*N) K)^3*t*(deriv m t)^4 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ratio ht.1.le) (by positivity)
  exact bound.trans (derivative hL u t ht)

/-- Appendix O.3, conditional on the three microscopic Ising bounds. -/
theorem native_critical_protection_of_inverseSlope_pointwise_and_magneticBubble
    (inverseSlope : NativeInverseSusceptibilityLower)
    (pointwise : NativeNoCutPointwiseLower)
    (magneticResponse : NativeRayMagneticBubbleResponseLower) : UniformNativeCriticalProtection :=
  native_critical_protection_of_inverseSlope_pointwise_and_magneticResponse
    inverseSlope pointwise (nativeRayMagneticResponseLower_of_bubble inverseSlope magneticResponse)

end
end PaperA.CompletePauliLift

end
end NativeFourDimensionalMagneticBubble

section NativeFourDimensionalSusceptibilityFromReflectionAverage

/-! The averaged reflected boundary estimate forces a susceptibility
lower bound in a finite free cube whenever the native small cut is absent. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.Xi

noncomputable section
open scoped Classical BigOperators NNReal Topology
open Filter PaperA.Ising.FreeLatticeBox PaperA.Ising.GaussianReflection PaperA.Ising.Torus

private def bulkWindowSusceptibility (K : ℝ) (r : ℕ) : ℝ :=
  ∑ v : BoxVertex r, nativeBulkTwoPoint K v

private theorem bulkTwoPoint_nonneg {K : ℝ} (hK : 0 < K) {r : ℕ} (v : BoxVertex r) :
    0 ≤ nativeBulkTwoPoint K v := by
  rw [bulkTwoPoint_eq_freeLimit hK]
  exact freeLimitPair_nonneg (native_xi_positive_tanh hK).le (Real.tanh_lt_one _).le _ _

private theorem bulkWindowSusceptibility_mono {K : ℝ} (hK : 0 < K) {r R : ℕ} (fit : r ≤ R) :
    bulkWindowSusceptibility K r ≤ bulkWindowSusceptibility K R := by
  unfold bulkWindowSusceptibility
  apply Finset.sum_le_sum_of_injOn (centerVertices fit) (centerVertices fit).injective.injOn
  · intro _ _; exact Finset.mem_univ _
  · intro v _
    rw [bulkTwoPoint_eq_freeLimit hK,bulkTwoPoint_eq_freeLimit hK]
    apply le_of_eq
    congr 1
    funext a
    simp only [cubeLatticePoint,centerVertices_val]
    omega
  · intro v _ _; exact bulkTwoPoint_nonneg hK v

private theorem freeCubeSusceptibility_ge_one {K : ℝ} (hK : 0 < K) (r : ℕ) :
    1 ≤ freeCubeSusceptibility K r := by
  unfold freeCubeSusceptibility
  simp_rw [isingCorrelation_eq_source (boxGraph r) _ (fun _ => hK.le)]
  have nonneg : 0 ≤ Real.tanh K := (native_xi_positive_tanh hK).le
  have self := sourceCorrelation_self (boxGraph r) (fun _ => Real.tanh K) (fun _ => nonneg) (center r)
  rw [← self]
  exact Finset.single_le_sum (f := fun z => sourceCorrelation (boxGraph r) (fun _ => Real.tanh K) (center r) z)
    (fun z _ => sourceCorrelation_nonneg _ _ (fun _ => nonneg) _ _) (Finset.mem_univ _)

private theorem finiteCube_ge_half_of_bulkWindow {K X : ℝ} (hK : 0 < K) (hX : 0 < X)
    (r : ℕ) (lower : X ≤ bulkWindowSusceptibility K r) :
    ∃ R : ℕ, X/2 ≤ freeCubeSusceptibility K R := by
  let R (n : ℕ) := n+r
  have fits (n : ℕ) : r ≤ R n := by dsimp [R]; omega
  have cofinal (n : ℕ) : n ≤ R n := by dsimp [R]; omega
  have mono : Monotone R := fun _ _ h => Nat.add_le_add_right h _
  let f (n : ℕ) (v : BoxVertex r) :=
    isingCorrelation (boxGraph (R n)) (fun _ => K) (center (R n)) (centerVertices (fits n) v)
  have limit : Tendsto (fun n => ∑ v, f n v) atTop (𝓝 (bulkWindowSusceptibility K r)) :=
    tendsto_finsetSum _ (fun v _ => centeredBulkFree_tendsto hK v R fits mono cofinal)
  have each (n : ℕ) : (∑ v, f n v) ≤ freeCubeSusceptibility K (R n) := by
    unfold freeCubeSusceptibility
    apply Finset.sum_le_sum_of_injOn (centerVertices (fits n)) (centerVertices (fits n)).injective.injOn
    · intro _ _; exact Finset.mem_univ _
    · intro _ _; exact le_rfl
    · intro v _ _
      rw [isingCorrelation_eq_source _ _ (fun _ => hK.le)]
      exact sourceCorrelation_nonneg _ _ (fun _ => (native_xi_positive_tanh hK).le) _ _
  by_contra! contra
  have cap := le_of_tendsto' limit (fun n => (each n).trans (contra (R n)).le)
  linarith only [lower,cap,hX]

private theorem tanh_mono_of_le {x y : ℝ} (h : x ≤ y) : Real.tanh x ≤ Real.tanh y := by
  apply (Real.artanh_le_artanh_iff
    (Set.mem_Ioo.mpr ⟨Real.neg_one_lt_tanh x,Real.tanh_lt_one x⟩)
    (Set.mem_Ioo.mpr ⟨Real.neg_one_lt_tanh y,Real.tanh_lt_one y⟩)).mp
  simpa only [Real.artanh_tanh] using h

private theorem bulkWindowSusceptibility_lower_of_absent_cut :
    ∃ c > (0 : ℝ), ∀ K ∈ Set.Ioo (plusCriticalCoupling/2) plusCriticalCoupling,
      ∀ {m r : ℕ}, 0 < m → 8*m ≤ r → ¬ HasNativeSmallExitCut K r →
        c*((m : ℝ)^2/(1+Real.log ((4*m : ℕ) : ℝ))) ≤ bulkWindowSusceptibility K (8*m) := by
  obtain ⟨A,hA,far⟩ := native_subcritical_bulk_farBoundarySum_le
  obtain ⟨B,hB,near⟩ := native_subcritical_bulk_nearBoundarySum_avg_le
  let x₀ := Real.tanh (plusCriticalCoupling/2)
  have x₀pos : 0 < x₀ := native_xi_positive_tanh (by linarith only [plusCriticalCoupling_pos])
  let ε := (1 : ℝ)/10 * Real.exp (-72*plusCriticalCoupling)
  have εpos : 0 < ε := by dsimp [ε]; positivity
  let D := A/4+B/x₀
  have Dpos : 0 < D := by dsimp [D]; positivity
  refine ⟨4*ε/D,by positivity,?_⟩
  intro K hK m r hm fit absent
  have Kpos : 0 < K := by linarith only [hK.1,plusCriticalCoupling_pos]
  have mpos : 0 < (m : ℝ) := by exact_mod_cast hm
  let coupling : ℝ≥0 := ⟨K,Kpos.le⟩
  let I := Finset.Ico (4*m) (8*m)
  let χ := bulkWindowSusceptibility K (8*m)
  let L := 1+Real.log ((4*m : ℕ) : ℝ)
  have χ0 : 0 ≤ χ := Finset.sum_nonneg fun v _ => bulkTwoPoint_nonneg Kpos v
  have LOne : 1 ≤ L := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ ((4*m : ℕ) : ℝ) by exact_mod_cast (show 1 ≤ 4*m by omega))
    dsimp [L]; linarith
  have Lpos := zero_lt_one.trans_le LOne
  have count : (I.card : ℝ) = 4*(m : ℝ) := by
    dsimp only [I]
    rw [Nat.card_Ico,show 8*m-4*m = 4*m by omega]
    norm_num
  have absentLinear (S : Finset (BoxVertex r)) (root : center r ∈ S)
      (inside : Disjoint S (boxOuterBoundary r)) :
      (1 : ℝ)/10 < linearExitCoefficient (boxGraph r) K S (center r) := by
    apply lt_of_not_ge
    intro small
    exact absent ⟨S,root,inside,(finiteExitCoefficient_le_linear_exit (boxGraph r) Kpos.le S (center r)).trans small⟩
  have lower : (4*(m : ℝ))*ε ≤ ∑ s ∈ I, bulkWindowBoundarySum K s := by
    rw [← count,← nsmul_eq_mul,← Finset.sum_const]
    apply Finset.sum_le_sum
    intro s hs
    have h := Finset.mem_Ico.mp hs
    exact native_bulk_boundarySum_uniform_lower_at_smaller_scale (by omega) (by omega)
      coupling Kpos hK.2 absentLinear
  have farSum : (∑ s ∈ I, bulkFarBoundarySum K s) ≤ A/(4*(m : ℝ))*χ := by
    calc
      _ ≤ ∑ _s ∈ I, (A/(4*(m : ℝ))^2)*χ := by
        apply Finset.sum_le_sum
        intro s hs
        obtain ⟨hs₁,hs₂⟩ := Finset.mem_Ico.mp hs
        have radius : 4*(m : ℝ) ≤ s := by exact_mod_cast hs₁
        change bulkFarBoundarySum K s ≤ _
        exact (far K hK s (by omega)).trans
          (mul_le_mul (div_le_div_of_nonneg_left hA.le (by positivity)
            (pow_le_pow_left₀ (by positivity) radius 2))
            (bulkWindowSusceptibility_mono Kpos hs₂.le)
            (Finset.sum_nonneg fun v _ => bulkTwoPoint_nonneg Kpos v) (by positivity))
      _ = _ := by
        rw [Finset.sum_const,nsmul_eq_mul,count]
        field_simp [mpos.ne']
  have nearSum : (∑ s ∈ I, bulkNearBoundarySum K s) ≤ (B/((m : ℝ)*x₀))*L*χ := by
    have tx : x₀ ≤ Real.tanh K := tanh_mono_of_le hK.1.le
    have coef := div_le_div_of_nonneg_left hB.le (mul_pos mpos x₀pos)
      (mul_le_mul_of_nonneg_left tx mpos.le)
    exact (near coupling hK hm).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right coef Lpos.le) χ0)
  have total : (4*(m : ℝ))*ε ≤ (D/(m : ℝ))*L*χ := by
    calc
      _ ≤ ∑ s ∈ I, bulkWindowBoundarySum K s := lower
      _ = (∑ s ∈ I, bulkFarBoundarySum K s) + ∑ s ∈ I, bulkNearBoundarySum K s := by
        simp only [bulkWindowBoundarySum_eq_far_add_near,Finset.sum_add_distrib]
      _ ≤ A/(4*(m : ℝ))*χ + (B/((m : ℝ)*x₀))*L*χ := add_le_add farSum nearSum
      _ ≤ (A/(4*(m : ℝ)))*L*χ + (B/((m : ℝ)*x₀))*L*χ := by
        have h := mul_le_mul_of_nonneg_left LOne (show 0 ≤ A/(4*(m : ℝ)) by positivity)
        rw [mul_one] at h
        exact add_le_add_left (mul_le_mul_of_nonneg_right h χ0) _
      _ = _ := by
        dsimp only [D]
        field_simp [mpos.ne',x₀pos.ne']
  change 4*ε/D*((m : ℝ)^2/L) ≤ χ
  apply le_of_mul_le_mul_left _ (show 0 < (D/(m : ℝ))*L by positivity)
  calc
    ((D/(m : ℝ))*L)*(4*ε/D*((m : ℝ)^2/L)) = 4*(m : ℝ)*ε := by
      field_simp [mpos.ne',Dpos.ne',Lpos.ne']
    _ ≤ _ := total

/-- Sum the native folded-boundary inequality over radii between four
and eight times a common integer scale. This yields the finite-volume
susceptibility input for critical protection from the absence of a cut. -/
theorem nativeNoCutSusceptibilityLower_of_reflectionAverage : NativeNoCutSusceptibilityLower := by
  obtain ⟨c,hc,estimate⟩ := bulkWindowSusceptibility_lower_of_absent_cut
  let C := min (c/512) (1/256)
  refine ⟨C,lt_min (by positivity) (by norm_num),plusCriticalCoupling/2,
    ⟨by linarith only [plusCriticalCoupling_pos],by linarith only [plusCriticalCoupling_pos]⟩,?_⟩
  intro K hK r hr absent
  have Kpos : 0 < K := by linarith only [hK.1,plusCriticalCoupling_pos]
  have rOne : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have rLog := Real.log_nonneg rOne
  by_cases large : 16 ≤ r
  · let m := r/8
    have hm : 0 < m := by dsimp [m]; omega
    have fit : 8*m ≤ r := by dsimp [m]; omega
    have size : (r : ℝ) ≤ 16*(m : ℝ) := by
      exact_mod_cast (show r ≤ 16*m by dsimp [m]; omega)
    have logOrder : Real.log ((4*m : ℕ) : ℝ) ≤ Real.log (r : ℝ) :=
      Real.log_le_log (by exact_mod_cast (show 0 < 4*m by omega))
        (by exact_mod_cast (show 4*m ≤ r by omega))
    have Lpos : 0 < 1+Real.log ((4*m : ℕ) : ℝ) := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ ((4*m : ℕ) : ℝ) by exact_mod_cast (show 1 ≤ 4*m by omega))
      linarith
    have gap : (r : ℝ)^2/256 ≤ (m : ℝ)^2 := by
      have square := pow_le_pow_left₀ (Nat.cast_nonneg r) size 2
      nlinarith only [square]
    let X := c*((m : ℝ)^2/(1+Real.log ((4*m : ℕ) : ℝ)))
    have Xpos : 0 < X := by
      have : 0 < (m : ℝ) := by exact_mod_cast hm
      unfold X
      positivity
    obtain ⟨R,hR⟩ := finiteCube_ge_half_of_bulkWindow Kpos Xpos (8*m) (estimate K hK hm fit absent)
    refine ⟨R,?_⟩
    have ratio : ((r : ℝ)^2/256)/(1+Real.log (r : ℝ)) ≤
        (m : ℝ)^2/(1+Real.log ((4*m : ℕ) : ℝ)) :=
      (div_le_div_of_nonneg_left (by positivity) Lpos (by linarith only [logOrder])).trans
        (div_le_div_of_nonneg_right gap Lpos.le)
    calc
      _ ≤ c/512*((r : ℝ)^2/(1+Real.log (r : ℝ))) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ = (c/2)*(((r : ℝ)^2/256)/(1+Real.log (r : ℝ))) := by ring
      _ ≤ X/2 := by
        unfold X
        linarith only [mul_le_mul_of_nonneg_left ratio (show 0 ≤ c/2 by positivity)]
      _ ≤ _ := hR
  · refine ⟨0,?_⟩
    have size : (r : ℝ) ≤ 16 := by exact_mod_cast (show r ≤ 16 by omega)
    have square : (r : ℝ)^2 ≤ 256 := by
      have h := pow_le_pow_left₀ (Nat.cast_nonneg r) size 2
      norm_num at h
      exact h
    have ratio : (r : ℝ)^2/(1+Real.log (r : ℝ)) ≤ 256 := by
      refine (div_le_iff₀ (by linarith only [rLog])).mpr ?_
      linarith only [square,rLog]
    have Cpos : 0 < C := lt_min (by positivity) (by norm_num)
    calc
      _ ≤ C*256 := mul_le_mul_of_nonneg_left ratio Cpos.le
      _ ≤ (1/256 : ℝ)*256 := mul_le_mul_of_nonneg_right (min_le_right _ _) (by norm_num)
      _ = 1 := by norm_num
      _ ≤ _ := freeCubeSusceptibility_ge_one Kpos 0

end
end PaperA.Ising.Xi

namespace PaperA.CompletePauliLift

open PaperA.Ising.Xi PaperA.Ising.GaussianReflection

/-- Appendix O.3, conditional on the zero-field inverse-susceptibility
slope and the positive-field magnetic differential inequality. -/
theorem native_critical_protection_of_inverseSlope_and_magneticBubble
    (inverseSlope : NativeInverseSusceptibilityLower)
    (magneticResponse : NativeRayMagneticBubbleResponseLower) : UniformNativeCriticalProtection := by
  obtain ⟨C,hC,hMax,hMaxPos,hMaxOne,hMaxK,ray⟩ :=
    nativeSubcriticalRayMagnetizationUpper_of_magneticResponse
      (nativeRayMagneticResponseLower_of_bubble inverseSlope magneticResponse)
  exact native_critical_protection_of_susceptibility_inputs_and_ray hC hMaxPos hMaxOne hMaxK
    inverseSlope nativeNoCutSusceptibilityLower_of_reflectionAverage ray

end PaperA.CompletePauliLift

end
end NativeFourDimensionalSusceptibilityFromReflectionAverage
-/
-- P1 END PaperA.NativeFourDimensionalSusceptibilityFromReflectionAverage

-- P1 SOURCE PaperA.NativeMagneticBackboneWeight block
/-
module

public import PaperA.RelayDeletionLocalBound
public import PaperA.NativeFourDimensionalFoldedBoundarySum

/-! The even-partition factor of a parity-prefix weight decreases when
more couplings are available. This is the comparison used for both
restricting the suffix to an exterior and removing ghost bonds from a
physical prefix. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.Ising PaperA.Ising.FreeLatticeBox PaperA.Relay.Tube

variable {V E : Type*} [Fintype V] [Fintype E]

/-- In the high-temperature expansion the probability that the occupied
set avoids a fixed edge set decreases as the available support grows. -/
theorem sourceEvenDeletionRatio_antitone (G : Graph V E) (x : E → ℝ)
    (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1) (C : Finset E) :
    Antitone (fun H : Finset E => sourceSumOn G x (H \ C) 0 / sourceSumOn G x H 0) := by
  let Z (H : Finset E) := sourceSumOn G x H 0
  let R (H : Finset E) := Z (H \ C) / Z H
  have pos (H : Finset E) : 0 < Z H := sourceSumOn_zero_pos G x (fun e => (hx e).1) H
  have insertFactor (H : Finset E) {e : E} (he : e ∉ H) :
      Z (insert e H) = Z H *
        (1 + x e * sourceCorrelationOn G x H (G.src e) (G.dst e)) := by
    have eq := source_partition_ratio_insert G x (fun e => (hx e).1) he
    change Z (insert e H) / Z H = 1 + x e * sourceCorrelationOn G x H (G.src e) (G.dst e) at eq
    rw [div_eq_iff (pos H).ne'] at eq
    exact eq.trans (mul_comm _ _)
  have step (H : Finset E) {e : E} (he : e ∉ H) : R (insert e H) ≤ R H := by
    let f (S : Finset E) := 1 + x e * sourceCorrelationOn G x S (G.src e) (G.dst e)
    have one_le (S : Finset E) : 1 ≤ f S :=
      le_add_of_nonneg_right (mul_nonneg (hx e).1
        (sourceCorrelationOn_nonneg G x (fun a => (hx a).1) S _ _))
    have relation : f (H \ C) ≤ f H :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (sourceCorrelationOn_mono_support G x hx Finset.sdiff_subset (G.src e) (G.dst e)) (hx e).1)
    change Z (insert e H \ C) / Z (insert e H) ≤ Z (H \ C) / Z H
    apply (div_le_div_iff₀ (pos _) (pos _)).mpr
    rw [insertFactor H he]
    by_cases hC : e ∈ C
    · have diff : insert e H \ C = H \ C := by
        ext a
        simp only [Finset.mem_sdiff,Finset.mem_insert]
        constructor
        · rintro ⟨rfl | h, hn⟩
          · exact (hn hC).elim
          · exact ⟨h,hn⟩
        · exact fun h => ⟨Or.inr h.1,h.2⟩
      rw [diff,← mul_assoc]
      exact le_mul_of_one_le_right (mul_nonneg (pos _).le (pos _).le) (one_le H)
    · have diff : insert e H \ C = insert e (H \ C) := by
        ext a
        by_cases h : a = e <;> simp [h,hC]
      rw [diff,insertFactor (H \ C) (fun h => he (Finset.mem_sdiff.mp h).1)]
      calc
        _ = (Z (H \ C) * Z H) * f (H \ C) := by ring
        _ ≤ (Z (H \ C) * Z H) * f H := mul_le_mul_of_nonneg_left relation (mul_nonneg (pos _).le (pos _).le)
        _ = _ := by change _ = Z (H \ C) * (Z H * f H); ring
  intro A B subset
  have extend (D : Finset E) (disjoint : Disjoint D A) : R (A ∪ D) ≤ R A := by
    induction D using Finset.induction_on with
    | empty => simp
    | @insert e D he ih =>
      have diffA : e ∉ A := fun h =>
        (Finset.disjoint_left.mp disjoint) (Finset.mem_insert_self _ _) h
      have diffD : Disjoint D A := disjoint.mono_left (Finset.subset_insert _ _)
      rw [Finset.union_insert]
      exact (step (A ∪ D) (by simp [diffA,he])).trans (ih diffD)
  have full : A ∪ (B \ A) = B := by
    ext e
    by_cases h : e ∈ A
    · simp [h,subset h]
    · simp [h]
  have h := extend (B \ A) Finset.sdiff_disjoint
  rw [full] at h
  exact h

/-- The unnormalized prefix activity is unchanged when only available
edges outside that prefix are removed. Its even-partition factor has
the corresponding monotonicity. -/
theorem sourceParityPrefixWeight_le_of_support_subset (G : Graph V E) (x : E → ℝ)
    (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1) (traversed cancelled : Finset E)
    {A B : Finset E} (subset : A ⊆ B) :
    sourceWeight x traversed * (sourceSumOn G x (B \ cancelled) 0 / sourceSumOn G x B 0) ≤
      sourceWeight x traversed * (sourceSumOn G x (A \ cancelled) 0 / sourceSumOn G x A 0) :=
  mul_le_mul_of_nonneg_left (sourceEvenDeletionRatio_antitone G x hx cancelled subset)
    (Finset.prod_nonneg fun e _ => (hx e).1)

/-- The parity expansion restricted to a specified pattern on the
cancelled edges, with source parity equal to that pattern's boundary. -/
def sourceParityPrefixMass (G : Graph V E) (x : E → ℝ) (H C P : Finset E) : ℝ :=
  ∑ Q : Finset E, if Q ⊆ H ∧ Q ∩ C = P ∧
      (incident G).mulVecLin (edgeBits Q) = (incident G).mulVecLin (edgeBits P) then
    sourceWeight x Q else 0

set_option maxHeartbeats 600000 in
/-- On such a parity cylinder the residual subgraph is sourceless and
supported on the uncancelled edges. -/
theorem sourceParityPrefixMass_eq_evenPartition (G : Graph V E) (x : E → ℝ)
    {H C P : Finset E} (hP : P ⊆ H ∩ C) :
    sourceParityPrefixMass G x H C P = sourceWeight x P * sourceSumOn G x (H \ C) 0 := by
  let boundaryOf := (incident G).mulVecLin
  let good (R : Finset E) := R ⊆ H \ C ∧ boundaryOf (edgeBits R) = 0
  let inCylinder (Q : Finset E) := Q ⊆ H ∧ Q ∩ C = P ∧ boundaryOf (edgeBits Q) = boundaryOf (edgeBits P)
  let g (R : Finset E) := P ∪ R
  have pH : P ⊆ H := hP.trans Finset.inter_subset_left
  have pC : P ⊆ C := hP.trans Finset.inter_subset_right
  have separated (R : Finset E) (hR : R ⊆ H \ C) : Disjoint P R :=
    Finset.disjoint_left.mpr fun e hp hr => (Finset.mem_sdiff.mp (hR hr)).2 (pC hp)
  have boundary (R : Finset E) (hR : R ⊆ H \ C) :
      boundaryOf (edgeBits (g R)) = boundaryOf (edgeBits P) + boundaryOf (edgeBits R) := by
    have bits : edgeBits (g R) = edgeBits P + edgeBits R := by
      funext e
      by_cases hp : e ∈ P
      · have hr : e ∉ R := fun hr => Finset.disjoint_left.mp (separated R hR) hp hr
        simp [edgeBits,g,hp,hr]
      · by_cases hr : e ∈ R <;> simp [edgeBits,g,hp,hr]
    rw [bits,map_add]
  have recover (R : Finset E) (hR : R ⊆ H \ C) : g R \ C = R := by
    ext e
    by_cases hr : e ∈ R
    · have hnot := (Finset.mem_sdiff.mp (hR hr)).2
      simp [g,hr,hnot]
    · by_cases hp : e ∈ P
      · simp [g,hr,pC hp]
      · simp [g,hr,hp]
  have mapSet : (Finset.univ.filter good).image g = Finset.univ.filter inCylinder := by
    ext Q
    simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨R,⟨hR,h0⟩,rfl⟩
      refine ⟨Finset.union_subset pH (hR.trans Finset.sdiff_subset),?_,?_⟩
      · ext e
        by_cases he : e ∈ P
        · simp [g,he,pC he]
        · by_cases hr : e ∈ R
          · simp [g,he,hr,(Finset.mem_sdiff.mp (hR hr)).2]
          · simp [g,he,hr]
      · rw [boundary R hR,h0,add_zero]
    · rintro ⟨hQ,hC,hbd⟩
      let R := Q \ C
      have hR : R ⊆ H \ C := fun e he =>
        Finset.mem_sdiff.mpr ⟨hQ (Finset.mem_sdiff.mp he).1,(Finset.mem_sdiff.mp he).2⟩
      have decomp : g R = Q := by
        unfold g R
        rw [← hC]
        ext e
        simp
      have parity := boundary R hR
      rw [decomp,hbd] at parity
      exact ⟨R,⟨hR,add_left_cancel (parity.symm.trans (add_zero _).symm)⟩,decomp⟩
  have inj : Set.InjOn g ↑(Finset.univ.filter good) := by
    intro R hR T hT eq
    rw [← recover R ((Finset.mem_filter.mp hR).2.1),← recover T ((Finset.mem_filter.mp hT).2.1),eq]
  change (∑ Q, if inCylinder Q then sourceWeight x Q else 0) =
    sourceWeight x P * (∑ R, if good R then sourceWeight x R else 0)
  rw [← Finset.sum_filter,← Finset.sum_filter,← mapSet,Finset.sum_image inj,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro R hR
  exact Finset.prod_union (separated R (Finset.mem_filter.mp hR).2.1)

/-- In the normalized parity law the entire cylinder has the prefix
weight used in the deletion comparison. -/
theorem sourceParityPrefixMass_div_even_le_of_support_subset (G : Graph V E) (x : E → ℝ)
    (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1) {A B C P : Finset E} (subset : A ⊆ B) (hP : P ⊆ A ∩ C) :
    sourceParityPrefixMass G x B C P / sourceSumOn G x B 0 ≤
      sourceParityPrefixMass G x A C P / sourceSumOn G x A 0 := by
  rw [sourceParityPrefixMass_eq_evenPartition G x (hP.trans (Finset.inter_subset_inter_right subset)),
    sourceParityPrefixMass_eq_evenPartition G x hP,mul_div_assoc,mul_div_assoc]
  exact sourceParityPrefixWeight_le_of_support_subset G x hx P C subset

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.NativeMagneticBackboneWeight

-- P1 SOURCE PaperA.NativeMagneticBondResponse block
/-
module

public import PaperA.NativeMagneticGhostCurrent

/-! The mixed bond response of the finite-volume magnetization. The
coincident-bond term is nonpositive, including on the affine paths
used to weaken a selected set of ferromagnetic edges. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.StaticWinding

noncomputable section
open scoped Classical BigOperators NNReal
open PaperA.FK PaperA.Ising

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Variation of the site-bond covariance in an individual bond coupling. -/
def fieldIsingMixedBondResponse (G : Graph V E) (K : E → ℝ) (b : V → ℝ)
    (u : V) (e f : E) : ℝ :=
  let μ := fieldIsingAverage G K b
  let cov := fieldIsingCovariance G K b
  let F := siteSpin u
  let Q := bondSpin G e
  let R := bondSpin G f
  cov (fun σ => F σ * Q σ) R - cov F R * μ Q - μ F * cov Q R

theorem fieldIsingMixedBondResponse_diag (G : Graph V E) (K : E → ℝ) (b : V → ℝ)
    (u : V) (e : E) :
    fieldIsingMixedBondResponse G K b u e e =
      -2 * fieldIsingAverage G K b (bondSpin G e) *
        fieldIsingCovariance G K b (siteSpin u) (bondSpin G e) := by
  let F := siteSpin u
  let Q := bondSpin G e
  let μ := fieldIsingAverage G K b
  have square (σ : Bits V) : Q σ * Q σ = 1 := by
    change spinSign (σ (G.src e)+σ (G.dst e)) * spinSign (σ (G.src e)+σ (G.dst e)) = 1
    rw [← spinSign_add,ZModModule.add_self,spinSign_zero]
  have triple : (fun σ => F σ * Q σ * Q σ) = F := by
    funext σ
    rw [mul_assoc,square,mul_one]
  have pair : (fun σ => Q σ * Q σ) = fun _ => 1 := funext square
  have const : μ (fun _ => 1) = 1 := by
    simp only [μ,fieldIsingAverage,one_mul]
    exact div_self (fieldIsingPartition_pos _ _ _ _).ne'
  unfold fieldIsingMixedBondResponse fieldIsingCovariance
  change μ (fun σ => F σ * Q σ * Q σ) - μ (fun σ => F σ * Q σ) * μ Q -
    (μ (fun σ => F σ * Q σ) - μ F * μ Q) * μ Q -
    μ F * (μ (fun σ => Q σ * Q σ) - μ Q * μ Q) =
    -2 * μ Q * (μ (fun σ => F σ * Q σ) - μ F * μ Q)
  rw [triple,pair,const]
  ring

theorem fieldIsingMixedBondResponse_diag_nonpos (G : Graph V E)
    (K : E → ℝ≥0) (b : V → ℝ≥0) (u : V) (e : E) :
    fieldIsingMixedBondResponse G (fun f => K f) (fun v => b v) u e e ≤ 0 := by
  rw [fieldIsingMixedBondResponse_diag]
  have avg := fieldIsingAverage_bond_nonneg G K b e
  have covariance := fieldIsingCovariance_site_bond_nonneg G K b u e
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) avg) covariance

theorem hasDerivAt_fieldIsingCovariance_bond_affine (G : Graph V E)
    (K D : E → ℝ) (b : V → ℝ) (u : V) (e : E) (t : ℝ) :
    HasDerivAt (fun s => fieldIsingCovariance G (isingAffineCouplings K D s) b (siteSpin u) (bondSpin G e))
      (∑ f, D f * fieldIsingMixedBondResponse G (isingAffineCouplings K D t) b u e f) t := by
  let F := siteSpin u
  let Q := bondSpin G e
  let μ := fieldIsingAverage G (isingAffineCouplings K D t) b
  let cov := fieldIsingCovariance G (isingAffineCouplings K D t) b
  let H (P : Bits V → ℝ) := ∑ f, D f * cov P (bondSpin G f)
  have response (P : Bits V → ℝ) :
      HasDerivAt (fun s => fieldIsingAverage G (isingAffineCouplings K D s) b P) (H P) t := by
    simpa only [H,cov,mul_zero,add_zero,zero_mul,Finset.sum_const_zero] using
      hasDerivAt_fieldIsingAverage_affine G K D b (fun _ => 0) P t
  have deriv := (response (fun σ => F σ * Q σ)).sub ((response F).mul (response Q))
  change HasDerivAt _ (H (fun σ => F σ * Q σ) - (H F * μ Q + μ F * H Q)) t at deriv
  have arrange : H (fun σ => F σ * Q σ) - (H F * μ Q + μ F * H Q) =
      ∑ f, D f * fieldIsingMixedBondResponse G (isingAffineCouplings K D t) b u e f := by
    unfold H
    rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro f _
    unfold fieldIsingMixedBondResponse
    dsimp only [F,Q,μ,cov]
    ring
  exact arrange ▸ deriv

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.NativeMagneticBondResponse

-- P1 SOURCE PaperA.NativeMagneticBoundaryDeletion block
/-
module

public import PaperA.NativeMagneticParityPrefixSum
public import PaperA.NativeMagneticParitySuffixBound
public import PaperA.NativeTorusMagneticSlopeSummation
public import PaperA.NativeMagneticSlopeLossBound
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

section NativeMagneticParityCrossingSum

/-! Sum the actual trace weights in a sector with one specified
oriented crossing. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.Ising

variable {V E : Type*} [Fintype V] [Fintype E]

omit [Fintype V] [Fintype E] in
private theorem orderedParityEndpoint_append (G : Graph V E) (u : V) (front back : List E) :
    orderedParityEndpoint G u (front ++ back) =
      orderedParityEndpoint G (orderedParityEndpoint G u front) back := by
  induction front generalizing u with
  | nil => rfl
  | cons f tail ih =>
    simpa only [List.cons_append,orderedParityEndpoint] using ih (parityWalkNext G u f)

set_option maxHeartbeats 600000 in
/-- The total weight of a fixed oriented crossing is bounded by the
physical prefix correlation times the retained suffix correlation. -/
theorem sum_orderedParityTraceWeight_crossing_le (G : Graph V E) (rank : E → ℕ)
    (injective : Function.Injective rank) (x : E → ℝ) (hx : ∀ f, 0 ≤ x f ∧ x f ≤ 1) (H J O : Finset E)
    (subset : H ⊆ J) (e : E) (outside : e ∉ H) (u k z : V) (uz : u ≠ z) (kz : k ≠ z)
    (isolated : ∀ f ∈ H, G.src f ≠ z ∧ G.dst f ≠ z) (traces : Finset (List E))
    (front back : List E → List E)
    (realized : ∀ q ∈ traces, ∃ A ⊆ J, OrderedParityWalk G rank A u z q)
    (marks : ∀ q ∈ traces, q = (front q ++ [e]) ++ back q ∧
      orderedParityEndpoint G u (front q) = k ∧
      (front q ++ [e]).toFinset ⊆ insert e H ∧ (back q).toFinset ⊆ O) :
    (∑ q ∈ traces, orderedParityTraceWeight G rank x J u q) ≤
      (x e * sourceCorrelationOn G x H u k) * sourceCorrelationOn G x O (parityWalkNext G k e) z := by
  let W := orderedParityTraceWeight G rank x J u
  let prefixes := traces.image front
  let Gout := sourceCorrelationOn G x O (parityWalkNext G k e) z
  have localPart (p : List E) (hp : p ∈ prefixes) :
      (∑ q ∈ traces.filter (fun q => front q = p), W q) ≤ W (p ++ [e]) * Gout := by
    let sector := traces.filter (fun q => front q = p)
    let tails := sector.image back
    have shape (q : List E) (hq : q ∈ sector) : q = (p ++ [e]) ++ back q := by
      obtain ⟨member,eq⟩ := Finset.mem_filter.mp hq
      exact (marks q member).1.trans (by rw [eq])
    have backInj : Set.InjOn back ↑sector := by
      intro a ha b hb eq
      rw [shape a ha,shape b hb,eq]
    have reduced : (∑ q ∈ sector, W q) = ∑ q ∈ tails, W ((p ++ [e]) ++ q) := by
      rw [Finset.sum_image backInj]
      exact Finset.sum_congr rfl fun q hq => congrArg W (shape q hq)
    have eligible (t : List E) (ht : t ∈ tails) :
        (∃ A ⊆ J, OrderedParityWalk G rank A u z ((p ++ [e]) ++ t)) ∧ t.toFinset ⊆ O := by
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp ht
      have member := (Finset.mem_filter.mp hq).1
      obtain ⟨A,support,w⟩ := realized q member
      exact ⟨⟨A,support,shape q hq ▸ w⟩,(marks q member).2.2.2⟩
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    have endpoint : orderedParityEndpoint G u (front q ++ [e]) = parityWalkNext G k e := by
      rw [orderedParityEndpoint_append,(marks q hq).2.1]
      rfl
    rw [reduced]
    have bound := sum_orderedParityTraceWeight_append_le_exterior G rank injective x hx J O u z
      (front q ++ [e]) tails eligible
    rwa [endpoint] at bound
  have prefixEligible (p : List E) (hp : p ∈ prefixes) :
      orderedParityEndpoint G u p = k ∧ (p ++ [e]).toFinset ⊆ insert e H ∧
        ∃ A back, OrderedParityWalk G rank A u z (p ++ e :: back) := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨A,_,w⟩ := realized q hq
    obtain ⟨eq,depart,seen,_⟩ := marks q hq
    rw [eq] at w
    exact ⟨depart,seen,A,back q,by simpa only [List.append_assoc,List.cons_append,List.nil_append] using w⟩
  have grouped : (∑ p ∈ prefixes, ∑ q ∈ traces.filter (fun q => front q = p), W q) = ∑ q ∈ traces, W q :=
    Finset.sum_fiberwise_of_maps_to (fun q hq => Finset.mem_image.mpr ⟨q,hq,rfl⟩) W
  rw [← grouped]
  refine (Finset.sum_le_sum localPart).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right
    (sum_orderedParityTraceWeight_through_edge_le_leaf G rank injective x hx H J subset e outside u k z
      uz kz isolated prefixes prefixEligible)
    (sourceCorrelationOn_nonneg G x (fun f => (hx f).1) O _ _)

end
end PaperA.Ising.StaticWinding

end
end NativeMagneticParityCrossingSum

section NativeMagneticParityTraceExpansion

/-! A finite ordered-trace expansion for the original two-point
function, and the bound on traces using only the retained support. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.Ising

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Take the image of the realizable parity configurations under the
unique ordered trace. This gives a finite exact expansion. -/
theorem exists_orderedParityTraceExpansion (G : Graph V E) (rank : E → ℕ)
    (injective : Function.Injective rank) (x : E → ℝ) (J : Finset E) (u v : V) :
    ∃ traces : Finset (List E),
      (∀ p ∈ traces, ∃ A ⊆ J, OrderedParityWalk G rank A u v p) ∧
      (∑ p ∈ traces, orderedParityTraceWeight G rank x J u p) = sourceCorrelationOn G x J u v := by
  let valid (Q : Finset E) := Q ⊆ J ∧ (incident G).mulVecLin (edgeBits Q) = twoSource u v
  let good := Finset.univ.filter valid
  let trace (Q : good) : List E :=
    Classical.choose (exists_orderedParityWalk_of_boundary G rank Q.val u v (Finset.mem_filter.mp Q.property).2.2)
  have chosen (Q : good) : OrderedParityWalk G rank Q.val u v (trace Q) :=
    Classical.choose_spec (exists_orderedParityWalk_of_boundary G rank Q.val u v (Finset.mem_filter.mp Q.property).2.2)
  let traces := good.attach.image trace
  have realized (p : List E) (hp : p ∈ traces) : ∃ A ⊆ J, OrderedParityWalk G rank A u v p := by
    obtain ⟨Q,_,eq⟩ := Finset.mem_image.mp hp
    exact ⟨Q.val,(Finset.mem_filter.mp Q.property).2.1,eq ▸ chosen Q⟩
  have cover (Q : Finset E) (support : Q ⊆ J)
      (charge : (incident G).mulVecLin (edgeBits Q) = twoSource u v)
      (p : List E) (walk : OrderedParityWalk G rank Q u v p) : p ∈ traces := by
    let q : good := ⟨Q,Finset.mem_filter.mpr ⟨Finset.mem_univ _,support,charge⟩⟩
    exact Finset.mem_image.mpr ⟨q,Finset.mem_attach good q,(chosen q).unique injective walk⟩
  refine ⟨traces,realized,?_⟩
  rw [sourceCorrelationOn,← sum_orderedParityWalkMass_eq_sourceSumOn G rank injective x J u v traces cover,
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨A,support,walk⟩ := realized p hp
  rw [orderedParityWalkMass_eq_evenPartition G rank injective x support walk,mul_div_assoc]
  rfl

/-- The retained traces in the original expansion have total weight
at most the corresponding two-point function on the retained graph. -/
theorem sum_orderedParityTraceWeight_retained_le_correlation (G : Graph V E) (rank : E → ℕ)
    (injective : Function.Injective rank) (x : E → ℝ) (hx : ∀ f, 0 ≤ x f ∧ x f ≤ 1)
    (J O : Finset E) (u v : V) (traces : Finset (List E))
    (realized : ∀ p ∈ traces, ∃ A ⊆ J, OrderedParityWalk G rank A u v p) :
    (∑ p ∈ traces.filter (fun p => p.toFinset ⊆ O), orderedParityTraceWeight G rank x J u p) ≤
      sourceCorrelationOn G x O u v := by
  have eligible (p : List E) (hp : p ∈ traces.filter (fun p => p.toFinset ⊆ O)) :
      (∃ A ⊆ J, OrderedParityWalk G rank A u v ([] ++ p)) ∧ p.toFinset ⊆ O :=
    ⟨realized p (Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp hp).2⟩
  have eq := sum_orderedParityTraceWeight_append_le_exterior G rank injective x hx J O u v []
    (traces.filter (fun p => p.toFinset ⊆ O)) eligible
  simpa [orderedParityTraceWeight,orderedParityEndpoint,orderedParityCancelled,sourceWeight,
    (sourceSumOn_zero_pos G x (fun f => (hx f).1) J).ne'] using eq

end
end PaperA.Ising.StaticWinding

end
end NativeMagneticParityTraceExpansion

section NativeMagneticParityLastExit

/-! Sum the last physical crossing over the rooted component boundary.
Ghost edges at the removed vertices have already been suppressed. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.Ising PaperA.Ising.FreeLatticeBox

variable {V E : Type*} [Fintype V] [Fintype E]

omit [Fintype V] [Fintype E] in
private theorem OrderedParityWalk.front_avoids_target {G : Graph V E} {rank : E → ℕ}
    {A : Finset E} {u z : V} {e : E} {front back : List E}
    (walk : OrderedParityWalk G rank A u z (front ++ e :: back)) :
    ∀ f ∈ front, G.src f ≠ z ∧ G.dst f ≠ z := by
  induction front generalizing A u with
  | nil => simp
  | cons g tail ih =>
    change OrderedParityWalk G rank A u z (g :: (tail ++ e :: back)) at walk
    obtain ⟨ne,_,inc,_,rest⟩ := walk.head_step
    intro f hf
    rcases List.mem_cons.mp hf with same | ht
    · subst f
      have nextNe : parityWalkNext G u g ≠ z := by
        cases tail with
        | nil => exact rest.head_step.1
        | cons f restTail => exact rest.head_step.1
      by_cases source : G.src g = u
      · exact ⟨source.symm ▸ ne,by simpa only [parityWalkNext,source,ite_true] using nextNe⟩
      · have destination := inc.resolve_left source
        exact ⟨by simpa only [parityWalkNext,source,ite_false] using nextNe,destination.symm ▸ ne⟩
    · exact ih rest f ht

/-- Physical oriented crossings into the retained region. -/
def parityBoundaryCrossings (G : Graph V E) (P : Finset E) (U : Finset V) : Finset (E × V) :=
  Finset.univ.filter fun q => q.1 ∈ P ∧ parityWalkIncident G q.2 q.1 ∧
    q.2 ∉ U ∧ parityWalkNext G q.2 q.1 ∈ U

theorem sum_parityBoundaryCrossings (G : Graph V E) (P : Finset E) (U : Finset V)
    (F : E → V → V → ℝ) :
    (∑ q ∈ parityBoundaryCrossings G P U, F q.1 q.2 (parityWalkNext G q.2 q.1)) =
      ∑ e ∈ P, ((if G.src e ∉ U ∧ G.dst e ∈ U then F e (G.src e) (G.dst e) else 0) +
        (if G.dst e ∉ U ∧ G.src e ∈ U then F e (G.dst e) (G.src e) else 0)) := by
  unfold parityBoundaryCrossings
  rw [Finset.sum_filter,Fintype.sum_prod_type]
  conv_rhs =>
    rw [show P = (Finset.univ : Finset E).filter (fun e => e ∈ P) by ext e; simp,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  by_cases eP : e ∈ P
  · rw [ite_eq_left eP]
    let M (v : V) := if parityWalkIncident G v e ∧ v ∉ U ∧ parityWalkNext G v e ∈ U
      then F e v (parityWalkNext G v e) else 0
    have filtered : (∑ v : V, if e ∈ P ∧ parityWalkIncident G v e ∧ v ∉ U ∧ parityWalkNext G v e ∈ U
        then F e v (parityWalkNext G v e) else 0) = ∑ v, M v := by
      exact Finset.sum_congr rfl fun v _ => by simp [eP,M]
    rw [filtered]
    have selected (v : V) :
        M v = (if v = G.src e ∧ G.src e ∉ U ∧ G.dst e ∈ U then F e (G.src e) (G.dst e) else 0) +
          (if v = G.dst e ∧ G.dst e ∉ U ∧ G.src e ∈ U then F e (G.dst e) (G.src e) else 0) := by
      by_cases source : G.src e = v
      · subst v
        by_cases loop : G.src e = G.dst e
        · simp [M,parityWalkIncident,parityWalkNext,loop]
        · simp [M,parityWalkIncident,parityWalkNext,loop]
      · by_cases dest : G.dst e = v
        · subst v
          simp [M,parityWalkIncident,parityWalkNext,source,Ne.symm source]
        · simp [M,parityWalkIncident,parityWalkNext,source,dest,Ne.symm source,Ne.symm dest]
    simp_rw [selected,Finset.sum_add_distrib]
    have sumOne (a c : V) :
        (∑ v : V, if v = a ∧ a ∉ U ∧ c ∈ U then F e a c else 0) =
          if a ∉ U ∧ c ∈ U then F e a c else 0 := by
      by_cases good : a ∉ U ∧ c ∈ U <;> simp [good]
    rw [sumOne,sumOne]
  · rw [ite_eq_right eP]
    simp [eP]

set_option maxHeartbeats 1000000 in
/-- Compare the original and retained two-point functions by the last
edge entering the retained region. All prefix factors are measured on
the graph after removing ghost edges. -/
theorem sourceCorrelationOn_sub_le_last_physical_crossings (G : Graph V E) (rank : E → ℕ)
    (injective : Function.Injective rank) (x : E → ℝ) (hx : ∀ f, 0 ≤ x f ∧ x f ≤ 1) (J : Finset E)
    (U : Finset V) {u z : V} (uz : u ≠ z) (target : z ∈ U)
    (ghostKept : ∀ e ∈ J, G.src e = z ∨ G.dst e = z → G.src e ∈ U ∧ G.dst e ∈ U) :
    let O := J ∩ internalEdges G U
    let P := J.filter (fun f => G.src f ≠ z ∧ G.dst f ≠ z)
    sourceCorrelationOn G x J u z - sourceCorrelationOn G x O u z ≤
      ∑ q ∈ parityBoundaryCrossings G P U, (x q.1 * sourceCorrelationOn G x P u q.2) *
        sourceCorrelationOn G x O (parityWalkNext G q.2 q.1) z := by
  intro O P
  obtain ⟨traces,realized,eq⟩ := exists_orderedParityTraceExpansion G rank injective x J u z
  let W := orderedParityTraceWeight G rank x J u
  let stay (p : List E) := p.toFinset ⊆ O
  let missed := traces.filter (fun p => ¬ stay p)
  let keys := parityBoundaryCrossings G P U
  let out (q : E × V) := sourceCorrelationOn G x O (parityWalkNext G q.2 q.1) z
  let cap (q : E × V) := (x q.1 * sourceCorrelationOn G x P u q.2) * out q
  have cap0 (q : E × V) : 0 ≤ cap q := mul_nonneg
    (mul_nonneg (hx q.1).1 (sourceCorrelationOn_nonneg G x (fun f => (hx f).1) _ _ _))
    (sourceCorrelationOn_nonneg G x (fun f => (hx f).1) _ _ _)
  have inside := sum_orderedParityTraceWeight_retained_le_correlation G rank injective x hx J O u z traces realized
  have split : (∑ p ∈ traces.filter stay, W p) + ∑ p ∈ missed, W p = sourceCorrelationOn G x J u z := by
    rw [show (∑ p ∈ traces.filter stay, W p) + ∑ p ∈ missed, W p = ∑ p ∈ traces, W p
      from Finset.sum_filter_add_sum_filter_not traces stay W]
    exact eq
  suffices (∑ p ∈ missed, W p) ≤ ∑ q ∈ keys, cap q by
    change (∑ p ∈ traces.filter stay, W p) ≤ sourceCorrelationOn G x O u z at inside
    change sourceCorrelationOn G x J u z - sourceCorrelationOn G x O u z ≤ ∑ q ∈ keys, cap q
    linarith only [split,inside,this]
  by_cases nonempty : missed.Nonempty
  · obtain ⟨base,hbase⟩ := nonempty
    let good (p : List E) (r : List E × E × List E) :=
      p = (r.1 ++ [r.2.1]) ++ r.2.2 ∧
      (r.2.1,orderedParityEndpoint G u r.1) ∈ keys ∧
      (r.1 ++ [r.2.1]).toFinset ⊆ insert r.2.1 (P.erase r.2.1) ∧ r.2.2.toFinset ⊆ O
    have existsCut (p : List E) (hp : p ∈ missed) : ∃ r, good p r := by
      obtain ⟨mem,miss⟩ := Finset.mem_filter.mp hp
      obtain ⟨A,support,w⟩ := realized p mem
      have allJ := w.edges_subset.trans support
      have missing : ¬ p.toFinset ⊆ internalEdges G U := fun h =>
        miss (fun f hf => Finset.mem_inter.mpr ⟨allJ hf,h hf⟩)
      obtain ⟨front,e,back,hp',touch,kOut,lIn,backU⟩ := w.exists_last_boundary_crossing injective U target missing
      let k := orderedParityEndpoint G u front
      have eJ : e ∈ J := allJ (by simp [hp'])
      have eP : e ∈ P := by
        apply Finset.mem_filter.mpr
        have impossible (h : G.src e = z ∨ G.dst e = z) : False := by
          obtain ⟨a,b⟩ := ghostKept e eJ h
          exact kOut (touch.elim (fun hs => hs ▸ a) (fun hd => hd ▸ b))
        exact ⟨eJ,fun h => impossible (.inl h),fun h => impossible (.inr h)⟩
      have frontSupport : (front ++ [e]).toFinset ⊆ insert e (P.erase e) := by
        intro f hf
        by_cases same : f = e
        · exact Finset.mem_insert.mpr (.inl same)
        · have fFront : f ∈ front := by simpa [same] using hf
          have fJ : f ∈ J := allJ (by simp [hp',fFront])
          have splitW : OrderedParityWalk G rank A u z (front ++ e :: back) := hp' ▸ w
          have phys := splitW.front_avoids_target f fFront
          exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨same,Finset.mem_filter.mpr ⟨fJ,phys⟩⟩)
      have backO : back.toFinset ⊆ O := fun f hf =>
        Finset.mem_inter.mpr ⟨allJ (by simp [hp',List.mem_toFinset.mp hf]),backU hf⟩
      exact ⟨(front,e,back),by simpa only [List.append_assoc,List.cons_append,List.nil_append] using hp',
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,eP,touch,kOut,lIn⟩,frontSupport,backO⟩
    let pick (p : List E) := if hp : p ∈ missed then Classical.choose (existsCut p hp)
      else Classical.choose (existsCut base hbase)
    have chosen (p : List E) (hp : p ∈ missed) : good p (pick p) := by
      unfold pick
      rw [dif_pos hp]
      exact Classical.choose_spec (existsCut p hp)
    let code (p : List E) : E × V := ((pick p).2.1,orderedParityEndpoint G u (pick p).1)
    have grouped := Finset.sum_fiberwise_of_maps_to (s := missed) (t := keys) (g := code)
      (fun p hp => (chosen p hp).2.1) W
    rw [← grouped]
    apply Finset.sum_le_sum
    intro q hq
    obtain ⟨e,k⟩ := q
    let sector := missed.filter (fun p => code p = (e,k))
    have data := (Finset.mem_filter.mp hq).2
    have eOut : k ≠ z := fun same => data.2.2.1 (same.symm ▸ target)
    have hreal (p : List E) (hp : p ∈ sector) : ∃ A ⊆ J, OrderedParityWalk G rank A u z p :=
      realized p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    have marks (p : List E) (hp : p ∈ sector) :
        p = ((pick p).1 ++ [e]) ++ (pick p).2.2 ∧ orderedParityEndpoint G u (pick p).1 = k ∧
           ((pick p).1 ++ [e]).toFinset ⊆ insert e (P.erase e) ∧ (pick p).2.2.toFinset ⊆ O := by
      obtain ⟨mem,eq⟩ := Finset.mem_filter.mp hp
      obtain ⟨he,hk⟩ := Prod.ext_iff.mp eq
      change (pick p).2.1 = e at he
      change orderedParityEndpoint G u (pick p).1 = k at hk
      have h := chosen p mem
      exact ⟨by simpa only [he] using h.1,hk,by simpa only [he] using h.2.2.1,h.2.2.2⟩
    have bound := sum_orderedParityTraceWeight_crossing_le G rank injective x hx (P.erase e) J O
      ((Finset.erase_subset _ _).trans (Finset.filter_subset _ _)) e (Finset.notMem_erase _ _) u k z uz eOut
      (fun f hf => (Finset.mem_filter.mp (Finset.mem_erase.mp hf).2).2) sector
      (fun p => (pick p).1) (fun p => (pick p).2.2) hreal marks
    refine bound.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sourceCorrelationOn_mono_support G x hx (Finset.erase_subset _ _) _ _) (hx e).1)
      (sourceCorrelationOn_nonneg G x (fun f => (hx f).1) O _ _))
  · rw [Finset.not_nonempty_iff_eq_empty.mp nonempty,Finset.sum_empty]
    exact Finset.sum_nonneg fun q _ => cap0 q

end
end PaperA.Ising.StaticWinding

end
end NativeMagneticParityLastExit

section NativeTorusMagneticSlopeLower

/-! The finite positive-field coupling slope follows from the local
bond-deletion estimate. All cluster weights are those of the original
periodic Gibbs state. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.GaussianReflection
noncomputable section
open scoped Classical BigOperators NNReal
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.StaticWinding
open PaperA.Ising.Torus

variable {L : ℕ} [NeZero L]

set_option maxHeartbeats 600000 in
theorem sum_torusMagnetizationLoss_le_feedback (hL : 5 ≤ L) (K t : ℝ≥0) (o : Vertex L)
    (boundary : MagneticExteriorBondDeletionBound (graph L) (fun _ => K) (fun _ => t)) :
    let D := deriv (fun c : ℝ => uniformFieldMagnetization (graph L) (fun _ => c) o (t : ℝ)) (K : ℝ)
    let χ := ∑ a : Vertex L, fieldIsingCovariance (graph L) (fun _ => (K : ℝ)) (fun _ => (t : ℝ))
      (siteSpin a) (siteSpin o)
    let B := torusBubble L (K : ℝ)
    let A := magneticClusterMagnetizationLoss (graph L) (fun _ => K) (fun _ => t) o
    (∑ e : Bond L, (A ((graph L).src e) ((graph L).dst e) +
      A ((graph L).dst e) ((graph L).src e))) ≤ 8 * (t : ℝ) * B * χ + 16 * (K : ℝ) * B * D := by
  intro D χ B A
  let G := graph L
  let g := isingCorrelation G (fun _ => (K : ℝ))
  let C (k : Vertex L) := fieldIsingCovariance G (fun _ => (K : ℝ)) (fun _ => (t : ℝ)) (siteSpin k) (siteSpin o)
  let R (e : Bond L) := fieldIsingCovariance G (fun _ => (K : ℝ)) (fun _ => (t : ℝ)) (bondSpin G e) (siteSpin o)
  let T (u v : Vertex L) := ∑ k, g u k * g v k * ((t : ℝ) * C k)
  let U (u v : Vertex L) := ∑ f : Bond L, (K : ℝ) *
    (g u (G.src f) * g v (G.src f) + g u (G.dst f) * g v (G.dst f)) * R f
  have localBound (u v : Vertex L) : A u v ≤ T u v + U u v := by
    refine (magneticClusterMagnetizationLoss_le_slopeFeedback G (fun _ => K) (fun _ => t) boundary o u v).trans_eq ?_
    congr 1
    · apply Finset.sum_congr rfl
      intro k _
      change (t : ℝ) * g v k * (g u k * C k) = _
      ring
    · apply Finset.sum_congr rfl
      intro f _
      change (K : ℝ) * (g v (G.src f) * g u (G.src f) + g v (G.dst f) * g u (G.dst f)) * R f = _
      ring
  have sitePart : (∑ e : Bond L, T (G.src e) (G.dst e)) ≤ 4 * (t : ℝ) * B * χ := by
    have sum := sum_torusBond_weighted_correlationProducts_le_bubble hL K (fun k => (t : ℝ) * C k)
      (fun k => mul_nonneg t.property
        (fieldIsingCovariance_site_nonneg G _ (fun _ => K.property) _ k o))
    rw [← Finset.mul_sum] at sum
    exact sum.trans_eq (by change 4 * B * ((t : ℝ) * χ) = _; ring)
  have bondPart : (∑ e : Bond L, U (G.src e) (G.dst e)) ≤ 8 * (K : ℝ) * B * D := by
    unfold U
    rw [Finset.sum_comm]
    have term (f : Bond L) :
        (∑ e : Bond L, (K : ℝ) * (g (G.src e) (G.src f) * g (G.dst e) (G.src f) +
          g (G.src e) (G.dst f) * g (G.dst e) (G.dst f)) * R f) ≤ 8 * (K : ℝ) * B * R f := by
      have nonneg : 0 ≤ R f := by
        rw [show R f = fieldIsingCovariance G (fun _ => (K : ℝ)) (fun _ => (t : ℝ))
            (siteSpin o) (bondSpin G f) by
          unfold R fieldIsingCovariance
          rw [show (fun σ => bondSpin G f σ * siteSpin o σ) = (fun σ => siteSpin o σ * bondSpin G f σ)
            from funext (fun _ => mul_comm _ _),mul_comm]]
        exact fieldIsingCovariance_site_bond_nonneg G (fun _ => K) (fun _ => t) o f
      rw [← Finset.sum_mul,← Finset.mul_sum,Finset.sum_add_distrib]
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add
        (sum_torusBond_correlationProduct_le_bubble hL K (G.src f))
        (sum_torusBond_correlationProduct_le_bubble hL K (G.dst f))) K.property) nonneg).trans_eq ?_
      change (K : ℝ) * (4 * B + 4 * B) * R f = _
      ring
    refine (Finset.sum_le_sum (fun f _ => term f)).trans_eq ?_
    rw [← Finset.mul_sum]
    rw [show D = ∑ f, R f from deriv_uniformCouplingMagnetization_eq_sum_siteBondCovariance G o _ _]
  have sumBound := Finset.sum_le_sum (s := (Finset.univ : Finset (Bond L)))
    (fun e _ => add_le_add (localBound (G.src e) (G.dst e)) (localBound (G.dst e) (G.src e)))
  have Tsymm (v w : Vertex L) : T v w = T w v := Finset.sum_congr rfl fun k _ => by ring
  have Usymm (v w : Vertex L) : U v w = U w v := Finset.sum_congr rfl fun f _ => by ring
  have combined : (∑ e : Bond L, ((T (G.src e) (G.dst e) + U (G.src e) (G.dst e)) +
      (T (G.dst e) (G.src e) + U (G.dst e) (G.src e)))) =
        2 * ((∑ e : Bond L, T (G.src e) (G.dst e)) + ∑ e : Bond L, U (G.src e) (G.dst e)) := by
    simp only [Finset.sum_add_distrib]
    rw [show (∑ e : Bond L, T (G.dst e) (G.src e)) = ∑ e : Bond L, T (G.src e) (G.dst e)
      from Finset.sum_congr rfl fun e _ => Tsymm _ _,
      show (∑ e : Bond L, U (G.dst e) (G.src e)) = ∑ e : Bond L, U (G.src e) (G.dst e)
      from Finset.sum_congr rfl fun e _ => Usymm _ _]
    ring
  rw [combined] at sumBound
  exact sumBound.trans ((mul_le_mul_of_nonneg_left (add_le_add sitePart bondPart) (by norm_num)).trans_eq (by ring))

theorem deriv_torusMagnetization_ge_guarded_of_boundaryDeletion (hL : 5 ≤ L) (K t : ℝ≥0) (o : Vertex L)
    (boundary : MagneticExteriorBondDeletionBound (graph L) (fun _ => K) (fun _ => t)) :
    let D := deriv (fun c : ℝ => uniformFieldMagnetization (graph L) (fun _ => c) o (t : ℝ)) (K : ℝ)
    let M := uniformFieldMagnetization (graph L) (fun _ => (K : ℝ)) o (t : ℝ)
    let χ := ∑ a : Vertex L, fieldIsingCovariance (graph L) (fun _ => (K : ℝ)) (fun _ => (t : ℝ))
      (siteSpin a) (siteSpin o)
    let B := torusBubble L (K : ℝ)
    2 * (t : ℝ) * B ≤ M → 4 * M * χ / (1 + 16 * (K : ℝ) * B) ≤ D :=
  deriv_torusMagnetization_ge_guarded_of_lossBound hL K t o
    (sum_torusMagnetizationLoss_le_feedback hL K t o boundary)

end
end PaperA.Ising.GaussianReflection

end
end NativeTorusMagneticSlopeLower

section NativeMagneticBoundaryDeletion

/-! Interpret the parity last-exit bound on the actual field-ghost graph
with the fields on the deleted vertices set to zero. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators ENNReal NNReal
open PaperA.FK PaperA.Ising PaperA.Ising.FreeLatticeBox PaperA.Relay.Current

variable {V E : Type*} [Fintype V] [Fintype E]

private theorem tanh_le_nonneg_coupling {K : ℝ} (hK : 0 ≤ K) : Real.tanh K ≤ K := by
  let f (z : ℝ) := z * Real.cosh z - Real.sinh z
  have derivative (z : ℝ) : HasDerivAt f (z * Real.sinh z) z := by
    have d := ((hasDerivAt_id z).mul (Real.hasDerivAt_cosh z)).sub (Real.hasDerivAt_sinh z)
    change HasDerivAt f ((1 : ℝ) * Real.cosh z + z * Real.sinh z - Real.cosh z) z at d
    simpa only [one_mul,add_sub_cancel_left] using d
  have inc : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun z _ => (derivative z).continuousAt.continuousWithinAt)
      (fun z _ => (derivative z).differentiableAt.differentiableWithinAt)
    intro z hz
    have hz' : 0 ≤ z := show z ∈ Set.Ici 0 from interior_subset hz
    rw [(derivative z).deriv]
    exact mul_nonneg hz' (Real.sinh_nonneg_iff.mpr hz')
  have lower := inc (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hK hK
  rw [Real.tanh_eq_sinh_div_cosh]
  apply (div_le_iff₀ (Real.cosh_pos _)).mpr
  apply sub_nonneg.mp
  simpa only [f,zero_mul,Real.sinh_zero,sub_zero] using lower

set_option maxHeartbeats 1800000 in
/-- The pointwise boundary loss required by the finite magnetic slope
bound follows from the actual parity-current last-exit expansion. -/
theorem magneticExteriorBondDeletionBound (G : Graph V E) (K : E → ℝ≥0) (b : V → ℝ≥0) :
    MagneticExteriorBondDeletionBound G K b := by
  intro S hg v
  let _ : DecidableEq (Option V) := Classical.decEq _
  let _ : DecidableEq (E ⊕ V) := Classical.decEq _
  let H := fieldGhostGraph G
  let b' := magneticExteriorFields b S
  let T := Sum.elim K b'
  let x (e : E ⊕ V) := Real.tanh (T e)
  let U := (Finset.univ : Finset (Option V)) \ S
  let J := (Finset.univ : Finset (E ⊕ V)).filter fun e => match e with
    | .inl _ => True
    | .inr y => some y ∉ S
  let P := J.filter (fun f => H.src f ≠ none ∧ H.dst f ≠ none)
  let O := J ∩ internalEdges H U
  let g := isingCorrelation G (fun d => K d)
  let ext := magneticClusterExteriorMagnetization G K b S
  let rank (e : E ⊕ V) : ℕ := (Fintype.equivFin (E ⊕ V) e).val
  have injective : Function.Injective rank := Fin.val_injective.comp (Fintype.equivFin (E ⊕ V)).injective
  have x0 (e : E ⊕ V) : 0 ≤ x e :=
    (maskedTanh_nonneg Finset.univ T e).trans_eq (ite_eq_left (Finset.mem_univ e))
  have hx (e : E ⊕ V) : 0 ≤ x e ∧ x e ≤ 1 := ⟨x0 e,(Real.tanh_lt_one _).le⟩
  have Uv (y : V) : some y ∈ U ↔ some y ∉ S := by simp [U]
  have Ug : (none : Option V) ∈ U := by simp [U,hg]
  have physical (e : E) : Sum.inl e ∈ J := by simp [J]
  have ghost (y : V) : Sum.inr y ∈ J ↔ some y ∉ S := by simp [J]
  have ghostKept (e : E ⊕ V) (he : e ∈ J) (incident : H.src e = none ∨ H.dst e = none) :
      H.src e ∈ U ∧ H.dst e ∈ U := by
    cases e with
    | inl e => simpa [H,fieldGhostGraph] using incident
    | inr y => exact ⟨(Uv y).mpr ((ghost y).mp he),Ug⟩
  have allowed : O = internalEdges H U := by
    apply Finset.inter_eq_right.mpr
    intro e he
    cases e with
    | inl e => exact physical e
    | inr y => exact (ghost y).mpr ((Uv y).mp (Finset.mem_filter.mp he).2.1)
  let emb : G.Embedding H :=
    { vertex := ⟨some,Option.some_injective V⟩
      edge := ⟨Sum.inl,Sum.inl_injective⟩
      src_eq := fun _ => rfl
      dst_eq := fun _ => rfl }
  have Pmap : P = (Finset.univ : Finset E).map emb.edge := by
    ext d
    cases d with
    | inl e => simp [P,H,fieldGhostGraph,physical,emb]
    | inr y => simp [P,H,fieldGhostGraph,emb]
  have pair (a c : V) : sourceCorrelationOn H x P (some a) (some c) = g a c := by
    rw [Pmap]
    have eq := emb.sourceCorrelationOn_map x Finset.univ a c
    change _ = sourceCorrelationOn G (fun e => Real.tanh (K e)) Finset.univ a c at eq
    rw [sourceCorrelationOn_univ] at eq
    exact eq.trans (isingCorrelation_eq_source G (fun e => (K e : ℝ)) (fun e => (K e).property) a c).symm
  have deletedZero (d : E ⊕ V) (hd : d ∉ J) : x d = 0 := by
    cases d with
    | inl e => exact (hd (physical e)).elim
    | inr y =>
      have h : some y ∈ S := by simpa [ghost] using hd
      simp [x,T,b',magneticExteriorFields,h]
  have full : sourceCorrelationOn H x J (some v) none =
      fieldIsingAverage G (fun d => K d) (fun y => b' y) (siteSpin v) := by
    have noChange : sourceCorrelationOn H x J (some v) none = sourceCorrelationOn H x Finset.univ (some v) none := by
      unfold sourceCorrelationOn
      rw [sourceSumOn_eq_zero_extension,sourceSumOn_eq_zero_extension,
        sourceSumOn_eq_zero_extension,sourceSumOn_eq_zero_extension]
      have funEq : (fun d => if d ∈ J then x d else 0) = fun d => if d ∈ (Finset.univ : Finset (E ⊕ V)) then x d else 0 := by
        funext d
        by_cases hd : d ∈ J
        · simp [hd]
        · simp [hd,deletedZero d hd]
      rw [funEq]
    rw [noChange,fieldIsingAverage_eq_ghostCurrentRatio G K b' (siteSpin v) (twoSource (some v) none)
      (liftGhostObservable_site_eq_character v)]
    have ratio := congrArg ENNReal.toReal (currentPartition_ratio_eq_restricted_correlation H Finset.univ T (some v) none)
    rw [ENNReal.toReal_div,ENNReal.toReal_ofReal (sourceCorrelationOn_nonneg H x x0 _ _ _)] at ratio
    exact ratio.symm
  have exterior (y : V) (hy : some y ∉ S) : sourceCorrelationOn H x O (some y) none = ext y := by
    rw [show ext y = _ from ite_eq_right hy,allowed]
    unfold sourceCorrelationOn
    rw [sourceSumOn_eq_zero_extension,sourceSumOn_eq_zero_extension,sourceSumOn_eq_zero_extension,
      sourceSumOn_eq_zero_extension]
    have agree : (fun d => if d ∈ internalEdges H U then x d else 0) =
        fun d => if d ∈ internalEdges H U then Real.tanh (Sum.elim K b d : ℝ≥0) else 0 := by
      funext d
      by_cases hd : d ∈ internalEdges H U
      · cases d with
        | inl e => simp [hd,x,T]
        | inr y =>
          have h := (Uv y).mp (Finset.mem_filter.mp hd).2.1
          simp [hd,x,T,b',magneticExteriorFields,h]
      · simp [hd]
    rw [agree]
    congr 4
    all_goals
      funext d
      by_cases hd : (fieldGhostGraph G).src d ∉ S ∧ (fieldGhostGraph G).dst d ∉ S <;>
        simp [internalEdges,H,U,hd]
  have bound := sourceCorrelationOn_sub_le_last_physical_crossings H rank injective x hx J U
    (Option.some_ne_none v) Ug ghostKept
  dsimp only at bound
  let F (d : E ⊕ V) (p q : Option V) :=
    (x d * sourceCorrelationOn H x P (some v) p) * sourceCorrelationOn H x O q none
  change sourceCorrelationOn H x J (some v) none - sourceCorrelationOn H x O (some v) none ≤
    ∑ d ∈ parityBoundaryCrossings H P U, F d.1 d.2 (parityWalkNext H d.2 d.1) at bound
  rw [sum_parityBoundaryCrossings H P U F,Pmap,Finset.sum_map,full] at bound
  have lhs : sourceCorrelationOn H x O (some v) none = ext v := by
    by_cases h : some v ∈ S
    · rw [show ext v = 0 from ite_eq_left h]
      unfold sourceCorrelationOn
      rw [show twoSource (some v) none = twoSource none (some v) from add_comm _ _,
        sourceSumOn_twoSource_eq_zero_of_isolated H x O (Option.some_ne_none v).symm,zero_div]
      intro d hd
      have ends := (Finset.mem_filter.mp (allowed ▸ hd)).2
      exact ⟨fun eq => ((Uv v).mp (eq ▸ ends.1)) h,fun eq => ((Uv v).mp (eq ▸ ends.2)) h⟩
    · exact exterior v h
  rw [lhs] at bound
  refine bound.trans (Finset.sum_le_sum fun e _ => ?_)
  have directed (k l : V) :
      (if some k ∉ U ∧ some l ∈ U then F (.inl e) (some k) (some l) else 0) ≤
      (K e : ℝ) * (if some k ∈ S ∧ some l ∉ S then g v k * ext l else 0) := by
    by_cases cut : some k ∈ S ∧ some l ∉ S
    · have h : some k ∉ U ∧ some l ∈ U := ⟨fun h => ((Uv k).mp h) cut.1,(Uv l).mpr cut.2⟩
      rw [ite_eq_left h,ite_eq_left cut]
      unfold F
      rw [pair,exterior l cut.2]
      have nonnegative : 0 ≤ ext l := (exterior l cut.2) ▸ sourceCorrelationOn_nonneg H x x0 O (some l) none
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (tanh_le_nonneg_coupling (K e).property) (zeroFieldCorrelation_nonneg G K v k))
        nonnegative).trans_eq (by change (K e : ℝ) * g v k * ext l = _; ring)
    · have h : ¬ (some k ∉ U ∧ some l ∈ U) := by simpa [Uv] using cut
      rw [ite_eq_right h,ite_eq_right cut,mul_zero]
  rw [mul_add]
  convert add_le_add (directed (G.src e) (G.dst e)) (directed (G.dst e) (G.src e)) using 1 <;>
    by_cases hs : some (G.src e) ∈ S <;> by_cases hd : some (G.dst e) ∈ S <;>
    simp [hs,hd,emb,H,fieldGhostGraph,U,g,ext]

end
end PaperA.Ising.StaticWinding

namespace PaperA.Ising.GaussianReflection
noncomputable section
open scoped Classical BigOperators NNReal
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.StaticWinding

/-- The guarded positive-field coupling slope on the physical torus,
with the local boundary loss discharged by the last-exit expansion. -/
theorem deriv_torusMagnetization_ge_guarded {L : ℕ} [NeZero L]
    (hL : 5 ≤ L) (K t : ℝ≥0) (o : Vertex L) :
    let D := deriv (fun c : ℝ => uniformFieldMagnetization (graph L) (fun _ => c) o (t : ℝ)) (K : ℝ)
    let M := uniformFieldMagnetization (graph L) (fun _ => (K : ℝ)) o (t : ℝ)
    let χ := ∑ a : Vertex L, fieldIsingCovariance (graph L) (fun _ => (K : ℝ)) (fun _ => (t : ℝ))
      (siteSpin a) (siteSpin o)
    let B := torusBubble L (K : ℝ)
    2 * (t : ℝ) * B ≤ M → 4 * M * χ / (1 + 16 * (K : ℝ) * B) ≤ D :=
  deriv_torusMagnetization_ge_guarded_of_boundaryDeletion hL K t o
    (magneticExteriorBondDeletionBound (graph L) (fun _ => K) (fun _ => t))

end
end PaperA.Ising.GaussianReflection

end
end NativeMagneticBoundaryDeletion
-/
-- P1 END PaperA.NativeMagneticBoundaryDeletion

-- P1 SOURCE PaperA.NativeMagneticExteriorMoment block
/-
module

public import PaperA.NativeMagneticExteriorPairMass
public import PaperA.NativeMagneticGhostCurrent

/-! Condition on the common ghost component and apply the second-moment
inequality to the sum of exterior two-point functions. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.StaticWinding

noncomputable section
open scoped Classical BigOperators ENNReal NNReal
open PaperA.FK PaperA.Ising PaperA.Relay.Current

variable {V E : Type*} [Fintype V] [Fintype E]

def componentMass (G : Graph V E) (K : E → ℝ≥0) (o : V) (S : Finset V) : ℝ≥0∞ :=
  totalCurrentEventMass G Finset.univ Finset.univ K 0 0
    (fun q => totalCurrentRootCluster G q o = S)

def componentProbability (G : Graph V E) (K : E → ℝ≥0) (o : V) (S : Finset V) : ℝ :=
  (componentMass G K o S).toReal / ((currentPartition G Finset.univ K 0).toReal)^2

private theorem componentMass_ne_top (G : Graph V E) (K : E → ℝ≥0) (o : V) (S : Finset V) :
    componentMass G K o S ≠ ⊤ := by
  have le : componentMass G K o S ≤ totalCurrentEventMass G Finset.univ Finset.univ K 0 0 (fun _ => True) := by
    unfold componentMass totalCurrentEventMass
    apply tsum_le_tsum
    intro q
    by_cases h : totalCurrentRootCluster G q o = S <;> simp [h]
  rw [totalCurrentEventMass_true] at le
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (currentPartition_ne_top _ _ _ _)
    (currentPartition_ne_top _ _ _ _)) le

theorem exteriorPairObservable_ne_top (G : Graph V E) (K : E → ℝ≥0) (S : Finset V) (u v : V) :
    exteriorPairObservable G K S u v ≠ ⊤ := by
  unfold exteriorPairObservable
  split
  · exact ENNReal.ofReal_ne_top
  · simp

theorem exteriorMoment_toReal_eq_sum (G : Graph V E) (K : E → ℝ≥0) (o : V)
    (F : Finset V → ℝ≥0∞) (finite : ∀ S, F S ≠ ⊤) :
    (∑ S, componentMass G K o S * F S).toReal / ((currentPartition G Finset.univ K 0).toReal)^2 =
      ∑ S, componentProbability G K o S * (F S).toReal := by
  rw [ENNReal.toReal_sum (fun S _ => ENNReal.mul_ne_top (componentMass_ne_top G K o S) (finite S)),
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro S _
  rw [ENNReal.toReal_mul,componentProbability]
  ring

theorem componentProbability_sum (G : Graph V E) (K : E → ℝ≥0) (o : V) :
    (∑ S, componentProbability G K o S) = 1 := by
  have partition := totalCurrentEventMass_sum_over_clusters G K 0 0 o (fun _ => True)
  simp only [ite_true,totalCurrentEventMass_true] at partition
  change currentPartition G Finset.univ K 0 * currentPartition G Finset.univ K 0 =
    ∑ S, componentMass G K o S at partition
  unfold componentProbability
  rw [← Finset.sum_div,← ENNReal.toReal_sum (fun S _ => componentMass_ne_top G K o S),
    ← partition,ENNReal.toReal_mul,pow_two,div_self]
  exact mul_ne_zero
    (ENNReal.toReal_ne_zero.mpr ⟨currentPartition_zero_ne_zero _ _ _,currentPartition_ne_top _ _ _ _⟩)
    (ENNReal.toReal_ne_zero.mpr ⟨currentPartition_zero_ne_zero _ _ _,currentPartition_ne_top _ _ _ _⟩)

theorem fieldCovariance_eq_exteriorComponentMean (G : Graph V E)
    (K : E → ℝ≥0) (b : V → ℝ≥0) (x y : V) :
    let H := fieldGhostGraph G
    let J := Sum.elim K b
    fieldIsingCovariance G (fun d => K d) (fun v => b v) (siteSpin x) (siteSpin y) =
      ∑ S, componentProbability H J none S * (exteriorPairObservable H J S (some x) (some y)).toReal := by
  intro H J
  let a := twoSource (some x) (some y)
  have events :
      totalCurrentEventMass H Finset.univ Finset.univ J 0 a
        (fun q => ¬ Reach H (commonPositive q Finset.univ Finset.univ) (some y) none) =
      totalCurrentEventMass H Finset.univ Finset.univ J 0 a
        (fun q => True ∧ some x ∉ totalCurrentRootCluster H q none ∧ some y ∉ totalCurrentRootCluster H q none) := by
    unfold totalCurrentEventMass
    rw [totalMass_eq_pair_tsum,totalMass_eq_pair_tsum]
    apply tsum_congr
    intro p
    have linked := currentPair_blue_sources_connected H Finset.univ 0 (some x) (some y) p
    rw [← componentOf_eq_iff_reach] at linked
    have same : (¬ Reach H (commonPositive (pairTotal p) Finset.univ Finset.univ) (some y) none) ↔
        (True ∧ some x ∉ totalCurrentRootCluster H (pairTotal p) none ∧
          some y ∉ totalCurrentRootCluster H (pairTotal p) none) := by
      simp only [true_and,mem_totalCurrentRootCluster,← componentOf_eq_iff_reach,linked,and_self]
      exact ⟨Ne.symm,Ne.symm⟩
    by_cases h : ¬ Reach H (commonPositive (pairTotal p) Finset.univ Finset.univ) (some y) none
    · rw [ite_eq_left h,ite_eq_left (same.mp h)]
    · rw [ite_eq_right h,ite_eq_right (fun k => h (same.mpr k))]
  rw [fieldIsingCovariance_site_eq_ghostDisconnectedMass,
    totalCurrentEventMass_swap H J a 0,events,
    totalCurrentEventMass_pair_exterior_average H J 0 none (some x) (some y) (fun _ => True)]
  simpa only [componentMass,ite_true,H,J] using
    exteriorMoment_toReal_eq_sum H J none (fun S => exteriorPairObservable H J S (some x) (some y))
      (fun S => exteriorPairObservable_ne_top H J S (some x) (some y))

/-- Two source pairs with a common marked site, conditioned to avoid the
ghost component, in units of the squared sourceless partition. -/
def magneticAnchoredPairMass (G : Graph V E) (K : E → ℝ≥0) (b : V → ℝ≥0) (x y z : V) : ℝ :=
  let H := fieldGhostGraph G
  let J := Sum.elim K b
  (totalCurrentEventMass H Finset.univ Finset.univ J (twoSource (some x) (some y)) (twoSource (some x) (some z))
    (fun q => some x ∉ totalCurrentRootCluster H q none)).toReal /
      ((currentPartition H Finset.univ J 0).toReal)^2

theorem magneticAnchoredPairMass_eq_exteriorComponentMoment (G : Graph V E)
    (K : E → ℝ≥0) (b : V → ℝ≥0) (x y z : V) :
    let H := fieldGhostGraph G
    let J := Sum.elim K b
    magneticAnchoredPairMass G K b x y z =
      ∑ S, componentProbability H J none S *
        (exteriorPairObservable H J S (some x) (some y)).toReal *
        (exteriorPairObservable H J S (some x) (some z)).toReal := by
  intro H J
  let a := twoSource (some x) (some y)
  let c := twoSource (some x) (some z)
  have events :
      totalCurrentEventMass H Finset.univ Finset.univ J a c
        (fun q => some x ∉ totalCurrentRootCluster H q none) =
      totalCurrentEventMass H Finset.univ Finset.univ J a c
        (fun q =>
          let S := totalCurrentRootCluster H q none
          (some x ∉ S ∧ some y ∉ S) ∧ some x ∉ S ∧ some z ∉ S) := by
    unfold totalCurrentEventMass
    rw [totalMass_eq_pair_tsum,totalMass_eq_pair_tsum]
    apply tsum_congr
    intro p
    have xz := currentPair_blue_sources_connected H Finset.univ a (some x) (some z) p
    have xy := currentPair_blue_sources_connected H Finset.univ c (some x) (some y) (p.2,p.1)
    have swap : pairTotal (p.2,p.1) = pairTotal p := funext fun _ => Nat.add_comm _ _
    rw [swap,← componentOf_eq_iff_reach] at xy
    rw [← componentOf_eq_iff_reach] at xz
    simp only [mem_totalCurrentRootCluster,← componentOf_eq_iff_reach,← xy,← xz,and_self]
  change (totalCurrentEventMass H Finset.univ Finset.univ J a c
      (fun q => some x ∉ totalCurrentRootCluster H q none)).toReal / _ = _
  rw [events,totalCurrentEventMass_two_pairs_exterior_average H J none (some x) (some y) (some x) (some z)]
  simp only [mul_assoc]
  simpa only [componentMass,ENNReal.toReal_mul,H,J] using
    exteriorMoment_toReal_eq_sum H J none
      (fun S => exteriorPairObservable H J S (some x) (some y) * exteriorPairObservable H J S (some x) (some z))
      (fun S => ENNReal.mul_ne_top (exteriorPairObservable_ne_top H J S (some x) (some y))
        (exteriorPairObservable_ne_top H J S (some x) (some z)))

/-- The anchored double-current sum bounds the square of the positive-field
susceptibility. This uses the shared exterior law, with no regularity or
transitivity hypothesis on the underlying finite graph. -/
theorem sum_magneticAnchoredPairMass_ge_susceptibility_sq (G : Graph V E)
    (K : E → ℝ≥0) (b : V → ℝ≥0) (x : V) :
    (∑ y, fieldIsingCovariance G (fun d => K d) (fun v => b v) (siteSpin x) (siteSpin y))^2 ≤
      ∑ y, ∑ z, magneticAnchoredPairMass G K b x y z := by
  let H := fieldGhostGraph G
  let J := Sum.elim K b
  let p := componentProbability H J none
  let F (S : Finset (Option V)) (y : V) := (exteriorPairObservable H J S (some x) (some y)).toReal
  let f (S : Finset (Option V)) := ∑ y, F S y
  let μ := ∑ S, p S*f S
  have normal : ∑ S, p S = 1 := componentProbability_sum H J none
  have variance : 0 ≤ ∑ S, p S*(f S-μ)^2 := Finset.sum_nonneg fun S _ =>
    mul_nonneg (div_nonneg ENNReal.toReal_nonneg (sq_nonneg _)) (sq_nonneg _)
  have expand : (∑ S, p S*(f S-μ)^2) = (∑ S, p S*(f S)^2)-μ^2 := by
    have each (S : Finset (Option V)) :
        p S*(f S-μ)^2 = p S*(f S)^2 - (p S*f S)*(2*μ) + p S*μ^2 := by ring
    simp_rw [each,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul]
    change (∑ S, p S*(f S)^2)-μ*(2*μ)+(∑ S, p S)*μ^2 = _
    rw [normal]
    ring
  have first : (∑ y, fieldIsingCovariance G (fun d => K d) (fun v => b v) (siteSpin x) (siteSpin y)) = μ := by
    simp_rw [fieldCovariance_eq_exteriorComponentMean]
    rw [Finset.sum_comm]
    unfold μ f F p H J
    simp only [Finset.mul_sum]
  have second : (∑ S, p S*(f S)^2) = ∑ y, ∑ z, magneticAnchoredPairMass G K b x y z := by
    have square (S : Finset (Option V)) : (f S)^2 = ∑ y, ∑ z, F S y * F S z := by
      simp only [pow_two,f,Finset.sum_mul,Finset.mul_sum]
      exact Finset.sum_comm
    simp_rw [square,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    rw [magneticAnchoredPairMass_eq_exteriorComponentMoment]
    simp only [F,p,H,J,mul_assoc]
  rw [first,← second]
  linarith only [variance,expand]

private theorem normalizedCurrentMass_ne_top (G : Graph V E) (K : E → ℝ≥0)
    (a b : Bits V) (P : (E → ℕ) → Prop) :
    totalCurrentEventMass G Finset.univ Finset.univ K a b P ≠ ⊤ := by
  have compare : totalCurrentEventMass G Finset.univ Finset.univ K a b P ≤
      totalCurrentEventMass G Finset.univ Finset.univ K a b (fun _ => True) := by
    unfold totalCurrentEventMass
    apply tsum_le_tsum
    intro q
    by_cases h : P q <;> simp [h]
  rw [totalCurrentEventMass_true] at compare
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (currentPartition_ne_top _ _ _ _)
    (currentPartition_ne_top _ _ _ _)) compare

private theorem fullCurrentPartitionRatio_eq_correlation (G : Graph V E) (K : E → ℝ≥0) (u v : V) :
    (currentPartition G Finset.univ K (twoSource u v)).toReal /
        (currentPartition G Finset.univ K 0).toReal =
      isingCorrelation G (fun e => K e) u v := by
  have ratio := congrArg ENNReal.toReal
    (currentPartition_ratio_eq_restricted_correlation G Finset.univ K u v)
  have nonneg : 0 ≤ sourceCorrelationOn G (fun e => Real.tanh (K e)) Finset.univ u v := by
    apply sourceCorrelationOn_nonneg
    intro d
    exact (maskedTanh_nonneg Finset.univ K d).trans_eq (ite_eq_left (Finset.mem_univ d))
  rw [ENNReal.toReal_div,ENNReal.toReal_ofReal nonneg,sourceCorrelationOn_univ] at ratio
  rw [isingCorrelation_eq_source G (fun e => K e) (fun e => (K e).property)]
  exact ratio

private theorem exteriorSingleMoment_eq_siteCorrelation_sub (G : Graph V E) (K : E → ℝ≥0)
    (o x y : V) :
    let g := isingCorrelation G (fun e => K e)
    (∑ S, componentProbability G K o S * (exteriorPairObservable G K S x y).toReal) =
      g x y - g x o * g o y := by
  intro g
  let a := twoSource x y
  let Z := (currentPartition G Finset.univ K 0).toReal
  let A (q : E → ℕ) := Reach G (commonPositive q Finset.univ Finset.univ) o y
  have avoiding :
      totalCurrentEventMass G Finset.univ Finset.univ K a 0 (fun q => ¬ A q) =
      totalCurrentEventMass G Finset.univ Finset.univ K 0 a
        (fun q =>
          let S := totalCurrentRootCluster G q o
          True ∧ x ∉ S ∧ y ∉ S) := by
    rw [totalCurrentEventMass_swap G K a 0]
    unfold totalCurrentEventMass
    rw [totalMass_eq_pair_tsum,totalMass_eq_pair_tsum]
    apply tsum_congr
    intro p
    have linked := currentPair_blue_sources_connected G Finset.univ 0 x y p
    rw [← componentOf_eq_iff_reach] at linked
    have same : (¬ A (pairTotal p)) ↔
        True ∧ x ∉ totalCurrentRootCluster G (pairTotal p) o ∧ y ∉ totalCurrentRootCluster G (pairTotal p) o := by
      simp only [A,true_and,mem_totalCurrentRootCluster,← componentOf_eq_iff_reach,linked,and_self]
    by_cases h : ¬ A (pairTotal p)
    · rw [ite_eq_left h,ite_eq_left (same.mp h)]
    · rw [ite_eq_right h,ite_eq_right (fun k => h (same.mpr k))]
  have charges : twoSource x o + twoSource o y = a := by
    unfold a twoSource
    rw [add_assoc,← add_assoc (Pi.single o 1) (Pi.single o 1),ZModModule.add_self,zero_add]
  have hitting := (currentPartition_product_eq_connectedMass G Finset.univ K (twoSource x o) o y).symm
  rw [charges] at hitting
  have total := totalCurrentEventMass_add_complement G Finset.univ Finset.univ K a 0 (fun _ => True) A
  simp only [true_and,totalCurrentEventMass_true] at total
  have split := congrArg ENNReal.toReal total
  rw [ENNReal.toReal_add (normalizedCurrentMass_ne_top G K a 0 A)
    (normalizedCurrentMass_ne_top G K a 0 (fun q => ¬ A q)),hitting,ENNReal.toReal_mul,ENNReal.toReal_mul] at split
  have Z0 : Z ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨currentPartition_zero_ne_zero _ _ _,currentPartition_ne_top _ _ _ _⟩
  have normalized := congrArg (· / Z^2) split
  rw [avoiding,totalCurrentEventMass_pair_exterior_average G K 0 o x y (fun _ => True),
    add_div] at normalized
  have moment := exteriorMoment_toReal_eq_sum G K o (fun S => exteriorPairObservable G K S x y)
    (fun S => exteriorPairObservable_ne_top G K S x y)
  simp only [ite_true] at normalized
  have hitReal : ((currentPartition G Finset.univ K (twoSource x o)).toReal *
      (currentPartition G Finset.univ K (twoSource o y)).toReal)/Z^2 = g x o * g o y := by
    dsimp only [g]
    rw [← fullCurrentPartitionRatio_eq_correlation G K x o,
      ← fullCurrentPartitionRatio_eq_correlation G K o y]
    change _ = _/Z * (_/Z)
    ring
  have totalReal : ((currentPartition G Finset.univ K a).toReal * Z)/Z^2 = g x y := by
    dsimp only [g]
    rw [← fullCurrentPartitionRatio_eq_correlation G K x y]
    change _ = (currentPartition G Finset.univ K a).toReal/Z
    field_simp [Z0]
  rw [hitReal,totalReal] at normalized
  change g x o*g o y + (∑ S, componentMass G K o S * exteriorPairObservable G K S x y).toReal /
    ((currentPartition G Finset.univ K 0).toReal)^2 = g x y at normalized
  rw [moment] at normalized
  linarith only [normalized]

private theorem exteriorPairValue_le_correlation (G : Graph V E) (K : E → ℝ≥0)
    (S : Finset V) (x y : V) :
    (exteriorPairObservable G K S x y).toReal ≤ isingCorrelation G (fun e => K e) x y := by
  by_cases outside : x ∉ S ∧ y ∉ S
  · rw [exteriorPairObservable,ite_eq_left outside]
    unfold exteriorCurrentCorrelation
    let c (e : E) := Real.tanh (K e)
    let O := internalEdges G (Finset.univ \ S)
    have nonneg (e : E) : 0 ≤ c e :=
      (maskedTanh_nonneg Finset.univ K e).trans_eq (ite_eq_left (Finset.mem_univ e))
    have exactReal :
        0 ≤ sourceCorrelationOn G c O x y := sourceCorrelationOn_nonneg G c nonneg O x y
    change (ENNReal.ofReal (sourceCorrelationOn G c O x y)).toReal ≤ _
    rw [ENNReal.toReal_ofReal exactReal,
      isingCorrelation_eq_source G (fun e => K e) (fun e => (K e).property)]
    exact (PaperA.Ising.FreeLatticeBox.sourceCorrelationOn_mono_support G c
      (fun e => ⟨nonneg e,(Real.tanh_lt_one _).le⟩) (Finset.subset_univ O) x y).trans_eq
      (sourceCorrelationOn_univ G c x y)
  · simp only [exteriorPairObservable,ite_eq_right outside,ENNReal.toReal_zero]
    rw [isingCorrelation_eq_source G (fun e => K e) (fun e => (K e).property)]
    exact sourceCorrelation_nonneg G _ (fun e =>
      (maskedTanh_nonneg Finset.univ K e).trans_eq (ite_eq_left (Finset.mem_univ e))) _ _

/-- Two source pairs with common endpoint (u). Requiring their cluster
to hit (o) costs at most the sum of the two single-pair hitting
probabilities, each weighted by the other full pair correlation. -/
theorem twoPairHitCurrentMass_le_correlation_products (G : Graph V E) (K : E → ℝ≥0)
    (o u x y : V) :
    let g := isingCorrelation G (fun e => K e)
    (totalCurrentEventMass G Finset.univ Finset.univ K (twoSource u x) (twoSource u y)
      (fun q => u ∈ totalCurrentRootCluster G q o)).toReal /
        ((currentPartition G Finset.univ K 0).toReal)^2 ≤
      g u y * g u o * g o x + g u x * g u o * g o y := by
  intro g
  let a := twoSource u x
  let b := twoSource u y
  let A (q : E → ℕ) := u ∈ totalCurrentRootCluster G q o
  let Z := (currentPartition G Finset.univ K 0).toReal
  let X := g u x
  let Y := g u y
  let p := componentProbability G K o
  let f (S : Finset V) := (exteriorPairObservable G K S u x).toReal
  let h (S : Finset V) := (exteriorPairObservable G K S u y).toReal
  have avoiding :
      totalCurrentEventMass G Finset.univ Finset.univ K a b (fun q => ¬ A q) =
      totalCurrentEventMass G Finset.univ Finset.univ K a b
        (fun q =>
          let S := totalCurrentRootCluster G q o
          (u ∉ S ∧ x ∉ S) ∧ u ∉ S ∧ y ∉ S) := by
    unfold totalCurrentEventMass
    rw [totalMass_eq_pair_tsum,totalMass_eq_pair_tsum]
    apply tsum_congr
    intro p
    have ux := currentPair_blue_sources_connected G Finset.univ b u x (p.2,p.1)
    have uy := currentPair_blue_sources_connected G Finset.univ a u y p
    have swap : pairTotal (p.2,p.1) = pairTotal p := funext fun _ => Nat.add_comm _ _
    rw [swap,← componentOf_eq_iff_reach] at ux
    rw [← componentOf_eq_iff_reach] at uy
    simp only [A,mem_totalCurrentRootCluster,← componentOf_eq_iff_reach,← ux,← uy,and_self]
  have sumExterior :
      (totalCurrentEventMass G Finset.univ Finset.univ K a b (fun q => ¬ A q)).toReal/Z^2 =
        ∑ S, p S*f S*h S := by
    rw [avoiding,totalCurrentEventMass_two_pairs_exterior_average G K o u x u y]
    simp only [mul_assoc]
    simpa only [componentMass,ENNReal.toReal_mul,Z,p,f,h] using
      exteriorMoment_toReal_eq_sum G K o
        (fun S => exteriorPairObservable G K S u x * exteriorPairObservable G K S u y)
        (fun S => ENNReal.mul_ne_top (exteriorPairObservable_ne_top G K S u x)
          (exteriorPairObservable_ne_top G K S u y))
  have split := totalCurrentEventMass_add_complement G Finset.univ Finset.univ K a b (fun _ => True) A
  simp only [true_and,totalCurrentEventMass_true] at split
  have normalized := congrArg (fun w : ℝ≥0∞ => w.toReal/Z^2) split
  rw [ENNReal.toReal_add (normalizedCurrentMass_ne_top G K a b A)
      (normalizedCurrentMass_ne_top G K a b (fun q => ¬ A q)),add_div,sumExterior,ENNReal.toReal_mul] at normalized
  have full : (currentPartition G Finset.univ K a).toReal *
      (currentPartition G Finset.univ K b).toReal / Z^2 = X*Y := by
    unfold X Y g
    rw [← fullCurrentPartitionRatio_eq_correlation G K u x,
      ← fullCurrentPartitionRatio_eq_correlation G K u y]
    change _ = _/Z * (_/Z)
    ring
  rw [full] at normalized
  have μf : (∑ S, p S*f S) = X - g u o*g o x :=
    exteriorSingleMoment_eq_siteCorrelation_sub G K o u x
  have μh : (∑ S, p S*h S) = Y - g u o*g o y :=
    exteriorSingleMoment_eq_siteCorrelation_sub G K o u y
  have nonneg : 0 ≤ ∑ S, p S*((X-f S)*(Y-h S)) := by
    apply Finset.sum_nonneg
    intro S _
    exact mul_nonneg (div_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
      (mul_nonneg (sub_nonneg.mpr (exteriorPairValue_le_correlation G K S u x))
        (sub_nonneg.mpr (exteriorPairValue_le_correlation G K S u y)))
  have each (S : Finset V) :
      p S*((X-f S)*(Y-h S)) =
        p S*(X*Y) - (p S*f S)*Y - (p S*h S)*X + p S*f S*h S := by ring
  simp_rw [each,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul] at nonneg
  have normal : ∑ S, p S = 1 := componentProbability_sum G K o
  rw [normal,one_mul,μf,μh] at nonneg
  change (totalCurrentEventMass G Finset.univ Finset.univ K a b A).toReal/Z^2 ≤
    Y*g u o*g o x + X*g u o*g o y
  nlinarith only [normalized,nonneg]

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.NativeMagneticExteriorMoment

-- P1 SOURCE PaperA.NativeMagneticMixedResponseBound block
/-
module

public import PaperA.IsingSourcePaths
public import PaperA.NativeMagneticMultiSourceResponse
public import PaperA.NativeMagneticExteriorGibbs
public import PaperA.NativeMagneticInteriorResponse

section RelayChamberCutParity

/-! A one-edge seam between consecutive chambers carries the same
relative winding tag on every cut of a fixed-source chain. -/

@[expose] public section
namespace PaperA.FK
noncomputable section
open scoped Classical BigOperators

variable {V E : Type*} [Fintype E]

def chamberCut (G : Graph V E) (U : Finset V) : Finset E :=
  Finset.univ.filter fun e =>
    (G.src e ∈ U ∧ G.dst e ∉ U) ∨ (G.dst e ∈ U ∧ G.src e ∉ U)

theorem sum_incidence_eq_chamberCut (G : Graph V E) (U : Finset V) (s : Bits E) :
    (∑ v ∈ U, (incident G).mulVecLin s v) = ∑ e ∈ chamberCut G U, s e := by
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct]
  rw [Finset.sum_comm, chamberCut, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  rw [← Finset.sum_mul]
  simp only [incident,Finset.sum_add_distrib,Finset.sum_ite_eq']
  by_cases hs : G.src e ∈ U <;> by_cases hd : G.dst e ∈ U <;>
    simp [hs,hd,ZModModule.add_self]

/-- On a chain of one-edge chambers, the source condition determines
every cut value up to the single shared bit at the first cut. -/
theorem one_edge_chamber_cut_tags {n : ℕ} (G : Graph V E)
    (chamber : Fin n → Finset V) (cut : Fin (n+1) → E)
    (distinct : ∀ i : Fin n, cut i.castSucc ≠ cut i.succ)
    (exactCuts : ∀ i : Fin n, chamberCut G (chamber i) = {cut i.castSucc,cut i.succ})
    (s b : Bits E) (sameSource : (incident G).mulVecLin s = (incident G).mulVecLin b) :
    ∀ i : Fin (n+1), s (cut i) = b (cut i) + (s (cut 0)-b (cut 0)) := by
  let c := s-b
  have ec : (incident G).mulVecLin c = 0 := by
    change (incident G).mulVecLin (s-b) = 0
    rw [map_sub,sameSource,sub_self]
  have adjacent (i : Fin n) : c (cut i.castSucc) = c (cut i.succ) := by
    have mass := sum_incidence_eq_chamberCut G (chamber i) c
    rw [ec,exactCuts i] at mass
    have hAdd : c (cut i.castSucc) + c (cut i.succ) = 0 := by
      simpa only [Pi.zero_apply,Finset.sum_const_zero,Finset.sum_pair (distinct i)] using mass.symm
    calc
      _ = (c (cut i.castSucc)+c (cut i.succ))+c (cut i.succ) := by
        rw [add_assoc,ZModModule.add_self,add_zero]
      _ = _ := by rw [hAdd,zero_add]
  have all (j : ℕ) (hj : j ≤ n) : c (cut ⟨j,by omega⟩) = c (cut 0) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      let i : Fin n := ⟨j,by omega⟩
      have step : c (cut ⟨j,by omega⟩) = c (cut ⟨j+1,by omega⟩) := adjacent i
      exact step.symm.trans (ih (by omega))
  intro i
  have h : s (cut i)-b (cut i) = s (cut 0)-b (cut 0) := all i.val (by have := i.isLt; omega)
  exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

end
end PaperA.FK

end
end RelayChamberCutParity

section NativeMagneticClusterSourceParity

/-! Parity of the marked endpoints in the six-source cluster
representation, with multiplicity when two endpoints coincide. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.StaticWinding

noncomputable section
open scoped Classical BigOperators ENNReal NNReal
open PaperA.FK PaperA.Ising PaperA.Relay.Current

variable {V E : Type*} [Fintype V] [Fintype E]

private theorem sum_multiplicityBoundary_eq_zero (G : Graph V E) (n : E → ℕ) :
    (∑ v, multiplicityBoundary G n v) = 0 := by
  simpa [multiplicityBoundary,chamberCut] using
    sum_incidence_eq_chamberCut G (Finset.univ : Finset V) (fun e => (n e : Bit))

private theorem totalEventMass_sourceSum_zero_of_ne_zero (G : Graph V E)
    (I : Finset E) (K : E → ℝ≥0) (a b : Bits V) (P : (E → ℕ) → Prop)
    (nonzero : totalCurrentEventMass G I I K a b P ≠ 0) : (∑ v, a v) = 0 := by
  by_contra absent
  apply nonzero
  unfold totalCurrentEventMass
  rw [totalMass_eq_pair_tsum]
  apply tsum_eq_zero_iff.mpr
  intro p
  have zero := sum_multiplicityBoundary_eq_zero G p.1.val
  rw [p.1.property.2] at zero
  exact (absent zero).elim

omit [Fintype V] in
private theorem restrictSources_add (S : Finset V) (a b : Bits V) :
    restrictSources S (a+b) = restrictSources S a + restrictSources S b := by
  funext v
  by_cases hv : v ∈ S <;> simp [restrictSources,hv]

private theorem sum_restrictSources_single (S : Finset V) (u : V) :
    (∑ v, restrictSources S (Pi.single u (1 : Bit)) v) = if u ∈ S then 1 else 0 := by
  rw [Finset.sum_eq_single u]
  · simp [restrictSources]
  · intro v _ h
    by_cases inside : v ∈ S <;> simp [restrictSources,inside,Pi.single_eq_of_ne h]
  · simp

private theorem sum_restrictSources_pair (S : Finset V) (x y : V) :
    (∑ v, restrictSources S (twoSource x y) v) =
      (if x ∈ S then 1 else 0) + (if y ∈ S then 1 else 0) := by
  rw [twoSource,restrictSources_add]
  simp only [Pi.add_apply,Finset.sum_add_distrib,sum_restrictSources_single]

/-- Number of endpoints of this physical edge in the selected component,
counting both endpoints even when they are the same site. -/
def magneticBondEndpointCount (G : Graph V E) (S : Finset (Option V)) (e : E) : ℕ :=
  (if some (G.src e) ∈ S then 1 else 0) + (if some (G.dst e) ∈ S then 1 else 0)

omit [Fintype V] [Fintype E] in
private theorem magneticBondEndpointCount_le_two (G : Graph V E) (S : Finset (Option V)) (e : E) :
    magneticBondEndpointCount G S e ≤ 2 := by
  unfold magneticBondEndpointCount
  split <;> split <;> decide

omit [Fintype E] in
private theorem sum_restrictSources_magneticBond (G : Graph V E) (S : Finset (Option V)) (e : E) :
    (∑ v, restrictSources S (magneticBondSources G e) v) = (magneticBondEndpointCount G S e : Bit) := by
  rw [magneticBondSources,sum_restrictSources_pair,magneticBondEndpointCount,Nat.cast_add]
  congr 1 <;> split <;> simp

/-- A nonzero interior mass in the six-source expansion has either one
or three of the four physical bond endpoints in the root component. -/
theorem magneticInteriorEndpoints_one_or_three (G : Graph V E) (K : E → ℝ≥0) (b : V → ℝ≥0)
    (x : V) (e f : E) (S : Finset (Option V)) (hx : some x ∈ S) (hg : none ∉ S)
    (nonzero :
      let H := fieldGhostGraph G
      let I := internalEdges H S
      totalCurrentEventMass H I I (Sum.elim K b)
        (restrictSources S (magneticBondSources G e + magneticBondSources G f + twoSource (some x) none))
        0 (fun q => totalCurrentRootCluster H q (some x) = S) ≠ 0) :
    magneticBondEndpointCount G S e + magneticBondEndpointCount G S f = 1 ∨
      magneticBondEndpointCount G S e + magneticBondEndpointCount G S f = 3 := by
  let count := magneticBondEndpointCount G S e + magneticBondEndpointCount G S f
  have sumZero := totalEventMass_sourceSum_zero_of_ne_zero (fieldGhostGraph G) _ _ _ _ _ nonzero
  have parity : (count : Bit) + 1 = 0 := by
    rw [restrictSources_add,restrictSources_add] at sumZero
    simp only [Pi.add_apply,Finset.sum_add_distrib,sum_restrictSources_magneticBond,
      sum_restrictSources_pair,hx,hg,ite_true,ite_false,add_zero] at sumZero
    simpa only [count,Nat.cast_add] using sumZero
  have residue : (count : Bit) = (1 : ℕ) := by
    calc
      (count : Bit) = ((count : Bit)+1)+1 := by rw [add_assoc,ZModModule.add_self,add_zero]
      _ = _ := by rw [parity,zero_add,Nat.cast_one]
  have odd : count % 2 = 1 := by
    simpa [Nat.ModEq] using (ZMod.natCast_eq_natCast_iff count 1 2).mp residue
  have cap : count ≤ 4 := Nat.add_le_add (magneticBondEndpointCount_le_two G S e)
    (magneticBondEndpointCount_le_two G S f)
  change count = 1 ∨ count = 3
  omega

end
end PaperA.Ising.StaticWinding

end
end NativeMagneticClusterSourceParity

section NativeMagneticResponseSectors

/-! The two nonzero sectors of a six-source current after conditioning
on its root cluster. The one-endpoint sector retains the required
subtraction with the full-model bond expectation. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.StaticWinding

noncomputable section
open scoped Classical BigOperators ENNReal NNReal
open PaperA.FK PaperA.Ising PaperA.Relay.Current

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Real current mass for a prescribed root cluster and source vector. -/
def magneticRootMass (G : Graph V E) (K : E → ℝ≥0) (b : V → ℝ≥0) (x : V)
    (S : Finset (Option V)) (a : Bits (Option V)) : ℝ :=
  let H := fieldGhostGraph G
  let J := Sum.elim K b
  (totalCurrentEventMass H Finset.univ Finset.univ J a 0
    (fun q => totalCurrentRootCluster H q (some x) = S)).toReal

theorem magneticRootMass_nonneg (G : Graph V E) (K : E → ℝ≥0) (b : V → ℝ≥0) (x : V)
    (S : Finset (Option V)) (a : Bits (Option V)) : 0 ≤ magneticRootMass G K b x S a :=
  ENNReal.toReal_nonneg

private theorem magneticRootMass_insert_exterior (G : Graph V E)
    (K : E → ℝ≥0) (b : V → ℝ≥0) (x : V) (S : Finset (Option V))
    (root : some x ∈ S) (ghost : none ∉ S) (a c : Bits (Option V)) (F : Bits V → ℝ)
    (inside : restrictSources S a = a) (outside : restrictSources S c = 0)
    (character : liftGhostObservable F = zeroFieldSpinCharacter c) :
    magneticRootMass G K b x S (a+c) =
      magneticRootMass G K b x S a *
        fieldIsingAverage G (fun e => magneticExteriorCouplings G K S e)
          (fun v => magneticExteriorFields b S v) F := by
  dsimp only [magneticRootMass]
  rw [totalCurrentRootCluster_insert_exteriorSources (fieldGhostGraph G) (Sum.elim K b) S a c root inside outside,
    ENNReal.toReal_mul,ENNReal.toReal_div]
  exact congrArg (_ * ·) (magneticExteriorAverage_eq_currentRatio G K b S ghost F c character).symm

omit [Fintype E] in
private theorem liftGhostObservable_site_bond_eq_character (G : Graph V E) (z : V) (e : E) :
    liftGhostObservable (fun s => siteSpin z s * bondSpin G e s) =
      zeroFieldSpinCharacter (twoSource (some z) none + magneticBondSources G e) := by
  funext s
  change liftGhostObservable (siteSpin z) s * liftGhostObservable (bondSpin G e) s = _
  rw [liftGhostObservable_site_eq_character,liftGhostObservable_bond_eq_character]
  simp only [zeroFieldSpinCharacter,add_dotProduct,spinSign_add]

/-- When exactly one endpoint of the two bonds lies in the cluster,
the six-source and four-source masses have the same interior factor. -/
theorem magneticOneEndpointSector_sub_eq (G : Graph V E)
    (K : E → ℝ≥0) (b : V → ℝ≥0) (x y z : V) (e f : E) (S : Finset (Option V))
    (root : some x ∈ S) (ghost : none ∉ S) (inY : some y ∈ S) (outZ : some z ∉ S)
    (outK : some (G.src f) ∉ S) (outL : some (G.dst f) ∉ S)
    (orientation : magneticBondSources G e = twoSource (some y) (some z)) :
    let M := magneticRootMass G K b x S
    let a := magneticBondSources G e
    let c := magneticBondSources G f
    let g := twoSource (some x) none
    let μ := fieldIsingAverage G (fun d => K d) (fun v => b v)
    let ν := fieldIsingAverage G (fun d => magneticExteriorCouplings G K S d)
        (fun v => magneticExteriorFields b S v)
    M (a+c+g) - M (a+g) * μ (bondSpin G f) =
      M (twoSource (some y) (some x)) *
        (ν (fun s => siteSpin z s * bondSpin G f s) - ν (siteSpin z) * μ (bondSpin G f)) := by
  intro M a c g μ ν
  let _ : DecidableEq (Option V) := Classical.decEq _
  let p := twoSource (some y) (some x)
  let q := twoSource (some z) none
  have pair : a + g = p + q := by
    dsimp only [a,g,p,q]
    rw [orientation]
    unfold twoSource
    abel
  have both : a+c+g = p+(q+c) := by
    calc
      a+c+g = (a+g)+c := by abel
      _ = p+(q+c) := by rw [pair,add_assoc]
  have hp : restrictSources S p = p := restrictSources_inside_pair S inY root
  have hq : restrictSources S q = 0 := restrictSources_outside_pair S outZ ghost
  have hc : restrictSources S c = 0 := restrictSources_outside_pair S outK outL
  have first : M (p+(q+c)) = M p*ν (fun s => siteSpin z s * bondSpin G f s) :=
    magneticRootMass_insert_exterior G K b x S root ghost p (q+c) _ hp
      (by rw [restrictSources_add,hq,hc,zero_add]) (liftGhostObservable_site_bond_eq_character G z f)
  have second : M (p+q) = M p*ν (siteSpin z) :=
    magneticRootMass_insert_exterior G K b x S root ghost p q _ hp hq
      (liftGhostObservable_site_eq_character z)
  rw [both,pair,first,second,mul_sub,mul_assoc]

/-- The one-endpoint sector has the exterior site-bond bound, with the
same current mass as the corresponding two-site covariance. -/
theorem magneticOneEndpointSector_sub_le (G : Graph V E)
    (K : E → ℝ≥0) (b : V → ℝ≥0) (x y z : V) (e f : E) (S : Finset (Option V))
    (root : some x ∈ S) (ghost : none ∉ S) (inY : some y ∈ S) (outZ : some z ∉ S)
    (outK : some (G.src f) ∉ S) (outL : some (G.dst f) ∉ S)
    (orientation : magneticBondSources G e = twoSource (some y) (some z)) :
    let M := magneticRootMass G K b x S
    let a := magneticBondSources G e
    let c := magneticBondSources G f
    let g := twoSource (some x) none
    let μ := fieldIsingAverage G (fun d => K d) (fun v => b v)
    let C₀ := isingCorrelation G (fun d => K d)
    M (a+c+g) - M (a+g) * μ (bondSpin G f) ≤
      M (twoSource (some y) (some x)) *
        (C₀ z (G.src f) * μ (siteSpin (G.dst f)) + C₀ z (G.dst f) * μ (siteSpin (G.src f))) := by
  intro M a c g μ C₀
  have difference := magneticOneEndpointSector_sub_eq G K b x y z e f S
    root ghost inY outZ outK outL orientation
  refine difference.le.trans ?_
  exact mul_le_mul_of_nonneg_left
    (fieldIsingExteriorSiteBondDifference_le G (magneticExteriorCouplings G K S) K
      (magneticExteriorFields b S) b (magneticExteriorCouplings_le G K S)
      (magneticExteriorFields_le b S) z f)
    (magneticRootMass_nonneg G K b x S _)

private theorem magneticExteriorSiteMean_eq_clusterExteriorMagnetization (G : Graph V E)
    (K : E → ℝ≥0) (b : V → ℝ≥0) (S : Finset (Option V)) (l : V)
    (ghost : none ∉ S) (outL : some l ∉ S) :
    fieldIsingAverage G (fun e => magneticExteriorCouplings G K S e)
      (fun v => magneticExteriorFields b S v) (siteSpin l) =
        magneticClusterExteriorMagnetization G K b S l := by
  let H := fieldGhostGraph G
  let J := Sum.elim K b
  let O := componentExteriorEdges H S
  have ratio := magneticExteriorAverage_eq_currentRatio G K b S ghost (siteSpin l)
    (twoSource (some l) none) (liftGhostObservable_site_eq_character l)
  have corr := congrArg ENNReal.toReal (currentPartition_ratio_eq_restricted_correlation H O J (some l) none)
  have nonneg : 0 ≤ sourceCorrelationOn H (fun e => Real.tanh (J e)) O (some l) none := by
    apply sourceCorrelationOn_nonneg
    intro e
    exact (maskedTanh_nonneg Finset.univ J e).trans_eq (ite_eq_left (Finset.mem_univ e))
  rw [ENNReal.toReal_div,ENNReal.toReal_ofReal nonneg] at corr
  rw [ratio,corr,magneticClusterExteriorMagnetization,ite_eq_right outL]
  congr 4
  unfold O componentExteriorEdges H
  congr 2
  exact congrArg (fun d : DecidableEq (Option V) => @Finset.instSDiff (Option V) d) (Subsingleton.elim _ _)

/-- The three-endpoint sector is exactly an interior three-source mass
weighted by the exterior magnetization of the last endpoint. -/
theorem magneticThreeEndpointSector_eq (G : Graph V E)
    (K : E → ℝ≥0) (b : V → ℝ≥0) (x y z k l : V) (e f : E) (S : Finset (Option V))
    (root : some x ∈ S) (ghost : none ∉ S) (inY : some y ∈ S)
    (inZ : some z ∈ S) (inK : some k ∈ S) (outL : some l ∉ S)
    (orientationE : magneticBondSources G e = twoSource (some y) (some z))
    (orientationF : magneticBondSources G f = twoSource (some k) (some l)) :
    magneticRootMass G K b x S
        (magneticBondSources G e + magneticBondSources G f + twoSource (some x) none) =
      magneticRootMass G K b x S (twoSource (some y) (some x) + twoSource (some z) (some k)) *
        magneticClusterExteriorMagnetization G K b S l := by
  let _ : DecidableEq (Option V) := Classical.decEq _
  let p := twoSource (some y) (some x) + twoSource (some z) (some k)
  let q := twoSource (some l) none
  have sources : magneticBondSources G e + magneticBondSources G f + twoSource (some x) none = p+q := by
    rw [orientationE,orientationF]
    dsimp only [p,q,twoSource]
    abel
  have hp : restrictSources S p = p := by
    rw [restrictSources_add,restrictSources_inside_pair S inY root,restrictSources_inside_pair S inZ inK]
  have hq : restrictSources S q = 0 := restrictSources_outside_pair S outL ghost
  rw [sources,magneticRootMass_insert_exterior G K b x S root ghost p q (siteSpin l) hp hq
    (liftGhostObservable_site_eq_character l),magneticExteriorSiteMean_eq_clusterExteriorMagnetization G K b S l ghost outL]

end
end PaperA.Ising.StaticWinding

end
end NativeMagneticResponseSectors

section NativeMagneticMixedResponseBound

/-! Assemble the finite-graph bound on the mixed response from the two
root-cluster sectors. The resulting terms have one positive-field
magnetization, one positive-field covariance and one zero-field
two-point function. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.StaticWinding

noncomputable section
open scoped Classical BigOperators ENNReal NNReal
open PaperA.FK PaperA.Ising PaperA.Relay.Current

variable {V E : Type*} [Fintype V] [Fintype E]

private def rootAvoidsGhost (x : V) (S : Finset (Option V)) : Prop :=
  some x ∈ S ∧ none ∉ S

private def admissibleRootMass (G : Graph V E) (K : E → ℝ≥0) (b : V → ℝ≥0) (x : V)
    (S : Finset (Option V)) (a : Bits (Option V)) : ℝ :=
  if rootAvoidsGhost x S then magneticRootMass G K b x S a else 0

private def magneticCurrentNormalizer (G : Graph V E) (K : E → ℝ≥0) (b : V → ℝ≥0) : ℝ :=
  ((currentPartition (fieldGhostGraph G) Finset.univ (Sum.elim K b) 0).toReal)^2

private theorem rootEventMass_ne_top {W D : Type*} [Fintype W] [Fintype D]
    (H : Graph W D) (J : D → ℝ≥0) (a : Bits W) (P : (D → ℕ) → Prop) :
    totalCurrentEventMass H Finset.univ Finset.univ J a 0 P ≠ ⊤ := by
  have bound : totalCurrentEventMass H Finset.univ Finset.univ J a 0 P ≤
      totalCurrentEventMass H Finset.univ Finset.univ J a 0 (fun _ => True) := by
    unfold totalCurrentEventMass
    apply tsum_le_tsum
    intro q
    by_cases h : P q <;> simp [h]
  rw [totalCurrentEventMass_true] at bound
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (currentPartition_ne_top _ _ _ _)
    (currentPartition_ne_top _ _ _ _)) bound

private theorem magneticSourceSiteCovariance_eq_admissibleRootMass_sum (G : Graph V E)
    (K : E → ℝ≥0) (b : V → ℝ≥0) (x : V) (a : Bits (Option V)) :
    magneticSourceSiteCovariance G K b x a =
      (∑ S, admissibleRootMass G K b x S (a+twoSource (some x) none)) / magneticCurrentNormalizer G K b := by
  let H := fieldGhostGraph G
  let J := Sum.elim K b
  let q := a+twoSource (some x) none
  have same :
      (fun p => none ∉ totalCurrentRootCluster H p (some x)) =
        (fun p => rootAvoidsGhost x (totalCurrentRootCluster H p (some x))) := by
    funext p
    apply propext
    have root : some x ∈ totalCurrentRootCluster H p (some x) :=
      (mem_totalCurrentRootCluster H p _ _).mpr .refl
    simp [rootAvoidsGhost,root]
  change (totalCurrentEventMass H Finset.univ Finset.univ J q 0
    (fun p => none ∉ totalCurrentRootCluster H p (some x))).toReal / magneticCurrentNormalizer G K b = _
  rw [same,totalCurrentEventMass_sum_over_clusters H J q 0 (some x) (rootAvoidsGhost x),ENNReal.toReal_sum]
  · congr 1
    apply Finset.sum_congr rfl
    intro S _
    by_cases h : rootAvoidsGhost x S <;> simp [admissibleRootMass,magneticRootMass,h,H,J,q]
  · intro S _
    by_cases h : rootAvoidsGhost x S
    · simpa only [h,ite_true] using rootEventMass_ne_top H J q
        (fun p => totalCurrentRootCluster H p (some x) = S)
    · simp [h]

private theorem fieldIsingCovariance_site_pair_eq_admissibleRootMass_sum (G : Graph V E)
    (K : E → ℝ≥0) (b : V → ℝ≥0) (x y : V) :
    fieldIsingCovariance G (fun e => K e) (fun v => b v) (siteSpin y) (siteSpin x) =
      (∑ S, admissibleRootMass G K b x S (twoSource (some y) (some x))) /
        magneticCurrentNormalizer G K b := by
  let _ : DecidableEq (Option V) := Classical.decEq _
  have charges : twoSource (some y) none + twoSource (some x) none = twoSource (some y) (some x) := by
    unfold twoSource
    rw [add_add_add_comm,ZModModule.add_self,add_zero]
  have identity :
      fieldIsingCovariance G (fun e => K e) (fun v => b v) (siteSpin y) (siteSpin x) =
        magneticSourceSiteCovariance G K b x (twoSource (some y) none) := by
    simpa only [magneticSourceSiteCovariance,mem_totalCurrentRootCluster] using
      fieldIsingCovariance_character_site_eq_ghostDisconnectedMass G K b (siteSpin y)
        (twoSource (some y) none) x (liftGhostObservable_site_eq_character y)
  rw [identity,magneticSourceSiteCovariance_eq_admissibleRootMass_sum,charges]

private def magneticSiteBondCap (G : Graph V E) (K : E → ℝ≥0) (b : V → ℝ≥0) (z : V) (f : E) : ℝ :=
  let C₀ := isingCorrelation G (fun d => K d)
  let μ := fieldIsingAverage G (fun d => K d) (fun v => b v)
  C₀ z (G.src f)*μ (siteSpin (G.dst f)) + C₀ z (G.dst f)*μ (siteSpin (G.src f))

private theorem siteMean_nonneg (G : Graph V E) (K : E → ℝ≥0) (b : V → ℝ≥0) (z : V) :
    0 ≤ fieldIsingAverage G (fun e => K e) (fun v => b v) (siteSpin z) := by
  rw [fieldIsingAverage_eq_ghostCurrentRatio G K b (siteSpin z) (twoSource (some z) none)
    (liftGhostObservable_site_eq_character z)]
  exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

private theorem magneticSiteBondCap_nonneg (G : Graph V E) (K : E → ℝ≥0)
    (b : V → ℝ≥0) (z : V) (f : E) : 0 ≤ magneticSiteBondCap G K b z f :=
  add_nonneg
    (mul_nonneg (zeroFieldCorrelation_nonneg G K z _) (siteMean_nonneg G K b _))
    (mul_nonneg (zeroFieldCorrelation_nonneg G K z _) (siteMean_nonneg G K b _))

private theorem exteriorMagnetization_nonneg (G : Graph V E) (K : E → ℝ≥0) (b : V → ℝ≥0)
    (S : Finset (Option V)) (l : V) : 0 ≤ magneticClusterExteriorMagnetization G K b S l := by
  unfold magneticClusterExteriorMagnetization
  split
  · exact le_rfl
  · apply sourceCorrelationOn_nonneg
    intro d
    exact (maskedTanh_nonneg Finset.univ (Sum.elim K b) d).trans_eq (ite_eq_left (Finset.mem_univ d))

private def oneEndpointCap (G : Graph V E) (K : E → ℝ≥0) (b : V → ℝ≥0)
    (x : V) (S : Finset (Option V)) (y z : V) (f : E) : ℝ :=
  admissibleRootMass G K b x S (twoSource (some y) (some x)) * magneticSiteBondCap G K b z f

private def threeEndpointContribution (G : Graph V E) (K : E → ℝ≥0) (b : V → ℝ≥0)
    (x : V) (S : Finset (Option V)) (y z k l : V) : ℝ :=
  if none ∉ S ∧ some z ∈ S ∧ some k ∈ S then
    magneticRootMass G K b x S (twoSource (some y) (some x) + twoSource (some z) (some k)) *
      magneticClusterExteriorMagnetization G K b S l
  else 0

private theorem oneEndpointCap_nonneg (G : Graph V E) (K : E → ℝ≥0) (b : V → ℝ≥0)
    (x : V) (S : Finset (Option V)) (y z : V) (f : E) :
    0 ≤ oneEndpointCap G K b x S y z f := by
  apply mul_nonneg _ (magneticSiteBondCap_nonneg G K b z f)
  unfold admissibleRootMass
  split
  · exact magneticRootMass_nonneg G K b x S _
  · exact le_rfl

private theorem threeEndpointContribution_nonneg (G : Graph V E) (K : E → ℝ≥0) (b : V → ℝ≥0)
    (x : V) (S : Finset (Option V)) (y z k l : V) :
    0 ≤ threeEndpointContribution G K b x S y z k l := by
  unfold threeEndpointContribution
  split
  · exact mul_nonneg (magneticRootMass_nonneg G K b x S _) (exteriorMagnetization_nonneg G K b S l)
  · exact le_rfl

/-- Sum of the four possible one-endpoint caps and four possible
three-endpoint contributions for a prescribed component. -/
private def mixedClusterCap (G : Graph V E) (K : E → ℝ≥0) (b : V → ℝ≥0)
    (x : V) (S : Finset (Option V)) (e f : E) : ℝ :=
  let y := G.src e
  let z := G.dst e
  let k := G.src f
  let l := G.dst f
  let A := oneEndpointCap G K b x S
  let T := threeEndpointContribution G K b x S
  A y z f + A z y f + A k l e + A l k e +
    T y z k l + T y z l k + T k l y z + T k l z y

private def mixedClusterNumerator (G : Graph V E) (K : E → ℝ≥0) (b : V → ℝ≥0)
    (x : V) (S : Finset (Option V)) (e f : E) : ℝ :=
  let μ := fieldIsingAverage G (fun d => K d) (fun v => b v)
  let M := admissibleRootMass G K b x S
  let g := twoSource (some x) none
  M (magneticBondSources G e + magneticBondSources G f + g) -
    M (magneticBondSources G e + g)*μ (bondSpin G f) -
    M (magneticBondSources G f + g)*μ (bondSpin G e)

private theorem mixedClusterNumerator_swap (G : Graph V E) (K : E → ℝ≥0) (b : V → ℝ≥0)
    (x : V) (S : Finset (Option V)) (e f : E) :
    mixedClusterNumerator G K b x S e f = mixedClusterNumerator G K b x S f e := by
  dsimp only [mixedClusterNumerator]
  rw [add_comm (magneticBondSources G e) (magneticBondSources G f)]
  ring

private theorem mixedClusterNumerator_le_oneEndpointCap (G : Graph V E)
    (K : E → ℝ≥0) (b : V → ℝ≥0) (x y z : V) (S : Finset (Option V)) (e f : E)
    (root : some x ∈ S) (ghost : none ∉ S) (inY : some y ∈ S) (outZ : some z ∉ S)
    (outK : some (G.src f) ∉ S) (outL : some (G.dst f) ∉ S)
    (orientation : magneticBondSources G e = twoSource (some y) (some z)) :
    mixedClusterNumerator G K b x S e f ≤ oneEndpointCap G K b x S y z f := by
  have minus0 : 0 ≤
      magneticRootMass G K b x S (magneticBondSources G f + twoSource (some x) none) *
        fieldIsingAverage G (fun d => K d) (fun v => b v) (bondSpin G e) :=
    mul_nonneg (magneticRootMass_nonneg G K b x S _) (fieldIsingAverage_bond_nonneg G K b e)
  simpa only [mixedClusterNumerator,oneEndpointCap,admissibleRootMass,rootAvoidsGhost,root,ghost,
    not_false_eq_true,and_self,ite_true,magneticSiteBondCap] using
    (sub_le_self _ minus0).trans
      (magneticOneEndpointSector_sub_le G K b x y z e f S root ghost inY outZ outK outL orientation)

private theorem mixedClusterNumerator_le_threeEndpointContribution (G : Graph V E)
    (K : E → ℝ≥0) (b : V → ℝ≥0) (x y z k l : V) (S : Finset (Option V)) (e f : E)
    (root : some x ∈ S) (ghost : none ∉ S) (inY : some y ∈ S) (inZ : some z ∈ S)
    (inK : some k ∈ S) (outL : some l ∉ S)
    (orientationE : magneticBondSources G e = twoSource (some y) (some z))
    (orientationF : magneticBondSources G f = twoSource (some k) (some l)) :
    mixedClusterNumerator G K b x S e f ≤ threeEndpointContribution G K b x S y z k l := by
  let M := magneticRootMass G K b x S
  let g := twoSource (some x) none
  let μ := fieldIsingAverage G (fun d => K d) (fun v => b v)
  have e0 : 0 ≤ M (magneticBondSources G e+g)*μ (bondSpin G f) :=
    mul_nonneg (magneticRootMass_nonneg G K b x S _) (fieldIsingAverage_bond_nonneg G K b f)
  have f0 : 0 ≤ M (magneticBondSources G f+g)*μ (bondSpin G e) :=
    mul_nonneg (magneticRootMass_nonneg G K b x S _) (fieldIsingAverage_bond_nonneg G K b e)
  have sector := magneticThreeEndpointSector_eq G K b x y z k l e f S root ghost
    inY inZ inK outL orientationE orientationF
  simpa only [mixedClusterNumerator,threeEndpointContribution,admissibleRootMass,rootAvoidsGhost,
    root,ghost,inZ,inK,not_false_eq_true,and_self,ite_true,M,g,μ] using
    ((sub_le_self _ f0).trans (sub_le_self _ e0)).trans_eq sector

private theorem mixedClusterNumerator_le_of_zero (G : Graph V E) (K : E → ℝ≥0)
    (b : V → ℝ≥0) (x : V) (S : Finset (Option V)) (e f : E)
    (zero : admissibleRootMass G K b x S
      (magneticBondSources G e + magneticBondSources G f + twoSource (some x) none) = 0) :
    mixedClusterNumerator G K b x S e f ≤ 0 := by
  have nonneg (a : Bits (Option V)) : 0 ≤ admissibleRootMass G K b x S a := by
    unfold admissibleRootMass
    split
    · exact magneticRootMass_nonneg G K b x S _
    · exact le_rfl
  dsimp only [mixedClusterNumerator]
  rw [zero]
  exact (sub_le_self _ (mul_nonneg (nonneg _) (fieldIsingAverage_bond_nonneg G K b e))).trans
    (sub_nonpos_of_le (mul_nonneg (nonneg _) (fieldIsingAverage_bond_nonneg G K b f)))

private theorem magneticRootMass_endpoints_one_or_three (G : Graph V E)
    (K : E → ℝ≥0) (b : V → ℝ≥0) (x : V) (e f : E) (S : Finset (Option V))
    (root : some x ∈ S) (ghost : none ∉ S)
    (nonzero : magneticRootMass G K b x S
      (magneticBondSources G e + magneticBondSources G f + twoSource (some x) none) ≠ 0) :
    magneticBondEndpointCount G S e + magneticBondEndpointCount G S f = 1 ∨
      magneticBondEndpointCount G S e + magneticBondEndpointCount G S f = 3 := by
  refine magneticInteriorEndpoints_one_or_three G K b x e f S root ghost ?_
  let H := fieldGhostGraph G
  let J := Sum.elim K b
  let a := magneticBondSources G e + magneticBondSources G f + twoSource (some x) none
  let I := internalEdges H S
  change totalCurrentEventMass H I I J (restrictSources S a) 0
    (fun q => totalCurrentRootCluster H q (some x) = S) ≠ 0
  intro zero
  apply nonzero
  change (totalCurrentEventMass H Finset.univ Finset.univ J a 0
    (fun q => totalCurrentRootCluster H q (some x) = S)).toReal = 0
  rw [totalCurrentRootCluster_mass_factor H S J a 0 root]
  have zeroSources : restrictSources S (0 : Bits (Option V)) = 0 := by
    funext v
    simp [restrictSources]
  rw [zeroSources,zero,zero_mul,ENNReal.toReal_zero]

private theorem mixedClusterNumerator_le_cap (G : Graph V E) (K : E → ℝ≥0) (b : V → ℝ≥0)
    (x : V) (S : Finset (Option V)) (e f : E) :
    mixedClusterNumerator G K b x S e f ≤ mixedClusterCap G K b x S e f := by
  let y := G.src e
  let z := G.dst e
  let k := G.src f
  let l := G.dst f
  let A := oneEndpointCap G K b x S
  let T := threeEndpointContribution G K b x S
  let cap := mixedClusterCap G K b x S e f
  let full := magneticBondSources G e + magneticBondSources G f + twoSource (some x) none
  have a₁ := oneEndpointCap_nonneg G K b x S y z f
  have a₂ := oneEndpointCap_nonneg G K b x S z y f
  have a₃ := oneEndpointCap_nonneg G K b x S k l e
  have a₄ := oneEndpointCap_nonneg G K b x S l k e
  have t₁ := threeEndpointContribution_nonneg G K b x S y z k l
  have t₂ := threeEndpointContribution_nonneg G K b x S y z l k
  have t₃ := threeEndpointContribution_nonneg G K b x S k l y z
  have t₄ := threeEndpointContribution_nonneg G K b x S k l z y
  have capEq : cap = A y z f + A z y f + A k l e + A l k e +
      T y z k l + T y z l k + T k l y z + T k l z y := rfl
  have cap0 : 0 ≤ cap := by
    rw [capEq]
    linarith only [a₁,a₂,a₃,a₄,t₁,t₂,t₃,t₄]
  have each {a : ℝ} (h :
      a = A y z f ∨ a = A z y f ∨ a = A k l e ∨ a = A l k e ∨
        a = T y z k l ∨ a = T y z l k ∨ a = T k l y z ∨ a = T k l z y) : a ≤ cap := by
    rw [capEq]
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      linarith only [a₁,a₂,a₃,a₄,t₁,t₂,t₃,t₄]
  by_cases active : rootAvoidsGhost x S
  · by_cases mass : magneticRootMass G K b x S full = 0
    · exact (mixedClusterNumerator_le_of_zero G K b x S e f
        (by simpa only [admissibleRootMass,active,ite_true] using mass)).trans cap0
    have orderE : magneticBondSources G e = twoSource (some y) (some z) := rfl
    have orderF : magneticBondSources G f = twoSource (some k) (some l) := rfl
    have swapE : magneticBondSources G e = twoSource (some z) (some y) := add_comm _ _
    have swapF : magneticBondSources G f = twoSource (some l) (some k) := add_comm _ _
    rcases magneticRootMass_endpoints_one_or_three G K b x e f S active.1 active.2 mass with one | three
    · by_cases hy : some (G.src e) ∈ S <;> by_cases hz : some (G.dst e) ∈ S <;>
        by_cases hk : some (G.src f) ∈ S <;> by_cases hl : some (G.dst f) ∈ S <;>
        simp [magneticBondEndpointCount,hy,hz,hk,hl] at one
      · exact (mixedClusterNumerator_le_oneEndpointCap G K b x y z S e f
          active.1 active.2 hy hz hk hl orderE).trans (each (by tauto))
      · exact (mixedClusterNumerator_le_oneEndpointCap G K b x z y S e f
          active.1 active.2 hz hy hk hl swapE).trans (each (by tauto))
      · rw [mixedClusterNumerator_swap]
        exact (mixedClusterNumerator_le_oneEndpointCap G K b x k l S f e
          active.1 active.2 hk hl hy hz orderF).trans (each (by tauto))
      · rw [mixedClusterNumerator_swap]
        exact (mixedClusterNumerator_le_oneEndpointCap G K b x l k S f e
          active.1 active.2 hl hk hy hz swapF).trans (each (by tauto))
    · by_cases hy : some (G.src e) ∈ S <;> by_cases hz : some (G.dst e) ∈ S <;>
        by_cases hk : some (G.src f) ∈ S <;> by_cases hl : some (G.dst f) ∈ S <;>
        simp [magneticBondEndpointCount,hy,hz,hk,hl] at three
      · exact (mixedClusterNumerator_le_threeEndpointContribution G K b x y z k l S e f
          active.1 active.2 hy hz hk hl orderE orderF).trans (each (by tauto))
      · exact (mixedClusterNumerator_le_threeEndpointContribution G K b x y z l k S e f
          active.1 active.2 hy hz hl hk orderE swapF).trans (each (by tauto))
      · rw [mixedClusterNumerator_swap]
        exact (mixedClusterNumerator_le_threeEndpointContribution G K b x k l y z S f e
          active.1 active.2 hk hl hy hz orderF orderE).trans (each (by tauto))
      · rw [mixedClusterNumerator_swap]
        exact (mixedClusterNumerator_le_threeEndpointContribution G K b x k l z y S f e
          active.1 active.2 hk hl hz hy orderF swapE).trans (each (by tauto))
  · exact (mixedClusterNumerator_le_of_zero G K b x S e f
      (by simp [admissibleRootMass,active])).trans cap0

private theorem mixedResponse_eq_sum_clusterNumerators (G : Graph V E)
    (K : E → ℝ≥0) (b : V → ℝ≥0) (x : V) (e f : E) :
    fieldIsingMixedBondResponse G (fun d => K d) (fun v => b v) x e f =
      (∑ S, mixedClusterNumerator G K b x S e f) / magneticCurrentNormalizer G K b := by
  rw [fieldIsingMixedBondResponse_eq_magneticSourceSiteCovariances]
  simp only [magneticSourceSiteCovariance_eq_admissibleRootMass_sum,mixedClusterNumerator,Finset.sum_sub_distrib]
  rw [← Finset.sum_mul,← Finset.sum_mul]
  ring

private theorem sum_oneEndpointCap_div (G : Graph V E)
    (K : E → ℝ≥0) (b : V → ℝ≥0) (x y z : V) (f : E) :
    (∑ S, oneEndpointCap G K b x S y z f) / magneticCurrentNormalizer G K b =
      fieldIsingCovariance G (fun d => K d) (fun v => b v) (siteSpin y) (siteSpin x) *
        magneticSiteBondCap G K b z f := by
  simp only [oneEndpointCap]
  rw [← Finset.sum_mul,← div_mul_eq_mul_div,← fieldIsingCovariance_site_pair_eq_admissibleRootMass_sum]

private theorem sum_threeEndpointContribution_div (G : Graph V E)
    (K : E → ℝ≥0) (b : V → ℝ≥0) (x y z k l : V) :
    (∑ S, threeEndpointContribution G K b x S y z k l) / magneticCurrentNormalizer G K b =
      magneticThreeSourceInteriorTerm G K b x y z k l := rfl

/-- The finite mixed-bond response is bounded by the twelve products
obtained from the one- and three-endpoint sectors. All weights refer
to the same finite graph, and the endpoints may coincide. -/
theorem fieldIsingMixedBondResponse_le_zeroField_products (G : Graph V E)
    (K : E → ℝ≥0) (b : V → ℝ≥0) (x : V) (e f : E) :
    let μ := fieldIsingAverage G (fun d => K d) (fun v => b v)
    let C₀ := isingCorrelation G (fun d => K d)
    let C (u : V) := fieldIsingCovariance G (fun d => K d) (fun v => b v) (siteSpin u) (siteSpin x)
    let y := G.src e
    let z := G.dst e
    let k := G.src f
    let l := G.dst f
    let U (v : V) (d : E) :=
      C₀ v (G.src d) * μ (siteSpin (G.dst d)) + C₀ v (G.dst d) * μ (siteSpin (G.src d))
    let T (u v w s : V) := μ (siteSpin s) * C u * C₀ v w
    fieldIsingMixedBondResponse G (fun d => K d) (fun v => b v) x e f ≤
      C y * U z f + C z * U y f + C k * U l e + C l * U k e +
        T y z k l + T y z l k + T k l y z + T k l z y := by
  intro μ C₀ C y z k l U T
  rw [mixedResponse_eq_sum_clusterNumerators]
  have compare := Finset.sum_le_sum (s := (Finset.univ : Finset (Finset (Option V))))
    (fun S _ => mixedClusterNumerator_le_cap G K b x S e f)
  refine (div_le_div_of_nonneg_right compare (sq_nonneg _)).trans ?_
  change (∑ S, mixedClusterCap G K b x S e f) / magneticCurrentNormalizer G K b ≤ _
  simp only [mixedClusterCap,Finset.sum_add_distrib,add_div,sum_oneEndpointCap_div,
    sum_threeEndpointContribution_div]
  change C y * U z f + C z * U y f + C k * U l e + C l * U k e +
      magneticThreeSourceInteriorTerm G K b x y z k l +
      magneticThreeSourceInteriorTerm G K b x y z l k +
      magneticThreeSourceInteriorTerm G K b x k l y z +
      magneticThreeSourceInteriorTerm G K b x k l z y ≤ _
  exact add_le_add
    (add_le_add (add_le_add
      (add_le_add le_rfl (magneticThreeSourceInteriorTerm_le G K b x y z k l))
      (magneticThreeSourceInteriorTerm_le G K b x y z l k))
      (magneticThreeSourceInteriorTerm_le G K b x k l y z))
    (magneticThreeSourceInteriorTerm_le G K b x k l z y)

end
end PaperA.Ising.StaticWinding

end
end NativeMagneticMixedResponseBound
-/
-- P1 END PaperA.NativeMagneticMixedResponseBound

-- P1 SOURCE PaperA.NativeMagneticMultiSourceResponse block
/-
module

public import PaperA.NativeMagneticBondResponse
public import PaperA.NativeMagneticExteriorPairMass

/-! Six-source current representation of the mixed derivative of a
magnetization with respect to two couplings. The two truncated products
retain their four-source subtractions. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.StaticWinding

noncomputable section
open scoped Classical BigOperators ENNReal NNReal
open PaperA.FK PaperA.Ising PaperA.Relay.Current

variable {V E : Type*} [Fintype V] [Fintype E]

/-- The parity sources of a lifted physical bond. -/
def magneticBondSources (G : Graph V E) (e : E) : Bits (Option V) :=
  twoSource (some (G.src e)) (some (G.dst e))

omit [Fintype E] in
theorem liftGhostObservable_bond_eq_character (G : Graph V E) (e : E) :
    liftGhostObservable (bondSpin G e) = zeroFieldSpinCharacter (magneticBondSources G e) := by
  let _ : DecidableEq (Option V) := Classical.decEq _
  funext s
  change spinSign ((s (some (G.src e))+s none)+(s (some (G.dst e))+s none)) =
    spinSign (dotProduct (magneticBondSources G e) s)
  unfold magneticBondSources twoSource
  rw [add_add_add_comm,ZModModule.add_self,add_zero,add_dotProduct,
    single_dotProduct,single_dotProduct,one_mul,one_mul]

/-- A source observable paired with the local spin, represented by
currents whose root component avoids the ghost. -/
def magneticSourceSiteCovariance (G : Graph V E)
    (K : E → ℝ≥0) (b : V → ℝ≥0) (x : V) (a : Bits (Option V)) : ℝ :=
  let H := fieldGhostGraph G
  let J := Sum.elim K b
  (totalCurrentEventMass H Finset.univ Finset.univ J (a + twoSource (some x) none) 0
    (fun q => none ∉ totalCurrentRootCluster H q (some x))).toReal /
    ((currentPartition H Finset.univ J 0).toReal)^2

private theorem fieldIsingCovariance_character_site_eq_magneticSourceSiteCovariance (G : Graph V E)
    (K : E → ℝ≥0) (b : V → ℝ≥0) (F : Bits V → ℝ) (x : V) (a : Bits (Option V))
    (character : liftGhostObservable F = zeroFieldSpinCharacter a) :
    fieldIsingCovariance G (fun e => K e) (fun v => b v) F (siteSpin x) =
      magneticSourceSiteCovariance G K b x a := by
  simpa only [magneticSourceSiteCovariance,mem_totalCurrentRootCluster] using
    fieldIsingCovariance_character_site_eq_ghostDisconnectedMass G K b F a x character

theorem fieldIsingMixedBondResponse_eq_magneticSourceSiteCovariances (G : Graph V E)
    (K : E → ℝ≥0) (b : V → ℝ≥0) (x : V) (e f : E) :
    let μ := fieldIsingAverage G (fun d => K d) (fun v => b v)
    let A := magneticSourceSiteCovariance G K b x
    fieldIsingMixedBondResponse G (fun d => K d) (fun v => b v) x e f =
      A (magneticBondSources G e + magneticBondSources G f) -
        A (magneticBondSources G e) * μ (bondSpin G f) -
        A (magneticBondSources G f) * μ (bondSpin G e) := by
  intro μ A
  let F := siteSpin x
  let Q := bondSpin G e
  let R := bondSpin G f
  let C := fieldIsingCovariance G (fun d => K d) (fun v => b v)
  have charQ := liftGhostObservable_bond_eq_character G e
  have charR := liftGhostObservable_bond_eq_character G f
  have charQR :
      liftGhostObservable (fun σ => Q σ*R σ) =
        zeroFieldSpinCharacter (magneticBondSources G e + magneticBondSources G f) := by
    funext σ
    change liftGhostObservable Q σ * liftGhostObservable R σ = _
    rw [charQ,charR]
    simp only [zeroFieldSpinCharacter,add_dotProduct,spinSign_add]
  have identity :
      fieldIsingMixedBondResponse G (fun d => K d) (fun v => b v) x e f =
        C (fun σ => Q σ*R σ) F - C Q F * μ R - C R F * μ Q := by
    have triple : (fun σ => (F σ*Q σ)*R σ) = fun σ => (Q σ*R σ)*F σ := by
      funext σ
      ring
    have pairQ : (fun σ => F σ*Q σ) = fun σ => Q σ*F σ := funext fun _ => mul_comm _ _
    have pairR : (fun σ => F σ*R σ) = fun σ => R σ*F σ := funext fun _ => mul_comm _ _
    unfold fieldIsingMixedBondResponse
    change C (fun σ => F σ*Q σ) R - C F R * μ Q - μ F * C Q R = _
    unfold C fieldIsingCovariance
    rw [triple,pairQ,pairR]
    change μ (fun σ => Q σ*R σ*F σ) - μ (fun σ => Q σ*F σ)*μ R -
        (μ (fun σ => R σ*F σ)-μ F*μ R)*μ Q -
        μ F*(μ (fun σ => Q σ*R σ)-μ Q*μ R) = _
    ring
  rw [identity]
  exact congrArg₂ (· - ·)
    (congrArg₂ (· - ·)
      (fieldIsingCovariance_character_site_eq_magneticSourceSiteCovariance G K b _ x _ charQR)
      (congrArg (· * μ R)
        (fieldIsingCovariance_character_site_eq_magneticSourceSiteCovariance G K b Q x _ charQ)))
    (congrArg (· * μ Q)
      (fieldIsingCovariance_character_site_eq_magneticSourceSiteCovariance G K b R x _ charR))

/-- Condition the disconnected current mass on its root cluster. This
keeps the restricted parity vectors on both sides of the cluster. -/
theorem magneticSourceSiteCovariance_eq_cluster_sum (G : Graph V E)
    (K : E → ℝ≥0) (b : V → ℝ≥0) (x : V) (a : Bits (Option V)) :
    let H := fieldGhostGraph G
    let J := Sum.elim K b
    let sources := a+twoSource (some x) none
    magneticSourceSiteCovariance G K b x a =
      (∑ S : Finset (Option V), if some x ∈ S ∧ none ∉ S then
        let I := internalEdges H S
        let T := @SDiff.sdiff (Finset (Option V)) (@Finset.instSDiff (Option V) (Classical.decEq _)) Finset.univ S
        let O := internalEdges H T
        totalCurrentEventMass H I I J (restrictSources S sources) 0
          (fun q => totalCurrentRootCluster H q (some x) = S) *
          (currentPartition H O J (restrictSources T sources) * currentPartition H O J 0)
        else 0).toReal / ((currentPartition H Finset.univ J 0).toReal)^2 := by
  intro H J sources
  let _ : DecidableEq (Option V) := Classical.decEq _
  dsimp only [magneticSourceSiteCovariance]
  change (totalCurrentEventMass H Finset.univ Finset.univ J sources 0
      (fun q => none ∉ totalCurrentRootCluster H q (some x))).toReal / _ = _
  rw [totalCurrentEventMass_source_component_eq_sum H J sources (some x) (fun S => none ∉ S)]
  apply congrArg (fun w : ℝ≥0∞ => w.toReal / ((currentPartition H Finset.univ J 0).toReal)^2)
  apply Finset.sum_congr rfl
  intro S _
  by_cases selected : some x ∈ S ∧ none ∉ S
  · simp only [ite_eq_left selected]
  · simp only [ite_eq_right selected]

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.NativeMagneticMultiSourceResponse

-- P1 SOURCE PaperA.NativeMagneticParitySuffixBound block
/-
module

public import PaperA.NativeMagneticParityWalkSplit
public import PaperA.NativeMagneticParityWalkSum

/-! Once a prefix is fixed, sum all its eligible continuations in the
retained region against the original parity-current weights. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.Ising PaperA.Ising.FreeLatticeBox

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Weight of a parity trace, including its sourceless exterior factor. -/
def orderedParityTraceWeight (G : Graph V E) (rank : E → ℕ) (x : E → ℝ)
    (J : Finset E) (u : V) (p : List E) : ℝ :=
  sourceWeight x p.toFinset *
    (sourceSumOn G x (J \ orderedParityCancelled G rank u p) 0 / sourceSumOn G x J 0)

set_option maxHeartbeats 600000 in
/-- The total continuation weight is at most the original prefix
weight times the two-point function of the retained graph. -/
theorem sum_orderedParityTraceWeight_append_le_exterior (G : Graph V E) (rank : E → ℕ)
    (injective : Function.Injective rank) (x : E → ℝ) (hx : ∀ f, 0 ≤ x f ∧ x f ≤ 1)
    (J O : Finset E) (u v : V) (front : List E) (tails : Finset (List E))
    (eligible : ∀ q ∈ tails, (∃ A ⊆ J, OrderedParityWalk G rank A u v (front ++ q)) ∧ q.toFinset ⊆ O) :
    (∑ q ∈ tails, orderedParityTraceWeight G rank x J u (front ++ q)) ≤
      orderedParityTraceWeight G rank x J u front *
        sourceCorrelationOn G x O (orderedParityEndpoint G u front) v := by
  let C := orderedParityCancelled G rank u front
  let H := J \ C
  let D := H ∩ O
  let k := orderedParityEndpoint G u front
  let W := orderedParityTraceWeight G rank x
  let M (q : List E) := ∑ Q : Finset E,
    if Q ⊆ D ∧ (incident G).mulVecLin (edgeBits Q) = twoSource k v ∧
      OrderedParityWalk G rank Q k v q then sourceWeight x Q else 0
  have nonneg : 0 ≤ W J u front := mul_nonneg (Finset.prod_nonneg fun e _ => (hx e).1)
    (div_nonneg (sourceSumOn_zero_pos G x (fun e => (hx e).1) _).le
      (sourceSumOn_zero_pos G x (fun e => (hx e).1) _).le)
  have localBound (q : List E) (qt : q ∈ tails) :
      W J u (front ++ q) ≤ W J u front * (M q / sourceSumOn G x D 0) := by
    obtain ⟨⟨A,hA,w⟩,kept⟩ := eligible q qt
    have tail := (w.split_at injective).2
    have support : A \ C ⊆ H := fun e he =>
      Finset.mem_sdiff.mpr ⟨hA (Finset.mem_sdiff.mp he).1,(Finset.mem_sdiff.mp he).2⟩
    have pathD : q.toFinset ⊆ D := fun e he =>
      Finset.mem_inter.mpr ⟨support (tail.edges_subset he),kept he⟩
    have exactTail := orderedParityWalkMass_eq_evenPartition G rank injective x support tail
    have compare := orderedParityWalkMass_div_even_le_of_support_subset G rank injective x hx
      (show D ⊆ H from Finset.inter_subset_left) tail pathD
    dsimp only at compare
    rw [exactTail,mul_div_assoc] at compare
    have split : W J u (front ++ q) = W J u front * W H k q := w.weight_split injective x (fun e => (hx e).1) J
    rw [split]
    exact mul_le_mul_of_nonneg_left compare nonneg
  refine (Finset.sum_le_sum localBound).trans ?_
  rw [← Finset.mul_sum,← Finset.sum_div]
  apply mul_le_mul_of_nonneg_left _ nonneg
  have traceSum := sum_orderedParityWalkMass_le_sourceSumOn G rank injective x (fun f => (hx f).1) D k v tails
  exact (div_le_div_of_nonneg_right traceSum (sourceSumOn_zero_pos G x (fun e => (hx e).1) D).le).trans
    (sourceCorrelationOn_mono_support G x hx Finset.inter_subset_right k v)

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.NativeMagneticParitySuffixBound

-- P1 SOURCE PaperA.NativeMagneticParityWalkSplit block
/-
module

public import PaperA.NativeMagneticParityWalk

/-! Split an ordered parity walk at a specified step. The suffix is an
ordered walk on exactly the graph left by cancelling the prefix. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.Ising

variable {V E : Type*} [Fintype E]

def orderedParityEndpoint (G : Graph V E) (u : V) : List E → V
  | [] => u
  | e :: tail => orderedParityEndpoint G (parityWalkNext G u e) tail

theorem orderedParityCancelled_append (G : Graph V E) (rank : E → ℕ) (u : V) (front back : List E) :
    orderedParityCancelled G rank u (front ++ back) =
      orderedParityCancelled G rank u front ∪
        orderedParityCancelled G rank (orderedParityEndpoint G u front) back := by
  induction front generalizing u with
  | nil => simp [orderedParityCancelled,orderedParityEndpoint]
  | cons e tail ih =>
    simp only [List.cons_append,orderedParityCancelled,orderedParityEndpoint]
    rw [ih,Finset.union_assoc]

/-- The occupied edges cancelled by a segment are its traversed ones.
The rest of the walk starts at its endpoint, with those edges removed. -/
theorem OrderedParityWalk.split_at {G : Graph V E} {rank : E → ℕ}
    (injective : Function.Injective rank) {A : Finset E} {u v : V} {front back : List E}
    (walk : OrderedParityWalk G rank A u v (front ++ back)) :
    let C := orderedParityCancelled G rank u front
    A ∩ C = front.toFinset ∧ OrderedParityWalk G rank (A \ C) (orderedParityEndpoint G u front) v back := by
  induction front generalizing A u with
  | nil =>
    simpa [orderedParityCancelled,orderedParityEndpoint] using walk
  | cons e tail ih =>
    cases walk with
    | @step _ _ _ _ _ _ eA eInc minE rest =>
      let S := Finset.univ.filter (fun f => parityWalkIncident G u f ∧ rank f ≤ rank e)
      let T := orderedParityCancelled G rank (parityWalkNext G u e) tail
      obtain ⟨hit,suffix⟩ := ih rest
      change A.erase e ∩ T = tail.toFinset at hit
      have inS : e ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,eInc,le_rfl⟩
      have onlyE (f : E) (fA : f ∈ A) (fS : f ∈ S) : f = e := by
        obtain ⟨inc,le⟩ := (Finset.mem_filter.mp fS).2
        exact injective (le_antisymm le (minE f fA inc))
      change A ∩ (S ∪ T) = (e :: tail).toFinset ∧
        OrderedParityWalk G rank (A \ (S ∪ T)) (orderedParityEndpoint G (parityWalkNext G u e) tail) v back
      constructor
      · rw [List.toFinset_cons]
        ext f
        by_cases same : f = e
        · subst f
          simp [eA,inS]
        · simp only [Finset.mem_inter,Finset.mem_union,Finset.mem_insert,same,false_or]
          have tailMem : f ∈ tail.toFinset ↔ f ∈ A ∧ f ∈ T := by
            rw [← hit,Finset.mem_inter]
            simp [same]
          rw [tailMem]
          exact ⟨fun h => ⟨h.1,h.2.resolve_left (fun fS => same (onlyE f h.1 fS))⟩,
            fun h => ⟨h.1,Or.inr h.2⟩⟩
      · have edges : A \ (S ∪ T) = A.erase e \ T := by
          ext f
          by_cases fA : f ∈ A
          · by_cases eq : f = e
            · subst f
              simp [inS]
            · have fS : f ∉ S := fun inSet => eq (onlyE f fA inSet)
              simp [eq,fA,fS]
          · simp [fA]
        rwa [edges]

/-- The activity and even-partition factors telescope when an ordered
walk is split at an intermediate step. -/
theorem OrderedParityWalk.weight_split [Fintype V] {G : Graph V E} {rank : E → ℕ}
    (injective : Function.Injective rank) {A : Finset E} {u v : V} {front back : List E}
    (walk : OrderedParityWalk G rank A u v (front ++ back)) (x : E → ℝ) (hx : ∀ e, 0 ≤ x e)
    (H : Finset E) :
    let C := orderedParityCancelled G rank u front
    let D := orderedParityCancelled G rank (orderedParityEndpoint G u front) back
    let Z (J : Finset E) := sourceSumOn G x J 0
    let W (J T B : Finset E) := sourceWeight x T * (Z (J \ B) / Z J)
    W H (front ++ back).toFinset (orderedParityCancelled G rank u (front ++ back)) =
      W H front.toFinset C * W (H \ C) back.toFinset D := by
  intro C D Z W
  obtain ⟨hit,suffix⟩ := walk.split_at injective
  have disjoint : Disjoint front.toFinset back.toFinset := by
    apply Finset.disjoint_left.mpr
    intro e frontE backE
    have hC : e ∈ C := (Finset.mem_inter.mp (hit.symm ▸ frontE)).2
    exact (Finset.mem_sdiff.mp (suffix.edges_subset backE)).2 hC
  have weight : sourceWeight x (front ++ back).toFinset =
      sourceWeight x front.toFinset * sourceWeight x back.toFinset := by
    rw [List.toFinset_append]
    exact Finset.prod_union disjoint
  have support : H \ orderedParityCancelled G rank u (front ++ back) = (H \ C) \ D := by
    rw [orderedParityCancelled_append]
    ext e
    simp [C,D,not_or,and_assoc]
  have pos : 0 < Z (H \ C) := sourceSumOn_zero_pos G x hx _
  have posH : 0 < Z H := sourceSumOn_zero_pos G x hx _
  change sourceWeight x (front ++ back).toFinset *
      (Z (H \ orderedParityCancelled G rank u (front ++ back)) / Z H) =
    sourceWeight x front.toFinset * (Z (H \ C) / Z H) *
      (sourceWeight x back.toFinset * (Z ((H \ C) \ D) / Z (H \ C)))
  rw [weight,support]
  field_simp [pos.ne',posH.ne']

private theorem list_split_at_last_missing {D : Finset E} {path : List E}
    (missing : ¬ path.toFinset ⊆ D) :
    ∃ front e back, path = front ++ e :: back ∧ e ∉ D ∧ back.toFinset ⊆ D := by
  induction path with
  | nil => exact (missing (by simp)).elim
  | cons e tail ih =>
    by_cases kept : tail.toFinset ⊆ D
    · have outside : e ∉ D := by
        intro he
        apply missing
        rw [List.toFinset_cons]
        exact Finset.insert_subset_iff.mpr ⟨he,kept⟩
      exact ⟨[],e,tail,rfl,outside,kept⟩
    · obtain ⟨front,f,back,eq,outside,backKept⟩ := ih kept
      exact ⟨e :: front,f,back,congrArg (List.cons e) eq,outside,backKept⟩

theorem OrderedParityWalk.start_mem_of_internal [Fintype V] {G : Graph V E} {rank : E → ℕ}
    {A : Finset E} {u v : V} {p : List E} (walk : OrderedParityWalk G rank A u v p)
    {U : Finset V} (target : v ∈ U) (kept : p.toFinset ⊆ internalEdges G U) : u ∈ U := by
  cases walk with
  | stop => exact target
  | @step _ _ _ e tail _ _ eInc _ _ =>
    have h := (Finset.mem_filter.mp (kept (by simp : e ∈ (e :: tail).toFinset))).2
    exact eInc.elim (fun hs => hs ▸ h.1) (fun hd => hd ▸ h.2)

omit [Fintype E] in
/-- The first step and its suffix, with the original edge order. -/
theorem OrderedParityWalk.head_step {G : Graph V E} {rank : E → ℕ}
    {A : Finset E} {u v : V} {e : E} {back : List E} (walk : OrderedParityWalk G rank A u v (e :: back)) :
    u ≠ v ∧ e ∈ A ∧ parityWalkIncident G u e ∧
      (∀ f ∈ A, parityWalkIncident G u f → rank e ≤ rank f) ∧
      OrderedParityWalk G rank (A.erase e) (parityWalkNext G u e) v back := by
  cases walk with
  | step ne he inc first rest => exact ⟨ne,he,inc,first,rest⟩

/-- In a walk reaching the retained region, the last removed edge is
oriented from outside to inside. Every step afterwards uses the
retained internal edges. -/
theorem OrderedParityWalk.exists_last_boundary_crossing [Fintype V] {G : Graph V E} {rank : E → ℕ}
    (injective : Function.Injective rank) {A : Finset E} {u v : V} {p : List E}
    (walk : OrderedParityWalk G rank A u v p) (U : Finset V) (target : v ∈ U)
    (missing : ¬ p.toFinset ⊆ internalEdges G U) :
    ∃ front e back, p = front ++ e :: back ∧
      (let k := orderedParityEndpoint G u front
       let l := parityWalkNext G k e
       parityWalkIncident G k e ∧ k ∉ U ∧ l ∈ U ∧ back.toFinset ⊆ internalEdges G U) := by
  obtain ⟨front,e,back,eq,outside,kept⟩ := list_split_at_last_missing missing
  rw [eq] at walk
  have suffix := (walk.split_at injective).2
  let k := orderedParityEndpoint G u front
  let l := parityWalkNext G k e
  change OrderedParityWalk G rank (A \ orderedParityCancelled G rank u front) k v (e :: back) at suffix
  obtain ⟨_,_,touches,_,rest⟩ := suffix.head_step
  have lU : l ∈ U := rest.start_mem_of_internal target kept
  have kOut : k ∉ U := by
    intro kU
    apply outside
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    change G.src e ∈ U ∧ G.dst e ∈ U
    by_cases source : G.src e = k
    · exact ⟨source.symm ▸ kU,by simpa only [l,parityWalkNext,source,ite_true] using lU⟩
    · have destination := touches.resolve_left source
      exact ⟨by simpa only [l,parityWalkNext,source,ite_false] using lU,destination.symm ▸ kU⟩
  exact ⟨front,e,back,eq,touches,kOut,lU,kept⟩

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.NativeMagneticParityWalkSplit

-- P1 SOURCE PaperA.NativeMagneticSlopeBondFeedback block
/-
module

public import PaperA.NativeMagneticSlopeFeedback

/-! Normalize the switched boundary term with the physical exterior
magnetization rather than the extended nonnegative current weight. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators ENNReal NNReal
open PaperA.FK PaperA.Ising PaperA.Ising.FreeLatticeBox PaperA.Relay.Current

variable {V E : Type*} [Fintype V] [Fintype E]

theorem rootedPairMass_eq_zero_of_missing_endpoint (G : Graph V E)
    (K : E → ℝ≥0) (o u : V) (S : Finset V) (missing : ¬ (o ∈ S ∧ u ∈ S)) :
    rootedPairMass G K o u S = 0 := by
  have zeroMass : totalCurrentEventMass G Finset.univ Finset.univ K (twoSource o u) 0 (fun _ => False) = 0 := by
    simp [totalCurrentEventMass]
  apply le_antisymm _ bot_le
  change _ ≤ (0 : ℝ≥0∞)
  rw [← zeroMass]
  apply totalEventMass_le_of_pair_imp
  intro p h
  apply missing
  change totalCurrentRootCluster G (pairTotal p) o = S at h
  have swap : pairTotal (p.2,p.1) = pairTotal p := funext fun _ => Nat.add_comm _ _
  have connected := currentPair_blue_sources_connected G Finset.univ 0 o u (p.2,p.1)
  rw [swap] at connected
  rw [← h,mem_totalCurrentRootCluster,mem_totalCurrentRootCluster]
  exact ⟨.refl,connected⟩

/-- The boundary term measured using the genuine exterior Gibbs mean,
with no eligibility conditions on the source pair in the sum. -/
theorem magneticRootCluster_exteriorBondFeedback_le_covariance (G : Graph V E)
    (K : E → ℝ≥0) (b : V → ℝ≥0) (o u v w : V) (e : E)
    (orientation : magneticBondSources G e = twoSource (some v) (some w)) :
    let H := fieldGhostGraph G
    let J := Sum.elim K b
    (∑ S : Finset (Option V), if some v ∈ S ∧ some w ∉ S ∧ none ∉ S then
      (rootedPairMass H J (some o) (some u) S).toReal *
        magneticClusterExteriorMagnetization G K b S w else 0) /
      ((currentPartition H Finset.univ J 0).toReal)^2 ≤
      isingCorrelation G (fun d => K d) u v *
        fieldIsingCovariance G (fun d => K d) (fun y => b y) (bondSpin G e) (siteSpin o) := by
  intro H J
  let Z := ((currentPartition H Finset.univ J 0).toReal)^2
  let W := rootedPairMass H J (some o) (some u)
  let _ : DecidableEq (Option V) := Classical.decEq _
  let A (S : Finset (Option V)) := some v ∈ S ∧ some w ∉ S ∧ none ∉ S
  let P (S : Finset (Option V)) := some o ∈ S ∧ some u ∈ S ∧ A S
  let X (S : Finset (Option V)) := exteriorCurrentCorrelation H J S (some w) none
  let term (S : Finset (Option V)) := if P S then W S * X S else 0
  have bound := magneticRootCluster_bondFeedback_le_covariance G K b o u v w e orientation
  dsimp only at bound
  have regrouped : (∑ S, term S) = ∑ S : Finset (Option V),
      if some o ∈ S ∧ some u ∈ S ∧ some v ∈ S ∧ some w ∉ S ∧ none ∉ S then
        W S * X S else 0 := by
    apply Finset.sum_congr rfl
    intro S _
    by_cases h : P S
    · rw [show term S = _ from ite_eq_left h,ite_eq_left h]
    · rw [show term S = _ from ite_eq_right h,ite_eq_right h]
  rw [← regrouped] at bound
  convert bound using 1
  congr 1
  have finite (S : Finset (Option V)) : term S ≠ ⊤ := by
    by_cases h : P S
    · rw [show term S = _ from ite_eq_left h]
      exact ENNReal.mul_ne_top (eventMass_ne_top_on_full_graph H J _ _ _) ENNReal.ofReal_ne_top
    · simp [term,h]
  rw [ENNReal.toReal_sum (fun S _ => finite S)]
  apply Finset.sum_congr rfl
  intro S _
  by_cases cross : A S
  · rw [ite_eq_left cross]
    by_cases endpoints : some o ∈ S ∧ some u ∈ S
    · have hp : P S := ⟨endpoints.1,endpoints.2,cross⟩
      rw [show term S = _ from ite_eq_left hp,ENNReal.toReal_mul]
      unfold X exteriorCurrentCorrelation
      have corr := sourceCorrelationOn_nonneg H (fun e => Real.tanh (J e))
        (fun d => (maskedTanh_nonneg Finset.univ J d).trans_eq (ite_eq_left (Finset.mem_univ d)))
        (internalEdges H (Finset.univ \ S)) (some w) none
      rw [ENNReal.toReal_ofReal corr,magneticClusterExteriorMagnetization,ite_eq_right cross.2.1]
      congr 2
      congr 2
      exact congrArg (fun d : DecidableEq (Option V) => @Finset.instSDiff (Option V) d) (Subsingleton.elim _ _)
    · have hp : ¬ P S := fun h => endpoints ⟨h.1,h.2.1⟩
      have zero := rootedPairMass_eq_zero_of_missing_endpoint H J (some o) (some u) S endpoints
      simp [term,hp,zero,W]
  · rw [ite_eq_right cross]
    simp [term,P,cross]

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.NativeMagneticSlopeBondFeedback

-- P1 SOURCE PaperA.NativeMagneticSlopeFeedback block
/-
module

public import PaperA.NativeCurrentSusceptibilityFeedback
public import PaperA.NativeMagneticInteriorResponse
public import PaperA.NativeMagneticMultiSourceResponse
public import PaperA.NativeMagneticExteriorResponseBound

/-! At positive field, reconditioning on the ghost component removes the
physical field from its exterior. This keeps the original zero-field
correlation in the first-exit current bound. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators ENNReal NNReal
open PaperA.FK PaperA.Ising PaperA.Ising.FreeLatticeBox PaperA.Relay.Current

variable {V E : Type*} [Fintype V] [Fintype E]

/-- The rooted mass with a bond crossing the marked component and an
exterior magnetization is bounded by the switched mass and a zero-field pair. -/
theorem magneticRootCluster_feedback_le_disconnected (G : Graph V E)
    (K : E → ℝ≥0) (b : V → ℝ≥0) (o u k l : V) :
    let _ : DecidableEq (Option V) := Classical.decEq _
    let H := fieldGhostGraph G
    let J := Sum.elim K b
    (∑ S : Finset (Option V),
      if some o ∈ S ∧ some u ∈ S ∧ some k ∈ S ∧ some l ∉ S ∧ none ∉ S then
        rootedPairMass H J (some o) (some u) S *
          exteriorCurrentCorrelation H J S (some l) none
      else 0) ≤
      ENNReal.ofReal (isingCorrelation G (fun e => K e) u k) *
        totalCurrentEventMass H Finset.univ Finset.univ J (twoSource (some o) (some k))
          (twoSource (some l) none) (fun q => some o ∉ totalCurrentRootCluster H q none) := by
  intro _ H J
  have result := currentRootCluster_feedback_le_disconnected_of_exterior_bound H J
    (some o) (some u) (some k) (some l) none
    (ENNReal.ofReal (isingCorrelation G (fun e => K e) u k)) ?_
  · simpa only [rootedPairMass,exteriorCurrentCorrelation] using result
  · intro T hg hu hk
    have compare := exteriorPairObservable_ghost_le_zeroField G K b T hg u k
    rw [exteriorPairObservable,ite_eq_left ⟨hu,hk⟩] at compare
    exact compare

/-- For a physical boundary bond, the separated switched sector is
contained in the covariance of that bond with the physical root spin. -/
theorem magneticRootCluster_bondFeedback_le_covariance (G : Graph V E)
    (K : E → ℝ≥0) (b : V → ℝ≥0) (o u v w : V) (e : E)
    (orientation : magneticBondSources G e = twoSource (some v) (some w)) :
    let _ : DecidableEq (Option V) := Classical.decEq _
    let H := fieldGhostGraph G
    let J := Sum.elim K b
    (∑ S : Finset (Option V),
      if some o ∈ S ∧ some u ∈ S ∧ some v ∈ S ∧ some w ∉ S ∧ none ∉ S then
        rootedPairMass H J (some o) (some u) S *
          exteriorCurrentCorrelation H J S (some w) none
      else 0).toReal / ((currentPartition H Finset.univ J 0).toReal)^2 ≤
      isingCorrelation G (fun d => K d) u v *
        fieldIsingCovariance G (fun d => K d) (fun v => b v) (bondSpin G e) (siteSpin o) := by
  intro _ H J
  let k := some v
  let l := some w
  let r := some o
  let P (q : E ⊕ V → ℕ) := ¬ Reach H (commonPositive q Finset.univ Finset.univ) r none
  let M := totalCurrentEventMass H Finset.univ Finset.univ J (twoSource k l + twoSource r none) 0 P
  have disconnected : (fun q => r ∉ totalCurrentRootCluster H q none) = P := by
    funext q
    apply propext
    simp only [P,mem_totalCurrentRootCluster,← componentOf_eq_iff_reach]
    exact ⟨Ne.symm,Ne.symm⟩
  have sector : totalCurrentEventMass H Finset.univ Finset.univ J
      (twoSource r k) (twoSource l none) P ≤ M := by
    rw [totalCurrentEventMass_swap H J,show twoSource r k = twoSource k r from add_comm _ _]
    have split := fourSource_disconnectedMass_eq_crossPairMasses H J k l r none
    change M = _ at split
    rw [split]
    exact self_le_add_right _ _
  have bound := magneticRootCluster_feedback_le_disconnected G K b o u v w
  dsimp only at bound
  change _ ≤ ENNReal.ofReal (isingCorrelation G (fun d => K d) u v) *
    totalCurrentEventMass H Finset.univ Finset.univ J (twoSource r k) (twoSource l none)
      (fun q => r ∉ totalCurrentRootCluster H q none) at bound
  rw [disconnected] at bound
  have bound' := bound.trans (mul_le_mul' le_rfl sector)
  have finite : ENNReal.ofReal (isingCorrelation G (fun d => K d) u v) * M ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (eventMass_ne_top_on_full_graph H J _ _ _)
  have realBound := (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top finite bound') finite).mpr bound'
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (zeroFieldCorrelation_nonneg G K u v)] at realBound
  rw [fieldIsingCovariance_character_site_eq_ghostDisconnectedMass G K b (bondSpin G e)
    (magneticBondSources G e) o (liftGhostObservable_bond_eq_character G e),orientation]
  let Z := ((currentPartition H Finset.univ J 0).toReal)^2
  change _ / Z ≤ isingCorrelation G (fun d => K d) u v * (M.toReal / Z)
  exact (div_le_div_of_nonneg_right realBound (sq_nonneg _)).trans_eq (by ring)

/-- Reweighting a ghost-disconnected root cluster by a hit at k costs
one zero-field pair and leaves the magnetic covariance at the hit site. -/
theorem magneticRootCluster_hit_le_covariance (G : Graph V E)
    (K : E → ℝ≥0) (b : V → ℝ≥0) (o u k : V) :
    let H := fieldGhostGraph G
    let J := Sum.elim K b
    (totalCurrentEventMass H Finset.univ Finset.univ J (twoSource (some o) (some u)) 0
      (fun q => let S := totalCurrentRootCluster H q (some o); none ∉ S ∧ some k ∈ S)).toReal /
        ((currentPartition H Finset.univ J 0).toReal)^2 ≤
      isingCorrelation G (fun e => K e) u k *
        fieldIsingCovariance G (fun e => K e) (fun v => b v) (siteSpin k) (siteSpin o) := by
  intro H J
  let r := some o
  let a := twoSource r (some k)
  let c := twoSource (some u) (some k)
  let P (q : E ⊕ V → ℕ) :=
    none ∉ totalCurrentRootCluster H q r ∧ some k ∈ totalCurrentRootCluster H q r
  let Q (S : Finset (Option V)) := r ∉ S
  let cap := ENNReal.ofReal (isingCorrelation G (fun e => K e) u k)
  let _ : DecidableEq (Option V) := Classical.decEq _
  have pair : a + c = twoSource r (some u) := by
    unfold a c twoSource
    calc
      _ = (Pi.single r 1 + Pi.single (some u) 1) +
          (Pi.single (some k) 1 + Pi.single (some k) 1) := by abel
      _ = _ := by rw [ZModModule.add_self,add_zero]
  have switched := totalCurrentEventMass_switch H Finset.univ Finset.univ J (a+c) 0 P r (some k)
    (fun q h => (mem_totalCurrentRootCluster H q r (some k)).mp h.2)
  change _ = totalCurrentEventMass H Finset.univ Finset.univ J ((a+c)+a) (0+a) P at switched
  have cancel : (a + c) + a = c := by
    rw [add_right_comm a c a,ZModModule.add_self,zero_add]
  rw [cancel,zero_add,totalCurrentEventMass_swap H J c a] at switched
  have transfer : totalCurrentEventMass H Finset.univ Finset.univ J a c P ≤
      totalCurrentEventMass H Finset.univ Finset.univ J a c
        (fun q => let S := totalCurrentRootCluster H q none; Q S ∧ some u ∉ S ∧ some k ∉ S) := by
    apply totalEventMass_le_of_pair_imp
    intro p hp
    have linked := currentPair_blue_sources_connected H Finset.univ a (some u) (some k) p
    have avoids := hp.1
    have joined := hp.2
    simp only [Q,mem_totalCurrentRootCluster,← componentOf_eq_iff_reach] at avoids joined linked ⊢
    exact ⟨Ne.symm avoids,fun hu => avoids (joined.trans (hu.trans linked).symm),
      fun hk => avoids (joined.trans hk.symm)⟩
  have bounded := transfer.trans (totalCurrentEventMass_pair_exterior_le H J a none (some u) (some k)
    Q cap (fun S h => exteriorPairObservable_ghost_le_zeroField G K b S h u k))
  rw [← switched,pair] at bounded
  have event : (fun q => Q (totalCurrentRootCluster H q none)) =
      (fun q => ¬ Reach H (commonPositive q Finset.univ Finset.univ) r none) := by
    funext q
    apply propext
    simp only [Q,mem_totalCurrentRootCluster,← componentOf_eq_iff_reach]
    exact ⟨Ne.symm,Ne.symm⟩
  rw [event] at bounded
  have finite : totalCurrentEventMass H Finset.univ Finset.univ J a 0
      (fun q => ¬ Reach H (commonPositive q Finset.univ Finset.univ) r none) * cap ≠ ⊤ :=
    ENNReal.mul_ne_top (eventMass_ne_top_on_full_graph H J _ _ _) ENNReal.ofReal_ne_top
  have realBound := (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top finite bounded) finite).mpr bounded
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (zeroFieldCorrelation_nonneg G K u k)] at realBound
  rw [fieldIsingCovariance_site_eq_ghostDisconnectedMass]
  let Z := ((currentPartition H Finset.univ J 0).toReal)^2
  change _ / Z ≤ isingCorrelation G (fun e => K e) u k * (_ / Z)
  rw [show twoSource (some k) (some o) = a from add_comm _ _]
  exact (div_le_div_of_nonneg_right realBound (sq_nonneg _)).trans_eq (by ring)

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.NativeMagneticSlopeFeedback

-- P1 SOURCE PaperA.NativeMagneticSlopeIdentity block
/-
module

public import PaperA.NativeMagneticGhostClusterResponse

/-! The exact contribution of both orientations of a physical bond to
the uniform-coupling slope of the positive-field magnetization. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators NNReal
open PaperA.FK PaperA.Ising PaperA.Ising.FreeLatticeBox

variable {V E : Type*} [Fintype V] [Fintype E]

theorem fieldIsingCovariance_bond_site_eq_magneticLoss_sub (G : Graph V E)
    (K : E → ℝ≥0) (b : V → ℝ≥0) (o : V) (e : E) :
    let C a := fieldIsingCovariance G (fun d => K d) (fun v => b v) (siteSpin a) (siteSpin o)
    let m a := fieldIsingAverage G (fun d => K d) (fun v => b v) (siteSpin a)
    let u := G.src e
    let v := G.dst e
    fieldIsingCovariance G (fun d => K d) (fun v => b v) (bondSpin G e) (siteSpin o) =
      (C u * m v - magneticClusterMagnetizationLoss G K b o u v) +
        (C v * m u - magneticClusterMagnetizationLoss G K b o v u) := by
  intro C m u v
  have bond : bondSpin G e = fun σ => siteSpin u σ * siteSpin v σ := by
    funext σ
    exact spinSign_add _ _
  have response := neg_fieldTripleResponse_eq_two_magneticClusterLoss G K b u v o
  have symmLoss : magneticClusterMagnetizationLoss G K b u o v =
      magneticClusterMagnetizationLoss G K b o v u := by
    have other := neg_fieldTripleResponse_eq_two_magneticClusterLoss G K b o u v
    have cycle : fieldTripleResponse G (fun d => K d) (fun w => b w) u v o =
        fieldTripleResponse G (fun d => K d) (fun w => b w) o u v := by
      rw [fieldTripleResponse_eq_centered,fieldTripleResponse_eq_centered]
      congr 1
      funext σ
      ring
    rw [← cycle] at other
    linarith only [response,other]
  have rootLoss : magneticClusterMagnetizationLoss G K b u o v =
      magneticClusterMagnetizationLoss G K b o u v := by
    have other := neg_fieldTripleResponse_eq_two_magneticClusterLoss G K b o v u
    have cycle : fieldTripleResponse G (fun d => K d) (fun w => b w) u v o =
        fieldTripleResponse G (fun d => K d) (fun w => b w) o v u := by
      rw [fieldTripleResponse_eq_centered,fieldTripleResponse_eq_centered]
      congr 1
      funext σ
      ring
    rw [← cycle] at other
    linarith only [response,other]
  rw [bond]
  change -(_ - C u * m v - m u * C v) = _ at response
  linarith only [response,rootLoss,symmLoss]

theorem deriv_uniformCouplingMagnetization_eq_sum_siteBondCovariance (G : Graph V E)
    (o : V) (K t : ℝ) :
    deriv (fun c : ℝ => uniformFieldMagnetization G (fun _ => c) o t) K =
      ∑ e, fieldIsingCovariance G (fun _ => K) (fun _ => t) (bondSpin G e) (siteSpin o) := by
  have resp := hasDerivAt_fieldIsingAverage_affine G (fun _ => 0) (fun _ => 1)
    (fun _ => t) (fun _ => 0) (siteSpin o) K
  have couplings (s : ℝ) : isingAffineCouplings (fun (_ : E) => 0) (fun _ => 1) s = fun _ => s := by
    funext e
    simp [isingAffineCouplings]
  dsimp only at resp
  simp only [couplings,mul_zero,add_zero,zero_mul,Finset.sum_const_zero,one_mul,
    ← uniformFieldMagnetization_eq_average] at resp
  rw [resp.deriv]
  apply Finset.sum_congr rfl
  intro e _
  unfold fieldIsingCovariance
  rw [show (fun σ => siteSpin o σ * bondSpin G e σ) = (fun σ => bondSpin G e σ * siteSpin o σ)
    from funext (fun _ => mul_comm _ _),mul_comm]

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.NativeMagneticSlopeIdentity

-- P1 SOURCE PaperA.NativeMagneticSlopeLossBound block
/-
module

public import PaperA.NativeMagneticExteriorResponseBound
public import PaperA.NativeMagneticExteriorGibbs
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import PaperA.NativeMagneticSlopeFeedback
public import PaperA.NativeMagneticSlopeBondFeedback
public import PaperA.NativeMagneticSlopeIdentity

section NativeMagneticFieldDeletion

/-! Control the magnetization loss from lowering nonnegative fields while
keeping all physical couplings fixed. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators NNReal
open PaperA.FK PaperA.Ising PaperA.Ising.FreeLatticeBox

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Integrating the site response along a nonnegative field segment
costs at most the field decrement times the zero-field two-point function. -/
theorem fieldIsingAverage_site_sub_le_fieldDecrement (G : Graph V E)
    (K : E → ℝ≥0) (b c : V → ℝ≥0) (hc : ∀ v, c v ≤ b v) (x : V) :
    fieldIsingAverage G (fun e => K e) (fun v => b v) (siteSpin x) -
        fieldIsingAverage G (fun e => K e) (fun v => c v) (siteSpin x) ≤
      ∑ v, ((b v : ℝ) - c v) * isingCorrelation G (fun e => K e) x v := by
  let Δ (v : V) : ℝ := (b v : ℝ) - c v
  let B (s : ℝ) (v : V) : ℝ := (c v : ℝ) + s * Δ v
  let f (s : ℝ) := fieldIsingAverage G (fun e => K e) (B s) (siteSpin x)
  let f' (s : ℝ) := ∑ v, Δ v * fieldIsingCovariance G (fun e => K e) (B s)
    (siteSpin x) (siteSpin v)
  have hCouplings (s : ℝ) :
      isingAffineCouplings (fun e => (K e : ℝ)) (fun _ => 0) s = (fun e => (K e : ℝ)) := by
    funext e
    simp [isingAffineCouplings]
  have hDeriv (s : ℝ) : HasDerivAt f (f' s) s := by
    simpa only [f,f',B,hCouplings,zero_mul,Finset.sum_const_zero,zero_add] using
      hasDerivAt_fieldIsingAverage_affine G (fun e => (K e : ℝ)) (fun _ => 0)
        (fun v => (c v : ℝ)) Δ (siteSpin x) s
  obtain ⟨s,hs,eq⟩ := exists_hasDerivAt_eq_slope f f' (show (0 : ℝ) < 1 by norm_num)
    (fun s _ => (hDeriv s).continuousAt.continuousWithinAt) (fun s _ => hDeriv s)
  have hΔ (v : V) : 0 ≤ Δ v := sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hc v))
  let bs (v : V) : ℝ≥0 := ⟨B s v,add_nonneg (c v).property (mul_nonneg hs.1.le (hΔ v))⟩
  have h₀ : B 0 = (fun v => (c v : ℝ)) := by ext v; simp [B]
  have h₁ : B 1 = (fun v => (b v : ℝ)) := by ext v; simp [B,Δ]
  have slope : f' s =
      fieldIsingAverage G (fun e => K e) (fun v => b v) (siteSpin x) -
        fieldIsingAverage G (fun e => K e) (fun v => c v) (siteSpin x) := by
    simpa only [f,h₀,h₁,sub_zero,div_one] using eq
  rw [← slope]
  apply Finset.sum_le_sum
  intro v _
  exact mul_le_mul_of_nonneg_left (fieldIsingCovariance_site_le_zeroField G K bs x v) (hΔ v)

/-- Delete the fields carried by the selected physical vertices. -/
theorem fieldIsingAverage_site_sub_le_clusterFieldDeletion (G : Graph V E)
    (K : E → ℝ≥0) (b : V → ℝ≥0) (S : Finset (Option V)) (x : V) :
    fieldIsingAverage G (fun e => K e) (fun v => b v) (siteSpin x) -
        fieldIsingAverage G (fun e => K e) (fun v => magneticExteriorFields b S v) (siteSpin x) ≤
      ∑ v, if some v ∈ S then (b v : ℝ) * isingCorrelation G (fun e => K e) x v else 0 := by
  refine (fieldIsingAverage_site_sub_le_fieldDecrement G K b (magneticExteriorFields b S)
    (magneticExteriorFields_le b S) x).trans_eq ?_
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : some v ∈ S <;> simp [magneticExteriorFields,hv]

end
end PaperA.Ising.StaticWinding

end
end NativeMagneticFieldDeletion

section NativeMagneticSlopeFieldFeedback

/-! Sum the loss from deleting the fields on the physical vertices of the
rooted current component, with the original normalized current weights. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators ENNReal NNReal
open PaperA.FK PaperA.Ising PaperA.Ising.FreeLatticeBox PaperA.Relay.Current

variable {V E : Type*} [Fintype V] [Fintype E]

/-- The cluster-weighted loss due to site fields is controlled by one
magnetic covariance and two physical zero-field correlations. -/
theorem magneticRootCluster_fieldDeletion_le_correlation_products (G : Graph V E)
    (K : E → ℝ≥0) (b : V → ℝ≥0) (o u x : V) :
    let H := fieldGhostGraph G
    let J := Sum.elim K b
    (∑ S : Finset (Option V), if none ∉ S then (rootedPairMass H J (some o) (some u) S).toReal *
      (fieldIsingAverage G (fun e => K e) (fun v => b v) (siteSpin x) -
        fieldIsingAverage G (fun e => K e) (fun v => magneticExteriorFields b S v) (siteSpin x))
      else 0) / ((currentPartition H Finset.univ J 0).toReal)^2 ≤
      ∑ k, (b k : ℝ) * isingCorrelation G (fun e => K e) x k *
        (isingCorrelation G (fun e => K e) u k *
          fieldIsingCovariance G (fun e => K e) (fun v => b v) (siteSpin k) (siteSpin o)) := by
  intro H J
  let Z := ((currentPartition H Finset.univ J 0).toReal)^2
  let W := rootedPairMass H J (some o) (some u)
  let hit (k : V) (S : Finset (Option V)) := none ∉ S ∧ some k ∈ S
  let coeff (k : V) := (b k : ℝ) * isingCorrelation G (fun e => K e) x k
  let mass (k : V) := totalCurrentEventMass H Finset.univ Finset.univ J
    (twoSource (some o) (some u)) 0 (fun q => hit k (totalCurrentRootCluster H q (some o)))
  have hitMass (k : V) : (∑ S, if hit k S then (W S).toReal else 0) = (mass k).toReal := by
    have split := totalCurrentEventMass_sum_over_clusters H J (twoSource (some o) (some u)) 0 (some o) (hit k)
    change mass k = ∑ S, @ite ℝ≥0∞ (hit k S) (Classical.propDecidable _) (W S) 0 at split
    rw [split,ENNReal.toReal_sum]
    · apply Finset.sum_congr rfl
      intro S _
      by_cases h : hit k S <;> simp [h]
    · intro S _
      by_cases h : hit k S
      · rw [ite_eq_left h]
        exact eventMass_ne_top_on_full_graph H J _ _ _
      · simp [h]
  calc
    _ ≤ (∑ S : Finset (Option V), if none ∉ S then (W S).toReal *
        (∑ k, if some k ∈ S then coeff k else 0) else 0) / Z := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      apply Finset.sum_le_sum
      intro S _
      by_cases h : none ∉ S
      · rw [ite_eq_left h,ite_eq_left h]
        exact mul_le_mul_of_nonneg_left (fieldIsingAverage_site_sub_le_clusterFieldDeletion G K b S x)
          ENNReal.toReal_nonneg
      · rw [ite_eq_right h,ite_eq_right h]
    _ = (∑ k, coeff k * (mass k).toReal) / Z := by
      congr 1
      calc
        _ = ∑ S : Finset (Option V), ∑ k, if hit k S then coeff k * (W S).toReal else 0 := by
          apply Finset.sum_congr rfl
          intro S _
          by_cases h : none ∉ S
          · rw [ite_eq_left h,Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k _
            by_cases hk : some k ∈ S <;> simp [h,hk,hit,mul_comm]
          · simp [h,hit]
        _ = _ := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro k _
          rw [← hitMass k,Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro S _
          by_cases h : hit k S <;> simp [h]
    _ ≤ _ := by
      rw [Finset.sum_div]
      apply Finset.sum_le_sum
      intro k _
      rw [mul_div_assoc]
      apply mul_le_mul_of_nonneg_left (magneticRootCluster_hit_le_covariance G K b o u k)
      exact mul_nonneg (b k).property (zeroFieldCorrelation_nonneg G K x k)

end
end PaperA.Ising.StaticWinding

end
end NativeMagneticSlopeFieldFeedback

section NativeMagneticSlopeLossBound

/-! Combine the site-field and bond-boundary feedback in the normalized
rooted current law. The local bond-deletion inequality is an explicit input. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators ENNReal NNReal
open PaperA.FK PaperA.Ising PaperA.Ising.FreeLatticeBox PaperA.Relay.Current

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Local loss from deleting the physical bonds incident on the selected
vertices, once their positive fields have already been removed. -/
def MagneticExteriorBondDeletionBound (G : Graph V E) (K : E → ℝ≥0) (b : V → ℝ≥0) : Prop :=
  ∀ (S : Finset (Option V)), none ∉ S → ∀ x : V,
    let m := fieldIsingAverage G (fun e => K e) (fun v => magneticExteriorFields b S v)
    let g := isingCorrelation G (fun e => K e)
    let exterior := magneticClusterExteriorMagnetization G K b S
    let boundary (u v : V) := if some u ∈ S ∧ some v ∉ S then g x u * exterior v else 0
    m (siteSpin x) - exterior x ≤
      ∑ e, (K e : ℝ) * (boundary (G.src e) (G.dst e) + boundary (G.dst e) (G.src e))

set_option maxHeartbeats 600000 in
/-- The two cluster-weighted losses are bounded using the same full
couplings and magnetic covariances as the original response. -/
theorem magneticClusterMagnetizationLoss_le_slopeFeedback (G : Graph V E)
    (K : E → ℝ≥0) (b : V → ℝ≥0) (boundaryBound : MagneticExteriorBondDeletionBound G K b) (o u x : V) :
    let g := isingCorrelation G (fun d => K d)
    let cov (k : V) := fieldIsingCovariance G (fun d => K d) (fun v => b v) (siteSpin k) (siteSpin o)
    let covB (e : E) := fieldIsingCovariance G (fun d => K d) (fun v => b v) (bondSpin G e) (siteSpin o)
    magneticClusterMagnetizationLoss G K b o u x ≤
      (∑ k, (b k : ℝ) * g x k * (g u k * cov k)) +
        (∑ e, (K e : ℝ) * (g x (G.src e) * g u (G.src e) + g x (G.dst e) * g u (G.dst e)) * covB e) := by
  intro g cov covB
  let H := fieldGhostGraph G
  let J := Sum.elim K b
  let Z := ((currentPartition H Finset.univ J 0).toReal)^2
  let W := rootedPairMass H J (some o) (some u)
  let m := fieldIsingAverage G (fun e => K e) (fun v => b v) (siteSpin x)
  let cut (S : Finset (Option V)) :=
    fieldIsingAverage G (fun e => K e) (fun v => magneticExteriorFields b S v) (siteSpin x)
  let ext := magneticClusterExteriorMagnetization G K b
  let B (S : Finset (Option V)) (v w : V) :=
    if some v ∈ S ∧ some w ∉ S then ext S w else 0
  let F (S : Finset (Option V)) := if none ∉ S then (W S).toReal * (m - cut S) else 0
  let A (S : Finset (Option V)) (v w : V) := if none ∉ S then (W S).toReal * B S v w else 0
  let Y (S : Finset (Option V)) := ∑ e, (K e : ℝ) *
    (g x (G.src e) * A S (G.src e) (G.dst e) + g x (G.dst e) * A S (G.dst e) (G.src e))
  have localBound (S : Finset (Option V)) :
      (if some o ∈ S ∧ none ∉ S then (W S).toReal * (m - ext S x) else 0) ≤ F S + Y S := by
    by_cases ghost : none ∉ S
    · have h := boundaryBound S ghost x
      have h' : cut S - ext S x ≤ ∑ e, (K e : ℝ) *
          (g x (G.src e) * B S (G.src e) (G.dst e) + g x (G.dst e) * B S (G.dst e) (G.src e)) := by
        refine h.trans_eq (Finset.sum_congr rfl fun e _ => ?_)
        by_cases front : some (G.src e) ∈ S ∧ some (G.dst e) ∉ S <;>
          by_cases back : some (G.dst e) ∈ S ∧ some (G.src e) ∉ S <;>
          simp [front,back,B,g,ext]
      have weighted := mul_le_mul_of_nonneg_left h' (ENNReal.toReal_nonneg (a := W S))
      have hA (v w : V) : A S v w = (W S).toReal * B S v w := ite_eq_left ghost
      have arrange :
          (W S).toReal * (∑ e, (K e : ℝ) *
            (g x (G.src e) * B S (G.src e) (G.dst e) + g x (G.dst e) * B S (G.dst e) (G.src e))) = Y S := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e _
        change (W S).toReal * _ = (K e : ℝ) *
          (g x (G.src e) * A S (G.src e) (G.dst e) + g x (G.dst e) * A S (G.dst e) (G.src e))
        rw [hA,hA]
        ring
      rw [arrange] at weighted
      by_cases ho : some o ∈ S
      · rw [ite_eq_left ⟨ho,ghost⟩]
        rw [show F S = _ from ite_eq_left ghost]
        rw [mul_sub] at weighted ⊢
        linarith only [weighted]
      · have zero : W S = 0 := rootedPairMass_eq_zero_of_missing_endpoint H J (some o) (some u) S
          (fun h => ho h.1)
        simp [ho,F,Y,A,zero]
    · have hA (v w : V) : A S v w = 0 := ite_eq_right ghost
      rw [ite_eq_right (fun h => ghost h.2),show F S = 0 from ite_eq_right ghost]
      simp [Y,hA]
  have boundaryCov (v w : V) (e : E) (ends : magneticBondSources G e = twoSource (some v) (some w)) :
      (∑ S, A S v w) / Z ≤ g u v * covB e := by
    refine le_trans (le_of_eq ?_) (magneticRootCluster_exteriorBondFeedback_le_covariance G K b o u v w e ends)
    congr 1
    apply Finset.sum_congr rfl
    intro S _
    by_cases ghost : none ∉ S <;> by_cases cross : some v ∈ S ∧ some w ∉ S <;> simp [ghost,cross,A,B,W,ext,H,J]
  have bonds : (∑ S, Y S) / Z ≤
      ∑ e, (K e : ℝ) * (g x (G.src e) * g u (G.src e) + g x (G.dst e) * g u (G.dst e)) * covB e := by
    unfold Y
    rw [Finset.sum_comm,Finset.sum_div]
    apply Finset.sum_le_sum
    intro e _
    let v := G.src e
    let w := G.dst e
    have p := boundaryCov v w e rfl
    have q := boundaryCov w v e (show twoSource (some v) (some w) = _ from add_comm _ _)
    rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,mul_div_assoc,add_div,
      mul_div_assoc,mul_div_assoc]
    have le := mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left p (zeroFieldCorrelation_nonneg G K x v))
      (mul_le_mul_of_nonneg_left q (zeroFieldCorrelation_nonneg G K x w))) (K e).property
    refine le.trans_eq ?_
    change (K e : ℝ) * (g x v * (g u v * covB e) + g x w * (g u w * covB e)) =
      (K e : ℝ) * (g x v * g u v + g x w * g u w) * covB e
    ring
  rw [magneticClusterMagnetizationLoss_eq_sum]
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum fun S _ => localBound S) (sq_nonneg _)).trans ?_
  rw [Finset.sum_add_distrib,add_div]
  exact add_le_add (magneticRootCluster_fieldDeletion_le_correlation_products G K b o u x) bonds

end
end PaperA.Ising.StaticWinding

end
end NativeMagneticSlopeLossBound
-/
-- P1 END PaperA.NativeMagneticSlopeLossBound

-- P1 SOURCE PaperA.NativeTorusMagneticSlopeSummation block
/-
module

public import PaperA.NativeTorusSusceptibilitySummation
public import PaperA.NativeMagneticSlopeIdentity
public import PaperA.IsingStaticFieldRelabel

/-! The two zero-field correlations in the magnetic slope remainder
sum to the seam-inclusive periodic bubble with the bond degree factor. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.GaussianReflection
noncomputable section
open scoped Classical BigOperators NNReal
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.StaticWinding
open PaperA.Ising.Torus PaperA.Relay.Current

variable {L : ℕ} [NeZero L]

theorem sum_torusBond_correlationProduct_le_bubble (hL : 5 ≤ L) (K : ℝ≥0) (k : Vertex L) :
    let g := isingCorrelation (graph L) (fun _ => (K : ℝ))
    (∑ e : Bond L, g ((graph L).src e) k * g ((graph L).dst e) k) ≤ 4 * torusBubble L (K : ℝ) := by
  intro g
  let f (v : Vertex L) := (g v k)^2
  have pairSum :
      (∑ e : Bond L, (f ((graph L).src e) + f ((graph L).dst e))) = 8 * torusBubble L (K : ℝ) := by
    rw [← sum_torus_orientedBond hL (fun u _ => f u),sum_torus_orientedBond_first hL f,nsmul_eq_mul]
    congr 1
    calc
      _ = ∑ v : Vertex L, (g k v)^2 := Finset.sum_congr rfl fun v _ => by
        unfold f g
        rw [isingCorrelation_swap _ v k]
      _ = _ := sum_torusCorrelation_row hL K k (fun a => a^2)
  calc
    _ ≤ ∑ e : Bond L, ((f ((graph L).src e) + f ((graph L).dst e))/2) := by
      apply Finset.sum_le_sum
      intro e _
      change _ ≤ ((g ((graph L).src e) k)^2 + (g ((graph L).dst e) k)^2)/2
      nlinarith only [sq_nonneg (g ((graph L).src e) k - g ((graph L).dst e) k)]
    _ = _ := by rw [← Finset.sum_div,pairSum]; ring

/-- Any nonnegative site weight can be pulled through the periodic
convolution bound, including the magnetic covariance left by switching. -/
theorem sum_torusBond_weighted_correlationProducts_le_bubble (hL : 5 ≤ L) (K : ℝ≥0)
    (F : Vertex L → ℝ) (nonneg : ∀ k, 0 ≤ F k) :
    let g := isingCorrelation (graph L) (fun _ => (K : ℝ))
    (∑ e : Bond L, ∑ k : Vertex L, g ((graph L).src e) k * g ((graph L).dst e) k * F k) ≤
      4 * torusBubble L (K : ℝ) * ∑ k, F k := by
  intro g
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (sum_torusBond_correlationProduct_le_bubble hL K k) (nonneg k)

set_option maxHeartbeats 600000 in
/-- On the seam-inclusive torus, the uniform-field mean is independent
of the physical root at every coupling and field. -/
theorem uniformFieldMagnetization_torus_eq (hL : 5 ≤ L) (K t : ℝ) (u v : Vertex L) :
    uniformFieldMagnetization (graph L) (fun _ => K) u t =
      uniformFieldMagnetization (graph L) (fun _ => K) v t := by
  let f := translationRelabel hL (u-v)
  have maps : f.vertex v = u := by
    change v + (u-v) = u
    abel
  let ψ := spinConfigurationRelabel f.vertex
  let W := fieldIsingWeight (graph L) (fun _ => K) (fun _ => t) 1
  have weight (s : Bits (Vertex L)) : W (ψ s) = W s :=
    fieldIsingWeight_relabel f _ _ _ _ (fun _ => rfl) (fun _ => rfl) 1 s
  rw [uniformFieldMagnetization_eq_average,uniformFieldMagnetization_eq_average]
  unfold fieldIsingAverage
  congr 1
  let _ : DecidableEq (Vertex L) := Classical.decEq _
  calc
    _ = ∑ σ, siteSpin u (ψ σ) * W (ψ σ) :=
      (Equiv.sum_comp ψ (fun σ => siteSpin u σ * W σ)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      change siteSpin u (ψ s) * W (ψ s) = siteSpin v s * W s
      rw [weight,← maps]
      change spinSign (ψ s (f.vertex v)) * W s = spinSign (s v) * W s
      rw [spinConfigurationRelabel_apply f.vertex s v]

/-- Sum the exact two oriented contributions of each physical bond. -/
theorem deriv_torusMagnetization_eq_sub_boundaryLoss (hL : 5 ≤ L) (K t : ℝ≥0) (o : Vertex L) :
    let M := uniformFieldMagnetization (graph L) (fun _ => (K : ℝ)) o (t : ℝ)
    let C a := fieldIsingCovariance (graph L) (fun _ => (K : ℝ)) (fun _ => (t : ℝ))
      (siteSpin a) (siteSpin o)
    let A := magneticClusterMagnetizationLoss (graph L) (fun _ => K) (fun _ => t) o
    deriv (fun c : ℝ => uniformFieldMagnetization (graph L) (fun _ => c) o (t : ℝ)) (K : ℝ) =
      8 * M * (∑ a, C a) - ∑ e : Bond L, (A ((graph L).src e) ((graph L).dst e) +
        A ((graph L).dst e) ((graph L).src e)) := by
  intro M C A
  rw [deriv_uniformCouplingMagnetization_eq_sum_siteBondCovariance]
  have bond (e : Bond L) :
      fieldIsingCovariance (graph L) (fun _ => (K : ℝ)) (fun _ => (t : ℝ)) (bondSpin (graph L) e) (siteSpin o) =
        M * (C ((graph L).src e) + C ((graph L).dst e)) -
          (A ((graph L).src e) ((graph L).dst e) + A ((graph L).dst e) ((graph L).src e)) := by
    rw [fieldIsingCovariance_bond_site_eq_magneticLoss_sub]
    dsimp only
    simp only [← uniformFieldMagnetization_eq_average,uniformFieldMagnetization_torus_eq hL _ _ _ o]
    change (C _ * M - A _ _) + (C _ * M - A _ _) = _
    ring
  simp_rw [bond,Finset.sum_sub_distrib,← Finset.mul_sum]
  rw [← sum_torus_orientedBond hL (fun u _ => C u),sum_torus_orientedBond_first hL C,nsmul_eq_mul]
  ring

/-- Absorb the bond feedback after summation. The hypothesis gives the
two losses with the same slope and susceptibility as the original Gibbs law. -/
theorem deriv_torusMagnetization_ge_guarded_of_lossBound (hL : 5 ≤ L) (K t : ℝ≥0) (o : Vertex L)
    (lossBound :
      let D := deriv (fun c : ℝ => uniformFieldMagnetization (graph L) (fun _ => c) o (t : ℝ)) (K : ℝ)
      let χ := ∑ a : Vertex L, fieldIsingCovariance (graph L) (fun _ => (K : ℝ)) (fun _ => (t : ℝ))
        (siteSpin a) (siteSpin o)
      let B := torusBubble L (K : ℝ)
      let A := magneticClusterMagnetizationLoss (graph L) (fun _ => K) (fun _ => t) o
      (∑ e : Bond L, (A ((graph L).src e) ((graph L).dst e) +
        A ((graph L).dst e) ((graph L).src e))) ≤ 8 * (t : ℝ) * B * χ + 16 * (K : ℝ) * B * D) :
    let D := deriv (fun c : ℝ => uniformFieldMagnetization (graph L) (fun _ => c) o (t : ℝ)) (K : ℝ)
    let M := uniformFieldMagnetization (graph L) (fun _ => (K : ℝ)) o (t : ℝ)
    let χ := ∑ a : Vertex L, fieldIsingCovariance (graph L) (fun _ => (K : ℝ)) (fun _ => (t : ℝ))
      (siteSpin a) (siteSpin o)
    let B := torusBubble L (K : ℝ)
    2 * (t : ℝ) * B ≤ M → 4 * M * χ / (1 + 16 * (K : ℝ) * B) ≤ D := by
  intro D M χ B guard
  have B0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have χ0 : 0 ≤ χ := Finset.sum_nonneg fun a _ =>
    fieldIsingCovariance_site_nonneg (graph L) _ (fun _ => K.property) _ a o
  have denominator : 0 < 1 + 16 * (K : ℝ) * B :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (by positivity) B0)
  have eq := deriv_torusMagnetization_eq_sub_boundaryLoss hL K t o
  change D = 8 * M * χ - _ at eq
  apply (div_le_iff₀ denominator).mpr
  have guardχ := mul_le_mul_of_nonneg_right guard χ0
  dsimp only at lossBound
  nlinarith only [eq,lossBound,guardχ]

end
end PaperA.Ising.GaussianReflection
-/
-- P1 END PaperA.NativeTorusMagneticSlopeSummation

-- P1 SOURCE PaperA.NativeTorusSusceptibilityLosses block
/-
module

public import PaperA.NativeTorusSusceptibilitySummation

/-! Sum the finite two-current loss inequality over the marked site
and over both orientations of every physical torus bond. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.GaussianReflection

noncomputable section
open scoped Classical BigOperators NNReal
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus PaperA.Relay.Current

variable {L : ℕ} [NeZero L]

private theorem sum_torus_orientedBond_reverse {A : Type*} [AddCommMonoid A] (hL : 5 ≤ L)
    (F : Vertex L → Vertex L → A) :
    (∑ e ∈ currentFirstExitIndex (graph L) ∅, F e.2.2 e.2.1) =
      ∑ e ∈ currentFirstExitIndex (graph L) ∅, F e.2.1 e.2.2 := by
  rw [sum_torus_orientedBond hL (fun u v => F v u),sum_torus_orientedBond hL F]
  apply Finset.sum_congr rfl
  intro e _
  exact add_comm _ _

private theorem torusCorrelation_nonneg' (hL : 5 ≤ L) (K : ℝ≥0) (u v : Vertex L) :
    0 ≤ isingCorrelation (graph L) (fun _ => (K : ℝ)) u v := by
  rw [torusCorrelation_eq_displacement hL]
  exact torusSpatialCorrelation_nonneg K.property _

private theorem separatedCurrentProbability_nonneg (K : ℝ≥0) (o u x v : Vertex L) :
    0 ≤ separatedCurrentProbability (graph L) (fun _ => K) o u x v := by
  unfold separatedCurrentProbability
  positivity

theorem sum_torus_orientedCorrelation_product_le_bubble (hL : 5 ≤ L) (K : ℝ≥0) (x : Vertex L) :
    let g := isingCorrelation (graph L) (fun _ => (K : ℝ))
    (∑ e ∈ currentFirstExitIndex (graph L) ∅, g e.2.1 x * g e.2.2 x) ≤ 8*torusBubble L (K : ℝ) := by
  intro g
  have square : (∑ v : Vertex L, (g v x)^2) = torusBubble L (K : ℝ) := by
    change (∑ v : Vertex L, (isingCorrelation (graph L) (fun _ => (K : ℝ)) v x)^2) = _
    simp_rw [isingCorrelation_swap (fun _ => (K : ℝ)) _ x]
    exact sum_torusCorrelation_row hL K x (fun y => y^2)
  calc
    _ ≤ ∑ e ∈ currentFirstExitIndex (graph L) ∅, ((g e.2.1 x)^2+(g e.2.2 x)^2)/2 := by
      apply Finset.sum_le_sum
      intro e _
      nlinarith only [sq_nonneg (g e.2.1 x-g e.2.2 x)]
    _ = _ := by
      rw [← Finset.sum_div,Finset.sum_add_distrib,sum_torus_orientedBond_first hL (fun v => (g v x)^2),
        sum_torus_orientedBond_second hL (fun v => (g v x)^2),square]
      simp only [nsmul_eq_mul,Nat.cast_ofNat]
      ring

/-- The torus sum of the local loss inequality. A uniform strictly
positive gap from one on nearest-neighbour correlations controls
the first endpoint loss. The second endpoint contributes 8 B χ. -/
theorem torusSusceptibility_summed_current_bound (hL : 5 ≤ L) (K : ℝ≥0) (η : ℝ)
    (neighbor : ∀ e ∈ currentFirstExitIndex (graph L) ∅,
      isingCorrelation (graph L) (fun _ => (K : ℝ)) e.2.1 e.2.2 ≤ 1-η) :
    (8*η)*(torusSusceptibility L (K : ℝ))^2 ≤
      (1+8*(K : ℝ)*torusBubble L (K : ℝ))*deriv (torusSusceptibility L) (K : ℝ) +
        8*torusBubble L (K : ℝ)*torusSusceptibility L (K : ℝ) := by
  let g := isingCorrelation (graph L) (fun _ => (K : ℝ))
  let D := separatedCurrentProbability (graph L) (fun _ => K)
  let I := currentFirstExitIndex (graph L) ∅
  let χ := torusSusceptibility L (K : ℝ)
  let B := torusBubble L (K : ℝ)
  let R := deriv (torusSusceptibility L) (K : ℝ)
  have g0 (a b : Vertex L) : 0 ≤ g a b := torusCorrelation_nonneg' hL K a b
  have D0 (a b c d : Vertex L) : 0 ≤ D a b c d := separatedCurrentProbability_nonneg K a b c d
  have χ0 : 0 ≤ χ := zero_le_one.trans (one_le_torusSusceptibility K.property)
  have row (u : Vertex L) : (∑ v, g u v) = χ := sum_torusCorrelation_row hL K u id
  have left : (∑ x : Vertex L, ∑ e ∈ I, g 0 e.2.1*g e.2.2 x) = 8*χ^2 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum,row]
    rw [← Finset.sum_mul,sum_torus_orientedBond_first hL (fun v => g 0 v),row 0]
    simp only [nsmul_eq_mul,Nat.cast_ofNat]
    ring
  have positiveTerm : (∑ x : Vertex L, ∑ e ∈ I, D 0 e.2.1 x e.2.2) = R :=
    (deriv_torusSusceptibility_eq_oriented_separated hL K).symm
  have loss₁ : (∑ x : Vertex L, ∑ e ∈ I, g e.2.1 e.2.2*g 0 e.2.2*g e.2.2 x) ≤ (1-η)*(8*χ^2) := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum,row]
    calc
      _ ≤ ∑ e ∈ I, ((1-η)*g 0 e.2.2)*χ := by
        apply Finset.sum_le_sum
        intro e he
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (neighbor e he) (g0 0 e.2.2)) χ0
      _ = _ := by
        rw [← Finset.sum_mul,← Finset.mul_sum,sum_torus_orientedBond_second hL (fun v => g 0 v),row 0]
        simp only [nsmul_eq_mul,Nat.cast_ofNat]
        ring
  have loss₂ : (∑ x : Vertex L, ∑ e ∈ I, g e.2.1 x*g 0 x*g e.2.2 x) ≤ 8*B*χ := by
    calc
      _ = ∑ x : Vertex L, (∑ e ∈ I, g e.2.1 x*g e.2.2 x)*g 0 x := by
        simp only [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro e _
        ring
      _ ≤ ∑ x : Vertex L, (8*B)*g 0 x := by
        apply Finset.sum_le_sum
        intro x _
        exact mul_le_mul_of_nonneg_right (sum_torus_orientedCorrelation_product_le_bubble hL K x) (g0 0 x)
      _ = _ := by rw [← Finset.mul_sum,row 0]
  have feedback : (∑ x : Vertex L, ∑ e ∈ I, ∑ p ∈ I,
      ((K : ℝ)*g e.2.2 p.2.2*g e.2.1 p.2.2)*D 0 p.2.2 x p.2.1) ≤ 8*(K : ℝ)*B*R := by
    calc
      _ = ∑ x : Vertex L, ∑ p ∈ I,
          (∑ e ∈ I, g e.2.1 p.2.2*g e.2.2 p.2.2)*((K : ℝ)*D 0 p.2.2 x p.2.1) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro p _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro e _
        ring
      _ ≤ ∑ x : Vertex L, ∑ p ∈ I, (8*B)*((K : ℝ)*D 0 p.2.2 x p.2.1) := by
        apply Finset.sum_le_sum
        intro x _
        apply Finset.sum_le_sum
        intro p _
        exact mul_le_mul_of_nonneg_right (sum_torus_orientedCorrelation_product_le_bubble hL K p.2.2)
          (mul_nonneg K.property (D0 0 p.2.2 x p.2.1))
      _ = _ := by
        have each (x : Vertex L) : (∑ p ∈ I, D 0 p.2.2 x p.2.1) = ∑ p ∈ I, D 0 p.2.1 x p.2.2 :=
          sum_torus_orientedBond_reverse hL (fun u v => D 0 u x v)
        simp_rw [← mul_assoc,← Finset.mul_sum,each]
        rw [positiveTerm]
        ring
  have localBound : (∑ x : Vertex L, ∑ e ∈ I, g 0 e.2.1*g e.2.2 x) ≤
      ∑ x : Vertex L, ∑ e ∈ I,
        (D 0 e.2.1 x e.2.2 + g e.2.1 e.2.2*g 0 e.2.2*g e.2.2 x +
          g e.2.1 x*g 0 x*g e.2.2 x +
          ∑ p ∈ I, ((K : ℝ)*g e.2.2 p.2.2*g e.2.1 p.2.2)*D 0 p.2.2 x p.2.1) := by
    apply Finset.sum_le_sum
    intro x _
    apply Finset.sum_le_sum
    intro e _
    exact isingCorrelation_product_le_separated_add_losses (graph L) (fun _ => K) 0 e.2.1 e.2.2 x
  simp only [Finset.sum_add_distrib,left,positiveTerm] at localBound
  have total := localBound.trans (add_le_add (add_le_add (add_le_add le_rfl loss₁) loss₂) feedback)
  change (8*η)*χ^2 ≤ (1+8*(K : ℝ)*B)*R+8*B*χ
  linarith only [total]

end
end PaperA.Ising.GaussianReflection
-/
-- P1 END PaperA.NativeTorusSusceptibilityLosses

-- P1 SOURCE PaperA.NativeZeroFieldCurrentCovariance block
/-
module

public import PaperA.NativeFourDimensionalFoldedSourceInsertion
public import PaperA.RelayFourSourceTransport

/-! Exact switching in the finite zero-field measure, with an event that
depends on the total current. In particular, a four-source covariance
is the mass of pairs with the specified source vertices separated. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Relay.Current

noncomputable section
open scoped Classical ENNReal NNReal
open PaperA.FK PaperA.Ising PaperA.Relay.Exchange

variable {V E : Type*} [Fintype V] [Fintype E]

def totalCurrentEventMass (G : Graph V E) (H J : Finset E) (K : E → ℝ≥0)
    (a b : Bits V) (A : (E → ℕ) → Prop) : ℝ≥0∞ :=
  ∑' q, if A q then totalMass G H J (fun e => ↑(K e)) a b q else 0

theorem totalCurrentEventMass_add_complement (G : Graph V E) (H J : Finset E) (K : E → ℝ≥0)
    (a b : Bits V) (A B : (E → ℕ) → Prop) :
    totalCurrentEventMass G H J K a b (fun q => A q ∧ B q) +
      totalCurrentEventMass G H J K a b (fun q => A q ∧ ¬ B q) =
        totalCurrentEventMass G H J K a b A := by
  unfold totalCurrentEventMass
  rw [← tsum_add]
  apply tsum_congr
  intro q
  by_cases ha : A q <;> by_cases hb : B q <;> simp [ha,hb]

theorem totalCurrentEventMass_true (G : Graph V E) (H J : Finset E) (K : E → ℝ≥0)
    (a b : Bits V) :
    totalCurrentEventMass G H J K a b (fun _ => True) =
      currentPartition G H K a * currentPartition G J K b := by
  simpa only [totalCurrentEventMass,ite_true] using totalMass_factor G H J K a b

theorem totalCurrentEventMass_switch (G : Graph V E) (H J : Finset E) (K : E → ℝ≥0)
    (a b : Bits V) (A : (E → ℕ) → Prop) (u v : V)
    (connects : ∀ q, A q → Reach G (commonPositive q H J) u v) :
    totalCurrentEventMass G H J K a b A =
      totalCurrentEventMass G H J K (a + twoSource u v) (b + twoSource u v) A := by
  unfold totalCurrentEventMass
  apply tsum_congr
  intro q
  by_cases h : A q
  · simp only [h,ite_true,totalMass]
    obtain ⟨P,S,hP,path⟩ := (reach_copies (connects q h)).exists_simplePath
    have allowed (i : Copies q) (hi : i ∈ P) : i.1 ∈ H ∩ J := (Finset.mem_filter.mp (hP hi)).2
    have boundary : colourBoundary G P = twoSource u v := path.boundary
    exact congrArg (fun n : ℕ => totalWeight (fun e => ↑(K e)) q * n)
      (by simpa only [boundary] using Nat.card_congr (switchEquiv G (a := a) (b := b) P allowed))
  · simp only [h,ite_false]

theorem currentPair_blue_sources_connected (G : Graph V E) (J : Finset E) (a : Bits V) (u v : V)
    (p : CurrentOn G Finset.univ a × CurrentOn G J (twoSource u v)) :
    Reach G (commonPositive (pairTotal p) Finset.univ J) u v := by
  have conn : Reach G (parity p.2.val) u v :=
    reach_of_boundary ((boundary_parity G p.2.val).trans p.2.property.2)
  apply reach_mono G _ conn
  intro e he
  have odd := mem_parity.mp he
  have allowed : e ∈ J := by
    by_contra absent
    have := p.2.property.1 e absent
    omega
  refine Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_univ _,allowed⟩,?_⟩
  change 0 < p.1.val e + p.2.val e
  omega

theorem totalCurrentEventMass_blue_sources (G : Graph V E) (J : Finset E) (K : E → ℝ≥0)
    (a : Bits V) (u v : V) (A : (E → ℕ) → Prop) :
    totalCurrentEventMass G Finset.univ J K a (twoSource u v)
      (fun q => A q ∧ Reach G (commonPositive q Finset.univ J) u v) =
        totalCurrentEventMass G Finset.univ J K a (twoSource u v) A := by
  unfold totalCurrentEventMass
  rw [totalMass_eq_pair_tsum,totalMass_eq_pair_tsum]
  apply tsum_congr
  intro p
  simp only [currentPair_blue_sources_connected G J a u v p,and_true]

/-- In the first graph the couplings occupy every bond. For the second
graph only the bonds in J are available to switch the pair of sources. -/
theorem totalCurrentEventMass_insert_pair (G : Graph V E) (J : Finset E) (K : E → ℝ≥0)
    (a : Bits V) (u v : V) (A : (E → ℕ) → Prop) :
    totalCurrentEventMass G Finset.univ J K a 0
      (fun q => A q ∧ Reach G (commonPositive q Finset.univ J) u v) =
      totalCurrentEventMass G Finset.univ J K (a + twoSource u v) (twoSource u v) A := by
  rw [totalCurrentEventMass_switch G _ _ K _ _ _ u v (fun _ h => h.2),zero_add,
    totalCurrentEventMass_blue_sources]

theorem currentPartition_product_eq_connectedMass (G : Graph V E) (J : Finset E)
    (K : E → ℝ≥0) (a : Bits V) (u v : V) :
    currentPartition G Finset.univ K a * currentPartition G J K (twoSource u v) =
      totalCurrentEventMass G Finset.univ J K (a + twoSource u v) 0
        (fun q => Reach G (commonPositive q Finset.univ J) u v) := by
  have h := totalCurrentEventMass_insert_pair G J K (a + twoSource u v) u v (fun _ => True)
  simpa only [true_and,add_assoc,ZModModule.add_self,add_zero,totalCurrentEventMass_true] using h.symm

theorem fourSource_currentPartition_split (G : Graph V E) (K : E → ℝ≥0) (a b u v : V) :
    currentPartition G Finset.univ K (twoSource a b + twoSource u v) *
        currentPartition G Finset.univ K 0 =
      currentPartition G Finset.univ K (twoSource a b) * currentPartition G Finset.univ K (twoSource u v) +
        totalCurrentEventMass G Finset.univ Finset.univ K (twoSource a b + twoSource u v) 0
          (fun q => ¬ Reach G (commonPositive q Finset.univ Finset.univ) u v) := by
  rw [currentPartition_product_eq_connectedMass G Finset.univ K (twoSource a b) u v,
    ← totalCurrentEventMass_true]
  simpa only [true_and] using
    (totalCurrentEventMass_add_complement G Finset.univ Finset.univ K (twoSource a b + twoSource u v) 0
      (fun _ => True) (fun q => Reach G (commonPositive q Finset.univ Finset.univ) u v)).symm

omit [Fintype V] [Fintype E] in
private theorem current_reach_symm (G : Graph V E) (H : Finset E) {u v : V}
    (h : Reach G H u v) : Reach G H v u := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact (Relation.ReflTransGen.single (step_symm G H step)).trans ih

private theorem fourSource_total_cover (G : Graph V E) (K : E → ℝ≥0) (a b u v : V) :
    totalCurrentEventMass G Finset.univ Finset.univ K (twoSource a b + twoSource u v) 0
      (fun q => ¬ Reach G (commonPositive q Finset.univ Finset.univ) u v) =
    totalCurrentEventMass G Finset.univ Finset.univ K (twoSource a b + twoSource u v) 0
      (fun q => (¬ Reach G (commonPositive q Finset.univ Finset.univ) u v) ∧
        Reach G (commonPositive q Finset.univ Finset.univ) a u) +
    totalCurrentEventMass G Finset.univ Finset.univ K (twoSource a b + twoSource u v) 0
      (fun q => (¬ Reach G (commonPositive q Finset.univ Finset.univ) u v) ∧
        Reach G (commonPositive q Finset.univ Finset.univ) a v) := by
  unfold totalCurrentEventMass
  rw [totalMass_eq_pair_tsum,totalMass_eq_pair_tsum,totalMass_eq_pair_tsum,← tsum_add]
  apply tsum_congr
  intro p
  set H := commonPositive (pairTotal p) (Finset.univ : Finset E) Finset.univ
  have pairBoundary : (incident G).mulVecLin (edgeBits (parity p.1.val)) =
      twoSource a b + twoSource u v := (boundary_parity G _).trans p.1.property.2
  have inclusion : parity p.1.val ⊆ H := by
    intro e he
    have odd := mem_parity.mp he
    refine Finset.mem_filter.mpr ⟨by simp,?_⟩
    change 0 < p.1.val e + p.2.val e
    omega
  have either : Reach G H u v ∨ Reach G H a u ∨ Reach G H a v := by
    have otherBoundary : (incident G).mulVecLin (edgeBits (parity p.1.val)) =
        twoSource u v + twoSource a b := pairBoundary.trans (add_comm _ _)
    rcases first_source_reach_of_four_boundary otherBoundary with h | h | h
    · exact .inl (reach_mono G inclusion h)
    · exact .inr (.inl (current_reach_symm G H (reach_mono G inclusion h)))
    · have ub := reach_mono G inclusion h
      rcases first_source_reach_of_four_boundary pairBoundary with ab | au | av
      · exact .inr (.inl ((reach_mono G inclusion ab).trans (current_reach_symm G H ub)))
      · exact .inr (.inl (reach_mono G inclusion au))
      · exact .inr (.inr (reach_mono G inclusion av))
  by_cases linked : Reach G H u v
  · simp [linked]
  · rcases either.resolve_left linked with au | av
    · have notAv : ¬ Reach G H a v := fun av => linked ((current_reach_symm G H au).trans av)
      simp [linked,au,notAv]
    · have notAu : ¬ Reach G H a u := fun au => linked ((current_reach_symm G H au).trans av)
      simp [linked,av,notAu]

/-- In the disconnected sector, exactly one cross pairing is compatible
with the components of the total current. Recolouring gives its
two independently sourced currents. -/
theorem fourSource_disconnectedMass_eq_crossPairMasses (G : Graph V E) (K : E → ℝ≥0) (a b u v : V) :
    let disconnected (q : E → ℕ) := ¬ Reach G (commonPositive q Finset.univ Finset.univ) u v
    totalCurrentEventMass G Finset.univ Finset.univ K (twoSource a b + twoSource u v) 0 disconnected =
      totalCurrentEventMass G Finset.univ Finset.univ K (twoSource b v) (twoSource a u) disconnected +
      totalCurrentEventMass G Finset.univ Finset.univ K (twoSource b u) (twoSource a v) disconnected := by
  intro disconnected
  have cross₁ : twoSource a b + twoSource u v + twoSource a u = twoSource b v := by
    unfold twoSource
    calc
      _ = (Pi.single a 1 + Pi.single a 1) + (Pi.single u 1 + Pi.single u 1) +
          (Pi.single b 1 + Pi.single v 1) := by abel
      _ = _ := by rw [ZModModule.add_self,ZModModule.add_self,zero_add,zero_add]
  have cross₂ : twoSource a b + twoSource u v + twoSource a v = twoSource b u := by
    unfold twoSource
    calc
      _ = (Pi.single a 1 + Pi.single a 1) + (Pi.single v 1 + Pi.single v 1) +
          (Pi.single b 1 + Pi.single u 1) := by abel
      _ = _ := by rw [ZModModule.add_self,ZModModule.add_self,zero_add,zero_add]
  rw [fourSource_total_cover,totalCurrentEventMass_insert_pair G Finset.univ K _ a u disconnected,
    totalCurrentEventMass_insert_pair G Finset.univ K _ a v disconnected,cross₁,cross₂]

end
end PaperA.Relay.Current
-/
-- P1 END PaperA.NativeZeroFieldCurrentCovariance
