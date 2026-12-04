module

public import PaperA.NativeTorusMagneticCurvature

/-!
# O.3 · Critical protection

Paper label: crit:prop:protection.

Checked Lean declarations:
- `PaperA.CompletePauliLift.native_critical_protection`

The following Lean source blocks belong to this result. The build restores each
block to its original module so that shared imports and private declarations
retain their original scope.
-/

-- P1 SOURCE PaperA.IsingCurrentFiniteEnergy block
/-
module

public import PaperA.NativeFourDimensionalFoldedSourceInsertion
public import PaperA.RelayDeletionLocalBound

/-! Deleting finitely many bonds has a uniformly positive cost in a
sourceless integer current. The estimate uses the single-bond
high-temperature expansion and the bound of one on a spin correlation. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Relay.Current

noncomputable section
open scoped Classical BigOperators ENNReal NNReal
open PaperA.FK PaperA.Ising PaperA.Relay.Tube

variable {V E : Type*} [Fintype V] [Fintype E]

private theorem zeroCurrentPartition_toReal (G : Graph V E) (H : Finset E) (K : E → ℝ≥0) :
    (currentPartition G H K 0).toReal =
      (∏ e ∈ H, Real.cosh (K e)) * sourceSumOn G (fun e => Real.tanh (K e)) H 0 := by
  rw [currentPartition_eq_cosh_masked_sourceSum,ENNReal.toReal_mul]
  have cosh : (coshFactor H K).toReal = ∏ e ∈ H, Real.cosh (K e) := by
    unfold coshFactor
    rw [ENNReal.toReal_prod]
    simp only [ENNReal.toReal_ofReal (Real.cosh_pos _).le]
  rw [cosh,ENNReal.toReal_ofReal (sourceSum_zero_pos G _ (maskedTanh_nonneg H K)).le,
    sourceSumOn_eq_zero_extension]
  rfl

private theorem zeroCurrentPartition_insert_le (G : Graph V E) (K : E → ℝ≥0)
    {H : Finset E} {e : E} (outside : e ∉ H) :
    (currentPartition G (insert e H) K 0).toReal ≤ Real.exp (K e) * (currentPartition G H K 0).toReal := by
  let x (b : E) := Real.tanh (K b)
  let Z := sourceSumOn G x H 0
  let B := ∏ b ∈ H, Real.cosh (K b)
  have nonneg (b : E) : 0 ≤ x b := by
    simpa only [x,maskedTanh,Finset.mem_univ,ite_true] using maskedTanh_nonneg Finset.univ K b
  have hZ : 0 < Z := sourceSumOn_zero_pos G x nonneg H
  have moment : sourceMomentOn G x H (bondCharge G e) ≤ 1 := by
    rw [sourceMomentOn,bondCharge,← sourceCorrelationOn,sourceCorrelationOn,
      sourceSumOn_eq_zero_extension,sourceSumOn_eq_zero_extension]
    exact sourceCorrelation_le_one G _ (fun b => by
      by_cases h : b ∈ H <;> simp [h,nonneg b,(Real.tanh_lt_one (K b)).le,x]) _ _
  have sourceBound : sourceSumOn G x (insert e H) 0 ≤ (1+x e)*Z := by
    apply (div_le_iff₀ hZ).mp
    rw [source_partition_ratio_insert G x nonneg outside]
    have term : x e * sourceMomentOn G x H (bondCharge G e) ≤ x e := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left moment (nonneg e)
    exact add_le_add_right term 1
  have expEq : Real.cosh (K e)*(1+x e) = Real.exp (K e) := by
    dsimp [x]
    rw [Real.tanh_eq_sinh_div_cosh,mul_add,mul_one,
      mul_div_cancel₀ _ (Real.cosh_pos (K e)).ne',Real.cosh_add_sinh]
  rw [zeroCurrentPartition_toReal,zeroCurrentPartition_toReal,Finset.prod_insert outside]
  change Real.cosh (K e)*B*sourceSumOn G x (insert e H) 0 ≤ Real.exp (K e)*(B*Z)
  calc
    _ ≤ Real.cosh (K e)*B*((1+x e)*Z) := mul_le_mul_of_nonneg_left sourceBound (by
      unfold B
      exact mul_nonneg (Real.cosh_pos _).le (Finset.prod_nonneg fun _ _ => (Real.cosh_pos _).le))
    _ = _ := by rw [← expEq]; ring

/-- Uniform finite-energy estimate for deleting an arbitrary collection
of bonds. The exponent is the sum of their couplings. -/
theorem zeroCurrentPartition_union_le_exp (G : Graph V E) (K : E → ℝ≥0)
    (D H : Finset E) (disjoint : Disjoint D H) :
    (currentPartition G (D ∪ H) K 0).toReal ≤
      Real.exp (∑ e ∈ D, (K e : ℝ)) * (currentPartition G H K 0).toReal := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert e D eD ih =>
    have dis := Finset.disjoint_insert_left.mp disjoint
    have outside : e ∉ D ∪ H := by simp [eD,dis.1]
    rw [Finset.insert_union,Finset.sum_insert eD,Real.exp_add, mul_assoc]
    exact (zeroCurrentPartition_insert_le G K outside).trans
      (mul_le_mul_of_nonneg_left (ih dis.2) (Real.exp_pos _).le)

/-- Any event forced by deleting a set of bonds of total coupling `s`
has probability at least `exp (-s)` under the full sourceless law. -/
theorem sourcelessCountEvent_lower_of_zero_on (G : Graph V E) (K : E → ℝ≥0)
    (D : Finset E) (A : (E → ℕ) → Prop)
    (forces : ∀ n : E → ℕ, (∀ e ∈ D, n e = 0) → A n) :
    Real.exp (-(∑ e ∈ D, (K e : ℝ))) ≤
      (currentCountEventMass G Finset.univ K 0 A).toReal /
        (currentPartition G Finset.univ K 0).toReal := by
  let H := Finset.univ \ D
  let Z := currentPartition G Finset.univ K 0
  let W := currentPartition G H K 0
  let P := currentCountEventMass G Finset.univ K 0 A
  have disjoint : Disjoint D H := Finset.disjoint_left.mpr (fun _ hd hh => (Finset.mem_sdiff.mp hh).2 hd)
  have partition := zeroCurrentPartition_union_le_exp G K D H disjoint
  have all : D ∪ H = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ D)
  rw [all] at partition
  have included : currentCountEventMass G Finset.univ K 0 (Supported H) ≤ P := by
    apply tsum_le_tsum
    intro n
    by_cases h : Supported H n.val
    · have ha : A n.val := forces n.val fun e he => h e (by simp [H,he])
      simp [h,ha]
    · simp [h]
  have event : currentCountEventMass G Finset.univ K 0 (Supported H) = W := by
    rw [currentCountEventMass_restrict G H K 0 _ (fun _ h => h)]
    unfold currentCountEventMass W currentPartition
    apply tsum_congr
    intro n
    simp [n.property.1]
  have PW : W ≤ P := event ▸ included
  have finite : P ≠ ⊤ := by
    apply ne_top_of_le_ne_top (currentPartition_ne_top G Finset.univ K 0)
    apply tsum_le_tsum
    intro n
    by_cases h : A n.val <;> simp [h]
  have positive : 0 < Z.toReal := ENNReal.toReal_pos (currentPartition_zero_ne_zero G Finset.univ K)
    (currentPartition_ne_top G Finset.univ K 0)
  apply (le_div_iff₀ positive).mpr
  rw [Real.exp_neg,← div_eq_inv_mul]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  have compare := ENNReal.toReal_mono finite PW
  rw [mul_comm P.toReal]
  exact partition.trans (mul_le_mul_of_nonneg_left compare (Real.exp_pos _).le)

end
end PaperA.Relay.Current
-/
-- P1 END PaperA.IsingCurrentFiniteEnergy

-- P1 SOURCE PaperA.IsingFieldDiminishingBoundary block
/-
module

public import PaperA.IsingCriticalFieldInterpolation

/-! GHS controls the change in boundary response under an existing
nonnegative magnetic field. The derivative is taken along a finite
affine field path on the same graph. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.StaticWinding

noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.Ising

variable {V E : Type*} [Fintype V] [Fintype E]

/-- The third truncated correlation, written as the derivative of a
two-spin covariance in the field at the third site. -/
def fieldTripleResponse (G : Graph V E) (K : E → ℝ) (b : V → ℝ) (x y z : V) : ℝ :=
  fieldIsingCovariance G K b (fun σ => siteSpin x σ*siteSpin y σ) (siteSpin z) -
  fieldIsingCovariance G K b (siteSpin x) (siteSpin z)*fieldIsingAverage G K b (siteSpin y) -
  fieldIsingAverage G K b (siteSpin x)*fieldIsingCovariance G K b (siteSpin y) (siteSpin z)

/-- The covariance derivative coincides with the expectation of the
three centered site spins. -/
theorem fieldTripleResponse_eq_centered (G : Graph V E) (K : E → ℝ) (b : V → ℝ)
    (x y z : V) :
    let m u := fieldIsingAverage G K b (siteSpin u)
    fieldTripleResponse G K b x y z =
      fieldIsingAverage G K b (fun σ => (siteSpin x σ-m x)*(siteSpin y σ-m y)*(siteSpin z σ-m z)) := by
  intro m
  let f := siteSpin x
  let g := siteSpin y
  let h := siteSpin z
  let μ := fieldIsingAverage G K b
  let W := fieldIsingWeight G K b 1
  let Z := fieldIsingPartition G K b 1
  have pos : 0 < Z := fieldIsingPartition_pos _ _ _ _
  have expander (σ : Bits V) : (f σ-μ f)*(g σ-μ g)*(h σ-μ h)*W σ =
      (f σ*g σ*h σ)*W σ - μ f*((g σ*h σ)*W σ) - μ g*((f σ*h σ)*W σ) -
        μ h*((f σ*g σ)*W σ) + (μ g*μ h)*(f σ*W σ) + (μ f*μ h)*(g σ*W σ) +
        (μ f*μ g)*(h σ*W σ) - (μ f*μ g*μ h)*W σ := by ring
  change _ = (∑ σ, (f σ-μ f)*(g σ-μ g)*(h σ-μ h)*W σ)/Z
  simp_rw [expander]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,add_div,sub_div,
    mul_div_assoc]
  have sumW : (∑ σ, W σ) / Z = 1 := div_self pos.ne'
  rw [sumW,mul_one]
  change
    fieldIsingCovariance G K b (fun σ => f σ*g σ) h -
      fieldIsingCovariance G K b f h*μ g - μ f*fieldIsingCovariance G K b g h = _
  unfold fieldIsingCovariance
  change μ (fun σ => f σ*g σ*h σ) - μ (fun σ => f σ*g σ)*μ h -
      (μ (fun σ => f σ*h σ)-μ f*μ h)*μ g - μ f*(μ (fun σ => g σ*h σ)-μ g*μ h) = _
  change _ =
    μ (fun σ => f σ*g σ*h σ) - μ f*μ (fun σ => g σ*h σ) -
      μ g*μ (fun σ => f σ*h σ) - μ h*μ (fun σ => f σ*g σ) +
      μ g*μ h*μ f + μ f*μ h*μ g + μ f*μ g*μ h - μ f*μ g*μ h
  ring

private theorem hasDerivAt_fieldIsingAverage_sites (G : Graph V E) (K : E → ℝ)
    (b h : V → ℝ) (f : Bits V → ℝ) (t : ℝ) :
    HasDerivAt (fun s => fieldIsingAverage G K (fun x => b x+s*h x) f)
      (∑ x, h x*fieldIsingCovariance G K (fun v => b v+t*h v) f (siteSpin x)) t := by
  have fixed (s : ℝ) : isingAffineCouplings K (fun _ => 0) s = K := by
    funext e
    simp [isingAffineCouplings]
  simpa only [fixed,zero_mul,Finset.sum_const_zero,zero_add] using
    hasDerivAt_fieldIsingAverage_affine G K (fun _ => 0) b h f t

theorem hasDerivAt_fieldIsingCovariance_sites (G : Graph V E) (K : E → ℝ)
    (b h : V → ℝ) (x y : V) (t : ℝ) :
    HasDerivAt (fun s => fieldIsingCovariance G K (fun v => b v+s*h v) (siteSpin x) (siteSpin y))
      (∑ z, h z*fieldTripleResponse G K (fun v => b v+t*h v) x y z) t := by
  let c (v : V) := b v+t*h v
  let μ := fieldIsingAverage G K c
  let cov := fieldIsingCovariance G K c
  let f := siteSpin x
  let g := siteSpin y
  let H (v : Bits V → ℝ) := ∑ z, h z*cov v (siteSpin z)
  have derivative := (hasDerivAt_fieldIsingAverage_sites G K b h (fun σ => f σ*g σ) t).sub
    ((hasDerivAt_fieldIsingAverage_sites G K b h f t).mul
      (hasDerivAt_fieldIsingAverage_sites G K b h g t))
  have arrange : H (fun σ => f σ*g σ) - (H f*μ g+μ f*H g) =
      ∑ z, h z*fieldTripleResponse G K c x y z := by
    unfold H
    rw [Finset.sum_mul,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro z _
    unfold fieldTripleResponse
    dsimp only [f,g,μ,cov]
    ring
  change HasDerivAt _ (H (fun σ => f σ*g σ) - (H f*μ g+μ f*H g)) t at derivative
  rw [arrange] at derivative
  exact derivative

/-- Componentwise increase in the nonnegative field lowers the
two-site covariance whenever the finite three-site GHS inequality holds. -/
theorem fieldIsingCovariance_site_antitone_of_GHS (G : Graph V E) (K : E → ℝ)
    (ghs : ∀ F : V → ℝ, (∀ v, 0 ≤ F v) → ∀ x y z, fieldTripleResponse G K F x y z ≤ 0)
    (a b : V → ℝ) (ha : ∀ v, 0 ≤ a v) (hab : ∀ v, a v ≤ b v) (x y : V) :
    fieldIsingCovariance G K b (siteSpin x) (siteSpin y) ≤
      fieldIsingCovariance G K a (siteSpin x) (siteSpin y) := by
  let h (v : V) := b v-a v
  let B (t : ℝ) (v : V) := a v+t*h v
  let f (t : ℝ) := fieldIsingCovariance G K (B t) (siteSpin x) (siteSpin y)
  have hnonneg (v : V) : 0 ≤ h v := sub_nonneg.mpr (hab v)
  have response (t : ℝ) :
      HasDerivAt f (∑ z, h z*fieldTripleResponse G K (B t) x y z) t :=
    hasDerivAt_fieldIsingCovariance_sites G K a h x y t
  have falling : AntitoneOn f (Set.Icc (0 : ℝ) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t _ => (response t).continuousAt.continuousWithinAt)
      (fun t _ => (response t).differentiableAt.differentiableWithinAt)
    intro t ht
    have root : 0 ≤ t := (show t ∈ Set.Icc (0 : ℝ) 1 from interior_subset ht).1
    rw [(response t).deriv]
    exact Finset.sum_nonpos (fun z _ => mul_nonpos_of_nonneg_of_nonpos (hnonneg z)
      (ghs (B t) (fun v => add_nonneg (ha v) (mul_nonneg root (hnonneg v))) x y z))
  have zeroPath : B 0 = a := by funext v; simp [B]
  have onePath : B 1 = b := by funext v; dsimp [B,h]; ring
  have compare := falling (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num)
    (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num) (by norm_num)
  change fieldIsingCovariance G K (B 1) _ _ ≤ fieldIsingCovariance G K (B 0) _ _ at compare
  rwa [zeroPath,onePath] at compare

/-- The increment when a nonnegative field is added can only decrease
as the background field increases. In particular this applies to
adding a field supported on the boundary of a box. -/
theorem field_magnetization_increment_le_of_GHS (G : Graph V E) (K : E → ℝ)
    (ghs : ∀ F : V → ℝ, (∀ v, 0 ≤ F v) → ∀ x y z, fieldTripleResponse G K F x y z ≤ 0)
    (a b d : V → ℝ) (ha : ∀ v, 0 ≤ a v) (hab : ∀ v, a v ≤ b v) (hd : ∀ v, 0 ≤ d v)
    (u : V) :
    fieldIsingMagnetization G K (fun v => b v+d v) u 1 - fieldIsingMagnetization G K b u 1 ≤
      fieldIsingMagnetization G K (fun v => a v+d v) u 1 - fieldIsingMagnetization G K a u 1 := by
  let B (f : V → ℝ) (t : ℝ) (v : V) := f v+t*d v
  let push (f : V → ℝ) (t : ℝ) := fieldIsingAverage G K (B f t) (siteSpin u)
  let D (t : ℝ) := push b t-push a t
  have response (t : ℝ) : HasDerivAt D
      ((∑ z, d z*fieldIsingCovariance G K (B b t) (siteSpin u) (siteSpin z)) -
       (∑ z, d z*fieldIsingCovariance G K (B a t) (siteSpin u) (siteSpin z))) t :=
    (hasDerivAt_fieldIsingAverage_sites G K b d (siteSpin u) t).sub
      (hasDerivAt_fieldIsingAverage_sites G K a d (siteSpin u) t)
  have fall : AntitoneOn D (Set.Icc (0 : ℝ) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t _ => (response t).continuousAt.continuousWithinAt)
      (fun t _ => (response t).differentiableAt.differentiableWithinAt)
    intro t ht
    have root : 0 ≤ t := (show t ∈ Set.Icc (0 : ℝ) 1 from interior_subset ht).1
    change deriv D t ≤ 0
    rw [(response t).deriv,sub_nonpos]
    apply Finset.sum_le_sum
    intro z _
    apply mul_le_mul_of_nonneg_left _ (hd z)
    exact fieldIsingCovariance_site_antitone_of_GHS G K ghs (B a t) (B b t)
      (fun v => add_nonneg (ha v) (mul_nonneg root (hd v))) (fun v => add_le_add (hab v) le_rfl) u z
  have endOrder := fall (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num)
    (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num) (by norm_num)
  have first (f : V → ℝ) : B f 0 = f := by funext v; simp [B]
  have second (f : V → ℝ) : B f 1 = fun v => f v+d v := by funext v; simp [B]
  dsimp only [D,push] at endOrder
  rw [first,first,second,second] at endOrder
  simp only [fieldIsingMagnetization,fieldIsingAverage,siteSpin] at endOrder ⊢
  linarith only [endOrder]

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingFieldDiminishingBoundary

-- P1 SOURCE PaperA.IsingFieldLocalBoundary block
/-
module

public import PaperA.NativeProtectionGhostBoundary
public import PaperA.IsingFieldDiminishingBoundary

/-! A boundary field supported outside a cut has an explicit local
first-exit bound. The GHS comparison reduces its response under an
existing field to the response at zero background. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.StaticWinding

noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.Ising

variable {V E : Type*} [Fintype V] [Fintype E]

private theorem boundary_tanh_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ Real.tanh z := by
  rw [Real.tanh_eq]
  exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) (by positivity)

/-- No exterior field reaches a site whose incident bonds stay inside
the variable domain. -/
theorem exteriorSpinField_eq_zero_of_incident (G : Graph V E) (B : Finset V) (K : E → ℝ)
    (out : Bits V) (v : ↥B)
    (outgoing : ∀ e, G.src e = v.val → G.dst e ∈ B)
    (into : ∀ e, G.dst e = v.val → G.src e ∈ B) :
    exteriorSpinField G B K out v = 0 := by
  rw [exteriorSpinField,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro e _
  by_cases hs : G.src e ∈ B <;> by_cases hd : G.dst e ∈ B
  · simp [crossingFieldContribution,hs,hd]
  · have ne : v ≠ (⟨G.src e,hs⟩ : ↥B) := fun h =>
      hd (outgoing e (congrArg Subtype.val h).symm)
    simp [crossingFieldContribution,hs,hd,Pi.single_apply,ne]
  · have ne : v ≠ (⟨G.dst e,hd⟩ : ↥B) := fun h =>
      hs (into e (congrArg Subtype.val h).symm)
    simp [crossingFieldContribution,hs,hd,Pi.single_apply,ne]
  · simp [crossingFieldContribution,hs,hd]

/-- The ghost first-exit formula for a cut disjoint from the support
of the magnetic field. The cut may be any finite set in the box. -/
theorem field_magnetization_le_local_cut (G : Graph V E) (K : E → ℝ) (b : V → ℝ)
    (ferro : ∀ e, 0 ≤ K e) (hField : ∀ v, 0 ≤ b v)
    (S : Finset V) {u : V} (root : u ∈ S) (zeroOn : ∀ v ∈ S, b v = 0)
    {M : ℝ} (exterior : ∀ e a z, Crosses G S e a z → fieldIsingMagnetization G K b z 1 ≤ M) :
    fieldIsingMagnetization G K b u 1 ≤
      (∑ j : E × V × V, exitWeight G (fun e => Real.tanh (K e)) S u j)*M := by
  let _ : DecidableEq (Option V) := Classical.decEq _
  let J := fieldGhostGraph G
  let i : G.Embedding J :=
    { vertex := internalSiteEmbedding
      edge := ⟨Sum.inl,Sum.inl_injective⟩
      src_eq := fun _ => rfl
      dst_eq := fun _ => rfl }
  let T := S.map i.vertex
  let K' : E ⊕ V → ℝ := Sum.elim K b
  let x (e : E ⊕ V) := Real.tanh (K' e)
  let y (e : E) := Real.tanh (K e)
  have nonneg (e : E ⊕ V) : 0 ≤ K' e := by
    cases e with
    | inl e => exact ferro e
    | inr v => exact hField v
  have someMem (v : V) : some v ∈ T ↔ v ∈ S := by
    change i.vertex v ∈ S.map i.vertex ↔ v ∈ S
    exact Finset.mem_map' i.vertex
  have ghostOut : (none : Option V) ∉ T := by
    intro hm
    obtain ⟨v,_,eq⟩ := Finset.mem_map.mp hm
    change some v = none at eq
    cases eq
  have insideEdges : internalEdges J T = (internalEdges G S).map i.edge := by
    ext q
    cases q with
    | inl e =>
      change Sum.inl e ∈ internalEdges J T ↔ i.edge e ∈ (internalEdges G S).map i.edge
      rw [Finset.mem_map' i.edge,internalEdges,internalEdges,Finset.mem_filter,Finset.mem_filter]
      simp only [Finset.mem_univ,true_and]
      change (some (G.src e) ∈ T ∧ some (G.dst e) ∈ T) ↔ _
      rw [someMem,someMem]
    | inr v =>
      constructor
      · intro h
        have h' := (Finset.mem_filter.mp h).2.2
        exact (ghostOut h').elim
      · intro h
        obtain ⟨e,_,eq⟩ := Finset.mem_map.mp h
        change Sum.inl e = Sum.inr v at eq
        cases eq
  let amount (j : (E ⊕ V) × Option V × Option V) :=
    if Crosses J T j.1 j.2.1 j.2.2 then
      x j.1*sourceCorrelationOn J x (internalEdges J T) (some u) j.2.1*
        sourceCorrelation J x j.2.2 none else 0
  let lift := i.edge.prodMap (i.vertex.prodMap i.vertex)
  have zeroOff (q : (E ⊕ V) × Option V × Option V) (out : q ∉ Set.range lift) : amount q = 0 := by
    rcases q with ⟨e,a,z⟩
    unfold amount
    split
    · rename_i h
      cases e with
      | inl e =>
        have both : ∃ v w : V, a = some v ∧ z = some w := by
          rcases h.2.2 with ⟨ha,hz⟩ | ⟨hz,ha⟩
          · exact ⟨G.src e,G.dst e,ha.symm,hz.symm⟩
          · exact ⟨G.dst e,G.src e,ha.symm,hz.symm⟩
        obtain ⟨v,w,rfl,rfl⟩ := both
        exact (out ⟨(e,v,w),rfl⟩).elim
      | inr v =>
        have vMem : v ∈ S := by
          rcases h.2.2 with ⟨ha,_⟩ | ⟨_,ha⟩
          · have va : some v = a := ha
            have membership : a ∈ T := h.1
            rw [← va] at membership
            exact (someMem v).mp membership
          · have va : (none : Option V) = a := ha
            have membership : a ∈ T := h.1
            rw [← va] at membership
            exact (ghostOut membership).elim
        change Real.tanh (b v)*sourceCorrelationOn J x (internalEdges J T) (some u) a*
          sourceCorrelation J x z none = 0
        rw [zeroOn v vMem,Real.tanh_zero,zero_mul,zero_mul]
    · rfl
  have restrictSum : (∑ j, amount (lift j)) = ∑ q, amount q := by
    apply Fintype.sum_of_injective lift lift.injective
    · exact zeroOff
    · intro j
      rfl
  have upper (j : E × V × V) : amount (lift j) ≤ exitWeight G y S u j*M := by
    rcases j with ⟨e,a,z⟩
    have crossing := i.crosses_map_iff S e a z
    unfold amount exitWeight
    change (if Crosses J T (i.edge e) (i.vertex a) (i.vertex z) then _ else _) ≤ _
    rw [crossing]
    split
    · rename_i h
      have inside := i.sourceCorrelationOn_map x (internalEdges G S) u a
      change sourceCorrelationOn J x _ (some u) (some a) = sourceCorrelationOn G y _ u a at inside
      have mean : sourceCorrelation J x (some z) none = fieldIsingMagnetization G K b z 1 := by
        rw [magnetization_eq_ghost,isingCorrelation_eq_source _ _ nonneg]
      change y e*sourceCorrelationOn J x (internalEdges J T) (some u) (some a)*
        sourceCorrelation J x (some z) none ≤ _
      rw [insideEdges,inside,mean]
      exact mul_le_mul_of_nonneg_left (exterior e a z h)
        (mul_nonneg (boundary_tanh_nonneg (ferro e))
          (sourceCorrelationOn_nonneg G y (fun e => boundary_tanh_nonneg (ferro e)) _ _ _))
    · simp
  rw [magnetization_eq_ghost,isingCorrelation_eq_source _ _ nonneg]
  calc
    _ ≤ ∑ j, amount j :=
      sourceCorrelation_le_first_exit J x (fun e => boundary_tanh_nonneg (nonneg e)) T ((someMem u).2 root) ghostOut
    _ = ∑ j, amount (lift j) := by simpa using restrictSum.symm
    _ ≤ ∑ j, exitWeight G y S u j*M := Finset.sum_le_sum (fun j _ => upper j)
    _ = _ := by rw [Finset.sum_mul]

/-- At a positive background, the gain from the exterior field is
bounded by the zero-background exit term. -/
theorem field_boundary_gain_le_local_cut_of_GHS (G : Graph V E) (K : E → ℝ)
    (ferro : ∀ e, 0 ≤ K e)
    (ghs : ∀ F : V → ℝ, (∀ v, 0 ≤ F v) → ∀ x y z, fieldTripleResponse G K F x y z ≤ 0)
    (b d : V → ℝ) (hb : ∀ v, 0 ≤ b v) (hd : ∀ v, 0 ≤ d v)
    (S : Finset V) {u : V} (root : u ∈ S) (zeroOn : ∀ v ∈ S, d v = 0)
    {M : ℝ} (exterior : ∀ e a z, Crosses G S e a z → fieldIsingMagnetization G K d z 1 ≤ M) :
    fieldIsingMagnetization G K (fun v => b v+d v) u 1 -
      fieldIsingMagnetization G K b u 1 ≤
        (∑ j : E × V × V, exitWeight G (fun e => Real.tanh (K e)) S u j)*M := by
  have comparison := field_magnetization_increment_le_of_GHS G K ghs (fun _ => 0) b d
    (fun _ => le_rfl) hb hd u
  have zero : fieldIsingMagnetization G K (fun _ => 0) u 1 = 0 := by
    calc
      _ = fieldIsingMagnetization G K (fun _ => 0) u 0 := by
        simp [fieldIsingMagnetization,fieldIsingPartition,fieldIsingWeight,fieldSpinScore]
      _ = 0 := fieldIsingMagnetization_zero G K (fun _ => 0) u
  simp only [zero_add,zero,sub_zero] at comparison
  exact comparison.trans (field_magnetization_le_local_cut G K d ferro hd S root zeroOn exterior)

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingFieldLocalBoundary

-- P1 SOURCE PaperA.IsingFoldedBoundaryEstimate block
/-
module

public import PaperA.IsingFoldedBoundaryMass

/-! The reflected boundary estimate in the original current law, on
any reflection split satisfying the finite geometric conditions. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.Folded.FoldedCutGeometry

noncomputable section
open scoped Classical BigOperators ENNReal NNReal
open PaperA.FK PaperA.Ising PaperA.Ising.FreeLatticeBox PaperA.Relay.Current

variable {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E} (C : FoldedCutGeometry G)

private theorem boundary_countMass_le (K : ℝ≥0) {o x y : V} (ho : ¬ C.right o) (hy : ¬ C.right y) :
    currentCountEventMass G Finset.univ (fun _ => K) (twoSource o x)
      (fun n => ¬ C.arm n o ∧ ¬ C.arm n x ∧ C.arm n y) ≤
    currentCountEventMass G Finset.univ (fun _ => K) (twoSource o x) (fun n => ¬ C.arm n x) *
      ENNReal.ofReal (isingCorrelation G (fun _ => (K : ℝ)) y (C.reflection.vertex y)) := by
  let a := twoSource o x
  let q := ENNReal.ofReal (isingCorrelation G (fun _ => (K : ℝ)) y (C.reflection.vertex y))
  let w (A : (E → ℕ) → Prop) := currentCountEventMass G Finset.univ (fun _ => K) a A
  change w (fun n => ¬ C.arm n o ∧ ¬ C.arm n x ∧ C.arm n y) ≤ w (fun n => ¬ C.arm n x)*q
  unfold w
  rw [countMass_fiberwise Finset.univ (fun _ => K) a (fun n => C.cluster n o),
    countMass_fiberwise Finset.univ (fun _ => K) a (fun n => C.cluster n o),← ENNReal.tsum_mul_right]
  apply tsum_le_tsum
  intro S
  change w (fun n => C.cluster n o = S ∧ ¬ C.arm n o ∧ ¬ C.arm n x ∧ C.arm n y) ≤
    w (fun n => C.cluster n o = S ∧ ¬ C.arm n x)*q
  by_cases valid : (∀ v, C.reflection.vertex v ∈ S ↔ v ∈ S) ∧ Disjoint S C.plane ∧ o ∈ S ∧ x ∈ S
  · have right : w (fun n => C.cluster n o = S ∧ ¬ C.arm n x) = w (fun n => C.cluster n o = S) := by
      apply tsum_congr
      intro n
      by_cases h : C.cluster n.val o = S
      · have d : Disjoint (C.cluster n.val o) C.plane := h.symm ▸ valid.2.1
        have closed := C.cluster_closed ho (C.noArm_of_cluster_disjoint d)
        rw [h] at closed
        have no := C.noArm_of_mem_closed S valid.1 valid.2.1 closed valid.2.2.2
        simp [h,no]
      · simp [h]
    have left : w (fun n => C.cluster n o = S ∧ ¬ C.arm n o ∧ ¬ C.arm n x ∧ C.arm n y) ≤
        w (fun n => C.cluster n o = S ∧ C.arm n y) := by
      apply tsum_le_tsum
      intro n
      by_cases h : C.cluster n.val o = S ∧ ¬ C.arm n.val o ∧ ¬ C.arm n.val x ∧ C.arm n.val y
      · simp [h]
      · simp [h]
    change _ ≤ w (fun n => C.cluster n o = S ∧ ¬ C.arm n x)*q
    rw [right]
    exact left.trans (C.cluster_arm_le_correlation S valid.1 valid.2.1 K ho hy valid.2.2.1 valid.2.2.2)
  · suffices empty : w (fun n => C.cluster n o = S ∧ ¬ C.arm n o ∧ ¬ C.arm n x ∧ C.arm n y) = 0 by
      rw [empty]
      exact bot_le
    apply tsum_eq_zero_iff.mpr
    intro n
    apply ite_eq_right
    intro h
    have closed := C.cluster_closed ho h.2.1
    have root := C.center_mem_cluster n.val o
    have inside := connected_sources_mem_closed (C.cluster n.val o) closed root n.property.2
    apply valid
    rw [← h.1]
    exact ⟨C.cluster_reflect n.val o,C.cluster_disjoint_plane h.2.1,root,inside⟩

def boundaryProduct (K : ℝ≥0) (o x y : V) : ℝ :=
  (isingCorrelation G (fun _ => (K : ℝ)) o x -
    isingCorrelation G (fun _ => (K : ℝ)) o (C.reflection.vertex x)) *
      isingCorrelation G (fun _ => (K : ℝ)) y (C.reflection.vertex y)

theorem boundaryProduct_nonneg (K : ℝ≥0) {o x y : V} (ho : ¬ C.right o)
    (hx : C.right (C.reflection.vertex x)) : 0 ≤ C.boundaryProduct K o x y := by
  unfold boundaryProduct
  apply mul_nonneg
  · rw [← reflectedCountMass_noArm_eq_correlation_sub G C.half C.reflection C.half_disjoint
      C.plane C.fixes_plane C.right C.right_side K ho hx]
    exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  · rw [isingCorrelation_eq_source G (fun _ => (K : ℝ)) (fun _ => K.property)]
    exact sourceCorrelation_nonneg G _ (fun e => by
      simpa only [maskedTanh,Finset.mem_univ,ite_true] using maskedTanh_nonneg Finset.univ (fun _ : E => K) e) _ _

private theorem boundary_countMass_le_partition_mul (K : ℝ≥0) {o x y : V}
    (ho : ¬ C.right o) (hx : C.right (C.reflection.vertex x)) (hy : ¬ C.right y) :
    currentCountEventMass G Finset.univ (fun _ => K) (twoSource o x)
        (fun n => ¬ C.arm n o ∧ ¬ C.arm n x ∧ C.arm n y) ≤
      currentPartition G Finset.univ (fun _ => K) 0 * ENNReal.ofReal (C.boundaryProduct K o x y) := by
  let Z := currentPartition G Finset.univ (fun _ => K) 0
  let W := currentCountEventMass G Finset.univ (fun _ => K) (twoSource o x) (fun n => ¬ C.arm n x)
  let d := isingCorrelation G (fun _ => (K : ℝ)) o x -
    isingCorrelation G (fun _ => (K : ℝ)) o (C.reflection.vertex x)
  have normalized : W.toReal/Z.toReal = d := reflectedCountMass_noArm_eq_correlation_sub G C.half C.reflection
    C.half_disjoint C.plane C.fixes_plane C.right C.right_side K ho hx
  have d0 : 0 ≤ d := normalized ▸ div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have finite : W ≠ ⊤ := ne_top_of_le_ne_top (currentPartition_ne_top G Finset.univ (fun _ => K) (twoSource o x))
    (countMass_le_partition Finset.univ (fun _ => K) _ _)
  have Zfinite : Z ≠ ⊤ := currentPartition_ne_top G Finset.univ (fun _ => K) 0
  have Zpos : 0 < Z.toReal := ENNReal.toReal_pos (currentPartition_zero_ne_zero G Finset.univ (fun _ => K)) Zfinite
  have absolute : W = Z * ENNReal.ofReal d := by
    have real := (div_eq_iff Zpos.ne').mp normalized
    calc
      W = ENNReal.ofReal W.toReal := (ENNReal.ofReal_toReal finite).symm
      _ = Z * ENNReal.ofReal d := by
        rw [real,mul_comm d,ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal Zfinite]
  refine (C.boundary_countMass_le K ho hy).trans_eq ?_
  change W * _ = _
  rw [absolute,mul_assoc,boundaryProduct,ENNReal.ofReal_mul d0]

/-- Restrict either end of the reflected boundary term to an arbitrary
clip contained in the no-arm region of the very same current. -/
theorem clippedBoundary_le_partition_mul (K : ℝ≥0) {o x y : V}
    (ho : ¬ C.right o) (hx : C.right (C.reflection.vertex x)) (hy : ¬ C.right y)
    (clip : (E → ℕ) → Finset V) (sub : ∀ n, clip n ⊆ C.away n) :
    (∑' n : CurrentOn G Finset.univ 0,
      if o ∈ clip n.val ∧ x ∈ clip n.val ∧ C.arm n.val y then
        currentWeight (fun _ => K) n.val * ENNReal.ofReal (sourceCorrelationOn G
          (fun _ => Real.tanh (K : ℝ)) (internalEdges G (clip n.val)) o x) else 0) ≤
      currentPartition G Finset.univ (fun _ => K) 0 * ENNReal.ofReal (C.boundaryProduct K o x y) := by
  let v := fun _ : E => Real.tanh (K : ℝ)
  let B (S : Finset V) := o ∈ S ∧ x ∈ S ∧ y ∉ S
  let g (S : Finset V) := ENNReal.ofReal (sourceCorrelationOn G v (internalEdges G S) o x)
  have range (e : E) : 0 ≤ v e ∧ v e ≤ 1 :=
    ⟨by simpa only [v,maskedTanh,Finset.mem_univ,ite_true] using maskedTanh_nonneg Finset.univ (fun _ => K) e,
      (Real.tanh_lt_one _).le⟩
  have compare : (∑' n : CurrentOn G Finset.univ 0,
      if o ∈ clip n.val ∧ x ∈ clip n.val ∧ C.arm n.val y then currentWeight (fun _ => K) n.val * g (clip n.val) else 0) ≤
      ∑' n : CurrentOn G Finset.univ 0,
        @ite ℝ≥0∞ (B (C.away n.val)) (Classical.propDecidable _)
          (currentWeight (fun _ => K) n.val * g (C.away n.val)) 0 := by
    apply tsum_le_tsum
    intro n
    dsimp only
    by_cases h : o ∈ clip n.val ∧ x ∈ clip n.val ∧ C.arm n.val y
    · have h' : B (C.away n.val) := ⟨sub n.val h.1,sub n.val h.2.1,
        fun hy' => (C.mem_away.mp hy').1 h.2.2⟩
      rw [ite_eq_left h,ite_eq_left h']
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal
        (sourceCorrelationOn_mono_support G v range (subset_internalEdges G (sub n.val)) o x)) _
    · rw [ite_eq_right h]
      exact bot_le
  refine compare.trans ?_
  have insert : (∑' n : CurrentOn G Finset.univ 0,
      @ite ℝ≥0∞ (B (C.away n.val)) (Classical.propDecidable _)
        (currentWeight (fun _ => K) n.val * g (C.away n.val)) 0) =
      currentCountEventMass G Finset.univ (fun _ => K) (twoSource o x) (fun n => B (C.away n)) :=
    C.away_correlation_insertion (fun _ => K) o x B (fun _ h => ⟨h.1,h.2.1⟩)
  rw [insert]
  have event (n : E → ℕ) : B (C.away n) ↔ ¬ C.arm n o ∧ ¬ C.arm n x ∧ C.arm n y := by
    simp only [B,C.mem_away_nonright ho,C.mem_away_nonright ((C.flip_right x).mp hx).1,
      C.mem_away_nonright hy,not_not]
  simp only [event]
  exact C.boundary_countMass_le_partition_mul K ho hx hy

end
end PaperA.Ising.Folded.FoldedCutGeometry
-/
-- P1 END PaperA.IsingFoldedBoundaryEstimate

-- P1 SOURCE PaperA.IsingFoldedClosedRegion block
/-
module

public import PaperA.IsingFoldedCountTransport

/-! Closed regions of a reflected positive current. The hypotheses on
the graph distinguish the fixed plane and the two reflected halves. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.Folded

noncomputable section
open scoped Classical
open PaperA.FK PaperA.Ising PaperA.Relay.Current

variable {V E : Type*} [Fintype V] [Fintype E]

structure FoldedCutGeometry (G : Graph V E) where
  reflection : GraphRelabel G G
  half : Finset E
  plane : Finset V
  right : V → Prop
  vertex_inv : Function.Involutive reflection.vertex
  edge_inv : Function.Involutive reflection.edge
  fixes_plane : ∀ v ∈ plane, reflection.vertex v = v
  flip_right : ∀ v, right (reflection.vertex v) ↔ ¬ right v ∧ v ∉ plane
  half_nonright : ∀ e ∈ half, ¬ right (G.src e) ∧ ¬ right (G.dst e)
  exterior_plane : ∀ e, e ∉ half → reflection.edge e ∉ half → G.src e ∈ plane ∧ G.dst e ∈ plane
  half_disjoint : Disjoint half (half.map reflection.edge.toEmbedding)
  right_side : FoldedRightSide (restrictedGraph G half) reflection.vertex.toEmbedding
    (restrictedGraph G (exteriorBonds half reflection.edge)) plane right

namespace FoldedCutGeometry

variable {G : Graph V E} (C : FoldedCutGeometry G)

abbrev leftGraph := restrictedGraph G C.half
abbrev totals (n : E → ℕ) := reflectedPairTotals C.half C.reflection.edge n
abbrev positiveSupport (n : E → ℕ) := commonPositive (C.totals n) Finset.univ Finset.univ
abbrev arm (n : E → ℕ) (u : V) := foldedPositiveArm C.leftGraph C.plane (C.totals n) u

def away (n : E → ℕ) : Finset V :=
  Finset.univ.filter fun v => ¬ C.arm n v ∧ ¬ C.arm n (C.reflection.vertex v)

def cluster (n : E → ℕ) (o : V) : Finset V :=
  Finset.univ.filter fun v => Reach C.leftGraph (C.positiveSupport n) o v ∨
    Reach C.leftGraph (C.positiveSupport n) o (C.reflection.vertex v)

@[simp] theorem mem_away {n : E → ℕ} {v : V} :
    v ∈ C.away n ↔ ¬ C.arm n v ∧ ¬ C.arm n (C.reflection.vertex v) := by simp [away]

@[simp] theorem mem_cluster {n : E → ℕ} {o v : V} :
    v ∈ C.cluster n o ↔ Reach C.leftGraph (C.positiveSupport n) o v ∨
      Reach C.leftGraph (C.positiveSupport n) o (C.reflection.vertex v) := by simp [cluster]

theorem away_reflect (n : E → ℕ) (v : V) : C.reflection.vertex v ∈ C.away n ↔ v ∈ C.away n := by
  simp only [mem_away,C.vertex_inv v]
  exact and_comm

theorem cluster_reflect (n : E → ℕ) (o v : V) :
    C.reflection.vertex v ∈ C.cluster n o ↔ v ∈ C.cluster n o := by
  simp only [mem_cluster,C.vertex_inv v]
  exact or_comm

theorem away_disjoint_plane (n : E → ℕ) : Disjoint (C.away n) C.plane :=
  Finset.disjoint_left.mpr fun v hv hp => (C.mem_away.mp hv).1 ⟨v,hp,.refl⟩

theorem cluster_disjoint_plane {n : E → ℕ} {o : V} (h : ¬ C.arm n o) : Disjoint (C.cluster n o) C.plane := by
  apply Finset.disjoint_left.mpr
  intro v hv hp
  have hit := C.mem_cluster.mp hv
  rw [C.fixes_plane v hp] at hit
  exact h ⟨v,hp,hit.elim id id⟩

theorem center_mem_cluster (n : E → ℕ) (o : V) : o ∈ C.cluster n o := C.mem_cluster.mpr (Or.inl .refl)

theorem noArm_of_cluster_disjoint {n : E → ℕ} {o : V}
    (h : Disjoint (C.cluster n o) C.plane) : ¬ C.arm n o := by
  rintro ⟨v,hv,path⟩
  exact Finset.disjoint_left.mp h (C.mem_cluster.mpr (Or.inl path)) hv

private theorem foldedReach_nonright {n : E → ℕ} {o v : V} (ho : ¬ C.right o)
    (path : Reach C.leftGraph (C.positiveSupport n) o v) : ¬ C.right v := by
  induction path with
  | refl => exact ho
  | tail _ step _ =>
    obtain ⟨e,_,h⟩ := step
    rcases h with ⟨_,he⟩ | ⟨he,_⟩
    · exact he ▸ (C.half_nonright e.val e.property).2
    · exact he ▸ (C.half_nonright e.val e.property).1

private theorem right_noArm {n : E → ℕ} {v : V} (hv : C.right v) : ¬ C.arm n v := by
  rintro ⟨w,hw,path⟩
  have stay (z : V) (p : Reach C.leftGraph (C.positiveSupport n) v z) : z = v := by
    induction p with
    | refl => rfl
    | tail _ step eq =>
      obtain ⟨e,_,ends⟩ := step
      rcases ends with ⟨a,_⟩ | ⟨_,a⟩
      · exact ((C.half_nonright e.val e.property).1 ((a.trans eq).symm ▸ hv)).elim
      · exact ((C.half_nonright e.val e.property).2 ((a.trans eq).symm ▸ hv)).elim
  have hp : v ∈ C.plane := stay w path ▸ hw
  have hr : C.right (C.reflection.vertex v) := by rwa [C.fixes_plane v hp]
  have no := (C.flip_right v).mp hr
  exact no.1 hv

theorem mem_away_nonright {n : E → ℕ} {v : V} (hv : ¬ C.right v) :
    v ∈ C.away n ↔ ¬ C.arm n v := by
  rw [mem_away]
  refine ⟨And.left,fun h => ⟨h,C.right_noArm ((C.flip_right v).mpr ⟨hv,?_⟩)⟩⟩
  exact fun hp => h ⟨v,hp,.refl⟩

theorem mem_cluster_nonright {n : E → ℕ} {o v : V} (ho : ¬ C.right o) (hv : ¬ C.right v) :
    v ∈ C.cluster n o ↔ Reach C.leftGraph (C.positiveSupport n) o v := by
  rw [mem_cluster]
  refine ⟨fun h => h.elim id ?_,Or.inl⟩
  intro path
  have hr := C.foldedReach_nonright ho path
  have hp : v ∈ C.plane := Classical.byContradiction fun hp => hr ((C.flip_right v).mpr ⟨hv,hp⟩)
  rwa [C.fixes_plane v hp] at path

private theorem mem_internal (S : Finset V) (e : E) :
    e ∈ internalEdges G S ↔ G.src e ∈ S ∧ G.dst e ∈ S := by simp [internalEdges]

theorem internal_reflect (S : Finset V) (mirrorS : ∀ v, C.reflection.vertex v ∈ S ↔ v ∈ S) (e : E) :
    C.reflection.edge e ∈ internalEdges G S ↔ e ∈ internalEdges G S := by
  rw [mem_internal,mem_internal]
  rcases C.reflection.ends e with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> rw [h₁,h₂,mirrorS,mirrorS]
  exact and_comm

theorem closed_of_left (S : Finset V) (n : E → ℕ)
    (mirrorS : ∀ v, C.reflection.vertex v ∈ S ↔ v ∈ S) (disj : Disjoint S C.plane)
    (left : ∀ e : C.half, 0 < C.totals n e → (G.src e.val ∈ S ↔ G.dst e.val ∈ S)) :
    Supported (internalEdges G S ∪ internalEdges G (Finset.univ \ S)) n := by
  intro e he
  by_contra zero
  have pos : 0 < n e := Nat.pos_of_ne_zero zero
  have same : G.src e ∈ S ↔ G.dst e ∈ S := by
    by_cases h : e ∈ C.half
    · exact left ⟨e,h⟩ (by change 0 < n e + n (C.reflection.edge e); omega)
    by_cases h' : C.reflection.edge e ∈ C.half
    · have hp : 0 < C.totals n ⟨C.reflection.edge e,h'⟩ := by
        change 0 < n (C.reflection.edge e) + n (C.reflection.edge (C.reflection.edge e))
        rw [C.edge_inv e]
        omega
      have rel := left ⟨C.reflection.edge e,h'⟩ hp
      rcases C.reflection.ends e with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a,b,mirrorS,mirrorS] at rel
      · exact rel
      · exact rel.symm
    have plane := C.exterior_plane e h h'
    exact iff_of_false (fun h => Finset.disjoint_left.mp disj h plane.1)
      (fun h => Finset.disjoint_left.mp disj h plane.2)
  apply he
  by_cases src : G.src e ∈ S
  · exact Finset.mem_union.mpr (Or.inl ((mem_internal S e).mpr ⟨src,same.mp src⟩))
  · have dst : G.dst e ∉ S := fun h => src (same.mpr h)
    exact Finset.mem_union.mpr (Or.inr ((mem_internal (Finset.univ \ S) e).mpr
      ⟨by simp [src],by simp [dst]⟩))

private theorem left_step (n : E → ℕ) (e : C.half) (pos : 0 < C.totals n e) :
    Step C.leftGraph (C.positiveSupport n) (G.src e.val) (G.dst e.val) :=
  ⟨e,by simp [commonPositive,pos],Or.inl ⟨rfl,rfl⟩⟩

theorem away_closed (n : E → ℕ) :
    Supported (internalEdges G (C.away n) ∪ internalEdges G (Finset.univ \ C.away n)) n := by
  apply C.closed_of_left _ n (C.away_reflect n) (C.away_disjoint_plane n)
  intro e he
  let step := C.left_step n e he
  have bounds := C.half_nonright e.val e.property
  rw [C.mem_away_nonright bounds.1,C.mem_away_nonright bounds.2]
  apply not_congr
  constructor
  · rintro ⟨v,hv,path⟩
    exact ⟨v,hv,(Relation.ReflTransGen.single (step_symm _ _ step)).trans path⟩
  · rintro ⟨v,hv,path⟩
    exact ⟨v,hv,(Relation.ReflTransGen.single step).trans path⟩

theorem cluster_closed {n : E → ℕ} {o : V} (ho : ¬ C.right o) (h : ¬ C.arm n o) :
    Supported (internalEdges G (C.cluster n o) ∪ internalEdges G (Finset.univ \ C.cluster n o)) n := by
  apply C.closed_of_left _ n (C.cluster_reflect n o) (C.cluster_disjoint_plane h)
  intro e he
  let step := C.left_step n e he
  have bounds := C.half_nonright e.val e.property
  rw [C.mem_cluster_nonright ho bounds.1,C.mem_cluster_nonright ho bounds.2]
  exact ⟨fun h => h.tail step,fun h => h.tail (step_symm _ _ step)⟩

private theorem sameRegion_of_occupied (S : Finset V) {n : E → ℕ}
    (closed : Supported (internalEdges G S ∪ internalEdges G (Finset.univ \ S)) n)
    {e : E} (pos : 0 < n e) : G.src e ∈ S ↔ G.dst e ∈ S := by
  have he : e ∈ internalEdges G S ∪ internalEdges G (Finset.univ \ S) :=
    Classical.byContradiction fun h => pos.ne' (closed e h)
  rcases Finset.mem_union.mp he with hi | hj
  · have ends := (mem_internal S e).mp hi
    exact iff_of_true ends.1 ends.2
  · have ends := (mem_internal (Finset.univ \ S) e).mp hj
    exact iff_of_false (Finset.mem_sdiff.mp ends.1).2 (Finset.mem_sdiff.mp ends.2).2

private theorem sameRegion_of_folded (S : Finset V)
    (mirrorS : ∀ v, C.reflection.vertex v ∈ S ↔ v ∈ S) {n : E → ℕ}
    (closed : Supported (internalEdges G S ∪ internalEdges G (Finset.univ \ S)) n)
    (e : C.half) (pos : 0 < C.totals n e) : G.src e.val ∈ S ↔ G.dst e.val ∈ S := by
  have pairPos : 0 < n e.val ∨ 0 < n (C.reflection.edge e.val) := by
    change 0 < n e.val + n (C.reflection.edge e.val) at pos
    omega
  rcases pairPos with left | right
  · exact sameRegion_of_occupied S closed left
  · have ends := sameRegion_of_occupied S closed right
    rcases C.reflection.ends e.val with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a,b,mirrorS,mirrorS] at ends
    · exact ends
    · exact ends.symm

private theorem step_sameRegion (S : Finset V)
    (mirrorS : ∀ v, C.reflection.vertex v ∈ S ↔ v ∈ S) {n : E → ℕ}
    (closed : Supported (internalEdges G S ∪ internalEdges G (Finset.univ \ S)) n)
    {u v : V} (step : Step C.leftGraph (C.positiveSupport n) u v) : u ∈ S ↔ v ∈ S := by
  obtain ⟨e,he,ends⟩ := step
  have same := C.sameRegion_of_folded S mirrorS closed e (Finset.mem_filter.mp he).2
  rcases ends with ⟨a,b⟩ | ⟨a,b⟩
  · change G.src e.val = u at a
    change G.dst e.val = v at b
    rwa [a,b] at same
  · change G.src e.val = v at a
    change G.dst e.val = u at b
    rw [a,b] at same
    exact same.symm

theorem reach_sameRegion (S : Finset V) (mirrorS : ∀ v, C.reflection.vertex v ∈ S ↔ v ∈ S)
    {n : E → ℕ} (closed : Supported (internalEdges G S ∪ internalEdges G (Finset.univ \ S)) n)
    {u v : V} (p : Reach C.leftGraph (C.positiveSupport n) u v) : u ∈ S ↔ v ∈ S := by
  induction p with
  | refl => rfl
  | tail _ step ih => exact ih.trans (C.step_sameRegion S mirrorS closed step)

theorem connected_sources_mem_closed (S : Finset V) {n : E → ℕ}
    (closed : Supported (internalEdges G S ∪ internalEdges G (Finset.univ \ S)) n)
    {o x : V} (ho : o ∈ S) (charge : multiplicityBoundary G n = twoSource o x) : x ∈ S := by
  have path : Reach G (parity n) o x := reach_of_boundary ((boundary_parity G n).trans charge)
  clear charge
  induction path with
  | refl => exact ho
  | tail _ step ih =>
    obtain ⟨e,he,ends⟩ := step
    have odd := mem_parity.mp he
    have same := sameRegion_of_occupied S closed (show 0 < n e by omega)
    rcases ends with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a,b] at same
    · exact same.mp ih
    · exact same.mpr ih

theorem noArm_of_mem_closed (S : Finset V) (mirrorS : ∀ v, C.reflection.vertex v ∈ S ↔ v ∈ S)
    (disj : Disjoint S C.plane) {n : E → ℕ}
    (closed : Supported (internalEdges G S ∪ internalEdges G (Finset.univ \ S)) n)
    {u : V} (hu : u ∈ S) : ¬ C.arm n u := by
  rintro ⟨v,hv,path⟩
  exact Finset.disjoint_left.mp disj ((C.reach_sameRegion S mirrorS closed path).mp hu) hv

private theorem reach_restrictInside (S : Finset V)
    (mirrorS : ∀ v, C.reflection.vertex v ∈ S ↔ v ∈ S) {n : E → ℕ}
    (closed : Supported (internalEdges G S ∪ internalEdges G (Finset.univ \ S)) n)
    {u v : V} (hu : u ∈ S) :
    Reach C.leftGraph (C.positiveSupport (restrictCounts (internalEdges G S) n)) u v ↔
      Reach C.leftGraph (C.positiveSupport n) u v := by
  let I := internalEdges G S
  constructor
  · apply reach_mono _
    intro e he
    have le (f : E) : restrictCounts I n f ≤ n f := by unfold restrictCounts; split <;> omega
    have pair : C.totals (restrictCounts I n) e ≤ C.totals n e := Nat.add_le_add (le _) (le _)
    have pos := (Finset.mem_filter.mp he).2.trans_le pair
    simpa [commonPositive] using pos
  · intro p
    induction p with
    | refl => rfl
    | @tail a b head step ih =>
      have ha := (C.reach_sameRegion S mirrorS closed head).mp hu
      have hb := (C.step_sameRegion S mirrorS closed step).mp ha
      obtain ⟨e,he,ends⟩ := step
      have inside : e.val ∈ I := by
        apply (mem_internal S _).mpr
        rcases ends with ⟨a,b⟩ | ⟨a,b⟩
        · exact ⟨a.symm ▸ ha,b.symm ▸ hb⟩
        · exact ⟨a.symm ▸ hb,b.symm ▸ ha⟩
      have reflected : C.reflection.edge e.val ∈ I := (C.internal_reflect S mirrorS e.val).mpr inside
      have eq : C.totals (restrictCounts I n) e = C.totals n e := by
        change restrictCounts I n e.val + restrictCounts I n (C.reflection.edge e.val) =
          n e.val + n (C.reflection.edge e.val)
        simp only [restrictCounts,ite_eq_left inside,ite_eq_left reflected]
      have hp : 0 < C.totals (restrictCounts I n) e := eq.symm ▸ (Finset.mem_filter.mp he).2
      have member : e ∈ C.positiveSupport (restrictCounts I n) := Finset.mem_filter.mpr ⟨by simp,hp⟩
      exact ih.tail ⟨e,member,ends⟩

theorem cluster_restrictInside (S : Finset V) (mirrorS : ∀ v, C.reflection.vertex v ∈ S ↔ v ∈ S)
    {n : E → ℕ} (closed : Supported (internalEdges G S ∪ internalEdges G (Finset.univ \ S)) n)
    {o : V} (ho : o ∈ S) : C.cluster (restrictCounts (internalEdges G S) n) o = C.cluster n o := by
  ext v
  simp only [mem_cluster,C.reach_restrictInside S mirrorS closed ho]

theorem arm_restrictOutside (S : Finset V) (mirrorS : ∀ v, C.reflection.vertex v ∈ S ↔ v ∈ S)
    (disj : Disjoint S C.plane) {n : E → ℕ}
    (closed : Supported (internalEdges G S ∪ internalEdges G (Finset.univ \ S)) n) (u : V) :
    C.arm (restrictCounts (internalEdges G (Finset.univ \ S)) n) u ↔ C.arm n u := by
  let T := Finset.univ \ S
  let n' := restrictCounts (internalEdges G T) n
  have mirrorT (v : V) : C.reflection.vertex v ∈ T ↔ v ∈ T := by simpa [T] using not_congr (mirrorS v)
  have closedT : Supported (internalEdges G T ∪ internalEdges G (Finset.univ \ T)) n := by
    rwa [show Finset.univ \ T = S by ext v; simp [T],Finset.union_comm]
  by_cases ht : u ∈ T
  · exact ⟨fun ⟨v,hv,path⟩ => ⟨v,hv,(C.reach_restrictInside T mirrorT closedT ht).mp path⟩,
      fun ⟨v,hv,path⟩ => ⟨v,hv,(C.reach_restrictInside T mirrorT closedT ht).mpr path⟩⟩
  have hs : u ∈ S := by simpa [T] using ht
  have closed' : Supported (internalEdges G S ∪ internalEdges G T) n' := by
    intro e he
    have outside : e ∉ internalEdges G T := fun h => he (Finset.mem_union_right _ h)
    exact ite_eq_right outside
  exact iff_of_false (C.noArm_of_mem_closed S mirrorS disj closed' hs) (C.noArm_of_mem_closed S mirrorS disj closed hs)

theorem away_restrictOutside (S : Finset V) (mirrorS : ∀ v, C.reflection.vertex v ∈ S ↔ v ∈ S)
    (disj : Disjoint S C.plane) {n : E → ℕ}
    (closed : Supported (internalEdges G S ∪ internalEdges G (Finset.univ \ S)) n) :
    C.away (restrictCounts (internalEdges G (Finset.univ \ S)) n) = C.away n := by
  ext v
  simp only [mem_away,C.arm_restrictOutside S mirrorS disj closed]

end FoldedCutGeometry
end
end PaperA.Ising.Folded
-/
-- P1 END PaperA.IsingFoldedClosedRegion

-- P1 SOURCE PaperA.IsingFoldedCountTransport block
/-
module

public import PaperA.IsingFoldedSourceCancellation
public import PaperA.IsingCurrentClosedCutFactorization

/-! Transport the positive folded event to the original graph and
normalize the source partitions in the Ising law. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.Folded

noncomputable section
open scoped Classical BigOperators ENNReal NNReal
open PaperA.FK PaperA.Ising PaperA.Relay.Current

variable {V E : Type*} [Fintype V] [Fintype E]

/-- At each edge of the first half, add its multiplicity and that of
its reflected partner in the original current. -/
def reflectedPairTotals (P : Finset E) (m : Equiv.Perm E) (n : E → ℕ) : P → ℕ :=
  fun e => n e.val+n (m e.val)

def reflectedCountMass (G : Graph V E) (P : Finset E) (m : Equiv.Perm E)
    (K : ℝ≥0) (a : Bits V) (A : (P → ℕ) → Prop) : ℝ≥0∞ :=
  ∑' n : CurrentOn G Finset.univ a,
    if A (reflectedPairTotals P m n.val) then currentWeight (fun _ => K) n.val else 0

private theorem parity_comp_pair (P : Finset E) (m : Equiv.Perm E)
    (h : Disjoint P (P.map m.toEmbedding)) (n : E → ℕ) :
    (parity (n ∘ pairedEdgesEquiv P m h)).map (pairedEdgesEquiv P m h).toEmbedding = parity n := by
  ext e
  rw [Finset.mem_map_equiv,mem_parity,mem_parity]
  change n ((pairedEdgesEquiv P m h) ((pairedEdgesEquiv P m h).symm e)) % 2 = 1 ↔ n e % 2 = 1
  rw [Equiv.apply_symm_apply]

private def pairedCurrentEquiv (G : Graph V E) (P : Finset E) (m : GraphRelabel G G)
    (h : Disjoint P (P.map m.edge.toEmbedding)) (a : Bits V) :
    CurrentOn G Finset.univ a ≃
      CurrentOn (assembledGraph (restrictedGraph G P) m.vertex.toEmbedding
        (restrictedGraph G (exteriorBonds P m.edge))) Finset.univ a where
  toFun n := ⟨n.val ∘ pairedEdgesEquiv P m.edge h,(fun e he => (he (Finset.mem_univ e)).elim),by
    let i := pairedGraphRelabel G P m h
    have facts := (i.boundary_map_iff (parity (n.val ∘ pairedEdgesEquiv P m.edge h)) a)
    have full : (incident G).mulVecLin (edgeBits (parity n.val)) = a :=
      (boundary_parity G n.val).trans n.property.2
    rw [show i.edge = pairedEdgesEquiv P m.edge h from rfl,parity_comp_pair] at facts
    rw [← boundary_parity]
    exact facts.mp full⟩
  invFun n := ⟨n.val ∘ (pairedEdgesEquiv P m.edge h).symm,(fun e he => (he (Finset.mem_univ e)).elim),by
    let i := pairedGraphRelabel G P m h
    have roundTrip : (n.val ∘ (pairedEdgesEquiv P m.edge h).symm) ∘ pairedEdgesEquiv P m.edge h = n.val := by
      funext e
      simp only [Function.comp_apply,Equiv.symm_apply_apply]
    have facts := (i.boundary_map_iff
      (parity ((n.val ∘ (pairedEdgesEquiv P m.edge h).symm) ∘ pairedEdgesEquiv P m.edge h)) a)
    rw [show i.edge = pairedEdgesEquiv P m.edge h from rfl,parity_comp_pair,roundTrip] at facts
    rw [← boundary_parity]
    exact facts.mpr ((boundary_parity _ n.val).trans n.property.2)⟩
  left_inv n := Subtype.ext (funext fun e => by simp only [Function.comp_apply,Equiv.apply_symm_apply])
  right_inv n := Subtype.ext (funext fun e => by simp only [Function.comp_apply,Equiv.symm_apply_apply])

/-- The event and the integer-current weights are both carried by the
actual original bond indexing. -/
theorem reflectedCountMass_eq_assembled (G : Graph V E) (P : Finset E)
    (m : GraphRelabel G G) (h : Disjoint P (P.map m.edge.toEmbedding))
    (K : ℝ≥0) (a : Bits V) (A : (P → ℕ) → Prop) :
    reflectedCountMass G P m.edge K a A =
      assembledFoldedCountMass (restrictedGraph G P) m.vertex.toEmbedding
        (restrictedGraph G (exteriorBonds P m.edge)) (fun _ => K) (fun _ => K) a A := by
  unfold reflectedCountMass assembledFoldedCountMass
  rw [← (pairedCurrentEquiv G P m h a).tsum_eq]
  apply tsum_congr
  intro n
  have count : assembledFoldedTotals ((pairedCurrentEquiv G P m h a) n).val =
      reflectedPairTotals P m.edge n.val := rfl
  have weight : currentWeight
      (assembledCoupling (fun _ : P => K) (fun _ : exteriorBonds P m.edge => K))
      ((pairedCurrentEquiv G P m h a) n).val = currentWeight (fun _ => K) n.val := by
    have const : assembledCoupling (fun _ : P => K) (fun _ : exteriorBonds P m.edge => K) =
        fun _ => K := by funext e; rcases e with (e | e | e) <;> rfl
    simp only [const,currentWeight,totalWeight,pairedCurrentEquiv]
    exact Equiv.prod_comp (pairedEdgesEquiv P m.edge h)
      (fun e : E => (K : ℝ≥0∞) ^ n.val e / ↑(n.val e).factorial)
  rw [count,weight]

/-- Transport the folded event with any coupling constant on each of
the paired edge orbits. Exterior edges retain their own couplings. -/
theorem symmetricCountEventMass_eq_assembled (G : Graph V E) (P : Finset E)
    (m : GraphRelabel G G) (h : Disjoint P (P.map m.edge.toEmbedding))
    (K : E → ℝ≥0) (symmetric : ∀ e ∈ P, K (m.edge e) = K e)
    (a : Bits V) (A : (P → ℕ) → Prop) :
    currentCountEventMass G Finset.univ K a (fun n => A (reflectedPairTotals P m.edge n)) =
      assembledFoldedCountMass (restrictedGraph G P) m.vertex.toEmbedding
        (restrictedGraph G (exteriorBonds P m.edge)) (fun e => K e.val) (fun e => K e.val) a A := by
  let F := exteriorBonds P m.edge
  let j := pairedEdgesEquiv P m.edge h
  have couplings (e : AssembledEdges P F) :
      assembledCoupling (fun e : P => K e.val) (fun e : F => K e.val) e = K (j e) := by
    rcases e with (e | e | e)
    · rfl
    · exact (symmetric e.val e.property).symm
    · rfl
  unfold currentCountEventMass assembledFoldedCountMass
  rw [← (pairedCurrentEquiv G P m h a).tsum_eq]
  apply tsum_congr
  intro n
  have count : assembledFoldedTotals ((pairedCurrentEquiv G P m h a) n).val =
      reflectedPairTotals P m.edge n.val := rfl
  have weight : currentWeight
      (assembledCoupling (fun e : P => K e.val) (fun e : F => K e.val))
      ((pairedCurrentEquiv G P m h a) n).val = currentWeight K n.val := by
    unfold currentWeight totalWeight
    simp only [couplings,pairedCurrentEquiv,Function.comp_apply]
    exact Equiv.prod_comp j (fun e : E => (K e : ℝ≥0∞) ^ n.val e / ↑(n.val e).factorial)
  by_cases hA : A (reflectedPairTotals P m.edge n.val)
  · have yes : A (assembledFoldedTotals ((pairedCurrentEquiv G P m h a) n).val) := count.symm ▸ hA
    simpa only [ite_eq_left hA,ite_eq_left yes] using weight.symm
  · have no : ¬ A (assembledFoldedTotals ((pairedCurrentEquiv G P m h a) n).val) := count.symm ▸ hA
    simp only [ite_eq_right hA,ite_eq_right no]

/-- On a reflection-invariant weighted graph, the sourceless mass
with a positive arm equals the reflected two-source partition. -/
theorem symmetricCountEventMass_arm_eq_partition (G : Graph V E) (P : Finset E)
    (m : GraphRelabel G G) (h : Disjoint P (P.map m.edge.toEmbedding))
    (plane : Finset V) (hplane : ∀ v ∈ plane, m.vertex v = v) (right : V → Prop)
    (side : FoldedRightSide (restrictedGraph G P) m.vertex.toEmbedding
      (restrictedGraph G (exteriorBonds P m.edge)) plane right)
    (K : E → ℝ≥0) (symmetric : ∀ e ∈ P, K (m.edge e) = K e)
    (u : V) (hu : ¬ right u) (hr : right (m.vertex u)) :
    currentCountEventMass G Finset.univ K 0
      (fun n => foldedPositiveArm (restrictedGraph G P) plane (reflectedPairTotals P m.edge n) u) =
      currentPartition G Finset.univ K (twoSource u (m.vertex u)) := by
  let L := restrictedGraph G P
  let F := restrictedGraph G (exteriorBonds P m.edge)
  let A (q : P → ℕ) := foldedPositiveArm L plane q u
  rw [symmetricCountEventMass_eq_assembled G P m h K symmetric 0 A]
  have changeSources := assembledFoldedCountMass_switch L m.vertex.toEmbedding F plane hplane
    (fun e => K e.val) (fun e => K e.val) 0 u A (fun _ ha => ha)
  rw [zero_add] at changeSources
  have full : assembledFoldedCountMass L m.vertex.toEmbedding F
      (fun e => K e.val) (fun e => K e.val) (twoSource u (m.vertex u)) A =
      assembledFoldedCountMass L m.vertex.toEmbedding F
        (fun e => K e.val) (fun e => K e.val) (twoSource u (m.vertex u)) (fun _ => True) := by
    unfold assembledFoldedCountMass
    apply tsum_congr
    intro n
    have arm := foldedPositiveArm_of_reflected_sources L m.vertex.toEmbedding F plane hplane right side
      hu hr n.val n.property.2
    have arm' : A (assembledFoldedTotals n.val) := arm
    simp only [ite_eq_left arm',ite_true]
  have reindex := symmetricCountEventMass_eq_assembled G P m h K symmetric
    (twoSource u (m.vertex u)) (fun _ => True)
  have part : currentCountEventMass G Finset.univ K (twoSource u (m.vertex u)) (fun _ => True) =
      currentPartition G Finset.univ K (twoSource u (m.vertex u)) := by
    simp only [currentCountEventMass,currentPartition,ite_true]
  exact changeSources.trans (full.trans (reindex.symm.trans part))

private theorem reflectedCountMass_true (G : Graph V E) (P : Finset E) (m : Equiv.Perm E)
    (K : ℝ≥0) (a : Bits V) :
    reflectedCountMass G P m K a (fun _ => True) = currentPartition G Finset.univ (fun _ => K) a := by
  simp only [reflectedCountMass,currentPartition,ite_true]

theorem reflectedCountMass_noArm_twoSource (G : Graph V E) (P : Finset E)
    (m : GraphRelabel G G) (h : Disjoint P (P.map m.edge.toEmbedding))
    (plane : Finset V) (hplane : ∀ v ∈ plane, m.vertex v = v)
    (right : V → Prop)
    (side : FoldedRightSide (restrictedGraph G P) m.vertex.toEmbedding
      (restrictedGraph G (exteriorBonds P m.edge)) plane right)
    (K : ℝ≥0) {o x : V} (ho : ¬ right o) (hx : right (m.vertex x)) :
    reflectedCountMass G P m.edge K (twoSource o x)
      (fun q => ¬ foldedPositiveArm (restrictedGraph G P) plane q x) +
        currentPartition G Finset.univ (fun _ => K) (twoSource o (m.vertex x)) =
      currentPartition G Finset.univ (fun _ => K) (twoSource o x) := by
  have partition (a : Bits V) :
      currentPartition G Finset.univ (fun _ => K) a =
        currentPartition (assembledGraph (restrictedGraph G P) m.vertex.toEmbedding
          (restrictedGraph G (exteriorBonds P m.edge))) Finset.univ
          (assembledCoupling (fun _ => K) (fun _ => K)) a := by
    rw [← reflectedCountMass_true G P m.edge K a,reflectedCountMass_eq_assembled G P m h]
    simp only [assembledFoldedCountMass,currentPartition,ite_true]
  rw [reflectedCountMass_eq_assembled G P m h,partition,partition]
  exact assembledFoldedCountMass_noArm_twoSource
    (restrictedGraph G P) m.vertex.toEmbedding (restrictedGraph G (exteriorBonds P m.edge))
    plane hplane right side (fun _ => K) (fun _ => K) ho hx

/-- All source partitions have the same finite positive normalization
factor between the integer-current and high-temperature expansions. -/
theorem currentPartition_univ_eq_cosh_sourceSum (G : Graph V E) (K : E → ℝ≥0) (a : Bits V) :
    currentPartition G Finset.univ K a =
      ENNReal.ofReal ((∏ e, Real.cosh (K e)) * sourceSum G (fun e => Real.tanh (K e)) a) := by
  let x (e : E) := Real.tanh (K e)
  have mask : maskedTanh Finset.univ K = x := by funext e; simp [maskedTanh,x]
  have hx (e : E) : 0 ≤ x e := mask ▸ maskedTanh_nonneg Finset.univ K e
  have zNonneg : 0 ≤ sourceSum G x a := by
    unfold sourceSum
    apply Finset.sum_nonneg
    intro A _
    split
    · exact Finset.prod_nonneg (fun e _ => hx e)
    · exact le_rfl
  have eq : currentPartition G Finset.univ K a =
      currentEventMass G Finset.univ K a (fun _ => True) := by
    simp only [currentEventMass,currentPartition,ite_true]
  rw [eq,currentEventMass_eq_paritySubgraphMass,paritySubgraphMass,mask]
  have cosh : coshFactor Finset.univ K = ENNReal.ofReal (∏ e, Real.cosh (K e)) :=
    (ofReal_finset_prod _ _ (fun _ => (Real.cosh_pos _).le)).symm
  rw [cosh,ENNReal.ofReal_mul (Finset.prod_nonneg (fun _ _ => (Real.cosh_pos _).le))]
  congr 1
  unfold sourceSum
  rw [ENNReal.ofReal_sum_of_nonneg (fun A _ => by split <;>
    first | exact Finset.prod_nonneg (fun e _ => hx e) | exact le_rfl)]
  apply Finset.sum_congr rfl
  intro A _
  by_cases h : (incident G).mulVecLin (edgeBits A) = a
  · simp only [h,and_true,ite_true]
    rfl
  · simp only [h,false_and,ite_false,ENNReal.ofReal_zero]

private theorem currentPartition_univ_toReal (G : Graph V E) (K : E → ℝ≥0) (a : Bits V) :
    (currentPartition G Finset.univ K a).toReal =
      (∏ e, Real.cosh (K e)) * sourceSum G (fun e => Real.tanh (K e)) a := by
  rw [currentPartition_univ_eq_cosh_sourceSum,ENNReal.toReal_ofReal]
  apply mul_nonneg (Finset.prod_nonneg (fun _ _ => (Real.cosh_pos _).le))
  unfold sourceSum
  apply Finset.sum_nonneg
  intro A _
  split
  · exact Finset.prod_nonneg (fun e _ => by
      simpa only [maskedTanh,Finset.mem_univ,ite_true] using maskedTanh_nonneg Finset.univ K e)
  · exact le_rfl

/-- The no-arm two-source mass, in units of the sourceless partition,
is exactly the difference of the original and reflected correlations. -/
theorem reflectedCountMass_noArm_eq_correlation_sub (G : Graph V E) (P : Finset E)
    (m : GraphRelabel G G) (h : Disjoint P (P.map m.edge.toEmbedding))
    (plane : Finset V) (hplane : ∀ v ∈ plane, m.vertex v = v) (right : V → Prop)
    (side : FoldedRightSide (restrictedGraph G P) m.vertex.toEmbedding
      (restrictedGraph G (exteriorBonds P m.edge)) plane right)
    (K : ℝ≥0) {o x : V} (ho : ¬ right o) (hx : right (m.vertex x)) :
    (reflectedCountMass G P m.edge K (twoSource o x)
      (fun q => ¬ foldedPositiveArm (restrictedGraph G P) plane q x)).toReal /
        (currentPartition G Finset.univ (fun _ => K) 0).toReal =
      isingCorrelation G (fun _ => (K : ℝ)) o x -
        isingCorrelation G (fun _ => (K : ℝ)) o (m.vertex x) := by
  let M := reflectedCountMass G P m.edge K (twoSource o x)
      (fun q => ¬ foldedPositiveArm (restrictedGraph G P) plane q x)
  let Z (a : Bits V) := currentPartition G Finset.univ (fun _ => K) a
  let X := fun _ : E => Real.tanh (K : ℝ)
  let P0 := ∏ _e : E, Real.cosh (K : ℝ)
  have pPos : 0 < P0 := Finset.prod_pos fun _ _ => Real.cosh_pos _
  have xNonneg (e : E) : 0 ≤ X e := by
    simpa only [X,maskedTanh,Finset.mem_univ,ite_true] using maskedTanh_nonneg Finset.univ (fun _ => K) e
  have zPos := sourceSum_zero_pos G X xNonneg
  have finite (a : Bits V) : Z a ≠ ⊤ := by
    unfold Z
    rw [currentPartition_univ_eq_cosh_sourceSum]
    exact ENNReal.ofReal_ne_top
  have eq : M + Z (twoSource o (m.vertex x)) = Z (twoSource o x) :=
    reflectedCountMass_noArm_twoSource G P m h plane hplane right side K ho hx
  have mFinite : M ≠ ⊤ :=
    ne_top_of_le_ne_top (finite _) (le_add_right le_rfl |>.trans_eq eq)
  have eqR := congrArg ENNReal.toReal eq
  rw [ENNReal.toReal_add mFinite (finite _)] at eqR
  change M.toReal/(Z 0).toReal = _
  have ratio (a : Bits V) : (Z a).toReal = P0*sourceSum G X a :=
    currentPartition_univ_toReal G (fun _ => K) a
  rw [ratio,ratio] at eqR
  rw [ratio,isingCorrelation_eq_source G (fun _ => (K : ℝ)) (fun _ => K.property),
    isingCorrelation_eq_source G (fun _ => (K : ℝ)) (fun _ => K.property),sourceCorrelation,sourceCorrelation]
  change M.toReal/(P0*sourceSum G X 0) =
    sourceSum G X (twoSource o x)/sourceSum G X 0 -
      sourceSum G X (twoSource o (m.vertex x))/sourceSum G X 0
  rw [← sub_div]
  apply (div_eq_div_iff (mul_pos pPos zPos).ne' zPos.ne').mpr
  rw [show M.toReal = P0*sourceSum G X (twoSource o x) -
      P0*sourceSum G X (twoSource o (m.vertex x)) by linarith only [eqR]]
  ring

end
end PaperA.Ising.Folded

-/
-- P1 END PaperA.IsingFoldedCountTransport

-- P1 SOURCE PaperA.IsingFoldedSourceCancellation block
/-
module

public import PaperA.IsingFoldedPositiveSwitch
public import PaperA.IsingFoldedGraphTransport

/-! The source-switched current must meet the reflection plane when its
two sources lie on opposite sides. This gives the correlation
difference in the reflected-current argument. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.Folded

noncomputable section
open scoped Classical BigOperators ENNReal NNReal
open PaperA.FK PaperA.Ising PaperA.Relay.Current

variable {V E F : Type*} [Fintype V] [Fintype E] [Fintype F]

/-- From a strict-side vertex, every incident bond belongs to the right
copy and its other endpoint is either still on the strict side or on
the target plane. -/
def FoldedRightSide (G : Graph V E) (r : V ↪ V) (free : Graph V F)
    (plane : Finset V) (right : V → Prop) : Prop :=
  ∀ (e : AssembledEdges E F) (v w : V),
    (((assembledGraph G r free).src e = v ∧ (assembledGraph G r free).dst e = w) ∨
     ((assembledGraph G r free).src e = w ∧ (assembledGraph G r free).dst e = v)) →
    right v → ∃ f : E, e = .inr (.inl f) ∧ (right w ∨ w ∈ plane)

private theorem right_edge_positive {n : AssembledEdges E F → ℕ} {f : E}
    (h : Sum.inr (Sum.inl f) ∈ parity n) :
    0 < assembledFoldedTotals n f := by
  have hn := mem_parity.mp h
  change 0 < n (Sum.inl f)+n (Sum.inr (Sum.inl f))
  omega

theorem foldedPositiveArm_of_leaving_right (G : Graph V E) (r : V ↪ V)
    (free : Graph V F) (plane : Finset V) (hplane : ∀ v ∈ plane, r v = v)
    (right : V → Prop) (side : FoldedRightSide G r free plane right)
    {x y : V} (hx : right (r x)) (hy : ¬ right y)
    (n : AssembledEdges E F → ℕ) (path : Reach (assembledGraph G r free) (parity n) (r x) y) :
    foldedPositiveArm G plane (assembledFoldedTotals n) x := by
  let A := commonPositive (assembledFoldedTotals n) Finset.univ Finset.univ
  have localPath (z : V) (p : Reach (assembledGraph G r free) (parity n) (r x) z) :
      (∃ w, r w = z ∧ right z ∧ Reach G A x w) ∨
        foldedPositiveArm G plane (assembledFoldedTotals n) x := by
    induction p with
    | refl => exact Or.inl ⟨x,rfl,hx,.refl⟩
    | @tail v z _ step ih =>
      rcases ih with ⟨w,hat,hs,path⟩ | har
      · obtain ⟨e,he,ends⟩ := step
        obtain ⟨f,rfl,next⟩ := side e _ _ ends hs
        have hf : f ∈ A := by
          simp [A,commonPositive,right_edge_positive he]
        have extend (q : V) (hq : r q = z) (hp : Reach G A x q) :
            (∃ w, r w = z ∧ right z ∧ Reach G A x w) ∨
              foldedPositiveArm G plane (assembledFoldedTotals n) x := by
          rcases next with hr | hplane'
          · exact Or.inl ⟨q,hq,hr,hp⟩
          · have eq : q = z := r.injective (hq.trans (hplane z hplane').symm)
            exact Or.inr ⟨z,hplane',eq ▸ hp⟩
        rcases ends with ⟨hs',hd'⟩ | ⟨hs',hd'⟩
        · change r (G.src f) = _ at hs'
          change r (G.dst f) = _ at hd'
          have eq := r.injective (hs'.trans hat.symm)
          exact extend (G.dst f) hd' (path.tail ⟨f,hf,Or.inl ⟨eq,rfl⟩⟩)
        · change r (G.src f) = _ at hs'
          change r (G.dst f) = _ at hd'
          have eq := r.injective (hd'.trans hat.symm)
          exact extend (G.src f) hs' (path.tail ⟨f,hf,Or.inr ⟨rfl,eq⟩⟩)
      · exact Or.inr har
  exact (localPath y path).elim (fun ⟨_,_,h,_⟩ => (hy h).elim) id

theorem foldedPositiveArm_of_reflected_sources (G : Graph V E) (r : V ↪ V)
    (free : Graph V F) (plane : Finset V) (hplane : ∀ v ∈ plane, r v = v)
    (right : V → Prop) (side : FoldedRightSide G r free plane right)
    {o x : V} (ho : ¬ right o) (hx : right (r x))
    (n : AssembledEdges E F → ℕ)
    (hn : multiplicityBoundary (assembledGraph G r free) n = twoSource o (r x)) :
    foldedPositiveArm G plane (assembledFoldedTotals n) x := by
  have ends : (incident (assembledGraph G r free)).mulVecLin (edgeBits (parity n)) =
      twoSource (r x) o := by
    rw [boundary_parity,hn]
    simp only [twoSource,add_comm]
  exact foldedPositiveArm_of_leaving_right G r free plane hplane right side hx ho n (reach_of_boundary ends)

/-- The exact finite reflected-source cancellation. The two-source
partition at the reflected point accounts for the complete mass
removed by requiring no folded arm. -/
theorem assembledFoldedCountMass_noArm_twoSource (G : Graph V E) (r : V ↪ V)
    (free : Graph V F) (plane : Finset V) (hplane : ∀ v ∈ plane, r v = v)
    (right : V → Prop) (side : FoldedRightSide G r free plane right)
    (K : E → ℝ≥0) (Kfree : F → ℝ≥0)
    {o x : V} (ho : ¬ right o) (hx : right (r x)) :
    assembledFoldedCountMass G r free K Kfree (twoSource o x)
        (fun q => ¬ foldedPositiveArm G plane q x) +
      currentPartition (assembledGraph G r free) Finset.univ (assembledCoupling K Kfree)
        (twoSource o (r x)) =
      currentPartition (assembledGraph G r free) Finset.univ (assembledCoupling K Kfree)
        (twoSource o x) := by
  have charge : twoSource o x + twoSource x (r x) = twoSource o (r x) := by
    unfold twoSource
    calc
      _ = (Pi.single o 1 + Pi.single (r x) 1) + (Pi.single x 1 + Pi.single x 1) := by abel
      _ = _ := by simp [ZModModule.add_self]
  have result := assembledFoldedCountMass_cancel G r free plane hplane K Kfree (twoSource o x) x
    (fun n hn => foldedPositiveArm_of_reflected_sources G r free plane hplane right side ho hx n (hn.trans charge))
  rwa [charge] at result

end
end PaperA.Ising.Folded

-/
-- P1 END PaperA.IsingFoldedSourceCancellation

-- P1 SOURCE PaperA.IsingFreeBoxDiagonalReflection block
/-
module

public import PaperA.IsingFoldedCountTransport
public import PaperA.IsingXiFreeBoxSymmetries

/-! Reflection across the site diagonal of a free lattice cube.
Swapping the two coordinates fixes the diagonal and exchanges
the bonds of the two open halves. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.FreeLatticeBox

noncomputable section
open scoped Classical ENNReal NNReal
open PaperA.Cubical PaperA.FK PaperA.Ising.Folded

variable {R : ℕ} (a b : Axis)

local instance diagonalBondDecidableEq (R : ℕ) : DecidableEq (BoxBond R) := fun _ _ => Classical.propDecidable _

def diagonalBoxRelabel (R : ℕ) (a b : Axis) : GraphRelabel (boxGraph R) (boxGraph R) :=
  permBox R (Equiv.swap a b)

private def diagonalLeft (v : BoxVertex R) : Prop := (v a).val < (v b).val
private def diagonalRight (v : BoxVertex R) : Prop := (v b).val < (v a).val
private def diagonalPlane (R : ℕ) (a b : Axis) : Finset (BoxVertex R) :=
  Finset.univ.filter fun v => (v a).val = (v b).val
private def diagonalBonds (R : ℕ) (a b : Axis) : Finset (BoxBond R) :=
  Finset.univ.filter fun e => diagonalLeft a b ((boxGraph R).src e) ∨ diagonalLeft a b ((boxGraph R).dst e)

theorem diagonalBoxRelabel_vertex (v : BoxVertex R) (i : Axis) :
    (diagonalBoxRelabel R a b).vertex v i = v (Equiv.swap a b i) := by
  simp [diagonalBoxRelabel,permBox]

private theorem diagonalEdge_inv : Function.Involutive (diagonalBoxRelabel R a b).edge := by
  intro e
  apply Subtype.ext
  apply Prod.ext
  · change Equiv.swap a b (Equiv.swap a b e.val.1) = e.val.1
    simp
  · funext i
    change (diagonalBoxRelabel R a b).vertex ((diagonalBoxRelabel R a b).vertex e.val.2) i = e.val.2 i
    simp [diagonalBoxRelabel_vertex]

private theorem diagonalEdge_symm : (diagonalBoxRelabel R a b).edge.symm = (diagonalBoxRelabel R a b).edge := by
  apply Equiv.ext
  intro e
  apply (diagonalBoxRelabel R a b).edge.injective
  rw [Equiv.apply_symm_apply,diagonalEdge_inv]

private theorem fixes_diagonal (v : BoxVertex R) (hv : v ∈ diagonalPlane R a b) :
    (diagonalBoxRelabel R a b).vertex v = v := by
  have same : v a = v b := Fin.ext (Finset.mem_filter.mp hv).2
  funext i
  rw [diagonalBoxRelabel_vertex]
  by_cases ha : i = a
  · subst i; simp [same]
  · by_cases hb : i = b
    · subst i; simp [same]
    · rw [Equiv.swap_apply_of_ne_of_ne ha hb]

private theorem left_reflect (v : BoxVertex R) :
    diagonalLeft a b ((diagonalBoxRelabel R a b).vertex v) ↔ diagonalRight a b v := by
  simp [diagonalLeft,diagonalRight,diagonalBoxRelabel_vertex]

private theorem right_reflect (v : BoxVertex R) :
    diagonalRight a b ((diagonalBoxRelabel R a b).vertex v) ↔ diagonalLeft a b v := by
  simp [diagonalLeft,diagonalRight,diagonalBoxRelabel_vertex]

private theorem diagonal_bond_no_cross (e : BoxBond R) :
    (diagonalLeft a b ((boxGraph R).src e) → ¬ diagonalRight a b ((boxGraph R).dst e)) ∧
      (diagonalLeft a b ((boxGraph R).dst e) → ¬ diagonalRight a b ((boxGraph R).src e)) := by
  simp only [diagonalLeft,diagonalRight,boxGraph_dst_val,boxGraph_src_val]
  split <;> split <;> omega

private theorem diagonal_left_endpoints (e : BoxBond R) (he : e ∈ diagonalBonds R a b) :
    ¬ diagonalRight a b ((boxGraph R).src e) ∧ ¬ diagonalRight a b ((boxGraph R).dst e) := by
  have cross := diagonal_bond_no_cross a b e
  rcases (Finset.mem_filter.mp he).2 with hl | hl
  · exact ⟨not_lt_of_ge hl.le,cross.1 hl⟩
  · exact ⟨cross.2 hl,not_lt_of_ge hl.le⟩

private theorem reflect_mem_diagonalBonds (e : BoxBond R) :
    (diagonalBoxRelabel R a b).edge e ∈ diagonalBonds R a b ↔
      diagonalRight a b ((boxGraph R).src e) ∨ diagonalRight a b ((boxGraph R).dst e) := by
  simp only [diagonalBonds,Finset.mem_filter,Finset.mem_univ,true_and]
  rcases (diagonalBoxRelabel R a b).ends e with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;>
    rw [h₁,h₂,left_reflect,left_reflect]
  exact or_comm

private theorem diagonalBonds_disjoint (R : ℕ) :
    Disjoint (diagonalBonds R a b) ((diagonalBonds R a b).map (diagonalBoxRelabel R a b).edge.toEmbedding) := by
  apply Finset.disjoint_left.mpr
  intro e he hm
  rw [Finset.mem_map_equiv,diagonalEdge_symm,reflect_mem_diagonalBonds] at hm
  exact hm.elim (diagonal_left_endpoints a b e he).1 (diagonal_left_endpoints a b e he).2

private theorem diagonal_right_side (R : ℕ) :
    FoldedRightSide (restrictedGraph (boxGraph R) (diagonalBonds R a b))
      (diagonalBoxRelabel R a b).vertex.toEmbedding
      (restrictedGraph (boxGraph R) (exteriorBonds (diagonalBonds R a b) (diagonalBoxRelabel R a b).edge))
      (diagonalPlane R a b) (diagonalRight a b) := by
  let G := boxGraph R
  let m := diagonalBoxRelabel R a b
  let P := diagonalBonds R a b
  let rel := pairedGraphRelabel G P m (diagonalBonds_disjoint a b R)
  let J := assembledGraph (restrictedGraph G P) m.vertex.toEmbedding (restrictedGraph G (exteriorBonds P m.edge))
  intro e v w ends hv
  change (J.src e = v ∧ J.dst e = w) ∨ (J.src e = w ∧ J.dst e = v) at ends
  have original : (G.src (rel.edge e) = v ∧ G.dst (rel.edge e) = w) ∨
      (G.src (rel.edge e) = w ∧ G.dst (rel.edge e) = v) := by
    have h : (G.src (rel.edge e) = J.src e ∧ G.dst (rel.edge e) = J.dst e) ∨
        (G.src (rel.edge e) = J.dst e ∧ G.dst (rel.edge e) = J.src e) := rel.ends e
    rcases h with ⟨a,b⟩ | ⟨a,b⟩ <;> rcases ends with ⟨c,d⟩ | ⟨c,d⟩ <;> simp [a,b,c,d]
  have touches : diagonalRight a b (G.src (rel.edge e)) ∨ diagonalRight a b (G.dst (rel.edge e)) := by
    rcases original with ⟨h,_⟩ | ⟨_,h⟩
    · exact Or.inl (h.symm ▸ hv)
    · exact Or.inr (h.symm ▸ hv)
  rcases e with (f | f | f)
  · exact (touches.elim (diagonal_left_endpoints a b f.val f.property).1
      (diagonal_left_endpoints a b f.val f.property).2).elim
  · refine ⟨f,rfl,?_⟩
    have principal : ¬ diagonalLeft a b w := by
      have h := diagonal_left_endpoints a b f.val f.property
      rcases ends with ⟨_,g⟩ | ⟨g,_⟩
      · change m.vertex (G.dst f.val) = w at g
        rw [← g,left_reflect]
        exact h.2
      · change m.vertex (G.src f.val) = w at g
        rw [← g,left_reflect]
        exact h.1
    simp only [diagonalLeft,diagonalRight,diagonalPlane,Finset.mem_filter,Finset.mem_univ,true_and] at *
    omega
  · have exterior := (Finset.mem_filter.mp f.property).2.2
    apply (exterior ?_).elim
    rw [diagonalEdge_symm,reflect_mem_diagonalBonds]
    exact touches

/-- Source switching across the coordinate-swap diagonal compares the
correlation in the same half with the correlation to the reflected site. -/
theorem freeCube_diagonalReflection_correlation_le (K : ℝ≥0) (o x : BoxVertex R)
    (ho : (o a).val ≤ (o b).val) (hx : (x a).val < (x b).val) :
    isingCorrelation (boxGraph R) (fun _ => (K : ℝ)) o ((diagonalBoxRelabel R a b).vertex x) ≤
      isingCorrelation (boxGraph R) (fun _ => (K : ℝ)) o x := by
  have h : diagonalRight a b ((diagonalBoxRelabel R a b).vertex x) := (right_reflect a b x).mpr hx
  have eq := reflectedCountMass_noArm_eq_correlation_sub (boxGraph R) (diagonalBonds R a b)
    (diagonalBoxRelabel R a b) (diagonalBonds_disjoint a b R) (diagonalPlane R a b) (fixes_diagonal a b)
    (diagonalRight a b) (diagonal_right_side a b R) K (not_lt.mpr ho) h
  apply sub_nonneg.mp
  rw [← eq]
  exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

end
end PaperA.Ising.FreeLatticeBox
-/
-- P1 END PaperA.IsingFreeBoxDiagonalReflection

-- P1 SOURCE PaperA.IsingGHSReplicaExpansion block
/-
module

public import PaperA.IsingGHSSiteMoments
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Ferromagnetic interactions preserve the parity responsible for the
sign of the three-difference four-copy expectation. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section

open scoped Classical
open PaperA.FK PaperA.Ising

variable {V E : Type*} [Fintype V] [Fintype E]

private def replicaWeightedPowers (b : V → ℝ) (d : V → Fin 4 → ℕ) (σ : V → Fin 4 → Bit) : ℝ :=
  ∏ x, replicaPowers (d x) (σ x) * replicaSiteWeight (b x) (σ x)

def replicaBondEnergy (G : Graph V E) (K : E → ℝ) (σ : V → Fin 4 → Bit) : ℝ :=
  ∑ e, ∑ i, K e / 4 * (replicaMode i (σ (G.src e)) * replicaMode i (σ (G.dst e)))

private def addModeDegree (d : V → Fin 4 → ℕ) (x : V) (i : Fin 4) (y : V) (j : Fin 4) : ℕ :=
  d y j + if y = x ∧ j = i then 1 else 0

private theorem replicaWeightedPowers_addDegree (b : V → ℝ) (d : V → Fin 4 → ℕ)
    (x : V) (i : Fin 4) (σ : V → Fin 4 → Bit) :
    replicaWeightedPowers b (addModeDegree d x i) σ =
      replicaWeightedPowers b d σ * replicaMode i (σ x) := by
  have localFactor (y : V) : replicaPowers (addModeDegree d x i y) (σ y) =
      replicaPowers (d y) (σ y) * (if y = x then replicaMode i (σ y) else 1) := by
    by_cases hy : y = x
    · simp only [replicaPowers, addModeDegree, hy, true_and, pow_add, Finset.prod_mul_distrib,
        ite_true]
      congr 1
      simp only [pow_ite, pow_one, pow_zero, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
    · simp [replicaPowers, addModeDegree, hy]
  simp only [replicaWeightedPowers, localFactor,
    Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  ring

private theorem addModeDegree_phase (d : V → Fin 4 → ℕ) (x : V) (i : Fin 4) :
    (∑ y, addModeDegree d x i y 1) = (∑ y, d y 1) + if i = 1 then 1 else 0 := by
  simp only [addModeDegree, Finset.sum_add_distrib]
  congr 1
  by_cases hi : i = 1
  · subst i
    simp
  · have ne : (1 : Fin 4) ≠ i := Ne.symm hi
    simp [hi, ne]

private theorem replicaWeightedPowers_sum_nonpos (b : V → ℝ) (hb : ∀ x, 0 ≤ b x)
    (d : V → Fin 4 → ℕ) (hd : Odd (∑ x, d x 1)) :
    (∑ σ, replicaWeightedPowers b d σ) ≤ 0 := by
  choose c hc eq using fun x => replicaSiteMoment_sign (hb x) (d x)
  have expand : (∑ σ, replicaWeightedPowers b d σ) =
      ∏ x, ∑ q, replicaPowers (d x) q * replicaSiteWeight (b x) q :=
    (Fintype.prod_sum (fun (x : V) (q : Fin 4 → Bit) =>
      replicaPowers (d x) q * replicaSiteWeight (b x) q)).symm
  rw [expand, show
    (∏ x, ∑ q, replicaPowers (d x) q * replicaSiteWeight (b x) q) =
      ∏ x, (-1 : ℝ)^d x 1 * c x from Finset.prod_congr rfl fun x _ => eq x,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd.neg_one_pow, neg_one_mul]
  exact neg_nonpos.mpr (Finset.prod_nonneg fun x _ => hc x)

private theorem replicaEnergyPowers_sum_nonpos (G : Graph V E) (K : E → ℝ) (hK : ∀ e, 0 ≤ K e)
    (b : V → ℝ) (hb : ∀ x, 0 ≤ b x) (m : ℕ) (d : V → Fin 4 → ℕ) (hd : Odd (∑ x, d x 1)) :
    (∑ σ, replicaWeightedPowers b d σ * replicaBondEnergy G K σ ^ m) ≤ 0 := by
  induction m generalizing d with
  | zero =>
    simpa only [pow_zero, mul_one] using replicaWeightedPowers_sum_nonpos b hb d hd
  | succ m ih =>
    let update (e : E) (i : Fin 4) :=
      addModeDegree (addModeDegree d (G.src e) i) (G.dst e) i
    have parity (e : E) (i : Fin 4) : Odd (∑ x, update e i x 1) := by
      dsimp only [update]
      rw [addModeDegree_phase, addModeDegree_phase]
      by_cases hi : i = 1
      · simp only [hi, ite_true]
        exact (hd.add_even (by decide : Even (2 : ℕ))) 
      · simpa only [hi, ite_false, add_zero] using hd
    have expansion (σ : V → Fin 4 → Bit) :
        replicaWeightedPowers b d σ * replicaBondEnergy G K σ ^ (m+1) =
          ∑ e, ∑ i, K e / 4 * (replicaWeightedPowers b (update e i) σ * replicaBondEnergy G K σ ^ m) := by
      rw [pow_succ, ← mul_assoc]
      change (replicaWeightedPowers b d σ * replicaBondEnergy G K σ ^ m) *
        (∑ e, ∑ i, K e / 4 * (replicaMode i (σ (G.src e)) * replicaMode i (σ (G.dst e)))) = _
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i _ => ?_
      simp only [update, replicaWeightedPowers_addDegree]
      ring
    simp_rw [expansion]
    rw [Finset.sum_comm]
    apply Finset.sum_nonpos
    intro e _
    rw [Finset.sum_comm]
    apply Finset.sum_nonpos
    intro i _
    rw [← Finset.mul_sum]
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (hK e) (by norm_num)) (ih _ (parity e i))

private theorem replicaExp_sum_nonpos (G : Graph V E) (K : E → ℝ) (hK : ∀ e, 0 ≤ K e)
    (b : V → ℝ) (hb : ∀ x, 0 ≤ b x) (d : V → Fin 4 → ℕ) (hd : Odd (∑ x, d x 1)) :
    (∑ σ, replicaWeightedPowers b d σ * Real.exp (replicaBondEnergy G K σ)) ≤ 0 := by
  have series : HasSum (fun m => ∑ σ, replicaWeightedPowers b d σ *
      (replicaBondEnergy G K σ ^ m / (m.factorial : ℝ)))
      (∑ σ, replicaWeightedPowers b d σ * Real.exp (replicaBondEnergy G K σ)) := by
    apply hasSum_sum
    intro σ _
    have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (replicaBondEnergy G K σ)
    rw [← Real.exp_eq_exp_ℝ] at hs
    simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm] using
      hs.mul_left (replicaWeightedPowers b d σ)
  rw [← series.tsum_eq]
  apply tsum_nonpos
  intro m
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div]
  exact div_nonpos_of_nonpos_of_nonneg (replicaEnergyPowers_sum_nonpos G K hK b hb m d hd) (by positivity)

/-- The product of three difference modes, under the four-copy Gibbs
weight in the transformed coordinates, has nonpositive total mass. -/
theorem replicaThreeDifference_sum_nonpos (G : Graph V E) (K : E → ℝ) (hK : ∀ e, 0 ≤ K e)
    (b : V → ℝ) (hb : ∀ x, 0 ≤ b x) (x y z : V) :
    (∑ σ : V → Fin 4 → Bit,
      (replicaMode 1 (σ x) * replicaMode 2 (σ y) * replicaMode 3 (σ z)) *
        ((∏ v, replicaSiteWeight (b v) (σ v)) * Real.exp (replicaBondEnergy G K σ))) ≤ 0 := by
  let d₀ (_ : V) (_ : Fin 4) : ℕ := 0
  let d := addModeDegree (addModeDegree (addModeDegree d₀ x 1) y 2) z 3
  have hd : Odd (∑ v, d v 1) := by
    dsimp only [d]
    rw [addModeDegree_phase, addModeDegree_phase, addModeDegree_phase]
    norm_num [d₀]
  have h := replicaExp_sum_nonpos G K hK b hb d hd
  have eq (σ : V → Fin 4 → Bit) :
      replicaWeightedPowers b d σ * Real.exp (replicaBondEnergy G K σ) =
        (replicaMode 1 (σ x) * replicaMode 2 (σ y) * replicaMode 3 (σ z)) *
          ((∏ v, replicaSiteWeight (b v) (σ v)) * Real.exp (replicaBondEnergy G K σ)) := by
    simp only [d, replicaWeightedPowers_addDegree]
    simp only [replicaWeightedPowers, replicaPowers, d₀, pow_zero, Finset.prod_const_one, one_mul]
    ring
  simpa only [eq] using h

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingGHSReplicaExpansion

-- P1 SOURCE PaperA.IsingGHSSiteMoments block
/-
module

public import PaperA.IsingCriticalFieldInterpolation

/-! Single-site moments in the four-copy proof of the finite GHS inequality. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section

open scoped Classical
open PaperA.Ising PaperA.FK

def replicaMode (i : Fin 4) (q : Fin 4 → Bit) : ℝ :=
  let a := spinSign (q 0)
  let b := spinSign (q 1)
  let c := spinSign (q 2)
  let d := spinSign (q 3)
  if i = 0 then a + b + c + d else if i = 1 then a + b - c - d
    else if i = 2 then a - b + c - d else a - b - c + d

def replicaPowers (n : Fin 4 → ℕ) (q : Fin 4 → Bit) : ℝ :=
  ∏ i, replicaMode i q ^ n i

def replicaSiteWeight (h : ℝ) (q : Fin 4 → Bit) : ℝ :=
  Real.exp (h * replicaMode 0 q)

private def swapFirstPair : (Fin 4 → Bit) ≃ (Fin 4 → Bit) where
  toFun q := ![q 1, q 0, q 3, q 2]
  invFun q := ![q 1, q 0, q 3, q 2]
  left_inv q := funext fun i => by fin_cases i <;> rfl
  right_inv q := funext fun i => by fin_cases i <;> rfl

private def swapSecondPair : (Fin 4 → Bit) ≃ (Fin 4 → Bit) where
  toFun q := ![q 2, q 3, q 0, q 1]
  invFun q := ![q 2, q 3, q 0, q 1]
  left_inv q := funext fun i => by fin_cases i <;> rfl
  right_inv q := funext fun i => by fin_cases i <;> rfl

private def flipReplica : (Fin 4 → Bit) ≃ (Fin 4 → Bit) :=
  Equiv.addRight 1

private theorem flipReplica_twice (q : Fin 4 → Bit) : flipReplica (flipReplica q) = q := by
  change (q + 1) + 1 = q
  rw [add_assoc, show (1 : Fin 4 → Bit) + 1 = 0 by decide, add_zero]

private theorem mode_swapFirst (q : Fin 4 → Bit) (i : Fin 4) :
    replicaMode i (swapFirstPair q) =
      if i = 0 ∨ i = 1 then replicaMode i q else -replicaMode i q := by
  fin_cases i <;> norm_num [replicaMode, swapFirstPair] <;> ring

private theorem mode_swapSecond (q : Fin 4 → Bit) (i : Fin 4) :
    replicaMode i (swapSecondPair q) =
      if i = 0 ∨ i = 2 then replicaMode i q else -replicaMode i q := by
  fin_cases i <;> norm_num [replicaMode, swapSecondPair] <;> ring

private theorem mode_flip (q : Fin 4 → Bit) (i : Fin 4) :
    replicaMode i (flipReplica q) = -replicaMode i q := by
  fin_cases i <;>
    norm_num [replicaMode, flipReplica, Equiv.addRight, Pi.add_apply, Pi.one_apply, spinSign_add] <;> ring

private theorem threeModes_nonpos (q : Fin 4 → Bit) (hq : 0 ≤ replicaMode 0 q) :
    replicaMode 1 q * replicaMode 2 q * replicaMode 3 q ≤ 0 := by
  have sign (b : Bit) : spinSign b = 1 ∨ spinSign b = -1 := by
    unfold spinSign
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases sign (q 0) with h0 | h0 <;> rcases sign (q 1) with h1 | h1 <;>
    rcases sign (q 2) with h2 | h2 <;> rcases sign (q 3) with h3 | h3 <;>
      norm_num [replicaMode, h0, h1, h2, h3] at hq <;>
      norm_num [replicaMode, h0, h1, h2, h3]

private def siteMoment (h : ℝ) (n : Fin 4 → ℕ) : ℝ :=
  ∑ q, replicaPowers n q * replicaSiteWeight h q

private theorem phase_pow (n : ℕ) (x : ℝ) :
    (-x)^n = ((-1 : ℝ)^n) * x^n := neg_pow _ _

private theorem siteMoment_swapFirst (h : ℝ) (n : Fin 4 → ℕ) :
    siteMoment h n = ((-1 : ℝ)^n 2 * (-1 : ℝ)^n 3) * siteMoment h n := by
  unfold siteMoment
  calc
    _ = ∑ q, replicaPowers n (swapFirstPair q) * replicaSiteWeight h (swapFirstPair q) :=
      (Equiv.sum_comp swapFirstPair (fun q => replicaPowers n q * replicaSiteWeight h q)).symm
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      simp only [replicaPowers, Fin.prod_univ_four, replicaSiteWeight, mode_swapFirst]
      norm_num
      rw [phase_pow (n 2) (replicaMode 2 q), phase_pow (n 3) (replicaMode 3 q)]
      ring

private theorem siteMoment_swapSecond (h : ℝ) (n : Fin 4 → ℕ) :
    siteMoment h n = ((-1 : ℝ)^n 1 * (-1 : ℝ)^n 3) * siteMoment h n := by
  unfold siteMoment
  calc
    _ = ∑ q, replicaPowers n (swapSecondPair q) * replicaSiteWeight h (swapSecondPair q) :=
      (Equiv.sum_comp swapSecondPair (fun q => replicaPowers n q * replicaSiteWeight h q)).symm
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      simp only [replicaPowers, Fin.prod_univ_four, replicaSiteWeight, mode_swapSecond]
      norm_num
      rw [phase_pow (n 1) (replicaMode 1 q), phase_pow (n 3) (replicaMode 3 q)]
      ring

private theorem evenMode_pair_nonneg {h : ℝ} (hh : 0 ≤ h) (n : Fin 4 → ℕ)
    (e1 : Even (n 1)) (e2 : Even (n 2)) (e3 : Even (n 3)) (q : Fin 4 → Bit)
    (hq : 0 ≤ replicaMode 0 q) :
    0 ≤ replicaPowers n q * replicaSiteWeight h q +
      replicaPowers n (flipReplica q) * replicaSiteWeight h (flipReplica q) := by
  simp only [replicaPowers, Fin.prod_univ_four, replicaSiteWeight, mode_flip, e1.neg_pow, e2.neg_pow, e3.neg_pow]
  have hpow : 0 ≤ replicaMode 0 q ^ n 0 * replicaMode 1 q ^ n 1 *
      replicaMode 2 q ^ n 2 * replicaMode 3 q ^ n 3 :=
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hq _) (e1.pow_nonneg _)) (e2.pow_nonneg _)) (e3.pow_nonneg _)
  rcases n 0 |>.even_or_odd with e0 | o0
  · rw [e0.neg_pow]
    positivity [Real.exp_pos (h * replicaMode 0 q), Real.exp_pos (h * -replicaMode 0 q)]
  · rw [o0.neg_pow]
    have order : Real.exp (h * -replicaMode 0 q) ≤ Real.exp (h * replicaMode 0 q) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hh)
    convert mul_nonneg hpow (sub_nonneg.mpr order) using 1 <;> ring

private theorem oddMode_pair_nonpos {h : ℝ} (hh : 0 ≤ h) (n : Fin 4 → ℕ)
    (o1 : Odd (n 1)) (o2 : Odd (n 2)) (o3 : Odd (n 3)) (q : Fin 4 → Bit)
    (hq : 0 ≤ replicaMode 0 q) :
    replicaPowers n q * replicaSiteWeight h q +
      replicaPowers n (flipReplica q) * replicaSiteWeight h (flipReplica q) ≤ 0 := by
  simp only [replicaPowers, Fin.prod_univ_four, replicaSiteWeight, mode_flip, o1.neg_pow, o2.neg_pow, o3.neg_pow]
  have hpow : replicaMode 0 q ^ n 0 * replicaMode 1 q ^ n 1 *
      replicaMode 2 q ^ n 2 * replicaMode 3 q ^ n 3 ≤ 0 := by
    obtain ⟨k1, hk1⟩ := o1
    obtain ⟨k2, hk2⟩ := o2
    obtain ⟨k3, hk3⟩ := o3
    have p : 0 ≤ replicaMode 0 q ^ n 0 * (replicaMode 1 q ^ k1)^2 *
        (replicaMode 2 q ^ k2)^2 * (replicaMode 3 q ^ k3)^2 := by positivity
    have mul := mul_nonpos_of_nonneg_of_nonpos p (threeModes_nonpos q hq)
    simpa only [hk1, hk2, hk3, pow_add, pow_one, pow_mul, mul_comm 2 k1, mul_comm 2 k2,
      mul_comm 2 k3, mul_assoc, mul_left_comm, mul_comm] using mul
  rcases n 0 |>.even_or_odd with e0 | o0
  · rw [e0.neg_pow]
    have order : Real.exp (h * -replicaMode 0 q) ≤ Real.exp (h * replicaMode 0 q) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hh)
    convert mul_nonpos_of_nonpos_of_nonneg hpow (sub_nonneg.mpr order) using 1 <;> ring
  · rw [o0.neg_pow]
    convert mul_nonpos_of_nonpos_of_nonneg hpow
      (add_nonneg (Real.exp_nonneg (h * replicaMode 0 q)) (Real.exp_nonneg (h * -replicaMode 0 q))) using 1 <;> ring

private theorem siteMoment_even_nonneg {h : ℝ} (hh : 0 ≤ h) (n : Fin 4 → ℕ)
    (e1 : Even (n 1)) (e2 : Even (n 2)) (e3 : Even (n 3)) :
    0 ≤ siteMoment h n := by
  let f (q : Fin 4 → Bit) := replicaPowers n q * replicaSiteWeight h q
  have pair (q : Fin 4 → Bit) : 0 ≤ f q + f (flipReplica q) := by
    by_cases hq : 0 ≤ replicaMode 0 q
    · exact evenMode_pair_nonneg hh n e1 e2 e3 q hq
    · have hneg : 0 ≤ replicaMode 0 (flipReplica q) := by rw [mode_flip]; linarith
      have h := evenMode_pair_nonneg hh n e1 e2 e3 (flipReplica q) hneg
      change 0 ≤ f (flipReplica q) + f (flipReplica (flipReplica q)) at h
      simpa only [flipReplica_twice, add_comm] using h
  have h := Finset.sum_nonneg (s := Finset.univ) (fun q _ => pair q)
  rw [Finset.sum_add_distrib, Equiv.sum_comp flipReplica f] at h
  change 0 ≤ ∑ q, f q
  linarith

private theorem siteMoment_odd_nonpos {h : ℝ} (hh : 0 ≤ h) (n : Fin 4 → ℕ)
    (o1 : Odd (n 1)) (o2 : Odd (n 2)) (o3 : Odd (n 3)) :
    siteMoment h n ≤ 0 := by
  let f (q : Fin 4 → Bit) := replicaPowers n q * replicaSiteWeight h q
  have pair (q : Fin 4 → Bit) : f q + f (flipReplica q) ≤ 0 := by
    by_cases hq : 0 ≤ replicaMode 0 q
    · exact oddMode_pair_nonpos hh n o1 o2 o3 q hq
    · have hneg : 0 ≤ replicaMode 0 (flipReplica q) := by rw [mode_flip]; linarith
      have h := oddMode_pair_nonpos hh n o1 o2 o3 (flipReplica q) hneg
      change f (flipReplica q) + f (flipReplica (flipReplica q)) ≤ 0 at h
      simpa only [flipReplica_twice, add_comm] using h
  have h := Finset.sum_nonpos (s := Finset.univ) (fun q _ => pair q)
  rw [Finset.sum_add_distrib, Equiv.sum_comp flipReplica f] at h
  change (∑ q, f q) ≤ 0
  linarith

/-- In the four-copy basis the sign of a nonzero single-site moment is
the parity sign of the first difference mode. -/
theorem replicaSiteMoment_sign {h : ℝ} (hh : 0 ≤ h) (n : Fin 4 → ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧
      (∑ q, replicaPowers n q * replicaSiteWeight h q) = (-1 : ℝ)^n 1 * c := by
  have h1 := siteMoment_swapFirst h n
  have h2 := siteMoment_swapSecond h n
  change ∃ c : ℝ, 0 ≤ c ∧ siteMoment h n = (-1 : ℝ)^n 1 * c
  rcases (n 1).even_or_odd with e1 | o1 <;>
    rcases (n 2).even_or_odd with e2 | o2 <;>
    rcases (n 3).even_or_odd with e3 | o3
  · exact ⟨siteMoment h n, siteMoment_even_nonneg hh n e1 e2 e3, by rw [e1.neg_one_pow, one_mul]⟩
  all_goals
    first
    | exact ⟨-siteMoment h n, neg_nonneg.mpr (siteMoment_odd_nonpos hh n o1 o2 o3),
        by rw [o1.neg_one_pow]; ring⟩
    | have hz : siteMoment h n = 0 := by
        simp (disch := assumption) only [Even.neg_one_pow, Odd.neg_one_pow, one_mul, neg_mul, mul_one] at h1 h2
        linarith
      exact ⟨0, le_rfl, by rw [hz, mul_zero]⟩

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingGHSSiteMoments

-- P1 SOURCE PaperA.IsingSubcriticalTorusSusceptibility block
/-
module

public import PaperA.IsingTorusSusceptibilityBubble
public import PaperA.IsingFiniteLatticeCertificate
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! A fixed strictly subcritical finite-set certificate controls the
whole periodic susceptibility. The same constant works for every
coupling no larger than the one in the certificate. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.GaussianReflection

noncomputable section
open scoped BigOperators Classical Topology
open Filter PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising.Torus
open PaperA.Ising.FreeLatticeBox PaperA.Ising.Xi

private theorem frequencyRadius_le_spatialDistance {L : ℕ} [NeZero L] (z : Vertex L) :
    frequencyRadius z ≤ distance 0 z := by
  unfold frequencyRadius
  apply Finset.sup_le
  intro i hi
  change cycleNorm (z i) ≤ ∑ j : Axis, coordDistance ((0 : Vertex L) j) (z j)
  exact (by simp [coordDistance] : cycleNorm (z i) = coordDistance ((0 : Vertex L) i) (z i)) ▸
    Finset.single_le_sum (f := fun j : Axis => coordDistance ((0 : Vertex L) j) (z j))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

/-- Uniform periodic susceptibility below a fixed subcritical
endpoint, including odd periods. -/
theorem torusSusceptibility_bounded_below_subcritical {K₁ : ℝ} (hK₁ : 0 < K₁)
    (cold : K₁ < plusCriticalCoupling) :
    ∃ B ≥ (1 : ℝ), ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ hL : 5 ≤ L,
      ∀ K ∈ Set.Icc 0 K₁, torusSusceptibility L K ≤ B := by
  obtain ⟨R,a,hR,ha,ha₁,⟨certificate⟩⟩ := latticeSharpnessInput_of_lt_plusCriticalCoupling hK₁ cold
  let b := PaperA.GibbsRegional.isingDecay a R
  let w (n : ℕ) := (n : ℝ)^3*Real.exp (-b*(n : ℝ))
  have bPos : 0 < b := PaperA.GibbsRegional.isingDecay_pos ha ha₁ hR
  have wSummable : Summable w := Real.summable_pow_mul_exp_neg_nat_mul 3 bPos
  have wNonneg (n : ℕ) : 0 ≤ w n := by dsimp [w]; positivity
  have sumNonneg : 0 ≤ ∑' n, w n := tsum_nonneg wNonneg
  refine ⟨1+(80/a)*(∑' n, w n),le_add_of_nonneg_right (by positivity),?_⟩
  filter_upwards [eventually_ge_atTop (4*R+4)] with L room
  intro nz hL K range
  let g (z : Vertex L) := torusSpatialCorrelation K z
  have atMost (z : Vertex L) :
      g z ≤ a⁻¹*Real.exp (-b*(frequencyRadius z : ℝ)) := by
    have decay := (ising_torus_correlation_of_free_certificate hL room certificate hR ha ha₁
      (fun _ => K) (fun _ => range.1) (fun _ => range.2) (0 : Vertex L) z).2
    have far : (frequencyRadius z : ℝ) ≤ (distance (0 : Vertex L) z : ℝ) := by
      exact_mod_cast frequencyRadius_le_spatialDistance z
    exact decay.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left far (neg_nonpos.mpr bPos.le)))
      (inv_nonneg.mpr ha.le))
  have atZero : g 0 ≤ 1 := by
    unfold g torusSpatialCorrelation
    rw [isingCorrelation_eq_source _ _ (fun _ => range.1)]
    have activity : 0 ≤ Real.tanh K := by
      rcases range.1.eq_or_lt with rfl | pos
      · simp
      · exact (native_xi_positive_tanh pos).le
    exact sourceCorrelation_le_one _ _ (fun _ => ⟨activity,(Real.tanh_lt_one _).le⟩) _ _
  have boundShell (n : ℕ) (hn : 0 < n) :
      (∑ z ∈ frequencyShell L n, g z) ≤ (80/a)*w n := by
    calc
      _ ≤ ∑ _z ∈ frequencyShell L n, a⁻¹*Real.exp (-b*(n : ℝ)) := by
        apply Finset.sum_le_sum
        intro z hz
        simpa only [mem_frequencyShell.mp hz] using atMost z
      _ = ((frequencyShell L n).card : ℝ)*(a⁻¹*Real.exp (-b*(n : ℝ))) := by
        simp [nsmul_eq_mul]
      _ ≤ (80*(n : ℝ)^3)*(a⁻¹*Real.exp (-b*(n : ℝ))) :=
        mul_le_mul_of_nonneg_right (frequencyShell_card_le n hn) (by positivity)
      _ = _ := by dsimp [w]; rw [div_eq_mul_inv]; ring
  let S := Finset.Icc 0 (L/2)
  have grouped : (∑ z : Vertex L, g z) = ∑ n ∈ S, ∑ z ∈ frequencyShell L n, g z := by
    have maps (z : Vertex L) (_ : z ∈ (Finset.univ : Finset (Vertex L))) :
        frequencyRadius z ∈ S := by
      apply Finset.mem_Icc.mpr
      exact ⟨Nat.zero_le _,by have := frequencyRadius_double_le z; omega⟩
    exact (Finset.sum_fiberwise_of_maps_to maps g).symm
  have Ssplit : S = insert 0 (Finset.Icc 1 (L/2)) := by
    ext n
    simp [S]
    omega
  have zeroShell : frequencyShell L 0 = {(0 : Vertex L)} := by
    ext z
    simp only [mem_frequencyShell,Finset.mem_singleton,frequencyRadius_eq_zero_iff]
  change (∑ z, g z) ≤ _
  rw [grouped,Ssplit,Finset.sum_insert (by simp),zeroShell,Finset.sum_singleton]
  apply add_le_add atZero
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 (L/2), (80/a)*w n := by
      apply Finset.sum_le_sum
      exact fun n hn => boundShell n ((Finset.mem_Icc.mp hn).1)
    _ = (80/a)*∑ n ∈ Finset.Icc 1 (L/2), w n := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (wSummable.sum_le_tsum (Finset.Icc 1 (L/2)) (fun n _ => wNonneg n)) (by positivity)

end
end PaperA.Ising.GaussianReflection
-/
-- P1 END PaperA.IsingSubcriticalTorusSusceptibility

-- P1 SOURCE PaperA.IsingSupportCorrelationStability block
/-
module

public import PaperA.RelayFourPointCovariance
public import PaperA.NativeFourDimensionalFoldedBoundarySum
public import PaperA.IsingFiniteGraphGKS

/-! Control the change in a finite Ising two-point function when
bonds outside its window are added. This uses the finite four-source
covariance bound and the exact single-bond partition update. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising

noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.Ising.FreeLatticeBox PaperA.Relay.Tube PaperA.Relay.Exchange

variable {V E : Type*} [Fintype V] [Fintype E]

private theorem sourceCorrelationOn_le_one (G : Graph V E) (x : E → ℝ)
    (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1) (H : Finset E) (u v : V) : sourceCorrelationOn G x H u v ≤ 1 := by
  simp only [sourceCorrelationOn,sourceSumOn_eq_zero_extension]
  exact sourceCorrelation_le_one G _ (fun e => by by_cases h : e ∈ H <;> simp [h,hx e]) u v

theorem sourceCorrelationOn_insert_sub_le (G : Graph V E) (x : E → ℝ)
    (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1) {H : Finset E} {e : E} (outside : e ∉ H) (u v : V) :
    sourceCorrelationOn G x (insert e H) u v - sourceCorrelationOn G x H u v ≤
      x e * (sourceCorrelationOn G x H u (G.src e) + sourceCorrelationOn G x H u (G.dst e)) := by
  let g := sourceCorrelationOn G x H
  let t := sourceMomentOn G x H (twoSource u v + bondCharge G e)
  have co : t - g u v * g (G.src e) (G.dst e) ≤ g u (G.src e) + g u (G.dst e) := by
    calc
      _ ≤ g u (G.src e) * g v (G.dst e) + g u (G.dst e) * g v (G.src e) :=
        sourceMomentOn_four_point_covariance_le G x (fun e => (hx e).1) H u v (G.src e) (G.dst e)
      _ ≤ _ := by
        apply add_le_add
        · simpa only [mul_one] using mul_le_mul_of_nonneg_left (sourceCorrelationOn_le_one G x hx H v (G.dst e))
            (sourceCorrelationOn_nonneg G x (fun b => (hx b).1) H u (G.src e))
        · simpa only [mul_one] using mul_le_mul_of_nonneg_left (sourceCorrelationOn_le_one G x hx H v (G.src e))
            (sourceCorrelationOn_nonneg G x (fun b => (hx b).1) H u (G.dst e))
  have step : sourceCorrelationOn G x (insert e H) u v =
      (g u v + x e * t) / (1 + x e * g (G.src e) (G.dst e)) :=
    sourceMomentOn_insert_bond G x (fun b => (hx b).1) outside (twoSource u v)
  let s := g u (G.src e) + g u (G.dst e)
  have s_nonneg : 0 ≤ s := add_nonneg
    (sourceCorrelationOn_nonneg G x (fun b => (hx b).1) H u (G.src e))
    (sourceCorrelationOn_nonneg G x (fun b => (hx b).1) H u (G.dst e))
  have a_nonneg : 0 ≤ x e * g (G.src e) (G.dst e) := mul_nonneg (hx e).1
    (sourceCorrelationOn_nonneg G x (fun b => (hx b).1) H (G.src e) (G.dst e))
  have den : 0 < 1 + x e * g (G.src e) (G.dst e) := by linarith only [a_nonneg]
  rw [step,div_sub' den.ne']
  apply (div_le_iff₀ den).mpr
  change g u v + x e * t - (1 + x e * g (G.src e) (G.dst e)) * g u v ≤
    x e * s * (1 + x e * g (G.src e) (G.dst e))
  have lhs := mul_le_mul_of_nonneg_left co (hx e).1
  have rhs := mul_nonneg (mul_nonneg (hx e).1 s_nonneg) a_nonneg
  nlinarith only [lhs, rhs]

/-- The effect of inserting bonds lies below the sum of the full-graph
two-point functions from the marked root to their endpoints. -/
theorem sourceCorrelationOn_union_sub_le (G : Graph V E) (x : E → ℝ)
    (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1) (D H : Finset E) (disjoint : Disjoint D H) (u v : V) :
    sourceCorrelationOn G x (D ∪ H) u v - sourceCorrelationOn G x H u v ≤
      ∑ e ∈ D, x e * (sourceCorrelation G x u (G.src e) + sourceCorrelation G x u (G.dst e)) := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert e D eD ih =>
    have dis := Finset.disjoint_insert_left.mp disjoint
    have outside : e ∉ D ∪ H := by simp [eD,dis.1]
    have one := sourceCorrelationOn_insert_sub_le G x hx outside u v
    have cap (w : V) : sourceCorrelationOn G x (D ∪ H) u w ≤ sourceCorrelation G x u w := by
      rw [← sourceCorrelationOn_univ]
      exact sourceCorrelationOn_mono_support G x hx (Finset.subset_univ _) u w
    have term := mul_le_mul_of_nonneg_left (add_le_add (cap (G.src e)) (cap (G.dst e))) (hx e).1
    have rest := ih dis.2
    rw [Finset.insert_union,Finset.sum_insert eD]
    linarith only [one,term,rest]

end
end PaperA.Ising
-/
-- P1 END PaperA.IsingSupportCorrelationStability

-- P1 SOURCE PaperA.IsingTorusFoldedHalf block
/-
module

public import PaperA.IsingTorusReflectionBox
public import PaperA.IsingFoldedCountTransport

/-! A coordinate reflection on an even torus pairs the two open halves.
Its fixed set includes the opposite coordinate face. Including both
fixed faces allows all signed coordinate reflections to act on the same
finite-volume current. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.Torus

noncomputable section
open scoped Classical ENNReal NNReal Fin.NatCast
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.FK.Torus.IsingGeometry
open PaperA.Ising.Folded PaperA.Relay.Current

variable {M : ℕ} [NeZero (2*M)]

local instance : DecidableEq (Bond (2*M)) := fun _ _ => Classical.propDecidable _

def foldedAxisOffset (positive : Bool) (p a : Fin (2*M)) : ℕ :=
  (signedCoordinate positive (a-p)).val

def foldedStrictRight (d : Axis) (positive : Bool) (p : Fin (2*M)) (v : Vertex (2*M)) : Prop :=
  0 < foldedAxisOffset positive p (v d) ∧ foldedAxisOffset positive p (v d) < M

def foldedStrictLeft (d : Axis) (positive : Bool) (p : Fin (2*M)) (v : Vertex (2*M)) : Prop :=
  M < foldedAxisOffset positive p (v d)

def foldedAxisPlanes (d : Axis) (positive : Bool) (p : Fin (2*M)) : Finset (Vertex (2*M)) :=
  Finset.univ.filter fun v => foldedAxisOffset positive p (v d) = 0 ∨ foldedAxisOffset positive p (v d) = M

private theorem foldedAxisOffset_reflect (positive : Bool) (p a : Fin (2*M)) :
    foldedAxisOffset positive p (p+p-a) =
      if foldedAxisOffset positive p a = 0 then 0 else 2*M-foldedAxisOffset positive p a := by
  have he : signedCoordinate positive (p+p-a-p) = -signedCoordinate positive (a-p) := by
    cases positive <;> simp [signedCoordinate] <;> abel
  change (signedCoordinate positive (p+p-a-p)).val = _
  rw [he,Fin.val_neg]
  simp only [foldedAxisOffset,Fin.val_eq_zero_iff]

theorem foldedStrictLeft_reflect_iff (d : Axis) (positive : Bool) (p : Fin (2*M))
    (v : Vertex (2*M)) :
    foldedStrictLeft d positive p (axisReflection d p v) ↔ foldedStrictRight d positive p v := by
  unfold foldedStrictLeft foldedStrictRight
  rw [axisReflection_apply,Function.update_self,foldedAxisOffset_reflect]
  have bound := (signedCoordinate positive (v d-p)).isLt
  change foldedAxisOffset positive p (v d) < 2*M at bound
  split <;> omega

theorem axisReflection_fixes_foldedAxisPlanes (d : Axis) (positive : Bool) (p : Fin (2*M))
    {v : Vertex (2*M)} (h : v ∈ foldedAxisPlanes d positive p) : axisReflection d p v = v := by
  have hv := (Finset.mem_filter.mp h).2
  have same : foldedAxisOffset positive p (p+p-v d) = foldedAxisOffset positive p (v d) := by
    rw [foldedAxisOffset_reflect]
    rcases hv with hv | hv
    · simp [hv]
    · rw [hv]
      split <;> omega
  have coord : p+p-v d = v d := by
    apply (sub_left_inj (a := p)).mp
    apply signedCoordinate_injective positive
    exact Fin.ext same
  simp [axisReflection_apply,coord]

private theorem neighbors_do_not_cross (hL : 5 ≤ 2*M) (d : Axis) (positive : Bool)
    (p : Fin (2*M)) (b : Bond (2*M)) {v w : Vertex (2*M)}
    (ends : ({(graph (2*M)).src b,(graph (2*M)).dst b} : Finset (Vertex (2*M))) = {v,w})
    (hv : foldedStrictRight d positive p v) : ¬ foldedStrictLeft d positive p w := by
  obtain ⟨⟨j,x⟩,rfl⟩ := (bondAnchorEquiv hL).symm.surjective b
  rw [show (bondAnchorEquiv hL).symm (j,x) = bondOfAnchor hL j x from rfl,
    graph_endpoints_bondOfAnchor] at ends
  have opposite := ordered_or_swapped_of_pair_eq ends
  let a := signedCoordinate positive (v d-p)
  let z := signedCoordinate positive (w d-p)
  have one : (1 : Fin (2*M)).val = 1 := (Fin.val_one' _).trans (Nat.mod_eq_of_lt (by omega))
  have h1 : (a+1).val = (a.val+1) % (2*M) := by rw [Fin.val_add,one]
  have h2 : (z+1).val = (z.val+1) % (2*M) := by rw [Fin.val_add,one]
  have next : z = a ∨ z = a+1 ∨ a = z+1 := by
    rcases opposite with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      by_cases hj : d = j
    · subst j
      cases positive
      · exact Or.inr (Or.inr (by simp [a,z,signedCoordinate]; abel))
      · exact Or.inr (Or.inl (by simp [a,z,signedCoordinate]; abel))
    · exact Or.inl (by simp [a,z,hj])
    · subst j
      cases positive
      · exact Or.inr (Or.inl (by simp [a,z,signedCoordinate]; abel))
      · exact Or.inr (Or.inr (by simp [a,z,signedCoordinate]; abel))
    · exact Or.inl (by simp [a,z,hj])
  change 0 < a.val ∧ a.val < M at hv
  change ¬ M < z.val
  have za := z.isLt
  rcases next with he | he | he
  · rw [he]; omega
  · rw [he,h1,Nat.mod_eq_of_lt (by omega)]; omega
  · rw [he,h2] at hv
    by_cases hz : z.val+1 < 2*M
    · rw [Nat.mod_eq_of_lt hz] at hv; omega
    · rw [show z.val+1 = 2*M by omega,Nat.mod_self] at hv; omega

/-- Bonds with an endpoint strictly in the left half, including the
bonds from that half to either fixed face. -/
def foldedLeftBonds (d : Axis) (positive : Bool) (p : Fin (2*M)) : Finset (Bond (2*M)) :=
  Finset.univ.filter fun b => foldedStrictLeft d positive p ((graph (2*M)).src b) ∨
    foldedStrictLeft d positive p ((graph (2*M)).dst b)

theorem reflect_mem_foldedLeftBonds_iff (hL : 5 ≤ 2*M) (d : Axis) (positive : Bool)
    (p : Fin (2*M)) (b : Bond (2*M)) :
    reflectBond hL d p b ∈ foldedLeftBonds d positive p ↔
      foldedStrictRight d positive p ((graph (2*M)).src b) ∨
        foldedStrictRight d positive p ((graph (2*M)).dst b) := by
  have ends := (reflectionRelabel hL d p).ends b
  change (((graph (2*M)).src (reflectBond hL d p b) = axisReflection d p ((graph (2*M)).src b) ∧
      (graph (2*M)).dst (reflectBond hL d p b) = axisReflection d p ((graph (2*M)).dst b)) ∨
    ((graph (2*M)).src (reflectBond hL d p b) = axisReflection d p ((graph (2*M)).dst b) ∧
      (graph (2*M)).dst (reflectBond hL d p b) = axisReflection d p ((graph (2*M)).src b))) at ends
  simp only [foldedLeftBonds,Finset.mem_filter,Finset.mem_univ,true_and]
  rcases ends with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> rw [h₁,h₂] <;>
    simp [foldedStrictLeft_reflect_iff,or_comm]

theorem reflectBond_inverse (hL : 5 ≤ 2*M) (d : Axis) (p : Fin (2*M)) :
    (reflectBond hL d p).symm = reflectBond hL d p := by
  apply Equiv.ext
  intro b
  apply (reflectBond hL d p).injective
  rw [Equiv.apply_symm_apply]
  simp only [reflectBond,Equiv.trans_apply,Equiv.apply_symm_apply]
  change b = (bondAnchorEquiv hL).symm (reflectAnchor d p (reflectAnchor d p ((bondAnchorEquiv hL) b)))
  rw [reflectAnchor_involutive,Equiv.symm_apply_apply]

theorem foldedLeftBonds_disjoint (hL : 5 ≤ 2*M) (d : Axis) (positive : Bool) (p : Fin (2*M)) :
    Disjoint (foldedLeftBonds d positive p)
      ((foldedLeftBonds d positive p).map (reflectBond hL d p).toEmbedding) := by
  apply Finset.disjoint_left.mpr
  intro b hl hr
  rw [Finset.mem_map_equiv,reflectBond_inverse,reflect_mem_foldedLeftBonds_iff] at hr
  have impossible (v : Vertex (2*M)) (r : foldedStrictRight d positive p v) :
      ¬ foldedStrictLeft d positive p v := not_lt_of_ge r.2.le
  rcases (Finset.mem_filter.mp hl).2 with l | l <;> rcases hr with r | r
  · exact impossible _ r l
  · exact neighbors_do_not_cross hL d positive p b (Finset.pair_comm _ _) r l
  · exact neighbors_do_not_cross hL d positive p b rfl r l
  · exact impossible _ r l

omit [NeZero (2*M)] in
private theorem foldedRight_or_plane (d : Axis) (positive : Bool) (p : Fin (2*M))
    (v : Vertex (2*M)) (hv : ¬ foldedStrictLeft d positive p v) :
    foldedStrictRight d positive p v ∨ v ∈ foldedAxisPlanes d positive p := by
  simp only [foldedStrictLeft,foldedStrictRight,foldedAxisPlanes,Finset.mem_filter,Finset.mem_univ,true_and] at *
  omega

theorem torusFoldedRightSide (hL : 5 ≤ 2*M) (d : Axis) (positive : Bool) (p : Fin (2*M)) :
    FoldedRightSide (restrictedGraph (graph (2*M)) (foldedLeftBonds d positive p))
      (axisReflection d p).toEmbedding
      (restrictedGraph (graph (2*M)) (exteriorBonds (foldedLeftBonds d positive p) (reflectBond hL d p)))
      (foldedAxisPlanes d positive p) (foldedStrictRight d positive p) := by
  let P := foldedLeftBonds d positive p
  let m := reflectionRelabel hL d p
  let rel := pairedGraphRelabel (graph (2*M)) P m (foldedLeftBonds_disjoint hL d positive p)
  intro e v w ends hv
  let A := assembledGraph (restrictedGraph (graph (2*M)) P) m.vertex.toEmbedding
    (restrictedGraph (graph (2*M)) (exteriorBonds P m.edge))
  change (A.src e = v ∧ A.dst e = w) ∨ (A.src e = w ∧ A.dst e = v) at ends
  have relEnds : (((graph (2*M)).src (rel.edge e) = A.src e ∧ (graph (2*M)).dst (rel.edge e) = A.dst e) ∨
      ((graph (2*M)).src (rel.edge e) = A.dst e ∧ (graph (2*M)).dst (rel.edge e) = A.src e)) := rel.ends e
  have pair : ({(graph (2*M)).src (rel.edge e),(graph (2*M)).dst (rel.edge e)} : Finset (Vertex (2*M))) =
      {v,w} := by
    rcases relEnds with ⟨hl,hr⟩ | ⟨hl,hr⟩ <;> rcases ends with ⟨a,b⟩ | ⟨a,b⟩ <;>
      rw [hl,hr,a,b] <;> exact Finset.pair_comm _ _
  have opposite := ordered_or_swapped_of_pair_eq pair
  have touches : foldedStrictRight d positive p ((graph (2*M)).src (rel.edge e)) ∨
      foldedStrictRight d positive p ((graph (2*M)).dst (rel.edge e)) := by
    rcases opposite with ⟨h,_⟩ | ⟨_,h⟩
    · exact Or.inl (h.symm ▸ hv)
    · exact Or.inr (h.symm ▸ hv)
  have noLeft : ¬ foldedStrictLeft d positive p w := neighbors_do_not_cross hL d positive p _ pair hv
  rcases e with (f | f | f)
  · have hl : f.val ∈ P := f.property
    have dis := Finset.disjoint_left.mp (foldedLeftBonds_disjoint hL d positive p)
    exact (dis hl ((Finset.mem_map_equiv).mpr (by
      rw [reflectBond_inverse,reflect_mem_foldedLeftBonds_iff]
      exact touches))).elim
  · exact ⟨f,rfl,foldedRight_or_plane d positive p w noLeft⟩
  · have outside := (Finset.mem_filter.mp f.property).2.2
    have inside : (reflectBond hL d p).symm f.val ∈ P := by
      rw [reflectBond_inverse,reflect_mem_foldedLeftBonds_iff]
      exact touches
    exact (outside inside).elim

def torusFoldedPositiveArm (hL : 5 ≤ 2*M) (d : Axis) (positive : Bool) (p : Fin (2*M))
    (n : Bond (2*M) → ℕ) (u : Vertex (2*M)) : Prop :=
  foldedPositiveArm (restrictedGraph (graph (2*M)) (foldedLeftBonds d positive p))
    (foldedAxisPlanes d positive p)
    (reflectedPairTotals (foldedLeftBonds d positive p) (reflectBond hL d p) n) u

theorem torus_foldedPositiveArm_mass_eq_partition (hL : 5 ≤ 2*M) (d : Axis) (positive : Bool)
    (p : Fin (2*M)) (K : ℝ≥0) (u : Vertex (2*M)) (hu : foldedStrictLeft d positive p u) :
    currentCountEventMass (graph (2*M)) Finset.univ (fun _ => K) 0
        (fun n => torusFoldedPositiveArm hL d positive p n u) =
      currentPartition (graph (2*M)) Finset.univ (fun _ => K) (twoSource u (axisReflection d p u)) := by
  refine symmetricCountEventMass_arm_eq_partition (graph (2*M)) (foldedLeftBonds d positive p)
    (reflectionRelabel hL d p) (foldedLeftBonds_disjoint hL d positive p)
    (foldedAxisPlanes d positive p) (fun _ => axisReflection_fixes_foldedAxisPlanes d positive p)
    (foldedStrictRight d positive p) (torusFoldedRightSide hL d positive p) (fun _ => K)
    (fun _ _ => rfl) u (fun hr => (not_lt_of_ge hr.2.le) hu) ?_
  apply (foldedStrictLeft_reflect_iff d positive p (axisReflection d p u)).mp
  rwa [axisReflection_same]

/-- Source switching on the common even torus gives the full
correlation difference across a signed coordinate reflection. -/
theorem torus_folded_noArm_eq_correlation_sub (hL : 5 ≤ 2*M) (d : Axis) (positive : Bool)
    (p : Fin (2*M)) (K : ℝ≥0) {o x : Vertex (2*M)}
    (ho : ¬ foldedStrictRight d positive p o) (hx : foldedStrictLeft d positive p x) :
    (currentCountEventMass (graph (2*M)) Finset.univ (fun _ => K) (twoSource o x)
        (fun n => ¬ torusFoldedPositiveArm hL d positive p n x)).toReal /
        (currentPartition (graph (2*M)) Finset.univ (fun _ => K) 0).toReal =
      isingCorrelation (graph (2*M)) (fun _ => (K : ℝ)) o x -
        isingCorrelation (graph (2*M)) (fun _ => (K : ℝ)) o (axisReflection d p x) := by
  have reflected : foldedStrictRight d positive p (axisReflection d p x) := by
    apply (foldedStrictLeft_reflect_iff d positive p (axisReflection d p x)).mp
    rwa [axisReflection_same]
  exact reflectedCountMass_noArm_eq_correlation_sub (graph (2*M)) (foldedLeftBonds d positive p)
    (reflectionRelabel hL d p) (foldedLeftBonds_disjoint hL d positive p)
    (foldedAxisPlanes d positive p) (fun _ => axisReflection_fixes_foldedAxisPlanes d positive p)
    (foldedStrictRight d positive p) (torusFoldedRightSide hL d positive p) K ho reflected

/-- A vertex in the root window is in the left half, except on the
designated near face. The strict condition excludes the antipodal face. -/
theorem foldedStrictLeft_or_on_face {r : ℕ} (size : 2*r < M)
    (d : Axis) (positive : Bool) (o v : Vertex (2*M)) (hv : v ∈ supBall o r) :
    foldedStrictLeft d positive (sideCoordinate positive (o d) r) v ∨
      v d = sideCoordinate positive (o d) r := by
  let t := signedCoordinate positive (v d) - (signedCoordinate positive (o d) - (r : Fin (2*M)))
  let q : Fin (2*M) := ((2*r : ℕ) : Fin (2*M))
  have valQ : q.val = 2*r := (Fin.val_natCast _ _).trans (Nat.mod_eq_of_lt (by omega))
  have valT : t.val ≤ 2*r := normalOffset_le_of_coordDistance positive _ _ (by omega)
    (mem_supBall.mp hv d)
  have identity : signedCoordinate positive (v d - sideCoordinate positive (o d) r) = t-q := by
    have cast : q = (r : Fin (2*M))+(r : Fin (2*M)) := by simp [q,two_mul,Nat.cast_add]
    rw [cast]
    cases positive <;> simp [sideCoordinate,signedCoordinate,t] <;> abel
  by_cases onFace : v d = sideCoordinate positive (o d) r
  · exact Or.inr onFace
  left
  have small : t.val < 2*r := lt_of_le_of_ne valT (fun he => onFace
    ((normalOffset_eq_side_iff positive (o d) (v d) (by omega)).mp he))
  unfold foldedStrictLeft foldedAxisOffset
  rw [identity,Fin.val_sub,valQ,Nat.mod_eq_of_lt (by omega)]
  omega

theorem torusFoldedPositiveArm_on_face (hL : 5 ≤ 2*M) (d : Axis) (positive : Bool)
    (p : Fin (2*M)) (n : Bond (2*M) → ℕ) {v : Vertex (2*M)} (h : v d = p) :
    torusFoldedPositiveArm hL d positive p n v := by
  refine ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl ?_⟩,.refl⟩
  simp [foldedAxisOffset,h,signedCoordinate]

end
end PaperA.Ising.Torus
-/
-- P1 END PaperA.IsingTorusFoldedHalf

-- P1 SOURCE PaperA.IsingTorusSusceptibilityBubble block
/-
module

public import PaperA.IsingTorusInfraredModeEstimates
public import PaperA.NativeXiPaperCertificate
public import Mathlib.Algebra.Order.Floor.Semiring

/-! The four-dimensional finite bubble is at most logarithmic in
susceptibility. Split Parseval at the frequency radius N/χ on a
torus of period 2N. The small frequencies use the susceptibility
bound, and the large frequencies use infrared domination. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.GaussianReflection

noncomputable section
open scoped BigOperators Classical
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising.Torus PaperA.Ising.Xi

/-- Zero-field susceptibility of the periodic lattice. -/
def torusSusceptibility (L : ℕ) [NeZero L] (K : ℝ) : ℝ :=
  ∑ z : Vertex L, torusSpatialCorrelation K z

/-- Sum of squares of the zero-field two-point function. -/
def torusBubble (L : ℕ) [NeZero L] (K : ℝ) : ℝ :=
  ∑ z : Vertex L, (torusSpatialCorrelation K z)^2

variable {L : ℕ} [NeZero L]

theorem one_le_torusSusceptibility {K : ℝ} (hK : 0 ≤ K) :
    1 ≤ torusSusceptibility L K := by
  have x0 : 0 ≤ Real.tanh K := by
    rcases hK.eq_or_lt with rfl | pos
    · simp
    · exact (native_xi_positive_tanh pos).le
  have self : torusSpatialCorrelation K (0 : Vertex L) = 1 := by
    unfold torusSpatialCorrelation
    rw [isingCorrelation_eq_source _ _ (fun _ => hK)]
    exact sourceCorrelation_self _ _ (fun _ => x0) _
  rw [← self]
  exact Finset.single_le_sum (f := torusSpatialCorrelation K)
    (fun z _ => torusSpatialCorrelation_nonneg hK z) (Finset.mem_univ _)

theorem torusFrequencyCorrelation_le_susceptibility {K : ℝ} (hK : 0 ≤ K) (a : Vertex L) :
    torusFrequencyCorrelation K a ≤ torusSusceptibility L K := by
  change (∑ z, ((torusFrequencyCharacter a) z).re*torusSpatialCorrelation K z) ≤ _
  apply Finset.sum_le_sum
  intro z _
  have re : ((torusFrequencyCharacter a) z).re ≤ 1 :=
    (Complex.re_le_norm _).trans_eq ((torusFrequencyCharacter a).norm_apply z)
  simpa only [one_mul] using mul_le_mul_of_nonneg_right re (torusSpatialCorrelation_nonneg hK z)

theorem torusBubble_eq_frequency_square (hL : 5 ≤ L) {K : ℝ} (hK : 0 ≤ K) :
    torusBubble L K = (∑ a : Vertex L, (torusFrequencyCorrelation K a)^2)/(L : ℝ)^4 := by
  have h := finiteFourier_parseval (fun z : Vertex L => (torusSpatialCorrelation K z : ℂ))
  simp only [finiteFourier_torusSpatialCorrelation hL hK,Complex.norm_real,Real.norm_eq_abs,sq_abs] at h
  have reindex := Equiv.sum_comp (torusFrequencyEquiv (L := L))
    (fun ψ => (torusCorrelationFourier K ψ)^2)
  change (∑ a : Vertex L, (torusFrequencyCorrelation K a)^2) =
    ∑ ψ : AddChar (Vertex L) ℂ, (torusCorrelationFourier K ψ)^2 at reindex
  have volume : (Fintype.card (Vertex L) : ℝ) = (L : ℝ)^4 := by simp [Vertex,Axis]
  rw [← reindex,volume] at h
  exact (eq_div_iff (by positivity : (L : ℝ)^4 ≠ 0)).mpr (by rw [mul_comm]; exact h.symm)

private theorem lowFrequency_card_le (m : ℕ) (hm : 0 < m) :
    ((Finset.univ.filter (fun a : Vertex L => frequencyRadius a ≤ m)).card : ℝ) ≤
      (3*(m : ℝ))^4 := by
  have same : (Finset.univ.filter (fun a : Vertex L => frequencyRadius a ≤ m)) =
      supBall (0 : Vertex L) m := by
    ext a
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using frequencyRadius_le_iff a m
  rw [same]
  have size : (supBall (0 : Vertex L) m).card ≤ (2*m+1)^4 := by
    by_cases h : 2*m < L
    · rw [supBall_card _ h]
    · have univ : (supBall (0 : Vertex L) m).card ≤ L^4 := by
        simpa [Vertex,Axis] using (Finset.card_le_univ (supBall (0 : Vertex L) m))
      exact univ.trans (Nat.pow_le_pow_left (by omega) _)
  have sizeR : ((supBall (0 : Vertex L) m).card : ℝ) ≤ (2*(m : ℝ)+1)^4 := by exact_mod_cast size
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  exact sizeR.trans (pow_le_pow_left₀ (by positivity) (by linarith only [m1]) 4)

/-- The finite-volume analogue of the logarithmic bubble estimate in
Aizenman–Fernández, Appendix A. The volume hypothesis is eventually
automatic at a fixed strictly subcritical coupling. -/
theorem torusBubble_le_log_susceptibility {N : ℕ} [NeZero (2*N)] (hL : 5 ≤ 2*N)
    {K A : ℝ} (hK : 0 < K) (hA : (16*K)⁻¹ ≤ A)
    (fits : torusSusceptibility (2*N) K ≤ (N : ℝ)) :
    torusBubble (2*N) K ≤ 81+80*A^2*Real.log (torusSusceptibility (2*N) K) := by
  let χ := torusSusceptibility (2*N) K
  let m := ⌈(N : ℝ)/χ⌉₊
  let g (a : Vertex (2*N)) := torusFrequencyCorrelation K a
  let P := Finset.univ.filter fun a : Vertex (2*N) => frequencyRadius a ≤ m
  let Q := Finset.univ.filter fun a : Vertex (2*N) => m < frequencyRadius a
  have chiOne : 1 ≤ χ := one_le_torusSusceptibility hK.le
  have chiPos : 0 < χ := zero_lt_one.trans_le chiOne
  have Npos : (0 : ℝ) < N := chiPos.trans_le fits
  have capOne : 1 ≤ (N : ℝ)/χ := (one_le_div chiPos).mpr fits
  have mPos : 0 < m := Nat.ceil_pos.mpr (div_pos Npos chiPos)
  have mFit : m ≤ N := Nat.ceil_le.mpr (div_le_self Npos.le chiOne)
  have mLe : (m : ℝ) ≤ 2*(N : ℝ)/χ := by
    have := (Nat.ceil_lt_add_one (div_nonneg Npos.le chiPos.le)).le
    change (m : ℝ) ≤ (N : ℝ)/χ+1 at this
    rw [mul_div_assoc]
    linarith only [this,capOne]
  have mLower : (N : ℝ)/χ ≤ (m : ℝ) := Nat.le_ceil _
  have mRealPos : (0 : ℝ) < m := by exact_mod_cast mPos
  have scale : Real.log (N : ℝ)-Real.log (m : ℝ) ≤ Real.log χ := by
    rw [← Real.log_div Npos.ne' mRealPos.ne']
    apply Real.log_le_log (div_pos Npos mRealPos)
    apply (div_le_iff₀ mRealPos).mpr
    have := (div_le_iff₀ chiPos).mp mLower
    rwa [mul_comm]
  have low : (∑ a ∈ P, (g a)^2) ≤ (3*(m : ℝ))^4*χ^2 := by
    calc
      _ ≤ ∑ _a ∈ P, χ^2 := Finset.sum_le_sum (fun a _ =>
        pow_le_pow_left₀ (torusFrequencyCorrelation_nonneg hL hK.le a)
          (torusFrequencyCorrelation_le_susceptibility hK.le a) 2)
      _ = (P.card : ℝ)*χ^2 := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (lowFrequency_card_le m mPos) (sq_nonneg _)
  have lowConstant : (∑ a ∈ P, (g a)^2)/(2*(N : ℝ))^4 ≤ 81 := by
    have powBound : (3*(m : ℝ))^4 ≤ (6*(N : ℝ)/χ)^4 := by
      apply pow_le_pow_left₀ (by positivity)
      calc
        _ ≤ 3*(2*(N : ℝ)/χ) := mul_le_mul_of_nonneg_left mLe (by norm_num)
        _ = _ := by ring
    calc
      _ ≤ (3*(m : ℝ))^4*χ^2/(2*(N : ℝ))^4 :=
        div_le_div_of_nonneg_right low (by positivity)
      _ ≤ (6*(N : ℝ)/χ)^4*χ^2/(2*(N : ℝ))^4 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right powBound (sq_nonneg _)) (by positivity)
      _ = 81/χ^2 := by field_simp [chiPos.ne',Npos.ne']; ring
      _ ≤ _ := div_le_self (by norm_num) (one_le_pow₀ chiOne)
  have half : (2*N)/2 = N := by omega
  have high : (∑ a ∈ Q, (g a)^2)/(2*(N : ℝ))^4 ≤ 80*A^2*Real.log χ := by
    have envelope (a : Vertex (2*N)) (ne : a ≠ 0) :
        g a ≤ A*((2*N : ℕ) : ℝ)^2/(frequencyRadius a : ℝ)^2 := by
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using torusFrequencyCorrelation_ir_upper hL hK hA a ne
    have spec := frequency_high_square_sum_bound (L := 2*N)
      (torusFrequencyCorrelation_nonneg hL hK.le) envelope
      m mPos (by rw [half]; exact mFit)
    rw [half] at spec
    push_cast at spec
    calc
      _ ≤ 80*A^2*(2*(N : ℝ))^4*(Real.log (N : ℝ)-Real.log (m : ℝ))/(2*(N : ℝ))^4 :=
        div_le_div_of_nonneg_right spec (by positivity)
      _ = 80*A^2*(Real.log (N : ℝ)-Real.log (m : ℝ)) := by field_simp [Npos.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left scale (by positivity)
  have sumSplit : (∑ a : Vertex (2*N), (g a)^2) =
      (∑ a ∈ P, (g a)^2)+(∑ a ∈ Q, (g a)^2) := by
    have eq := Finset.sum_filter_add_sum_filter_not
      (s := (Finset.univ : Finset (Vertex (2*N)))) (fun a => frequencyRadius a ≤ m) (fun a => (g a)^2)
    simpa only [P,Q,not_le] using eq.symm
  rw [torusBubble_eq_frequency_square hL hK.le,sumSplit,add_div]
  push_cast
  exact add_le_add lowConstant high

end
end PaperA.Ising.GaussianReflection
-/
-- P1 END PaperA.IsingTorusSusceptibilityBubble

-- P1 SOURCE PaperA.NativeCriticalBulkMagnetization block
/-
module

public import PaperA.NativeProtectionGhostBoundary
public import PaperA.IsingXiBoxEmbedding
public import Mathlib.Topology.Order.MonotoneConvergence

/-! The bulk magnetization at positive field is the limit of free
lattice cubes, and it bounds every dominated embedded finite graph. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.FreeLatticeBox

noncomputable section
open scoped NNReal Classical BigOperators Topology
open Filter PaperA.Ising.StaticWinding PaperA.FK

def latticeFreeBoxField (K : ℝ≥0) (r : ℕ) (h : ℝ) : ℝ :=
  fieldIsingMagnetization (boxGraph r) (fun _ => (K : ℝ)) (fun _ => h) (center r) 1

private theorem latticeFreeBoxField_le_one (K : ℝ≥0) (r : ℕ) (h : ℝ) :
    latticeFreeBoxField K r h ≤ 1 := by
  unfold latticeFreeBoxField fieldIsingMagnetization
  apply (div_le_iff₀ (fieldIsingPartition_pos _ _ _ _)).mpr
  rw [one_mul,fieldIsingPartition]
  apply Finset.sum_le_sum
  intro σ _
  apply mul_le_of_le_one_left
  · unfold fieldIsingWeight isingWeight
    positivity
  · unfold spinSign
    split <;> norm_num

theorem latticeFreeBoxField_mono_radius (K : ℝ≥0) {h : ℝ} (hh : 0 ≤ h) :
    Monotone (fun r => latticeFreeBoxField K r h) := by
  intro r s size
  have monotone := field_magnetization_le_of_embedding (centerEmbedding size)
    (K := fun _ => (K : ℝ)) (J := fun _ => (K : ℝ))
    (b := fun _ => h) (c := fun _ => h)
    (fun _ => K.property) (fun _ => K.property) (fun _ => hh) (fun _ => hh)
    (fun _ => le_rfl) (fun _ => le_rfl) (center r)
  have mapCenter : (centerEmbedding size).vertex (center r) = center s :=
    centerVertices_center size
  rw [mapCenter] at monotone
  exact monotone

/-- Full-space magnetization obtained from the free exhaustion at a
nonnegative uniform field. -/
def latticeBulkMagnetization (K : ℝ≥0) (h : ℝ) : ℝ :=
  ⨆ r : ℕ, latticeFreeBoxField K r h

theorem latticeFreeBoxField_tendsto_bulk (K : ℝ≥0) {h : ℝ} (hh : 0 ≤ h) :
    Tendsto (fun r => latticeFreeBoxField K r h) atTop (𝓝 (latticeBulkMagnetization K h)) :=
  tendsto_atTop_ciSup (latticeFreeBoxField_mono_radius K hh)
    ⟨1,by rintro _ ⟨r,rfl⟩; exact latticeFreeBoxField_le_one K r h⟩

theorem latticeFreeBoxField_le_bulk (K : ℝ≥0) (h : ℝ) (r : ℕ) :
    latticeFreeBoxField K r h ≤ latticeBulkMagnetization K h :=
  le_ciSup (⟨1,by rintro _ ⟨s,rfl⟩; exact latticeFreeBoxField_le_one K s h⟩ :
    BddAbove (Set.range fun s => latticeFreeBoxField K s h)) r

theorem field_magnetization_le_latticeBulk_of_embedding
    {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E} {r : ℕ}
    (i : G.Embedding (boxGraph r)) (u : V) (atCenter : i.vertex u = center r)
    {K : ℝ≥0} {J : E → ℝ} {h : ℝ} (hh : 0 ≤ h)
    (ferro : ∀ e, 0 ≤ J e) (upper : ∀ e, J e ≤ (K : ℝ)) :
    fieldIsingMagnetization G J (fun _ => h) u 1 ≤ latticeBulkMagnetization K h := by
  have monotone := field_magnetization_le_of_embedding i
    (J := fun _ => (K : ℝ)) (b := fun _ => h) (c := fun _ => h)
    ferro (fun _ => K.property) (fun _ => hh) (fun _ => hh) upper (fun _ => le_rfl) u
  rw [atCenter] at monotone
  exact monotone.trans (latticeFreeBoxField_le_bulk K h r)

end
end PaperA.Ising.FreeLatticeBox
-/
-- P1 END PaperA.NativeCriticalBulkMagnetization

-- P1 SOURCE PaperA.NativeCriticalFieldDyadicStep block
/-
module

public import PaperA.NativeCriticalFieldBoxInterpolation
public import PaperA.NativeCriticalSharpCut
public import PaperA.NativeCriticalBulkMagnetization
public import PaperA.IsingFieldLocalBoundary

/-! Closing the finite comparison in the dyadic critical-field
recursion on the native four-dimensional lattice box. -/

@[expose] public section
namespace PaperA.LowTemperature
noncomputable section

open scoped Classical NNReal Topology ENNReal
open Filter PaperA.FK PaperA.Cubical PaperA.CompletePauliLift
open PaperA.Ising PaperA.Ising.Xi PaperA.Ising.FreeLatticeBox PaperA.Ising.StaticWinding
open PaperA.ThermalFrame PaperA.ThermalDynamics

private theorem centered_inner (r : ℕ) (v : BoxVertex r) (j : Axis) :
    let fit : r ≤ 4*(2*r)+1 := by omega
    7*r+1 ≤ (centerVertices fit v j).val ∧ (centerVertices fit v j).val ≤ 9*r+1 := by
  intro fit
  rw [centerVertices_val]
  have := (v j).isLt
  omega

private def innerCubeEmbedding (r : ℕ) :
    (boxGraph r).Embedding (interiorGraph (boxGraph (4*(2*r)+1)) (latticePlusInterior (2*r))) := by
  let R := 4*(2*r)+1
  let T := latticePlusInterior (2*r)
  let i : (boxGraph r).Embedding (boxGraph R) := centerEmbedding (by dsimp [R]; omega)
  have inside (v : BoxVertex r) : i.vertex v ∈ T := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, fun j => ?_⟩
    have h := centered_inner r v j
    change 7*r+1 ≤ (i.vertex v j).val ∧ (i.vertex v j).val ≤ 9*r+1 at h
    omega
  exact {
    vertex := ⟨fun v => ⟨i.vertex v, inside v⟩, fun _ _ h => i.vertex.injective (congrArg Subtype.val h)⟩
    edge := ⟨fun e => ⟨i.edge e, ⟨(i.src_eq e).symm ▸ inside _, (i.dst_eq e).symm ▸ inside _⟩⟩,
      fun _ _ h => i.edge.injective (congrArg Subtype.val h)⟩
    src_eq := fun e => Subtype.ext (i.src_eq e)
    dst_eq := fun e => Subtype.ext (i.dst_eq e) }

private theorem innerCubeEmbedding_inner (r : ℕ) (v : BoxVertex r) :
    criticalInnerSite ((innerCubeEmbedding r).vertex v) := by
  intro j
  exact centered_inner r v j

private theorem latticeBoxPlusField_nonneg (K : ℝ≥0) (r : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    0 ≤ latticeBoxPlusField K r h := by
  let G := boxGraph (4*r+1)
  let T := latticePlusInterior r
  let J := interiorGraph G T
  let w (e : InteriorBond G T) := (K : ℝ)
  let b (u : ↥T) := exteriorSpinField G T (fun _ => (K : ℝ)) 0 u + h
  have zero : fieldIsingMagnetization J w (fun _ => 0) (latticePlusCenter r) 1 = 0 := by
    have eq : fieldIsingMagnetization J w (fun _ => 0) (latticePlusCenter r) 1 =
        fieldIsingMagnetization J w (fun _ => 0) (latticePlusCenter r) 0 := by
      simp [fieldIsingMagnetization,fieldIsingPartition,fieldIsingWeight,fieldSpinScore]
    exact eq.trans (fieldIsingMagnetization_zero J w (fun _ => 0) _)
  have bpos (u : ↥T) : 0 ≤ b u :=
    add_nonneg (exteriorSpinField_all_plus_nonneg G T _ (fun _ => K.property) u) hh
  have compare := fieldIsingMagnetization_le_of_weights J
    (K := w) (J := w) (a := fun _ => 0) (b := b) (fun _ => K.property)
    (fun _ => le_rfl) (fun _ => le_rfl) bpos (latticePlusCenter r)
  have same : fieldIsingMagnetization J w b (latticePlusCenter r) 1 = latticeBoxPlusField K r h := by
    unfold latticeBoxPlusField plusBoxField b w J G T
    congr!
  rwa [zero, same] at compare

set_option maxHeartbeats 850000 in
/-- Local contraction handles the second comparison of the dyadic
recursion, including the fixed exterior of the native model. -/
theorem latticeBoxPlusField_critical_step_of_cut (K : ℝ≥0) (r : ℕ)
    {drop low high : ℝ} (drop_pos : 0 < drop) (drop_le : drop ≤ (K : ℝ))
    (low_nonneg : 0 ≤ low) (fields : low ≤ high)
    (slope : (8 : ℝ) * latticeBoxPlusField K r high ≤ (high-low)/drop)
    (cut : HasNativeSmallExitCut ((K : ℝ)-drop) r) :
    latticeBoxPlusField K (2*r) low ≤
      latticeBoxPlusField K r high / 4 + latticeBulkMagnetization K high := by
  let R := 4*(2*r)+1
  let J := boxGraph R
  let T := latticePlusInterior (2*r)
  let G := interiorGraph J T
  let u := latticePlusCenter (2*r)
  let i := innerCubeEmbedding r
  have fit : r ≤ R := by dsimp [R]; omega
  let j := centerEmbedding fit
  let b : ↥T → ℝ := exteriorSpinField J T (fun _ => (K : ℝ)) 0
  let w := criticalInnerCouplings K r drop
  let M := latticeBoxPlusField K r high
  have high₀ := low_nonneg.trans fields
  have M₀ : 0 ≤ M := latticeBoxPlusField_nonneg K r high₀
  obtain ⟨A, hCenter, hA, hCut⟩ := cut
  let S := A.map i.vertex
  have centerEq : i.vertex (center r) = u := Subtype.ext (centerVertices_center fit)
  have root : u ∈ S := Finset.mem_map.mpr ⟨center r,hCenter,centerEq⟩
  have coverJ (e : BoxBond R) (he : J.src e ∈ A.map j.vertex ∨ J.dst e ∈ A.map j.vertex) :
      e ∈ Set.range j.edge :=
    centerEmbedding_covers_interior fit A
      (fun v hv => (not_mem_boxOuterBoundary_iff v).mp (Finset.disjoint_left.mp hA hv)) e he
  have geom (e : InteriorBond J T) (he : G.src e ∈ S ∨ G.dst e ∈ S) :
      e ∈ Set.range i.edge := by
    have mapMem (v : ↥T) (hv : v ∈ S) : v.val ∈ A.map j.vertex := by
      obtain ⟨a, ha, eq⟩ := Finset.mem_map.mp hv
      exact Finset.mem_map.mpr ⟨a,ha,congrArg Subtype.val eq⟩
    obtain ⟨f,hf⟩ := coverJ e.val
      (he.elim (fun h => Or.inl (mapMem _ h)) (fun h => Or.inr (mapMem _ h)))
    exact ⟨f, Subtype.ext hf⟩
  have bZero (v : ↥T) (hv : v ∈ S) : b v = 0 := by
    apply exteriorSpinField_all_plus_outside_boundary
    intro bound
    obtain ⟨e,he⟩ := (Finset.mem_filter.mp bound).2
    obtain ⟨a,ha,eq⟩ := Finset.mem_map.mp hv
    have point : v.val ∈ A.map j.vertex := Finset.mem_map.mpr ⟨a,ha,congrArg Subtype.val eq⟩
    rcases (Finset.mem_filter.mp he).2 with ⟨hs,hd⟩ | ⟨hd,hs⟩
    · obtain ⟨f,eqf⟩ := coverJ e (Or.inl (hs.symm ▸ point))
      apply hd
      exact eqf ▸ (i.edge f).property.2
    · obtain ⟨f,eqf⟩ := coverJ e (Or.inr (hd.symm ▸ point))
      apply hs
      exact eqf ▸ (i.edge f).property.1
  have ferro (e : InteriorBond J T) : 0 ≤ w e ∧ w e ≤ (K : ℝ) := by
    unfold w criticalInnerCouplings changedBondSlope
    split
    · rw [mul_one]
      exact ⟨sub_nonneg.mpr drop_le,sub_le_self _ drop_pos.le⟩
    · rw [mul_zero,sub_zero]
      exact ⟨K.property,le_rfl⟩
  have smallCoupling (e : BoxBond r) : w (i.edge e) = (K : ℝ)-drop := by
    have src : criticalInnerSite (G.src (i.edge e)) := by
      rw [i.src_eq]
      exact innerCubeEmbedding_inner r _
    have dst : criticalInnerSite (G.dst (i.edge e)) := by
      rw [i.dst_eq]
      exact innerCubeEmbedding_inner r _
    have mem : i.edge e ∈ criticalInnerBonds r := Finset.mem_filter.mpr ⟨Finset.mem_univ _,src,dst⟩
    simp [w,criticalInnerCouplings,changedBondSlope,mem]
  have cutBound : (∑ e : InteriorBond J T × ↥T × ↥T,
      exitWeight G (fun f => Real.tanh (w f)) S u e) ≤ (1 : ℝ)/4 := by
    have eq := i.sum_exitWeight_map (fun f => Real.tanh (w f)) A (center r) geom
    rw [centerEq, show (fun f => Real.tanh (w f)) ∘ i.edge =
        (fun _ => Real.tanh ((K : ℝ)-drop)) from funext (fun e => congrArg Real.tanh (smallCoupling e))] at eq
    exact (eq.trans_le hCut).trans (by norm_num)
  have exterior (e : InteriorBond J T) (a z : ↥T) (he : Crosses G S e a z) :
      fieldIsingMagnetization G w b z 1 ≤ M := by
    have incident : G.src e ∈ S ∨ G.dst e ∈ S :=
      he.2.2.elim (fun h => Or.inl (h.1.symm ▸ he.1)) (fun h => Or.inr (h.2.symm ▸ he.1))
    obtain ⟨f,rfl⟩ := geom e incident
    have zIn : criticalInnerSite z := by
      rcases he.2.2 with he | he
      · rw [← he.2,i.dst_eq]
        exact innerCubeEmbedding_inner r _
      · rw [← he.1,i.src_eq]
        exact innerCubeEmbedding_inner r _
    have bound := latticeBoxPlusField_inner_le K r high₀ z zIn
    have comparison := fieldIsingMagnetization_le_of_weights G
      (K := w) (J := fun _ => (K : ℝ)) (a := b) (b := fun x => b x + high)
      (fun e => (ferro e).1) (exteriorSpinField_all_plus_nonneg J T _ (fun _ => K.property))
      (fun e => (ferro e).2) (fun x => le_add_of_nonneg_right high₀) z
    have same : fieldIsingMagnetization G (fun _ => (K : ℝ)) (fun x => b x + high) z 1 =
        plusBoxField J T (fun _ => (K : ℝ)) z high := by
      unfold plusBoxField b G
      congr!
    rw [same] at comparison
    exact comparison.trans bound
  have ghs (F : ↥T → ℝ) (hF : ∀ v, 0 ≤ F v) (x y z : ↥T) :
      fieldTripleResponse G w F x y z ≤ 0 := by
    rw [fieldTripleResponse_eq_centered]
    exact centeredSpin_triple_nonpos G w (fun e => (ferro e).1) F hF x y z
  have boundary := field_boundary_gain_le_local_cut_of_GHS G w (fun e => (ferro e).1) ghs
    (fun _ => high) b (fun _ => high₀) (exteriorSpinField_all_plus_nonneg J T _ (fun _ => K.property))
    S root bZero (M := M) exterior
  have cap := (mul_le_mul_of_nonneg_right cutBound M₀).trans_eq (by ring : ((1 : ℝ)/4)*M = M/4)
  have bulk : fieldIsingMagnetization G w (fun _ => high) u 1 ≤ latticeBulkMagnetization K high :=
    field_magnetization_le_latticeBulk_of_embedding
    (interiorGraphEmbedding J T) u rfl (K := K) (J := w) (h := high)
      high₀ (fun e => (ferro e).1) (fun e => (ferro e).2)
  have interpolation := latticeBoxPlusField_le_criticalInnerModel K r drop_pos drop_le low_nonneg fields
    (M := M) M₀ le_rfl slope
  have finish : fieldIsingMagnetization G w (fun x => b x + high) u 1 ≤ M/4 + latticeBulkMagnetization K high := by
    rw [show (fun x : ↥T => b x + high) = (fun x => high + b x) from funext (fun _ => add_comm _ _)]
    linarith only [boundary,cap,bulk]
  exact interpolation.trans (by convert finish using 1 <;> congr!)

/-- Once the quantitative sharp length is available, all finite dyadic
steps hold for a common large enough field amplitude and starting size. -/
theorem criticalDyadicFieldStep_of_nativeSharpCut
    (sharp : NativeNearCriticalSharpCut) {C : ℝ} (hC : 1 ≤ C) :
    ∃ H₀ ≥ (1 : ℝ), ∃ n₀ : ℕ, ∀ H ≥ H₀, ∀ k ≥ n₀, 16 ≤ (2 : ℕ)^k →
      let K : ℝ≥0 := ⟨plusCriticalCoupling,plusCriticalCoupling_pos.le⟩
      latticeBoxPlusField K (2^k) (criticalBootstrapField H (2^k)) ≤
        (12*C*H)*criticalPlusEnvelope (2^k) →
      latticeBoxPlusField K (2^(k+1)) (criticalBootstrapField H (2^(k+1))) ≤
        latticeBoxPlusField K (2^k) (criticalBootstrapField H (2^k))/4 +
          latticeBulkMagnetization K (criticalBootstrapField H (2^k)) := by
  obtain ⟨B,hB,large⟩ := criticalDyadicCutCoupling_hasSmallExitCut_of_sharpCut sharp
  obtain ⟨R,ready⟩ := eventually_atTop.mp (large B le_rfl)
  let D := 192*C*B^2
  let H₀ := max 1 (Real.sqrt D)
  refine ⟨H₀,le_max_left _ _,R,?_⟩
  intro H hH k hk hr K estimate
  let r : ℕ := 2^k
  have rk : k ≤ r := by
    dsimp [r]
    exact Nat.le_of_lt (Nat.lt_two_pow_self (n := k))
  have hReady := ready r (hk.trans rk)
  let drop := (B * Real.log ((2*r : ℕ) : ℝ) / ((2*r : ℕ) : ℝ))^2
  have eqDrop : criticalDyadicCutCoupling B r = (K : ℝ)-drop := by
    unfold criticalDyadicCutCoupling drop
    push_cast <;> rfl
  rw [eqDrop] at hReady
  have strict : (K : ℝ) - drop < (K : ℝ) := hReady.2.1
  have dropPos : 0 < drop := by linarith only [strict]
  have dropLe : drop ≤ (K : ℝ) := by
    have half : 0 ≤ (K : ℝ) := K.property
    have lower : (K : ℝ) / 2 ≤ (K : ℝ) - drop := hReady.1
    linarith only [lower, half]
  have Hnonneg : 0 ≤ H := zero_le_one.trans ((le_max_left _ _).trans hH)
  have Bpos : 0 < B := zero_lt_one.trans_le hB
  have Dnonneg : 0 ≤ D := by dsimp [D]; positivity [zero_le_one.trans hC]
  have q : D ≤ H^2 := by
    rw [← Real.sq_sqrt Dnonneg]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) ((le_max_right _ _).trans hH) 2
  have coeff : 2 * (8 : ℝ) * (12*C*H) * B^2 ≤ H^3 := by
    have p := mul_le_mul_of_nonneg_right q Hnonneg
    dsimp [D] at p
    nlinarith only [p]
  have hLow : 0 ≤ criticalBootstrapField H (2*r) := by unfold criticalBootstrapField; positivity
  have hHigh : 0 ≤ criticalBootstrapField H r := by unfold criticalBootstrapField; positivity
  have order := (criticalBootstrapField_double_le_half Hnonneg hr).trans
    (show criticalBootstrapField H r / 2 ≤ criticalBootstrapField H r by linarith)
  have slope := (mul_le_mul_of_nonneg_left estimate (by norm_num : (0 : ℝ) ≤ 8)).trans
    (criticalBootstrapField_interpolation_slope Hnonneg Bpos (by positivity [zero_le_one.trans hC])
      8 (by simpa using coeff) hr)
  rw [pow_succ, Nat.mul_comm (2^k) 2]
  exact latticeBoxPlusField_critical_step_of_cut K r dropPos dropLe hLow order slope hReady.2.2

/-- The critical protection lower bound in III.1, with the two
four-dimensional statistical-mechanical estimates stated on the
native models. -/
theorem native_memory_critical_lower_of_bulk_and_sharpCut
    (F : NativeLowTemperatureFamily) {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε)
    (cap : ∀ L [NeZero L] (hL : 5 ≤ L), (F plusCriticalPenalty L hL).rates.gamma0 = γ)
    {C hMax : ℝ} (hC : 1 ≤ C) (hMaxPos : 0 < hMax) (hMaxOne : hMax ≤ 1)
    (bulk : ∀ h : ℝ, 0 < h → h ≤ hMax →
      latticeBulkMagnetization ⟨plusCriticalCoupling,plusCriticalCoupling_pos.le⟩ h ≤
        C * (h^(1/3 : ℝ) * |Real.log h|))
    (sharp : NativeNearCriticalSharpCut) :
    ∃ A > (0 : ℝ), ∀ᶠ L : ℕ in atTop,
      ENNReal.ofReal (ε / (A * γ * (L : ℝ)^2 * (Real.log L)^5)) ≤
        nativeLowTemperatureLife F plusCriticalPenalty ε .prescribed L := by
  obtain ⟨H₀,hH₀,n₀,step⟩ := criticalDyadicFieldStep_of_nativeSharpCut sharp hC
  exact native_memory_critical_lower_of_dyadic_field_recursion F hγ hε cap _
    hC hH₀ hMaxPos hMaxOne n₀ bulk (fun H hH k hk hr _ => step H hH k hk hr)

end
end PaperA.LowTemperature
-/
-- P1 END PaperA.NativeCriticalFieldDyadicStep

-- P1 SOURCE PaperA.NativeCriticalFieldRecursion block
/-
module

public import PaperA.NativeMemoryThreshold
public import PaperA.IsingFieldPlusDomain
public import PaperA.IsingCriticalFieldInterpolation
public import Mathlib.Data.Nat.Log

/-! The finite plus-box external field and the dyadic induction for the
critical lower lifetime in III.1. The magnetic field estimate and the
finite-size magnetic recursion are separate inputs. -/

@[expose] public section
namespace PaperA.LowTemperature
noncomputable section

open scoped Classical ENNReal NNReal
open Filter PaperA.Ising PaperA.Ising.Xi PaperA.Ising.StaticWinding PaperA.Ising.FreeLatticeBox
open PaperA.FK PaperA.CompletePauliLift PaperA.Targets
open PaperA.ThermalFrame PaperA.ThermalDynamics

private theorem plus_field_zero {V E : Type*} [Fintype V] [Fintype E]
    (G : Graph V E) (B : Finset V) (J : E → ℝ) (u : ↥B) :
    plusBoxField G B J u 0 = conditionalCenterMean G B J u 0 := by
  have zeroField : (fun x : ↥B => exteriorSpinField G B J 0 x + 0) =
      exteriorSpinField G B J 0 := funext fun _ => add_zero _
  rw [plusBoxField, zeroField]
  exact (conditionalCenterMean_eq_field G B J u 0).symm

/-- Uniform bulk field added to the boundary field of the native lattice box. -/
def latticeBoxPlusField (K : ℝ≥0) (r : ℕ) (h : ℝ) : ℝ :=
  plusBoxField (boxGraph (4*r+1)) (latticePlusInterior r) (fun _ => (K : ℝ)) (latticePlusCenter r) h

theorem latticeBoxPlusField_zero (K : ℝ≥0) (r : ℕ) :
    latticeBoxPlusField K r 0 = latticeBoxPlus K r :=
  plus_field_zero (boxGraph (4*r+1)) (latticePlusInterior r) (fun _ => (K : ℝ)) (latticePlusCenter r)

private theorem plusBoxField_mono {V E : Type*} [Fintype V] [Fintype E]
    (G : Graph V E) (B : Finset V) (J : E → ℝ) (u : ↥B) (ferro : ∀ e, 0 ≤ J e) :
    Monotone (plusBoxField G B J u) := by
  intro a b hab
  exact fieldIsingAverage_site_mono (interiorGraph G B) (fun e => J e.val)
    (fun e => ferro e.val) (fun x => add_le_add_right hab (exteriorSpinField G B J 0 x)) u

theorem latticeBoxPlusField_mono (K : ℝ≥0) (r : ℕ) : Monotone (latticeBoxPlusField K r) :=
  plusBoxField_mono (boxGraph (4*r+1)) (latticePlusInterior r) (fun _ => (K : ℝ))
    (latticePlusCenter r) (fun _ => K.property)

private theorem plusBoxField_le_one {V E : Type*} [Fintype V] [Fintype E]
    (G : Graph V E) (B : Finset V) (J : E → ℝ) (u : ↥B) (h : ℝ) :
    plusBoxField G B J u h ≤ 1 := by
  unfold plusBoxField fieldIsingMagnetization
  apply (div_le_iff₀ (fieldIsingPartition_pos _ _ _ _)).2
  rw [one_mul, fieldIsingPartition]
  apply Finset.sum_le_sum
  intro σ _
  apply mul_le_of_le_one_left
  · unfold fieldIsingWeight isingWeight
    positivity
  · unfold spinSign
    split <;> norm_num

theorem latticeBoxPlusField_le_one (K : ℝ≥0) (r : ℕ) (h : ℝ) : latticeBoxPlusField K r h ≤ 1 :=
  plusBoxField_le_one (boxGraph (4*r+1)) (latticePlusInterior r) (fun _ => (K : ℝ)) (latticePlusCenter r) h

def criticalPlusEnvelope (r : ℕ) : ℝ :=
  Real.sqrt (Real.log (r : ℝ)^5) / (r : ℝ)

def criticalBootstrapField (H : ℝ) (r : ℕ) : ℝ :=
  (H * Real.sqrt (Real.log (r : ℝ)^3) / (r : ℝ))^3

private theorem envelope_le_twice {r s : ℕ} (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ 2*r) :
    criticalPlusEnvelope r ≤ 2 * criticalPlusEnvelope s := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hsR : (0 : ℝ) < s := by exact_mod_cast (hr.trans_le hrs)
  have le : (r : ℝ) ≤ s := by exact_mod_cast hrs
  have hsr : (s : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast hs
  let h (n : ℕ) := Real.sqrt (Real.log (n : ℝ)^5)
  have log_nonneg : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (by exact_mod_cast hr)
  have inc : h r ≤ h s := Real.sqrt_le_sqrt (pow_le_pow_left₀ log_nonneg (Real.log_le_log hrR le) _)
  calc
    _ ≤ h s / (r : ℝ) := div_le_div_of_nonneg_right inc hrR.le
    _ ≤ 2 * criticalPlusEnvelope s := by
      change h s / (r : ℝ) ≤ 2 * (h s / (s : ℝ))
      rw [← mul_div_assoc]
      apply (div_le_div_iff₀ hrR hsR).2
      simpa only [mul_assoc, mul_comm 2 (h s)] using
        mul_le_mul_of_nonneg_left hsr (Real.sqrt_nonneg _)

private theorem log_sqrt_cube_eq_sqrt_fifth {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt (x^3) * x = Real.sqrt (x^5) := by
  rw [show (5 : ℕ) = 3 + 2 from rfl, pow_add, Real.sqrt_mul (pow_nonneg hx _), Real.sqrt_sq hx]

theorem criticalBootstrapField_double_le_half {H : ℝ} (hH : 0 ≤ H) {r : ℕ} (hr : 16 ≤ r) :
    criticalBootstrapField H (2*r) ≤ criticalBootstrapField H r / 2 := by
  let x : ℝ := r
  let ℓ := Real.log x
  let ℓ₂ := Real.log (2*x)
  let base := H * Real.sqrt (ℓ^3) / x
  let base₂ := H * Real.sqrt (ℓ₂^3) / (2*x)
  have hx : (16 : ℝ) ≤ x := by dsimp only [x]; exact_mod_cast hr
  have hxp : 0 < x := by linarith
  have hℓ : 0 ≤ ℓ := Real.log_nonneg (by linarith)
  have hℓ₂ : 0 ≤ ℓ₂ := Real.log_nonneg (by linarith)
  have log16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2^(4 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hlog : 4 * Real.log 2 ≤ ℓ := log16 ▸ Real.log_le_log (by norm_num) hx
  have logScale : ℓ₂ ≤ (5/4 : ℝ) * ℓ := by
    dsimp only [ℓ₂, ℓ]
    rw [Real.log_mul (by norm_num) hxp.ne']
    change 4 * Real.log 2 ≤ Real.log x at hlog
    linarith only [hlog]
  have square : ℓ₂^3 ≤ ((3/2 : ℝ) * Real.sqrt (ℓ^3))^2 := by
    rw [mul_pow, Real.sq_sqrt (pow_nonneg hℓ _)]
    refine (pow_le_pow_left₀ hℓ₂ logScale _).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hℓ _)
  have root : Real.sqrt (ℓ₂^3) ≤ (3/2 : ℝ) * Real.sqrt (ℓ^3) :=
    (Real.sqrt_le_sqrt square).trans_eq (Real.sqrt_sq (by positivity))
  have base₀ : 0 ≤ base := by dsimp only [base]; positivity
  have scaled : base₂ ≤ (3/4 : ℝ) * base := by
    calc
      _ ≤ H * ((3/2 : ℝ) * Real.sqrt (ℓ^3)) / (2*x) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left root hH) (by positivity)
      _ = _ := by dsimp only [base]; ring
  unfold criticalBootstrapField
  push_cast
  change base₂^3 ≤ base^3 / 2
  refine (pow_le_pow_left₀ (by dsimp only [base₂]; positivity) scaled 3).trans ?_
  rw [mul_pow, show base^3 / 2 = (1/2 : ℝ) * base^3 by ring]
  exact mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg base₀ _)

private theorem criticalBootstrapField_div_couplingDrop {H B : ℝ} (hB : 0 < B) {r : ℕ} (hr : 1 < r) :
    criticalBootstrapField H r / (B * Real.log (r : ℝ) / (r : ℝ))^2 =
      (H^3/B^2) * criticalPlusEnvelope r := by
  let x : ℝ := r
  let ℓ := Real.log x
  have hX : 1 < x := by dsimp only [x]; exact_mod_cast hr
  have hx : 0 < x := by linarith
  have hℓ : 0 < ℓ := Real.log_pos hX
  let s := Real.sqrt (ℓ^3)
  have hs : s^2 = ℓ^3 := Real.sq_sqrt (pow_nonneg hℓ.le _)
  unfold criticalBootstrapField criticalPlusEnvelope
  change (H * s / x)^3 / (B * ℓ / x)^2 = (H^3/B^2) * (Real.sqrt (ℓ^5) / x)
  rw [← log_sqrt_cube_eq_sqrt_fifth hℓ.le]
  change (H * s / x)^3 / (B * ℓ / x)^2 = (H^3/B^2) * (s * ℓ / x)
  field_simp [hx.ne', hℓ.ne', hB.ne']
  rw [show s^3 = s * ℓ^3 by rw [pow_succ, hs, mul_comm]]
  ring

/-- The critical field schedule has enough slope to offset the finite
interpolation bound when the small-box magnetization satisfies the induction
estimate. This comparison uses the unrounded coupling difference. -/
theorem criticalBootstrapField_interpolation_slope {H B A : ℝ}
    (hH : 0 ≤ H) (hB : 0 < B) (hA : 0 ≤ A) (D : ℕ)
    (coeff : 2 * (D : ℝ) * A * B^2 ≤ H^3) {r : ℕ} (hr : 16 ≤ r) :
    (D : ℝ) * (A * criticalPlusEnvelope r) ≤
      (criticalBootstrapField H r - criticalBootstrapField H (2*r)) /
        (B * Real.log ((2*r : ℕ) : ℝ) / ((2*r : ℕ) : ℝ))^2 := by
  have hsize : 1 < 2*r := by omega
  have hsizeR : (1 : ℝ) < ((2*r : ℕ) : ℝ) := by exact_mod_cast hsize
  have hpos : 0 < (B * Real.log ((2*r : ℕ) : ℝ) / ((2*r : ℕ) : ℝ))^2 := by
    positivity [Real.log_pos hsizeR]
  have scale : criticalPlusEnvelope r ≤ 2 * criticalPlusEnvelope (2*r) :=
    envelope_le_twice (by omega) (by omega) le_rfl
  have c := (le_div_iff₀ (pow_pos hB 2)).mpr coeff
  calc
    _ ≤ (2 * (D : ℝ) * A) * criticalPlusEnvelope (2*r) := by
      have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left scale hA)
        (by positivity : 0 ≤ (D : ℝ))
      exact h.trans_eq (by ring)
    _ ≤ (H^3/B^2) * criticalPlusEnvelope (2*r) := by
      exact mul_le_mul_of_nonneg_right c (by unfold criticalPlusEnvelope; positivity)
    _ = criticalBootstrapField H (2*r) /
        (B * Real.log ((2*r : ℕ) : ℝ) / ((2*r : ℕ) : ℝ))^2 :=
      (criticalBootstrapField_div_couplingDrop hB hsize).symm
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith [criticalBootstrapField_double_le_half hH hr]) hpos.le

private theorem criticalBootstrapField_shape {H : ℝ} (hH : 1 ≤ H) {r : ℕ} (hr : 1 ≤ r)
    (hlog : 1 ≤ Real.log (r : ℝ)) (hsmall : criticalBootstrapField H r ≤ 1) :
    0 < criticalBootstrapField H r ∧ criticalBootstrapField H r ≤ 1 ∧
      criticalBootstrapField H r ^ (1 / 3 : ℝ) * |Real.log (criticalBootstrapField H r)| ≤
        3 * H * criticalPlusEnvelope r := by
  have hHp : 0 < H := by linarith
  let x : ℝ := r
  let ℓ := Real.log x
  let b := H * Real.sqrt (ℓ^3) / x
  have hx : 1 ≤ x := by dsimp only [x]; exact_mod_cast hr
  have hxp : 0 < x := by linarith
  have hℓ : 0 < ℓ := by dsimp [ℓ, x]; linarith
  have hℓ1 : 1 ≤ ℓ := hlog
  have hb : 0 < b := by dsimp only [b]; positivity
  have root_le : 1 ≤ Real.sqrt (ℓ^3) := by
    rw [← Real.sqrt_one]
    apply Real.sqrt_le_sqrt
    simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hℓ1 3
  have lower : x⁻¹ ≤ b := by
    rw [← one_div]
    apply div_le_div_of_nonneg_right _ hxp.le
    exact (one_mul (1 : ℝ)).symm.le.trans (mul_le_mul hH root_le (by norm_num) hHp.le)
  change 0 < b^3 ∧ b^3 ≤ 1 ∧ (b^3) ^ (1/3 : ℝ) * |Real.log (b^3)| ≤ _
  have hb3 : b^3 ≤ 1 := hsmall
  have logBound : |Real.log (b^3)| ≤ 3 * ℓ := by
    have compare := Real.log_le_log (inv_pos.mpr hxp) lower
    rw [Real.log_inv] at compare
    rw [abs_of_nonpos (Real.log_nonpos (pow_nonneg hb.le _) hb3), Real.log_pow]
    norm_num
    change -Real.log x ≤ Real.log b at compare
    dsimp only [ℓ]
    linarith only [compare]
  have root : (b^3) ^ (1/3 : ℝ) = b := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le, show ((3 : ℕ) : ℝ) * (1/3) = 1 by norm_num,
      Real.rpow_one]
  refine ⟨pow_pos hb _, hb3, ?_⟩
  rw [root]
  calc
    _ ≤ b * (3*ℓ) := mul_le_mul_of_nonneg_left logBound hb.le
    _ = _ := by
      unfold criticalPlusEnvelope
      change H * Real.sqrt (ℓ^3) / x * (3*ℓ) = 3 * H * (Real.sqrt (ℓ^5) / x)
      rw [← log_sqrt_cube_eq_sqrt_fifth hℓ.le]
      ring

private theorem eventually_log_cube_small {a : ℝ} (ha : 0 < a) :
    ∀ᶠ r : ℕ in atTop, Real.log (r : ℝ)^3 / (r : ℝ) < a := by
  have castLimit : Tendsto (fun r : ℕ => (r : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have slow : Tendsto (fun x : ℝ => Real.log x ^ 3 / x) atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero
  exact (tendsto_order.1 (slow.comp castLimit)).2 a ha

theorem eventually_criticalBootstrapField_bounds {H : ℝ} (hH : 1 ≤ H) :
    ∀ᶠ r : ℕ in atTop,
      0 < criticalBootstrapField H r ∧ criticalBootstrapField H r ≤ 1 ∧
      criticalBootstrapField H r ^ (1 / 3 : ℝ) * |Real.log (criticalBootstrapField H r)| ≤
        3 * H * criticalPlusEnvelope r := by
  have hHp : 0 < H := by linarith
  have logs : ∀ᶠ r : ℕ in atTop, 1 ≤ Real.log (r : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop (1 : ℕ), logs,
    eventually_log_cube_small (a := 1/H^2) (by positivity)] with r hr hlog hsmall
  apply criticalBootstrapField_shape hH hr hlog
  let x : ℝ := r
  let ℓ := Real.log x
  let b := H * Real.sqrt (ℓ^3) / x
  have hx : 1 ≤ x := by dsimp only [x]; exact_mod_cast hr
  have hxp : 0 < x := by linarith
  have hℓ : 0 ≤ ℓ := by dsimp [ℓ, x]; linarith
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  change ℓ^3 / x < 1 / H^2 at hsmall
  have hs := (div_lt_div_iff₀ hxp (sq_pos_of_pos hHp)).mp hsmall
  have hb2 : b^2 ≤ 1 := by
    dsimp only [b]
    rw [div_pow, mul_pow, Real.sq_sqrt (pow_nonneg hℓ _), div_le_iff₀ (pow_pos hxp 2), one_mul]
    nlinarith only [hs, mul_nonneg hxp.le (sub_nonneg.mpr hx)]
  have upper : b ≤ 1 := by nlinarith only [hb2, hb]
  change b^3 ≤ 1
  simpa only [one_pow] using pow_le_pow_left₀ hb upper 3

/-- The first dyadic box can be chosen arbitrarily far out. The field stays
below the given positive cutoff on all subsequent dyadic boxes, and the
initial induction bound follows from boundedness of a single spin. -/
theorem exists_criticalBootstrapField_seed (K : ℝ≥0) {Cmag H₀ hMax : ℝ}
    (hCmag : 1 ≤ Cmag) (hH₀ : 1 ≤ H₀) (hMaxPos : 0 < hMax) (hMaxOne : hMax ≤ 1) (n₀ : ℕ) :
    ∃ k₀ ≥ n₀, ∃ H ≥ H₀, let A := 12 * Cmag * H
      16 ≤ (2 : ℕ)^k₀ ∧ 0 < A ∧
      (∀ k ≥ k₀, let h := criticalBootstrapField H (2^k)
        0 < h ∧ h ≤ hMax ∧ h ^ (1 / 3 : ℝ) * |Real.log h| ≤ 3 * H * criticalPlusEnvelope (2^k)) ∧
      latticeBoxPlusField K (2^k₀) (criticalBootstrapField H (2^k₀)) ≤ A * criticalPlusEnvelope (2^k₀) := by
  have desired : 0 < H₀ := by linarith
  have invOne : 1 ≤ hMax⁻¹ := (one_le_inv₀ hMaxPos).mpr hMaxOne
  have logs : ∀ᶠ r : ℕ in atTop, hMax⁻¹ ≤ Real.log (r : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have asymptotic : ∀ᶠ r : ℕ in atTop,
      hMax⁻¹ ≤ Real.log (r : ℝ) ∧ Real.log (r : ℝ)^3 / r < hMax^2/H₀^2 :=
    logs.and (eventually_log_cube_small (by positivity))
  obtain ⟨N, large⟩ := eventually_atTop.mp asymptotic
  have self_le_pow (k : ℕ) : k+1 ≤ (2 : ℕ)^k := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [pow_succ]
      omega
  let k₀ := max n₀ (max 16 N)
  let r := 2^k₀
  have n_le : n₀ ≤ k₀ := le_max_left _ _
  have N_le : N ≤ r := (le_max_right 16 N).trans
    ((le_max_right n₀ _).trans ((Nat.le_succ k₀).trans (self_le_pow k₀)))
  have r16 : 16 ≤ r := (le_max_left 16 N).trans
    ((le_max_right n₀ _).trans ((Nat.le_succ k₀).trans (self_le_pow k₀)))
  let x : ℝ := r
  let ℓ := Real.log x
  let s := Real.sqrt (ℓ^3)
  let H := hMax*x / s
  have hx : 1 ≤ x := by dsimp only [x]; exact_mod_cast (show 1 ≤ r by omega)
  have hx₀ : 0 < x := by linarith
  have hℓInv : hMax⁻¹ ≤ ℓ := (large r N_le).1
  have hℓ : 1 ≤ ℓ := invOne.trans hℓInv
  have hs : 0 < s := by dsimp only [s]; positivity [show 0 < ℓ by linarith]
  have hs_sq : s^2 = ℓ^3 := Real.sq_sqrt (by positivity [show 0 < ℓ by linarith])
  have hmin : H₀ ≤ H := by
    have small : ℓ^3/x < hMax^2/H₀^2 := (large r N_le).2
    have raw := (div_lt_div_iff₀ hx₀ (by positivity : 0 < H₀^2)).mp small
    have weighted := mul_nonneg (sq_nonneg hMax) (mul_nonneg hx₀.le (sub_nonneg.mpr hx))
    have squared : (H₀*s)^2 ≤ (hMax*x)^2 := by
      rw [mul_pow, mul_pow, hs_sq]
      nlinarith only [raw, weighted]
    exact (le_div_iff₀ hs).2 ((sq_le_sq₀ (by positivity) (by positivity)).mp squared)
  have hH : 1 ≤ H := hH₀.trans hmin
  have hHpos : 0 < H := by linarith
  have hc : 0 < Cmag := by linarith
  have first : criticalBootstrapField H r ≤ hMax := by
    change (H*s/x)^3 ≤ hMax
    rw [show H*s/x = hMax by dsimp only [H]; field_simp [hx₀.ne', hs.ne']]
    have square : hMax^2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ hMaxPos.le hMaxOne 2
    rw [pow_succ]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right square hMaxPos.le
  have base : (12*Cmag*H) * criticalPlusEnvelope r = 12*Cmag*(hMax*ℓ) := by
    change (12*Cmag*H)*(Real.sqrt (ℓ^5)/x) = _
    rw [← log_sqrt_cube_eq_sqrt_fifth (by linarith : 0 ≤ ℓ)]
    dsimp only [H]
    field_simp [hx₀.ne', hs.ne']
    ring
  have smallAt (k : ℕ) (hk : k₀ ≤ k) : criticalBootstrapField H (2^k) ≤ hMax := by
    induction k, hk using Nat.le_induction with
    | base => exact first
    | succ k hk ih =>
      have size := r16.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
      rw [pow_succ, Nat.mul_comm]
      exact (criticalBootstrapField_double_le_half hHpos.le size).trans (by linarith only [ih, hMaxPos])
  refine ⟨k₀, n_le, H, hmin, r16, by positivity, ?_, ?_⟩
  · intro k hk
    have n : N ≤ (2 : ℕ)^k := N_le.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
    have positive : 1 ≤ (2 : ℕ)^k := (Nat.succ_le_succ (Nat.zero_le k)).trans (self_le_pow k)
    have small := smallAt k hk
    obtain ⟨hpos, _, shape⟩ := criticalBootstrapField_shape hH positive
      (invOne.trans (large (2^k) n).1) (small.trans hMaxOne)
    exact ⟨hpos, small, shape⟩
  · refine (latticeBoxPlusField_le_one K r _).trans ?_
    rw [base]
    have scale := mul_le_mul_of_nonneg_left hℓInv hMaxPos.le
    rw [mul_inv_cancel₀ hMaxPos.ne'] at scale
    have product := mul_le_mul hCmag scale (by norm_num : (0 : ℝ) ≤ 1) hc.le
    linarith only [product]

/-- The field recursion implies the required lattice plus bound at every
large radius. The bulk-field bound is used only where the chosen field
is positive and below the supplied field cutoff. -/
theorem criticalPlusEstimate_of_dyadic_field_recursion
    (K : ℝ≥0) (bulk : ℝ → ℝ) {H Cmag A hMax : ℝ} (hH : 1 ≤ H) (hCmag : 0 ≤ Cmag)
    (hA : 0 < A) (coefficient : 12 * Cmag * H ≤ A) {k₀ : ℕ}
    (fieldTail : ∀ k ≥ k₀, let h := criticalBootstrapField H (2^k)
      0 < h ∧ h ≤ hMax ∧ h ^ (1 / 3 : ℝ) * |Real.log h| ≤ 3 * H * criticalPlusEnvelope (2^k))
    (bulkUpper : ∀ h : ℝ, 0 < h → h ≤ hMax → bulk h ≤ Cmag * (h^(1/3 : ℝ) * |Real.log h|))
    (seed : latticeBoxPlusField K (2^k₀) (criticalBootstrapField H (2^k₀)) ≤ A * criticalPlusEnvelope (2^k₀))
    (step : ∀ k ≥ k₀,
      latticeBoxPlusField K (2^k) (criticalBootstrapField H (2^k)) ≤ A * criticalPlusEnvelope (2^k) →
      latticeBoxPlusField K (2^(k+1)) (criticalBootstrapField H (2^(k+1))) ≤
        latticeBoxPlusField K (2^k) (criticalBootstrapField H (2^k)) / 4 +
          bulk (criticalBootstrapField H (2^k))) :
    ∀ r ≥ 2^k₀, latticeBoxPlus K r ≤ (2*A) * criticalPlusEnvelope r := by
  let m (k : ℕ) := latticeBoxPlusField K (2^k) (criticalBootstrapField H (2^k))
  have dyadic (k : ℕ) (hk : k₀ ≤ k) : m k ≤ A * criticalPlusEnvelope (2^k) := by
    induction k, hk using Nat.le_induction with
    | base => exact seed
    | succ k hk ih =>
      obtain ⟨hpos, hsmall, hshape⟩ := fieldTail k hk
      have hbulk := (bulkUpper _ hpos hsmall).trans (mul_le_mul_of_nonneg_left hshape hCmag)
      have htwice : criticalPlusEnvelope (2^k) ≤ 2 * criticalPlusEnvelope (2^(k+1)) := by
        apply envelope_le_twice (by positivity)
        · rw [pow_succ]
          omega
        · rw [pow_succ, Nat.mul_comm]
      have hH₀ : 0 ≤ H := by linarith
      have prev := (div_le_div_of_nonneg_right ih (by norm_num : (0 : ℝ) ≤ 4)).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htwice hA.le) (by norm_num))
      have now : 0 ≤ criticalPlusEnvelope (2^(k+1)) := by unfold criticalPlusEnvelope; positivity
      have nextBulk := hbulk.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left htwice (by positivity : 0 ≤ 3 * H)) hCmag)
      have ncoef := mul_le_mul_of_nonneg_right coefficient now
      exact (step k hk ih).trans ((add_le_add prev nextBulk).trans (by linarith only [ncoef]))
  intro r hr
  let k := Nat.log 2 r
  have hr₀ : r ≠ 0 := by
    have hpow : 0 < (2 : ℕ)^k₀ := by positivity
    exact (hpow.trans_le hr).ne'
  have near : 2^k ≤ r := Nat.pow_log_le_self 2 hr₀
  have far : r ≤ 2*(2^k) := by
    have h := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) r).le
    simpa only [k, pow_succ, Nat.mul_comm (2 : ℕ)] using h
  have hk : k₀ ≤ k := Nat.le_log_of_pow_le (by decide) hr
  have hpos := (fieldTail k hk).1
  calc
    _ ≤ latticeBoxPlus K (2^k) := latticeBoxPlus_antitone_radius K near
    _ = latticeBoxPlusField K (2^k) 0 := (latticeBoxPlusField_zero K _).symm
    _ ≤ m k := latticeBoxPlusField_mono K _ hpos.le
    _ ≤ A * criticalPlusEnvelope (2^k) := dyadic k hk
    _ ≤ (2*A) * criticalPlusEnvelope r :=
      (mul_le_mul_of_nonneg_left (envelope_le_twice (by positivity) near far) hA.le).trans_eq (by ring)

/-- The critical lower lifetime using the field recursion on the same
finite boxes as the native Pauli protection theorem. -/
theorem native_memory_critical_lower_of_dyadic_field_recursion
    (F : NativeLowTemperatureFamily) {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε)
    (cap : ∀ L [NeZero L] (hL : 5 ≤ L), (F plusCriticalPenalty L hL).rates.gamma0 = γ)
    (bulk : ℝ → ℝ) {Cmag H₀ hMax : ℝ} (hCmag : 1 ≤ Cmag) (hH₀ : 1 ≤ H₀)
    (hMaxPos : 0 < hMax) (hMaxOne : hMax ≤ 1) (n₀ : ℕ)
    (bulkUpper : ∀ h : ℝ, 0 < h → h ≤ hMax → bulk h ≤ Cmag * (h^(1/3 : ℝ) * |Real.log h|))
    (step : ∀ H ≥ H₀, ∀ k ≥ n₀, 16 ≤ (2 : ℕ)^k → criticalBootstrapField H (2^k) ≤ hMax →
      let K : ℝ≥0 := ⟨plusCriticalCoupling, plusCriticalCoupling_pos.le⟩
      latticeBoxPlusField K (2^k) (criticalBootstrapField H (2^k)) ≤
        (12 * Cmag * H) * criticalPlusEnvelope (2^k) →
      latticeBoxPlusField K (2^(k+1)) (criticalBootstrapField H (2^(k+1))) ≤
        latticeBoxPlusField K (2^k) (criticalBootstrapField H (2^k)) / 4 +
          bulk (criticalBootstrapField H (2^k))) :
    ∃ C > (0 : ℝ), ∀ᶠ L : ℕ in atTop,
      ENNReal.ofReal (ε / (C * γ * (L : ℝ)^2 * (Real.log L)^5)) ≤
        nativeLowTemperatureLife F plusCriticalPenalty ε .prescribed L := by
  let K : ℝ≥0 := ⟨plusCriticalCoupling, plusCriticalCoupling_pos.le⟩
  obtain ⟨k₀, above, H, hH, size, hA, fieldTail, seed⟩ :=
    exists_criticalBootstrapField_seed K hCmag hH₀ hMaxPos hMaxOne n₀
  let A := 12 * Cmag * H
  have plus := criticalPlusEstimate_of_dyadic_field_recursion
    K bulk (hH₀.trans hH) (zero_le_one.trans hCmag) (show 0 < A from hA) le_rfl
    fieldTail bulkUpper seed (fun k hk => step H hH k (above.trans hk)
      (size.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hk)) (fieldTail k hk).2.1)
  apply native_memory_critical_lower_of_lattice_plus F hγ hε cap (by positivity : 0 < 2*A) (r₀ := 2^k₀)
  intro r hr
  simpa only [criticalPlusEnvelope, mul_div_assoc] using plus r hr

end
end PaperA.LowTemperature
-/
-- P1 END PaperA.NativeCriticalFieldRecursion

-- P1 SOURCE PaperA.NativeCriticalProtectionFieldClosure block
/-
module

public import PaperA.NativeCriticalProtectionPaper
public import PaperA.NativeCriticalBulkMagnetization
public import PaperA.NativeCriticalFieldRecursion

/-! The finite-size induction for Appendix O.3, using the proved
free-cube limit as its bulk magnetization. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.CompletePauliLift

noncomputable section
open scoped NNReal Topology
open Filter PaperA.Ising.Xi PaperA.Ising.FreeLatticeBox PaperA.LowTemperature

/-- The actual four-dimensional critical Ising coupling. -/
def criticalMagnetizationCoupling : ℝ≥0 := ⟨plusCriticalCoupling,plusCriticalCoupling_pos.le⟩

/-- Small positive-field bulk bound used in the critical one-arm proof. -/
def CriticalBulkSmallFieldUpper (C hMax : ℝ) : Prop :=
  ∀ h : ℝ, 0 < h → h ≤ hMax →
    latticeBulkMagnetization criticalMagnetizationCoupling h ≤ C*(h^(1/3 : ℝ)*|Real.log h|)

/-- The finite plus-box step at the two scales and chosen field values. -/
def CriticalDyadicFieldStep (C H₀ hMax : ℝ) (kMin : ℕ) : Prop :=
  ∀ H ≥ H₀, ∀ k ≥ kMin, 16 ≤ (2 : ℕ)^k → criticalBootstrapField H (2^k) ≤ hMax →
    latticeBoxPlusField criticalMagnetizationCoupling (2^k) (criticalBootstrapField H (2^k)) ≤
      (12*C*H)*criticalPlusEnvelope (2^k) →
    latticeBoxPlusField criticalMagnetizationCoupling (2^(k+1)) (criticalBootstrapField H (2^(k+1))) ≤
      latticeBoxPlusField criticalMagnetizationCoupling (2^k) (criticalBootstrapField H (2^k))/4 +
        latticeBulkMagnetization criticalMagnetizationCoupling (criticalBootstrapField H (2^k))

/-- The dyadic induction and its starting scale supply the finite
critical lattice plus estimate using the actual free-cube bulk limit. -/
theorem criticalLatticePlus_of_bulk_and_dyadic_step {C H₀ hMax : ℝ}
    (hC : 1 ≤ C) (hH₀ : 1 ≤ H₀) (hMaxPos : 0 < hMax) (hMaxOne : hMax ≤ 1) (kMin : ℕ)
    (bulk : CriticalBulkSmallFieldUpper C hMax) (step : CriticalDyadicFieldStep C H₀ hMax kMin) :
    ∃ A > (0 : ℝ), ∀ᶠ r : ℕ in atTop,
      latticeBoxPlus criticalMagnetizationCoupling r ≤
        A * Real.sqrt (Real.log (r : ℝ)^5)/(r : ℝ) := by
  let K := criticalMagnetizationCoupling
  obtain ⟨k₀,above,H,hH,size,hA,fieldTail,seed⟩ :=
    exists_criticalBootstrapField_seed K hC hH₀ hMaxPos hMaxOne kMin
  have estimates := criticalPlusEstimate_of_dyadic_field_recursion K (latticeBulkMagnetization K)
    (hH₀.trans hH) (zero_le_one.trans hC) hA le_rfl fieldTail bulk seed
    (fun k hk => step H hH k (above.trans hk)
      (size.trans (Nat.pow_le_pow_right (by decide) hk)) (fieldTail k hk).2.1)
  refine ⟨2*(12*C*H),by positivity,?_⟩
  apply eventually_atTop.mpr
  refine ⟨2^k₀,fun r hr => ?_⟩
  simpa only [criticalPlusEnvelope,mul_div_assoc] using estimates r hr

/-- Appendix O.3 reduced to the bulk small-field estimate and the native
finite-size magnetic recursion. -/
theorem native_critical_protection_of_bulk_and_dyadic_step {C H₀ hMax : ℝ}
    (hC : 1 ≤ C) (hH₀ : 1 ≤ H₀) (hMaxPos : 0 < hMax) (hMaxOne : hMax ≤ 1) (kMin : ℕ)
    (bulk : CriticalBulkSmallFieldUpper C hMax) (step : CriticalDyadicFieldStep C H₀ hMax kMin) :
    UniformNativeCriticalProtection :=
  native_critical_protection_of_eventual_lattice_plus
    (criticalLatticePlus_of_bulk_and_dyadic_step hC hH₀ hMaxPos hMaxOne kMin bulk step)

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.NativeCriticalProtectionFieldClosure

-- P1 SOURCE PaperA.NativeCurrentExteriorHit block
/-
module

public import PaperA.NativeCurrentPairClusterCut
public import PaperA.NativeMagneticExteriorGibbs

/-! Retain the actual integer-current connectivity event when passing
to the exterior of a component and setting the deleted couplings to zero. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Relay.Current
noncomputable section
open scoped Classical BigOperators ENNReal NNReal
open PaperA.FK PaperA.Ising

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Every path starting outside the specified root component stays
outside it. Erasing the other counts preserves these paths. -/
theorem exterior_reach_iff_restrictCounts (G : Graph V E) (q : E → ℕ) (o u v : V)
    {S : Finset V} (cut : totalCurrentRootCluster G q o = S) (outside : u ∉ S) :
    Reach G (commonPositive q Finset.univ Finset.univ) u v ↔
      Reach G (commonPositive (restrictCounts (componentExteriorEdges G S) q) Finset.univ Finset.univ) u v := by
  let J := componentExteriorEdges G S
  have on (e : E) :
      e ∈ commonPositive (restrictCounts J q) Finset.univ Finset.univ ↔
        e ∈ commonPositive q Finset.univ Finset.univ ∧ e ∈ J := by
    by_cases h : e ∈ J <;> simp [commonPositive,restrictCounts,h]
  refine ⟨?_,reach_mono G (fun e he => (on e).mp he |>.1)⟩
  intro connected
  have stay (w : V) (path : Reach G (commonPositive q Finset.univ Finset.univ) u w) :
      w ∉ S ∧ Reach G (commonPositive (restrictCounts J q) Finset.univ Finset.univ) u w := by
    induction path with
    | refl => exact ⟨outside,.refl⟩
    | @tail y w _ step ih =>
      have notIn : w ∉ S := by
        intro inS
        have fromRoot := (mem_totalCurrentRootCluster G q o _).mp (cut.symm ▸ inS)
        exact ih.1 (cut ▸ (mem_totalCurrentRootCluster G q o _).mpr
          (fromRoot.tail (step_symm G _ step)))
      obtain ⟨e,he,ends⟩ := step
      have hasEnds : G.src e ∉ S ∧ G.dst e ∉ S := by
        rcases ends with h | h
        · exact ⟨h.1.symm ▸ ih.1,h.2.symm ▸ notIn⟩
        · exact ⟨h.1.symm ▸ notIn,h.2.symm ▸ ih.1⟩
      exact ⟨notIn,ih.2.tail ⟨e,(on e).mpr ⟨he,(mem_componentExteriorEdges G S e).mpr hasEnds⟩,ends⟩⟩
  exact (stay v connected).2

/-- Zero out the couplings on unavailable edges, while keeping events
on the full integer counts and retaining their unnormalized masses. -/
theorem totalCurrentEventMass_eq_maskedCouplings (G : Graph V E) (J : Finset E)
    (K : E → ℝ≥0) (a b : Bits V) (A : (E → ℕ) → Prop) :
    let M := couplingsOn J K
    totalCurrentEventMass G J J K a b A =
      totalCurrentEventMass G Finset.univ Finset.univ M a b A := by
  intro M
  let P := CurrentOn G Finset.univ a × CurrentOn G Finset.univ b
  let Q : Set P := {p | Supported J p.1.val ∧ Supported J p.2.val}
  let i : (CurrentOn G J a × CurrentOn G J b) ≃ Q :=
    { toFun := fun p => ⟨(⟨p.1.val,fun e eout => (eout (Finset.mem_univ e)).elim,p.1.property.2⟩,
        ⟨p.2.val,fun e eout => (eout (Finset.mem_univ e)).elim,p.2.property.2⟩),p.1.property.1,p.2.property.1⟩
      invFun := fun p => (⟨p.val.1.val,p.property.1,p.val.1.property.2⟩,
        ⟨p.val.2.val,p.property.2,p.val.2.property.2⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have stays {n : E → ℕ} (support : Supported J n) : currentWeight M n = currentWeight K n := by
    unfold currentWeight totalWeight
    apply Finset.prod_congr rfl
    intro e _
    by_cases he : e ∈ J
    · simp [M,couplingsOn,he]
    · simp [support e he]
  have vanishes {n : E → ℕ} (out : ¬ Supported J n) : currentWeight M n = 0 := by
    classical
    have existsOutside : ∃ e, e ∉ J ∧ n e ≠ 0 := by simpa [Supported] using not_forall.mp out
    obtain ⟨e,he,hn⟩ := existsOutside
    unfold currentWeight totalWeight
    apply Finset.prod_eq_zero (Finset.mem_univ e)
    simp [M,couplingsOn,he,zero_pow hn]
  let W (p : P) := if A (pairTotal p) then currentWeight M p.1.val * currentWeight M p.2.val else 0
  unfold totalCurrentEventMass
  simp only [totalMass_eq_pair_tsum]
  change _ = ∑' p : P, W p
  calc
    _ = ∑' p, W (i p).val := by
      apply tsum_congr
      intro p
      change (if A (pairTotal p) then currentWeight K p.1.val * currentWeight K p.2.val else 0) =
        if A (pairTotal p) then currentWeight M p.1.val * currentWeight M p.2.val else 0
      rw [stays p.1.property.1,stays p.2.property.1]
    _ = ∑' p : Q, W p.val := i.tsum_eq (fun p : Q => W p.val)
    _ = _ := by
      rw [tsum_subtype Q W]
      apply tsum_congr
      intro p
      by_cases good : p ∈ Q
      · exact Set.indicator_of_mem good W
      · rw [Set.indicator_of_notMem good]
        by_cases red : Supported J p.1.val
        · have blue : ¬ Supported J p.2.val := fun h => good ⟨red,h⟩
          simp [W,vanishes blue]
        · simp [W,vanishes red]

theorem isingCorrelation_couplingsOn (G : Graph V E) (J : Finset E)
    (K : E → ℝ≥0) (u v : V) :
    isingCorrelation G (fun e => couplingsOn J K e) u v =
      sourceCorrelationOn G (fun e => Real.tanh (K e)) J u v := by
  have ratio := currentPartition_ratio_eq_restricted_correlation G J K u v
  rw [currentPartition_eq_full_couplingsOn G J K (twoSource u v),currentPartition_eq_full_couplingsOn G J K 0,
    currentPartition_ratio_eq_restricted_correlation,sourceCorrelationOn_univ,
    ← isingCorrelation_eq_source G (fun e => (couplingsOn J K e : ℝ))
      (fun e => (couplingsOn J K e).property)] at ratio
  have valid : 0 ≤ sourceCorrelationOn G (fun e => Real.tanh (K e)) J u v := by
    apply sourceCorrelationOn_nonneg
    intro e
    exact (maskedTanh_nonneg Finset.univ K e).trans_eq (ite_eq_left (Finset.mem_univ e))
  have positive : 0 ≤ isingCorrelation G (fun e => couplingsOn J K e) u v :=
    PaperA.Ising.StaticWinding.zeroFieldCorrelation_nonneg G (couplingsOn J K) u v
  exact (ENNReal.ofReal_eq_ofReal_iff positive valid).mp ratio

/-- In a component sector, a hit by a path starting outside can be
computed with the actual restricted exterior counts. -/
theorem totalCurrentRootCluster_exteriorReach_factor (G : Graph V E)
    (S : Finset V) (K : E → ℝ≥0) (a b : Bits V) {o u v : V} (root : o ∈ S) (outside : u ∉ S) :
    let I := internalEdges G S
    let T := Finset.univ \ S
    let J := componentExteriorEdges G S
    totalCurrentEventMass G Finset.univ Finset.univ K a b
      (fun q => totalCurrentRootCluster G q o = S ∧
        Reach G (commonPositive q Finset.univ Finset.univ) u v) =
      totalCurrentEventMass G I I K (restrictSources S a) (restrictSources S b)
        (fun q => totalCurrentRootCluster G q o = S) *
        totalCurrentEventMass G J J K (restrictSources T a) (restrictSources T b)
          (fun q => Reach G (commonPositive q Finset.univ Finset.univ) u v) := by
  intro I T J
  have event :
      (fun q => totalCurrentRootCluster G q o = S ∧ Reach G (commonPositive q Finset.univ Finset.univ) u v) =
      (fun q => totalCurrentRootCluster G q o = S ∧
        Reach G (commonPositive (restrictCounts J q) Finset.univ Finset.univ) u v) := by
    funext q
    apply propext
    exact and_congr_right (fun cut => exterior_reach_iff_restrictCounts G q o u v cut outside)
  rw [event]
  exact totalCurrentRootCluster_exteriorEvent_factor G S K a b root
    (fun q => Reach G (commonPositive q Finset.univ Finset.univ) u v)

/-- Sum a current event with a retained count condition over its
possible root components. -/
theorem totalCurrentEventMass_sum_over_clusters_and (G : Graph V E) (K : E → ℝ≥0)
    (a b : Bits V) (o : V) (A : Finset V → Prop) (B : (E → ℕ) → Prop) :
    totalCurrentEventMass G Finset.univ Finset.univ K a b
      (fun q => A (totalCurrentRootCluster G q o) ∧ B q) =
    ∑ S : Finset V, if A S then totalCurrentEventMass G Finset.univ Finset.univ K a b
      (fun q => totalCurrentRootCluster G q o = S ∧ B q) else 0 := by
  unfold totalCurrentEventMass
  let cluster (q : E → ℕ) := totalCurrentRootCluster G q o
  let F (q : E → ℕ) := if A (cluster q) ∧ B q then
    totalMass G Finset.univ Finset.univ (fun e => ↑(K e)) a b q else 0
  trans (∑' q, F q)
  · apply tsum_congr
    intro q
    by_cases h : A (cluster q) ∧ B q <;> simp [F,cluster,h]
  rw [← tsum_fiberwise F cluster,tsum_fintype]
  apply Finset.sum_congr rfl
  intro S _
  rw [tsum_subtype]
  by_cases eligible : A S
  · rw [ite_eq_left eligible]
    apply tsum_congr
    intro q
    by_cases h : cluster q = S
    · have hp : q ∈ {q | cluster q = S} := h
      simp [F,cluster,h,eligible]
    · have hp : q ∉ {q | cluster q = S} := h
      change ({q | cluster q = S} : Set (E → ℕ)).indicator F q = _
      rw [Set.indicator_of_notMem hp,ite_eq_right (fun h' => h h'.1)]
  · rw [ite_eq_right eligible]
    apply tsum_eq_zero_iff.mpr
    intro q
    by_cases h : cluster q = S
    · have hp : q ∈ {q | cluster q = S} := h
      simp [F,cluster,h,eligible]
    · exact Set.indicator_of_notMem h F

end
end PaperA.Relay.Current
-/
-- P1 END PaperA.NativeCurrentExteriorHit

-- P1 SOURCE PaperA.NativeCurrentSusceptibilityFeedback block
/-
module

public import PaperA.NativeTorusSusceptibilityCrossPairs
public import PaperA.NativeFourDimensionalFoldedBoundarySum

/-! Shift the interior sources of the rooted current component and
put an exterior pair into the other current. The insertion leaves
the component event unchanged. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Relay.Current

noncomputable section
open scoped Classical BigOperators ENNReal NNReal
open PaperA.FK PaperA.Ising PaperA.Ising.Xi PaperA.Ising.FreeLatticeBox PaperA.Relay.Exchange

variable {V E : Type*} [Fintype V] [Fintype E]

omit [Fintype V] in
private theorem restrictSources_add (S : Finset V) (a b : Bits V) :
    restrictSources S (a+b) = restrictSources S a + restrictSources S b := by
  funext w
  by_cases h : w ∈ S <;> simp [restrictSources,h]

private theorem add_exterior_twoSource (G : Graph V E) (S : Finset V) (K : E → ℝ≥0)
    (a b : Bits V) {o u v : V} (ho : o ∈ S) (hu : u ∉ S) (hv : v ∉ S)
    (hb : restrictSources (Finset.univ \ S) b = 0) :
    totalCurrentEventMass G Finset.univ Finset.univ K a (b+twoSource u v)
      (fun q => totalCurrentRootCluster G q o = S) =
    totalCurrentEventMass G Finset.univ Finset.univ K a b
      (fun q => totalCurrentRootCluster G q o = S) *
      ENNReal.ofReal (sourceCorrelationOn G (fun e => Real.tanh (K e)) (internalEdges G (Finset.univ \ S)) u v) := by
  let T := Finset.univ \ S
  let J := internalEdges G T
  have outside : restrictSources T (twoSource u v) = twoSource u v :=
    restrictSources_inside_pair T (by simp [T,hu]) (by simp [T,hv])
  have swap := totalCurrentRootCluster_mass_factor G S K a (b+twoSource u v) ho
  have base := totalCurrentRootCluster_mass_factor G S K a b ho
  dsimp only at swap base
  rw [swap,base,restrictSources_add,restrictSources_add,restrictSources_outside_pair S hu hv,outside,
    hb,add_zero,zero_add,← currentPartition_ratio_eq_restricted_correlation]
  have pos := currentPartition_zero_ne_zero G J K
  have finite := currentPartition_ne_top G J K 0
  let X := totalCurrentEventMass G (internalEdges G S) (internalEdges G S) K
    (restrictSources S a) (restrictSources S b) (fun q => totalCurrentRootCluster G q o = S)
  let Y := currentPartition G J K (restrictSources T a)
  let Z := currentPartition G J K 0
  let W := currentPartition G J K (twoSource u v)
  change X*(Y*W) = X*(Y*Z)*(W/Z)
  calc
    _ = (X*Y)*(W/Z*Z) := by rw [ENNReal.div_mul_cancel pos finite]; ac_rfl
    _ = _ := by ac_rfl

theorem currentRootCluster_shift_and_insert (G : Graph V E) (S : Finset V) (K : E → ℝ≥0)
    {o u k l x : V} (ho : o ∈ S) (hu : u ∈ S) (hk : k ∈ S) (hl : l ∉ S) (hx : x ∉ S) :
    totalCurrentEventMass G Finset.univ Finset.univ K (twoSource o u) 0 (fun q => totalCurrentRootCluster G q o = S) *
      ENNReal.ofReal (sourceCorrelationOn G (fun e => Real.tanh (K e)) (internalEdges G (Finset.univ \ S)) l x) =
    totalCurrentEventMass G Finset.univ Finset.univ K (twoSource o k) (twoSource u k + twoSource l x)
      (fun q => totalCurrentRootCluster G q o = S) := by
  have condition : (fun q => totalCurrentRootCluster G q o = S ∧
      Reach G (commonPositive q Finset.univ Finset.univ) o k) =
      (fun q => totalCurrentRootCluster G q o = S) := by
    funext q
    apply propext
    exact ⟨And.left,fun h => ⟨h,(mem_totalCurrentRootCluster G q o k).mp (h.symm ▸ hk)⟩⟩
  have shifted := totalCurrentEventMass_insert_pair G Finset.univ K (twoSource o u) o k
    (fun q => totalCurrentRootCluster G q o = S)
  have pair : twoSource o u + twoSource o k = twoSource u k := by
    unfold twoSource
    rw [add_right_comm (Pi.single o 1) (Pi.single u 1) (Pi.single o 1 + Pi.single k 1),
      ← add_assoc (Pi.single o 1) (Pi.single o 1),ZModModule.add_self,zero_add,add_comm]
  rw [condition,pair,totalCurrentEventMass_swap G K (twoSource u k) (twoSource o k)] at shifted
  rw [shifted]
  have outside : restrictSources (Finset.univ \ S) (twoSource u k) = 0 :=
    restrictSources_outside_pair _ (by simp [hu]) (by simp [hk])
  exact (add_exterior_twoSource G S K (twoSource o k) (twoSource u k) ho hl hx outside).symm

private theorem mem_cluster_iff_reach (G : Graph V E) (q : E → ℕ) (u v : V) :
    v ∈ totalCurrentRootCluster G q u ↔ u ∈ totalCurrentRootCluster G q v := by
  rw [mem_totalCurrentRootCluster,mem_totalCurrentRootCluster,← componentOf_eq_iff_reach,
    ← componentOf_eq_iff_reach,eq_comm]

private theorem mem_cluster_link (G : Graph V E) (q : E → ℕ) {a b c : V}
    (ab : b ∈ totalCurrentRootCluster G q a) (bc : c ∈ totalCurrentRootCluster G q b) :
    c ∈ totalCurrentRootCluster G q a :=
  (mem_totalCurrentRootCluster G q a c).mpr
    (((mem_totalCurrentRootCluster G q a b).mp ab).trans ((mem_totalCurrentRootCluster G q b c).mp bc))

theorem totalEventMass_le_of_pair_imp (G : Graph V E) (K : E → ℝ≥0) (a b : Bits V)
    {A B : (E → ℕ) → Prop}
    (step : ∀ p : CurrentOn G Finset.univ a × CurrentOn G Finset.univ b, A (pairTotal p) → B (pairTotal p)) :
    totalCurrentEventMass G Finset.univ Finset.univ K a b A ≤
      totalCurrentEventMass G Finset.univ Finset.univ K a b B := by
  unfold totalCurrentEventMass
  rw [totalMass_eq_pair_tsum,totalMass_eq_pair_tsum]
  apply tsum_le_tsum
  intro p
  dsimp only
  by_cases h : A (pairTotal p)
  · rw [ite_eq_left h,ite_eq_left (step p h)]
  · rw [ite_eq_right h]
    exact bot_le

/-- After reconditioning on the component of x, the pair u,k is measured
on its exterior. An upper bound uniform over those exterior graphs
controls the switched first-exit mass. -/
theorem currentRootCluster_feedback_le_disconnected_of_exterior_bound
    (G : Graph V E) (K : E → ℝ≥0) (o u k l x : V) (cap : ℝ≥0∞)
    (hcap : ∀ T : Finset V, x ∈ T → u ∉ T → k ∉ T →
      ENNReal.ofReal (sourceCorrelationOn G (fun e => Real.tanh (K e))
        (internalEdges G (Finset.univ \ T)) u k) ≤ cap) :
    let activity := fun e => Real.tanh (K e)
    (∑ S : Finset V, if o ∈ S ∧ u ∈ S ∧ k ∈ S ∧ l ∉ S ∧ x ∉ S then
      totalCurrentEventMass G Finset.univ Finset.univ K (twoSource o u) 0 (fun q => totalCurrentRootCluster G q o = S) *
        ENNReal.ofReal (sourceCorrelationOn G activity (internalEdges G (Finset.univ \ S)) l x)
      else 0) ≤
    cap *
      totalCurrentEventMass G Finset.univ Finset.univ K (twoSource o k) (twoSource l x)
        (fun q => o ∉ totalCurrentRootCluster G q x) := by
  intro activity
  let A (S : Finset V) : Prop := o ∈ S ∧ u ∈ S ∧ k ∈ S ∧ l ∉ S ∧ x ∉ S
  let B (T : Finset V) : Prop := x ∈ T ∧ l ∈ T ∧ o ∉ T ∧ u ∉ T ∧ k ∉ T
  let a := twoSource o k
  let b := twoSource l x
  let c := twoSource u k
  have transfer : totalCurrentEventMass G Finset.univ Finset.univ K a (c+b)
      (fun q => A (totalCurrentRootCluster G q o)) ≤
      totalCurrentEventMass G Finset.univ Finset.univ K a (c+b)
        (fun q => B (totalCurrentRootCluster G q x)) := by
    apply totalEventMass_le_of_pair_imp
    intro p hp
    let q := pairTotal p
    let S := totalCurrentRootCluster G q o
    let T := totalCurrentRootCluster G q x
    obtain ⟨_,uS,kS,_,xS⟩ : A S := hp
    have oT : o ∉ T := fun h => xS ((mem_cluster_iff_reach G q x o).mp h)
    have uT : u ∉ T := fun h => xS (mem_cluster_link G q uS ((mem_cluster_iff_reach G q x u).mp h))
    have kT : k ∉ T := fun h => xS (mem_cluster_link G q kS ((mem_cluster_iff_reach G q x k).mp h))
    have four : (incident G).mulVecLin (edgeBits (parity p.2.val)) =
        twoSource x l + twoSource u k := by
      apply ((boundary_parity G p.2.val).trans p.2.property.2).trans
      unfold c b twoSource
      abel
    have enlarge : parity p.2.val ⊆ commonPositive q Finset.univ Finset.univ :=
      fun e he => parity_union_commonPos p
        (Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (.inr he),by simp⟩)
    have lT : l ∈ T := by
      rcases first_source_reach_of_four_boundary four with link | contradict | contradict
      · exact (mem_totalCurrentRootCluster G q x l).mpr (reach_mono G enlarge link)
      · exact (uT ((mem_totalCurrentRootCluster G q x u).mpr (reach_mono G enlarge contradict))).elim
      · exact (kT ((mem_totalCurrentRootCluster G q x k).mpr (reach_mono G enlarge contradict))).elim
    exact ⟨(mem_totalCurrentRootCluster G q x x).mpr .refl,lT,oT,uT,kT⟩
  calc
    _ = ∑ S : Finset V, @ite ℝ≥0∞ (A S) (Classical.propDecidable _)
      (totalCurrentEventMass G Finset.univ Finset.univ K a (c+b) (fun q => totalCurrentRootCluster G q o = S)) 0 := by
      apply Finset.sum_congr rfl
      intro S _
      by_cases h : A S
      · rw [ite_eq_left h,ite_eq_left h]
        obtain ⟨ho,hu,hk,hl,hx⟩ := h
        exact currentRootCluster_shift_and_insert G S K ho hu hk hl hx
      · rw [ite_eq_right h,ite_eq_right h]
    _ = totalCurrentEventMass G Finset.univ Finset.univ K a (c+b) (fun q => A (totalCurrentRootCluster G q o)) :=
      (totalCurrentEventMass_sum_over_clusters G K a (c+b) o A).symm
    _ ≤ totalCurrentEventMass G Finset.univ Finset.univ K a (c+b) (fun q => B (totalCurrentRootCluster G q x)) := transfer
    _ = ∑ T : Finset V, @ite ℝ≥0∞ (B T) (Classical.propDecidable _)
      (totalCurrentEventMass G Finset.univ Finset.univ K a (c+b) (fun q => totalCurrentRootCluster G q x = T)) 0 :=
      totalCurrentEventMass_sum_over_clusters G K a (c+b) x B
    _ ≤ ∑ T : Finset V, if o ∉ T then cap *
      totalCurrentEventMass G Finset.univ Finset.univ K a b (fun q => totalCurrentRootCluster G q x = T) else 0 := by
      apply Finset.sum_le_sum
      intro T _
      by_cases h : B T
      · rw [ite_eq_left h]
        obtain ⟨hx,hl,ho,hu,hk⟩ := h
        have bOutside : restrictSources (Finset.univ \ T) b = 0 :=
          restrictSources_outside_pair _ (by simp [hl]) (by simp [hx])
        rw [ite_eq_left ho,add_comm c b,add_exterior_twoSource G T K a b hx hu hk bOutside]
        exact (mul_le_mul' le_rfl (hcap T hx hu hk)).trans (le_of_eq (mul_comm _ _))
      · rw [ite_eq_right h]
        exact bot_le
    _ = _ := by
      rw [totalCurrentEventMass_sum_over_clusters G K a b x (fun T => o ∉ T),Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro T _
      by_cases h : o ∉ T <;> simp [h]

/-- In zero field, enlarging the exterior graph bounds the switched
pair by the full two-point function. -/
theorem currentRootCluster_feedback_le_disconnected (G : Graph V E) (K : E → ℝ≥0)
    (o u k l x : V) :
    let activity := fun e => Real.tanh (K e)
    (∑ S : Finset V, if o ∈ S ∧ u ∈ S ∧ k ∈ S ∧ l ∉ S ∧ x ∉ S then
      totalCurrentEventMass G Finset.univ Finset.univ K (twoSource o u) 0 (fun q => totalCurrentRootCluster G q o = S) *
        ENNReal.ofReal (sourceCorrelationOn G activity (internalEdges G (Finset.univ \ S)) l x)
      else 0) ≤
    ENNReal.ofReal (sourceCorrelationOn G activity Finset.univ u k) *
      totalCurrentEventMass G Finset.univ Finset.univ K (twoSource o k) (twoSource l x)
        (fun q => o ∉ totalCurrentRootCluster G q x) := by
  intro activity
  apply currentRootCluster_feedback_le_disconnected_of_exterior_bound
  intro T _ _ _
  apply ENNReal.ofReal_le_ofReal
  apply sourceCorrelationOn_mono_support G activity _ (Finset.subset_univ _) u k
  intro e
  have nonneg : 0 ≤ activity e := by
    calc
      0 ≤ maskedTanh Finset.univ K e := maskedTanh_nonneg _ _ _
      _ = _ := ite_eq_left (Finset.mem_univ e)
  exact ⟨nonneg,(Real.tanh_lt_one _).le⟩

end
end PaperA.Relay.Current
-/
-- P1 END PaperA.NativeCurrentSusceptibilityFeedback

-- P1 SOURCE PaperA.NativeCurrentSusceptibilityNormalized block
/-
module

public import PaperA.NativeCurrentSusceptibilityPairBound

/-! Normalize the finite current inequality by the square of the
sourceless partition. The resulting bound is in the two-point
functions used to form the susceptibility and the bubble. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Relay.Current

noncomputable section
open scoped Classical BigOperators ENNReal NNReal
open PaperA.FK PaperA.Ising

variable {V E : Type*} [Fintype V] [Fintype E]

def separatedCurrentProbability (G : Graph V E) (K : E → ℝ≥0) (o u x v : V) : ℝ :=
  (separatedCurrentMass G K o u x v).toReal / (currentPartition G Finset.univ K 0).toReal^2

private theorem separatedMass_ne_top (G : Graph V E) (K : E → ℝ≥0) (o u x v : V) :
    separatedCurrentMass G K o u x v ≠ ⊤ := by
  have below : separatedCurrentMass G K o u x v ≤
      totalCurrentEventMass G Finset.univ Finset.univ K (twoSource o u) (twoSource x v) (fun _ => True) := by
    unfold separatedCurrentMass totalCurrentEventMass
    apply tsum_le_tsum
    intro q
    by_cases h : x ∈ totalCurrentRootCluster G q o <;> simp [h]
  rw [totalCurrentEventMass_true] at below
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (currentPartition_ne_top _ _ _ _)
    (currentPartition_ne_top _ _ _ _)) below

private theorem fullCurrentCorrelation_toReal (G : Graph V E) (K : E → ℝ≥0) (u v : V) :
    (fullCurrentCorrelation G K u v).toReal = isingCorrelation G (fun e => K e) u v := by
  unfold fullCurrentCorrelation
  rw [sourceCorrelationOn_univ,isingCorrelation_eq_source G (fun e => K e) (fun e => (K e).property)]
  have nonneg (e : E) : 0 ≤ Real.tanh (K e) :=
    (maskedTanh_nonneg Finset.univ K e).trans_eq (ite_eq_left (Finset.mem_univ e))
  exact ENNReal.toReal_ofReal (sourceCorrelation_nonneg G _ nonneg u v)

theorem isingCorrelation_product_le_separated_add_losses (G : Graph V E) (K : E → ℝ≥0)
    (o u v x : V) :
    let g := isingCorrelation G (fun e => K e)
    let D := separatedCurrentProbability G K
    g o u * g v x ≤ D o u x v + g u v * g o v * g v x + g u x * g o x * g v x +
      ∑ p ∈ currentFirstExitIndex G ∅,
        ((K p.1 : ℝ) * g v p.2.2 * g u p.2.2) * D o p.2.2 x p.2.1 := by
  intro g D
  let Z := (currentPartition G Finset.univ K 0).toReal
  have Zpos : 0 < Z := ENNReal.toReal_pos (currentPartition_zero_ne_zero G Finset.univ K)
    (currentPartition_ne_top G Finset.univ K 0)
  let P (a b : V) := currentPartition G Finset.univ K (twoSource a b)
  have partition (a b : V) : (P a b).toReal = Z*g a b := by
    have ratio := congrArg ENNReal.toReal (currentPartition_ratio_eq_restricted_correlation G Finset.univ K a b)
    change (P a b / currentPartition G Finset.univ K 0).toReal = (fullCurrentCorrelation G K a b).toReal at ratio
    rw [ENNReal.toReal_div,fullCurrentCorrelation_toReal] at ratio
    exact ((div_eq_iff Zpos.ne').mp ratio).trans (mul_comm _ _)
  have mass (a b c d : V) : (separatedCurrentMass G K a b c d).toReal = Z^2*D a b c d := by
    change _ = Z^2*((separatedCurrentMass G K a b c d).toReal/Z^2)
    field_simp [Zpos.ne']
  let F (p : E × V × V) := ((K p.1 : ℝ≥0∞) * fullCurrentCorrelation G K v p.2.2 *
      fullCurrentCorrelation G K u p.2.2) * separatedCurrentMass G K o p.2.2 x p.2.1
  have Ffinite (p : E × V × V) : F p ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top) (separatedMass_ne_top G K _ _ _ _)
  have leftFinite : P o u * P v x ≠ ⊤ :=
    ENNReal.mul_ne_top (currentPartition_ne_top _ _ _ _) (currentPartition_ne_top _ _ _ _)
  have lossFinite (a : V) : P u a * P o a * fullCurrentCorrelation G K v x ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (currentPartition_ne_top _ _ _ _)
      (currentPartition_ne_top _ _ _ _)) ENNReal.ofReal_ne_top
  have L₁ := ENNReal.add_ne_top.mpr ⟨separatedMass_ne_top G K o u x v,lossFinite v⟩
  have L₂ := ENNReal.add_ne_top.mpr ⟨L₁,lossFinite x⟩
  have finiteSum : (∑ p ∈ currentFirstExitIndex G ∅, F p) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr (fun p _ => Ffinite p)
  have estimate := (ENNReal.toReal_le_toReal leftFinite (ENNReal.add_ne_top.mpr ⟨L₂,finiteSum⟩)).mpr
    (currentPartition_product_le_separated_add_losses G K o u v x)
  rw [ENNReal.toReal_add L₂ finiteSum,ENNReal.toReal_add L₁ (lossFinite x),
    ENNReal.toReal_add (separatedMass_ne_top G K o u x v) (lossFinite v),
    ENNReal.toReal_sum (fun p _ => Ffinite p)] at estimate
  simp only [ENNReal.toReal_mul,partition,mass,fullCurrentCorrelation_toReal] at estimate
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos Zpos)
  calc
    _ = (Z*g o u)*(Z*g v x) := by ring
    _ ≤ _ := estimate
    _ = _ := by
      rw [mul_add,mul_add,mul_add,Finset.mul_sum]
      have sum :
          (∑ p ∈ currentFirstExitIndex G ∅, (F p).toReal) =
          ∑ p ∈ currentFirstExitIndex G ∅,
            Z^2 * (((K p.1 : ℝ) * g v p.2.2 * g u p.2.2) * D o p.2.2 x p.2.1) := by
        apply Finset.sum_congr rfl
        intro p _
        simp only [F,ENNReal.toReal_mul,ENNReal.coe_toReal,fullCurrentCorrelation_toReal,mass]
        ring
      rw [sum]
      ring

end
end PaperA.Relay.Current
-/
-- P1 END PaperA.NativeCurrentSusceptibilityNormalized

-- P1 SOURCE PaperA.NativeFourDimensionalAxialComparison block
/-
module

public import PaperA.NativeFourDimensionalBulkDiagonal

/-! Coordinate comparison for the native free limit. Integer-plane
reflections control even steps. One nearest-neighbour correlation
accounts for a possible odd step. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.Xi

noncomputable section
open scoped Classical BigOperators NNReal
open PaperA.Cubical

def freeAxisCorrelation (K : ℝ) (a : Axis) (n : ℕ) : ℝ :=
  freeLimitCorrelation (Real.tanh K) (latticeAxisPoint a (n : ℤ))

private theorem bulkActivity_nonneg (K : ℝ≥0) : 0 ≤ Real.tanh (K : ℝ) := by
  rw [Real.tanh_eq]
  exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith [K.property])))
    (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)

theorem freeAxisCorrelation_le_of_even_difference (K : ℝ≥0) (a : Axis) {m n : ℕ} (hmn : m ≤ n)
    (parity : (n-m)%2 = 0) : freeAxisCorrelation (K : ℝ) a n ≤ freeAxisCorrelation (K : ℝ) a m := by
  by_cases same : n = m
  · rw [same]
  let k := (n-m)/2
  have hn : n = m+2*k := by dsimp [k]; omega
  have kp : 0 < (k : ℤ) := by
    have pos : 0 < k := by omega
    exact_mod_cast pos
  have cmp := freeLimitCorrelation_coordinate_evenStep_le K a (latticeAxisPoint a (m : ℤ))
    (by simp [latticeAxisPoint]) kp
  rw [← latticeAxisPoint_add,show (m : ℤ)+2*(k : ℤ) = (n : ℤ) by exact_mod_cast hn.symm] at cmp
  exact cmp

theorem freeLimitCorrelation_scaled_step_back_le (K : ℝ≥0) (a : Axis) (v : LatticeVertex) :
    Real.tanh (K : ℝ) * freeLimitCorrelation (Real.tanh (K : ℝ)) v ≤
      freeLimitCorrelation (Real.tanh (K : ℝ)) (v+latticeAxisPoint a (-1)) := by
  let x := Real.tanh (K : ℝ)
  let g := freeLimitCorrelation x
  have x0 : 0 ≤ x := bulkActivity_nonneg K
  have x1 : x ≤ 1 := (Real.tanh_lt_one _).le
  have unit : x ≤ g (latticeAxisPoint a (-1)) := by
    unfold g
    rw [latticeAxisPoint_neg,freeLimitCorrelation_neg x0 x1]
    exact freeLimitCorrelation_axis_unit_ge x0 x1 a
  calc
    _ = g v*x := mul_comm _ _
    _ ≤ g v*g (latticeAxisPoint a (-1)) := mul_le_mul_of_nonneg_left unit (freeLimitPair_nonneg x0 x1 0 v)
    _ ≤ _ := freeLimitCorrelation_association x0 x1 v (latticeAxisPoint a (-1))

theorem freeAxisCorrelation_scaled_le_of_le (K : ℝ≥0) (a : Axis) {m n : ℕ} (hmn : m ≤ n) :
    Real.tanh (K : ℝ) * freeAxisCorrelation (K : ℝ) a n ≤ freeAxisCorrelation (K : ℝ) a m := by
  let x := Real.tanh (K : ℝ)
  have x0 : 0 ≤ x := bulkActivity_nonneg K
  have x1 : x ≤ 1 := (Real.tanh_lt_one _).le
  by_cases parity : (n-m)%2 = 0
  · have g0 : 0 ≤ freeAxisCorrelation (K : ℝ) a n := freeLimitPair_nonneg x0 x1 _ _
    have scaled := mul_le_mul_of_nonneg_right x1 g0
    rw [one_mul] at scaled
    exact scaled.trans (freeAxisCorrelation_le_of_even_difference K a hmn parity)
  have close : m ≤ n-1 := by omega
  have zero : (n-1-m)%2 = 0 := by omega
  have stepBack : x * freeAxisCorrelation (K : ℝ) a n ≤ freeAxisCorrelation (K : ℝ) a (n-1) := by
    have cmp := freeLimitCorrelation_scaled_step_back_le K a (latticeAxisPoint a (n : ℤ))
    rw [← latticeAxisPoint_add,show (n : ℤ)+(-1) = ((n-1 : ℕ) : ℤ) by omega] at cmp
    exact cmp
  exact stepBack.trans (freeAxisCorrelation_le_of_even_difference K a close zero)

theorem freeLimitCorrelation_update_coordinate_le_scaled (K : ℝ≥0) (a : Axis) (v : LatticeVertex)
    (ha : 0 ≤ v a) :
    Real.tanh (K : ℝ) * freeLimitCorrelation (Real.tanh (K : ℝ)) v ≤
      freeLimitCorrelation (Real.tanh (K : ℝ)) (Function.update v a 0) := by
  let w := Function.update v a 0
  let x := Real.tanh (K : ℝ)
  let g := freeLimitCorrelation x
  let k := (v a).toNat/2
  have wa : w a = 0 := by simp [w]
  have count : ((v a).toNat : ℤ) = v a := Int.toNat_of_nonneg ha
  have even : g (w+latticeAxisPoint a (2*(k : ℤ))) ≤ g w := by
    by_cases hk : k = 0
    · simp [hk,latticeAxisPoint]
    · exact freeLimitCorrelation_coordinate_evenStep_le K a w (by rw [wa]) (by exact_mod_cast Nat.pos_of_ne_zero hk)
  have eq (m : ℤ) : w+latticeAxisPoint a m = Function.update v a m := by
    funext j
    by_cases h : j = a <;> simp [h,w,latticeAxisPoint]
  by_cases parity : (v a).toNat%2 = 0
  · have hv : 2*(k : ℤ) = v a := by
      have h : 2*k = (v a).toNat := by dsimp [k]; omega
      rw [← count]
      exact_mod_cast h
    rw [hv,eq,Function.update_eq_self] at even
    have x1 : x ≤ 1 := (Real.tanh_lt_one _).le
    have g0 : 0 ≤ g v := freeLimitPair_nonneg (bulkActivity_nonneg K) x1 0 v
    have scaled := mul_le_mul_of_nonneg_right x1 g0
    rw [one_mul] at scaled
    exact scaled.trans even
  · have hv : 2*(k : ℤ) = v a-1 := by
      have h : 2*k+1 = (v a).toNat := by dsimp [k]; omega
      omega
    have move : w+latticeAxisPoint a (2*(k : ℤ)) = v+latticeAxisPoint a (-1) := by
      rw [hv,eq]
      funext j
      by_cases h : j = a <;> simp [h,latticeAxisPoint,sub_eq_add_neg]
    rw [move] at even
    exact (freeLimitCorrelation_scaled_step_back_le K a v).trans even

private def clearCoordinates (S : Finset Axis) (v : LatticeVertex) : LatticeVertex :=
  fun j => if j ∈ S then 0 else v j

private theorem freeLimitCorrelation_clear_scaled_le (K : ℝ≥0) (v : LatticeVertex)
    (nonNeg : ∀ j, 0 ≤ v j) (S : Finset Axis) :
    (Real.tanh (K : ℝ))^S.card * freeLimitCorrelation (Real.tanh (K : ℝ)) v ≤
      freeLimitCorrelation (Real.tanh (K : ℝ)) (clearCoordinates S v) := by
  induction S using Finset.induction_on with
  | empty =>
    have empty : clearCoordinates ∅ v = v := by funext j; simp [clearCoordinates]
    simp [empty]
  | @insert a S ha ih =>
    let w := clearCoordinates S v
    have cmp := freeLimitCorrelation_update_coordinate_le_scaled K a w (by simpa [w,clearCoordinates,ha] using nonNeg a)
    have upd : Function.update w a 0 = clearCoordinates (insert a S) v := by
      funext j
      by_cases hj : j = a <;> simp [hj,w,clearCoordinates]
    rw [upd] at cmp
    rw [Finset.card_insert_of_notMem ha,pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih (bulkActivity_nonneg K)).trans cmp

/-- Retaining a single coordinate gives an axial upper bound up to the
three nearest-neighbour factors needed for the transverse parities. -/
theorem freeLimitCorrelation_scaled_le_axis_coordinate (K : ℝ≥0) (a : Axis) (v : LatticeVertex) :
    (Real.tanh (K : ℝ))^3 * freeLimitCorrelation (Real.tanh (K : ℝ)) v ≤
      freeAxisCorrelation (K : ℝ) a (v a).natAbs := by
  let w (j : Axis) := |v j|
  let S := (Finset.univ : Finset Axis).erase a
  have cardinality : S.card = 3 := by
    unfold S
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,show Fintype.card Axis = 4 from rfl]
  have eq : clearCoordinates S w = latticeAxisPoint a ((v a).natAbs : ℤ) := by
    funext j
    by_cases h : j = a
    · subst j; simp [clearCoordinates,S,w,latticeAxisPoint]
    · simp [clearCoordinates,S,h,latticeAxisPoint]
  have cmp := freeLimitCorrelation_clear_scaled_le K w (fun j => abs_nonneg (v j)) S
  rw [cardinality,eq,freeLimitCorrelation_abs_eq _ v] at cmp
  exact cmp

theorem freeLimitCorrelation_scaled_axis_of_latticeLength_le (K : ℝ≥0) (a : Axis) (v : LatticeVertex)
    {n : ℕ} (length : (∑ j : Axis, (v j).natAbs) ≤ n) :
    Real.tanh (K : ℝ) * freeAxisCorrelation (K : ℝ) a n ≤
      freeLimitCorrelation (Real.tanh (K : ℝ)) v := by
  have axis := freeAxisCorrelation_scaled_le_of_le K a length
  apply axis.trans
  unfold freeAxisCorrelation
  push_cast
  simpa only [Int.natCast_natAbs] using freeLimitCorrelation_latticeLength_axis_le K a v

end
end PaperA.Ising.Xi
-/
-- P1 END PaperA.NativeFourDimensionalAxialComparison

-- P1 SOURCE PaperA.NativeFourDimensionalAxialGradientAverage block
/-
module

public import PaperA.NativeFourDimensionalAxialComparison
public import Mathlib.NumberTheory.Harmonic.Bounds

/-! Averaging the reflected correlation difference over the position of
the plane. The sum telescopes along each transverse profile. The
argument uses even-step monotonicity and a nearest-neighbour comparison
for the two parities. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.Xi

noncomputable section
open scoped Classical BigOperators NNReal
open PaperA.Cubical

theorem freeLimitCorrelation_scaled_normal_shift_le (K : ℝ≥0) (a : Axis) (v : LatticeVertex) (hv : v a = 0)
    {m n : ℕ} (hmn : m ≤ n) :
    Real.tanh (K : ℝ) * freeLimitCorrelation (Real.tanh (K : ℝ)) (v+latticeAxisPoint a (n : ℤ)) ≤
      freeLimitCorrelation (Real.tanh (K : ℝ)) (v+latticeAxisPoint a (m : ℤ)) := by
  let x := Real.tanh (K : ℝ)
  let g (j : ℕ) := freeLimitCorrelation x (v+latticeAxisPoint a (j : ℤ))
  have x0 : 0 ≤ x := by
    unfold x
    rw [Real.tanh_eq]
    exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith [K.property])))
      (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  have x1 : x ≤ 1 := (Real.tanh_lt_one _).le
  have even (t : ℕ) (ht : m ≤ t) (parity : (t-m)%2 = 0) : g t ≤ g m := by
    let d := (t-m)/2
    have eq : t = m+2*d := by dsimp [d]; omega
    by_cases zero : d = 0
    · have h : t = m := by omega
      rw [h]
    · have dp : 0 < (d : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero zero
      have normal : 0 ≤ (v+latticeAxisPoint a (m : ℤ)) a := by simp [hv,latticeAxisPoint]
      have cmp := freeLimitCorrelation_coordinate_evenStep_le K a (v+latticeAxisPoint a (m : ℤ)) normal dp
      rw [add_assoc,← latticeAxisPoint_add,show (m : ℤ)+2*(d : ℤ) = (t : ℤ) by exact_mod_cast eq.symm] at cmp
      exact cmp
  change x*g n ≤ g m
  by_cases parity : (n-m)%2 = 0
  · have g0 : 0 ≤ g n := freeLimitPair_nonneg x0 x1 _ _
    have small := mul_le_mul_of_nonneg_right x1 g0
    rw [one_mul] at small
    exact small.trans (even n hmn parity)
  · have step := freeLimitCorrelation_scaled_step_back_le K a (v+latticeAxisPoint a (n : ℤ))
    rw [add_assoc,← latticeAxisPoint_add,show (n : ℤ)+(-1) = ((n-1 : ℕ) : ℤ) by omega] at step
    exact step.trans (even (n-1) (by omega) (by omega))

private theorem sum_reflected_difference_le_block (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i)
    (start length gap : ℕ) :
    (∑ j ∈ Finset.range length, (f (start+j)-f (start+gap+j))) ≤
      ∑ j ∈ Finset.range gap, f (start+j) := by
  let F (j : ℕ) := f (start+j)
  have before := Finset.sum_range_add F length gap
  have after := Finset.sum_range_add F gap length
  rw [Nat.add_comm length gap,after] at before
  have tail : 0 ≤ ∑ j ∈ Finset.range gap, F (length+j) := Finset.sum_nonneg fun j _ => hf _
  rw [Finset.sum_sub_distrib]
  simpa only [F,add_assoc] using (show
    (∑ j ∈ Finset.range length, F j) - (∑ j ∈ Finset.range length, F (gap+j)) ≤
      ∑ j ∈ Finset.range gap, F j by linarith only [before,tail])

/-- For a fixed distance `k` to the reflecting plane, averaging the
normal reflected differences costs only `k/m` times the early row sum
and the inverse nearest-neighbour factor. -/
theorem reflected_normal_difference_sum_le (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) {α : ℝ} (hα : 0 < α)
    (scaled : ∀ i j : ℕ, i ≤ j → α*f j ≤ f i) {m : ℕ} (hm : 0 < m) (k : ℕ) :
    (∑ s ∈ Finset.Ico (max (4*m) (2*k)) (8*m), (f (s-k)-f (s+k))) ≤
      ((k : ℝ)/((m : ℝ)*α)) * ∑ t ∈ Finset.range (2*m), f t := by
  let lo := max (4*m) (2*k)
  let start := lo-k
  let length := 8*m-lo
  let S := ∑ t ∈ Finset.range (2*m), f t
  have h₁ : 4*m ≤ lo := le_max_left _ _
  have h₂ : 2*k ≤ lo := le_max_right _ _
  have room : 2*m ≤ start := by dsimp [start]; omega
  have denom : 0 < (m : ℝ)*α := mul_pos (by exact_mod_cast hm) hα
  have scale (j : ℕ) : f (start+j) ≤ S/(2*((m : ℝ)*α)) := by
    have avg : ∑ t ∈ Finset.range (2*m), α*f (start+j) ≤ S := Finset.sum_le_sum fun t ht =>
      scaled t (start+j) ((Finset.mem_range.mp ht).le.trans (room.trans (Nat.le_add_right _ _)))
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at avg
    apply (le_div_iff₀ (by positivity : 0 < 2*((m : ℝ)*α))).mpr
    push_cast at avg
    nlinarith only [avg]
  have shifted :
      (∑ s ∈ Finset.Ico lo (8*m), (f (s-k)-f (s+k))) =
        ∑ j ∈ Finset.range length, (f (start+j)-f (start+2*k+j)) := by
    rw [Finset.sum_Ico_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    have one : lo+j-k = start+j := by dsimp [start]; omega
    have two : lo+j+k = start+2*k+j := by dsimp [start]; omega
    rw [one,two]
  rw [shifted]
  calc
    _ ≤ ∑ j ∈ Finset.range (2*k), f (start+j) := sum_reflected_difference_le_block f hf start length (2*k)
    _ ≤ ∑ _j ∈ Finset.range (2*k), S/(2*((m : ℝ)*α)) := Finset.sum_le_sum (fun j _ => scale j)
    _ = _ := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      push_cast
      unfold S
      field_simp [denom.ne']

/-- With the inverse-square axial weight, the entire near-face sum on
one transverse row is bounded by the row sum times a harmonic factor. -/
theorem reflected_normal_weighted_sum_le (f w : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i)
    {α C : ℝ} (hα : 0 < α) (hC : 0 ≤ C)
    (scaled : ∀ i j : ℕ, i ≤ j → α*f j ≤ f i)
    (weights : ∀ k : ℕ, 0 < k → 0 ≤ w k ∧ w k ≤ C/(k : ℝ)^2) {m : ℕ} (hm : 0 < m) :
    (∑ j ∈ Finset.range (4*m), w (j+1) *
      ∑ s ∈ Finset.Ico (max (4*m) (2*(j+1))) (8*m), (f (s-(j+1))-f (s+(j+1)))) ≤
      (C/((m : ℝ)*α))*(1+Real.log ((4*m : ℕ) : ℝ)) * ∑ t ∈ Finset.range (2*m), f t := by
  let S := ∑ t ∈ Finset.range (2*m), f t
  have S0 : 0 ≤ S := Finset.sum_nonneg fun j _ => hf j
  have denom : 0 < (m : ℝ)*α := mul_pos (by exact_mod_cast hm) hα
  let factor := (C/((m : ℝ)*α))*S
  have factor0 : 0 ≤ factor := mul_nonneg (div_nonneg hC denom.le) S0
  calc
    _ ≤ ∑ j ∈ Finset.range (4*m), factor * (((j : ℝ)+1)⁻¹) := by
      apply Finset.sum_le_sum
      intro j _
      let k := j+1
      have kp : 0 < k := by dsimp [k]; omega
      have kr : 0 < (k : ℝ) := by exact_mod_cast kp
      have term := reflected_normal_difference_sum_le f hf hα scaled hm k
      have nonneg : 0 ≤ ((k : ℝ)/((m : ℝ)*α))*S := mul_nonneg (div_nonneg kr.le denom.le) S0
      calc
        _ ≤ w k * (((k : ℝ)/((m : ℝ)*α))*S) := mul_le_mul_of_nonneg_left term (weights k kp).1
        _ ≤ (C/(k : ℝ)^2)*(((k : ℝ)/((m : ℝ)*α))*S) := mul_le_mul_of_nonneg_right (weights k kp).2 nonneg
        _ = _ := by
          unfold factor k
          push_cast
          field_simp [kr.ne',denom.ne']
    _ = factor * (harmonic (4*m) : ℝ) := by
      rw [← Finset.mul_sum,harmonic]
      push_cast
      rfl
    _ ≤ factor * (1+Real.log ((4*m : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log _) factor0
    _ = _ := by unfold factor; ring

end
end PaperA.Ising.Xi
-/
-- P1 END PaperA.NativeFourDimensionalAxialGradientAverage

-- P1 SOURCE PaperA.NativeFourDimensionalBulkRows block
/-
module

public import PaperA.NativeFourDimensionalPointwiseCut
public import PaperA.IsingCriticalFreeCubeRows

/-! Local infrared row estimates for the bulk free exhaustion. The
window radius is fixed while the ambient free cube grows. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.GaussianReflection

noncomputable section
open scoped BigOperators Classical Topology
open Filter PaperA.Ising.Xi PaperA.Cubical PaperA.Ising.FreeLatticeBox PaperA.Ising.Torus
open PaperA.FK PaperA.FK.Torus

private theorem centered_window_image_le {r R L : ℕ} [NeZero L]
    (hL : 5 ≤ L) (fit : 2*R+1 ≤ L) (hr : r ≤ R) (v : BoxVertex r) :
    (boxEmbedding hL fit).vertex (centerVertices hr v) -
      (boxEmbedding hL fit).vertex (center R) ∈ supBall 0 (2*r) := by
  apply mem_supBall.mpr
  intro j
  let a := (boxEmbedding hL fit).vertex (center R) j
  let b := (boxEmbedding hL fit).vertex (centerVertices hr v) j
  have ha : a.val = R := rfl
  have hb : b.val = (v j).val + (R-r) := centerVertices_val hr v j
  have hv := (v j).isLt
  change cycleNorm ((b-a)-0) ≤ 2*r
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

/-- At every strictly subcritical coupling in the upper half interval,
the row sums over a fixed centered window have the infrared bounds
uniformly in the radius of the ambient free cube. -/
theorem native_subcritical_free_window_rows {K : ℝ}
    (hK : K ∈ Set.Ioo (plusCriticalCoupling/2) plusCriticalCoupling)
    {r R : ℕ} (hr : 0 < r) (fit : r ≤ R) :
    let g (v : BoxVertex r) := isingCorrelation (boxGraph R) (fun _ => K)
      (center R) (centerVertices fit v)
    (∑ v, g v) ≤ infraredFirstRowConstant criticalRowInfraredAmplitude*(r : ℝ)^2 ∧
      (∑ v, (g v)^2) ≤ infraredSquareRowConstant criticalRowInfraredAmplitude*Real.log ((r : ℝ)+1) := by
  intro g
  let b := 2*r+1
  let tol : ℝ := 1/(b : ℝ)^2
  have bPos : 0 < (b : ℝ) := by dsimp [b]; positivity
  have tolPos : 0 < tol := by unfold tol; positivity
  have Kpos : 0 < K := by linarith only [hK.1,plusCriticalCoupling_pos]
  obtain ⟨N₀,N₀_ready⟩ := eventually_atTop.mp
    (native_subcritical_normalized_zeroMode_eventually Kpos hK.2 tolPos)
  let m := N₀+(2*R+5)
  let N := 4*b*m
  let T := 2*N
  have hm : 0 < m := by dsimp [m]; omega
  have hNm : m ≤ N := Nat.le_mul_of_pos_left _ (by dsimp [b]; positivity)
  have size : 5 ≤ T := by dsimp [T,m] at *; omega
  let : NeZero T := ⟨by omega⟩
  have torusFit : 2*R+1 ≤ T := by dsimp [T,m] at *; omega
  have ready : N₀ ≤ N := by dsimp [m] at hNm; omega
  have mode : torusFrequencyCorrelation K (0 : Vertex T) /
      (Fintype.card (Vertex T) : ℝ) ≤ tol := by
    simpa only [torusFrequencyCorrelation,torusFrequencyCharacter_zero] using
      (N₀_ready N ready size).2
  have amp : (16*K)⁻¹ ≤ criticalRowInfraredAmplitude := by
    unfold criticalRowInfraredAmplitude
    apply (inv_le_inv₀ (show 0 < 16*K by positivity) plusCriticalCoupling_pos).mpr
    linarith only [hK.1,plusCriticalCoupling_pos]
  obtain ⟨first,square⟩ := native_auxiliary_torus_rows hr hm Kpos amp mode
  let i := boxEmbedding size torusFit
  let j := (centerVertices fit).trans (i.vertex.trans (translateVertex (-i.vertex (center R))).toEmbedding)
  have mapIn : (Finset.univ.map j) ⊆ supBall (0 : Vertex T) (2*r) := by
    intro w hw
    obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hw
    change i.vertex (centerVertices fit v) + -i.vertex (center R) ∈ supBall (0 : Vertex T) (2*r)
    rw [← sub_eq_add_neg]
    exact centered_window_image_le size torusFit fit v
  have compare (v : BoxVertex r) : g v ≤ torusSpatialCorrelation K (j v) := by
    unfold g torusSpatialCorrelation
    have mono : isingCorrelation (boxGraph R) (fun _ => K) (center R) (centerVertices fit v) ≤
        isingCorrelation (graph T) (fun _ => K) (i.vertex (center R)) (i.vertex (centerVertices fit v)) := by
      rw [isingCorrelation_eq_source _ _ (fun _ => Kpos.le),isingCorrelation_eq_source _ _ (fun _ => Kpos.le)]
      exact sourceCorrelation_le_embedding i (fun _ => Real.tanh K)
        (fun _ => ⟨(native_xi_positive_tanh Kpos).le,(Real.tanh_lt_one _).le⟩) _ _
    have shift := isingCorrelation_translation size Kpos.le (-i.vertex (center R)) (i.vertex (center R))
      (i.vertex (centerVertices fit v))
    rw [add_neg_cancel] at shift
    exact mono.trans_eq shift.symm
  have nonneg (v : BoxVertex r) : 0 ≤ g v := by
    unfold g
    rw [isingCorrelation_eq_source _ _ (fun _ => Kpos.le)]
    exact sourceCorrelation_nonneg _ _ (fun _ => (native_xi_positive_tanh Kpos).le) _ _
  constructor
  · exact (calc
      _ ≤ ∑ v, torusSpatialCorrelation K (j v) := Finset.sum_le_sum (fun v _ => compare v)
      _ = ∑ z ∈ Finset.univ.map j, torusSpatialCorrelation K z := (Finset.sum_map ..).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg mapIn
        (fun z _ _ => torusSpatialCorrelation_nonneg Kpos.le z)).trans first
  · exact (calc
      _ ≤ ∑ v, (torusSpatialCorrelation K (j v))^2 :=
        Finset.sum_le_sum (fun v _ => pow_le_pow_left₀ (nonneg v) (compare v) 2)
      _ = ∑ z ∈ Finset.univ.map j, (torusSpatialCorrelation K z)^2 :=
        (Finset.sum_map Finset.univ j (fun z => (torusSpatialCorrelation K z)^2)).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg mapIn (fun _ _ _ => sq_nonneg _)).trans square

/-- The subcritical bulk truncated susceptibility is quadratic in the
window radius. The sum of squares in that same window is logarithmic. -/
theorem native_subcritical_bulk_window_rows {K : ℝ}
    (hK : K ∈ Set.Ioo (plusCriticalCoupling/2) plusCriticalCoupling) {r : ℕ} (hr : 0 < r) :
    (∑ v : BoxVertex r, nativeBulkTwoPoint K v) ≤
        infraredFirstRowConstant criticalRowInfraredAmplitude*(r : ℝ)^2 ∧
      (∑ v : BoxVertex r, (nativeBulkTwoPoint K v)^2) ≤
        infraredSquareRowConstant criticalRowInfraredAmplitude*Real.log ((r : ℝ)+1) := by
  have Kpos : 0 < K := by linarith only [hK.1,plusCriticalCoupling_pos]
  let g (R : {R : ℕ // r ≤ R}) (v : BoxVertex r) :=
    isingCorrelation (boxGraph R.val) (fun _ => K) (center R.val) (centerVertices R.property v)
  let f (n : ℕ) (v : BoxVertex r) := g ⟨r+n,by omega⟩ v
  have limit (v : BoxVertex r) : Tendsto (fun n => f n v) atTop (𝓝 (nativeBulkTwoPoint K v)) := by
    have mono : Monotone (fun n => f n v) := fun n m h =>
      centered_correlation_mono Kpos (by omega) (by omega : r+n ≤ r+m) v
    have bounded : BddAbove (Set.range (fun n => f n v)) := by
      refine ⟨1,?_⟩
      rintro _ ⟨n,rfl⟩
      unfold f g
      dsimp only
      rw [isingCorrelation_eq_source _ _ (fun _ => Kpos.le)]
      exact sourceCorrelation_le_one _ _
        (fun _ => ⟨(native_xi_positive_tanh Kpos).le,(Real.tanh_lt_one _).le⟩) _ _
    have eq : (⨆ n, f n v) = nativeBulkTwoPoint K v := by
      change sSup (Set.range (fun n => f n v)) =
        sSup (Set.range (fun R : {R : ℕ // r ≤ R} => g R v))
      congr 1
      ext z
      constructor
      · rintro ⟨n,rfl⟩
        exact ⟨⟨r+n,by omega⟩,rfl⟩
      · rintro ⟨⟨R,hR⟩,rfl⟩
        refine ⟨R-r,?_⟩
        have idx : (⟨r+(R-r),by omega⟩ : {R : ℕ // r ≤ R}) = ⟨R,hR⟩ :=
          Subtype.ext (show r+(R-r) = R by omega)
        exact congrArg (fun t => g t v) idx
    rw [← eq]
    exact tendsto_atTop_ciSup mono bounded
  have first : Tendsto (fun n => ∑ v, f n v) atTop (𝓝 (∑ v, nativeBulkTwoPoint K v)) :=
    tendsto_finsetSum _ (fun v _ => limit v)
  have square : Tendsto (fun n => ∑ v, (f n v)^2) atTop (𝓝 (∑ v, (nativeBulkTwoPoint K v)^2)) :=
    tendsto_finsetSum _ (fun v _ => (limit v).pow 2)
  exact ⟨le_of_tendsto' first (fun n => (native_subcritical_free_window_rows hK hr (R := r+n) (by omega)).1),
    le_of_tendsto' square (fun n => (native_subcritical_free_window_rows hK hr (R := r+n) (by omega)).2)⟩

end
end PaperA.Ising.GaussianReflection

-/
-- P1 END PaperA.NativeFourDimensionalBulkRows

-- P1 SOURCE PaperA.NativeFourDimensionalFoldedBoundaryIndex block
/-
module

public import PaperA.IsingTorusFoldedBoundary

/-! Index the finite periodic boundary sum by a fixed free cube. This
keeps its finite index set unchanged as the ambient period tends to infinity. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.Torus

noncomputable section
open scoped Classical BigOperators Fin.NatCast NNReal
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising.FreeLatticeBox PaperA.Ising.Xi

def cubeWindowBondIndex (r : ℕ) : Finset (BoxBond r × BoxVertex r × BoxVertex r) :=
  Finset.univ.filter fun j => j.2.1 ∉ boxOuterBoundary r ∧
    (((boxGraph r).src j.1 = j.2.1 ∧ (boxGraph r).dst j.1 = j.2.2) ∨
      ((boxGraph r).src j.1 = j.2.2 ∧ (boxGraph r).dst j.1 = j.2.1))

variable {M r : ℕ} [NeZero (2*M)]

def boxOrientedEmbedding (hL : 5 ≤ 2*M) (fit : 2*r+1 ≤ 2*M) :
    (BoxBond r × BoxVertex r × BoxVertex r) ↪ OrientedTorusBond M :=
  let i := boxEmbedding hL fit
  i.edge.prodMap (i.vertex.prodMap i.vertex)

private theorem box_interior_mem_supBall (hL : 5 ≤ 2*M) (fit : 2*r+1 ≤ 2*M)
    (hr : 0 < r) (v : BoxVertex r) (hv : v ∉ boxOuterBoundary r) :
    (boxEmbedding hL fit).vertex v ∈ supBall ((boxEmbedding hL fit).vertex (center r)) (r-1) := by
  let i := boxEmbedding hL fit
  apply mem_supBall.mpr
  intro d
  have bounds := (not_mem_boxOuterBoundary_iff v).mp hv d
  apply (coordDistance_le_iff_offset (i.vertex (center r) d) (i.vertex v d) (by omega : 2*(r-1) < 2*M)).mpr
  have oValue : (i.vertex (center r) d).val = r := rfl
  have vValue : (i.vertex v d).val = (v d).val := rfl
  have cValue : (((r-1 : ℕ) : Fin (2*M))).val = r-1 :=
    (Fin.val_natCast _ _).trans (Nat.mod_eq_of_lt (by omega))
  have oneValue : (1 : Fin (2*M)).val = 1 := (Fin.val_one' _).trans (Nat.mod_eq_of_lt (by omega))
  have shift : i.vertex (center r) d - ((r-1 : ℕ) : Fin (2*M)) = 1 := by
    apply Fin.ext
    have order : ((r-1 : ℕ) : Fin (2*M)) ≤ i.vertex (center r) d := by
      change (((r-1 : ℕ) : Fin (2*M))).val ≤ (i.vertex (center r) d).val
      rw [oValue,cValue]
      omega
    rw [Fin.sub_val_of_le order,oValue,cValue,oneValue]
    omega
  have order : (1 : Fin (2*M)) ≤ i.vertex v d := by
    change (1 : Fin (2*M)).val ≤ (i.vertex v d).val
    rw [oneValue,vValue]
    omega
  rw [shift,Fin.sub_val_of_le order,oneValue,vValue]
  omega

theorem foldedWindowBonds_eq_cube_map (hL : 5 ≤ 2*M) (fit : 2*r+1 ≤ 2*M) (hr : 0 < r) :
    foldedWindowBonds ((boxEmbedding hL fit).vertex (center r)) r =
      (cubeWindowBondIndex r).map (boxOrientedEmbedding hL fit) := by
  let i := boxEmbedding hL fit
  let f := boxOrientedEmbedding hL fit
  ext ⟨e,x,y⟩
  constructor
  · intro h
    have hx := (Finset.mem_filter.mp h).2.1
    have ends := (Finset.mem_filter.mp h).2.2
    obtain ⟨v,int,rfl⟩ := innerBall_has_cube_preimage hL fit hr x hx
    have incident : (graph (2*M)).src e = i.vertex v ∨ (graph (2*M)).dst e = i.vertex v :=
      ends.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
    obtain ⟨b,rfl⟩ := boxEmbedding_covers_interior_bond hL fit v int e incident
    rcases ends with ⟨a,b'⟩ | ⟨a,b'⟩
    · have src : (boxGraph r).src b = v := i.vertex.injective ((i.src_eq b).symm.trans a)
      have dst : i.vertex ((boxGraph r).dst b) = y := (i.dst_eq b).symm.trans b'
      exact Finset.mem_map.mpr ⟨(b,v,(boxGraph r).dst b),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,int,Or.inl ⟨src,rfl⟩⟩,by
          change (i.edge b,i.vertex v,i.vertex ((boxGraph r).dst b)) = _
          rw [dst]⟩
    · have src : i.vertex ((boxGraph r).src b) = y := (i.src_eq b).symm.trans a
      have dst : (boxGraph r).dst b = v := i.vertex.injective ((i.dst_eq b).symm.trans b')
      exact Finset.mem_map.mpr ⟨(b,v,(boxGraph r).src b),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,int,Or.inr ⟨rfl,dst⟩⟩,by
          change (i.edge b,i.vertex v,i.vertex ((boxGraph r).src b)) = _
          rw [src]⟩
  · intro h
    obtain ⟨⟨b,u,v⟩,hb,he⟩ := Finset.mem_map.mp h
    change (i.edge b,i.vertex u,i.vertex v) = (e,x,y) at he
    cases he
    have h := (Finset.mem_filter.mp hb).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,box_interior_mem_supBall hL fit hr u h.1,?_⟩
    unfold orientedEndpoints
    dsimp only
    rw [i.src_eq,i.dst_eq]
    exact h.2.elim (fun h => Or.inl ⟨congrArg i.vertex h.1,congrArg i.vertex h.2⟩)
      (fun h => Or.inr ⟨congrArg i.vertex h.1,congrArg i.vertex h.2⟩)

theorem torusWindowBoundarySum_eq_cube_sum (hL : 5 ≤ 2*M) (fit : 2*r+1 ≤ 2*M)
    (hr : 0 < r) (K : ℝ≥0) :
    let i := boxEmbedding hL fit
    let o := i.vertex (center r)
    torusWindowBoundarySum hL K o r =
      ∑ a : FoldDirection, ∑ j ∈ cubeWindowBondIndex r,
        (K : ℝ) * (windowFold hL o r a).boundaryProduct K o (i.vertex j.2.1) (i.vertex j.2.2) := by
  intro i o
  unfold torusWindowBoundarySum
  apply Finset.sum_congr rfl
  intro a _
  rw [foldedWindowBonds_eq_cube_map hL fit hr,Finset.sum_map]
  rfl

end
end PaperA.Ising.Torus
-/
-- P1 END PaperA.NativeFourDimensionalFoldedBoundaryIndex

-- P1 SOURCE PaperA.NativeFourDimensionalMagnetizationRay block
/-
module

public import PaperA.NativeFourDimensionalCutFromSusceptibility
public import PaperA.IsingFiniteGHS

/-! GHS extrapolation from a fixed subcritical positive-field ray to
the critical isotherm, using the native exhaustion by free cubes. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.FreeLatticeBox

noncomputable section
open scoped NNReal Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.Ising.StaticWinding

private theorem box_incidence_filters_card (r : ℕ) (v : BoxVertex r)
    (srcDec : DecidablePred fun e => (boxGraph r).src e = v)
    (dstDec : DecidablePred fun e => (boxGraph r).dst e = v) :
    (@Finset.filter _ (fun e => (boxGraph r).src e = v) srcDec Finset.univ).card +
      (@Finset.filter _ (fun e => (boxGraph r).dst e = v) dstDec Finset.univ).card ≤ 8 := by
  let axis (e : BoxBond r) := e.val.1
  have source : (@Finset.filter _ (fun e => (boxGraph r).src e = v) srcDec Finset.univ).card ≤ 4 := by
    change _ ≤ (Finset.univ : Finset Axis).card
    apply Finset.card_le_card_of_injOn axis (fun _ _ => Finset.mem_univ _)
    intro e he f hf axes
    have same := (Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hf).2.symm
    apply Subtype.ext
    apply Prod.ext axes
    exact same
  have target : (@Finset.filter _ (fun e => (boxGraph r).dst e = v) dstDec Finset.univ).card ≤ 4 := by
    change _ ≤ (Finset.univ : Finset Axis).card
    apply Finset.card_le_card_of_injOn axis (fun _ _ => Finset.mem_univ _)
    intro e he f hf axes
    have same := (Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hf).2.symm
    apply Subtype.ext
    apply Prod.ext axes
    funext j
    apply Fin.ext
    have atAxis := congrArg (fun z : BoxVertex r => (z j).val) same
    simp only [boxGraph_dst_val] at atAxis
    change e.val.1 = f.val.1 at axes
    rw [axes] at atAxis
    omega
  omega

private theorem fieldIsingMagnetization_box_le_one (r : ℕ) (K : BoxBond r → ℝ)
    (b : BoxVertex r → ℝ) (u : BoxVertex r) :
    fieldIsingMagnetization (boxGraph r) K b u 1 ≤ 1 := by
  unfold fieldIsingMagnetization
  apply (div_le_iff₀ (fieldIsingPartition_pos _ _ _ _)).mpr
  rw [one_mul,fieldIsingPartition]
  apply Finset.sum_le_sum
  intro σ _
  apply mul_le_of_le_one_left
  · unfold fieldIsingWeight isingWeight
    positivity
  · unfold spinSign
    split <;> norm_num

/-- On the four-dimensional free cube, a coupling increase of d costs
at most an 8*d decrease in the uniform field along the GHS comparison. -/
theorem latticeFreeBoxField_le_subcriticalRay {K : ℝ≥0} {d h : ℝ}
    (dNonneg : 0 ≤ d) (dLe : d ≤ (K : ℝ)) (hNonneg : 0 ≤ h) (r : ℕ) :
    latticeFreeBoxField K r h ≤ latticeFreeBoxField ⟨(K : ℝ)-d,sub_nonneg.mpr dLe⟩ r (h+8*d) := by
  let S : Finset (BoxBond r) := Finset.univ
  let K₀ : BoxBond r → ℝ := fun _ => (K : ℝ)-d
  let b₀ : BoxVertex r → ℝ := fun _ => h+8*d
  have such := fieldIsingMagnetization_antitone_nonnegative_interpolation
    (boxGraph r) K₀ b₀ (center r) S 8 (M := 1) (a := 8) (t₀ := 0) (t₁ := d)
    zero_le_one (by norm_num) (fun v => box_incidence_filters_card r v _ _)
  have Ct (t : ℝ) (e : BoxBond r) : isingAffineCouplings K₀ (changedBondSlope S) t e = (K : ℝ)-d+t := by
    simp [isingAffineCouplings,K₀,changedBondSlope,S]
  have bt (t : ℝ) (u : BoxVertex r) : b₀ u + t*(-8) = h + 8*(d-t) := by
    unfold b₀
    ring
  have anti := such
    (fun t ht e => by
      change 0 ≤ isingAffineCouplings K₀ (changedBondSlope S) t e
      rw [Ct]
      exact add_nonneg (sub_nonneg.mpr dLe) ht.1)
    (fun t ht v => by
      change 0 ≤ b₀ v + t*(-8)
      rw [bt t v]
      exact add_nonneg hNonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr ht.2)))
    (fun t _ e _ => ⟨fieldIsingMagnetization_box_le_one r _ _ ((boxGraph r).src e),
      fieldIsingMagnetization_box_le_one r _ _ ((boxGraph r).dst e)⟩)
  have compare := anti (show (0 : ℝ) ∈ Set.Icc 0 d from ⟨le_rfl,dNonneg⟩)
    (show d ∈ Set.Icc 0 d from ⟨dNonneg,le_rfl⟩) dNonneg
  have Kend : isingAffineCouplings K₀ (changedBondSlope S) d = fun _ => (K : ℝ) := by
    funext e
    rw [Ct]
    ring
  have Kstart : isingAffineCouplings K₀ (changedBondSlope S) 0 = K₀ := by
    funext e
    rw [Ct,add_zero]
  have bend : (fun u => b₀ u + d*(-8)) = fun _ => h := by
    funext u
    simpa only [sub_self,mul_zero,add_zero] using bt d u
  have bstart : (fun u => b₀ u + 0*(-8)) = b₀ := by
    simp only [zero_mul,add_zero]
  dsimp only at compare
  rw [Kend,Kstart,bend,bstart] at compare
  exact compare

theorem latticeBulkMagnetization_le_subcriticalRay {K : ℝ≥0} {d h : ℝ}
    (dNonneg : 0 ≤ d) (dLe : d ≤ (K : ℝ)) (hNonneg : 0 ≤ h) :
    latticeBulkMagnetization K h ≤ latticeBulkMagnetization ⟨(K : ℝ)-d,sub_nonneg.mpr dLe⟩ (h+8*d) := by
  unfold latticeBulkMagnetization
  apply ciSup_le
  intro r
  exact (latticeFreeBoxField_le_subcriticalRay dNonneg dLe hNonneg r).trans
    (latticeFreeBoxField_le_bulk _ _ r)

end
end PaperA.Ising.FreeLatticeBox

namespace PaperA.CompletePauliLift

open scoped NNReal
open PaperA.Ising.Xi PaperA.Ising.GaussianReflection PaperA.Ising.FreeLatticeBox PaperA.LowTemperature

/-- The subcritical ray of deficit h with uniform field 9*h.
The envelope is measured using the ray parameter h. -/
def NativeSubcriticalRayMagnetizationUpper (C hMax : ℝ) : Prop :=
  ∀ h : ℝ, 0 < h → ∀ hK : h ≤ plusCriticalCoupling, h ≤ hMax →
    latticeBulkMagnetization ⟨plusCriticalCoupling-h,sub_nonneg.mpr hK⟩ (9*h) ≤
      C*(h^(1/3 : ℝ)*|Real.log h|)

theorem criticalBulkSmallFieldUpper_of_subcriticalRay {C hMax : ℝ} (hMaxK : hMax ≤ plusCriticalCoupling)
    (ray : NativeSubcriticalRayMagnetizationUpper C hMax) : CriticalBulkSmallFieldUpper C hMax := by
  intro h hp hMax'
  have compare := latticeBulkMagnetization_le_subcriticalRay (K := criticalMagnetizationCoupling)
    (d := h) (h := h) hp.le (hMax'.trans hMaxK) hp.le
  rw [show h+8*h = 9*h by ring] at compare
  exact compare.trans (ray h hp (hMax'.trans hMaxK) hMax')

theorem native_critical_protection_of_susceptibility_inputs_and_ray
    {C hMax : ℝ} (hC : 1 ≤ C) (hMaxPos : 0 < hMax) (hMaxOne : hMax ≤ 1)
    (hMaxK : hMax ≤ plusCriticalCoupling) (inverseSlope : NativeInverseSusceptibilityLower)
    (noCut : NativeNoCutSusceptibilityLower)
    (ray : NativeSubcriticalRayMagnetizationUpper C hMax) : UniformNativeCriticalProtection :=
  native_critical_protection_of_susceptibility_inputs_and_bulk hC hMaxPos hMaxOne
    inverseSlope noCut (criticalBulkSmallFieldUpper_of_subcriticalRay hMaxK ray)

end PaperA.CompletePauliLift

-/
-- P1 END PaperA.NativeFourDimensionalMagnetizationRay

-- P1 SOURCE PaperA.NativeFourDimensionalNearReflectionSum block
/-
module

public import PaperA.NativeFourDimensionalAxialInfrared
public import PaperA.NativeFourDimensionalAxialGradientAverage

section NativeFourDimensionalFarReflectionSum

/-! The part of the reflected sum whose inside endpoint is at least
half a window radius from the reflecting face is controlled directly
by the truncated susceptibility. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.Xi

noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.Ising.FreeLatticeBox PaperA.Ising.Torus PaperA.Ising.GaussianReflection

private abbrev CubeOrientedBond (r : ℕ) := BoxBond r × BoxVertex r × BoxVertex r

private theorem boxBond_no_loop {r : ℕ} (e : BoxBond r) : (boxGraph r).src e ≠ (boxGraph r).dst e := by
  intro eq
  have val := congrArg (fun v : BoxVertex r => (v e.val.1).val) eq
  simp only [boxGraph_src_val,boxGraph_dst_val,ite_true] at val
  omega

private theorem boxBond_eq_of_axis_dst_eq {r : ℕ} {e f : BoxBond r}
    (axis : e.val.1 = f.val.1) (dst : (boxGraph r).dst e = (boxGraph r).dst f) : e = f := by
  apply Subtype.ext
  apply Prod.ext axis
  funext a
  apply Fin.ext
  have hx := congrArg (fun v : BoxVertex r => (v a).val) dst
  simp only [boxGraph_dst_val,axis] at hx
  omega

private theorem cubeWindowBondIndex_fiber_card_le {r : ℕ} (v : BoxVertex r) :
    ((cubeWindowBondIndex r).filter (fun j => j.2.1 = v)).card ≤ 8 := by
  let F := (cubeWindowBondIndex r).filter fun j => j.2.1 = v
  let code (j : CubeOrientedBond r) : FoldDirection :=
    (j.1.val.1,decide ((boxGraph r).src j.1 = v))
  have degree : F.card ≤ (Finset.univ : Finset FoldDirection).card := by
    apply Finset.card_le_card_of_injOn code (fun _ _ => Finset.mem_univ _)
    intro j hj l hl same
    obtain ⟨e,x,y⟩ := j
    obtain ⟨f,x',y'⟩ := l
    obtain ⟨jh,jx⟩ := Finset.mem_filter.mp hj
    obtain ⟨lh,lx⟩ := Finset.mem_filter.mp hl
    change x = v at jx
    change x' = v at lx
    subst x x'
    have axis : e.val.1 = f.val.1 := congrArg (fun p : FoldDirection => p.1) same
    have orient : ((boxGraph r).src e = v) ↔ ((boxGraph r).src f = v) := by
      simpa only [code,Prod.snd,decide_eq_decide] using congrArg Prod.snd same
    have je := (Finset.mem_filter.mp jh).2.2
    have le := (Finset.mem_filter.mp lh).2.2
    have eEnds : (((boxGraph r).src e = v ∧ (boxGraph r).dst e = y) ∨
        ((boxGraph r).src e = y ∧ (boxGraph r).dst e = v)) := je
    have fEnds : (((boxGraph r).src f = v ∧ (boxGraph r).dst f = y') ∨
        ((boxGraph r).src f = y' ∧ (boxGraph r).dst f = v)) := le
    by_cases h : (boxGraph r).src e = v
    · have h' := orient.mp h
      have eEq : e = f := Subtype.ext (Prod.ext axis (h.trans h'.symm))
      subst f
      have outE : (boxGraph r).dst e = y := eEnds.elim And.right fun he =>
        (boxBond_no_loop e (h.trans he.2.symm)).elim
      have outF : (boxGraph r).dst e = y' := fEnds.elim And.right fun he =>
        (boxBond_no_loop e (h.trans he.2.symm)).elim
      rw [← outE,← outF]
    · have h' : (boxGraph r).src f ≠ v := fun h' => h (orient.mpr h')
      have eIn := eEnds.resolve_left (fun h₀ => h h₀.1)
      have fIn := fEnds.resolve_left (fun h₀ => h' h₀.1)
      have eEq := boxBond_eq_of_axis_dst_eq axis (eIn.2.trans fIn.2.symm)
      subst f
      rw [← eIn.1,← fIn.1]
  exact degree.trans_eq (by simp [FoldDirection,Axis])

theorem cubeWindowBondIndex_sum_le_site_sum {r : ℕ} (g : BoxVertex r → ℝ) (g0 : ∀ v, 0 ≤ g v) :
    (∑ j ∈ cubeWindowBondIndex r, g j.2.1) ≤ 8*∑ v, g v := by
  have maps (j : CubeOrientedBond r) (_ : j ∈ cubeWindowBondIndex r) : j.2.1 ∈ (Finset.univ : Finset (BoxVertex r)) :=
    Finset.mem_univ _
  rw [← Finset.sum_fiberwise_of_maps_to maps,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  let F := (cubeWindowBondIndex r).filter fun j => j.2.1 = v
  have eq : (∑ j ∈ F, g j.2.1) = ∑ _j ∈ F, g v := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [(Finset.mem_filter.mp hj).2]
  rw [eq,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast cubeWindowBondIndex_fiber_card_le v) (g0 v)

def orientedNormalCoordinate (i : FoldDirection) (v : LatticeVertex) : ℤ :=
  if i.2 then v i.1 else -(v i.1)

theorem orientedNormal_neighbor_bounds {r : ℕ} (i : FoldDirection) (j : BoxBond r × BoxVertex r × BoxVertex r)
    (hj : j ∈ cubeWindowBondIndex r) :
    orientedNormalCoordinate i (cubeLatticePoint r j.2.2) ≤ orientedNormalCoordinate i (cubeLatticePoint r j.2.1)+1 ∧
      orientedNormalCoordinate i (cubeLatticePoint r j.2.1) ≤ orientedNormalCoordinate i (cubeLatticePoint r j.2.2)+1 := by
  have ends := (Finset.mem_filter.mp hj).2.2
  rcases ends with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [← a,← b] <;>
    simp only [orientedNormalCoordinate,cubeLatticePoint,boxGraph_src_val,boxGraph_dst_val]
  all_goals split <;> split <;> omega

theorem latticeMirror_diff_axis (i : FoldDirection) (r : ℕ) (u : LatticeVertex) :
    latticeWindowMirror i r u-u = latticeAxisPoint i.1 (2*(signedRadius i.2 r-u i.1)) := by
  funext j
  by_cases h : j = i.1
  · subst j
    simp [latticeWindowMirror,latticeAxisPoint]
    omega
  · simp [latticeWindowMirror,latticeAxisPoint,h]

def bulkFarBoundarySum (K : ℝ) (r : ℕ) : ℝ :=
  ∑ i : FoldDirection, ∑ j ∈ (cubeWindowBondIndex r).filter
      (fun j => orientedNormalCoordinate i (cubeLatticePoint r j.2.1) ≤ ((r/2 : ℕ) : ℤ)),
    let g := freeLimitCorrelation (Real.tanh K)
    let x := cubeLatticePoint r j.2.1
    let y := cubeLatticePoint r j.2.2
    K * ((g x - g (latticeWindowMirror i r x)) * g (latticeWindowMirror i r y-y))

/-- The far portion of the reflected sum is bounded by the truncated
susceptibility divided by the square of the radius. -/
theorem native_subcritical_bulk_farBoundarySum_le :
    ∃ B > (0 : ℝ), ∀ K ∈ Set.Ioo (plusCriticalCoupling/2) plusCriticalCoupling,
      ∀ r : ℕ, 4 ≤ r → bulkFarBoundarySum K r ≤
        B/(r : ℝ)^2 * ∑ v : BoxVertex r, nativeBulkTwoPoint K v := by
  obtain ⟨C,Cpos,corr⟩ := native_subcritical_axial_infrared_upper
  refine ⟨256*plusCriticalCoupling*C,by have := plusCriticalCoupling_pos; positivity,?_⟩
  intro K hK r hr
  have Kpos : 0 < K := by linarith only [hK.1,plusCriticalCoupling_pos]
  let g := freeLimitCorrelation (Real.tanh K)
  let A := plusCriticalCoupling*(4*C/(r : ℝ)^2)
  have A0 : 0 ≤ A := by have := plusCriticalCoupling_pos; unfold A; positivity
  have g0 (x : LatticeVertex) : 0 ≤ g x := freeLimitPair_nonneg (native_xi_positive_tanh Kpos).le (Real.tanh_lt_one _).le _ _
  have rayBound (i : FoldDirection) (j : CubeOrientedBond r) (hj : j ∈ cubeWindowBondIndex r)
      (far : orientedNormalCoordinate i (cubeLatticePoint r j.2.1) ≤ ((r/2 : ℕ) : ℤ)) :
      g (latticeWindowMirror i r (cubeLatticePoint r j.2.2) - cubeLatticePoint r j.2.2) ≤ 4*C/(r : ℝ)^2 := by
    let y := cubeLatticePoint r j.2.2
    let t := 2*(signedRadius i.2 r-y i.1)
    have bound := cubeLatticePoint_mem r j.2.2 i.1
    have dist := (orientedNormal_neighbor_bounds i j hj).1.trans (add_le_add_left far 1)
    have abs : ((r : ℤ)/2) ≤ (t.natAbs : ℤ) := by
      rw [Int.natCast_natAbs]
      cases hi : i.2
      · simp only [orientedNormalCoordinate,hi,Bool.false_eq_true,ite_false] at dist
        unfold t
        rw [hi,show signedRadius false r = -(r : ℤ) from rfl,abs_of_nonpos (by
          change -(r : ℤ) ≤ y i.1 ∧ y i.1 ≤ r at bound
          omega)]
        change -(y i.1) ≤ ((r/2 : ℕ) : ℤ)+1 at dist
        omega
      · simp only [orientedNormalCoordinate,hi,ite_true] at dist
        unfold t
        rw [hi,show signedRadius true r = (r : ℤ) from rfl,abs_of_nonneg (by
          change -(r : ℤ) ≤ y i.1 ∧ y i.1 ≤ r at bound
          omega)]
        change y i.1 ≤ ((r/2 : ℕ) : ℤ)+1 at dist
        omega
    have rang : (r : ℝ) ≤ 2*((t.natAbs : ℝ)+1) := by
      exact_mod_cast (show r ≤ 2*(t.natAbs+1) by omega)
    change g (latticeWindowMirror i r y-y) ≤ _
    rw [latticeMirror_diff_axis]
    have eq := freeLimitCorrelation_change_axis (native_xi_positive_tanh Kpos).le (Real.tanh_lt_one _).le i.1 t
    change g (latticeAxisPoint i.1 t) = freeAxisCorrelation K 0 t.natAbs at eq
    rw [eq]
    calc
      _ ≤ C/((t.natAbs : ℝ)+1)^2 := corr K hK 0 _
      _ = (4*C)/(2*((t.natAbs : ℝ)+1))^2 := by field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) rang 2)
  have axisBound (i : FoldDirection) :
      (∑ j ∈ (cubeWindowBondIndex r).filter
        (fun j => orientedNormalCoordinate i (cubeLatticePoint r j.2.1) ≤ ((r/2 : ℕ) : ℤ)),
        let x := cubeLatticePoint r j.2.1
        let y := cubeLatticePoint r j.2.2
        K * ((g x - g (latticeWindowMirror i r x)) * g (latticeWindowMirror i r y-y))) ≤
        A * (8*∑ v : BoxVertex r, g (cubeLatticePoint r v)) := by
    calc
      _ ≤ ∑ j ∈ (cubeWindowBondIndex r).filter
          (fun j => orientedNormalCoordinate i (cubeLatticePoint r j.2.1) ≤ ((r/2 : ℕ) : ℤ)),
          A*g (cubeLatticePoint r j.2.1) := by
        apply Finset.sum_le_sum
        intro j hj
        let x := cubeLatticePoint r j.2.1
        let y := cubeLatticePoint r j.2.2
        have h := Finset.mem_filter.mp hj
        calc
          _ ≤ K*(g x*g (latticeWindowMirror i r y-y)) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (sub_le_self _ (g0 _)) (g0 _)) Kpos.le
          _ ≤ plusCriticalCoupling*(g x*(4*C/(r : ℝ)^2)) :=
            mul_le_mul hK.2.le (mul_le_mul_of_nonneg_left (rayBound i j h.1 h.2) (g0 _))
              (mul_nonneg (g0 _) (g0 _)) plusCriticalCoupling_pos.le
          _ = _ := by unfold A; ring
      _ ≤ ∑ j ∈ cubeWindowBondIndex r, A*g (cubeLatticePoint r j.2.1) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun j _ _ => mul_nonneg A0 (g0 _))
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (cubeWindowBondIndex_sum_le_site_sum _ (fun v => g0 _)) A0
  unfold bulkFarBoundarySum
  calc
    _ ≤ ∑ _i : FoldDirection, A * (8*∑ v : BoxVertex r, g (cubeLatticePoint r v)) := Finset.sum_le_sum (fun i _ => axisBound i)
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,show Fintype.card FoldDirection = 8 by decide,nsmul_eq_mul]
      simp only [Nat.cast_ofNat,bulkTwoPoint_eq_freeLimit Kpos]
      unfold A g
      ring

end
end PaperA.Ising.Xi

end
end NativeFourDimensionalFarReflectionSum

section NativeFourDimensionalNearReflectionRow

/-! Apply the reflected normal-row averaging inequality to the native
four-dimensional bulk correlations and their axial infrared envelope. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.Xi

noncomputable section
open scoped Classical BigOperators NNReal
open PaperA.Cubical PaperA.Ising.GaussianReflection

def axialNeighborEnvelope (K : ℝ) (a : Axis) (k : ℕ) : ℝ :=
  ∑ j : Fin 3, freeAxisCorrelation K a (2*(k-1+j.val))

theorem freeAxisCorrelation_le_axialNeighborEnvelope {K : ℝ} (hK : 0 < K) (a : Axis) {k l : ℕ}
    (hk : 0 < k) (lower : k-1 ≤ l) (upper : l ≤ k+1) :
    freeAxisCorrelation K a (2*l) ≤ axialNeighborEnvelope K a k := by
  let j : Fin 3 := ⟨l-(k-1),by omega⟩
  have align : k-1+j.val = l := by dsimp [j]; omega
  unfold axialNeighborEnvelope
  rw [← align]
  exact Finset.single_le_sum (f := fun z : Fin 3 => freeAxisCorrelation K a (2*(k-1+z.val)))
    (fun _ _ => freeLimitPair_nonneg (native_xi_positive_tanh hK).le (Real.tanh_lt_one _).le _ _)
    (Finset.mem_univ j)

def bulkNormalProfile (K : ℝ) (a : Axis) (v : LatticeVertex) (n : ℕ) : ℝ :=
  freeLimitCorrelation (Real.tanh K) (v+latticeAxisPoint a (n : ℤ))

theorem bulkNormalProfile_reflected_difference_nonneg (K : ℝ≥0) (a : Axis) (v : LatticeVertex)
    (hv : v a = 0) {s k : ℕ} (ks : k ≤ s) :
    0 ≤ bulkNormalProfile (K : ℝ) a v (s-k) - bulkNormalProfile (K : ℝ) a v (s+k) := by
  by_cases zero : k = 0
  · simp [zero]
  have kpos : 0 < (k : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero zero
  have normal : 0 ≤ (v+latticeAxisPoint a ((s-k : ℕ) : ℤ)) a := by simp [hv,latticeAxisPoint]
  have cmp := freeLimitCorrelation_coordinate_evenStep_le K a (v+latticeAxisPoint a ((s-k : ℕ) : ℤ)) normal kpos
  have arith : ((s-k : ℕ) : ℤ) + 2*(k : ℤ) = ((s+k : ℕ) : ℤ) := by omega
  rw [add_assoc,← latticeAxisPoint_add,arith] at cmp
  exact sub_nonneg.mpr cmp

/-- Bound the native near-plane contribution on one transverse row
after summing the radii in `[4m,8m)`. The three terms of the envelope
cover all normal coordinates of a nearest neighbour. -/
theorem native_subcritical_reflected_near_row_sum_upper :
    ∃ C > (0 : ℝ), ∀ K ∈ Set.Ioo (plusCriticalCoupling/2) plusCriticalCoupling,
      ∀ (a : Axis) (v : LatticeVertex), v a = 0 → ∀ {m : ℕ}, 0 < m →
        (∑ j ∈ Finset.range (4*m), axialNeighborEnvelope K a (j+1) *
          ∑ s ∈ Finset.Ico (max (4*m) (2*(j+1))) (8*m),
            (bulkNormalProfile K a v (s-(j+1))-bulkNormalProfile K a v (s+(j+1)))) ≤
          (C/((m : ℝ)*Real.tanh K))*(1+Real.log ((4*m : ℕ) : ℝ)) *
            ∑ t ∈ Finset.range (2*m), bulkNormalProfile K a v t := by
  obtain ⟨C,hC,axial⟩ := native_subcritical_axial_infrared_upper
  refine ⟨3*C,by positivity,?_⟩
  intro K hK a v hv m hm
  have Kpos : 0 < K := by linarith only [hK.1,plusCriticalCoupling_pos]
  let activity := Real.tanh K
  have positive : 0 < activity := native_xi_positive_tanh Kpos
  have atMostOne : activity ≤ 1 := (Real.tanh_lt_one _).le
  let k₀ : ℝ≥0 := ⟨K,Kpos.le⟩
  have scaled (i j : ℕ) (h : i ≤ j) : activity*bulkNormalProfile K a v j ≤ bulkNormalProfile K a v i :=
    freeLimitCorrelation_scaled_normal_shift_le k₀ a v hv h
  have weight (k : ℕ) (hk : 0 < k) :
      0 ≤ axialNeighborEnvelope K a k ∧ axialNeighborEnvelope K a k ≤ (3*C)/(k : ℝ)^2 := by
    unfold axialNeighborEnvelope
    refine ⟨Finset.sum_nonneg fun _ _ => freeLimitPair_nonneg positive.le atMostOne _ _,?_⟩
    calc
      _ ≤ ∑ j : Fin 3, C/(k : ℝ)^2 := by
        apply Finset.sum_le_sum
        intro j _
        have h : (k : ℝ) ≤ ((2*(k-1+j.val) : ℕ) : ℝ)+1 := by
          exact_mod_cast (show k ≤ 2*(k-1+j.val)+1 by omega)
        exact (axial K hK a _).trans (div_le_div_of_nonneg_left hC.le (by positivity)
          (pow_le_pow_left₀ (by positivity) h 2))
      _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]; ring
  exact reflected_normal_weighted_sum_le (bulkNormalProfile K a v) (axialNeighborEnvelope K a)
    (fun _ => freeLimitPair_nonneg positive.le atMostOne _ _) positive (by positivity) scaled weight hm

end
end PaperA.Ising.Xi

end
end NativeFourDimensionalNearReflectionRow

section NativeFourDimensionalNearReflectionBond

/-! Identify the near-face term of each native oriented bond with the
normal reflected difference on its transverse row. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.Xi

noncomputable section
open scoped Classical BigOperators NNReal
open PaperA.Cubical PaperA.Ising.FreeLatticeBox PaperA.Ising.Torus

def transversePoint (a : Axis) (v : LatticeVertex) : LatticeVertex := Function.update v a 0

theorem transversePoint_axis (a : Axis) (v : LatticeVertex) : transversePoint a v a = 0 := by
  simp [transversePoint]

def orientedDepth (i : FoldDirection) (r : ℕ) (v : LatticeVertex) : ℕ :=
  (r-(orientedNormalCoordinate i v).toNat)

private theorem bulkNormalProfile_toNat_eq_correlation (K : ℝ) (i : FoldDirection) (z : LatticeVertex)
    (h : 0 ≤ orientedNormalCoordinate i z) :
    bulkNormalProfile K i.1 (transversePoint i.1 z) (orientedNormalCoordinate i z).toNat =
      freeLimitCorrelation (Real.tanh K) z := by
  unfold bulkNormalProfile
  let w := transversePoint i.1 z + latticeAxisPoint i.1 ((orientedNormalCoordinate i z).toNat : ℤ)
  change freeLimitCorrelation (Real.tanh K) w = _
  rw [← freeLimitCorrelation_abs_eq (Real.tanh K) w,← freeLimitCorrelation_abs_eq (Real.tanh K) z]
  congr 1
  funext j
  by_cases hj : j = i.1
  · subst j
    have n : ((orientedNormalCoordinate i z).toNat : ℤ) = orientedNormalCoordinate i z := Int.toNat_of_nonneg h
    simp only [w,transversePoint,Pi.add_apply,Function.update_self,latticeAxisPoint,zero_add,n]
    unfold orientedNormalCoordinate
    split <;> simp
  · simp [w,transversePoint,latticeAxisPoint,hj]

private theorem transversePoint_reflected (i : FoldDirection) (r : ℕ) (z : LatticeVertex) :
    transversePoint i.1 (latticeWindowMirror i r z) = transversePoint i.1 z := by
  funext j
  by_cases h : j = i.1 <;> simp [h,transversePoint,latticeWindowMirror]

private theorem orientedNormal_reflected (i : FoldDirection) (r : ℕ) (z : LatticeVertex) :
    orientedNormalCoordinate i (latticeWindowMirror i r z) = 2*(r : ℤ)-orientedNormalCoordinate i z := by
  rcases i with ⟨a,sign⟩
  cases sign <;> simp [orientedNormalCoordinate,latticeWindowMirror,signedRadius] <;> omega

private theorem orientedNormal_abs_bound {r : ℕ} (i : FoldDirection) {v : LatticeVertex} (hv : InFreeCube r v) :
    -(r : ℤ) ≤ orientedNormalCoordinate i v ∧ orientedNormalCoordinate i v ≤ r := by
  have h := hv i.1
  cases i.2 <;> simp [orientedNormalCoordinate] <;> omega

private theorem orientedNormal_cube_interior {r : ℕ} (i : FoldDirection) (v : BoxVertex r)
    (hv : v ∉ boxOuterBoundary r) : orientedNormalCoordinate i (cubeLatticePoint r v) < (r : ℤ) := by
  have h := (not_mem_boxOuterBoundary_iff v).mp hv i.1
  cases i.2 <;> simp [orientedNormalCoordinate,cubeLatticePoint] <;> omega

/-- Positive distance to the chosen face for a near-side interior site. -/
theorem orientedDepth_near_site {r : ℕ} (i : FoldDirection) (v : BoxVertex r) (int : v ∉ boxOuterBoundary r)
    (near : ((r/2 : ℕ) : ℤ) < orientedNormalCoordinate i (cubeLatticePoint r v)) :
    0 < orientedDepth i r (cubeLatticePoint r v) ∧
      2*orientedDepth i r (cubeLatticePoint r v) ≤ r := by
  have small := orientedNormal_cube_interior i v int
  unfold orientedDepth
  omega

/-- A near-face native bond contributes at most the axial envelope of
its depth times the difference of the two evaluations on its row. -/
theorem native_near_bond_le_reflected_row (K : ℝ≥0) (hK : 0 < (K : ℝ)) {r : ℕ} (i : FoldDirection)
    (j : BoxBond r × BoxVertex r × BoxVertex r) (hj : j ∈ cubeWindowBondIndex r)
    (near : ((r/2 : ℕ) : ℤ) < orientedNormalCoordinate i (cubeLatticePoint r j.2.1)) :
    let g := freeLimitCorrelation (Real.tanh (K : ℝ))
    let x := cubeLatticePoint r j.2.1
    let y := cubeLatticePoint r j.2.2
    let k := orientedDepth i r x
    let p := bulkNormalProfile (K : ℝ) i.1 (transversePoint i.1 x)
    (g x-g (latticeWindowMirror i r x))*g (latticeWindowMirror i r y-y) ≤
      axialNeighborEnvelope (K : ℝ) i.1 k * (p (r-k)-p (r+k)) := by
  intro g x y k p
  have boundary := orientedNormal_cube_interior i j.2.1 (Finset.mem_filter.mp hj).2.1
  change orientedNormalCoordinate i x < (r : ℤ) at boundary
  change ((r/2 : ℕ) : ℤ) < orientedNormalCoordinate i x at near
  have x0 : 0 ≤ orientedNormalCoordinate i x := by omega
  have xEq : (orientedNormalCoordinate i x).toNat = r-k := by dsimp [k,orientedDepth]; omega
  have xρ0 : 0 ≤ orientedNormalCoordinate i (latticeWindowMirror i r x) := by
    rw [orientedNormal_reflected]
    omega
  have xρEq : (orientedNormalCoordinate i (latticeWindowMirror i r x)).toNat = r+k := by
    rw [orientedNormal_reflected]
    dsimp [k,orientedDepth]
    omega
  have gEq : g x = p (r-k) := by
    have row := bulkNormalProfile_toNat_eq_correlation (K : ℝ) i x x0
    rw [xEq] at row
    exact row.symm
  have gρEq : g (latticeWindowMirror i r x) = p (r+k) := by
    have row := bulkNormalProfile_toNat_eq_correlation (K : ℝ) i (latticeWindowMirror i r x) xρ0
    rw [transversePoint_reflected,xρEq] at row
    exact row.symm
  have kr := orientedDepth_near_site i j.2.1 (Finset.mem_filter.mp hj).2.1 near
  have step := orientedNormal_neighbor_bounds i j hj
  have yb : -(r : ℤ) ≤ orientedNormalCoordinate i y ∧ orientedNormalCoordinate i y ≤ r :=
    orientedNormal_abs_bound i (cubeLatticePoint_mem r j.2.2)
  let l := ((r : ℤ)-orientedNormalCoordinate i y).toNat
  have castL : (l : ℤ) = (r : ℤ)-orientedNormalCoordinate i y := Int.toNat_of_nonneg (by omega)
  have left : k-1 ≤ l := by dsimp [k,orientedDepth,x,y] at *; omega
  have right : l ≤ k+1 := by dsimp [k,orientedDepth,x,y] at *; omega
  have distance : (2*(signedRadius i.2 r-y i.1)).natAbs = 2*l := by
    apply Int.ofNat_inj.mp
    rw [Nat.cast_mul,Nat.cast_ofNat,Int.natCast_natAbs,castL]
    cases hi : i.2
    · simp only [orientedNormalCoordinate,hi,Bool.false_eq_true,ite_false] at yb ⊢
      rw [show signedRadius false r = -(r : ℤ) from rfl,abs_of_nonpos (by omega)]
      omega
    · simp only [orientedNormalCoordinate,hi,ite_true] at yb ⊢
      rw [show signedRadius true r = (r : ℤ) from rfl,abs_of_nonneg (by omega)]
  have axis : g (latticeWindowMirror i r y-y) = freeAxisCorrelation (K : ℝ) i.1 (2*l) := by
    rw [latticeMirror_diff_axis]
    have align := freeLimitCorrelation_change_axis (native_xi_positive_tanh hK).le (Real.tanh_lt_one _).le
      i.1 (2*(signedRadius i.2 r-y i.1))
    rw [distance] at align
    have axisAlign := freeLimitCorrelation_change_axis (native_xi_positive_tanh hK).le (Real.tanh_lt_one _).le
      i.1 ((2*l : ℕ) : ℤ)
    rw [Int.natAbs_natCast] at axisAlign
    exact align.trans axisAlign.symm
  rw [gEq,gρEq,axis,mul_comm (axialNeighborEnvelope _ _ _)]
  exact mul_le_mul_of_nonneg_left (freeAxisCorrelation_le_axialNeighborEnvelope hK i.1 kr.1 left right)
    (bulkNormalProfile_reflected_difference_nonneg K i.1 (transversePoint i.1 x) (transversePoint_axis i.1 x)
      (by dsimp [k,orientedDepth]; omega))

end
end PaperA.Ising.Xi

end
end NativeFourDimensionalNearReflectionBond

section NativeFourDimensionalNearReflectionSum

/-! Group the near-face contributions over the transverse rows of a
fixed larger free cube and over positive distances to the face. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.Xi

noncomputable section
open scoped Classical BigOperators NNReal Fin.NatCast
open PaperA.Cubical PaperA.Ising.FreeLatticeBox PaperA.Ising.Torus PaperA.Ising.GaussianReflection

def cubeTransverseGrid (a : Axis) (R : ℕ) : Finset (BoxVertex R) :=
  Finset.univ.filter fun v => (v a).val = R

def projectTransverseSite {r R : ℕ} (a : Axis) (fit : r ≤ R) (v : BoxVertex r) : BoxVertex R :=
  Function.update (centerVertices fit v) a (center R a)

theorem projectTransverseSite_mem {r R : ℕ} (a : Axis) (fit : r ≤ R) (v : BoxVertex r) :
    projectTransverseSite a fit v ∈ cubeTransverseGrid a R := by
  simp [projectTransverseSite,cubeTransverseGrid,center]

theorem latticePoint_projectTransverseSite {r R : ℕ} (a : Axis) (fit : r ≤ R) (v : BoxVertex r) :
    cubeLatticePoint R (projectTransverseSite a fit v) = transversePoint a (cubeLatticePoint r v) := by
  funext j
  by_cases h : j = a
  · subst j; simp [projectTransverseSite,transversePoint,cubeLatticePoint,center]
  · simp [projectTransverseSite,transversePoint,cubeLatticePoint,h,centerVertices_val]
    omega

def bulkNearDirectionSum (K : ℝ) (s : ℕ) (i : FoldDirection) : ℝ :=
  ∑ j ∈ (cubeWindowBondIndex s).filter
      (fun j => ((s/2 : ℕ) : ℤ) < orientedNormalCoordinate i (cubeLatticePoint s j.2.1)),
    let g := freeLimitCorrelation (Real.tanh K)
    let x := cubeLatticePoint s j.2.1
    let y := cubeLatticePoint s j.2.2
    K * ((g x - g (latticeWindowMirror i s x)) * g (latticeWindowMirror i s y-y))

def bulkNearBoundarySum (K : ℝ) (s : ℕ) : ℝ := ∑ i : FoldDirection, bulkNearDirectionSum K s i

theorem bulkWindowBoundarySum_eq_far_add_near (K : ℝ) (r : ℕ) :
    bulkWindowBoundarySum K r = bulkFarBoundarySum K r + bulkNearBoundarySum K r := by
  unfold bulkWindowBoundarySum bulkFarBoundarySum bulkNearBoundarySum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold bulkNearDirectionSum
  have parts : ((cubeWindowBondIndex r).filter
      (fun j => ((r/2 : ℕ) : ℤ) < orientedNormalCoordinate i (cubeLatticePoint r j.2.1))) =
      (cubeWindowBondIndex r).filter
        (fun j => ¬ orientedNormalCoordinate i (cubeLatticePoint r j.2.1) ≤ ((r/2 : ℕ) : ℤ)) := by
    ext j
    simp only [Finset.mem_filter,not_le]
  rw [parts,Finset.sum_filter_add_sum_filter_not]

private def nearSites (i : FoldDirection) (s : ℕ) : Finset (BoxVertex s) :=
  Finset.univ.filter fun v => v ∉ boxOuterBoundary s ∧
    ((s/2 : ℕ) : ℤ) < orientedNormalCoordinate i (cubeLatticePoint s v)

private def nearSiteWeight (K : ℝ) (i : FoldDirection) (s : ℕ) (v : BoxVertex s) : ℝ :=
  let x := cubeLatticePoint s v
  let k := orientedDepth i s x
  let f := bulkNormalProfile K i.1 (transversePoint i.1 x)
  axialNeighborEnvelope K i.1 k * (f (s-k) - f (s+k))

private theorem nearSiteWeight_nonneg (K : ℝ≥0) (hK : 0 < (K : ℝ)) (i : FoldDirection) (s : ℕ) (v : BoxVertex s) :
    0 ≤ nearSiteWeight (K : ℝ) i s v := by
  let x := cubeLatticePoint s v
  let k := orientedDepth i s x
  let u := transversePoint i.1 x
  change 0 ≤ axialNeighborEnvelope (K : ℝ) i.1 k *
    (bulkNormalProfile (K : ℝ) i.1 u (s-k)-bulkNormalProfile (K : ℝ) i.1 u (s+k))
  have envelope : 0 ≤ axialNeighborEnvelope (K : ℝ) i.1 k := Finset.sum_nonneg fun _ _ =>
    freeLimitPair_nonneg (native_xi_positive_tanh hK).le (Real.tanh_lt_one _).le _ _
  exact mul_nonneg envelope (bulkNormalProfile_reflected_difference_nonneg K i.1 u
    (transversePoint_axis i.1 x) (by dsimp [k,orientedDepth]; omega))

private theorem bulkNearDirectionSum_le_site_sum (K : ℝ≥0) (hK : 0 < (K : ℝ)) (cold : (K : ℝ) < plusCriticalCoupling)
    (i : FoldDirection) (s : ℕ) :
    bulkNearDirectionSum (K : ℝ) s i ≤ 8*plusCriticalCoupling * ∑ v ∈ nearSites i s, nearSiteWeight (K : ℝ) i s v := by
  let W (v : BoxVertex s) := if v ∈ nearSites i s then nearSiteWeight (K : ℝ) i s v else 0
  have W0 (v : BoxVertex s) : 0 ≤ W v := by
    unfold W
    split
    · exact nearSiteWeight_nonneg K hK i s v
    · exact le_rfl
  unfold bulkNearDirectionSum
  calc
    _ ≤ ∑ j ∈ (cubeWindowBondIndex s).filter
        (fun j => ((s/2 : ℕ) : ℤ) < orientedNormalCoordinate i (cubeLatticePoint s j.2.1)),
        plusCriticalCoupling*W j.2.1 := by
      apply Finset.sum_le_sum
      intro j hj
      have h := Finset.mem_filter.mp hj
      have hit : j.2.1 ∈ nearSites i s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h.1).2.1,h.2⟩
      simp only [W,ite_eq_left hit]
      apply le_trans (mul_le_mul_of_nonneg_left (native_near_bond_le_reflected_row K hK i j h.1 h.2) K.property)
      exact mul_le_mul_of_nonneg_right cold.le (nearSiteWeight_nonneg K hK i s j.2.1)
    _ ≤ ∑ j ∈ cubeWindowBondIndex s, plusCriticalCoupling * W j.2.1 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun j _ _ => mul_nonneg plusCriticalCoupling_pos.le (W0 j.2.1))
    _ ≤ plusCriticalCoupling * (8*∑ v, W v) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (cubeWindowBondIndex_sum_le_site_sum W W0) plusCriticalCoupling_pos.le
    _ = _ := by
      have row : (∑ v, W v) = ∑ v ∈ nearSites i s, nearSiteWeight (K : ℝ) i s v := by
        unfold W
        rw [← Finset.sum_filter]
        rw [show (Finset.univ.filter fun v => v ∈ nearSites i s) = nearSites i s from by ext v; simp]
      rw [row]
      ring

def nearRadiusTerm (K : ℝ) (i : FoldDirection) (s R : ℕ) (u : BoxVertex R) (j : ℕ) : ℝ :=
  let f := bulkNormalProfile K i.1 (cubeLatticePoint R u)
  if 2*(j+1) ≤ s then axialNeighborEnvelope K i.1 (j+1) * (f (s-(j+1))-f (s+(j+1))) else 0

private theorem nearRadiusTerm_nonneg (K : ℝ≥0) (hK : 0 < (K : ℝ)) (i : FoldDirection) (s R : ℕ)
    (u : BoxVertex R) (hu : u ∈ cubeTransverseGrid i.1 R) (j : ℕ) :
    0 ≤ nearRadiusTerm (K : ℝ) i s R u j := by
  unfold nearRadiusTerm
  dsimp only
  split
  · rename_i h
    have normal : cubeLatticePoint R u i.1 = 0 := by
      unfold cubeLatticePoint
      rw [(Finset.mem_filter.mp hu).2,sub_self]
    apply mul_nonneg
    · exact Finset.sum_nonneg fun _ _ => freeLimitPair_nonneg (native_xi_positive_tanh hK).le (Real.tanh_lt_one _).le _ _
    · exact bulkNormalProfile_reflected_difference_nonneg K i.1 (cubeLatticePoint R u) normal (by omega)
  · exact le_rfl

private theorem nearSite_project_injOn {s R : ℕ} (i : FoldDirection) (fit : s ≤ R) :
    Set.InjOn (fun v : BoxVertex s => (projectTransverseSite i.1 fit v,
      orientedDepth i s (cubeLatticePoint s v)-1)) (nearSites i s : Set (BoxVertex s)) := by
  intro v hv w hw eq
  let x := cubeLatticePoint s v
  let y := cubeLatticePoint s w
  have vv : ((s/2 : ℕ) : ℤ) < orientedNormalCoordinate i x := (Finset.mem_filter.mp hv).2.2
  have ww : ((s/2 : ℕ) : ℤ) < orientedNormalCoordinate i y := (Finset.mem_filter.mp hw).2.2
  have kv := (orientedDepth_near_site i v (Finset.mem_filter.mp hv).2.1 vv).1
  have kw := (orientedDepth_near_site i w (Finset.mem_filter.mp hw).2.1 ww).1
  have same : orientedDepth i s x-1 = orientedDepth i s y-1 := congrArg (fun p : BoxVertex R × ℕ => p.2) eq
  have vx : -(s : ℤ) ≤ x i.1 ∧ x i.1 ≤ s := cubeLatticePoint_mem s v i.1
  have vy : -(s : ℤ) ≤ y i.1 ∧ y i.1 ≤ s := cubeLatticePoint_mem s w i.1
  have normX : orientedNormalCoordinate i x ≤ s := by cases hi : i.2 <;> simp [orientedNormalCoordinate,hi] <;> omega
  have normY : orientedNormalCoordinate i y ≤ s := by cases hi : i.2 <;> simp [orientedNormalCoordinate,hi] <;> omega
  have normals : orientedNormalCoordinate i x = orientedNormalCoordinate i y := by
    change 0 < orientedDepth i s x at kv
    change 0 < orientedDepth i s y at kw
    unfold orientedDepth at same kv kw
    omega
  have projected : transversePoint i.1 x = transversePoint i.1 y := by
    have e := congrArg (fun p : BoxVertex R × ℕ => cubeLatticePoint R p.1) eq
    exact (latticePoint_projectTransverseSite i.1 fit v).symm.trans
      (e.trans (latticePoint_projectTransverseSite i.1 fit w))
  apply cubeLatticePoint_injective s
  funext a
  by_cases sameAxis : a = i.1
  · subst a
    change x i.1 = y i.1
    cases hi : i.2 <;> simpa [orientedNormalCoordinate,hi] using normals
  · simpa [transversePoint,sameAxis] using congrFun projected a

/-- Bound the near-face sum at one radius by an explicit sum over
the transverse sites and inward distances in a larger fixed window. -/
theorem native_bulk_near_direction_le_fixed_index (K : ℝ≥0) (hK : 0 < (K : ℝ)) (cold : (K : ℝ) < plusCriticalCoupling)
    (i : FoldDirection) {m s : ℕ} (hs : s < 8*m) :
    bulkNearDirectionSum (K : ℝ) s i ≤ 8*plusCriticalCoupling *
      ∑ u ∈ cubeTransverseGrid i.1 (8*m), ∑ j ∈ Finset.range (4*m), nearRadiusTerm (K : ℝ) i s (8*m) u j := by
  have fit : s ≤ 8*m := hs.le
  let U := cubeTransverseGrid i.1 (8*m)
  let F := Finset.range (4*m)
  let code (v : BoxVertex s) := (projectTransverseSite i.1 fit v,orientedDepth i s (cubeLatticePoint s v)-1)
  let W := nearRadiusTerm (K : ℝ) i s (8*m)
  have group : (∑ v ∈ nearSites i s, nearSiteWeight (K : ℝ) i s v) ≤ ∑ p ∈ U ×ˢ F, W p.1 p.2 := by
    apply Finset.sum_le_sum_of_injOn code (nearSite_project_injOn i fit)
    · intro p hp
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hp
      have hd := orientedDepth_near_site i v (Finset.mem_filter.mp hv).2.1 (Finset.mem_filter.mp hv).2.2
      refine Finset.mem_product.mpr ⟨projectTransverseSite_mem i.1 fit v,Finset.mem_range.mpr ?_⟩
      change orientedDepth i s (cubeLatticePoint s v)-1 < 4*m
      omega
    · intro v hv
      have hd := orientedDepth_near_site i v (Finset.mem_filter.mp hv).2.1 (Finset.mem_filter.mp hv).2.2
      have e : orientedDepth i s (cubeLatticePoint s v)-1+1 = orientedDepth i s (cubeLatticePoint s v) := by omega
      apply le_of_eq
      unfold W nearRadiusTerm code nearSiteWeight
      dsimp only
      rw [latticePoint_projectTransverseSite,e,ite_eq_left hd.2]
    · intro p hp _
      exact nearRadiusTerm_nonneg K hK i s (8*m) p.1 (Finset.mem_product.mp hp).1 p.2
  rw [Finset.sum_product] at group
  exact (bulkNearDirectionSum_le_site_sum K hK cold i s).trans
    (mul_le_mul_of_nonneg_left group (by have := plusCriticalCoupling_pos; positivity))

private theorem nearTerm_sum_over_radii (K : ℝ) (i : FoldDirection) (m : ℕ) (u : BoxVertex (8*m)) (j : ℕ) :
    (∑ s ∈ Finset.Ico (4*m) (8*m), nearRadiusTerm K i s (8*m) u j) =
      axialNeighborEnvelope K i.1 (j+1) *
        ∑ s ∈ Finset.Ico (max (4*m) (2*(j+1))) (8*m),
          (bulkNormalProfile K i.1 (cubeLatticePoint (8*m) u) (s-(j+1)) -
            bulkNormalProfile K i.1 (cubeLatticePoint (8*m) u) (s+(j+1))) := by
  unfold nearRadiusTerm
  dsimp only
  rw [← Finset.sum_filter,← Finset.mul_sum]
  have ranges : ((Finset.Ico (4*m) (8*m)).filter (fun s => 2*(j+1) ≤ s)) =
      Finset.Ico (max (4*m) (2*(j+1))) (8*m) := by
    ext s
    simp only [Finset.mem_filter,Finset.mem_Ico,max_le_iff]
    tauto
  rw [ranges]

private theorem nearDirections_averaged_le_rows :
    ∃ B > (0 : ℝ), ∀ (K : ℝ≥0), (K : ℝ) ∈ Set.Ioo (plusCriticalCoupling/2) plusCriticalCoupling →
    ∀ (i : FoldDirection) {m : ℕ}, 0 < m →
      (∑ s ∈ Finset.Ico (4*m) (8*m), bulkNearDirectionSum (K : ℝ) s i) ≤
        (B/((m : ℝ)*Real.tanh (K : ℝ)))*(1+Real.log ((4*m : ℕ) : ℝ)) *
          ∑ u ∈ cubeTransverseGrid i.1 (8*m), ∑ t ∈ Finset.range (2*m), bulkNormalProfile (K : ℝ) i.1
            (cubeLatticePoint (8*m) u) t := by
  obtain ⟨C,Cpos,row⟩ := native_subcritical_reflected_near_row_sum_upper
  refine ⟨8*plusCriticalCoupling*C,by have := plusCriticalCoupling_pos; positivity,?_⟩
  intro K hK i m hm
  have Kpos : 0 < (K : ℝ) := by linarith only [hK.1,plusCriticalCoupling_pos]
  let U := cubeTransverseGrid i.1 (8*m)
  let F := Finset.range (4*m)
  let I := Finset.Ico (4*m) (8*m)
  let H (u : BoxVertex (8*m)) (j : ℕ) := ∑ s ∈ I, nearRadiusTerm (K : ℝ) i s (8*m) u j
  have each (u : BoxVertex (8*m)) (hu : u ∈ U) :
      (∑ j ∈ F, H u j) ≤ (C/((m : ℝ)*Real.tanh (K : ℝ)))*(1+Real.log ((4*m : ℕ) : ℝ)) *
        ∑ t ∈ Finset.range (2*m), bulkNormalProfile (K : ℝ) i.1 (cubeLatticePoint (8*m) u) t := by
    have normal : cubeLatticePoint (8*m) u i.1 = 0 := by
      unfold cubeLatticePoint
      rw [(Finset.mem_filter.mp hu).2,sub_self]
    simpa only [H,I,F,nearTerm_sum_over_radii] using row (K : ℝ) hK i.1 (cubeLatticePoint (8*m) u) normal hm
  change (∑ s ∈ I, _) ≤ _
  calc
    _ ≤ ∑ s ∈ I, (8*plusCriticalCoupling) * ∑ u ∈ U, ∑ j ∈ F, nearRadiusTerm (K : ℝ) i s (8*m) u j :=
      Finset.sum_le_sum (fun s hs => native_bulk_near_direction_le_fixed_index K Kpos hK.2 i (Finset.mem_Ico.mp hs).2)
    _ = (8*plusCriticalCoupling)*∑ u ∈ U, ∑ j ∈ F, H u j := by
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_comm]
    _ ≤ (8*plusCriticalCoupling)*∑ u ∈ U,
          (C/((m : ℝ)*Real.tanh (K : ℝ)))*(1+Real.log ((4*m : ℕ) : ℝ)) *
            ∑ t ∈ Finset.range (2*m), bulkNormalProfile (K : ℝ) i.1 (cubeLatticePoint (8*m) u) t :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum each) (by have := plusCriticalCoupling_pos; positivity)
    _ = _ := by
      rw [← Finset.mul_sum]
      ring

private def liftProfileIndex {R : ℕ} (a : Axis) (p : BoxVertex R × ℕ) : BoxVertex R :=
  Function.update p.1 a ((R+p.2 : ℕ) : Fin (2*R+1))

private theorem liftProfileIndex_axis {R : ℕ} (a : Axis) (p : BoxVertex R × ℕ) (fits : p.2 ≤ R) :
    (liftProfileIndex a p a).val = R+p.2 := by
  rw [liftProfileIndex,Function.update_self,Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]

theorem sum_transverse_profile_le_bulk_window {R L : ℕ} (fit : L ≤ R+1) {K : ℝ} (hK : 0 < K) (a : Axis) :
    (∑ u ∈ cubeTransverseGrid a R, ∑ t ∈ Finset.range L, bulkNormalProfile K a (cubeLatticePoint R u) t) ≤
      ∑ v : BoxVertex R, nativeBulkTwoPoint K v := by
  let W (p : BoxVertex R × ℕ) := bulkNormalProfile K a (cubeLatticePoint R p.1) p.2
  change (∑ u ∈ cubeTransverseGrid a R, ∑ t ∈ Finset.range L, W (u,t)) ≤ _
  rw [← Finset.sum_product _ _ W]
  apply Finset.sum_le_sum_of_injOn (liftProfileIndex a)
  · intro p hp q hq eq
    have pt := (Finset.mem_range.mp (Finset.mem_product.mp hp).2)
    have qt := (Finset.mem_range.mp (Finset.mem_product.mp hq).2)
    have pv := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
    have qv := (Finset.mem_filter.mp (Finset.mem_product.mp hq).1).2
    have time : p.2 = q.2 := by
      have atAxis := congrArg (fun v : BoxVertex R => (v a).val) eq
      rw [liftProfileIndex_axis a p (by omega),liftProfileIndex_axis a q (by omega)] at atAxis
      omega
    apply Prod.ext _ time
    funext j
    by_cases h : j = a
    · subst j; exact Fin.ext (pv.trans qv.symm)
    · simpa [liftProfileIndex,h] using congrFun eq j
  · intro p _
    exact Finset.mem_univ _
  · intro p hp
    obtain ⟨hu,ht⟩ := Finset.mem_product.mp hp
    have f : p.2 ≤ R := by have := Finset.mem_range.mp ht; omega
    have normal := (Finset.mem_filter.mp hu).2
    rw [bulkTwoPoint_eq_freeLimit hK]
    apply le_of_eq
    unfold W
    unfold bulkNormalProfile
    congr 1
    funext j
    by_cases hj : j = a
    · subst j
      simp only [Pi.add_apply,cubeLatticePoint,normal,latticeAxisPoint,Function.update_self,sub_self,zero_add]
      rw [liftProfileIndex_axis a p f]
      push_cast
      ring
    · simp [cubeLatticePoint,latticeAxisPoint,liftProfileIndex,hj]
  · intro v _ _
    rw [bulkTwoPoint_eq_freeLimit hK]
    exact freeLimitPair_nonneg (native_xi_positive_tanh hK).le (Real.tanh_lt_one _).le _ _

theorem native_subcritical_bulk_nearBoundarySum_avg_le :
    ∃ C > (0 : ℝ), ∀ (K : ℝ≥0), (K : ℝ) ∈ Set.Ioo (plusCriticalCoupling/2) plusCriticalCoupling →
    ∀ {m : ℕ}, 0 < m →
      (∑ s ∈ Finset.Ico (4*m) (8*m), bulkNearBoundarySum (K : ℝ) s) ≤
        (C/((m : ℝ)*Real.tanh (K : ℝ)))*(1+Real.log ((4*m : ℕ) : ℝ)) *
          ∑ v : BoxVertex (8*m), nativeBulkTwoPoint (K : ℝ) v := by
  obtain ⟨B,hB,dirs⟩ := nearDirections_averaged_le_rows
  refine ⟨8*B,by positivity,?_⟩
  intro K hK m hm
  have Kpos : 0 < (K : ℝ) := by linarith only [hK.1,plusCriticalCoupling_pos]
  let L := (B/((m : ℝ)*Real.tanh (K : ℝ)))*(1+Real.log ((4*m : ℕ) : ℝ))
  have L0 : 0 ≤ L := by
    have log0 : 0 ≤ Real.log ((4*m : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 4*m by omega))
    have x0 := native_xi_positive_tanh Kpos
    unfold L
    positivity
  unfold bulkNearBoundarySum
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ i : FoldDirection, L * ∑ v : BoxVertex (8*m), nativeBulkTwoPoint (K : ℝ) v := by
      apply Finset.sum_le_sum
      intro i _
      exact (dirs K hK i hm).trans (mul_le_mul_of_nonneg_left
        (sum_transverse_profile_le_bulk_window (show 2*m ≤ 8*m+1 by omega) Kpos i.1) L0)
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,show Fintype.card FoldDirection = 8 by decide,nsmul_eq_mul]
      unfold L
      push_cast
      ring

end
end PaperA.Ising.Xi

end
end NativeFourDimensionalNearReflectionSum
-/
-- P1 END PaperA.NativeFourDimensionalNearReflectionSum

-- P1 SOURCE PaperA.NativeFourDimensionalPeriodicFreeLimit block
/-
module

public import PaperA.NativeFourDimensionalFoldedCutTransfer
public import PaperA.IsingSupportCorrelationStability
public import PaperA.IsingFiniteLatticeCertificate
public import Mathlib.Analysis.SpecificLimits.Normed

/-! Compare the periodic two-point function to the free-cube value
by adding the missing bonds in the actual periodic graph. Their
endpoints are beyond the cube interior, so the subcritical finite
certificate controls the total difference. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.Torus

noncomputable section
open scoped Classical BigOperators Topology
open Filter PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.FK.Torus.IsingGeometry
open PaperA.Ising.FreeLatticeBox PaperA.Ising.Xi

theorem native_periodic_center_correlation_sub_free_le_exp {L R q : ℕ} [NeZero L]
    (hL : 5 ≤ L) (certFits : 4*q+4 ≤ L) (fit : 2*R+1 ≤ L) (hr : 0 < R)
    {K a : ℝ} (hK : 0 < K) (hq : 0 < q) (ha : 0 < a) (ha1 : a < 1)
    (certificate : FreeCertificate (Real.tanh K) q a) (v : BoxVertex R) :
    let i := boxEmbedding hL fit
    let g := isingCorrelation (graph L) (fun _ => K) (i.vertex (center R)) (i.vertex v)
    let f := isingCorrelation (boxGraph R) (fun _ => K) (center R) v
    0 ≤ g-f ∧ g-f ≤ 8*(L : ℝ)^4*a^(R/q) := by
  intro i g f
  let : DecidableEq (Bond L) := fun a b => Classical.propDecidable (a=b)
  let o := i.vertex (center R)
  let H := Finset.univ.map i.edge
  let D := Finset.univ \ H
  let x (_ : Bond L) := Real.tanh K
  have activities (e : Bond L) : 0 ≤ x e ∧ x e ≤ 1 :=
    ⟨(native_xi_positive_tanh hK).le,(Real.tanh_lt_one _).le⟩
  have free : sourceCorrelationOn (graph L) x H o (i.vertex v) = f := by
    rw [i.sourceCorrelationOn_map,sourceCorrelationOn_univ]
    exact (isingCorrelation_eq_source (boxGraph R) (fun _ => K) (fun _ => hK.le) _ _).symm
  have periodic : sourceCorrelation (graph L) x o (i.vertex v) = g :=
    (isingCorrelation_eq_source (graph L) (fun _ => K) (fun _ => hK.le) _ _).symm
  have all : D ∪ H = Finset.univ := by ext e; simp [D]
  have dis : Disjoint D H := Finset.disjoint_left.mpr fun _ hd hh => (Finset.mem_sdiff.mp hd).2 hh
  have far (e : Bond L) (he : e ∈ D) (w : Vertex L)
      (incident : (graph L).src e = w ∨ (graph L).dst e = w) : R ≤ distance o w := by
    by_contra! h
    have hw : w ∈ supBall o (R-1) := mem_supBall.mpr fun j =>
      (coordDistance_le_distance o w j).trans (by omega)
    obtain ⟨z,int,rfl⟩ := innerBall_has_cube_preimage hL fit hr w hw
    obtain ⟨b,rfl⟩ := boxEmbedding_covers_interior_bond hL fit z int e incident
    exact (Finset.mem_sdiff.mp he).2 (Finset.mem_map_of_mem _ (Finset.mem_univ _))
  have decay (w : Vertex L) (h : R ≤ distance o w) : sourceCorrelation (graph L) x o w ≤ a^(R/q) := by
    rw [← isingCorrelation_eq_source (graph L) (fun _ => K) (fun _ => hK.le)]
    exact (ising_torus_correlation_of_free_certificate hL certFits certificate hq ha ha1
      (fun _ => K) (fun _ => hK.le) (fun _ => le_rfl) o w).1.trans
      (pow_le_pow_of_le_one ha.le ha1.le (Nat.div_le_div_right h))
  have card : (Fintype.card (Bond L) : ℝ) = 4*(L : ℝ)^4 := by
    rw [Fintype.card_congr (bondAnchorEquiv hL)]
    simp [Fintype.card_prod,Vertex,Axis,Nat.cast_mul,Nat.cast_pow]
  refine ⟨sub_nonneg.mpr ?_,?_⟩
  · rw [← free,← periodic,← sourceCorrelationOn_univ]
    exact sourceCorrelationOn_mono_support (graph L) x activities (Finset.subset_univ H) _ _
  have added := sourceCorrelationOn_union_sub_le (graph L) x activities D H dis o (i.vertex v)
  rw [all,sourceCorrelationOn_univ,free,periodic] at added
  calc
    _ ≤ _ := added
    _ ≤ ∑ _e ∈ D, 2*a^(R/q) := by
      apply Finset.sum_le_sum
      intro e he
      have ds := decay ((graph L).src e) (far e he _ (Or.inl rfl))
      have dt := decay ((graph L).dst e) (far e he _ (Or.inr rfl))
      calc
        _ ≤ x e * (a^(R/q)+a^(R/q)) := mul_le_mul_of_nonneg_left (add_le_add ds dt) (activities e).1
        _ ≤ 1 * (a^(R/q)+a^(R/q)) := mul_le_mul_of_nonneg_right (activities e).2 (by positivity)
        _ = _ := by ring
    _ ≤ (Fintype.card (Bond L) : ℝ)*(2*a^(R/q)) := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ D) (by positivity)
    _ = _ := by rw [card]; ring

/-- At fixed subcritical coupling the periodic correlation has a uniform
vanishing error against the free cube for periods growing linearly with
the cube size. The bound holds simultaneously for every second vertex. -/
theorem native_subcritical_periodic_free_uniform {K : ℝ} (hK : 0 < K) (cold : K < plusCriticalCoupling) :
    ∃ q : ℕ, 0 < q ∧ ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ n : ℕ, ∀ [NeZero (8*((n+1)*q))], ∀ (size : 5 ≤ 8*((n+1)*q))
      (fit : 2*((n+1)*q)+1 ≤ 8*((n+1)*q)), ∀ v : BoxVertex ((n+1)*q),
        let R := (n+1)*q
        let L := 8*R
        let i := boxEmbedding size fit
        let g := isingCorrelation (graph L) (fun _ => K) (i.vertex (center R)) (i.vertex v)
        let f := isingCorrelation (boxGraph R) (fun _ => K) (center R) v
        0 ≤ g-f ∧ g-f ≤ err n := by
  obtain ⟨q,a,hq,ha,ha1,⟨certificate⟩⟩ := latticeSharpnessInput_of_lt_plusCriticalCoupling hK cold
  let err (n : ℕ) := (8*(8*(q : ℝ))^4) * (((n+1 : ℕ) : ℝ)^4*a^(n+1))
  have decay := (tendsto_pow_const_mul_const_pow_of_lt_one 4 ha.le ha1).comp
    (tendsto_add_atTop_nat 1)
  have limit : Tendsto err atTop (𝓝 0) := by
    simpa only [err,Function.comp_apply,mul_zero] using
      decay.const_mul (8*(8*(q : ℝ))^4)
  refine ⟨q,hq,err,limit,?_⟩
  intro n inst size fit v R L i g f
  have posR : 0 < R := Nat.mul_pos (Nat.succ_pos n) hq
  have q_le : q ≤ R := Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
  have certFits : 4*q+4 ≤ L := by dsimp [L]; omega
  have both := native_periodic_center_correlation_sub_free_le_exp size certFits fit posR hK hq ha ha1 certificate v
  refine ⟨both.1,both.2.trans_eq ?_⟩
  have div : R/q = n+1 := Nat.mul_div_cancel _ hq
  rw [div]
  unfold err
  push_cast
  ring

theorem centeredBulkFree_tendsto {K : ℝ} (hK : 0 < K) {r : ℕ} (v : BoxVertex r)
    (R : ℕ → ℕ) (fits : ∀ n, r ≤ R n) (mono : Monotone R) (cofinal : ∀ n, n ≤ R n) :
    Tendsto (fun n => isingCorrelation (boxGraph (R n)) (fun _ => K)
      (center (R n)) (centerVertices (fits n) v)) atTop (𝓝 (nativeBulkTwoPoint K v)) := by
  let g (t : {R : ℕ // r ≤ R}) := isingCorrelation (boxGraph t.val) (fun _ => K)
    (center t.val) (centerVertices t.property v)
  let f (n : ℕ) := g ⟨R n,fits n⟩
  have fmono : Monotone f := fun _ _ h => centered_correlation_mono hK _ (mono h) v
  have bounded : BddAbove (Set.range g) := by
    refine ⟨1,?_⟩
    rintro _ ⟨t,rfl⟩
    unfold g
    rw [isingCorrelation_eq_source _ _ (fun _ => hK.le)]
    exact sourceCorrelation_le_one _ _
      (fun _ => ⟨(native_xi_positive_tanh hK).le,(Real.tanh_lt_one _).le⟩) _ _
  have fbdd : BddAbove (Set.range f) := bounded.mono (by rintro _ ⟨n,rfl⟩; exact ⟨⟨R n,fits n⟩,rfl⟩)
  have same : (⨆ n, f n) = nativeBulkTwoPoint K v := by
    change (⨆ n, f n) = ⨆ t, g t
    apply le_antisymm
    · exact ciSup_le (fun n => le_ciSup bounded ⟨R n,fits n⟩)
    · apply ciSup_le
      intro t
      exact (centered_correlation_mono hK t.property (cofinal t.val) v).trans (le_ciSup fbdd t.val)
  exact same ▸ tendsto_atTop_ciSup fmono fbdd

/-- Periodic two-point function along the cofinal periods above, with
displacement specified in a fixed radius window. -/
def periodicWindowTwoPoint (K : ℝ) {r : ℕ} (v : BoxVertex r) (q : ℕ) (hq : 0 < q) (n : ℕ) : ℝ :=
  let R := (n+r+1)*q
  let L := 8*R
  have major : n+r+1 ≤ R := Nat.le_mul_of_pos_right _ hq
  have fit : r ≤ R := by omega
  have size : 5 ≤ L := by dsimp [L]; omega
  letI : NeZero L := ⟨by omega⟩
  let i := boxEmbedding size (R := R) (by dsimp [L]; omega)
  isingCorrelation (graph L) (fun _ => K) (i.vertex (center R)) (i.vertex (centerVertices fit v))

theorem native_subcritical_periodic_window_tendsto_bulk {K : ℝ} (hK : 0 < K) (cold : K < plusCriticalCoupling) :
    ∃ (q : ℕ) (hq : 0 < q), ∀ (r : ℕ) (v : BoxVertex r),
      Tendsto (periodicWindowTwoPoint K v q hq) atTop (𝓝 (nativeBulkTwoPoint K v)) := by
  obtain ⟨q,hq,err,errLimit,compare⟩ := native_subcritical_periodic_free_uniform hK cold
  refine ⟨q,hq,?_⟩
  intro r v
  let R (n : ℕ) := (n+r+1)*q
  have major (n : ℕ) : n+r+1 ≤ R n := Nat.le_mul_of_pos_right _ hq
  have fit (n : ℕ) : r ≤ R n := by have := major n; omega
  let f (n : ℕ) := isingCorrelation (boxGraph (R n)) (fun _ => K)
    (center (R n)) (centerVertices (fit n) v)
  let g := periodicWindowTwoPoint K v q hq
  have bound (n : ℕ) : 0 ≤ g n-f n ∧ g n-f n ≤ err (n+r) := by
    have size : 5 ≤ 8*R n := by have := major n; omega
    have fits : 2*R n+1 ≤ 8*R n := by have := major n; omega
    let : NeZero (8*R n) := ⟨by omega⟩
    exact compare (n+r) size fits (centerVertices (fit n) v)
  have hfree : Tendsto f atTop (𝓝 (nativeBulkTwoPoint K v)) :=
    centeredBulkFree_tendsto hK v R fit
      (fun _ _ h => Nat.mul_le_mul_right q (by omega)) (fun n => by have := major n; omega)
  have difference : Tendsto (fun n => g n-f n) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (errLimit.comp (tendsto_add_atTop_nat r)) (fun n => (bound n).1) (fun n => (bound n).2)
  simpa only [add_sub_cancel,add_zero] using hfree.add difference

end
end PaperA.Ising.Torus
-/
-- P1 END PaperA.NativeFourDimensionalPeriodicFreeLimit

-- P1 SOURCE PaperA.NativeFourDimensionalSimultaneousNoArm block
/-
module

public import PaperA.IsingTorusFoldedHalf
public import PaperA.IsingCurrentFiniteEnergy
public import PaperA.IsingReflectedExitDecomposition

/-! All eight directional folds of a single sourceless current on the
native torus. An event involving only a bounded number of root and
image bonds gives a coupling-uniform lower bound on the intersection. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.Torus

noncomputable section
open scoped Classical BigOperators ENNReal NNReal Fin.NatCast
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.FK.Torus.IsingGeometry
open PaperA.Ising.Folded PaperA.Ising.FreeLatticeBox PaperA.Ising.Xi PaperA.Relay.Current

variable {M : ℕ} [NeZero (2*M)]

abbrev FoldDirection := Axis × Bool

def directionalNoArmWindow (hL : 5 ≤ 2*M) (o : Vertex (2*M)) (r : ℕ)
    (n : Bond (2*M) → ℕ) (i : FoldDirection) : Finset (Vertex (2*M)) :=
  (supBall o r).filter fun v => ¬ torusFoldedPositiveArm hL i.1 i.2
    (sideCoordinate i.2 (o i.1) r) n v

theorem simultaneousNoArmWindow_subset_inner (hL : 5 ≤ 2*M) {r : ℕ} (size : 2*r < M)
    (hr : 0 < r) (o : Vertex (2*M)) (n : Bond (2*M) → ℕ) :
    simultaneousNoArmRegion (directionalNoArmWindow hL o r n) ⊆ supBall o (r-1) := by
  intro v hv
  have localMem (i : FoldDirection) : v ∈ directionalNoArmWindow hL o r n i :=
    (mem_simultaneousNoArmRegion _ _).mp hv i
  have outer : v ∈ supBall o r := (Finset.mem_filter.mp (localMem (0,true))).1
  apply mem_supBall.mpr
  intro d
  have dist := mem_supBall.mp outer d
  by_contra! h
  have boundary : coordDistance (o d) (v d) = r := by omega
  let a := v d - o d
  have valR : ((r : ℕ) : Fin (2*M)).val = r := (Fin.val_natCast _ _).trans (Nat.mod_eq_of_lt (by omega))
  have face : ∃ s : Bool, v d = sideCoordinate s (o d) r := by
    change min a.val (-a).val = r at boundary
    rcases le_total a.val (-a).val with h | h
    · have value : a = (r : Fin (2*M)) := Fin.ext ((min_eq_left h ▸ boundary).trans valR.symm)
      refine ⟨true,?_⟩
      simp only [sideCoordinate,signedCoordinate,ite_true]
      change v d - o d = (r : Fin (2*M)) at value
      simpa only [add_comm] using sub_eq_iff_eq_add.mp value
    · have value : -a = (r : Fin (2*M)) := Fin.ext ((min_eq_right h ▸ boundary).trans valR.symm)
      refine ⟨false,?_⟩
      simp only [sideCoordinate,signedCoordinate,Bool.false_eq_true,ite_false]
      change -(v d - o d) = (r : Fin (2*M)) at value
      rw [neg_sub] at value
      exact (sub_eq_iff_eq_add.mp value).symm ▸ (by abel)
  obtain ⟨s,hs⟩ := face
  exact (Finset.mem_filter.mp (localMem (d,s))).2
    (torusFoldedPositiveArm_on_face hL d s _ n hs)

private def rootIncidentBonds (hL : 5 ≤ 2*M) (o : Vertex (2*M)) : Finset (Bond (2*M)) :=
  Finset.univ.biUnion fun d : Axis => {bondOfAnchor hL d o,
    bondOfAnchor hL d (Function.update o d (o d-1))}

private theorem mem_rootIncidentBonds (hL : 5 ≤ 2*M) (o : Vertex (2*M)) (e : Bond (2*M))
    (h : (graph (2*M)).src e = o ∨ (graph (2*M)).dst e = o) :
    e ∈ rootIncidentBonds hL o := by
  obtain ⟨⟨d,x⟩,rfl⟩ := (bondAnchorEquiv hL).symm.surjective e
  change (graph (2*M)).src (bondOfAnchor hL d x) = o ∨
    (graph (2*M)).dst (bondOfAnchor hL d x) = o at h
  have ends : o ∈ ({(graph (2*M)).src (bondOfAnchor hL d x),
      (graph (2*M)).dst (bondOfAnchor hL d x)} : Finset (Vertex (2*M))) := by
    simpa [eq_comm] using h
  rw [graph_endpoints_bondOfAnchor,Finset.mem_insert,Finset.mem_singleton] at ends
  apply Finset.mem_biUnion.mpr
  refine ⟨d,Finset.mem_univ _,?_⟩
  change bondOfAnchor hL d x ∈ ({bondOfAnchor hL d o,
    bondOfAnchor hL d (Function.update o d (o d-1))} : Finset (Bond (2*M)))
  rcases ends with rfl | rfl
  · exact Finset.mem_insert_self _ _
  · have eq : Function.update (Function.update x d (x d+1)) d
            ((Function.update x d (x d+1)) d - 1) = x := by
      funext j
      by_cases hj : j = d
      · subst j; simp
      · simp [hj]
    rw [eq]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

private theorem rootIncidentBonds_card_le (hL : 5 ≤ 2*M) (o : Vertex (2*M)) :
    (rootIncidentBonds hL o).card ≤ 8 := by
  unfold rootIncidentBonds
  calc
    _ ≤ ∑ d : Axis, ({bondOfAnchor hL d o,
        bondOfAnchor hL d (Function.update o d (o d-1))} : Finset (Bond (2*M))).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : Axis, 2 := Finset.sum_le_sum (fun _ _ => by
      simpa only [Finset.card_singleton] using Finset.card_insert_le _ {_})
    _ = 8 := by simp [Axis]

private def frozenFoldRootBonds (hL : 5 ≤ 2*M) (o : Vertex (2*M)) (r : ℕ) : Finset (Bond (2*M)) :=
  rootIncidentBonds hL o ∪ Finset.univ.biUnion fun i : FoldDirection =>
    rootIncidentBonds hL (axisReflection i.1 (sideCoordinate i.2 (o i.1) r) o)

private theorem frozenFoldRootBonds_card_le (hL : 5 ≤ 2*M) (o : Vertex (2*M)) (r : ℕ) :
    (frozenFoldRootBonds hL o r).card ≤ 72 := by
  let B (i : FoldDirection) := rootIncidentBonds hL (axisReflection i.1 (sideCoordinate i.2 (o i.1) r) o)
  unfold frozenFoldRootBonds
  calc
    _ ≤ (rootIncidentBonds hL o).card + (Finset.univ.biUnion B).card := Finset.card_union_le _ _
    _ ≤ 8 + ∑ i : FoldDirection, (B i).card := add_le_add (rootIncidentBonds_card_le _ _) Finset.card_biUnion_le
    _ ≤ 8 + ∑ _ : FoldDirection, 8 := Nat.add_le_add_left
      (Finset.sum_le_sum fun _ _ => rootIncidentBonds_card_le _ _) 8
    _ = 72 := by simp [FoldDirection,Axis]

private theorem root_not_mem_planes {r : ℕ} (size : 2*r < M)
    (hr : 0 < r) (o : Vertex (2*M)) (i : FoldDirection) :
    o ∉ foldedAxisPlanes i.1 i.2 (sideCoordinate i.2 (o i.1) r) := by
  let p := sideCoordinate i.2 (o i.1) r
  have rsmall : r < 2*M := by omega
  have valR : ((r : ℕ) : Fin (2*M)).val = r := (Fin.val_natCast _ _).trans (Nat.mod_eq_of_lt rsmall)
  have noFace : o i.1 ≠ p := by
    intro eq
    have h : signedCoordinate i.2 (r : Fin (2*M)) = 0 := by
      change o i.1 = o i.1 + signedCoordinate i.2 (r : Fin (2*M)) at eq
      exact add_left_cancel ((add_zero (o i.1)).trans eq).symm
    have zero := signedCoordinate_injective i.2 (show signedCoordinate i.2 (r : Fin (2*M)) =
      signedCoordinate i.2 0 by simpa [signedCoordinate] using h)
    have v := congrArg Fin.val zero
    rw [valR,Fin.val_zero] at v
    omega
  have outer : o ∈ supBall o r := mem_supBall.mpr (by intro d; simp)
  have left := (foldedStrictLeft_or_on_face size i.1 i.2 o o outer).resolve_right noFace
  intro plane
  have hp := (Finset.mem_filter.mp plane).2
  unfold foldedStrictLeft at left
  omega

private theorem simultaneousNoArmWindow_of_zero (hL : 5 ≤ 2*M) {r : ℕ} (size : 2*r < M)
    (hr : 0 < r) (o : Vertex (2*M)) (n : Bond (2*M) → ℕ)
    (zero : ∀ e ∈ frozenFoldRootBonds hL o r, n e = 0) :
    o ∈ simultaneousNoArmRegion (directionalNoArmWindow hL o r n) := by
  apply (mem_simultaneousNoArmRegion _ _).mpr
  intro i
  let p := sideCoordinate i.2 (o i.1) r
  let P := foldedLeftBonds i.1 i.2 p
  let m := reflectionRelabel hL i.1 p
  let A := commonPositive (reflectedPairTotals P m.edge n) Finset.univ Finset.univ
  let G := restrictedGraph (graph (2*M)) P
  refine Finset.mem_filter.mpr ⟨mem_supBall.mpr (by intro d; simp),?_⟩
  rintro ⟨v,hv,path⟩
  have closed (e : P) (he : G.src e = o ∨ G.dst e = o) : e ∉ A := by
    have h := mem_rootIncidentBonds hL o e.val he
    have image : (graph (2*M)).src (m.edge e.val) = m.vertex o ∨
        (graph (2*M)).dst (m.edge e.val) = m.vertex o := by
      rcases m.ends e.val with ⟨hs,ht⟩ | ⟨hs,ht⟩ <;> rw [hs,ht] <;> rcases he with h | h
      · exact Or.inl (congrArg m.vertex h)
      · exact Or.inr (congrArg m.vertex h)
      · exact Or.inr (congrArg m.vertex h)
      · exact Or.inl (congrArg m.vertex h)
    have hImage := mem_rootIncidentBonds hL (m.vertex o) (m.edge e.val) image
    have h₁ := zero e.val (Finset.mem_union_left _ h)
    have h₂ : n (m.edge e.val) = 0 := zero _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hImage⟩))
    simp [A,commonPositive,reflectedPairTotals,h₁,h₂]
  have trapped {w : Vertex (2*M)} (h : Reach G A o w) : w = o := by
    induction h with
    | refl => rfl
    | tail _ step eq =>
      obtain ⟨e,he,ends⟩ := step
      exact (closed e (ends.elim (fun h => Or.inl (h.1.trans eq)) (fun h => Or.inr (h.2.trans eq))) he).elim
  exact root_not_mem_planes size hr o i (trapped path ▸ hv)

/-- The retained root mass of the eight folds, with a constant uniform
up to any fixed upper bound on the coupling. -/
theorem native_torus_simultaneousNoArm_root_probability_lower (hL : 5 ≤ 2*M)
    {r : ℕ} (size : 2*r < M) (hr : 0 < r) (K : ℝ≥0) (o : Vertex (2*M)) :
    Real.exp (-72*(K : ℝ)) ≤
      (currentCountEventMass (graph (2*M)) Finset.univ (fun _ => K) 0 (fun n =>
        o ∈ simultaneousNoArmRegion (directionalNoArmWindow hL o r n))).toReal /
        (currentPartition (graph (2*M)) Finset.univ (fun _ => K) 0).toReal := by
  let D := frozenFoldRootBonds hL o r
  have total : (∑ _e ∈ D, (K : ℝ)) ≤ 72*(K : ℝ) := by
    simp only [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast frozenFoldRootBonds_card_le hL o r) K.property
  exact (Real.exp_le_exp.mpr (by linarith only [total])).trans
    (sourcelessCountEvent_lower_of_zero_on (graph (2*M)) (fun _ => K) D _
      (fun n => simultaneousNoArmWindow_of_zero hL size hr o n))

/-- Expected sum of the eight clipped exit weights in the full
sourceless partition. The weights include the linear prefactor `K`. -/
def directionalNoArmExitMass (hL : 5 ≤ 2*M) (K : ℝ≥0) (o : Vertex (2*M)) (r : ℕ) : ℝ≥0∞ :=
  ∑' n : CurrentOn (graph (2*M)) Finset.univ 0,
    currentWeight (fun _ => K) n.val * ENNReal.ofReal
      (∑ i : FoldDirection, ∑ j : Bond (2*M) × Vertex (2*M) × Vertex (2*M),
        directionalClippedExitWeight (graph (2*M)) (K : ℝ) (supBall o (r-1))
          (directionalNoArmWindow hL o r n.val i) o j)

/-- The native finite-volume directional exit lower bound under the
absence of a small cut in the root window. -/
theorem native_torus_simultaneousNoArm_exit_lower (hL : 5 ≤ 2*M) {r : ℕ} (size : 2*r < M)
    (hr : 0 < r) (K : ℝ≥0) (o : Vertex (2*M)) {θ : ℝ} (hθ : 0 ≤ θ)
    (noCut : ∀ S : Finset (Vertex (2*M)), o ∈ S → S ⊆ supBall o (r-1) →
      θ ≤ linearExitCoefficient (graph (2*M)) (K : ℝ) S o) :
    ENNReal.ofReal (θ * Real.exp (-72*(K : ℝ))) *
        currentPartition (graph (2*M)) Finset.univ (fun _ => K) 0 ≤
      directionalNoArmExitMass hL K o r := by
  let G := graph (2*M)
  let H := supBall o (r-1)
  let T (n : CurrentOn G Finset.univ 0) := directionalNoArmWindow hL o r n.val
  let A (n : Bond (2*M) → ℕ) := o ∈ simultaneousNoArmRegion (directionalNoArmWindow hL o r n)
  let W := currentCountEventMass G Finset.univ (fun _ => K) 0 A
  let Z := currentPartition G Finset.univ (fun _ => K) 0
  have rootMass := native_torus_simultaneousNoArm_root_probability_lower hL size hr K o
  have Zfinite : Z ≠ ⊤ := currentPartition_ne_top G Finset.univ (fun _ => K) 0
  have Zpos : 0 < Z.toReal := ENNReal.toReal_pos (currentPartition_zero_ne_zero G Finset.univ (fun _ => K)) Zfinite
  have Wfinite : W ≠ ⊤ := by
    apply ne_top_of_le_ne_top Zfinite
    apply tsum_le_tsum
    intro n
    by_cases h : A n.val <;> simp [h]
  have mass := (le_div_iff₀ Zpos).mp rootMass
  have mass' := ENNReal.ofReal_le_ofReal mass
  change ENNReal.ofReal (Real.exp (-72*(K : ℝ))*Z.toReal) ≤ ENNReal.ofReal W.toReal at mass'
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le,ENNReal.ofReal_toReal Zfinite,ENNReal.ofReal_toReal Wfinite] at mass'
  have geom (n : CurrentOn G Finset.univ 0) : simultaneousNoArmRegion (T n) ⊆ H :=
    simultaneousNoArmWindow_subset_inner hL size hr o n.val
  have disjoint (n : CurrentOn G Finset.univ 0) :
      Disjoint (simultaneousNoArmRegion (T n)) (Finset.univ \ H) :=
    Finset.disjoint_left.mpr fun _ hi ho => (Finset.mem_sdiff.mp ho).2 (geom n hi)
  have threshold (S : Finset (Vertex (2*M))) (root : o ∈ S) (hs : Disjoint S (Finset.univ \ H)) :
      θ ≤ linearExitCoefficient G (K : ℝ) S o := by
    apply noCut S root
    intro v hv
    by_contra absent
    exact Finset.disjoint_left.mp hs hv (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,absent⟩)
  have exit := simultaneousNoArm_exit_lower_mass G K.property H (Finset.univ \ H) o T
    (fun n => currentWeight (fun _ => K) n.val) geom disjoint threshold
  rw [ENNReal.ofReal_mul hθ,mul_assoc]
  have compare : ENNReal.ofReal θ * (ENNReal.ofReal (Real.exp (-72*(K : ℝ))) * Z) ≤
      ENNReal.ofReal θ * W := by gcongr
  have rootMass_eq : W = ∑' n : CurrentOn G Finset.univ 0,
      @ite ℝ≥0∞ (o ∈ simultaneousNoArmRegion (T n))
        (@Finset.decidableMem (Vertex (2*M)) (fun a b => Classical.propDecidable (a=b)) o
          (simultaneousNoArmRegion (T n))) (currentWeight (fun _ => K) n.val) 0 := by
    unfold W currentCountEventMass
    apply tsum_congr
    intro n
    by_cases h : A n.val <;> simp [h,A,T] at *
  exact compare.trans (rootMass_eq ▸ exit)

end
end PaperA.Ising.Torus
-/
-- P1 END PaperA.NativeFourDimensionalSimultaneousNoArm

-- P1 SOURCE PaperA.NativeFourDimensionalSusceptibility block
/-
module

public import PaperA.IsingSubcriticalTorusSusceptibility
public import PaperA.IsingSusceptibilityIntegration

/-! The finite-torus inverse-susceptibility differential inequality
implies the near-critical logarithmic susceptibility bound in every
free lattice cube. The bubble estimate, period limit, and inversion
are proved on the native models. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.GaussianReflection

noncomputable section
open scoped BigOperators Classical Topology
open Filter PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising.Torus
open PaperA.Ising.FreeLatticeBox PaperA.Ising.Xi

private theorem finite_isingCorrelation_differentiable {V E : Type*} [Fintype V] [Fintype E]
    (G : Graph V E) (u v : V) :
    Differentiable ℝ (fun K : ℝ => isingCorrelation G (fun _ => K) u v) := by
  intro K
  let score (s : Bits V) : ℝ := ∑ e, spinSign (s (G.src e)+s (G.dst e))
  have weights (s : Bits V) :
      HasDerivAt (fun t => isingWeight G (fun _ => t) s) (Real.exp (K*score s)*score s) K := by
    have eq (t : ℝ) : isingWeight G (fun _ => t) s = Real.exp (t*score s) := by
      unfold isingWeight score
      rw [Finset.mul_sum]
    simp_rw [eq]
    simpa only [id_eq,one_mul] using ((hasDerivAt_id K).mul_const (score s)).exp
  unfold isingCorrelation
  apply DifferentiableAt.div
  · exact (HasDerivAt.fun_sum (u := Finset.univ) (fun s _ =>
      (weights s).const_mul (spinSign (s u+s v)))).differentiableAt
  · exact (HasDerivAt.fun_sum (u := Finset.univ) (fun s _ => weights s)).differentiableAt
  · exact (Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨0,Finset.mem_univ _⟩).ne'

theorem differentiable_torusSusceptibility (L : ℕ) [NeZero L] :
    Differentiable ℝ (torusSusceptibility L) := by
  intro K
  unfold torusSusceptibility torusSpatialCorrelation
  exact (HasDerivAt.fun_sum (u := Finset.univ) (fun z _ =>
    (finite_isingCorrelation_differentiable (graph L) 0 z K).hasDerivAt)).differentiableAt

/-- Zero-field susceptibility of the actual free cube at its center. -/
def freeCubeSusceptibility (K : ℝ) (r : ℕ) : ℝ :=
  ∑ z : BoxVertex r, isingCorrelation (boxGraph r) (fun _ => K) (center r) z

private theorem one_le_freeCubeSusceptibility {K : ℝ} (hK : 0 < K) (r : ℕ) :
    1 ≤ freeCubeSusceptibility K r := by
  unfold freeCubeSusceptibility
  simp_rw [isingCorrelation_eq_source (boxGraph r) _ (fun _ => hK.le)]
  have nonneg : 0 ≤ Real.tanh K := (native_xi_positive_tanh hK).le
  have self := sourceCorrelation_self (boxGraph r) (fun _ => Real.tanh K) (fun _ => nonneg) (center r)
  rw [← self]
  exact Finset.single_le_sum (f := fun z => sourceCorrelation (boxGraph r) (fun _ => Real.tanh K) (center r) z)
    (fun z _ => sourceCorrelation_nonneg _ _ (fun _ => nonneg) _ _) (Finset.mem_univ _)

theorem freeCubeSusceptibility_le_torus {L : ℕ} [NeZero L] (hL : 5 ≤ L)
    {K : ℝ} (hK : 0 < K) (r : ℕ) (fits : 2*r+1 ≤ L) :
    freeCubeSusceptibility K r ≤ torusSusceptibility L K := by
  let i := boxEmbedding hL fits
  let j := i.vertex.trans (translateVertex (-i.vertex (center r))).toEmbedding
  have each (z : BoxVertex r) :
      isingCorrelation (boxGraph r) (fun _ => K) (center r) z ≤ torusSpatialCorrelation K (j z) := by
    have h : isingCorrelation (boxGraph r) (fun _ => K) (center r) z ≤
        isingCorrelation (graph L) (fun _ => K) (i.vertex (center r)) (i.vertex z) := by
      rw [isingCorrelation_eq_source _ _ (fun _ => hK.le),isingCorrelation_eq_source _ _ (fun _ => hK.le)]
      exact sourceCorrelation_le_embedding i (fun _ => Real.tanh K)
        (fun _ => ⟨(native_xi_positive_tanh hK).le,(Real.tanh_lt_one _).le⟩) _ _
    have shift := isingCorrelation_translation hL hK.le (-i.vertex (center r)) (i.vertex (center r)) (i.vertex z)
    rw [add_neg_cancel] at shift
    exact h.trans_eq shift.symm
  unfold freeCubeSusceptibility torusSusceptibility
  calc
    _ ≤ ∑ z, torusSpatialCorrelation K (j z) := Finset.sum_le_sum (fun z _ => each z)
    _ = ∑ z ∈ Finset.univ.map j, torusSpatialCorrelation K z := (Finset.sum_map ..).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun z _ _ => torusSpatialCorrelation_nonneg hK.le z)

/-- A finite-periodic formulation of the inverse-susceptibility
inequality of Aizenman–Graham. A common positive rate is required
throughout the upper subcritical interval. -/
def NativeInverseSusceptibilityLower : Prop :=
  ∃ c > (0 : ℝ), ∀ K₁ ∈ Set.Ioo (plusCriticalCoupling/2) plusCriticalCoupling,
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero (2*N)], ∀ _ : 5 ≤ 2*N,
      ∀ K ∈ Set.Icc (plusCriticalCoupling/2) K₁,
        c ≤ (1+torusBubble (2*N) K)*(-deriv (fun t => (torusSusceptibility (2*N) t)⁻¹) K)


/-- The finite-period integration applies once the period is long
enough for the upper end of the coupling interval. -/
theorem native_eventually_torus_susceptibility_estimates (input : NativeInverseSusceptibilityLower) :
    ∃ D ≥ (1 : ℝ), ∀ K ∈ Set.Ioo (plusCriticalCoupling/2) plusCriticalCoupling,
      ∀ K₁ ∈ Set.Ico K plusCriticalCoupling,
        ∀ᶠ N : ℕ in atTop, ∀ [NeZero (2*N)], ∀ _ : 5 ≤ 2*N,
          torusBubble (2*N) K ≤
            81+80*plusCriticalCoupling⁻¹^2*Real.log (torusSusceptibility (2*N) K) ∧
          K₁-K ≤ D*susceptibilityPrimitive (torusSusceptibility (2*N) K)⁻¹ := by
  obtain ⟨c,cPos,derivative⟩ := input
  let A := plusCriticalCoupling⁻¹
  let H := 82+80*A^2
  let D := max 1 (H/c)
  have Hpos : 0 < H := by unfold H; positivity
  refine ⟨D,le_max_left _ _,?_⟩
  intro K hK K₁ hK₁
  have order := hK₁.1
  have cold := hK₁.2
  have criticalPos : 0 < plusCriticalCoupling := by linarith only [hK.1,hK.2]
  have Kpos : 0 < K := by linarith only [criticalPos,hK.1]
  have K₁pos := Kpos.trans_le order
  obtain ⟨B,hB,period⟩ := torusSusceptibility_bounded_below_subcritical K₁pos cold
  have period2 : ∀ᶠ N : ℕ in atTop, ∀ [NeZero (2*N)], ∀ _ : 5 ≤ 2*N,
      ∀ t ∈ Set.Icc 0 K₁, torusSusceptibility (2*N) t ≤ B := by
    have tend : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
      tendsto_atTop_mono (fun n => show n ≤ 2*n by omega) tendsto_id
    exact tend.eventually period
  have big : ∀ᶠ N : ℕ in atTop, B ≤ (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop B

  filter_upwards [period2,derivative K₁ ⟨hK.1.trans_le order,cold⟩,big] with N sus inv bigN
  intro _ hL
  have bub (t : ℝ) (ht : t ∈ Set.Icc K K₁) :
      torusBubble (2*N) t ≤ 81+80*A^2*Real.log (torusSusceptibility (2*N) t) := by
    have tPos := Kpos.trans_le ht.1
    have envelope : (16*t)⁻¹ ≤ A :=
      (inv_le_inv₀ (by positivity) criticalPos).mpr
        (by linarith only [hK.1,ht.1,criticalPos])
    exact torusBubble_le_log_susceptibility hL tPos envelope
      ((sus hL t ⟨tPos.le,ht.2⟩).trans bigN)
  refine ⟨bub K ⟨le_rfl,order⟩,?_⟩
  let ψ := torusSusceptibility (2*N)
  have one (t : ℝ) (ht : t ∈ Set.Icc K K₁) : 1 ≤ ψ t :=
    one_le_torusSusceptibility (Kpos.le.trans ht.1)
  have rate : c/H*(K₁-K) ≤ susceptibilityPrimitive (ψ K)⁻¹ := by
    apply inverse_susceptibility_gap_le_primitive ψ order (div_pos cPos Hpos) one
      (fun t _ => differentiable_torusSusceptibility _ t)
    intro t ht
    have logNonneg := Real.log_nonneg (one t ht)
    have b := bub t ht
    have b0 : 0 ≤ torusBubble (2*N) t := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have ratio := inv hL t ⟨hK.1.le.trans ht.1,ht.2⟩
    have deriv0 : 0 ≤ -deriv (fun s => (ψ s)⁻¹) t :=
      (pos_of_mul_pos_right (cPos.trans_le ratio) (by linarith only [b0])).le
    have bubble : 1+torusBubble (2*N) t ≤ H*(1+Real.log (ψ t)) := by
      dsimp only [H]
      nlinarith only [b,sq_nonneg A,logNonneg,
        mul_nonneg (show (0 : ℝ) ≤ 82 by norm_num) logNonneg]
    apply (div_le_iff₀ Hpos).mpr
    exact ratio.trans ((mul_le_mul_of_nonneg_right bubble deriv0).trans_eq (by ring))
  have p := susceptibilityPrimitive_nonneg (inv_nonneg.mpr (zero_le_one.trans (one K ⟨le_rfl,order⟩)))
    ((inv_le_one₀ (zero_lt_one.trans_le (one K ⟨le_rfl,order⟩))).mpr (one K ⟨le_rfl,order⟩))
  have scaled := mul_le_mul_of_nonneg_left rate (div_pos Hpos cPos).le
  have fieldEq : H/c*(c/H*(K₁-K)) = K₁-K := by field_simp [Hpos.ne',cPos.ne']
  rw [fieldEq] at scaled
  exact scaled.trans (mul_le_mul_of_nonneg_right (le_max_right 1 (H/c)) p)

/-- The four-dimensional free susceptibility is at most the inverse
temperature deficit with one logarithm. -/
theorem native_freeCubeSusceptibility_le_log_over_deficit
    (input : NativeInverseSusceptibilityLower) :
    ∃ C > (0 : ℝ), ∀ K ∈ Set.Ioo (plusCriticalCoupling/2) plusCriticalCoupling, ∀ r : ℕ,
      freeCubeSusceptibility K r ≤
        C*(1+|Real.log (plusCriticalCoupling-K)|)/(plusCriticalCoupling-K) := by
  obtain ⟨D,DOne,period⟩ := native_eventually_torus_susceptibility_estimates input
  have Dpos : 0 < D := zero_lt_one.trans_le DOne
  refine ⟨2*D*(1+Real.log (2*D)),by
    have log0 := Real.log_nonneg (show (1 : ℝ) ≤ 2*D by linarith only [DOne])
    positivity,?_⟩
  intro K hK r
  let χ := freeCubeSusceptibility K r
  have criticalPos : 0 < plusCriticalCoupling := by linarith only [hK.1,hK.2]
  have Kpos : 0 < K := by linarith only [criticalPos,hK.1]
  have chiOne : 1 ≤ χ := one_le_freeCubeSusceptibility Kpos r
  have chiPos : 0 < χ := zero_lt_one.trans_le chiOne
  have fNonneg : 0 ≤ susceptibilityPrimitive χ⁻¹ :=
    susceptibilityPrimitive_nonneg (inv_nonneg.mpr chiPos.le) ((inv_le_one₀ chiPos).mpr chiOne)
  have integrate (K₁ : ℝ) (order : K ≤ K₁) (cold : K₁ < plusCriticalCoupling) :
      K₁-K ≤ D*susceptibilityPrimitive χ⁻¹ := by
    obtain ⟨N,bounds,large⟩ := ((period K hK K₁ ⟨order,cold⟩).and (eventually_ge_atTop (2*r+5))).exists
    letI : NeZero (2*N) := ⟨by omega⟩
    have hL : 5 ≤ 2*N := by omega
    let ψ := torusSusceptibility (2*N)
    have finiteCompare : χ ≤ ψ K := freeCubeSusceptibility_le_torus hL Kpos r (by omega)
    have torusPos : 0 < ψ K := chiPos.trans_le finiteCompare
    have invCompare := inv_anti₀ chiPos finiteCompare
    have primCompare := susceptibilityPrimitive_monoOn
      (show (ψ K)⁻¹ ∈ Set.Ioc (0 : ℝ) 1 from ⟨inv_pos.mpr torusPos,(inv_le_one₀ torusPos).mpr
        (chiOne.trans finiteCompare)⟩)
      (show χ⁻¹ ∈ Set.Ioc (0 : ℝ) 1 from ⟨inv_pos.mpr chiPos,(inv_le_one₀ chiPos).mpr chiOne⟩)
      invCompare
    exact (bounds hL).2.trans (mul_le_mul_of_nonneg_left primCompare Dpos.le)
  have bound : plusCriticalCoupling-K ≤ D*susceptibilityPrimitive χ⁻¹ := by
    by_contra! h
    let K₁ := (plusCriticalCoupling+K+D*susceptibilityPrimitive χ⁻¹)/2
    have nonneg := mul_nonneg Dpos.le fNonneg
    have h₁ : K ≤ K₁ := by dsimp [K₁]; linarith only [h,nonneg]
    have h₂ : K₁ < plusCriticalCoupling := by dsimp [K₁]; linarith only [h]
    have wide := integrate K₁ h₁ h₂
    dsimp [K₁] at wide
    linarith only [wide,h]
  exact susceptibility_le_log_over_deficit chiOne (sub_pos.mpr hK.2) DOne bound


private theorem log_susceptibility_le_log_deficit {χ δ Q : ℝ}
    (chiOne : 1 ≤ χ) (δpos : 0 < δ) (QOne : 1 ≤ Q)
    (bound : χ ≤ Q*(1+|Real.log (δ/2)|)/(δ/2)) :
    Real.log χ ≤ (2+Real.log Q+2*Real.log 2)*(1+|Real.log δ|) := by
  have QPos := zero_lt_one.trans_le QOne
  have halfPos : 0 < δ/2 := by positivity
  have pos : 0 < 1+|Real.log (δ/2)| := by positivity
  have h := Real.log_le_log (zero_lt_one.trans_le chiOne) bound
  rw [Real.log_div (mul_pos QPos pos).ne' halfPos.ne',Real.log_mul QPos.ne' pos.ne'] at h
  have exactLog := Real.log_div δpos.ne' (by norm_num : (2 : ℝ) ≠ 0)
  have twoNonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have split : |Real.log (δ/2)| ≤ |Real.log δ|+Real.log 2 := by
    rw [exactLog]
    exact (abs_sub _ _).trans_eq (congrArg (fun z => |Real.log δ|+z) (abs_of_nonneg twoNonneg))
  have x := Real.log_le_sub_one_of_pos pos
  have lQ := Real.log_nonneg QOne
  have easier : Real.log χ ≤ Real.log Q+2*Real.log 2+2*|Real.log δ| := by
    linarith only [h,x,split,neg_le_abs (Real.log (δ/2))]
  nlinarith only [easier,mul_nonneg lQ (abs_nonneg (Real.log δ)),
    mul_nonneg twoNonneg (abs_nonneg (Real.log δ))]


/-- The subcritical bubble diagram on all sufficiently large even
periods is bounded by one logarithm of the coupling deficit. -/
theorem native_eventually_torusBubble_le_log_deficit (input : NativeInverseSusceptibilityLower) :
    ∃ B > (0 : ℝ), ∀ K ∈ Set.Ioo (plusCriticalCoupling/2) plusCriticalCoupling,
      ∀ᶠ N : ℕ in atTop, ∀ [NeZero (2*N)], ∀ _ : 5 ≤ 2*N,
        1+torusBubble (2*N) K ≤ B*(1+|Real.log (plusCriticalCoupling-K)|) := by
  obtain ⟨D,DOne,period⟩ := native_eventually_torus_susceptibility_estimates input
  let Q := 2*D*(1+Real.log (2*D))
  let q := 2+Real.log Q+2*Real.log 2
  let A := plusCriticalCoupling⁻¹
  have QOne : 1 ≤ Q := by
    have d2 : 1 ≤ 2*D := by linarith only [DOne]
    have lg := Real.log_nonneg d2
    exact (by norm_num : (1 : ℝ) = 1*1).trans_le
      (mul_le_mul d2 (by linarith only [lg]) zero_le_one (by linarith only [d2]))
  have qPos : 0 < q := by
    dsimp only [q]
    linarith only [Real.log_nonneg QOne,Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)]
  refine ⟨82+80*A^2*q,by positivity,?_⟩
  intro K hK
  let K₁ := (K+plusCriticalCoupling)/2
  have hK₁ : K₁ ∈ Set.Ico K plusCriticalCoupling := by
    dsimp only [K₁]
    exact ⟨by linarith only [hK.2],by linarith only [hK.2]⟩
  filter_upwards [period K hK K₁ hK₁] with N estimate
  intro _ hL
  let χ := torusSusceptibility (2*N) K
  let δ := plusCriticalCoupling-K
  have Kpos : 0 < K := by linarith only [hK.1,hK.2]
  have δpos : 0 < δ := sub_pos.mpr hK.2
  have chiOne : 1 ≤ χ := one_le_torusSusceptibility Kpos.le
  obtain ⟨bubble,gap⟩ := estimate hL
  have δhalf : K₁-K = δ/2 := by dsimp only [K₁,δ]; ring
  rw [δhalf] at gap
  have χbound := susceptibility_le_log_over_deficit chiOne (show 0 < δ/2 by positivity) DOne gap
  have logBound : Real.log χ ≤ q*(1+|Real.log δ|) :=
    log_susceptibility_le_log_deficit chiOne δpos QOne χbound
  have scaled := mul_le_mul_of_nonneg_left logBound (show 0 ≤ 80*A^2 by positivity)
  have increase : 82 ≤ 82*(1+|Real.log δ|) := by linarith only [abs_nonneg (Real.log δ)]
  change torusBubble (2*N) K ≤ 81+80*A^2*Real.log χ at bubble
  change _ ≤ (82+80*A^2*q)*(1+|Real.log δ|)
  nlinarith only [scaled,increase,bubble]

end
end PaperA.Ising.GaussianReflection

-/
-- P1 END PaperA.NativeFourDimensionalSusceptibility

-- P1 SOURCE PaperA.NativeMagneticBernoulliDilution block
/-
module

public import PaperA.FiniteBernoulliFields

/-! Bernoulli dilution of the linear contribution and the signed
quadratic correction in the magnetic response estimate. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.StaticWinding

noncomputable section
open scoped Classical BigOperators
open PaperA.FK

variable {E I : Type*} [Fintype E] [Fintype I]

private theorem bernoulli_average_supported_sum (p : ℝ) (S : I → Finset E) (c : I → ℝ) :
    (∑ A : Finset E, bernoulliMass p A * ∑ i, (if S i ⊆ A then c i else 0)) =
      ∑ i, p^(S i).card * c i := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have localWeight (A : Finset E) :
      bernoulliMass p A * (if S i ⊆ A then c i else 0) = coveringWeight p (S i) A * c i := by
    by_cases included : S i ⊆ A <;> simp [coveringWeight,included]
  simp_rw [localWeight]
  rw [← Finset.sum_mul,sum_coveringWeight]

/-- In the averaged response the off-diagonal terms carry probability
`p^2`. The same upper bound applies to each nonpositive diagonal term. -/
theorem bernoulli_magnetic_dilution_bound (p response : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (linear : E → ℝ) (quadratic : E → E → ℝ) (diagonal : ∀ e, quadratic e e ≤ 0)
    (sample : ∀ A : Finset E,
      (∑ e, if e ∈ A then linear e else 0) -
        (∑ ef : E × E, if ef.1 ∈ A ∧ ef.2 ∈ A then quadratic ef.1 ef.2 else 0) ≤ response) :
    p*(∑ e, linear e) - p^2*(∑ ef : E × E, quadratic ef.1 ef.2) ≤ response := by
  let R (A : Finset E) := ∑ e, if e ∈ A then linear e else 0
  let Q (A : Finset E) := ∑ ef : E × E, if ef.1 ∈ A ∧ ef.2 ∈ A then quadratic ef.1 ef.2 else 0
  have linearAvg : (∑ A : Finset E, bernoulliMass p A * R A) = p*(∑ e, linear e) := by
    simpa [R,Finset.mul_sum] using bernoulli_average_supported_sum p (fun e : E => {e}) linear
  have quadraticAvg : (∑ A : Finset E, bernoulliMass p A * Q A) =
      ∑ ef : E × E, p^({ef.1,ef.2} : Finset E).card * quadratic ef.1 ef.2 := by
    simpa [Q,Finset.insert_subset_iff] using
      bernoulli_average_supported_sum p (fun ef : E × E => {ef.1,ef.2}) (fun ef => quadratic ef.1 ef.2)
  have errorBound : (∑ A : Finset E, bernoulliMass p A * Q A) ≤
      p^2*(∑ ef : E × E, quadratic ef.1 ef.2) := by
    rw [quadraticAvg,Finset.mul_sum]
    apply Finset.sum_le_sum
    rintro ⟨e,f⟩ _
    by_cases same : e = f
    · subst f
      simp only [Finset.insert_eq_of_mem (Finset.mem_singleton_self e),Finset.card_singleton,pow_one]
      have square : p^2 ≤ p := by nlinarith only [mul_nonneg hp.1 (sub_nonneg.mpr hp.2)]
      exact mul_le_mul_of_nonpos_right square (diagonal e)
    · rw [Finset.card_pair same]
  have averaged : (∑ A : Finset E, bernoulliMass p A * (R A-Q A)) ≤
      ∑ A : Finset E, bernoulliMass p A * response := by
    apply Finset.sum_le_sum
    intro A _
    exact mul_le_mul_of_nonneg_left (sample A) (bernoulliMass_nonneg hp.1 hp.2 A)
  simp only [mul_sub,Finset.sum_sub_distrib] at averaged
  rw [← Finset.sum_mul,bernoulliMass_sum,one_mul,linearAvg] at averaged
  linarith only [averaged,errorBound]

theorem bernoulli_magnetic_dilution_optimize {C₁ C₂ response : ℝ} (nonneg : 0 ≤ C₁)
    (positive : 0 < C₂) (upper : C₁ ≤ 2*C₂)
    (estimate : ∀ p ∈ Set.Icc (0 : ℝ) 1, p*C₁-p^2*C₂ ≤ response) :
    C₁^2/(4*C₂) ≤ response := by
  have pPos : 0 < 2*C₂ := by positivity
  have valid : C₁/(2*C₂) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg nonneg pPos.le,(div_le_iff₀ pPos).mpr (by simpa only [one_mul] using upper)⟩
  refine le_trans (le_of_eq ?_) (estimate _ valid)
  field_simp [positive.ne']
  ring

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.NativeMagneticBernoulliDilution

-- P1 SOURCE PaperA.NativeMagneticDilutionLocal block
/-
module

public import PaperA.NativeMagneticBondResponse
public import PaperA.NativeMagneticGhostClusterResponse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PaperA.NativeMagneticMixedResponseBound
public import PaperA.NativeMagneticResponseConcavity
public import PaperA.NativeMagneticBernoulliDilution

section NativeMagneticBondThinning

/-! The two coupling derivatives used when thinning a subset of bonds.
Integration by parts gives a single integral weighted by the
interpolation parameter. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.StaticWinding

noncomputable section
open scoped Classical BigOperators NNReal Interval
open PaperA.FK PaperA.Ising MeasureTheory

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Variation of the site mean over an affine coupling path, with its
linear term evaluated at the full-strength endpoint. -/
theorem fieldIsingBondThinning_eq_linear_sub_integral (G : Graph V E)
    (J D : E → ℝ) (b : V → ℝ) (u : V) :
    let K := isingAffineCouplings J D
    let C (s : ℝ) (e : E) := fieldIsingCovariance G (K s) b (siteSpin u) (bondSpin G e)
    let T (s : ℝ) (e f : E) := fieldIsingMixedBondResponse G (K s) b u e f
    fieldIsingAverage G (K 1) b (siteSpin u) - fieldIsingAverage G (K 0) b (siteSpin u) =
      (∑ e, D e * C 1 e) -
        ∫ s in (0 : ℝ)..1, s * (∑ e, D e * ∑ f, D f * T s e f) := by
  intro K C T
  let m (s : ℝ) := fieldIsingAverage G (K s) b (siteSpin u)
  let P (s : ℝ) := ∑ e, D e * C s e
  let Q (s : ℝ) := ∑ e, D e * ∑ f, D f * T s e f
  have dMean (F : Bits V → ℝ) (s : ℝ) :
      HasDerivAt (fun r => fieldIsingAverage G (K r) b F)
        (∑ e, D e * fieldIsingCovariance G (K s) b F (bondSpin G e)) s := by
    simpa only [K,mul_zero,add_zero,zero_mul,Finset.sum_const_zero] using
      hasDerivAt_fieldIsingAverage_affine G J D b (fun _ => 0) F s
  have dM (s : ℝ) : HasDerivAt m (P s) s := dMean (siteSpin u) s
  have dP (s : ℝ) : HasDerivAt P (Q s) s := by
    exact HasDerivAt.fun_sum fun e _ =>
      (hasDerivAt_fieldIsingCovariance_bond_affine G J D b u e s).const_mul (D e)
  have dIntegrated (s : ℝ) : HasDerivAt (fun r => r*P r-m r) (s*Q s) s := by
    convert ((hasDerivAt_id s).mul (dP s)).sub (dM s) using 1
    · rfl
    · simp
  have continuousMean (F : Bits V → ℝ) : Continuous (fun r => fieldIsingAverage G (K r) b F) :=
    continuous_iff_continuousAt.mpr (fun s => (dMean F s).continuousAt)
  have continuousCov (F Q : Bits V → ℝ) :
      Continuous (fun s => fieldIsingCovariance G (K s) b F Q) :=
    (continuousMean (fun σ => F σ * Q σ)).sub ((continuousMean F).mul (continuousMean Q))
  have continuousMixed (e f : E) : Continuous (fun s => T s e f) := by
    let F := siteSpin u
    let A := bondSpin G e
    let B := bondSpin G f
    exact ((continuousCov (fun σ => F σ*A σ) B).sub
      ((continuousCov F B).mul (continuousMean A))).sub
      ((continuousMean F).mul (continuousCov A B))
  have continuousQ : Continuous Q := by
    exact continuous_finsetSum _ (fun e _ =>
      continuous_const.mul (continuous_finsetSum _ (fun f _ => continuous_const.mul (continuousMixed e f))))
  have identity := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) (fun s _ => dIntegrated s) ((continuous_id.mul continuousQ).intervalIntegrable 0 1)
  simp only [one_mul,zero_mul,zero_sub] at identity
  change m 1-m 0 = P 1 - ∫ s in (0 : ℝ)..1, s*Q s
  linarith only [identity]

/-- Thinning only selected physical bonds incident to the deleted
cluster gives a rigorous lower bound on the loss from deleting the
whole cluster. -/
theorem magneticClusterLoss_ge_thinned_linear_sub_integral (G : Graph V E)
    (K : E → ℝ≥0) (b : V → ℝ≥0) (S : Finset (Option V)) (A : Finset E) (u : V)
    (incident : ∀ e ∈ A, some (G.src e) ∈ S ∨ some (G.dst e) ∈ S) :
    let J (e : E) : ℝ≥0 := if e ∈ A then 0 else K e
    let D (e : E) : ℝ := if e ∈ A then (K e : ℝ) else 0
    let Kpath := isingAffineCouplings (fun e => J e) D
    let C (e : E) := fieldIsingCovariance G (fun d => K d) (fun v => b v) (siteSpin u) (bondSpin G e)
    let T (s : ℝ) (e f : E) := fieldIsingMixedBondResponse G (Kpath s) (fun v => b v) u e f
    (∑ e, D e * C e) - (∫ s in (0 : ℝ)..1, s * (∑ e, D e * ∑ f, D f * T s e f)) ≤
      fieldIsingAverage G (fun e => K e) (fun v => b v) (siteSpin u) -
        magneticClusterExteriorMagnetization G K b S u := by
  intro J D Kpath C T
  have keep (e : E) (hs : some (G.src e) ∉ S) (ht : some (G.dst e) ∉ S) : K e ≤ J e := by
    have unthinned : e ∉ A := fun h => (incident e h).elim hs ht
    simp [J,unthinned]
  have low := magneticClusterExteriorMagnetization_le_weakenedBonds G K J b S u keep
  have zero : Kpath 0 = fun e => (J e : ℝ) := by
    funext e
    simp [Kpath,isingAffineCouplings]
  have one : Kpath 1 = fun e => (K e : ℝ) := by
    funext e
    by_cases included : e ∈ A <;> simp [Kpath,isingAffineCouplings,J,D,included]
  have identity := fieldIsingBondThinning_eq_linear_sub_integral G (fun e => J e) D (fun v => b v) u
  change fieldIsingAverage G (Kpath 1) (fun v => b v) (siteSpin u) -
      fieldIsingAverage G (Kpath 0) (fun v => b v) (siteSpin u) =
    (∑ e, D e * fieldIsingCovariance G (Kpath 1) (fun v => b v) (siteSpin u) (bondSpin G e)) -
      (∫ s in (0 : ℝ)..1, s * (∑ e, D e * ∑ f, D f * T s e f)) at identity
  rw [zero,one] at identity
  exact identity.symm.le.trans (sub_le_sub_left low _)

end
end PaperA.Ising.StaticWinding

end
end NativeMagneticBondThinning

section NativeMagneticMixedResponseSummation

/-! Sum the twelve mixed-response terms over the observed spin.
The intermediate model can have nonuniform weakened bonds; the field
is fixed, and the zero-field correlations are those of the full graph. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.StaticWinding

noncomputable section
open scoped Classical BigOperators NNReal
open PaperA.FK PaperA.Ising

variable {V E : Type*} [Fintype V] [Fintype E]

private theorem zeroFieldCorrelation_symm (G : Graph V E) (K : E → ℝ) (u v : V) :
    isingCorrelation G K u v = isingCorrelation G K v u := by
  unfold isingCorrelation
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  rw [add_comm (s u) (s v)]

/-- Sum over the observed site before summing the two bond indices.
For every weakened ferromagnetic system, a uniform cap (M) on its
magnetization bounds the susceptibility by (M/t). -/
theorem sum_fieldIsingMixedBondResponse_le_bondEndpointCorrelations (G : Graph V E)
    (K J : E → ℝ≥0) (order : ∀ d, K d ≤ J d) {t : ℝ≥0} (positive : 0 < (t : ℝ))
    {M : ℝ} (nonneg : 0 ≤ M)
    (magnetization : ∀ v, uniformFieldMagnetization G (fun d => K d) v (t : ℝ) ≤ M) (e f : E) :
    let C₀ := isingCorrelation G (fun d => J d)
    let B := C₀ (G.src e) (G.src f) + C₀ (G.src e) (G.dst f) +
      C₀ (G.dst e) (G.src f) + C₀ (G.dst e) (G.dst f)
    (∑ x, fieldIsingMixedBondResponse G (fun d => K d) (fun _ => (t : ℝ)) x e f) ≤
      12 * ((M/(t : ℝ))*B*M) := by
  intro C₀ B
  let g := isingCorrelation G (fun d => K d)
  let μ (v : V) := fieldIsingAverage G (fun d => K d) (fun _ => (t : ℝ)) (siteSpin v)
  let C (x u : V) := fieldIsingCovariance G (fun d => K d) (fun _ => (t : ℝ)) (siteSpin u) (siteSpin x)
  let y := G.src e
  let z := G.dst e
  let k := G.src f
  let l := G.dst f
  have μBound (v : V) : μ v ≤ M := by
    rw [show μ v = uniformFieldMagnetization G (fun d => K d) v (t : ℝ) from
      (uniformFieldMagnetization_eq_average G (fun d => K d) v (t : ℝ)).symm]
    exact magnetization v
  have μ0 (v : V) : 0 ≤ μ v := by
    dsimp only [μ]
    rw [fieldIsingAverage_eq_ghostCurrentRatio G K (fun _ => t) (siteSpin v) (twoSource (some v) none)
      (liftGhostObservable_site_eq_character v)]
    exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have covBound (u : V) : (∑ x, C x u) ≤ M/(t : ℝ) :=
    uniformFieldSusceptibility_le_magnetization_bound_div G (fun d => K d)
      (fun d => (K d).property) u positive (magnetization u)
  have g0 (v w : V) : 0 ≤ g v w := zeroFieldCorrelation_nonneg G K v w
  have gMono (v w : V) : g v w ≤ C₀ v w := zeroFieldCorrelation_mono G K J order v w
  have yk0 := zeroFieldCorrelation_nonneg G J y k
  have yl0 := zeroFieldCorrelation_nonneg G J y l
  have zk0 := zeroFieldCorrelation_nonneg G J z k
  have zl0 := zeroFieldCorrelation_nonneg G J z l
  have Bform : B = C₀ y k + C₀ y l + C₀ z k + C₀ z l := rfl
  have B0 : 0 ≤ B := by rw [Bform]; linarith only [yk0,yl0,zk0,zl0]
  have yk : g y k ≤ B := (gMono y k).trans (by rw [Bform]; linarith only [yl0,zk0,zl0])
  have yl : g y l ≤ B := (gMono y l).trans (by rw [Bform]; linarith only [yk0,zk0,zl0])
  have zk : g z k ≤ B := (gMono z k).trans (by rw [Bform]; linarith only [yk0,yl0,zl0])
  have zl : g z l ≤ B := (gMono z l).trans (by rw [Bform]; linarith only [yk0,yl0,zk0])
  have ky : g k y ≤ B := (zeroFieldCorrelation_symm G (fun d => K d) k y).trans_le yk
  have ly : g l y ≤ B := (zeroFieldCorrelation_symm G (fun d => K d) l y).trans_le yl
  have kz : g k z ≤ B := (zeroFieldCorrelation_symm G (fun d => K d) k z).trans_le zk
  have lz : g l z ≤ B := (zeroFieldCorrelation_symm G (fun d => K d) l z).trans_le zl
  let D := (M/(t : ℝ))*B*M
  have D0 : 0 ≤ M/(t : ℝ)*B := mul_nonneg (div_nonneg nonneg positive.le) B0
  have term (u v w s : V) (gCap : g v w ≤ B) :
      (∑ x, C x u * (g v w * μ s)) ≤ D := by
    rw [← Finset.sum_mul,← mul_assoc]
    exact mul_le_mul (mul_le_mul (covBound u) gCap (g0 v w) (div_nonneg nonneg positive.le))
      (μBound s) (μ0 s) D0
  have term' (u v w s : V) (gCap : g v w ≤ B) :
      (∑ x, μ s * C x u * g v w) ≤ D := by
    calc
      _ = ∑ x, C x u * (g v w * μ s) := Finset.sum_congr rfl (fun x _ => by ring)
      _ ≤ D := term u v w s gCap
  have response := Finset.sum_le_sum (s := (Finset.univ : Finset V))
    (fun x _ => fieldIsingMixedBondResponse_le_zeroField_products G K (fun _ => t) x e f)
  simp only [mul_add,Finset.sum_add_distrib] at response
  change _ ≤ 12*D
  refine response.trans ?_
  linarith only [term y z k l zk,term y z l k zl,term z y k l yk,term z y l k yl,
    term k l y z ly,term k l z y lz,term l k y z ky,term l k z y kz,
    term' y z k l zk,term' y z l k zl,term' k l y z ly,term' k l z y lz]

end
end PaperA.Ising.StaticWinding

end
end NativeMagneticMixedResponseSummation

section NativeMagneticDilutionLocal

/-! Average the thinning estimate in each fixed rooted component.
The cap for the mixed response is uniform over the chosen weakening. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators NNReal Interval
open PaperA.FK PaperA.Ising MeasureTheory

variable {V E : Type*} [Fintype V] [Fintype E]

def bondEndpointCorrelationSum (G : Graph V E) (K : E → ℝ≥0) (e f : E) : ℝ :=
  let g := isingCorrelation G (fun d => K d)
  g (G.src e) (G.src f) + g (G.src e) (G.dst f) +
    g (G.dst e) (G.src f) + g (G.dst e) (G.dst f)

def clusterIncidentBonds (G : Graph V E) (S : Finset (Option V)) : Finset E :=
  Finset.univ.filter fun e => some (G.src e) ∈ S ∨ some (G.dst e) ∈ S

def magneticClusterSiteTotalLoss (G : Graph V E) (K : E → ℝ≥0) (t : ℝ≥0) (S : Finset (Option V)) : ℝ :=
  ∑ y, (fieldIsingAverage G (fun e => K e) (fun _ => (t : ℝ)) (siteSpin y) -
    magneticClusterExteriorMagnetization G K (fun _ => t) S y)

def magneticBondLinear (G : Graph V E) (K : E → ℝ≥0) (t : ℝ≥0) (e : E) : ℝ :=
  (K e : ℝ) * ∑ y, fieldIsingCovariance G (fun d => K d) (fun _ => (t : ℝ)) (siteSpin y) (bondSpin G e)

def magneticBondQuadratic (G : Graph V E) (K : E → ℝ≥0) (t : ℝ≥0) (M : ℝ) (e f : E) : ℝ :=
  (K e : ℝ) * (K f : ℝ) * (12 * ((M/(t : ℝ))*bondEndpointCorrelationSum G K e f*M))

private theorem continuous_fieldIsingMixedBondResponse_affine (G : Graph V E)
    (J D : E → ℝ) (b : V → ℝ) (y : V) (e f : E) :
    Continuous (fun s => fieldIsingMixedBondResponse G (isingAffineCouplings J D s) b y e f) := by
  have mean (F : Bits V → ℝ) : Continuous (fun s => fieldIsingAverage G (isingAffineCouplings J D s) b F) := by
    apply continuous_iff_continuousAt.mpr
    intro s
    have h := (hasDerivAt_fieldIsingAverage_affine G J D b (fun _ => 0) F s).continuousAt
    simpa only [mul_zero,add_zero] using h
  have cov (F Q : Bits V → ℝ) :
      Continuous (fun s => fieldIsingCovariance G (isingAffineCouplings J D s) b F Q) :=
    (mean (fun σ => F σ * Q σ)).sub ((mean F).mul (mean Q))
  exact ((cov (fun σ => siteSpin y σ * bondSpin G e σ) (bondSpin G f)).sub
    ((cov (siteSpin y) (bondSpin G f)).mul (mean (bondSpin G e)))).sub
    ((mean (siteSpin y)).mul (cov (bondSpin G e) (bondSpin G f)))

set_option maxHeartbeats 900000 in
/-- In the actual component, independent thinning leaves the linear
term with probability p and the off-diagonal remainder with p squared. -/
theorem magneticClusterSiteTotalLoss_ge_dilution (G : Graph V E) (K : E → ℝ≥0)
    (t : ℝ≥0) (positive : 0 < (t : ℝ)) (M : ℝ) (nonneg : 0 ≤ M)
    (meanCap : ∀ y, uniformFieldMagnetization G (fun d => K d) y (t : ℝ) ≤ M)
    (S : Finset (Option V)) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    let C := clusterIncidentBonds G S
    p*(∑ e ∈ C, magneticBondLinear G K t e) -
      p^2*(∑ ef : E × E, if ef.1 ∈ C ∧ ef.2 ∈ C ∧ ef.1 ≠ ef.2
        then magneticBondQuadratic G K t M ef.1 ef.2 else 0) ≤
      magneticClusterSiteTotalLoss G K t S := by
  intro C
  let lin (e : E) := if e ∈ C then magneticBondLinear G K t e else 0
  let quad (e f : E) := if e ∈ C ∧ f ∈ C ∧ e ≠ f then magneticBondQuadratic G K t M e f else 0
  have diag (e : E) : quad e e ≤ 0 := by simp [quad]
  have result := bernoulli_magnetic_dilution_bound p (magneticClusterSiteTotalLoss G K t S) hp lin quad diag ?_
  · have lsum : (∑ e, lin e) = ∑ e ∈ C, magneticBondLinear G K t e := by
      rw [show C = (Finset.univ : Finset E).filter (fun e => e ∈ C) by ext e; simp,
        Finset.sum_filter]
    rw [lsum] at result
    exact result
  intro A
  let selected := A ∩ C
  let J (e : E) : ℝ≥0 := if e ∈ selected then 0 else K e
  let D (e : E) : ℝ := if e ∈ selected then (K e : ℝ) else 0
  let path := isingAffineCouplings (fun e => J e) D
  let b := fun _ : V => (t : ℝ)
  let mixed (s : ℝ) (y : V) (e f : E) := fieldIsingMixedBondResponse G (path s) b y e f
  let I (y : V) (s : ℝ) := s * (∑ e, D e * ∑ f, D f * mixed s y e f)
  let Q := ∑ ef : E × E, if ef.1 ∈ selected ∧ ef.2 ∈ selected ∧ ef.1 ≠ ef.2
    then magneticBondQuadratic G K t M ef.1 ef.2 else 0
  have selectedIncident (e : E) (he : e ∈ selected) :
      some (G.src e) ∈ S ∨ some (G.dst e) ∈ S :=
    (Finset.mem_filter.mp (Finset.mem_inter.mp he).2).2
  have continuousI (y : V) : Continuous (I y) := by
    apply continuous_id.mul
    exact continuous_finsetSum _ (fun e _ => continuous_const.mul (continuous_finsetSum _ (fun f _ =>
      continuous_const.mul (continuous_fieldIsingMixedBondResponse_affine G (fun d => J d) D b y e f))))
  have Icap (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : (∑ y, I y s) ≤ Q := by
    have Kpath (e : E) : 0 ≤ path s e ∧ path s e ≤ (K e : ℝ) := by
      by_cases he : e ∈ selected
      · simpa [path,isingAffineCouplings,J,D,he] using
          And.intro (mul_nonneg hs.1 (K e).property) (mul_le_of_le_one_left (K e).property hs.2)
      · simp [path,isingAffineCouplings,J,D,he]
    let K' (e : E) : ℝ≥0 := ⟨path s e,(Kpath e).1⟩
    have weak (e : E) : K' e ≤ K e := (Kpath e).2
    have meanWeak (y : V) : uniformFieldMagnetization G (fun e => K' e) y (t : ℝ) ≤ M := by
      rw [uniformFieldMagnetization_eq_average]
      refine (siteMean_mono_bond_field G K' K (fun _ => t) (fun _ => t) weak (fun _ => le_rfl) _).trans ?_
      rw [← uniformFieldMagnetization_eq_average]
      exact meanCap y
    have endpoint (e f : E) : 0 ≤ bondEndpointCorrelationSum G K e f := by
      unfold bondEndpointCorrelationSum
      exact add_nonneg (add_nonneg (add_nonneg (zeroFieldCorrelation_nonneg G K _ _)
        (zeroFieldCorrelation_nonneg G K _ _)) (zeroFieldCorrelation_nonneg G K _ _))
        (zeroFieldCorrelation_nonneg G K _ _)
    have each (e f : E) :
        s*(D e * D f * ∑ y, mixed s y e f) ≤
          if e ∈ selected ∧ f ∈ selected ∧ e ≠ f then magneticBondQuadratic G K t M e f else 0 := by
      by_cases he : e ∈ selected
      · by_cases hf : f ∈ selected
        · by_cases same : e = f
          · subst f
            rw [ite_eq_right (fun h => h.2.2 rfl)]
            have point : ∀ y : V, mixed s y e e ≤ 0 := fun y =>
              fieldIsingMixedBondResponse_diag_nonpos G K' (fun _ => t) y e
            have coeff : 0 ≤ D e * D e := by rw [show D e = (K e : ℝ) from ite_eq_left he]; positivity
            exact mul_nonpos_of_nonneg_of_nonpos hs.1 (mul_nonpos_of_nonneg_of_nonpos
              coeff (Finset.sum_nonpos fun y _ => point y))
          · rw [ite_eq_left ⟨he,hf,same⟩]
            have cap := sum_fieldIsingMixedBondResponse_le_bondEndpointCorrelations G K' K weak positive nonneg meanWeak e f
            change (∑ y, mixed s y e f) ≤ 12 * ((M/(t : ℝ))*bondEndpointCorrelationSum G K e f*M) at cap
            have coeff : 0 ≤ D e * D f := by
              rw [show D e = (K e : ℝ) from ite_eq_left he,show D f = (K f : ℝ) from ite_eq_left hf]
              positivity
            refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left cap coeff) hs.1).trans ?_
            have upper : 0 ≤ D e * D f * (12 * ((M/(t : ℝ))*bondEndpointCorrelationSum G K e f*M)) :=
              mul_nonneg coeff (mul_nonneg (by norm_num) (mul_nonneg
                (mul_nonneg (div_nonneg nonneg positive.le) (endpoint e f)) nonneg))
            exact (mul_le_of_le_one_left upper hs.2).trans_eq (by simp [D,he,hf,magneticBondQuadratic])
        · simp [D,hf]
      · simp [D,he]
    calc
      _ = ∑ ef : E × E, s*(D ef.1 * D ef.2 * ∑ y, mixed s y ef.1 ef.2) := by
        unfold I
        simp only [Finset.mul_sum,← mul_assoc,Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro e _
        exact Finset.sum_comm
      _ ≤ Q := Finset.sum_le_sum fun ef _ => each ef.1 ef.2
  have integral : (∑ y, ∫ s in (0 : ℝ)..1, I y s) ≤ Q := by
    rw [← intervalIntegral.integral_finsetSum (fun y _ => (continuousI y).intervalIntegrable 0 1)]
    have cont : Continuous (fun s => ∑ y, I y s) := continuous_finsetSum _ (fun y _ => continuousI y)
    have h := intervalIntegral.integral_mono_on (μ := volume) (g := fun _ : ℝ => Q)
      (show (0 : ℝ) ≤ 1 by norm_num)
      (cont.intervalIntegrable 0 1) (continuous_const.intervalIntegrable 0 1) Icap
    simpa using h
  have observed := Finset.sum_le_sum (s := (Finset.univ : Finset V))
    (fun y _ => magneticClusterLoss_ge_thinned_linear_sub_integral G K (fun _ => t) S selected y selectedIncident)
  change (∑ y, ((∑ e, D e * fieldIsingCovariance G (fun d => K d) b (siteSpin y) (bondSpin G e)) -
      ∫ s in (0 : ℝ)..1, I y s)) ≤ magneticClusterSiteTotalLoss G K t S at observed
  rw [Finset.sum_sub_distrib,Finset.sum_comm] at observed
  simp_rw [← Finset.mul_sum] at observed
  have lEq : (∑ e, if e ∈ A then lin e else 0) =
      ∑ e, D e * ∑ y, fieldIsingCovariance G (fun d => K d) b (siteSpin y) (bondSpin G e) := by
    apply Finset.sum_congr rfl
    intro e _
    by_cases hA : e ∈ A <;> by_cases hC : e ∈ C <;>
      simp [hA,hC,lin,D,selected,b,magneticBondLinear]
  have qEq : (∑ ef : E × E, if ef.1 ∈ A ∧ ef.2 ∈ A then quad ef.1 ef.2 else 0) = Q := by
    apply Finset.sum_congr rfl
    rintro ⟨e,f⟩ _
    by_cases hAe : e ∈ A <;> by_cases hAf : f ∈ A <;>
      by_cases hCe : e ∈ C <;> by_cases hCf : f ∈ C <;>
      simp [quad,selected,hAe,hAf,hCe,hCf]
  rw [lEq,qEq]
  exact (sub_le_sub_left integral _).trans observed

end
end PaperA.Ising.StaticWinding

end
end NativeMagneticDilutionLocal
-/
-- P1 END PaperA.NativeMagneticDilutionLocal

-- P1 SOURCE PaperA.NativeMagneticDoubleHit block
/-
module

public import PaperA.NativeCurrentExteriorHit
public import PaperA.NativeMagneticExteriorMoment
public import PaperA.NativeMagneticInteriorResponse

/-! The additional hit in the quadratic dilution remainder. The
weights are those of the original ghost-component law. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators ENNReal NNReal
open PaperA.FK PaperA.Ising PaperA.Relay.Current

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Two specified sites are in the physical root component, which
avoids the ghost. The first current carries the original source pair. -/
def magneticDoubleHitMass (G : Graph V E) (K : E → ℝ≥0) (b : V → ℝ≥0)
    (o x u k : V) : ℝ :=
  let H := fieldGhostGraph G
  let J := Sum.elim K b
  (totalCurrentEventMass H Finset.univ Finset.univ J (twoSource (some o) (some x)) 0
    (fun q => some o ∉ totalCurrentRootCluster H q none ∧
      some u ∈ totalCurrentRootCluster H q (some o) ∧ some k ∈ totalCurrentRootCluster H q (some o))).toReal /
    ((currentPartition H Finset.univ J 0).toReal)^2

private theorem magneticDoubleHit_switch (G : Graph V E) (K : E → ℝ≥0) (b : V → ℝ≥0)
    (o x u k : V) :
    let H := fieldGhostGraph G
    let J := Sum.elim K b
    let A (q : E ⊕ V → ℕ) := some o ∉ totalCurrentRootCluster H q none ∧
      some u ∈ totalCurrentRootCluster H q (some o) ∧ some k ∈ totalCurrentRootCluster H q (some o)
    totalCurrentEventMass H Finset.univ Finset.univ J (twoSource (some o) (some x)) 0 A =
      totalCurrentEventMass H Finset.univ Finset.univ J (twoSource (some u) (some o))
        (twoSource (some u) (some x)) A := by
  intro H J A
  let a := twoSource (some u) (some o)
  let c := twoSource (some u) (some x)
  have sw := totalCurrentEventMass_switch H Finset.univ Finset.univ J (twoSource (some o) (some x)) 0
    A (some o) (some u) (fun q h => (mem_totalCurrentRootCluster H q (some o) (some u)).mp h.2.1)
  have pair : twoSource (some o) (some x) + twoSource (some o) (some u) = c := by
    let _ : DecidableEq (Option V) := Classical.decEq _
    unfold c twoSource
    calc
      _ = (Pi.single (some o) 1 + Pi.single (some o) 1) +
          (Pi.single (some u) 1 + Pi.single (some x) 1) := by abel
      _ = _ := by rw [ZModModule.add_self,zero_add]
  change _ = totalCurrentEventMass H Finset.univ Finset.univ J
    (twoSource (some o) (some x) + twoSource (some o) (some u)) (0 + twoSource (some o) (some u)) A at sw
  rw [pair,zero_add,show twoSource (some o) (some u) = a from add_comm _ _,
    totalCurrentEventMass_swap H J c a] at sw
  exact sw

/-- A repeated hit is the anchored pair contribution after switching. -/
theorem magneticDoubleHitMass_diag (G : Graph V E) (K : E → ℝ≥0) (b : V → ℝ≥0)
    (o x u : V) :
    magneticDoubleHitMass G K b o x u u = magneticAnchoredPairMass G K b u o x := by
  unfold magneticDoubleHitMass magneticAnchoredPairMass
  dsimp only
  rw [magneticDoubleHit_switch G K b o x u u]
  congr 2
  let H := fieldGhostGraph G
  let J := Sum.elim K b
  let a := twoSource (some u) (some o)
  let c := twoSource (some u) (some x)
  unfold totalCurrentEventMass
  rw [totalMass_eq_pair_tsum,totalMass_eq_pair_tsum]
  apply tsum_congr
  intro p
  have link := currentPair_blue_sources_connected H Finset.univ c (some u) (some o) (p.2,p.1)
  have swap : pairTotal (p.2,p.1) = pairTotal p := funext fun _ => Nat.add_comm _ _
  rw [swap,← componentOf_eq_iff_reach] at link
  dsimp only [H] at link
  simp only [mem_totalCurrentRootCluster,← componentOf_eq_iff_reach,← link,and_true]

set_option maxHeartbeats 900000 in
private theorem magneticExteriorTwoPairHit_le (G : Graph V E) (K : E → ℝ≥0) (b : V → ℝ≥0)
    (o x u k : V) :
    let H := fieldGhostGraph G
    let J := Sum.elim K b
    let a := twoSource (some u) (some o)
    let c := twoSource (some u) (some x)
    let outside (S : Finset (Option V)) := none ∈ S ∧ some u ∉ S ∧ some o ∉ S ∧ some x ∉ S ∧ some k ∉ S
    let F (S : Finset (Option V)) (v w : V) := (exteriorPairObservable H J S (some v) (some w)).toReal
    (totalCurrentEventMass H Finset.univ Finset.univ J a c
      (fun q => outside (totalCurrentRootCluster H q none) ∧
        Reach H (commonPositive q Finset.univ Finset.univ) (some k) (some u))).toReal /
      ((currentPartition H Finset.univ J 0).toReal)^2 ≤
      isingCorrelation G (fun d => K d) u k *
        ∑ S, componentProbability H J none S *
          (F S u o * F S k x + F S u x * F S k o) := by
  intro H J a c outside F
  let Z := ((currentPartition H Finset.univ J 0).toReal)^2
  let hit (q : E ⊕ V → ℕ) := Reach H (commonPositive q Finset.univ Finset.univ) (some k) (some u)
  let W (S : Finset (Option V)) := totalCurrentEventMass H Finset.univ Finset.univ J a c
    (fun q => totalCurrentRootCluster H q none = S ∧ hit q)
  let g := isingCorrelation G (fun d => K d) u k
  have localBound (S : Finset (Option V)) (out : outside S) :
      (W S).toReal / Z ≤ componentProbability H J none S *
        (g * (F S u o * F S k x + F S u x * F S k o)) := by
    obtain ⟨hg,hu,ho,hx,hk⟩ := out
    let _ : DecidableEq (Option V) := Classical.decEq _
    let T := Finset.univ \ S
    let I := internalEdges H S
    let O := componentExteriorEdges H S
    let M := couplingsOn O J
    have aI : restrictSources S a = 0 := restrictSources_outside_pair S hu ho
    have cI : restrictSources S c = 0 := restrictSources_outside_pair S hu hx
    have aO : restrictSources T a = a :=
      restrictSources_inside_pair T (by simp [T,hu]) (by simp [T,ho])
    have cO : restrictSources T c = c :=
      restrictSources_inside_pair T (by simp [T,hu]) (by simp [T,hx])
    have zeroS (U : Finset (Option V)) : restrictSources U (0 : Bits (Option V)) = 0 := by
      funext y
      simp [restrictSources]
    let X := totalCurrentEventMass H I I J 0 0 (fun q => totalCurrentRootCluster H q none = S)
    let Y := totalCurrentEventMass H Finset.univ Finset.univ M a c hit
    let Q := currentPartition H Finset.univ M 0
    have split := totalCurrentRootCluster_exteriorReach_factor H S J a c hg hk (v := some u)
    dsimp only at split
    change W S = totalCurrentEventMass H I I J (restrictSources S a) (restrictSources S c)
        (fun q => totalCurrentRootCluster H q none = S) *
      totalCurrentEventMass H O O J (restrictSources T a) (restrictSources T c) hit at split
    rw [aI,cI,aO,cO,totalCurrentEventMass_eq_maskedCouplings H O J a c hit] at split
    change W S = X * Y at split
    have base := totalCurrentRootCluster_mass_factor H S J 0 0 hg
    dsimp only at base
    change componentMass H J none S =
      totalCurrentEventMass H I I J (restrictSources S 0) (restrictSources S 0)
        (fun q => totalCurrentRootCluster H q none = S) *
      (currentPartition H O J (restrictSources T 0) * currentPartition H O J (restrictSources T 0)) at base
    simp only [zeroS] at base
    rw [currentPartition_eq_full_couplingsOn H O J 0] at base
    change componentMass H J none S = X * (Q * Q) at base
    have compare (v w : V) (hv : some v ∉ S) (hw : some w ∉ S) :
        isingCorrelation H (fun e => M e) (some v) (some w) = F S v w := by
      rw [isingCorrelation_couplingsOn]
      have h := sourceCorrelationOn_nonneg H (fun e => Real.tanh (J e))
        (fun e => (maskedTanh_nonneg Finset.univ J e).trans_eq (ite_eq_left (Finset.mem_univ e))) O (some v) (some w)
      have outPair : some v ∉ S ∧ some w ∉ S := ⟨hv,hw⟩
      simp only [F,exteriorPairObservable,ite_eq_left outPair,exteriorCurrentCorrelation]
      exact (ENNReal.toReal_ofReal h).symm
    have small := twoPairHitCurrentMass_le_correlation_products H M (some k) (some u) (some o) (some x)
    dsimp only at small
    have localCap : Y.toReal / (Q.toReal)^2 ≤
        F S u k * (F S u o * F S k x + F S u x * F S k o) := by
      simp only [mem_totalCurrentRootCluster,compare u x hu hx,compare u k hu hk,compare k o hk ho,
        compare u o hu ho,compare k x hk hx] at small
      exact small.trans_eq (by ring)
    have fieldCap : F S u k ≤ g := by
      have h := exteriorPairObservable_ghost_le_zeroField G K b S hg u k
      have r := (ENNReal.toReal_le_toReal (exteriorPairObservable_ne_top H J S (some u) (some k))
        ENNReal.ofReal_ne_top).mpr h
      rwa [ENNReal.toReal_ofReal (zeroFieldCorrelation_nonneg G K u k)] at r
    have Qpos : 0 < Q.toReal := ENNReal.toReal_pos (currentPartition_zero_ne_zero H _ M)
      (currentPartition_ne_top H _ M 0)
    have nonneg : 0 ≤ F S u o * F S k x + F S u x * F S k o := by
      exact add_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    calc
      _ = componentProbability H J none S * (Y.toReal / (Q.toReal)^2) := by
        rw [split,componentProbability,base]
        simp only [ENNReal.toReal_mul,Z]
        field_simp [Qpos.ne']
        <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (localCap.trans (mul_le_mul_of_nonneg_right fieldCap nonneg))
        (div_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
  have split := totalCurrentEventMass_sum_over_clusters_and H J a c none outside hit
  change _ = ∑ S, @ite ℝ≥0∞ (outside S) (Classical.propDecidable _) (W S) 0 at split
  rw [split,ENNReal.toReal_sum]
  · rw [Finset.sum_div,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro S _
    by_cases h : outside S
    · rw [ite_eq_left h]
      exact (localBound S h).trans_eq (by ring)
    · rw [ite_eq_right h,ENNReal.toReal_zero,zero_div]
      exact mul_nonneg (zeroFieldCorrelation_nonneg G K u k)
        (mul_nonneg (div_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
          (add_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
            (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)))
  · intro S _
    by_cases h : outside S
    · rw [ite_eq_left h]
      exact eventMass_ne_top_on_full_graph H J _ _ _
    · simp [h]

set_option maxHeartbeats 700000 in
/-- The quadratic hit is bounded by the zero-field pair between the
two hit sites times the two products of exterior moments. -/
theorem magneticDoubleHitMass_le_exteriorProducts (G : Graph V E)
    (K : E → ℝ≥0) (b : V → ℝ≥0) (o x u k : V) :
    let H := fieldGhostGraph G
    let J := Sum.elim K b
    let F (S : Finset (Option V)) (v w : V) := (exteriorPairObservable H J S (some v) (some w)).toReal
    magneticDoubleHitMass G K b o x u k ≤
      isingCorrelation G (fun d => K d) u k *
        ∑ S, componentProbability H J none S *
          (F S u o * F S k x + F S u x * F S k o) := by
  intro H J F
  let A (q : E ⊕ V → ℕ) := some o ∉ totalCurrentRootCluster H q none ∧
    some u ∈ totalCurrentRootCluster H q (some o) ∧ some k ∈ totalCurrentRootCluster H q (some o)
  let a := twoSource (some u) (some o)
  let c := twoSource (some u) (some x)
  let P (q : E ⊕ V → ℕ) := let S := totalCurrentRootCluster H q none
    (none ∈ S ∧ some u ∉ S ∧ some o ∉ S ∧ some x ∉ S ∧ some k ∉ S) ∧
      Reach H (commonPositive q Finset.univ Finset.univ) (some k) (some u)
  have sw := magneticDoubleHit_switch G K b o x u k
  dsimp only at sw
  have transfer : totalCurrentEventMass H Finset.univ Finset.univ J a c A ≤
      totalCurrentEventMass H Finset.univ Finset.univ J a c P := by
    apply totalEventMass_le_of_pair_imp
    intro p hp
    have xu := currentPair_blue_sources_connected H Finset.univ a (some u) (some x) p
    have uo := hp.2.1
    have ko := hp.2.2
    have ghost := hp.1
    simp only [P,mem_totalCurrentRootCluster,← componentOf_eq_iff_reach] at xu uo ko ghost ⊢
    exact ⟨⟨True.intro,fun h => ghost (h.trans uo.symm),ghost,fun h => ghost (h.trans (uo.trans xu).symm),
      fun h => ghost (h.trans ko.symm)⟩,ko.symm.trans uo⟩
  have cmp := le_of_eq sw |>.trans transfer
  have realCmp := (ENNReal.toReal_le_toReal (eventMass_ne_top_on_full_graph H J _ _ _)
    (eventMass_ne_top_on_full_graph H J _ _ _)).mpr cmp
  exact (div_le_div_of_nonneg_right realCmp (sq_nonneg _)).trans (magneticExteriorTwoPairHit_le G K b o x u k)

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.NativeMagneticDoubleHit

-- P1 SOURCE PaperA.NativeMagneticDoubleHitSummation block
/-
module

public import PaperA.NativeMagneticBernoulliDilution
public import PaperA.NativeMagneticDoubleHit

section NativeMagneticDilutionContraction

/-! A finite kernel estimate for the quadratic dilute-bond error and
the scalar optimization that gives a cubic bubble denominator. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators

variable {V : Type*} [Fintype V]

/-- Sum the two exterior products against a kernel whose row and
column sums are bounded. This estimate is pointwise in the exterior
component, so the subsequent averaging retains its original weights. -/
theorem sum_twoEndpointProducts_le_rowSquares (f K : V → V → ℝ) (B : ℝ)
    (nonneg : ∀ u v, 0 ≤ K u v) (row : ∀ u, (∑ v, K u v) ≤ B)
    (col : ∀ v, (∑ u, K u v) ≤ B) :
    (∑ u, ∑ v, K u v * (∑ o, ∑ x, (f u o * f v x + f u x * f v o))) ≤
      2 * B * ∑ u, (∑ x, f u x)^2 := by
  let F (u : V) := ∑ x, f u x
  have size (u v : V) : (∑ o, ∑ x, (f u o * f v x + f u x * f v o)) = 2 * (F u * F v) := by
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,F]
    ring
  simp_rw [size]
  calc
    _ ≤ ∑ u, ∑ v, K u v * ((F u)^2 + (F v)^2) := by
      apply Finset.sum_le_sum
      intro u _
      apply Finset.sum_le_sum
      intro v _
      exact mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (F u - F v)]) (nonneg u v)
    _ = (∑ u, (∑ v, K u v)*(F u)^2) + ∑ v, (∑ u, K u v)*(F v)^2 := by
      simp only [mul_add,Finset.sum_add_distrib]
      congr 1
      · simp_rw [← Finset.sum_mul]
      · rw [Finset.sum_comm]
        simp_rw [← Finset.sum_mul]
    _ ≤ (∑ u, B * (F u)^2) + ∑ v, B * (F v)^2 :=
      add_le_add (Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (row u) (sq_nonneg _))
        (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (col v) (sq_nonneg _))
    _ = _ := by rw [← Finset.mul_sum]; ring

omit [Fintype V] in
/-- Choose the dilution probability using the field susceptibility
bound. The same choice works all the way up to the field guard. -/
theorem magneticCurvature_of_dilution_controls
    {t M χ B T Q a c : ℝ}
    (tPos : 0 < t) (mPos : 0 < M) (chiNonneg : 0 ≤ χ) (bubble : 0 ≤ B)
    (aPos : 0 < a) (cPos : 0 < c) (size : a ≤ 2*c)
    (field : t*χ ≤ M) (moment : χ^2 ≤ T)
    (estimate : ∀ p ∈ Set.Icc (0 : ℝ) 1,
      (p*(a*M*χ/(1+B)) - p^2*(c*(1+B)*M^2/t))*T ≤ Q) :
    a^2/(4*c)/(1+B)^3*t*χ^4 ≤ Q := by
  let X := a*M*χ/(1+B)
  let Y := c*(1+B)*M^2/t
  have Bpos : 0 < 1+B := by linarith
  have oneB : 1 ≤ 1+B := by linarith
  have x0 : 0 ≤ X := by unfold X; positivity
  have y0 : 0 < Y := by unfold Y; positivity
  have T0 : 0 ≤ T := (sq_nonneg χ).trans moment
  have xy : X ≤ 2*Y := by
    have xcap : X ≤ a*M*χ := div_le_self (by positivity) oneB
    have field' : χ ≤ M/t := (le_div_iff₀ tPos).mpr (by simpa only [mul_comm] using field)
    calc
      _ ≤ a*M*χ := xcap
      _ ≤ a*M*(M/t) := mul_le_mul_of_nonneg_left field' (by positivity)
      _ ≤ (2*c)*M*(M/t) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right size mPos.le) (by positivity)
      _ ≤ (2*c)*(1+B)*M^2/t := by
        have h := mul_le_mul_of_nonneg_right oneB (show 0 ≤ (2*c)*M^2/t by positivity)
        convert h using 1 <;> ring
      _ = _ := by unfold Y; ring
  let p := X/(2*Y)
  have pPos : 0 < 2*Y := by positivity
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg x0 pPos.le,
    (div_le_iff₀ pPos).mpr (by simpa only [one_mul] using xy)⟩
  have gain : p*X - p^2*Y = X^2/(4*Y) := by
    unfold p
    field_simp [y0.ne']
    <;> ring
  have best := estimate p hp
  change (p*X-p^2*Y)*T ≤ Q at best
  rw [gain] at best
  refine le_trans ?_ best
  calc
    _ = (X^2/(4*Y))*χ^2 := by
      unfold X Y
      field_simp [cPos.ne',Bpos.ne',mPos.ne',tPos.ne']
      <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left moment (by positivity)

end
end PaperA.Ising.StaticWinding

end
end NativeMagneticDilutionContraction

section NativeMagneticDoubleHitSummation

/-! Sum the actual four-site remainder while preserving the original
law of the ghost component. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators ENNReal NNReal
open PaperA.FK PaperA.Ising PaperA.Relay.Current

variable {V E : Type*} [Fintype V] [Fintype E]

def magneticTotalAnchoredPairMass (G : Graph V E) (K : E → ℝ≥0) (b : V → ℝ≥0) : ℝ :=
  ∑ u, ∑ o, ∑ x, magneticAnchoredPairMass G K b u o x

theorem magneticTotalAnchoredPairMass_eq_exteriorSquares (G : Graph V E)
    (K : E → ℝ≥0) (b : V → ℝ≥0) :
    let H := fieldGhostGraph G
    let J := Sum.elim K b
    let F (S : Finset (Option V)) (u v : V) := (exteriorPairObservable H J S (some u) (some v)).toReal
    magneticTotalAnchoredPairMass G K b =
      ∑ S, componentProbability H J none S * ∑ u, (∑ x, F S u x)^2 := by
  intro H J F
  let w := componentProbability H J none
  have swap : (∑ u, ∑ o, ∑ x, ∑ S, w S * F S u o * F S u x) =
      ∑ S, w S * ∑ u, (∑ x, F S u x)^2 := by
    calc
      _ = ∑ q : V × V × V, ∑ S, w S * F S q.1 q.2.1 * F S q.1 q.2.2 := by
        simp only [Fintype.sum_prod_type]
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro S _
        simp only [Fintype.sum_prod_type,pow_two,Finset.sum_mul,
          Finset.mul_sum,mul_assoc]
        apply Finset.sum_congr rfl
        intro u _
        rw [Finset.sum_comm]
  unfold magneticTotalAnchoredPairMass
  simp_rw [magneticAnchoredPairMass_eq_exteriorComponentMoment]
  exact swap

theorem magneticTotalAnchoredPairMass_ge_susceptibilitySquares (G : Graph V E)
    (K : E → ℝ≥0) (b : V → ℝ≥0) :
    (∑ u : V, (∑ y, fieldIsingCovariance G (fun d => K d) (fun v => b v)
      (siteSpin u) (siteSpin y))^2) ≤ magneticTotalAnchoredPairMass G K b :=
  Finset.sum_le_sum (fun u _ => sum_magneticAnchoredPairMass_ge_susceptibility_sq G K b u)

set_option maxHeartbeats 600000 in
/-- Both remainder diagrams are controlled by the same anchored mass
as the linear term. Averaging the physical root permits the row and
column square estimate before the ghost-component average. -/
theorem sum_magneticDoubleHitMass_le_anchoredMass (G : Graph V E) (K : E → ℝ≥0)
    (b : V → ℝ≥0) (F : V → V → ℝ) (B : ℝ) (nonneg : ∀ u k, 0 ≤ F u k)
    (row : ∀ u, (∑ k, F u k * isingCorrelation G (fun d => K d) u k) ≤ B)
    (col : ∀ k, (∑ u, F u k * isingCorrelation G (fun d => K d) u k) ≤ B) :
    (∑ u, ∑ k, ∑ o, ∑ x, F u k * magneticDoubleHitMass G K b o x u k) ≤
      2 * B * magneticTotalAnchoredPairMass G K b := by
  let H := fieldGhostGraph G
  let J := Sum.elim K b
  let w := componentProbability H J none
  let g (S : Finset (Option V)) (u v : V) := (exteriorPairObservable H J S (some u) (some v)).toReal
  let A (u k : V) := F u k * isingCorrelation G (fun d => K d) u k
  have weighted : (∑ u, ∑ k, ∑ o, ∑ x, F u k * magneticDoubleHitMass G K b o x u k) ≤
      ∑ u, ∑ k, ∑ o, ∑ x, A u k *
        ∑ S, w S * (g S u o * g S k x + g S u x * g S k o) := by
    apply Finset.sum_le_sum
    intro u _
    apply Finset.sum_le_sum
    intro k _
    apply Finset.sum_le_sum
    intro o _
    apply Finset.sum_le_sum
    intro x _
    exact (mul_le_mul_of_nonneg_left (magneticDoubleHitMass_le_exteriorProducts G K b o x u k)
      (nonneg u k)).trans_eq (by unfold A; ring)
  refine weighted.trans ?_
  calc
    _ = ∑ q : V × V × V × V, ∑ S, w S * (A q.1 q.2.1 *
        (g S q.1 q.2.2.1 * g S q.2.1 q.2.2.2 + g S q.1 q.2.2.2 * g S q.2.1 q.2.2.1)) := by
      simp [Fintype.sum_prod_type,Finset.mul_sum,mul_comm,mul_assoc]
    _ = ∑ S, w S * (∑ u, ∑ k, A u k * ∑ o, ∑ x, (g S u o * g S k x + g S u x * g S k o)) := by
      rw [Finset.sum_comm]
      simp [Fintype.sum_prod_type,Finset.mul_sum]
    _ ≤ ∑ S, w S * (2 * B * ∑ u, (∑ x, g S u x)^2) := by
      apply Finset.sum_le_sum
      intro S _
      exact mul_le_mul_of_nonneg_left
        (sum_twoEndpointProducts_le_rowSquares (g S) A B
          (fun u k => mul_nonneg (nonneg u k) (zeroFieldCorrelation_nonneg G K u k)) row col)
        (div_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
    _ = _ := by
      rw [magneticTotalAnchoredPairMass_eq_exteriorSquares,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S _
      ring

end
end PaperA.Ising.StaticWinding

end
end NativeMagneticDoubleHitSummation
-/
-- P1 END PaperA.NativeMagneticDoubleHitSummation

-- P1 SOURCE PaperA.NativeMagneticExteriorGibbs block
/-
module

public import PaperA.NativeMagneticMultiSourceResponse
public import PaperA.NativeMagneticExteriorResponseBound

/-! On a component exterior the restricted current partitions give
exactly the observables of the Gibbs law with the incident couplings
and the deleted-site fields set to zero. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Relay.Current

noncomputable section
open scoped Classical BigOperators ENNReal NNReal
open PaperA.FK PaperA.Ising

variable {V E : Type*} [Fintype V] [Fintype E]

/-- The exterior edge set keeps precisely the bonds with both endpoints
outside the marked component. -/
def componentExteriorEdges (G : Graph V E) (S : Finset V) : Finset E :=
  internalEdges G (Finset.univ \ S)

theorem mem_componentExteriorEdges (G : Graph V E) (S : Finset V) (e : E) :
    e ∈ componentExteriorEdges G S ↔ G.src e ∉ S ∧ G.dst e ∉ S := by
  simp [componentExteriorEdges,internalEdges]

def couplingsOn (A : Finset E) (K : E → ℝ≥0) (e : E) : ℝ≥0 :=
  if e ∈ A then K e else 0

theorem currentPartition_eq_full_couplingsOn (G : Graph V E)
    (A : Finset E) (K : E → ℝ≥0) (a : Bits V) :
    currentPartition G A K a = currentPartition G Finset.univ (couplingsOn A K) a := by
  have activities : maskedTanh Finset.univ (couplingsOn A K) = maskedTanh A K := by
    funext e
    by_cases included : e ∈ A <;>
      simp [maskedTanh,couplingsOn,included,Real.tanh_zero]
  have cosh : coshFactor A K = coshFactor Finset.univ (couplingsOn A K) := by
    unfold coshFactor
    calc
      _ = ∏ e ∈ A, ENNReal.ofReal (Real.cosh (couplingsOn A K e)) := by
        apply Finset.prod_congr rfl
        intro e he
        simp [couplingsOn,he]
      _ = _ := Finset.prod_subset (Finset.subset_univ _) (fun e _ he => by simp [couplingsOn,he])
  rw [currentPartition_eq_cosh_masked_sourceSum,currentPartition_eq_cosh_masked_sourceSum,cosh,activities]

omit [Fintype V] in
theorem restrictSources_add (S : Finset V) (a b : Bits V) :
    restrictSources S (a+b) = restrictSources S a + restrictSources S b := by
  funext v
  by_cases hv : v ∈ S <;> simp [restrictSources,hv]

/-- For a fixed root component, a vector of exterior sources changes
its mass by the exterior partition ratio. -/
theorem totalCurrentRootCluster_insert_exteriorSources (G : Graph V E)
    (K : E → ℝ≥0) (S : Finset V) (a c : Bits V) {o : V} (root : o ∈ S)
    (inside : restrictSources S a = a) (outside : restrictSources S c = 0) :
    let O := componentExteriorEdges G S
    totalCurrentEventMass G Finset.univ Finset.univ K (a+c) 0
      (fun q => totalCurrentRootCluster G q o = S) =
    totalCurrentEventMass G Finset.univ Finset.univ K a 0
      (fun q => totalCurrentRootCluster G q o = S) *
      (currentPartition G O K c / currentPartition G O K 0) := by
  intro O
  let T := Finset.univ \ S
  let I := internalEdges G S
  have complement (q : Bits V) : restrictSources S q + restrictSources T q = q := by
    funext v
    by_cases hv : v ∈ S <;> simp [T,restrictSources,hv]
  have aExt : restrictSources T a = 0 := by
    have h := complement a
    rw [inside] at h
    exact add_left_cancel (h.trans (add_zero a).symm)
  have cExt : restrictSources T c = c := by
    simpa only [outside,zero_add] using complement c
  have zero (U : Finset V) : restrictSources U (0 : Bits V) = 0 := by
    funext v
    simp [restrictSources]
  rw [totalCurrentRootCluster_mass_factor G S K (a+c) 0 root,
    totalCurrentRootCluster_mass_factor G S K a 0 root]
  change _ * (_ * _) = (_ * (_ * _)) * (_ / _)
  dsimp only [T] at aExt cExt
  simp only [restrictSources_add,inside,outside,add_zero,aExt,cExt,zero_add,zero]
  let X := totalCurrentEventMass G I I K a 0 (fun q => totalCurrentRootCluster G q o = S)
  let Z := currentPartition G O K 0
  let W := currentPartition G O K c
  change X*(W*Z) = (X*(Z*Z))*(W/Z)
  calc
    _ = (X*Z)*W := by ac_rfl
    _ = (X*Z)*(W/Z*Z) := by
      rw [ENNReal.div_mul_cancel (currentPartition_zero_ne_zero G O K) (currentPartition_ne_top G O K 0)]
    _ = _ := by ac_rfl

end
end PaperA.Relay.Current

namespace PaperA.Ising.StaticWinding

noncomputable section
open scoped Classical BigOperators ENNReal NNReal
open PaperA.FK PaperA.Ising PaperA.Relay.Current

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Physical couplings after deleting the cluster, on the same vertex
and edge types as the full graph. -/
def magneticExteriorCouplings (G : Graph V E) (K : E → ℝ≥0)
    (S : Finset (Option V)) (e : E) : ℝ≥0 :=
  if some (G.src e) ∈ S ∨ some (G.dst e) ∈ S then 0 else K e

/-- Fields are set to zero at the physical sites deleted with the cluster. -/
def magneticExteriorFields (b : V → ℝ≥0) (S : Finset (Option V)) (v : V) : ℝ≥0 :=
  if some v ∈ S then 0 else b v

omit [Fintype V] [Fintype E] in
theorem magneticExteriorCouplings_le (G : Graph V E) (K : E → ℝ≥0) (S : Finset (Option V)) (e : E) :
    magneticExteriorCouplings G K S e ≤ K e := by
  unfold magneticExteriorCouplings
  split <;> simp

omit [Fintype V] in
theorem magneticExteriorFields_le (b : V → ℝ≥0) (S : Finset (Option V)) (v : V) :
    magneticExteriorFields b S v ≤ b v := by
  unfold magneticExteriorFields
  split <;> simp

/-- An arbitrary lifted spin character in the exterior Gibbs law is the
ratio of the two restricted current partitions on the same exterior. -/
theorem magneticExteriorAverage_eq_currentRatio (G : Graph V E)
    (K : E → ℝ≥0) (b : V → ℝ≥0) (S : Finset (Option V)) (ghost : none ∉ S)
    (F : Bits V → ℝ) (a : Bits (Option V))
    (character : liftGhostObservable F = zeroFieldSpinCharacter a) :
    let H := fieldGhostGraph G
    let J := Sum.elim K b
    let O := componentExteriorEdges H S
    fieldIsingAverage G (fun e => magneticExteriorCouplings G K S e)
      (fun v => magneticExteriorFields b S v) F =
      (currentPartition H O J a).toReal / (currentPartition H O J 0).toReal := by
  intro H J O
  let K' := magneticExteriorCouplings G K S
  let b' := magneticExteriorFields b S
  have mask : couplingsOn O J = Sum.elim K' b' := by
    funext d
    cases d with
    | inl e =>
      have member : Sum.inl e ∈ O ↔ some (G.src e) ∉ S ∧ some (G.dst e) ∉ S :=
        mem_componentExteriorEdges H S (.inl e)
      by_cases source : some (G.src e) ∈ S <;> by_cases target : some (G.dst e) ∈ S <;>
        simp [couplingsOn,member,source,target,J,K',magneticExteriorCouplings]
    | inr v =>
      have member : Sum.inr v ∈ O ↔ some v ∉ S ∧ none ∉ S :=
        mem_componentExteriorEdges H S (.inr v)
      by_cases outside : some v ∉ S <;> simp [couplingsOn,member,outside,ghost,J,b',magneticExteriorFields]
  rw [currentPartition_eq_full_couplingsOn H O J a,currentPartition_eq_full_couplingsOn H O J 0,mask]
  exact fieldIsingAverage_eq_ghostCurrentRatio G K' b' F a character

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.NativeMagneticExteriorGibbs

-- P1 SOURCE PaperA.NativeMagneticExteriorPairMass block
/-
module

public import PaperA.NativeCurrentSusceptibilityPairBound

/-! Conditional correlations outside a prescribed current component.
The source pairs may repeat vertices. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Relay.Current

noncomputable section
open scoped Classical ENNReal NNReal
open PaperA.FK PaperA.Ising

variable {V E : Type*} [Fintype V] [Fintype E]

private theorem componentMass_eq_zero_of_root_absent (G : Graph V E) (K : E → ℝ≥0)
    (a b : Bits V) {S : Finset V} {o : V} (ho : o ∉ S) :
    totalCurrentEventMass G Finset.univ Finset.univ K a b
      (fun q => totalCurrentRootCluster G q o = S) = 0 := by
  unfold totalCurrentEventMass
  apply tsum_eq_zero_iff.mpr
  intro q
  apply ite_eq_right
  intro eq
  exact ho (eq ▸ (mem_totalCurrentRootCluster G q o o).mpr .refl)

/-- Correlation on the exterior graph, extended by zero to marked
sites in the deleted component. -/
def exteriorPairObservable (G : Graph V E) (K : E → ℝ≥0)
    (S : Finset V) (u v : V) : ℝ≥0∞ :=
  if u ∉ S ∧ v ∉ S then exteriorCurrentCorrelation G K S u v else 0

/-- Insert one source pair outside the marked component and keep the
first current's original source assignment. -/
theorem totalCurrentEventMass_pair_exterior_average (G : Graph V E) (K : E → ℝ≥0)
    (a : Bits V) (o u v : V) (eligible : Finset V → Prop) :
    totalCurrentEventMass G Finset.univ Finset.univ K a (twoSource u v)
      (fun q =>
        let S := totalCurrentRootCluster G q o
        eligible S ∧ u ∉ S ∧ v ∉ S) =
    ∑ S : Finset V,
      (if eligible S then totalCurrentEventMass G Finset.univ Finset.univ K a 0
        (fun q => totalCurrentRootCluster G q o = S) else 0) *
        exteriorPairObservable G K S u v := by
  rw [totalCurrentEventMass_sum_over_clusters G K a (twoSource u v) o
    (fun S => eligible S ∧ u ∉ S ∧ v ∉ S)]
  apply Finset.sum_congr rfl
  intro S _
  by_cases allowed : eligible S
  · by_cases outside : u ∉ S ∧ v ∉ S
    · rw [ite_eq_left ⟨allowed,outside⟩,ite_eq_left allowed,exteriorPairObservable,ite_eq_left outside]
      by_cases root : o ∈ S
      · exact totalCurrentRootCluster_insert_outside G S K a root outside.1 outside.2
      · rw [componentMass_eq_zero_of_root_absent G K a (twoSource u v) root,
          componentMass_eq_zero_of_root_absent G K a 0 root,zero_mul]
    · simp [allowed,outside,exteriorPairObservable]
  · simp [allowed]

/-- When inserting both exterior pairs, the same sourceless component
law weights the product of their exterior correlations. -/
theorem totalCurrentEventMass_two_pairs_exterior_average (G : Graph V E) (K : E → ℝ≥0)
    (o x y u v : V) :
    totalCurrentEventMass G Finset.univ Finset.univ K (twoSource x y) (twoSource u v)
      (fun q =>
        let S := totalCurrentRootCluster G q o
        (x ∉ S ∧ y ∉ S) ∧ u ∉ S ∧ v ∉ S) =
    ∑ S : Finset V,
      totalCurrentEventMass G Finset.univ Finset.univ K 0 0
        (fun q => totalCurrentRootCluster G q o = S) *
        exteriorPairObservable G K S x y * exteriorPairObservable G K S u v := by
  rw [totalCurrentEventMass_pair_exterior_average G K (twoSource x y) o u v
    (fun S => x ∉ S ∧ y ∉ S)]
  apply Finset.sum_congr rfl
  intro S _
  by_cases outside : x ∉ S ∧ y ∉ S
  · have exterior : exteriorPairObservable G K S x y = exteriorCurrentCorrelation G K S x y := by
      simp [exteriorPairObservable,outside]
    rw [ite_eq_left outside,exterior]
    have factor :
        totalCurrentEventMass G Finset.univ Finset.univ K (twoSource x y) 0
          (fun q => totalCurrentRootCluster G q o = S) =
        totalCurrentEventMass G Finset.univ Finset.univ K 0 0
          (fun q => totalCurrentRootCluster G q o = S) * exteriorCurrentCorrelation G K S x y := by
      by_cases root : o ∈ S
      · rw [totalCurrentEventMass_swap G K (twoSource x y) 0]
        exact totalCurrentRootCluster_insert_outside G S K 0 root outside.1 outside.2
      · rw [componentMass_eq_zero_of_root_absent G K (twoSource x y) 0 root,
          componentMass_eq_zero_of_root_absent G K 0 0 root,zero_mul]
    rw [factor]
  · simp [outside,exteriorPairObservable]

/-- A bound for the exterior factor can be pulled out after conditioning
on the marked component. -/
theorem totalCurrentEventMass_pair_exterior_le (G : Graph V E) (K : E → ℝ≥0)
    (a : Bits V) (o u v : V) (eligible : Finset V → Prop) (cap : ℝ≥0∞)
    (bound : ∀ S : Finset V, o ∈ S → exteriorPairObservable G K S u v ≤ cap) :
    totalCurrentEventMass G Finset.univ Finset.univ K a (twoSource u v)
      (fun q =>
        let S := totalCurrentRootCluster G q o
        eligible S ∧ u ∉ S ∧ v ∉ S) ≤
    totalCurrentEventMass G Finset.univ Finset.univ K a 0
      (fun q => eligible (totalCurrentRootCluster G q o)) * cap := by
  rw [totalCurrentEventMass_pair_exterior_average,totalCurrentEventMass_sum_over_clusters G K a 0 o eligible,
    Finset.sum_mul]
  apply Finset.sum_le_sum
  intro S _
  by_cases root : o ∈ S
  · exact mul_le_mul' le_rfl (bound S root)
  · simp [componentMass_eq_zero_of_root_absent G K a 0 root]

/-- Condition a source vector of any parity on the root component. The
exterior receives precisely the sources outside that component. -/
theorem totalCurrentEventMass_source_component_eq_sum (G : Graph V E) (K : E → ℝ≥0)
    (a : Bits V) (o : V) (eligible : Finset V → Prop) :
    totalCurrentEventMass G Finset.univ Finset.univ K a 0
      (fun q => eligible (totalCurrentRootCluster G q o)) =
    ∑ S : Finset V, if o ∈ S ∧ eligible S then
      let I := internalEdges G S
      let T := Finset.univ \ S
      let J := internalEdges G T
      totalCurrentEventMass G I I K (restrictSources S a) 0
        (fun q => totalCurrentRootCluster G q o = S) *
        (currentPartition G J K (restrictSources T a) * currentPartition G J K 0)
      else 0 := by
  rw [totalCurrentEventMass_sum_over_clusters G K a 0 o eligible]
  apply Finset.sum_congr rfl
  intro S _
  by_cases root : o ∈ S
  · by_cases permitted : eligible S
    · rw [ite_eq_left permitted,ite_eq_left ⟨root,permitted⟩]
      have zero (T : Finset V) : restrictSources T (0 : Bits V) = 0 := by
        funext v
        simp [restrictSources]
      simpa only [zero] using totalCurrentRootCluster_mass_factor G S K a 0 root
    · simp [permitted]
  · by_cases permitted : eligible S <;> simp [root,permitted,componentMass_eq_zero_of_root_absent G K a 0 root]

end
end PaperA.Relay.Current
-/
-- P1 END PaperA.NativeMagneticExteriorPairMass

-- P1 SOURCE PaperA.NativeMagneticExteriorResponseBound block
/-
module

public import PaperA.NativeMagneticGhostCurrent
public import PaperA.IsingFiniteGHS
public import PaperA.IsingFieldDiminishingBoundary

/-! Bounds on the site-bond covariance in an exterior Gibbs law.
The couplings and fields may be weakened independently at each edge
or site, including by setting them to zero on a deleted component. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.StaticWinding

noncomputable section
open scoped Classical BigOperators NNReal
open PaperA.FK PaperA.Ising PaperA.Relay.Current

variable {V E : Type*} [Fintype V] [Fintype E]

private theorem siteMean_eq_magnetization (G : Graph V E) (K : E → ℝ)
    (b : V → ℝ) (x : V) :
    fieldIsingAverage G K b (siteSpin x) = fieldIsingMagnetization G K b x 1 := by
  simp [fieldIsingAverage,fieldIsingMagnetization,siteSpin]

private theorem siteMean_zeroField (G : Graph V E) (K : E → ℝ) (x : V) :
    fieldIsingAverage G K (fun _ => 0) (siteSpin x) = 0 := by
  rw [siteMean_eq_magnetization]
  simpa only [fieldIsingMagnetization,fieldIsingPartition,fieldIsingWeight,fieldSpinScore,
    zero_mul,Finset.sum_const_zero,mul_zero,Real.exp_zero,mul_one] using
    fieldIsingMagnetization_zero G K (fun _ => 0) x

private theorem zeroField_siteCovariance_eq_correlation (G : Graph V E) (K : E → ℝ) (x y : V) :
    fieldIsingCovariance G K (fun _ => 0) (siteSpin x) (siteSpin y) = isingCorrelation G K x y := by
  unfold fieldIsingCovariance
  rw [siteMean_zeroField,zero_mul,sub_zero]
  simp [fieldIsingAverage,fieldIsingPartition,fieldIsingWeight,fieldSpinScore,
    siteSpin,isingCorrelation,← spinSign_add]

/-- Increasing the nonnegative field decreases the site covariance.
In particular its upper bound is the zero-field two-point function. -/
theorem fieldIsingCovariance_site_le_zeroField (G : Graph V E)
    (K : E → ℝ≥0) (b : V → ℝ≥0) (x y : V) :
    fieldIsingCovariance G (fun e => K e) (fun v => b v) (siteSpin x) (siteSpin y) ≤
      isingCorrelation G (fun e => K e) x y := by
  have ghs (F : V → ℝ) (nonneg : ∀ v, 0 ≤ F v) (u v w : V) :
      fieldTripleResponse G (fun e => K e) F u v w ≤ 0 := by
    rw [fieldTripleResponse_eq_centered]
    exact centeredSpin_triple_nonpos G (fun e => K e) (fun e => (K e).property) F nonneg u v w
  exact (fieldIsingCovariance_site_antitone_of_GHS G (fun e => K e) ghs
    (fun _ => 0) (fun v => b v) (fun _ => le_rfl) (fun v => (b v).property) x y).trans_eq
    (zeroField_siteCovariance_eq_correlation G _ x y)

private theorem tanh_of_nnreal_nonneg (a : ℝ≥0) : 0 ≤ Real.tanh (a : ℝ) := by
  rw [Real.tanh_eq]
  exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith only [a.property]))) (by positivity)

private theorem tanh_of_nnreal_mono {a b : ℝ≥0} (hab : a ≤ b) : Real.tanh (a : ℝ) ≤ Real.tanh (b : ℝ) := by
  apply (Real.artanh_le_artanh_iff
    ⟨Real.neg_one_lt_tanh _,Real.tanh_lt_one _⟩ ⟨Real.neg_one_lt_tanh _,Real.tanh_lt_one _⟩).mp
  simpa only [Real.artanh_tanh] using NNReal.coe_le_coe.mpr hab

theorem zeroFieldCorrelation_nonneg (G : Graph V E) (K : E → ℝ≥0) (x y : V) :
    0 ≤ isingCorrelation G (fun e => K e) x y := by
  rw [isingCorrelation_eq_source G (fun e => K e) (fun e => (K e).property)]
  exact sourceCorrelation_nonneg G _ (fun e => tanh_of_nnreal_nonneg (K e)) x y

theorem zeroFieldCorrelation_mono (G : Graph V E)
    (K J : E → ℝ≥0) (order : ∀ e, K e ≤ J e) (x y : V) :
    isingCorrelation G (fun e => K e) x y ≤ isingCorrelation G (fun e => J e) x y := by
  rw [isingCorrelation_eq_source G (fun e => K e) (fun e => (K e).property),
    isingCorrelation_eq_source G (fun e => J e) (fun e => (J e).property)]
  have bound := sourceCorrelationOn_mono G Finset.univ
    (fun e => tanh_of_nnreal_nonneg (K e)) (fun e => (Real.tanh_lt_one (J e)).le)
    (fun e => tanh_of_nnreal_mono (order e)) x y
  simpa only [sourceCorrelationOn_univ] using bound

private theorem siteMean_nonneg (G : Graph V E) (K : E → ℝ≥0) (b : V → ℝ≥0) (x : V) :
    0 ≤ fieldIsingAverage G (fun e => K e) (fun v => b v) (siteSpin x) := by
  have mono := fieldIsingAverage_site_mono G (fun e => K e) (fun e => (K e).property)
    (a := fun _ => 0) (b := fun v => b v) (fun v => (b v).property) x
  rwa [siteMean_zeroField] at mono

theorem siteMean_mono_bond_field (G : Graph V E)
    (K J : E → ℝ≥0) (b c : V → ℝ≥0) (bonds : ∀ e, K e ≤ J e)
    (fields : ∀ v, b v ≤ c v) (x : V) :
    fieldIsingAverage G (fun e => K e) (fun v => b v) (siteSpin x) ≤
      fieldIsingAverage G (fun e => J e) (fun v => c v) (siteSpin x) := by
  let i : G.Embedding G :=
    { vertex := (Equiv.refl V).toEmbedding
      edge := (Equiv.refl E).toEmbedding
      src_eq := fun _ => rfl
      dst_eq := fun _ => rfl }
  rw [siteMean_eq_magnetization,siteMean_eq_magnetization]
  exact field_magnetization_le_of_embedding i (fun e => (K e).property) (fun e => (J e).property)
    (fun v => (b v).property) (fun v => (c v).property) (fun e => NNReal.coe_le_coe.mpr (bonds e))
    (fun v => NNReal.coe_le_coe.mpr (fields v)) x

/-- The exterior site-bond term is bounded by the original positive-field
magnetizations and the original zero-field two-point functions. -/
theorem fieldIsingCovariance_site_bond_le_of_weakened_weights (G : Graph V E)
    (K J : E → ℝ≥0) (b c : V → ℝ≥0) (bonds : ∀ e, K e ≤ J e)
    (fields : ∀ v, b v ≤ c v) (x : V) (e : E) :
    fieldIsingCovariance G (fun f => K f) (fun v => b v) (siteSpin x) (bondSpin G e) ≤
      isingCorrelation G (fun f => J f) x (G.src e) *
        fieldIsingAverage G (fun f => J f) (fun v => c v) (siteSpin (G.dst e)) +
      isingCorrelation G (fun f => J f) x (G.dst e) *
        fieldIsingAverage G (fun f => J f) (fun v => c v) (siteSpin (G.src e)) := by
  have bound := fieldIsingCovariance_bond_le_of_nonneg G (fun f => K f) (fun f => (K f).property)
    (fun v => b v) (fun v => (b v).property) x e
  refine bound.trans (add_le_add ?_ ?_)
  all_goals
    apply mul_le_mul
    · exact (fieldIsingCovariance_site_le_zeroField G K b x _).trans (zeroFieldCorrelation_mono G K J bonds x _)
    · exact siteMean_mono_bond_field G K J b c bonds fields _
    · exact siteMean_nonneg G K b _
    · exact zeroFieldCorrelation_nonneg G J x _

/-- The product subtraction uses the bond mean from the full model.
Replacing it by the exterior mean can only increase the expression. -/
theorem fieldIsingExteriorSiteBondDifference_le (G : Graph V E)
    (K J : E → ℝ≥0) (b c : V → ℝ≥0) (bonds : ∀ e, K e ≤ J e)
    (fields : ∀ v, b v ≤ c v) (x : V) (e : E) :
    fieldIsingAverage G (fun f => K f) (fun v => b v) (fun σ => siteSpin x σ * bondSpin G e σ) -
        fieldIsingAverage G (fun f => K f) (fun v => b v) (siteSpin x) *
          fieldIsingAverage G (fun f => J f) (fun v => c v) (bondSpin G e) ≤
      isingCorrelation G (fun f => J f) x (G.src e) *
        fieldIsingAverage G (fun f => J f) (fun v => c v) (siteSpin (G.dst e)) +
      isingCorrelation G (fun f => J f) x (G.dst e) *
        fieldIsingAverage G (fun f => J f) (fun v => c v) (siteSpin (G.src e)) := by
  have bondMean :
      fieldIsingAverage G (fun f => K f) (fun v => b v) (bondSpin G e) ≤
        fieldIsingAverage G (fun f => J f) (fun v => c v) (bondSpin G e) := by
    rw [fieldIsingAverage_bond_eq_ghostCorrelation,fieldIsingAverage_bond_eq_ghostCorrelation]
    apply zeroFieldCorrelation_mono (fieldGhostGraph G) (Sum.elim K b) (Sum.elim J c)
    intro f
    cases f with
    | inl f => exact bonds f
    | inr v => exact fields v
  refine le_trans ?_ (fieldIsingCovariance_site_bond_le_of_weakened_weights G K J b c bonds fields x e)
  unfold fieldIsingCovariance
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left bondMean (siteMean_nonneg G K b x)) _

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.NativeMagneticExteriorResponseBound

-- P1 SOURCE PaperA.NativeMagneticGhostClusterResponse block
/-
module

public import PaperA.NativeMagneticGhostCurrent
public import PaperA.NativeMagneticResponseConcavity
public import PaperA.NativeTorusSusceptibilityCrossPairs

/-! The truncated three-site response through the two exterior
magnetizations left after the ghost-disconnected cluster is removed. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.StaticWinding

noncomputable section
open scoped Classical BigOperators NNReal ENNReal
open PaperA.FK PaperA.Ising PaperA.Relay.Current

variable {V E : Type*} [Fintype V] [Fintype E]

private theorem crossPair_exterior_at_pair (G : Graph V E) (K : E → ℝ≥0)
    (x y z g : V) :
    totalCurrentEventMass G Finset.univ Finset.univ K (twoSource x y) (twoSource z g)
      (fun q => ¬ Reach G (commonPositive q Finset.univ Finset.univ) y g) =
    crossPairExteriorMass G K x z y g := by
  have equivalent :
      totalCurrentEventMass G Finset.univ Finset.univ K (twoSource x y) (twoSource z g)
        (fun q => ¬ Reach G (commonPositive q Finset.univ Finset.univ) y g) =
      totalCurrentEventMass G Finset.univ Finset.univ K (twoSource x y) (twoSource z g)
        (fun q => ¬ Reach G (commonPositive q Finset.univ Finset.univ) x z) := by
    unfold totalCurrentEventMass
    rw [totalMass_eq_pair_tsum,totalMass_eq_pair_tsum]
    apply tsum_congr
    intro p
    let H := commonPositive (pairTotal p) (Finset.univ : Finset E) Finset.univ
    have zg : Reach G H z g := currentPair_blue_sources_connected G Finset.univ (twoSource x y) z g p
    have swap : pairTotal (p.2,p.1) = pairTotal p := funext fun _ => Nat.add_comm _ _
    have xy : Reach G H x y := by
      have conn := currentPair_blue_sources_connected G Finset.univ (twoSource z g) x y (p.2,p.1)
      rwa [swap] at conn
    have same : Reach G H y g ↔ Reach G H x z := by
      rw [← componentOf_eq_iff_reach] at xy zg
      simp only [← componentOf_eq_iff_reach,xy,zg]
    by_cases h : Reach G H x z
    · have h' := same.mpr h
      simp only [H] at h h'
      simp [h,h']
    · have h' : ¬ Reach G H y g := fun p => h (same.mp p)
      simp only [H] at h h'
      simp [h,h']
  rw [equivalent,totalCurrent_crossPair_disconnected_eq_sum_outside]
  rfl

private theorem eventMass_ne_top (G : Graph V E) (K : E → ℝ≥0) (a b : Bits V)
    (A : (E → ℕ) → Prop) : totalCurrentEventMass G Finset.univ Finset.univ K a b A ≠ ⊤ := by
  have bound : totalCurrentEventMass G Finset.univ Finset.univ K a b A ≤
      totalCurrentEventMass G Finset.univ Finset.univ K a b (fun _ => True) := by
    unfold totalCurrentEventMass
    apply tsum_le_tsum
    intro q
    by_cases h : A q <;> simp [h]
  rw [totalCurrentEventMass_true] at bound
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (currentPartition_ne_top _ _ _ _)
    (currentPartition_ne_top _ _ _ _)) bound

private theorem exteriorMass_ne_top (G : Graph V E) (K : E → ℝ≥0) (x y z g : V) :
    crossPairExteriorMass G K x z y g ≠ ⊤ := by
  rw [← crossPair_exterior_at_pair G K x y z g]
  exact eventMass_ne_top _ _ _ _ _

private theorem exterior_terms (G : Graph V E) (K : E → ℝ≥0) (x z y g : V) :
    totalCurrentEventMass G Finset.univ Finset.univ K (twoSource x z + twoSource y g) 0
      (fun q => ¬ Reach G (commonPositive q Finset.univ Finset.univ) y g) =
    crossPairExteriorMass G K x z y g + crossPairExteriorMass G K z x y g := by
  rw [fourSource_disconnectedMass_eq_crossPairMasses,
    totalCurrentEventMass_swap G K (twoSource z g) (twoSource x y),
    crossPair_exterior_at_pair]
  exact congrArg (crossPairExteriorMass G K x z y g + ·) (crossPair_exterior_at_pair G K z y x g)

/-- In the ghost field, the negative three-site cumulant is the
sum of the two differences between a full and an exterior moment. -/
theorem neg_fieldTripleResponse_eq_ghostExterior (G : Graph V E)
    (K : E → ℝ≥0) (b : V → ℝ≥0) (x z y : V) :
    let H := fieldGhostGraph G
    let J := Sum.elim K b
    let μ := fieldIsingAverage G (fun e => K e) (fun v => b v)
    let C a c := fieldIsingCovariance G (fun e => K e) (fun v => b v) (siteSpin a) (siteSpin c)
    let Z := ((currentPartition H Finset.univ J 0).toReal)^2
    Neg.neg (fieldTripleResponse G (fun e => K e) (fun v => b v) x z y) =
      (C x y * μ (siteSpin z) - (crossPairExteriorMass H J (some x) (some z) (some y) none).toReal / Z) +
      (C z y * μ (siteSpin x) - (crossPairExteriorMass H J (some z) (some x) (some y) none).toReal / Z) := by
  intro H J μ C Z
  unfold fieldTripleResponse
  rw [fieldIsingCovariance_siteProduct_site_eq_ghostDisconnectedMass,exterior_terms,
    ENNReal.toReal_add (exteriorMass_ne_top _ _ _ _ _ _) (exteriorMass_ne_top _ _ _ _ _ _),add_div]
  change -(_ / Z + _ / Z - C x y * μ (siteSpin z) - μ (siteSpin x) * C z y) = _
  ring

private theorem crossPair_exterior_at_pair_symm (G : Graph V E) (K : E → ℝ≥0)
    (x y z g : V) :
    crossPairExteriorMass G K x z y g = crossPairExteriorMass G K y z x g := by
  rw [← crossPair_exterior_at_pair G K x y z g,← crossPair_exterior_at_pair G K y x z g,
    show twoSource y x = twoSource x y from add_comm _ _]
  unfold totalCurrentEventMass
  rw [totalMass_eq_pair_tsum,totalMass_eq_pair_tsum]
  apply tsum_congr
  intro p
  let H := commonPositive (pairTotal p) (Finset.univ : Finset E) Finset.univ
  have swap : pairTotal (p.2,p.1) = pairTotal p := funext fun _ => Nat.add_comm _ _
  have xy : Reach G H x y := by
    have conn := currentPair_blue_sources_connected G Finset.univ (twoSource z g) x y (p.2,p.1)
    rwa [swap] at conn
  have same : Reach G H y g ↔ Reach G H x g := by
    rw [← componentOf_eq_iff_reach] at xy
    simp only [← componentOf_eq_iff_reach,xy]
  by_cases h : Reach G H x g
  · have h' := same.mpr h
    simp only [H] at h h'
    simp [h,h']
  · have h' : ¬ Reach G H y g := fun p => h (same.mp p)
    simp only [H] at h h'
    simp [h,h']

/-- The magnetic covariance times the full magnetization, minus the
current mass weighted by the magnetization exterior to its cluster. -/
def magneticClusterMagnetizationLoss (G : Graph V E)
    (K : E → ℝ≥0) (b : V → ℝ≥0) (x y z : V) : ℝ :=
  let H := fieldGhostGraph G
  let J := Sum.elim K b
  fieldIsingCovariance G (fun e => K e) (fun v => b v) (siteSpin x) (siteSpin y) *
    fieldIsingAverage G (fun e => K e) (fun v => b v) (siteSpin z) -
    (crossPairExteriorMass H J (some x) (some z) (some y) none).toReal /
      ((currentPartition H Finset.univ J 0).toReal)^2

private theorem magneticClusterMagnetizationLoss_symm (G : Graph V E)
    (K : E → ℝ≥0) (b : V → ℝ≥0) (x y z : V) :
    magneticClusterMagnetizationLoss G K b x y z = magneticClusterMagnetizationLoss G K b y x z := by
  dsimp only [magneticClusterMagnetizationLoss]
  rw [crossPair_exterior_at_pair_symm]
  have pair : (fun s => siteSpin x s * siteSpin y s) = fun s => siteSpin y s * siteSpin x s :=
    funext fun _ => mul_comm _ _
  unfold fieldIsingCovariance
  rw [pair,mul_comm (fieldIsingAverage G (fun e => ↑(K e)) (fun v => ↑(b v)) (siteSpin x))]

theorem neg_fieldTripleResponse_eq_two_magneticClusterLoss (G : Graph V E)
    (K : E → ℝ≥0) (b : V → ℝ≥0) (x z y : V) :
    -fieldTripleResponse G (fun e => K e) (fun v => b v) x z y =
      2 * magneticClusterMagnetizationLoss G K b x y z := by
  let T := fieldTripleResponse G (fun e => K e) (fun v => b v)
  let A := magneticClusterMagnetizationLoss G K b
  have split (p q r : V) : -T p q r = A p r q + A q r p :=
    neg_fieldTripleResponse_eq_ghostExterior G K b p q r
  have symmetry (p q r : V) : A p q r = A q p r :=
    magneticClusterMagnetizationLoss_symm G K b p q r
  have rightSwap : T x z y = T x y z := by
    unfold T
    simp only [fieldTripleResponse_eq_centered]
    congr 1
    funext σ
    ring
  have leftCycle : T x z y = T z y x := by
    unfold T
    simp only [fieldTripleResponse_eq_centered]
    congr 1
    funext σ
    ring
  have first := split x z y
  have second := split x y z
  have third := split z y x
  rw [← rightSwap,symmetry y z x] at second
  rw [← leftCycle,symmetry z x y,symmetry y x z] at third
  linarith only [first,second,third]

theorem neg_deriv2_uniformFieldMagnetization_eq_two_magneticClusterLoss_sum (G : Graph V E)
    (K : E → ℝ≥0) (x : V) (t : ℝ≥0) :
    -deriv (deriv (uniformFieldMagnetization G (fun e => K e) x)) (t : ℝ) =
      2 * ∑ y, ∑ z, magneticClusterMagnetizationLoss G K (fun _ => t) x y z := by
  simp only [deriv2_uniformFieldMagnetization_eq_tripleResponse,← Finset.sum_neg_distrib,
    Finset.mul_sum]
  calc
    _ = ∑ y, ∑ z, -fieldTripleResponse G (fun e => K e) (fun _ => t) x z y := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun z _ =>
      neg_fieldTripleResponse_eq_two_magneticClusterLoss G K (fun _ => t) x z y))

/-- The site magnetization in the complement of the deleted cluster. -/
def magneticClusterExteriorMagnetization (G : Graph V E)
    (K : E → ℝ≥0) (b : V → ℝ≥0) (S : Finset (Option V)) (z : V) : ℝ :=
  if some z ∈ S then 0 else
    sourceCorrelationOn (fieldGhostGraph G) (fun e => Real.tanh (Sum.elim K b e : ℝ≥0))
      (internalEdges (fieldGhostGraph G) (Finset.univ \ S)) (some z) none

set_option maxHeartbeats 600000 in
theorem magneticClusterMagnetizationLoss_eq_sum (G : Graph V E)
    (K : E → ℝ≥0) (b : V → ℝ≥0) (x y z : V) :
    let H := fieldGhostGraph G
    let J := Sum.elim K b
    let Z := ((currentPartition H Finset.univ J 0).toReal)^2
    magneticClusterMagnetizationLoss G K b x y z =
      (∑ S : Finset (Option V), if some x ∈ S ∧ none ∉ S then
        (totalCurrentEventMass H Finset.univ Finset.univ J (twoSource (some x) (some y)) 0
          (fun q => totalCurrentRootCluster H q (some x) = S)).toReal *
            (fieldIsingAverage G (fun e => K e) (fun v => b v) (siteSpin z) -
              magneticClusterExteriorMagnetization G K b S z)
        else 0) / Z := by
  intro H J Z
  let W (S : Finset (Option V)) :=
    totalCurrentEventMass H Finset.univ Finset.univ J (twoSource (some x) (some y)) 0
      (fun q => totalCurrentRootCluster H q (some x) = S)
  let eligible (S : Finset (Option V)) := some x ∈ S ∧ none ∉ S
  let μ := fieldIsingAverage G (fun e => K e) (fun v => b v)
  let ext := magneticClusterExteriorMagnetization G K b
  have finite (S : Finset (Option V)) : W S ≠ ⊤ := eventMass_ne_top _ _ _ _ _
  have cov :
      fieldIsingCovariance G (fun e => K e) (fun v => b v) (siteSpin x) (siteSpin y) =
        (∑ S, if eligible S then (W S).toReal else 0) / Z := by
    letI (S : Finset (Option V)) : Decidable (eligible S) := Classical.propDecidable _
    have order :
        fieldIsingCovariance G (fun e => K e) (fun v => b v) (siteSpin x) (siteSpin y) =
        fieldIsingCovariance G (fun e => K e) (fun v => b v) (siteSpin y) (siteSpin x) := by
      unfold fieldIsingCovariance
      congr 1
      · congr 1
        funext σ
        exact mul_comm _ _
      · exact mul_comm _ _
    have event : (fun q => ¬ Reach H (commonPositive q Finset.univ Finset.univ) (some x) none) =
        fun q => eligible (totalCurrentRootCluster H q (some x)) := by
      funext q
      apply propext
      have self : Reach H (commonPositive q Finset.univ Finset.univ) (some x) (some x) := .refl
      simp [eligible,mem_totalCurrentRootCluster,self]
    rw [order,fieldIsingCovariance_site_eq_ghostDisconnectedMass]
    change (totalCurrentEventMass H _ _ J (twoSource (some y) (some x)) 0
      (fun q => ¬ Reach H (commonPositive q Finset.univ Finset.univ) (some x) none)).toReal / Z = _
    rw [event,show twoSource (some y) (some x) = twoSource (some x) (some y) from add_comm _ _,
      totalCurrentEventMass_sum_over_clusters]
    change (∑ S, if eligible S then W S else 0).toReal / Z = _
    have termsFinite (S : Finset (Option V)) (_ : S ∈ Finset.univ) :
        (if eligible S then W S else 0) ≠ ⊤ := by split <;> simp [finite]
    rw [ENNReal.toReal_sum termsFinite]
    congr 1
    apply Finset.sum_congr rfl
    intro S _
    by_cases h : eligible S <;> simp [h]
  have outside : (crossPairExteriorMass H J (some x) (some z) (some y) none).toReal =
      ∑ S, if eligible S then (W S).toReal * ext S z else 0 := by
    let g (S : Finset (Option V)) :=
      sourceCorrelationOn H (fun e => Real.tanh (J e)) (internalEdges H (Finset.univ \ S)) (some z) none
    have g0 (S : Finset (Option V)) : 0 ≤ g S := by
      apply sourceCorrelationOn_nonneg
      intro e
      exact (maskedTanh_nonneg Finset.univ J e).trans_eq (ite_eq_left (Finset.mem_univ e))
    let contribution (S : Finset (Option V)) :=
      if some x ∈ S ∧ some z ∉ S ∧ none ∉ S then W S * ENNReal.ofReal (g S) else 0
    have termsFinite (S : Finset (Option V)) (_ : S ∈ Finset.univ) : contribution S ≠ ⊤ := by
      by_cases good : some x ∈ S ∧ some z ∉ S ∧ none ∉ S
      · have check : W S * ENNReal.ofReal (g S) ≠ ⊤ :=
          ENNReal.mul_ne_top (finite S) ENNReal.ofReal_ne_top
        simpa [contribution,good] using check
      · simp [contribution,good]
    have sum : crossPairExteriorMass H J (some x) (some z) (some y) none = ∑ S, contribution S := by
      unfold crossPairExteriorMass
      apply Finset.sum_congr rfl
      intro S _
      by_cases good : some x ∈ S ∧ some z ∉ S ∧ none ∉ S
      · simp only [contribution,ite_eq_left good,W,g]
        congr 5
        exact congrArg (fun d : DecidableEq (Option V) => @Finset.instSDiff (Option V) d)
          (Subsingleton.elim _ _)
      · simp only [contribution,ite_eq_right good]
    rw [sum,ENNReal.toReal_sum termsFinite]
    apply Finset.sum_congr rfl
    intro S _
    have extEq : ext S z = if some z ∈ S then 0 else g S := rfl
    rw [extEq]
    by_cases hx : some x ∈ S <;> by_cases hg : none ∈ S <;> by_cases hz : some z ∈ S <;>
      simp [contribution,eligible,hx,hg,hz,ENNReal.toReal_mul,g0]
  change _ = (∑ S, if eligible S then (W S).toReal*(μ (siteSpin z)-ext S z) else 0)/Z
  dsimp only [magneticClusterMagnetizationLoss]
  change fieldIsingCovariance G _ _ (siteSpin x) (siteSpin y) * μ (siteSpin z) -
    (crossPairExteriorMass H J (some x) (some z) (some y) none).toReal / Z = _
  rw [cov,outside,div_mul_eq_mul_div,← sub_div,Finset.sum_mul,← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro S _
  by_cases h : eligible S <;> simp [h,mul_sub]

/-- Weakening only bonds incident to the deleted cluster lowers the
magnetization by at most the loss from deleting the whole cluster. -/
theorem magneticClusterExteriorMagnetization_le_weakenedBonds (G : Graph V E)
    (K K' : E → ℝ≥0) (b : V → ℝ≥0) (S : Finset (Option V)) (z : V)
    (keep : ∀ e, some (G.src e) ∉ S → some (G.dst e) ∉ S → K e ≤ K' e) :
    magneticClusterExteriorMagnetization G K b S z ≤
      fieldIsingAverage G (fun e => K' e) (fun v => b v) (siteSpin z) := by
  let exterior : Finset (Option V) := Finset.univ \ S
  have outsideMembers (v : Option V) (hv : v ∈ exterior) : v ∉ S :=
    (Finset.mem_sdiff.mp hv).2
  let _ : DecidableEq (Option V) := Classical.decEq _
  let H := fieldGhostGraph G
  let A := internalEdges H exterior
  let J := Sum.elim K b
  let J' := Sum.elim K' b
  let a (e : E ⊕ V) := Real.tanh (J e)
  let a' (e : E ⊕ V) := Real.tanh (J' e)
  have coupling : (fun e => (J' e : ℝ)) = Sum.elim (fun e => (K' e : ℝ)) (fun v => (b v : ℝ)) := by
    funext e
    cases e <;> rfl
  have avg :
      fieldIsingAverage G (fun e => K' e) (fun v => b v) (siteSpin z) =
        sourceCorrelation H a' (some z) none := by
    have same : fieldIsingMagnetization G (fun e => K' e) (fun v => b v) z 1 =
        fieldIsingAverage G (fun e => K' e) (fun v => b v) (siteSpin z) := by
      simp [fieldIsingMagnetization,fieldIsingAverage,siteSpin]
    rw [← same,magnetization_eq_ghost,← coupling]
    exact isingCorrelation_eq_source H (fun e => J' e) (fun e => (J' e).property) (some z) none
  have a'0 (e : E ⊕ V) : 0 ≤ a' e :=
    (maskedTanh_nonneg Finset.univ J' e).trans_eq (ite_eq_left (Finset.mem_univ e))
  rw [avg]
  by_cases hz : some z ∈ S
  · simp only [magneticClusterExteriorMagnetization,hz,ite_true]
    exact sourceCorrelation_nonneg H a' a'0 (some z) none
  · simp only [magneticClusterExteriorMagnetization,hz,ite_false]
    let restricted := maskedTanh A J
    have restricted0 (e : E ⊕ V) : 0 ≤ restricted e := maskedTanh_nonneg A J e
    have activities (e : E ⊕ V) : restricted e ≤ a' e := by
      by_cases inside : e ∈ A
      · have retained : J e ≤ J' e := by
          cases e with
          | inl f =>
            have endpoints := (Finset.mem_filter.mp inside).2
            exact keep f (outsideMembers _ endpoints.1) (outsideMembers _ endpoints.2)
          | inr _ => exact le_rfl
        have mono : a e ≤ a' e := by
          apply (Real.artanh_le_artanh_iff
            ⟨Real.neg_one_lt_tanh _,Real.tanh_lt_one _⟩
            ⟨Real.neg_one_lt_tanh _,Real.tanh_lt_one _⟩).mp
          simpa only [a,a',Real.artanh_tanh] using NNReal.coe_le_coe.mpr retained
        simpa only [restricted,maskedTanh,inside,ite_true,a] using mono
      · simpa only [restricted,maskedTanh,inside,ite_false] using a'0 e
    have bound := sourceCorrelationOn_mono H Finset.univ restricted0
      (fun e => (Real.tanh_lt_one (J' e)).le) activities (some z) none
    let _ : DecidableEq (E ⊕ V) := Classical.decEq _
    have weights : (fun e => if e ∈ A then a e else 0) = restricted := by
      funext e
      by_cases h : e ∈ A <;> simp only [restricted,maskedTanh,a,h,ite_true,ite_false]
    have source : sourceCorrelation H restricted (some z) none = sourceCorrelationOn H a A (some z) none := by
      simp only [sourceCorrelation,sourceCorrelationOn,sourceSumOn_eq_zero_extension]
      exact congrArg (fun c => sourceSum H c (twoSource (some z) none) / sourceSum H c 0) weights.symm
    rw [sourceCorrelationOn_univ,sourceCorrelationOn_univ,source] at bound
    simpa only [H,A,a,a',J,J',exterior] using bound

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.NativeMagneticGhostClusterResponse

-- P1 SOURCE PaperA.NativeMagneticGhostCurrent block
/-
module

public import PaperA.NativeProtectionGhostBoundary
public import PaperA.NativeTorusSusceptibilityCurrentResponse

/-! Positive-field site covariance on the same
ghost-augmented graph, in terms of disconnected double currents. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.StaticWinding

noncomputable section
open scoped Classical BigOperators NNReal ENNReal
open PaperA.FK PaperA.Ising PaperA.Relay.Current

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Lift a spin observable to spins relative to the ghost orientation. -/
def liftGhostObservable (F : Bits V → ℝ) (s : Bits (Option V)) : ℝ :=
  F (fun v => s (some v)+s none)

private theorem zeroFieldAverage_liftGhostObservable (G : Graph V E) (K : E → ℝ)
    (b : V → ℝ) (F : Bits V → ℝ) :
    fieldIsingAverage (fieldGhostGraph G) (Sum.elim K b) (fun _ => 0) (liftGhostObservable F) =
      fieldIsingAverage G K b F := by
  let _ : DecidableEq (Option V) := Classical.decEq _
  have zeroWeight (s : Bits (Option V)) :
      fieldIsingWeight (fieldGhostGraph G) (Sum.elim K b) (fun _ => 0) 1 s =
        isingWeight (fieldGhostGraph G) (Sum.elim K b) s := by
    simp [fieldIsingWeight,fieldSpinScore]
  have lift (p : Bit × Bits V) : liftGhostObservable F (ghostSpinEquiv V p) = F p.2 := by
    apply congrArg F
    exact congrArg Prod.snd ((ghostSpinEquiv V).symm_apply_apply p)
  let H := fieldGhostGraph G
  let J := Sum.elim K b
  let W := fieldIsingWeight G K b 1
  have num : (∑ s : Bits (Option V), liftGhostObservable F s * isingWeight H J s) =
      Fintype.card Bit * ∑ s : Bits V, F s * W s := by
    rw [← Equiv.sum_comp (ghostSpinEquiv V) (fun s => liftGhostObservable F s * isingWeight H J s),
      Fintype.sum_prod_type]
    simp only [lift,H,J,ghost_weight,W,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have den : (∑ s : Bits (Option V), isingWeight H J s) =
      Fintype.card Bit * ∑ s : Bits V, W s := by
    rw [← Equiv.sum_comp (ghostSpinEquiv V) (isingWeight H J),Fintype.sum_prod_type]
    simp only [H,J,ghost_weight,W,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  unfold fieldIsingAverage fieldIsingPartition
  simp_rw [zeroWeight]
  change (∑ s, liftGhostObservable F s * isingWeight H J s) / (∑ s, isingWeight H J s) = _
  rw [num,den]
  exact mul_div_mul_left _ _ (by positivity : (Fintype.card Bit : ℝ) ≠ 0)

theorem liftGhostObservable_site_eq_character (u : V) :
    liftGhostObservable (siteSpin u) = zeroFieldSpinCharacter (twoSource (some u) none) := by
  let _ : DecidableEq (Option V) := Classical.decEq _
  funext s
  change spinSign (s (some u)+s none) = spinSign (dotProduct (twoSource (some u) none) s)
  unfold twoSource
  rw [add_dotProduct,single_dotProduct,single_dotProduct,one_mul,one_mul]

/-- The spin character seen after the ghost lift gives the exact
current partition ratio for the physical Gibbs expectation. -/
theorem fieldIsingAverage_eq_ghostCurrentRatio (G : Graph V E)
    (K : E → ℝ≥0) (b : V → ℝ≥0) (F : Bits V → ℝ) (a : Bits (Option V))
    (character : liftGhostObservable F = zeroFieldSpinCharacter a) :
    let H := fieldGhostGraph G
    let J := Sum.elim K b
    fieldIsingAverage G (fun e => K e) (fun v => b v) F =
      (currentPartition H Finset.univ J a).toReal / (currentPartition H Finset.univ J 0).toReal := by
  intro H J
  have coe : (fun e => (J e : ℝ)) = Sum.elim (fun e => (K e : ℝ)) (fun v => (b v : ℝ)) := by
    funext e
    cases e <;> rfl
  rw [← zeroFieldAverage_liftGhostObservable G,← coe,character]
  exact zeroFieldAverage_eq_currentRatio H J a

omit [Fintype V] [Fintype E] in
private theorem liftGhostObservable_site_eq_bond (G : Graph V E) (v : V) :
    liftGhostObservable (siteSpin v) = bondSpin (fieldGhostGraph G) (.inr v) := rfl

private theorem zeroFieldCovariance_liftGhostObservable (G : Graph V E) (K : E → ℝ)
    (b : V → ℝ) (F Q : Bits V → ℝ) :
    fieldIsingCovariance (fieldGhostGraph G) (Sum.elim K b) (fun _ => 0)
      (liftGhostObservable F) (liftGhostObservable Q) =
    fieldIsingCovariance G K b F Q := by
  unfold fieldIsingCovariance
  change fieldIsingAverage _ _ _ (liftGhostObservable (fun s => F s * Q s)) -
    fieldIsingAverage _ _ _ (liftGhostObservable F) * fieldIsingAverage _ _ _ (liftGhostObservable Q) = _
  simp only [zeroFieldAverage_liftGhostObservable]

/-- Current formula for the covariance with a site, when the other
observable lifts to a spin character on the ghost graph. -/
theorem fieldIsingCovariance_character_site_eq_ghostDisconnectedMass (G : Graph V E)
    (K : E → ℝ≥0) (b : V → ℝ≥0) (F : Bits V → ℝ) (a : Bits (Option V)) (x : V)
    (character : liftGhostObservable F = zeroFieldSpinCharacter a) :
    let H := fieldGhostGraph G
    let J := Sum.elim K b
    fieldIsingCovariance G (fun e => K e) (fun v => b v) F (siteSpin x) =
      (totalCurrentEventMass H Finset.univ Finset.univ J (a + twoSource (some x) none) 0
        (fun q => ¬ Reach H (commonPositive q Finset.univ Finset.univ) (some x) none)).toReal /
        ((currentPartition H Finset.univ J 0).toReal)^2 := by
  intro H J
  have coe : (fun e => (J e : ℝ)) = Sum.elim (fun e => (K e : ℝ)) (fun v => (b v : ℝ)) := by
    funext e
    cases e <;> rfl
  rw [← zeroFieldCovariance_liftGhostObservable G,← coe,character,liftGhostObservable_site_eq_bond G x]
  exact zeroField_sourceBondCovariance_eq_disconnectedMass H J a (.inr x)

/-- The magnetic covariance is the mass of currents whose indicated site
does not reach the ghost. All source data and weights are on the same graph. -/
theorem fieldIsingCovariance_site_eq_ghostDisconnectedMass (G : Graph V E)
    (K : E → ℝ≥0) (b : V → ℝ≥0) (u v : V) :
    let H := fieldGhostGraph G
    let J := Sum.elim K b
    fieldIsingCovariance G (fun e => K e) (fun x => b x) (siteSpin u) (siteSpin v) =
      (totalCurrentEventMass H Finset.univ Finset.univ J (twoSource (some u) (some v)) 0
        (fun q => ¬ Reach H (commonPositive q Finset.univ Finset.univ) (some v) none)).toReal /
        ((currentPartition H Finset.univ J 0).toReal)^2 := by
  intro H J
  have coe : (fun e => (J e : ℝ)) = Sum.elim (fun e => (K e : ℝ)) (fun x => (b x : ℝ)) := by
    funext e
    cases e <;> rfl
  have cov :
      fieldIsingCovariance H (fun e => J e) (fun _ => 0)
        (liftGhostObservable (siteSpin u)) (liftGhostObservable (siteSpin v)) =
      fieldIsingCovariance G (fun e => K e) (fun x => b x) (siteSpin u) (siteSpin v) := by
    rw [coe]
    exact zeroFieldCovariance_liftGhostObservable G _ _ _ _
  rw [← cov,liftGhostObservable_site_eq_character u,liftGhostObservable_site_eq_bond G v]
  have source :
      twoSource (some u) none + twoSource (some v) none = twoSource (some u) (some v) := by
    unfold twoSource
    rw [add_add_add_comm,ZModModule.add_self,add_zero]
  simpa only [H,fieldGhostGraph,Sum.elim_inr,source] using
    zeroField_spinBondCovariance_eq_disconnectedMass H J (some u) none (.inr v)

omit [Fintype V] [Fintype E] in
private theorem liftGhostObservable_bond (G : Graph V E) (e : E) :
    liftGhostObservable (bondSpin G e) = bondSpin (fieldGhostGraph G) (.inl e) := by
  funext s
  change spinSign ((s (some (G.src e))+s none)+(s (some (G.dst e))+s none)) =
    spinSign (s (some (G.src e))+s (some (G.dst e)))
  rw [add_add_add_comm,ZModModule.add_self,add_zero]

theorem fieldIsingCovariance_site_bond_nonneg (G : Graph V E)
    (K : E → ℝ≥0) (b : V → ℝ≥0) (u : V) (e : E) :
    0 ≤ fieldIsingCovariance G (fun f => K f) (fun x => b x) (siteSpin u) (bondSpin G e) := by
  let H := fieldGhostGraph G
  let J := Sum.elim K b
  have coe : (fun f => (J f : ℝ)) = Sum.elim (fun f => (K f : ℝ)) (fun x => (b x : ℝ)) := by
    funext f
    cases f <;> rfl
  rw [← zeroFieldCovariance_liftGhostObservable G,← coe,liftGhostObservable_site_eq_character,
    liftGhostObservable_bond,zeroField_spinBondCovariance_eq_disconnectedMass]
  positivity

theorem fieldIsingAverage_bond_eq_ghostCorrelation (G : Graph V E)
    (K : E → ℝ≥0) (b : V → ℝ≥0) (e : E) :
    fieldIsingAverage G (fun f => K f) (fun x => b x) (bondSpin G e) =
      isingCorrelation (fieldGhostGraph G) (fun f => (Sum.elim K b f : ℝ≥0))
        (some (G.src e)) (some (G.dst e)) := by
  let H := fieldGhostGraph G
  let J := Sum.elim K b
  have coe : (fun f => (J f : ℝ)) = Sum.elim (fun f => (K f : ℝ)) (fun x => (b x : ℝ)) := by
    funext f
    cases f <;> rfl
  rw [← zeroFieldAverage_liftGhostObservable G,← coe,liftGhostObservable_bond]
  have average : fieldIsingAverage H (fun f => J f) (fun _ => 0) (bondSpin H (.inl e)) =
      isingCorrelation H (fun f => J f) (some (G.src e)) (some (G.dst e)) := by
    simp [fieldIsingAverage,fieldIsingPartition,fieldIsingWeight,fieldSpinScore,isingCorrelation,bondSpin,H,
      fieldGhostGraph]
  exact average

theorem fieldIsingAverage_bond_nonneg (G : Graph V E)
    (K : E → ℝ≥0) (b : V → ℝ≥0) (e : E) :
    0 ≤ fieldIsingAverage G (fun f => K f) (fun x => b x) (bondSpin G e) := by
  let H := fieldGhostGraph G
  let J := Sum.elim K b
  rw [fieldIsingAverage_bond_eq_ghostCorrelation,
    isingCorrelation_eq_source H (fun f => J f) (fun f => (J f).property) (some (G.src e)) (some (G.dst e))]
  apply sourceCorrelation_nonneg
  intro f
  rw [Real.tanh_eq]
  exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith only [(J f).property]))) (by positivity)

/-- The response of a two-site observable to a site field uses the same
ghost current as the site covariance, with the corresponding four sources. -/
theorem fieldIsingCovariance_siteProduct_site_eq_ghostDisconnectedMass (G : Graph V E)
    (K : E → ℝ≥0) (b : V → ℝ≥0) (x z y : V) :
    let H := fieldGhostGraph G
    let J := Sum.elim K b
    fieldIsingCovariance G (fun e => K e) (fun v => b v)
      (fun s => siteSpin x s * siteSpin z s) (siteSpin y) =
      (totalCurrentEventMass H Finset.univ Finset.univ J
        (twoSource (some x) (some z) + twoSource (some y) none) 0
        (fun q => ¬ Reach H (commonPositive q Finset.univ Finset.univ) (some y) none)).toReal /
        ((currentPartition H Finset.univ J 0).toReal)^2 := by
  intro H J
  let _ : DecidableEq (Option V) := Classical.decEq _
  have coe : (fun e => (J e : ℝ)) = Sum.elim (fun e => (K e : ℝ)) (fun v => (b v : ℝ)) := by
    funext e
    cases e <;> rfl
  have pair : liftGhostObservable (fun s => siteSpin x s * siteSpin z s) =
      zeroFieldSpinCharacter (twoSource (some x) (some z)) := by
    funext s
    change spinSign (s (some x)+s none)*spinSign (s (some z)+s none) =
      spinSign (dotProduct (twoSource (some x) (some z)) s)
    unfold twoSource
    rw [← spinSign_add,add_add_add_comm,ZModModule.add_self,add_zero,add_dotProduct,
      single_dotProduct,single_dotProduct,one_mul,one_mul]
  rw [← zeroFieldCovariance_liftGhostObservable G,← coe,pair,liftGhostObservable_site_eq_bond G y]
  exact zeroField_spinBondCovariance_eq_disconnectedMass H J (some x) (some z) (.inr y)

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.NativeMagneticGhostCurrent

-- P1 SOURCE PaperA.NativeMagneticInteriorResponse block
/-
module

public import PaperA.NativeMagneticExteriorPairMass
public import PaperA.NativeMagneticGhostClusterResponse

/-! The contribution in which three marked endpoints lie in the same
ghost-disconnected component. Switching separates an extra pair, whose
exterior correlation is controlled by the original zero-field graph. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.StaticWinding

noncomputable section
open scoped Classical BigOperators ENNReal NNReal
open PaperA.FK PaperA.Ising PaperA.Ising.FreeLatticeBox PaperA.Relay.Current

variable {V E : Type*} [Fintype V] [Fintype E]

/-- With the ghost removed, the exterior two-point function is bounded
by the full two-point function at zero field on the physical graph. -/
theorem exteriorPairObservable_ghost_le_zeroField (G : Graph V E)
    (K : E → ℝ≥0) (b : V → ℝ≥0) (S : Finset (Option V)) (hg : none ∈ S) (u v : V) :
    exteriorPairObservable (fieldGhostGraph G) (Sum.elim K b) S (some u) (some v) ≤
      ENNReal.ofReal (isingCorrelation G (fun e => K e) u v) := by
  by_cases outside : some u ∉ S ∧ some v ∉ S
  · rw [exteriorPairObservable,ite_eq_left outside]
    unfold exteriorCurrentCorrelation
    apply ENNReal.ofReal_le_ofReal
    let _ : DecidableEq (Option V) := Classical.decEq _
    let H := fieldGhostGraph G
    let J := Sum.elim K b
    let A := internalEdges H (Finset.univ \ S)
    let x (e : E ⊕ V) := Real.tanh (J e)
    let i : G.Embedding H :=
      { vertex := ⟨some,Option.some_injective V⟩
        edge := ⟨Sum.inl,Sum.inl_injective⟩
        src_eq := fun _ => rfl
        dst_eq := fun _ => rfl }
    have support : A ⊆ (Finset.univ : Finset E).map i.edge := by
      intro e he
      cases e with
      | inl e => exact Finset.mem_map.mpr ⟨e,Finset.mem_univ _,rfl⟩
      | inr w =>
        have endpoint : none ∈ Finset.univ \ S := (Finset.mem_filter.mp he).2.2
        exact ((Finset.mem_sdiff.mp endpoint).2 hg).elim
    have activity (e : E ⊕ V) : 0 ≤ x e ∧ x e ≤ 1 :=
      ⟨(maskedTanh_nonneg Finset.univ J e).trans_eq (ite_eq_left (Finset.mem_univ e)),
        (Real.tanh_lt_one _).le⟩
    have extension := sourceCorrelationOn_mono_support H x activity support (some u) (some v)
    have physical := i.sourceCorrelationOn_map x Finset.univ u v
    change sourceCorrelationOn H x ((Finset.univ : Finset E).map i.edge) (some u) (some v) =
      sourceCorrelationOn G (fun e => Real.tanh (K e)) Finset.univ u v at physical
    rw [sourceCorrelationOn_univ,← isingCorrelation_eq_source G (fun e => K e)
      (fun e => (K e).property)] at physical
    simpa only [H,J,A,x] using extension.trans_eq physical
  · simp [exteriorPairObservable,outside]

theorem eventMass_ne_top_on_full_graph {W F : Type*} [Fintype W] [Fintype F]
    (G : Graph W F) (K : F → ℝ≥0) (a b : Bits W) (A : (F → ℕ) → Prop) :
    totalCurrentEventMass G Finset.univ Finset.univ K a b A ≠ ⊤ := by
  have bound : totalCurrentEventMass G Finset.univ Finset.univ K a b A ≤
      totalCurrentEventMass G Finset.univ Finset.univ K a b (fun _ => True) := by
    unfold totalCurrentEventMass
    apply tsum_le_tsum
    intro q
    by_cases h : A q <;> simp [h]
  rw [totalCurrentEventMass_true] at bound
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (currentPartition_ne_top _ _ _ _)
    (currentPartition_ne_top _ _ _ _)) bound

private theorem totalEventMass_le_of_imp {W F : Type*} [Fintype W] [Fintype F]
    (G : Graph W F) (K : F → ℝ≥0) (a b : Bits W) {A B : (F → ℕ) → Prop}
    (implies : ∀ q, A q → B q) :
    totalCurrentEventMass G Finset.univ Finset.univ K a b A ≤
      totalCurrentEventMass G Finset.univ Finset.univ K a b B := by
  unfold totalCurrentEventMass
  apply tsum_le_tsum
  intro q
  by_cases h : A q
  · simp [h,implies q h]
  · simp [h]

/-- The normalized current mass for the interior triple is at most the
positive-field site covariance times the zero-field correlation of the
extra pair. The endpoints need not be distinct. -/
theorem magneticThreeSourceInteriorMass_le (G : Graph V E)
    (K : E → ℝ≥0) (b : V → ℝ≥0) (x y z k : V) :
    let H := fieldGhostGraph G
    let J := Sum.elim K b
    (totalCurrentEventMass H Finset.univ Finset.univ J
      (twoSource (some y) (some x) + twoSource (some z) (some k)) 0
      (fun q =>
        let S := totalCurrentRootCluster H q (some x)
        none ∉ S ∧ some z ∈ S ∧ some k ∈ S)).toReal /
        ((currentPartition H Finset.univ J 0).toReal)^2 ≤
      fieldIsingCovariance G (fun e => K e) (fun v => b v) (siteSpin y) (siteSpin x) *
        isingCorrelation G (fun e => K e) z k := by
  intro H J
  let a := twoSource (some y) (some x)
  let c := twoSource (some z) (some k)
  let P (q : E ⊕ V → ℕ) :=
    none ∉ totalCurrentRootCluster H q (some x) ∧
      some z ∈ totalCurrentRootCluster H q (some x) ∧
        some k ∈ totalCurrentRootCluster H q (some x)
  let Q (S : Finset (Option V)) := some x ∉ S
  let cap := ENNReal.ofReal (isingCorrelation G (fun e => K e) z k)
  have reachable (q : E ⊕ V → ℕ) (h : P q) :
      Reach H (commonPositive q Finset.univ Finset.univ) (some z) (some k) := by
    have zx := (mem_totalCurrentRootCluster H q (some x) (some z)).mp h.2.1
    have kx := (mem_totalCurrentRootCluster H q (some x) (some k)).mp h.2.2
    rw [← componentOf_eq_iff_reach] at zx kx ⊢
    exact zx.symm.trans kx
  have switched := totalCurrentEventMass_switch H Finset.univ Finset.univ J (a+c) 0 P
    (some z) (some k) reachable
  change _ = totalCurrentEventMass H Finset.univ Finset.univ J ((a+c)+c) (0+c) P at switched
  rw [add_assoc,ZModModule.add_self,add_zero,zero_add] at switched
  have implies (q : E ⊕ V → ℕ) (h : P q) :
      Q (totalCurrentRootCluster H q none) ∧
        some z ∉ totalCurrentRootCluster H q none ∧ some k ∉ totalCurrentRootCluster H q none := by
    have avoids := h.1
    have joined₁ := h.2.1
    have joined₂ := h.2.2
    change some x ∉ totalCurrentRootCluster H q none ∧ _
    simp only [mem_totalCurrentRootCluster,← componentOf_eq_iff_reach] at avoids joined₁ joined₂ ⊢
    exact ⟨Ne.symm avoids,fun h => avoids (joined₁.trans h.symm),fun h => avoids (joined₂.trans h.symm)⟩
  have bounded := (totalEventMass_le_of_imp H J a c implies).trans
    (totalCurrentEventMass_pair_exterior_le H J a none (some z) (some k) Q cap
      (fun S h => exteriorPairObservable_ghost_le_zeroField G K b S h z k))
  rw [← switched] at bounded
  have event :
      (fun q => Q (totalCurrentRootCluster H q none)) =
        (fun q => ¬ Reach H (commonPositive q Finset.univ Finset.univ) (some x) none) := by
    funext q
    apply propext
    simp only [Q,mem_totalCurrentRootCluster,← componentOf_eq_iff_reach]
    exact ⟨Ne.symm,Ne.symm⟩
  rw [event] at bounded
  have realBound := (ENNReal.toReal_le_toReal (eventMass_ne_top_on_full_graph H J (a+c) 0 P)
    (ENNReal.mul_ne_top (eventMass_ne_top_on_full_graph _ _ _ _ _) ENNReal.ofReal_ne_top)).mpr bounded
  have corr0 : 0 ≤ isingCorrelation G (fun e => K e) z k := by
    rw [isingCorrelation_eq_source G (fun e => K e) (fun e => (K e).property)]
    exact sourceCorrelation_nonneg G _ (fun e =>
      (maskedTanh_nonneg Finset.univ K e).trans_eq (ite_eq_left (Finset.mem_univ e))) z k
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal corr0] at realBound
  rw [fieldIsingCovariance_site_eq_ghostDisconnectedMass]
  let Z := ((currentPartition H Finset.univ J 0).toReal)^2
  change _ / Z ≤ (_ / Z) * isingCorrelation G (fun e => K e) z k
  exact (div_le_div_of_nonneg_right realBound (sq_nonneg _)).trans_eq (by ring)

/-- Contribution of one interior triple to the mixed response, with the
remaining spin evaluated in the exterior of the current cluster. -/
def magneticThreeSourceInteriorTerm (G : Graph V E)
    (K : E → ℝ≥0) (b : V → ℝ≥0) (x y z k l : V) : ℝ :=
  let H := fieldGhostGraph G
  let J := Sum.elim K b
  (∑ S : Finset (Option V), if none ∉ S ∧ some z ∈ S ∧ some k ∈ S then
    (totalCurrentEventMass H Finset.univ Finset.univ J
      (twoSource (some y) (some x) + twoSource (some z) (some k)) 0
      (fun q => totalCurrentRootCluster H q (some x) = S)).toReal *
      magneticClusterExteriorMagnetization G K b S l else 0) /
    ((currentPartition H Finset.univ J 0).toReal)^2

/-- Interior-triple bound for the magnetic response. The cap for the
remaining exterior spin is its full positive-field magnetization. -/
theorem magneticThreeSourceInteriorTerm_le (G : Graph V E)
    (K : E → ℝ≥0) (b : V → ℝ≥0) (x y z k l : V) :
    magneticThreeSourceInteriorTerm G K b x y z k l ≤
      fieldIsingAverage G (fun e => K e) (fun v => b v) (siteSpin l) *
        fieldIsingCovariance G (fun e => K e) (fun v => b v) (siteSpin y) (siteSpin x) *
          isingCorrelation G (fun e => K e) z k := by
  let H := fieldGhostGraph G
  let J := Sum.elim K b
  let Z := ((currentPartition H Finset.univ J 0).toReal)^2
  let μ := fieldIsingAverage G (fun e => K e) (fun v => b v) (siteSpin l)
  let a := twoSource (some y) (some x) + twoSource (some z) (some k)
  let inside (S : Finset (Option V)) := none ∉ S ∧ some z ∈ S ∧ some k ∈ S
  let W (S : Finset (Option V)) := totalCurrentEventMass H Finset.univ Finset.univ J a 0
    (fun q => totalCurrentRootCluster H q (some x) = S)
  let A := totalCurrentEventMass H Finset.univ Finset.univ J a 0
    (fun q => inside (totalCurrentRootCluster H q (some x)))
  have μNonneg : 0 ≤ μ := by
    have same : μ = fieldIsingMagnetization G (fun e => K e) (fun v => b v) l 1 := by
      simp [μ,fieldIsingMagnetization,fieldIsingAverage,siteSpin]
    have coupling :
        (fun e => (J e : ℝ)) = Sum.elim (fun e => (K e : ℝ)) (fun v => (b v : ℝ)) := by
      funext e
      cases e <;> rfl
    rw [same,magnetization_eq_ghost,← coupling,
      isingCorrelation_eq_source H (fun e => J e) (fun e => (J e).property)]
    exact sourceCorrelation_nonneg H _ (fun e =>
      (maskedTanh_nonneg Finset.univ J e).trans_eq (ite_eq_left (Finset.mem_univ e))) _ _
  have grouped : A.toReal = ∑ S, if inside S then (W S).toReal else 0 := by
    dsimp only [A]
    rw [totalCurrentEventMass_sum_over_clusters H J a 0 (some x) inside]
    rw [ENNReal.toReal_sum]
    · apply Finset.sum_congr rfl
      intro S _
      by_cases good : inside S <;> simp [good,W]
    · intro S _
      by_cases good : inside S
      · simpa only [good,ite_true] using eventMass_ne_top_on_full_graph H J a 0
          (fun q => totalCurrentRootCluster H q (some x) = S)
      · simp [good]
  have sumBound :
      (∑ S, if inside S then (W S).toReal*magneticClusterExteriorMagnetization G K b S l else 0) ≤ A.toReal*μ := by
    rw [grouped,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro S _
    by_cases good : inside S
    · simpa only [good,ite_true] using
        mul_le_mul_of_nonneg_left
          (magneticClusterExteriorMagnetization_le_weakenedBonds G K K b S l (fun _ _ _ => le_rfl))
          (ENNReal.toReal_nonneg (a := W S))
    · simp [good]
  have bound := magneticThreeSourceInteriorMass_le G K b x y z k
  calc
    magneticThreeSourceInteriorTerm G K b x y z k l ≤ (A.toReal*μ)/Z :=
      div_le_div_of_nonneg_right sumBound (sq_nonneg _)
    _ = μ*(A.toReal/Z) := by ring
    _ ≤ _ := by
      have combined := mul_le_mul_of_nonneg_left bound μNonneg
      simpa only [μ,mul_assoc] using combined

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.NativeMagneticInteriorResponse

-- P1 SOURCE PaperA.NativeMagneticParityPrefixSum block
/-
module

public import PaperA.RelayDeletionLocalBound
public import PaperA.NativeMagneticParityWalkSplit
public import PaperA.NativeMagneticParitySuffixBound

section NativeMagneticParityLeaf

/-! A single edge ending at an absorbing leaf contributes its activity
times the two-point function to the other endpoint. This permits a
prefix ending at a chosen crossing to stop at the redirected edge. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.Ising PaperA.Relay.Tube

variable {V E : Type*} [Fintype V] [Fintype E]

theorem sourceSumOn_twoSource_eq_zero_of_isolated (G : Graph V E) (x : E → ℝ)
    (H : Finset E) {u z : V} (ne : u ≠ z)
    (isolated : ∀ f ∈ H, G.src f ≠ z ∧ G.dst f ≠ z) :
    sourceSumOn G x H (twoSource u z) = 0 := by
  unfold sourceSumOn
  apply Finset.sum_eq_zero
  intro Q _
  apply ite_eq_right
  rintro ⟨support,charge⟩
  rcases (reach_of_boundary charge).cases_tail with same | ⟨_,_,⟨f,fQ,ends⟩⟩
  · exact ne same.symm
  · have h := isolated f (support fQ)
    exact ends.elim (fun h' => h.2 h'.2) (fun h' => h.1 h'.1)

/-- Insertion of a unique incident edge at an otherwise isolated
vertex preserves the even partition and factors its two-point function. -/
theorem sourceCorrelationOn_insert_leaf (G : Graph V E) (x : E → ℝ)
    (H : Finset E) {e : E} (outside : e ∉ H) {u k z : V} (uz : u ≠ z) (kz : k ≠ z)
    (isolated : ∀ f ∈ H, G.src f ≠ z ∧ G.dst f ≠ z)
    (ends : bondCharge G e = twoSource k z) :
    sourceCorrelationOn G x (insert e H) u z = x e * sourceCorrelationOn G x H u k := by
  have pair : twoSource u z + twoSource k z = twoSource u k := by
    unfold twoSource
    calc
      _ = (Pi.single u 1 + Pi.single k 1) + (Pi.single z 1 + Pi.single z 1) := by abel
      _ = _ := by rw [ZModModule.add_self,add_zero]
  unfold sourceCorrelationOn
  rw [sourceSumOn_insert_bond G x outside (twoSource u z),
    sourceSumOn_insert_bond G x outside 0,ends,pair,zero_add,
    sourceSumOn_twoSource_eq_zero_of_isolated G x H uz isolated,
    sourceSumOn_twoSource_eq_zero_of_isolated G x H kz isolated,zero_add,mul_zero,add_zero,mul_div_assoc]

end
end PaperA.Ising.StaticWinding

end
end NativeMagneticParityLeaf

section NativeMagneticParityWalkRedirect

/-! Redirect the last step of a marked prefix to the absorbing endpoint.
Earlier visits to its physical departure vertex are allowed. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.Ising PaperA.Relay.Tube

variable {V E : Type*}

def redirectParityBond (G : Graph V E) (e : E) (k z : V) : Graph V E :=
  ⟨fun f => if f = e then k else G.src f,fun f => if f = e then z else G.dst f⟩

/-- Truncating at a chosen crossing gives an actual ordered trace in
the graph where that crossing has been redirected to the absorbing leaf. -/
theorem OrderedParityWalk.redirect_prefix {G : Graph V E} {rank : E → ℕ}
    {A : Finset E} {u z : V} {e : E} {front back : List E}
    (walk : OrderedParityWalk G rank A u z (front ++ e :: back))
    (touches : parityWalkIncident G (orderedParityEndpoint G u front) e) :
    let dest := orderedParityEndpoint G u front
    let J := redirectParityBond G e dest z
    let P := front ++ [e]
    OrderedParityWalk J rank P.toFinset u z P := by
  induction front generalizing A u with
  | nil =>
    obtain ⟨ne,_,_,_,_⟩ := walk.head_step
    change OrderedParityWalk (redirectParityBond G e u z) rank {e} u z [e]
    refine .step ne (Finset.mem_singleton_self e)
      (by simp [parityWalkIncident,redirectParityBond])
      (fun f hf _ => by rw [Finset.mem_singleton.mp hf]) ?_
    rw [show parityWalkNext (redirectParityBond G e u z) u e = z by simp [parityWalkNext,redirectParityBond]]
    exact .stop _ _
  | cons f tail ih =>
    change OrderedParityWalk G rank A u z (f :: (tail ++ e :: back)) at walk
    obtain ⟨ne,_,fInc,first,rest⟩ := walk.head_step
    let k := orderedParityEndpoint G (parityWalkNext G u f) tail
    let J := redirectParityBond G e k z
    let p := tail ++ [e]
    have included : p.toFinset ⊆ (tail ++ e :: back).toFinset := by
      intro a ha
      simp [p] at ha ⊢
      exact ha.imp_right Or.inl
    have restPresent : p.toFinset ⊆ A.erase f := included.trans rest.edges_subset
    have notF : f ∉ p.toFinset := fun h => Finset.notMem_erase f A (restPresent h)
    have fe : f ≠ e := fun eq => notF (by simp [p,eq])
    have next : parityWalkNext J u f = parityWalkNext G u f := by
      simp [parityWalkNext,J,redirectParityBond,fe]
    have fInc' : parityWalkIncident J u f := by
      simpa [parityWalkIncident,J,redirectParityBond,fe] using fInc
    have earliest (g : E) (present : g ∈ insert f p.toFinset) (gInc : parityWalkIncident J u g) :
        rank f ≤ rank g := by
      rcases Finset.mem_insert.mp present with rfl | gp
      · exact le_rfl
      · have gA := (Finset.mem_erase.mp (restPresent gp)).2
        apply first g gA
        by_cases ge : g = e
        · subst g
          have h : k = u ∨ z = u := by simpa [parityWalkIncident,J,redirectParityBond] using gInc
          exact h.elim (fun eq => eq ▸ (show parityWalkIncident G k e from touches)) (fun eq => (ne eq.symm).elim)
        · simpa [parityWalkIncident,J,redirectParityBond,ge] using gInc
    have suffix : OrderedParityWalk J rank p.toFinset (parityWalkNext G u f) z p := ih rest touches
    rw [← next] at suffix
    change OrderedParityWalk J rank (f :: p).toFinset u z (f :: p)
    rw [List.toFinset_cons]
    exact .step ne (Finset.mem_insert_self _ _) fInc' earliest
      (by simpa only [Finset.erase_insert notF] using suffix)

/-- Rewiring one edge leaves all parity partition sums on a support
that excludes it exactly unchanged. -/
theorem sourceSumOn_redirectParityBond [Fintype V] [Fintype E] (G : Graph V E)
    (x : E → ℝ) {H : Finset E} {e : E} (outside : e ∉ H) (k z : V) (charge : Bits V) :
    sourceSumOn (redirectParityBond G e k z) x H charge = sourceSumOn G x H charge := by
  unfold sourceSumOn
  apply Finset.sum_congr rfl
  intro Q _
  by_cases support : Q ⊆ H
  · have eq : (incident (redirectParityBond G e k z)).mulVecLin (edgeBits Q) =
        (incident G).mulVecLin (edgeBits Q) := by
      funext v
      simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct]
      apply Finset.sum_congr rfl
      intro f _
      by_cases h : f ∈ Q
      · have fe : f ≠ e := fun same => outside (support (same ▸ h))
        simp [incident,redirectParityBond,fe]
      · simp [edgeBits,h]
    rw [eq]
  · simp [support]

/-- In the redirected graph, the current factor of the new absorbing
edge is precisely its activity times the original pair on the retained support. -/
theorem sourceCorrelationOn_redirectParityBond_leaf [Fintype V] [Fintype E] (G : Graph V E)
    (x : E → ℝ) {H : Finset E} {e : E} (outside : e ∉ H) {u k z : V} (uz : u ≠ z) (kz : k ≠ z)
    (isolated : ∀ f ∈ H, G.src f ≠ z ∧ G.dst f ≠ z) :
    sourceCorrelationOn (redirectParityBond G e k z) x (insert e H) u z =
      x e * sourceCorrelationOn G x H u k := by
  rw [sourceCorrelationOn_insert_leaf _ _ H outside uz kz]
  · unfold sourceCorrelationOn
    rw [sourceSumOn_redirectParityBond G x outside,sourceSumOn_redirectParityBond G x outside]
  · intro f hf
    have fe : f ≠ e := fun same => outside (same ▸ hf)
    simpa [redirectParityBond,fe] using isolated f hf
  · simp [bondCharge,redirectParityBond]

/-- Apart from the redirected bond, the set cancelled by the prefix
is unchanged. -/
theorem mem_orderedParityCancelled_redirect_iff [Fintype E] (G : Graph V E)
    (rank : E → ℕ) {u k z : V} {e f : E} (different : f ≠ e) {front : List E} (fresh : e ∉ front) :
    f ∈ orderedParityCancelled (redirectParityBond G e k z) rank u (front ++ [e]) ↔
      f ∈ orderedParityCancelled G rank u (front ++ [e]) := by
  have head (u : V) (g : E) :
      f ∈ Finset.univ.filter
          (fun a => parityWalkIncident (redirectParityBond G e k z) u a ∧ rank a ≤ rank g) ↔
        f ∈ Finset.univ.filter (fun a => parityWalkIncident G u a ∧ rank a ≤ rank g) := by
    rw [Finset.mem_filter,Finset.mem_filter]
    simp [parityWalkIncident,redirectParityBond,different]
  induction front generalizing u with
  | nil =>
    simp only [List.nil_append,orderedParityCancelled,Finset.union_empty,head]
  | cons g tail ih =>
    have ge : g ≠ e := fun same => fresh (by simp [same])
    have te : e ∉ tail := fun h => fresh (by simp [h])
    have next : parityWalkNext (redirectParityBond G e k z) u g = parityWalkNext G u g := by
      simp [parityWalkNext,redirectParityBond,ge]
    simp only [List.cons_append,orderedParityCancelled,Finset.mem_union,head,next,ih te]

end
end PaperA.Ising.StaticWinding

end
end NativeMagneticParityWalkRedirect

section NativeMagneticParityPrefixBound

/-! Compare a prefix through a marked edge with the same trace after
redirecting that edge to the absorbing leaf and deleting unused bonds. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.Ising PaperA.Relay.Tube

variable {V E : Type*} [Fintype V] [Fintype E]

set_option maxHeartbeats 600000 in
/-- The cylinder weight of an original prefix that ends by traversing
the marked edge is bounded by the normalized mass of its redirected
trace. In the retained graph the target has just that one incident edge. -/
theorem OrderedParityWalk.prefixWeight_le_redirectedMass {G : Graph V E} {rank : E → ℕ}
    (injective : Function.Injective rank) {A H J : Finset E} {u z : V} {e : E}
    {front back : List E} (walk : OrderedParityWalk G rank A u z (front ++ e :: back))
    (x : E → ℝ) (hx : ∀ f, 0 ≤ x f ∧ x f ≤ 1) (support : H ⊆ J) (outside : e ∉ H)
    (traversed : (front ++ [e]).toFinset ⊆ insert e H)
    (isolated : ∀ f ∈ H, G.src f ≠ z ∧ G.dst f ≠ z) :
    let k := orderedParityEndpoint G u front
    let G' := redirectParityBond G e k z
    let p := front ++ [e]
    let C := orderedParityCancelled G rank u p
    sourceWeight x p.toFinset * (sourceSumOn G x (J \ C) 0 / sourceSumOn G x J 0) ≤
      (∑ Q : Finset E, if Q ⊆ insert e H ∧ (incident G').mulVecLin (edgeBits Q) = twoSource u z ∧
        OrderedParityWalk G' rank Q u z p then sourceWeight x Q else 0) /
      sourceSumOn G' x (insert e H) 0 := by
  intro k G' p C
  obtain ⟨hit,suffix⟩ := walk.split_at injective
  obtain ⟨kz,eSuffix,touches,_,_⟩ := suffix.head_step
  have unused : e ∉ front := by
    intro old
    have mem : e ∈ front.toFinset := List.mem_toFinset.mpr old
    have cancelled := (Finset.mem_inter.mp (hit.symm ▸ mem)).2
    exact (Finset.mem_sdiff.mp eSuffix).2 cancelled
  have redirected : OrderedParityWalk G' rank p.toFinset u z p := walk.redirect_prefix touches
  let C' := orderedParityCancelled G' rank u p
  have eC' : e ∈ C' := by
    have hp : e ∈ p.toFinset := by simp [p]
    exact (Finset.mem_inter.mp ((redirected.inter_cancelled injective).symm ▸ hp)).2
  have retained : insert e H \ C' = H \ C := by
    ext f
    by_cases same : f = e
    · subst f
      simp [outside,eC']
    · have equivalence : f ∈ C' ↔ f ∈ C :=
        mem_orderedParityCancelled_redirect_iff G rank same unused
      simp [same,equivalence]
  have charge : bondCharge G' e = twoSource k z := by simp [G',bondCharge,redirectParityBond]
  have ghostFree : ∀ f ∈ H, G'.src f ≠ z ∧ G'.dst f ≠ z := by
    intro f hf
    have fe : f ≠ e := fun same => outside (same ▸ hf)
    simpa [G',redirectParityBond,fe] using isolated f hf
  have even : sourceSumOn G' x (insert e H) 0 = sourceSumOn G' x H 0 := by
    rw [sourceSumOn_insert_bond G' x outside,zero_add,charge,
      sourceSumOn_twoSource_eq_zero_of_isolated G' x H kz ghostFree,mul_zero,add_zero]
  have eq := orderedParityWalkMass_eq_evenPartition G' rank injective x traversed redirected
  change _ = sourceWeight x p.toFinset * sourceSumOn G' x (insert e H \ C') 0 at eq
  rw [eq,retained,even,sourceSumOn_redirectParityBond G x outside,
    sourceSumOn_redirectParityBond G x (fun h => outside (Finset.mem_sdiff.mp h).1),mul_div_assoc]
  exact sourceParityPrefixWeight_le_of_support_subset G x hx p.toFinset C support

end
end PaperA.Ising.StaticWinding

end
end NativeMagneticParityPrefixBound

section NativeMagneticParityPrefixSum

/-! Sum the prefix weights for one fixed oriented crossing, using the
exact pair function at its redirected absorbing edge. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.Ising

variable {V E : Type*} [Fintype V] [Fintype E]

set_option maxHeartbeats 600000 in
/-- The prefixes through a specified oriented edge have total weight
at most its activity times the pair between the initial site and the
departure site. The retained physical support has no ghost bonds. -/
theorem sum_orderedParityTraceWeight_through_edge_le_leaf (G : Graph V E) (rank : E → ℕ)
    (injective : Function.Injective rank) (x : E → ℝ) (hx : ∀ f, 0 ≤ x f ∧ x f ≤ 1)
    (H J : Finset E) (subset : H ⊆ J) (e : E) (outside : e ∉ H) (u k z : V)
    (uz : u ≠ z) (kz : k ≠ z) (isolated : ∀ f ∈ H, G.src f ≠ z ∧ G.dst f ≠ z) (prefixes : Finset (List E))
    (eligible : ∀ p ∈ prefixes, orderedParityEndpoint G u p = k ∧
      (p ++ [e]).toFinset ⊆ insert e H ∧ ∃ A back, OrderedParityWalk G rank A u z (p ++ e :: back)) :
    (∑ p ∈ prefixes, orderedParityTraceWeight G rank x J u (p ++ [e])) ≤
      x e * sourceCorrelationOn G x H u k := by
  let G' := redirectParityBond G e k z
  let M (p : List E) := ∑ Q : Finset E,
    if Q ⊆ insert e H ∧ (incident G').mulVecLin (edgeBits Q) = twoSource u z ∧
      OrderedParityWalk G' rank Q u z p then sourceWeight x Q else 0
  let Z := sourceSumOn G' x (insert e H) 0
  have localBound (p : List E) (hp : p ∈ prefixes) :
      orderedParityTraceWeight G rank x J u (p ++ [e]) ≤ M (p ++ [e]) / Z := by
    obtain ⟨depart,traversed,A,back,w⟩ := eligible p hp
    have bound := w.prefixWeight_le_redirectedMass injective x hx subset outside traversed isolated
    dsimp only at bound
    rw [depart] at bound
    exact bound
  have append_injective : Function.Injective (fun p : List E => p ++ [e]) :=
    fun _ _ h => List.append_cancel_right h
  refine (Finset.sum_le_sum localBound).trans ?_
  rw [← Finset.sum_div,← Finset.sum_image append_injective.injOn]
  have bound := sum_orderedParityWalkMass_le_sourceSumOn G' rank injective x (fun f => (hx f).1)
    (insert e H) u z (prefixes.image (fun p => p ++ [e]))
  refine (div_le_div_of_nonneg_right bound (sourceSumOn_zero_pos G' x (fun f => (hx f).1) _).le).trans_eq ?_
  exact sourceCorrelationOn_redirectParityBond_leaf G x outside uz kz isolated

end
end PaperA.Ising.StaticWinding

end
end NativeMagneticParityPrefixSum
-/
-- P1 END PaperA.NativeMagneticParityPrefixSum

-- P1 SOURCE PaperA.NativeMagneticParityWalk block
/-
module

public import PaperA.NativeMagneticBackboneWeight

/-! Deterministic progression through the occupied edges of a parity
subgraph. A rank assigns the order of the possible outgoing steps. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.Ising

variable {V E : Type*} [Fintype V] [Fintype E]

def parityWalkIncident (G : Graph V E) (u : V) (e : E) : Prop :=
  G.src e = u ∨ G.dst e = u

def parityWalkNext (G : Graph V E) (u : V) (e : E) : V :=
  if G.src e = u then G.dst e else G.src e

/-- Stop at the designated endpoint. At every other vertex the first
occupied incident edge is removed before continuing the walk. -/
inductive OrderedParityWalk (G : Graph V E) (rank : E → ℕ) :
    Finset E → V → V → List E → Prop
  | stop (A : Finset E) (u : V) : OrderedParityWalk G rank A u u []
  | step {A : Finset E} {u v : V} {e : E} {tail : List E}
      (nonterminal : u ≠ v) (present : e ∈ A) (incident : parityWalkIncident G u e)
      (earliest : ∀ f ∈ A, parityWalkIncident G u f → rank e ≤ rank f)
      (rest : OrderedParityWalk G rank (A.erase e) (parityWalkNext G u e) v tail) :
      OrderedParityWalk G rank A u v (e :: tail)

omit [Fintype V] [Fintype E] in
theorem OrderedParityWalk.unique {G : Graph V E} {rank : E → ℕ}
    (injective : Function.Injective rank) {A : Finset E} {u v : V} {p q : List E}
    (hp : OrderedParityWalk G rank A u v p) (hq : OrderedParityWalk G rank A u v q) : p = q := by
  induction hp generalizing q with
  | stop =>
    cases hq with
    | stop => rfl
    | step h => exact (h rfl).elim
  | @step A u v e tail ne eA eInc minE rest ih =>
    cases hq with
    | stop => exact (ne rfl).elim
    | @step _ _ _ f _ _ fA fInc minF rest' =>
      have eq : e = f := injective (le_antisymm (minE f fA fInc) (minF e eA eInc))
      subst f
      exact congrArg (List.cons e) (ih rest')

omit [Fintype V] [Fintype E] in
theorem OrderedParityWalk.edges_subset {G : Graph V E} {rank : E → ℕ}
    {A : Finset E} {u v : V} {p : List E} (hp : OrderedParityWalk G rank A u v p) :
    p.toFinset ⊆ A := by
  induction hp with
  | stop => simp
  | step _ he _ _ _ ih =>
    rw [List.toFinset_cons]
    exact Finset.insert_subset_iff.mpr ⟨he,ih.trans (Finset.erase_subset _ _)⟩

omit [Fintype V] [Fintype E] in
private theorem parityWalk_step_sources (G : Graph V E) (u v : V) {e : E}
    (eInc : parityWalkIncident G u e) :
    twoSource u v + twoSource (G.src e) (G.dst e) = twoSource (parityWalkNext G u e) v := by
  have pair : twoSource (G.src e) (G.dst e) = twoSource u (parityWalkNext G u e) := by
    by_cases h : G.src e = u
    · rw [parityWalkNext,ite_eq_left h,h]
    · have h' := eInc.resolve_left h
      rw [parityWalkNext,ite_eq_right h,h']
      exact add_comm _ _
  rw [pair]
  unfold twoSource
  calc
    _ = (Pi.single u 1 + Pi.single u 1) +
        (Pi.single (parityWalkNext G u e) 1 + Pi.single v 1) := by abel
    _ = _ := by rw [ZModModule.add_self,zero_add]

private theorem parityWalk_remove_boundary (G : Graph V E) {A : Finset E}
    {u v : V} {e : E} (eA : e ∈ A) (eInc : parityWalkIncident G u e)
    (source : (incident G).mulVecLin (edgeBits A) = twoSource u v) :
    (incident G).mulVecLin (edgeBits (A.erase e)) = twoSource (parityWalkNext G u e) v := by
  rw [SwitchingAlgebra.erase_eq_symmDiff_singleton A eA,edgeBits_symmDiff,map_add,source,boundary_singleton]
  exact parityWalk_step_sources G u v eInc

/-- Conservation of parity prevents the ordered walk from stopping
before it reaches the other source. -/
theorem exists_orderedParityWalk_of_boundary (G : Graph V E) (rank : E → ℕ)
    (A : Finset E) (u v : V)
    (source : (incident G).mulVecLin (edgeBits A) = twoSource u v) :
    ∃ p, OrderedParityWalk G rank A u v p := by
  by_cases same : u = v
  · subst v
    exact ⟨[],.stop A u⟩
  · have link := reach_of_boundary source
    have incidentEdge : ∃ e ∈ A, parityWalkIncident G u e := by
      rcases link.cases_head with eq | ⟨_,⟨e,he,ends⟩,_⟩
      · exact (same eq).elim
      · exact ⟨e,he,ends.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)⟩
    let available := A.filter (parityWalkIncident G u)
    have nonempty : available.Nonempty := by
      obtain ⟨e,he,hi⟩ := incidentEdge
      exact ⟨e,Finset.mem_filter.mpr ⟨he,hi⟩⟩
    obtain ⟨e,he,lowest⟩ := Finset.exists_min_image available rank nonempty
    have eA := (Finset.mem_filter.mp he).1
    have eInc := (Finset.mem_filter.mp he).2
    obtain ⟨tail,htail⟩ := exists_orderedParityWalk_of_boundary G rank (A.erase e)
      (parityWalkNext G u e) v (parityWalk_remove_boundary G eA eInc source)
    exact ⟨e :: tail,.step same eA eInc (fun f hf hi => lowest f (Finset.mem_filter.mpr ⟨hf,hi⟩)) htail⟩
termination_by A.card
decreasing_by exact Finset.card_erase_lt_of_mem eA

/-- A step cancels itself and the earlier incident edges. The set is
computed from the walk and the local order, independently of the occupied
edges elsewhere in the graph. -/
def orderedParityCancelled (G : Graph V E) (rank : E → ℕ) (u : V) : List E → Finset E
  | [] => ∅
  | e :: tail => Finset.univ.filter (fun f => parityWalkIncident G u f ∧ rank f ≤ rank e) ∪
      orderedParityCancelled G rank (parityWalkNext G u e) tail

omit [Fintype V] in
theorem OrderedParityWalk.inter_cancelled {G : Graph V E} {rank : E → ℕ}
    (injective : Function.Injective rank) {A : Finset E} {u v : V} {p : List E}
    (walk : OrderedParityWalk G rank A u v p) :
    A ∩ orderedParityCancelled G rank u p = p.toFinset := by
  induction walk with
  | stop => simp [orderedParityCancelled]
  | @step A u v e tail _ eA eInc minE rest ih =>
    ext f
    rw [List.toFinset_cons]
    by_cases same : f = e
    · subst f
      simp [orderedParityCancelled,eA,eInc]
    · simp only [orderedParityCancelled,Finset.mem_inter,Finset.mem_union,Finset.mem_filter,
        Finset.mem_univ,true_and,Finset.mem_insert,same,false_or]
      have tailMem : f ∈ tail.toFinset ↔
          f ∈ A ∧ f ∈ orderedParityCancelled G rank (parityWalkNext G u e) tail := by
        rw [← ih,Finset.mem_inter]
        simp [same]
      rw [tailMem]
      constructor
      · rintro ⟨fA,⟨fInc,rankLe⟩ | cancelled⟩
        · exact (same (injective (le_antisymm rankLe (minE f fA fInc)))).elim
        · exact ⟨fA,cancelled⟩
      · exact fun h => ⟨h.1,Or.inr h.2⟩

omit [Fintype V] in
/-- Every parity configuration with the prescribed pattern on the
cancelled edges follows the same ordered walk. -/
theorem OrderedParityWalk.of_cancelledPattern {G : Graph V E} {rank : E → ℕ}
    (injective : Function.Injective rank) {A Q : Finset E} {u v : V} {p : List E}
    (walk : OrderedParityWalk G rank A u v p)
    (pattern : Q ∩ orderedParityCancelled G rank u p = p.toFinset) :
    OrderedParityWalk G rank Q u v p := by
  induction walk generalizing Q with
  | stop => exact .stop _ _
  | @step A u v e tail ne eA eInc minE rest ih =>
    have eQ : e ∈ Q := by
      have mem : e ∈ (e :: tail).toFinset := by simp
      exact (Finset.mem_inter.mp (pattern.symm ▸ mem)).1
    have Qfirst (f : E) (fQ : f ∈ Q) (fInc : parityWalkIncident G u f) : rank e ≤ rank f := by
      by_contra! less
      have fc : f ∈ orderedParityCancelled G rank u (e :: tail) :=
        Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,fInc,less.le⟩)
      have mem : f ∈ (e :: tail).toFinset := pattern ▸ Finset.mem_inter.mpr ⟨fQ,fc⟩
      exact (not_lt_of_ge (minE f ((OrderedParityWalk.step ne eA eInc minE rest).edges_subset mem) fInc)) less
    have tailPattern :
        Q.erase e ∩ orderedParityCancelled G rank (parityWalkNext G u e) tail = tail.toFinset := by
      ext f
      constructor
      · intro hf
        obtain ⟨out,hfQ⟩ := Finset.mem_erase.mp (Finset.mem_inter.mp hf).1
        have fc : f ∈ orderedParityCancelled G rank u (e :: tail) :=
          Finset.mem_union_right _ (Finset.mem_inter.mp hf).2
        have this : f ∈ (e :: tail).toFinset := pattern ▸ Finset.mem_inter.mpr ⟨hfQ,fc⟩
        simpa [List.toFinset_cons,out] using this
      · intro fT
        have h := Finset.mem_inter.mp ((rest.inter_cancelled injective).symm ▸ fT)
        have fQ : f ∈ Q := by
          have mem : f ∈ (e :: tail).toFinset := by simp [fT]
          exact (Finset.mem_inter.mp (pattern.symm ▸ mem)).1
        exact Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp h.1).1,fQ⟩,h.2⟩
    exact .step ne eQ eInc Qfirst (ih tailPattern)

theorem OrderedParityWalk.boundary {G : Graph V E} {rank : E → ℕ}
    {A : Finset E} {u v : V} {p : List E} (walk : OrderedParityWalk G rank A u v p) :
    (incident G).mulVecLin (edgeBits p.toFinset) = twoSource u v := by
  induction walk with
  | stop A u =>
    have empty : edgeBits (∅ : Finset E) = 0 := by
      funext e
      simp [edgeBits]
    rw [List.toFinset_nil,empty,map_zero]
    exact (ZModModule.add_self (Pi.single u 1)).symm
  | @step A u v e tail _ _ eInc _ rest ih =>
    have notin : e ∉ tail.toFinset := fun h =>
      (Finset.notMem_erase e A) (rest.edges_subset h)
    have bits : edgeBits (insert e tail.toFinset) = edgeBits tail.toFinset + edgeBits {e} := by
      funext f
      by_cases same : f = e
      · subst f
        simp [edgeBits,notin]
      · simp [edgeBits,same]
    rw [List.toFinset_cons,bits,map_add,boundary_singleton,ih]
    calc
      _ = (twoSource u v + twoSource (G.src e) (G.dst e)) + twoSource (G.src e) (G.dst e) :=
        congrArg (fun a => a + twoSource (G.src e) (G.dst e)) (parityWalk_step_sources G u v eInc).symm
      _ = _ := by rw [add_assoc,ZModModule.add_self,add_zero]

/-- Every realizable ordered trace has exactly the parity-cylinder
weight described by its traversed and cancelled sets. -/
theorem orderedParityWalkMass_eq_evenPartition (G : Graph V E) (rank : E → ℕ)
    (injective : Function.Injective rank) (x : E → ℝ) {H A : Finset E} {u v : V} {p : List E}
    (support : A ⊆ H) (walk : OrderedParityWalk G rank A u v p) :
    (∑ Q : Finset E, if Q ⊆ H ∧ (incident G).mulVecLin (edgeBits Q) = twoSource u v ∧
      OrderedParityWalk G rank Q u v p then sourceWeight x Q else 0) =
      sourceWeight x p.toFinset * sourceSumOn G x (H \ orderedParityCancelled G rank u p) 0 := by
  let C := orderedParityCancelled G rank u p
  have admissible : p.toFinset ⊆ H ∩ C := by
    rw [← walk.inter_cancelled injective]
    exact Finset.inter_subset_inter_right support
  rw [← sourceParityPrefixMass_eq_evenPartition G x admissible]
  unfold sourceParityPrefixMass
  apply Finset.sum_congr rfl
  intro Q _
  rw [walk.boundary]
  by_cases supported : Q ⊆ H
  · by_cases charge : (incident G).mulVecLin (edgeBits Q) = twoSource u v
    · have equiv : OrderedParityWalk G rank Q u v p ↔ Q ∩ C = p.toFinset :=
        ⟨fun h => h.inter_cancelled injective,walk.of_cancelledPattern injective⟩
      simp [supported,charge,equiv]
    · rw [ite_eq_right (fun h => charge h.2.1),ite_eq_right (fun h => charge h.2.2)]
  · simp [supported]

/-- If the retained graph still contains every traversed edge, the
probability weight of that exact trace can only increase upon deletion. -/
theorem orderedParityWalkMass_div_even_le_of_support_subset (G : Graph V E) (rank : E → ℕ)
    (injective : Function.Injective rank) (x : E → ℝ) (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1)
    {H J A : Finset E} {u v : V} {p : List E} (subset : H ⊆ J)
    (walk : OrderedParityWalk G rank A u v p) (traversed : p.toFinset ⊆ H) :
    let M (D : Finset E) :=
      ∑ Q : Finset E, if Q ⊆ D ∧ (incident G).mulVecLin (edgeBits Q) = twoSource u v ∧
        OrderedParityWalk G rank Q u v p then sourceWeight x Q else 0
    M J / sourceSumOn G x J 0 ≤ M H / sourceSumOn G x H 0 := by
  intro M
  let C := orderedParityCancelled G rank u p
  have pC : p.toFinset ⊆ C := (le_of_eq (walk.inter_cancelled injective).symm).trans Finset.inter_subset_right
  have retained := walk.of_cancelledPattern injective (Finset.inter_eq_left.mpr pC)
  have side (D : Finset E) (hD : p.toFinset ⊆ D) :
      M D = sourceWeight x p.toFinset * sourceSumOn G x (D \ C) 0 :=
    orderedParityWalkMass_eq_evenPartition G rank injective x hD retained
  rw [side J (traversed.trans subset),side H traversed,mul_div_assoc,mul_div_assoc]
  exact sourceParityPrefixWeight_le_of_support_subset G x hx p.toFinset C subset

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.NativeMagneticParityWalk

-- P1 SOURCE PaperA.NativeMagneticParityWalkSum block
/-
module

public import PaperA.NativeMagneticParityWalk

/-! Sum any finite selection of ordered traces. Each original parity
configuration contributes exactly once if its trace was selected. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.Ising

variable {V E : Type*} [Fintype V] [Fintype E]

theorem sum_orderedParityWalkMass_eq_selected (G : Graph V E) (rank : E → ℕ)
    (injective : Function.Injective rank) (x : E → ℝ) (H : Finset E) (u v : V)
    (traces : Finset (List E)) :
    (∑ p ∈ traces, ∑ Q : Finset E, if Q ⊆ H ∧ (incident G).mulVecLin (edgeBits Q) = twoSource u v ∧
      OrderedParityWalk G rank Q u v p then sourceWeight x Q else 0) =
      ∑ Q : Finset E, if Q ⊆ H ∧ (incident G).mulVecLin (edgeBits Q) = twoSource u v ∧
        (∃ p ∈ traces, OrderedParityWalk G rank Q u v p) then sourceWeight x Q else 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro Q _
  let valid (P : Prop) := Q ⊆ H ∧ (incident G).mulVecLin (edgeBits Q) = twoSource u v ∧ P
  let trace (p : List E) := OrderedParityWalk G rank Q u v p
  by_cases hit : valid (∃ p ∈ traces, trace p)
  · rw [ite_eq_left hit]
    obtain ⟨hQ,charge,p,pT,hp⟩ := hit
    calc
      _ = ∑ q ∈ traces, if q = p then sourceWeight x Q else 0 := by
        apply Finset.sum_congr rfl
        intro q _
        by_cases same : q = p
        · subst q
          rw [ite_eq_left ⟨hQ,charge,hp⟩,ite_eq_left rfl]
        · rw [ite_eq_right same,ite_eq_right (fun h => same (h.2.2.unique injective hp))]
      _ = _ := by simp [pT]
  · rw [ite_eq_right hit]
    apply Finset.sum_eq_zero
    intro p hp
    rw [ite_eq_right (fun h => hit ⟨h.1,h.2.1,p,hp,h.2.2⟩)]

theorem sum_orderedParityWalkMass_le_sourceSumOn (G : Graph V E) (rank : E → ℕ)
    (injective : Function.Injective rank) (x : E → ℝ) (hx : ∀ e, 0 ≤ x e)
    (H : Finset E) (u v : V) (traces : Finset (List E)) :
    (∑ p ∈ traces, ∑ Q : Finset E, if Q ⊆ H ∧ (incident G).mulVecLin (edgeBits Q) = twoSource u v ∧
      OrderedParityWalk G rank Q u v p then sourceWeight x Q else 0) ≤ sourceSumOn G x H (twoSource u v) := by
  rw [sum_orderedParityWalkMass_eq_selected G rank injective,sourceSumOn]
  apply Finset.sum_le_sum
  intro Q _
  by_cases h : Q ⊆ H ∧ (incident G).mulVecLin (edgeBits Q) = twoSource u v
  · rw [ite_eq_left h]
    split
    · exact le_rfl
    · exact Finset.prod_nonneg (fun e _ => hx e)
  · rw [ite_eq_right h,ite_eq_right (fun h' => h ⟨h'.1,h'.2.1⟩)]

theorem sum_orderedParityWalkMass_eq_sourceSumOn (G : Graph V E) (rank : E → ℕ)
    (injective : Function.Injective rank) (x : E → ℝ) (H : Finset E) (u v : V)
    (traces : Finset (List E))
    (cover : ∀ Q ⊆ H, (incident G).mulVecLin (edgeBits Q) = twoSource u v →
      ∀ p, OrderedParityWalk G rank Q u v p → p ∈ traces) :
    (∑ p ∈ traces, ∑ Q : Finset E, if Q ⊆ H ∧ (incident G).mulVecLin (edgeBits Q) = twoSource u v ∧
      OrderedParityWalk G rank Q u v p then sourceWeight x Q else 0) = sourceSumOn G x H (twoSource u v) := by
  rw [sum_orderedParityWalkMass_eq_selected G rank injective,sourceSumOn]
  apply Finset.sum_congr rfl
  intro Q _
  by_cases h : Q ⊆ H ∧ (incident G).mulVecLin (edgeBits Q) = twoSource u v
  · obtain ⟨p,hp⟩ := exists_orderedParityWalk_of_boundary G rank Q u v h.2
    rw [ite_eq_left h,ite_eq_left ⟨h.1,h.2,p,cover Q h.1 h.2 p hp,hp⟩]
  · rw [ite_eq_right h,ite_eq_right (fun h' => h ⟨h'.1,h'.2.1⟩)]

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.NativeMagneticParityWalkSum

-- P1 SOURCE PaperA.NativeMagneticResponseConcavity block
/-
module

public import PaperA.NativeFourDimensionalMagneticResponse
public import PaperA.IsingFiniteGHS
public import Mathlib.Analysis.Convex.Deriv

/-! Uniform-field GHS concavity and a cubic estimate when the
curvature bound is only needed above a linear magnetization bound. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.StaticWinding

noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.Ising

variable {V E : Type*} [Fintype V] [Fintype E]

theorem covarianceSum_eq_deriv_uniformField (G : Graph V E) (K : E → ℝ) (u : V) (t : ℝ) :
    deriv (uniformFieldMagnetization G K u) t =
      ∑ v, fieldIsingCovariance G K (fun _ => t) (siteSpin u) (siteSpin v) := by
  have coupling (s : ℝ) : isingAffineCouplings K (fun _ => 0) s = K := by
    funext e
    simp [isingAffineCouplings]
  have response := hasDerivAt_fieldIsingAverage_affine G K (fun _ => 0) (fun _ => 0) (fun _ => 1)
    (siteSpin u) t
  dsimp only at response
  simp only [coupling,mul_one,one_mul,zero_mul,Finset.sum_const_zero,zero_add] at response
  simp_rw [← uniformFieldMagnetization_eq_average] at response
  exact response.deriv

theorem deriv2_uniformFieldMagnetization_eq_tripleResponse (G : Graph V E) (K : E → ℝ) (u : V) (t : ℝ) :
    deriv (deriv (uniformFieldMagnetization G K u)) t =
      ∑ v, ∑ w, fieldTripleResponse G K (fun _ => t) u v w := by
  have each (v : V) :
      HasDerivAt (fun s => fieldIsingCovariance G K (fun _ => s) (siteSpin u) (siteSpin v))
        (∑ w, fieldTripleResponse G K (fun _ => t) u v w) t := by
    simpa only [zero_add,mul_one,one_mul] using
      hasDerivAt_fieldIsingCovariance_sites G K (fun _ => 0) (fun _ => 1) u v t
  have response := HasDerivAt.fun_sum (u := (Finset.univ : Finset V)) (fun v _ => each v)
  have equal : deriv (uniformFieldMagnetization G K u) =
      fun s => ∑ v, fieldIsingCovariance G K (fun _ => s) (siteSpin u) (siteSpin v) :=
    funext (covarianceSum_eq_deriv_uniformField G K u)
  rw [equal]
  exact response.deriv

theorem uniformFieldMagnetization_concaveOn (G : Graph V E) (K : E → ℝ)
    (ferro : ∀ e, 0 ≤ K e) (u : V) :
    ConcaveOn ℝ (Set.Ici 0) (uniformFieldMagnetization G K u) := by
  have smooth := uniformFieldMagnetization_contDiff G K u
  apply concaveOn_of_deriv2_nonpos (convex_Ici 0) smooth.continuous.continuousOn
    (smooth.differentiable (by decide)).differentiableOn
    smooth.differentiable_deriv_two.differentiableOn
  intro t ht
  have nonneg : 0 ≤ t := interior_subset ht
  change deriv (deriv (uniformFieldMagnetization G K u)) t ≤ 0
  rw [deriv2_uniformFieldMagnetization_eq_tripleResponse]
  apply Finset.sum_nonpos
  intro v _
  apply Finset.sum_nonpos
  intro w _
  rw [fieldTripleResponse_eq_centered]
  exact centeredSpin_triple_nonpos G K ferro (fun _ => t) (fun _ => nonneg) u v w

/-- At a positive uniform field, the susceptibility is bounded by the
magnetization divided by the field. This bound applies also when the
bond strengths of the graph have been weakened nonuniformly. -/
theorem uniformFieldSusceptibility_le_magnetization_bound_div (G : Graph V E)
    (K : E → ℝ) (ferro : ∀ e, 0 ≤ K e) (u : V) {t M : ℝ} (positive : 0 < t)
    (bound : uniformFieldMagnetization G K u t ≤ M) :
    (∑ v, fieldIsingCovariance G K (fun _ => t) (siteSpin u) (siteSpin v)) ≤ M/t := by
  let m := uniformFieldMagnetization G K u
  have zero : uniformFieldMagnetization G K u 0 = 0 :=
    fieldIsingMagnetization_zero G K (fun _ => 1) u
  have diff : DifferentiableAt ℝ m t := (uniformFieldMagnetization_contDiff G K u).differentiable (by decide) t
  have convex := (uniformFieldMagnetization_concaveOn G K ferro u).neg
  have secant := convex.slope_le_of_hasDerivAt (Set.mem_Ici.mpr (le_refl (0 : ℝ)))
    (Set.mem_Ici.mpr positive.le) positive diff.hasDerivAt.neg
  have lower : -(m t/t) ≤ -deriv m t := by
    simpa only [slope_def_field,Pi.neg_apply,m,zero,neg_zero,sub_zero,neg_div] using secant
  rw [← covarianceSum_eq_deriv_uniformField]
  exact (neg_le_neg_iff.mp lower).trans (div_le_div_of_nonneg_right bound positive.le)

private theorem linear_guard_of_endpoint {m : ℝ → ℝ} (concave : ConcaveOn ℝ (Set.Ici 0) m)
    (zero : m 0 = 0) {T t s : ℝ} (Tpos : 0 < T) (ht : t ∈ Set.Icc 0 T)
    (guard : s*T ≤ m T) : s*t ≤ m t := by
  let a := 1-t/T
  let b := t/T
  have b0 : 0 ≤ b := div_nonneg ht.1 Tpos.le
  have a0 : 0 ≤ a := sub_nonneg.mpr ((div_le_iff₀ Tpos).mpr (by simpa only [one_mul] using ht.2))
  have weights : a+b = 1 := by dsimp [a,b]; ring
  have secant := concave.2 (Set.mem_Ici.mpr (le_refl (0 : ℝ))) (Set.mem_Ici.mpr Tpos.le) a0 b0 weights
  change a*m 0+b*m T ≤ m (a*0+b*T) at secant
  have identity : b*T = t := div_mul_cancel₀ _ Tpos.ne'
  simp only [zero,mul_zero,zero_add,identity] at secant
  calc
    s*t = b*(s*T) := by rw [← identity]; ring
    _ ≤ b*m T := mul_le_mul_of_nonneg_left guard b0
    _ ≤ m t := secant

theorem magnetization_le_cubic_of_guarded_response {m : ℝ → ℝ} {a T s : ℝ}
    (apos : 0 < a) (Tpos : 0 < T) (zero : m 0 = 0)
    (concave : ConcaveOn ℝ (Set.Ici 0) m)
    (diff : ∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ m t)
    (positive : ∀ t ∈ Set.Icc 0 T, 0 < deriv m t)
    (diff₂ : ∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ (deriv m) t)
    (slope : ∀ t ∈ Set.Ioo 0 T, s*t ≤ m t → a*t*(deriv m t)^4 ≤ -deriv (deriv m) t) :
    m T ≤ max (s*T) (3*(2/(3*a))^(1/3 : ℝ)*T^(1/3 : ℝ)) := by
  by_cases high : s*T ≤ m T
  · have estimates (t : ℝ) (ht : t ∈ Set.Ioo 0 T) : a*t*(deriv m t)^4 ≤ -deriv (deriv m) t :=
      slope t ht (linear_guard_of_endpoint concave zero Tpos ⟨ht.1.le,ht.2.le⟩ high)
    exact (Xi.magnetization_le_cubic_of_response apos Tpos zero diff positive diff₂ estimates).trans
      (le_max_right _ _)
  · exact (le_of_not_ge high).trans (le_max_left _ _)

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.NativeMagneticResponseConcavity

-- P1 SOURCE PaperA.NativeMemoryThreshold block
/-
module

public import PaperA.NativeOrderedTwoSidedLifetime
public import PaperA.NativeStrictHotKMSLifetime
public import PaperA.NativeCriticalEncodingDeadline
public import PaperA.RelayChamberCriticalFiberGap
public import PaperA.RelayCriticalProtectionAtLatticeBox

/-! Operational endpoints for the prescribed thermal-frame memory (III.1).
The sharper critical lower endpoint uses the lattice plus-box estimate. -/

@[expose] public section
namespace PaperA.LowTemperature
noncomputable section

open scoped ENNReal Topology Matrix
open Filter PaperA.Targets PaperA.Ising PaperA.Ising.Xi PaperA.Ising.FreeLatticeBox
open PaperA.GibbsRegional PaperA.CompletePauliLift PaperA.LogicalFiber
open PaperA.ThermalFrameBridge PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.PauliQuotient PaperA.NativeDavies PaperA.PauliSlabScan PaperA.NativeCriticalEncoding
open PaperA.PairChainSurvival PaperA.Relay PaperA.Relay.Tube

private theorem native_frameLife_prescribed_le_optimal (F : NativeLowTemperatureFamily)
    (w ε : ℝ) (L : ℕ) :
    nativeLowTemperatureLife F w ε .prescribed L ≤ nativeLowTemperatureLife F w ε .optimal L := by
  by_cases hL : 5 ≤ L
  · rw [nativeLowTemperatureLife, dite_eq_left hL, nativeLowTemperatureLife, dite_eq_left hL]
    let : NeZero L := ⟨by omega⟩
    unfold lifetime
    refine iSup_le fun T => iSup_le fun hT => iSup_le fun good => ?_
    exact le_iSup_of_le T (le_iSup_of_le hT (le_iSup_of_le
      (fun t ht => (native_low_temperature_error_le_prescribed hL (F w L hL) w .optimal t).trans
        (good t ht)) le_rfl))
  · simp [nativeLowTemperatureLife, hL]

theorem native_memory_strict_cold (F : NativeLowTemperatureFamily) {w γ g ε : ℝ}
    (cold : plusCriticalPenalty < w) (hγ : 0 < γ) (hg : 0 < g) (hε : admissible ε)
    (cap : ∀ L [NeZero L] (hL : 5 ≤ L), (F w L hL).rates.gamma0 = γ)
    (floor : ∀ L [NeZero L] (hL : 5 ≤ L), NativeHomogeneousBathFloor hL (F w L hL) w g) :
    ∃ cMinus > (0 : ℝ), ∃ cPlus > (0 : ℝ), ∀ᶠ L : ℕ in atTop,
      ENNReal.ofReal (Real.exp (cMinus * (L : ℝ))) ≤
        ENNReal.ofReal γ * nativeLowTemperatureLife F w ε .prescribed L ∧
      ENNReal.ofReal γ * nativeLowTemperatureLife F w ε .prescribed L ≤
        ENNReal.ofReal γ * nativeLowTemperatureLife F w ε .optimal L ∧
      ENNReal.ofReal γ * nativeLowTemperatureLife F w ε .optimal L ≤
        ENNReal.ofReal (Real.exp (cPlus * (L : ℝ))) := by
  obtain ⟨l, hl, _, _, lower⟩ :=
    native_ordered_log_lifetime_linear F cold hγ hg hε cap floor .prescribed
  obtain ⟨_, _, u, hu, upper⟩ :=
    native_ordered_log_lifetime_linear F cold hγ hg hε cap floor .optimal
  let cMinus := l / 2
  let cPlus := u + |Real.log γ|
  have hm : 0 < cMinus := by dsimp [cMinus]; positivity
  have hp : 0 < cPlus := by dsimp [cPlus]; positivity
  refine ⟨cMinus, hm, cPlus, hp, ?_⟩
  have size : ∀ᶠ L : ℕ in atTop, max 1 (|Real.log γ| / cMinus) ≤ (L : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [lower, upper, size] with L lo hi large
  let P := nativeLowTemperatureLife F w ε .prescribed L
  let O := nativeLowTemperatureLife F w ε .optimal L
  have hP : 0 < P.toReal := ENNReal.toReal_pos lo.1.ne' lo.2.1.ne
  have hO : 0 < O.toReal := ENNReal.toReal_pos hi.1.ne' hi.2.1.ne
  have hOne : 1 ≤ (L : ℝ) := (le_max_left _ _).trans large
  have hClock : |Real.log γ| ≤ cMinus * (L : ℝ) := by
    simpa only [mul_comm (L : ℝ)] using
      (div_le_iff₀ hm).mp ((le_max_right _ _).trans large)
  have hlo : cMinus * (L : ℝ) ≤ Real.log (γ * P.toReal) := by
    rw [Real.log_mul hγ.ne' hP.ne']
    have low := lo.2.2.1
    change l * (L : ℝ) ≤ Real.log P.toReal at low
    have opposite := neg_abs_le (Real.log γ)
    dsimp only [cMinus] at hClock ⊢
    linarith only [hClock, low, opposite]
  have hhi : Real.log (γ * O.toReal) ≤ cPlus * (L : ℝ) := by
    rw [Real.log_mul hγ.ne' hO.ne']
    have high := hi.2.2.2
    change Real.log O.toReal ≤ u * (L : ℝ) at high
    have clock := (le_abs_self (Real.log γ)).trans
      (le_mul_of_one_le_right (abs_nonneg _) hOne)
    dsimp only [cPlus]
    rw [add_mul]
    linarith only [high, clock]
  have physicalLower := Real.exp_le_exp.mpr hlo
  rw [Real.exp_log (mul_pos hγ hP)] at physicalLower
  have physicalUpper := Real.exp_le_exp.mpr hhi
  rw [Real.exp_log (mul_pos hγ hO)] at physicalUpper
  refine ⟨?_, ?_, ?_⟩
  · have h := ENNReal.ofReal_le_ofReal physicalLower
    rw [ENNReal.ofReal_mul hγ.le, ENNReal.ofReal_toReal lo.2.1.ne] at h
    exact h
  · have h := native_frameLife_prescribed_le_optimal F w ε L
    gcongr
  · have h := ENNReal.ofReal_le_ofReal physicalUpper
    rw [ENNReal.ofReal_mul hγ.le, ENNReal.ofReal_toReal hi.2.1.ne] at h
    exact h

theorem native_memory_strict_hot (F : NativeLowTemperatureFamily) {w γ g ε : ℝ}
    (hw : 0 < w) (hot : w < plusCriticalPenalty) (hγ : 0 < γ) (hg : 0 < g) (hε : admissible ε)
    (cap : ∀ L [NeZero L] (hL : 5 ≤ L), (F w L hL).rates.gamma0 = γ)
    (floor : ∀ L [NeZero L] (hL : 5 ≤ L), NativeHomogeneousBathFloor hL (F w L hL) w g) :
    ∃ C > (0 : ℝ), ∃ p > (0 : ℝ), ∀ᶠ L : ℕ in atTop,
      ENNReal.ofReal (ε / (24 * (L : ℝ)^4)) ≤
        ENNReal.ofReal γ * nativeLowTemperatureLife F w ε .optimal L ∧
      ENNReal.ofReal γ * nativeLowTemperatureLife F w ε .optimal L ≤
        ENNReal.ofReal (C * (L : ℝ)^p) := by
  obtain ⟨q, rMin, c, _, A, L₀, hA, hr, bounds⟩ := native_strict_hot_kms_polynomial_lifetime hw hot hε
  obtain ⟨hAttempt, life, _⟩ := bounds F hγ hg cap floor
  let a := nativeRealizedAttemptFloor F w
  let r := filmGammaExponent q w c
  have hapos : 0 < a := hg.trans_le hAttempt
  refine ⟨γ * (A/a), by positivity, r+1, by linarith, ?_⟩
  filter_upwards [eventually_ge_atTop L₀, eventually_ge_atTop (1 : ℕ)] with L hL hL1
  obtain ⟨lo, hi⟩ := life L hL
  have hn : 1 ≤ (L : ℝ) := by exact_mod_cast hL1
  have lower : ENNReal.ofReal γ * ENNReal.ofReal (ε / (24 * γ * (L : ℝ)^4)) ≤
      ENNReal.ofReal γ * nativeLowTemperatureLife F w ε .optimal L := by gcongr
  have upper : ENNReal.ofReal γ * nativeLowTemperatureLife F w ε .optimal L ≤
      ENNReal.ofReal γ * ENNReal.ofReal ((A/a) * (L : ℝ)^r) := by gcongr
  rw [← ENNReal.ofReal_mul hγ.le] at lower upper
  have cancel : γ * (ε / (24 * γ * (L : ℝ)^4)) = ε / (24 * (L : ℝ)^4) := by
    field_simp [hγ.ne', (zero_lt_one.trans_le hn).ne']
  refine ⟨by simpa only [cancel] using lower, upper.trans ?_⟩
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_assoc]
  have hp : (L : ℝ)^r ≤ (L : ℝ)^(r+1) := Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  exact mul_le_mul_of_nonneg_left hp (by positivity)

theorem native_memory_critical_upper (F : NativeLowTemperatureFamily) {g ε : ℝ}
    (hg : 0 < g) (hε : admissible ε)
    (floor : ∀ L [NeZero L] (hL : 5 ≤ L),
      NativeHomogeneousBathFloor hL (F plusCriticalPenalty L hL) plusCriticalPenalty g) :
    ∃ C > (0 : ℝ), ∀ᶠ L : ℕ in atTop,
      nativeLowTemperatureLife F plusCriticalPenalty ε .optimal L ≤
        ENNReal.ofReal (Real.exp (C * Real.sqrt ((L : ℝ)*Real.log L)) / g) := by
  let w := plusCriticalPenalty
  let B := 6*(20790+639*w)
  let A := Real.log (Real.sqrt 4095 / (replacementThreshold - ε)) / gw w
  let C := B + |Real.log A|
  have hw : 0 < w := nativeXiPaperPenalty_pos plusCriticalCoupling_pos
  have hB : 0 < B := by dsimp [B]; positivity
  have hgw := (gw_bounds w).1
  have hA : 0 < A := div_pos (replacement_log_pos hε) hgw
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  have large : ∀ᶠ L : ℕ in atTop, Real.exp 1 ≤ (L : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop (5 : ℕ), large,
    nativeLogicalFiberGap_ge_through_plusCriticalPenalty_eventually] with L hL hLarge hGap
  let : NeZero L := ⟨by omega⟩
  let F₀ := F w L hL
  let S := Real.sqrt ((L : ℝ)*Real.log L)
  let gap := g * gw w * Real.exp (-(B*S))
  have gapPos : 0 < gap := by dsimp [gap]; positivity
  have compare (x : PauliClass L) (a : SingleFaceLabel L) :
      g ≤ CompletePauliLift.rate hL (fun _ => w) (fun _ => w) F₀.rates.rate x a *
        (1 + Real.exp (-bohrDrop hL (fun _ => w) (fun _ => w) a (syndrome hL x))) := by
    have atFloor := floor L hL a (syndrome hL x)
    refine atFloor.trans (le_mul_of_one_le_right (hg.le.trans atFloor) ?_)
    linarith only [Real.exp_pos (-bohrDrop hL (fun _ => w) (fun _ => w) a (syndrome hL x))]
  have form (f : PauliClass L → ℝ) (hf : logicalAverage hL f = 0) :
      gap * weightedNormSq hL (fun _ => w) (fun _ => w) f ≤
        dirichletForm hL (fun _ => w) (fun _ => w) F₀.rates.rate f := by
    have reference : gap ≤ nativeLogicalFiberGap hL w g := hGap hL hw le_rfl hg
    exact (native_fiber_lower_mul_normSq_le hL w g gap hg.le reference f hf).trans
      (attemptScaledHeatBathForm_le hL w g F₀.rates.rate compare f)
  have bound := native_optimalLifetime_le_of_fiberGap hL (fun _ => w) (fun _ => w) F₀.rates.rate
    F₀.rates.rate_nonneg F₀.rates.kms F₀.lambShift F₀.lambShift_allowed F₀.lambShift_selfAdjoint
    (canonicalR1BFullData hL) F₀.basis F₀.basis_isometry F₀.basis_code gap gapPos form ε hε.1 hε.2
  rw [nativeLowTemperatureLife, dite_eq_left hL]
  refine bound.trans (ENNReal.ofReal_le_ofReal ?_)
  have oneL : 1 ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have oneLog : 1 ≤ Real.log (L : ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hLarge
  have oneS : 1 ≤ S := (Real.le_sqrt (by norm_num) (by positivity)).mpr
    (by simpa only [one_pow] using one_le_mul_of_one_le_of_one_le oneL oneLog)
  have hLogA := (le_abs_self (Real.log A)).trans (le_mul_of_one_le_right (abs_nonneg _) oneS)
  have logBound : B*S + Real.log A ≤ C*S := by dsimp only [C]; rw [add_mul]; linarith only [hLogA]
  have expBound := Real.exp_le_exp.mpr logBound
  rw [Real.exp_add, Real.exp_log hA] at expBound
  calc
    _ = (Real.exp (B*S) * A) / g := by
      dsimp only [gap, A]
      rw [Real.exp_neg]
      field_simp [hg.ne', hgw.ne', (Real.exp_pos (B*S)).ne']
    _ ≤ _ := div_le_div_of_nonneg_right expBound hg.le

private theorem prescribed_lifetime_lower_of_linear_error {L : ℕ} [NeZero L]
    (hL : 5 ≤ L) (F : NativeLowTemperatureData hL) (w : ℝ) {ε B : ℝ}
    (hε : 0 < ε) (hB : 0 < B)
    (bound : ∀ t ≥ 0, nativeLowTemperatureError hL F w .prescribed t ≤ B * t) :
    ENNReal.ofReal (ε / B) ≤ lifetime (nativeLowTemperatureError hL F w .prescribed) ε := by
  apply lifetime_lower_of_interval_bound _ _ _ (div_nonneg hε.le hB.le)
  intro t ht
  calc
    _ ≤ B * t := bound t ht.1
    _ ≤ B * (ε / B) := mul_le_mul_of_nonneg_left ht.2 hB.le
    _ = ε := by field_simp [hB.ne']

private theorem native_frameLife_prescribed_lower_no_jump (F : NativeLowTemperatureFamily)
    {w γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε)
    (cap : ∀ L [NeZero L] (hL : 5 ≤ L), (F w L hL).rates.gamma0 = γ) :
    ∀ᶠ L : ℕ in atTop, ENNReal.ofReal (ε / (24 * γ * (L : ℝ)^4)) ≤
      nativeLowTemperatureLife F w ε .prescribed L := by
  filter_upwards [eventually_ge_atTop (5 : ℕ)] with L hL
  let : NeZero L := ⟨by omega⟩
  let F₀ := F w L hL
  have size : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have fullMass : syndromeEventMass (fun _ => w) (fun _ => w)
      (fun s => s ∉ (∅ : Set (Syndrome (L := L)))) ≤ 1 := by
    have normalized := (syndromeGibbsLaw (L := L) (fun _ => w) (fun _ => w)).normalized
    simpa [syndromeEventMass, syndromeGibbsLaw_weight] using normalized.le
  rw [nativeLowTemperatureLife, dite_eq_left hL]
  apply prescribed_lifetime_lower_of_linear_error hL F₀ w hε (by positivity)
  intro t ht
  have h := (native_thermal_frame_interface hL F₀ (fun _ => w) (fun _ => w)
    ∅ (by simp) fullMass t ht).2
  change nativeLowTemperatureError hL F₀ w .prescribed t ≤
    min 2 (24 * F₀.rates.gamma0 * t * (L : ℝ)^4 * 1) at h
  rw [show F₀.rates.gamma0 = γ from cap L hL, mul_one, mul_right_comm (24 * γ)] at h
  exact h.trans (min_le_right _ _)

theorem native_memory_critical_log_rate_zero (F : NativeLowTemperatureFamily) {γ g ε : ℝ}
    (hγ : 0 < γ) (hg : 0 < g) (hε : admissible ε)
    (cap : ∀ L [NeZero L] (hL : 5 ≤ L), (F plusCriticalPenalty L hL).rates.gamma0 = γ)
    (floor : ∀ L [NeZero L] (hL : 5 ≤ L),
      NativeHomogeneousBathFloor hL (F plusCriticalPenalty L hL) plusCriticalPenalty g)
    (X : Readout) :
    Tendsto (fun L : ℕ => Real.log ((nativeLowTemperatureLife F plusCriticalPenalty ε X L).toReal)
      / (L : ℝ)) atTop (𝓝 0) := by
  let w := plusCriticalPenalty
  let a := ε / (24 * γ)
  obtain ⟨C, hC, hi⟩ := native_memory_critical_upper F hg hε floor
  have lo := native_frameLife_prescribed_lower_no_jump F hγ hε.1 cap
  have ha : 0 < a := div_pos hε.1 (by positivity)
  have lowerLimit : Tendsto (fun L : ℕ => Real.log (a / (L : ℝ)^4) / (L : ℝ)) atTop (𝓝 0) := by
    simpa only [zero_mul, Real.exp_zero, mul_one] using log_poly_exp_rate a 0 ha 4
  have hCast : Tendsto (fun L : ℕ => (L : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLogDiv : Tendsto (fun v : ℝ => Real.log v/v) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
  have sqrtLimit : Tendsto (fun L : ℕ => C * Real.sqrt (Real.log (L : ℝ)/(L : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, Real.sqrt_zero, mul_zero] using
      ((Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.comp (hLogDiv.comp hCast)).const_mul C
  have constLimit : Tendsto (fun L : ℕ => Real.log g / (L : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero.comp hCast).const_mul (Real.log g)
  let upper (L : ℕ) := Real.exp (C * Real.sqrt ((L : ℝ)*Real.log L)) / g
  have upperLimit : Tendsto (fun L => Real.log (upper L) / (L : ℝ)) atTop (𝓝 0) := by
    apply (by simpa only [sub_zero] using sqrtLimit.sub constLimit :
      Tendsto (fun L : ℕ => C * Real.sqrt (Real.log (L : ℝ)/(L : ℝ)) - Real.log g / (L : ℝ))
        atTop (𝓝 0)).congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with L hL
    have hn : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
    have hh : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast hL)
    have root : Real.sqrt ((L : ℝ)*Real.log L) / (L : ℝ) =
        Real.sqrt (Real.log (L : ℝ)/(L : ℝ)) := by
      rw [Real.sqrt_div hh, Real.sqrt_mul hn.le, mul_comm (Real.sqrt (L : ℝ)),
        mul_div_assoc, Real.sqrt_div_self, div_eq_mul_inv]
    dsimp only [upper]
    rw [Real.log_div (Real.exp_pos _).ne' hg.ne', Real.log_exp, sub_div, mul_div_assoc, root]
  have sandwich : ∀ᶠ L : ℕ in atTop,
      Real.log (a / (L : ℝ)^4) / (L : ℝ) ≤
        Real.log ((nativeLowTemperatureLife F w ε X L).toReal) / (L : ℝ) ∧
      Real.log ((nativeLowTemperatureLife F w ε X L).toReal) / (L : ℝ) ≤
        Real.log (upper L) / (L : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ), lo, hi] with L hL lo hi
    let T := nativeLowTemperatureLife F w ε X L
    have hn : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
    have m := native_frameLife_prescribed_le_optimal F w ε L
    have low : ENNReal.ofReal (a / (L : ℝ)^4) ≤ T := by
      rw [show a / (L : ℝ)^4 = ε / (24 * γ * (L : ℝ)^4) from div_div _ _ _]
      cases X
      · exact lo
      · exact lo.trans m
    have high : T ≤ ENNReal.ofReal (upper L) := by
      cases X
      · exact m.trans hi
      · exact hi
    have finite : T < ⊤ := high.trans_lt ENNReal.ofReal_lt_top
    have loPos : 0 < a / (L : ℝ)^4 := by positivity
    have hiPos : 0 < upper L := by dsimp [upper]; positivity
    have loReal := ENNReal.toReal_mono finite.ne low
    have hiReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top high
    rw [ENNReal.toReal_ofReal loPos.le] at loReal
    rw [ENNReal.toReal_ofReal hiPos.le] at hiReal
    exact ⟨div_le_div_of_nonneg_right (Real.log_le_log loPos loReal) hn.le,
      div_le_div_of_nonneg_right (Real.log_le_log (loPos.trans_le loReal) hiReal) hn.le⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lowerLimit upperLimit
    (sandwich.mono fun _ h => h.1) (sandwich.mono fun _ h => h.2)

/-- The critical lower endpoint follows from the uniform lattice plus-box
magnetization bound at the Ising critical coupling. -/
theorem native_memory_critical_lower_of_lattice_plus (F : NativeLowTemperatureFamily)
    {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε)
    (cap : ∀ L [NeZero L] (hL : 5 ≤ L), (F plusCriticalPenalty L hL).rates.gamma0 = γ)
    {A : ℝ} (hA : 0 < A) {r₀ : ℕ}
    (plusEstimate : ∀ r : ℕ, r₀ ≤ r →
      latticeBoxPlus ⟨plusCriticalCoupling, plusCriticalCoupling_pos.le⟩ r ≤
        A * Real.sqrt (Real.log (r : ℝ)^5) / (r : ℝ)) :
    ∃ C > (0 : ℝ), ∀ᶠ L : ℕ in atTop,
      ENNReal.ofReal (ε / (C * γ * (L : ℝ)^2 * (Real.log L)^5)) ≤
        nativeLowTemperatureLife F plusCriticalPenalty ε .prescribed L := by
  let w := plusCriticalPenalty
  let C := 12288 * (96 * A)^2
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (max 96 (48*r₀))] with L hLarge
  have hL : 5 ≤ L := (by norm_num : 5 ≤ 96).trans ((le_max_left _ _).trans hLarge)
  let : NeZero L := ⟨by omega⟩
  let F₀ := F w L hL
  have hLog : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < L by omega))
  rw [nativeLowTemperatureLife, dite_eq_left hL]
  apply prescribed_lifetime_lower_of_linear_error hL F₀ w hε (by positivity)
  intro t ht
  have decoded := (native_critical_protection_of_lattice_plus_estimate hL hLarge
    (Kc := ⟨plusCriticalCoupling, plusCriticalCoupling_pos.le⟩) (w := w)
    plusCriticalCoupling_pos le_rfl F₀.rates F₀.lambShift F₀.lambShift_allowed
    F₀.lambShift_selfAdjoint F₀.basis F₀.basis_isometry F₀.basis_code A hA.le plusEstimate t ht).2
  change nativeLowTemperatureError hL F₀ w .prescribed t ≤
    min 2 (C * F₀.rates.gamma0 * t * (L : ℝ)^2 * (Real.log L)^5) at decoded
  rw [show F₀.rates.gamma0 = γ from cap L hL,
    show C * γ * t * (L : ℝ)^2 * (Real.log L)^5 =
      (C * γ * (L : ℝ)^2 * (Real.log L)^5) * t by ring] at decoded
  exact decoded.trans (min_le_right _ _)

end
end PaperA.LowTemperature

-/
-- P1 END PaperA.NativeMemoryThreshold

-- P1 SOURCE PaperA.NativeTorusMagneticCurvature block
/-
module

public import PaperA.NativeFourDimensionalInverseSusceptibility
public import PaperA.NativeMagneticResponseConcavity
public import PaperA.NativeMemoryThreshold
public import PaperA.NativeTorusMagneticDilutionLinear
public import PaperA.NativeMagneticDoubleHitSummation
public import PaperA.NativeMagneticBoundaryDeletion

section NativeFourDimensionalGuardedMagneticResponse

/-! Appendix O.3 from a finite-periodic magnetic response restricted to
fields above the linear magnetization threshold in the response inequality. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.CompletePauliLift

noncomputable section
open scoped Classical NNReal
open Filter PaperA.Ising.Xi PaperA.Ising.GaussianReflection PaperA.Ising.FreeLatticeBox
open PaperA.Cubical PaperA.FK.Torus PaperA.Ising.StaticWinding PaperA.Ising.Torus PaperA.LowTemperature

/-- Curvature on the native periodic graph is required where magnetization
is at least twice the product of the field and the zero-field bubble. -/
def NativeRayGuardedMagneticBubbleResponseLower : Prop :=
  ∃ a > (0 : ℝ), ∃ dMax > (0 : ℝ),
    ∀ δ ∈ Set.Ioo 0 dMax, δ < plusCriticalCoupling →
      ∀ᶠ N : ℕ in atTop, ∀ [NeZero (2*N)], ∀ _ : 5 ≤ 2*N,
        ∀ u : Vertex (2*N), ∀ t ∈ Set.Ioo 0 (9*δ),
          let K := plusCriticalCoupling-δ
          let m := uniformFieldMagnetization (graph (2*N)) (fun _ => K) u
          let β := torusBubble (2*N) K
          2*t*β ≤ m t → a/(1+β)^3*t*(deriv m t)^4 ≤ -deriv (deriv m) t

theorem nativeSubcriticalRayMagnetizationUpper_of_guardedMagneticBubble
    (input : NativeRayGuardedMagneticBubbleResponseLower) :
    ∃ C ≥ (1 : ℝ), ∃ hMax > (0 : ℝ), hMax ≤ 1 ∧ hMax ≤ plusCriticalCoupling ∧
      NativeSubcriticalRayMagnetizationUpper C hMax := by
  obtain ⟨B,Bpos,bubble⟩ :=
    native_eventually_torusBubble_le_log_deficit nativeInverseSusceptibilityLower
  obtain ⟨a,aPos,dMax,dMaxPos,response⟩ := input
  let a' := a/B^3
  have a'Pos : 0 < a' := div_pos aPos (pow_pos Bpos 3)
  let hMax := min (dMax/2) (min (plusCriticalCoupling/4) (Real.exp (-1)))
  have hMaxPos : 0 < hMax :=
    lt_min (by positivity) (lt_min (by positivity [plusCriticalCoupling_pos]) (Real.exp_pos _))
  have small : hMax ≤ Real.exp (-1) := (min_le_right _ _).trans (min_le_right _ _)
  have near : hMax < plusCriticalCoupling/2 :=
    ((min_le_right (dMax/2) _).trans (min_le_left _ _)).trans_lt (by linarith only [plusCriticalCoupling_pos])
  have hMaxK : hMax < plusCriticalCoupling := near.trans (by linarith only [plusCriticalCoupling_pos])
  have hMaxOne : hMax ≤ 1 := small.trans (by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by norm_num))
  let D := (2/(3*a'))^(1/3 : ℝ)
  let cubicConstant := 6*D*(9 : ℝ)^(1/3 : ℝ)
  let C := max 1 (max (36*B) cubicConstant)
  refine ⟨C,le_max_left _ _,hMax,hMaxPos,hMaxOne,hMaxK.le,?_⟩
  intro h hp hK hMax'
  have less : h < plusCriticalCoupling := hMax'.trans_lt hMaxK
  have valid : h ∈ Set.Ioo 0 dMax :=
    ⟨hp,(hMax'.trans (min_le_left _ _)).trans_lt (by linarith only [dMaxPos])⟩
  have z : Real.log h ≤ -1 := (Real.log_le_iff_le_exp hp).mpr (hMax'.trans small)
  let L := |Real.log h|
  have LOne : (1 : ℝ) ≤ L := by
    unfold L
    rw [abs_of_nonpos (by linarith only [z] : Real.log h ≤ 0)]
    linarith only [z]
  have logPos : 0 < 1+L := by linarith only [LOne]
  have rate : 0 < a'/(1+L)^3 := div_pos a'Pos (pow_pos logPos 3)
  let k := plusCriticalCoupling-h
  have kMem : k ∈ Set.Ioo (plusCriticalCoupling/2) plusCriticalCoupling := by
    have half := hMax'.trans_lt near
    exact ⟨by dsimp [k]; linarith only [half],sub_lt_self _ hp⟩
  unfold latticeBulkMagnetization
  apply ciSup_le
  intro r
  obtain ⟨N,hResponse,hBubble,hSize⟩ :=
    ((response h valid less).and ((bubble k kMem).and (eventually_ge_atTop (2*r+5)))).exists
  letI : NeZero (2*N) := ⟨by omega⟩
  have large : 5 ≤ 2*N := by omega
  let i := boxEmbedding large (show 2*r+1 ≤ 2*N by omega)
  let G := graph (2*N)
  let K : BoxBond r → ℝ := fun _ => k
  let J : Bond (2*N) → ℝ := fun _ => k
  let u := i.vertex (center r)
  let m := uniformFieldMagnetization G J u
  let β := torusBubble (2*N) k
  have ferro₁ (e : BoxBond r) : 0 ≤ K e := sub_nonneg.mpr hK
  have ferro₂ (e : Bond (2*N)) : 0 ≤ J e := sub_nonneg.mpr hK
  have comparison := field_magnetization_le_of_embedding i
    (K := K) (J := J) (b := fun _ => 9*h) (c := fun _ => 9*h)
    ferro₁ ferro₂ (fun _ => by positivity) (fun _ => by positivity) (fun _ => le_rfl) (fun _ => le_rfl) (center r)
  have coupling : latticeFreeBoxField ⟨k,sub_nonneg.mpr hK⟩ r (9*h) ≤ m (9*h) :=
    comparison.trans_eq (uniformFieldMagnetization_eq_average G J u (9*h)).symm
  have βNonneg : 0 ≤ β := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have βPos : 0 < 1+β := by linarith only [βNonneg]
  have upper := hBubble large
  rw [show plusCriticalCoupling-k = h by unfold k; ring] at upper
  have denominator : (1+β)^3 ≤ (B*(1+L))^3 := pow_le_pow_left₀ βPos.le upper 3
  have ratio := div_le_div_of_nonneg_left aPos.le (pow_pos βPos 3) denominator
  rw [mul_pow,← div_div] at ratio
  have slope (t : ℝ) (ht : t ∈ Set.Ioo 0 (9*h)) (guard : (2*β)*t ≤ m t) :
      a'/(1+L)^3*t*(deriv m t)^4 ≤ -deriv (deriv m) t := by
    have bound : a'/(1+L)^3*t*(deriv m t)^4 ≤ a/(1+β)^3*t*(deriv m t)^4 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ratio ht.1.le) (by positivity)
    have responseGuard : 2*t*β ≤ m t := by
      convert guard using 1
      ring
    exact bound.trans (hResponse large u t ht responseGuard)
  have smooth := uniformFieldMagnetization_contDiff G J u
  have integrated := magnetization_le_cubic_of_guarded_response (m := m) rate
    (show 0 < 9*h by positivity) (fieldIsingMagnetization_zero G J (fun _ => 1) u)
    (uniformFieldMagnetization_concaveOn G J ferro₂ u)
    (fun t _ => smooth.differentiable (by decide) t)
    (fun t _ => deriv_uniformFieldMagnetization_pos G J ferro₂ u t)
    (fun t _ => smooth.differentiable_deriv_two t) slope
  have identity : (2/(3*(a'/(1+L)^3)))^(1/3 : ℝ) = D*(1+L) := by
    have split : 2/(3*(a'/(1+L)^3)) = (2/(3*a'))*(1+L)^3 := by
      field_simp [a'Pos.ne',logPos.ne']
    rw [split,Real.mul_rpow (by positivity) (by positivity),← Real.rpow_natCast _ 3,
      ← Real.rpow_mul logPos.le]
    norm_num [D]
  rw [identity,Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 9) hp.le] at integrated
  have collapse : 1+L ≤ 2*L := by linarith only [LOne]
  have linear : (2*β)*(9*h) ≤ (36*B)*(h^(1/3 : ℝ)*L) := by
    have power : h ≤ h^(1/3 : ℝ) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge hp (hMax'.trans hMaxOne) (by norm_num : (1/3 : ℝ) ≤ 1)
    have absorb : β ≤ 2*B*L := calc
      β ≤ B*(1+L) := by linarith only [upper]
      _ ≤ 2*B*L := by nlinarith only [mul_le_mul_of_nonneg_left collapse Bpos.le]
    calc
      (2*β)*(9*h) ≤ (2*(2*B*L))*(9*h) := by
        gcongr
      _ ≤ 36*B*(h^(1/3 : ℝ)*L) := by
        have := mul_le_mul_of_nonneg_left power (show 0 ≤ 36*B*L by positivity)
        nlinarith only [this]
  have cubic : 3*(D*(1+L))*((9 : ℝ)^(1/3 : ℝ)*h^(1/3 : ℝ)) ≤
      cubicConstant*(h^(1/3 : ℝ)*L) := by
    have weighted := mul_le_mul_of_nonneg_left collapse
      (show 0 ≤ 3*D*(9 : ℝ)^(1/3 : ℝ)*h^(1/3 : ℝ) by positivity)
    unfold cubicConstant
    nlinarith only [weighted]
  have scale : 0 ≤ h^(1/3 : ℝ)*L := by positivity
  exact coupling.trans (integrated.trans (max_le
    (linear.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right 1 _)) scale))
    (cubic.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right 1 _)) scale))))

/-- Appendix O.3 with the guarded finite-periodic magnetic response
as its sole remaining Ising input. -/
theorem native_critical_protection_of_guardedMagneticBubble
    (magneticResponse : NativeRayGuardedMagneticBubbleResponseLower) : UniformNativeCriticalProtection := by
  obtain ⟨C,hC,hMax,hMaxPos,hMaxOne,hMaxK,ray⟩ :=
    nativeSubcriticalRayMagnetizationUpper_of_guardedMagneticBubble magneticResponse
  exact native_critical_protection_of_susceptibility_inputs_and_ray hC hMaxPos hMaxOne hMaxK
    nativeInverseSusceptibilityLower nativeNoCutSusceptibilityLower_of_reflectionAverage ray

end
end PaperA.CompletePauliLift

end
end NativeFourDimensionalGuardedMagneticResponse

section NativeMemoryThresholdFromProtection

/-! Assemble the three regimes of the main threshold theorem from
the native uniform critical protection estimate. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.LowTemperature
noncomputable section
open scoped Classical ENNReal Topology Matrix
open Filter PaperA.Targets PaperA.Ising PaperA.Ising.Xi PaperA.Ising.FreeLatticeBox
open PaperA.GibbsRegional PaperA.CompletePauliLift PaperA.LogicalFiber
open PaperA.ThermalFrameBridge PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.PauliQuotient PaperA.NativeDavies PaperA.PauliSlabScan PaperA.NativeCriticalEncoding

/-- Convert uniform decoded protection to the sharp critical lower
endpoint for the prescribed readout. -/
theorem native_memory_critical_lower_of_uniform_protection
    (protection : UniformNativeCriticalProtection) (F : NativeLowTemperatureFamily)
    {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε)
    (cap : ∀ L [NeZero L] (hL : 5 ≤ L), (F plusCriticalPenalty L hL).rates.gamma0 = γ) :
    ∃ C > (0 : ℝ), ∀ᶠ L : ℕ in atTop,
      ENNReal.ofReal (ε / (C * γ * (L : ℝ)^2 * (Real.log L)^5)) ≤
        nativeLowTemperatureLife F plusCriticalPenalty ε .prescribed L := by
  obtain ⟨C,hC,large⟩ := protection
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (5 : ℕ),large] with L hL hProtect
  let _ : NeZero L := ⟨by omega⟩
  let F₀ := F plusCriticalPenalty L hL
  let B := C * γ * (L : ℝ)^2 * (Real.log L)^5
  have size : 1 < (L : ℝ) := by exact_mod_cast (show 1 < L by omega)
  have logPos := Real.log_pos size
  have Bpos : 0 < B := by unfold B; positivity
  rw [nativeLowTemperatureLife,dite_eq_left hL]
  change ENNReal.ofReal (ε/B) ≤ lifetime (nativeLowTemperatureError hL F₀ plusCriticalPenalty .prescribed) ε
  apply lifetime_lower_of_interval_bound _ _ _ (div_nonneg hε.le Bpos.le)
  intro t ht
  have decoded := (hProtect hL plusCriticalPenalty le_rfl F₀.rates F₀.lambShift F₀.lambShift_allowed
    F₀.lambShift_selfAdjoint F₀.basis F₀.basis_isometry F₀.basis_code t ht.1).2
  change nativeLowTemperatureError hL F₀ plusCriticalPenalty .prescribed t ≤
    min 2 (C*F₀.rates.gamma0*t*(L : ℝ)^2*(Real.log L)^5) at decoded
  rw [show F₀.rates.gamma0 = γ from cap L hL,show C*γ*t*(L : ℝ)^2*(Real.log L)^5 = B*t by unfold B; ring] at decoded
  calc
    _ ≤ B*t := decoded.trans (min_le_right _ _)
    _ ≤ B*(ε/B) := mul_le_mul_of_nonneg_left ht.2 Bpos.le
    _ = ε := by field_simp [Bpos.ne']

private theorem prescribed_le_optimal (F : NativeLowTemperatureFamily) (w ε : ℝ) (L : ℕ) :
    nativeLowTemperatureLife F w ε .prescribed L ≤ nativeLowTemperatureLife F w ε .optimal L := by
  by_cases hL : 5 ≤ L
  · rw [nativeLowTemperatureLife,dite_eq_left hL,nativeLowTemperatureLife,dite_eq_left hL]
    let _ : NeZero L := ⟨by omega⟩
    unfold lifetime
    refine iSup_le fun T => iSup_le fun hT => iSup_le fun good => ?_
    exact le_iSup_of_le T (le_iSup_of_le hT (le_iSup_of_le
      (fun t ht => (native_low_temperature_error_le_prescribed hL (F w L hL) w .optimal t).trans
        (good t ht)) le_rfl))
  · simp [nativeLowTemperatureLife,hL]

/-- All three regimes of the thermal-frame threshold statement for a
fixed finite homogeneous penalty and the same complete bath. -/
def NativeThermalFrameThreshold (F : NativeLowTemperatureFamily) (w γ g ε : ℝ) : Prop :=
  let P := nativeLowTemperatureLife F w ε .prescribed
  let O := nativeLowTemperatureLife F w ε .optimal
  (plusCriticalPenalty < w →
    ∃ cMinus > (0 : ℝ), ∃ cPlus > (0 : ℝ), ∀ᶠ L : ℕ in atTop,
      ENNReal.ofReal (Real.exp (cMinus * (L : ℝ))) ≤ ENNReal.ofReal γ * P L ∧
      ENNReal.ofReal γ * P L ≤ ENNReal.ofReal γ * O L ∧
      ENNReal.ofReal γ * O L ≤ ENNReal.ofReal (Real.exp (cPlus * (L : ℝ)))) ∧
  (w < plusCriticalPenalty →
    ∃ C > (0 : ℝ), ∃ p > (0 : ℝ), ∀ᶠ L : ℕ in atTop,
      ENNReal.ofReal (ε / (24 * (L : ℝ)^4)) ≤ ENNReal.ofReal γ * O L ∧
      ENNReal.ofReal γ * O L ≤ ENNReal.ofReal (C * (L : ℝ)^p)) ∧
  (w = plusCriticalPenalty →
    (∃ C > (0 : ℝ), ∀ᶠ L : ℕ in atTop,
      ENNReal.ofReal (ε / (C * γ * (L : ℝ)^2 * (Real.log L)^5)) ≤ P L ∧
      P L ≤ O L ∧ O L ≤ ENNReal.ofReal (Real.exp (C * Real.sqrt ((L : ℝ)*Real.log L)) / g)) ∧
    ∀ X : Readout, Tendsto (fun L : ℕ => Real.log ((nativeLowTemperatureLife F w ε X L).toReal)
      / (L : ℝ)) atTop (𝓝 0))

theorem native_thermal_frame_threshold_of_uniform_protection
    (protection : UniformNativeCriticalProtection) (F : NativeLowTemperatureFamily)
    {w γ g ε : ℝ} (hw : 0 < w) (hγ : 0 < γ) (hg : 0 < g) (hε : admissible ε)
    (cap : ∀ L [NeZero L] (hL : 5 ≤ L), (F w L hL).rates.gamma0 = γ)
    (floor : ∀ L [NeZero L] (hL : 5 ≤ L), NativeHomogeneousBathFloor hL (F w L hL) w g) :
    NativeThermalFrameThreshold F w γ g ε := by
  refine ⟨fun cold => native_memory_strict_cold F cold hγ hg hε cap floor,
    fun hot => native_memory_strict_hot F hw hot hγ hg hε cap floor,?_⟩
  intro critical
  subst w
  refine ⟨?_,native_memory_critical_log_rate_zero F hγ hg hε cap floor⟩
  obtain ⟨Cl,hCl,lo⟩ := native_memory_critical_lower_of_uniform_protection protection F hγ hε.1 cap
  obtain ⟨Cu,hCu,hi⟩ := native_memory_critical_upper F hg hε floor
  let C := max Cl Cu
  refine ⟨C,hCl.trans_le (le_max_left _ _),?_⟩
  filter_upwards [eventually_ge_atTop (5 : ℕ),lo,hi] with L hL lo hi
  have size : 1 < (L : ℝ) := by exact_mod_cast (show 1 < L by omega)
  have logPos := Real.log_pos size
  have denomPos : 0 < Cl * γ * (L : ℝ)^2 * (Real.log L)^5 := by positivity
  have low := ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left hε.1.le denomPos
    (show Cl * γ * (L : ℝ)^2 * (Real.log L)^5 ≤ C * γ * (L : ℝ)^2 * (Real.log L)^5 by
      gcongr; exact le_max_left _ _))
  have high := ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (show Cu ≤ C from le_max_right _ _)
      (Real.sqrt_nonneg ((L : ℝ) * Real.log L)))) hg.le)
  exact ⟨low.trans lo,prescribed_le_optimal F plusCriticalPenalty ε L,hi.trans high⟩

/-- The main threshold theorem with the same sole magnetic input as
Appendix O.3. -/
theorem native_thermal_frame_threshold_of_guardedMagneticBubble
    (response : NativeRayGuardedMagneticBubbleResponseLower) (F : NativeLowTemperatureFamily)
    {w γ g ε : ℝ} (hw : 0 < w) (hγ : 0 < γ) (hg : 0 < g) (hε : admissible ε)
    (cap : ∀ L [NeZero L] (hL : 5 ≤ L), (F w L hL).rates.gamma0 = γ)
    (floor : ∀ L [NeZero L] (hL : 5 ≤ L), NativeHomogeneousBathFloor hL (F w L hL) w g) :
    NativeThermalFrameThreshold F w γ g ε :=
  native_thermal_frame_threshold_of_uniform_protection
    (native_critical_protection_of_guardedMagneticBubble response) F hw hγ hg hε cap floor

end
end PaperA.LowTemperature

end
end NativeMemoryThresholdFromProtection

section NativeTorusMagneticCurvature

/-! The finite periodic magnetic response, optimized over dilution.
It supplies the final analytic input of the critical protection bound. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.GaussianReflection
noncomputable section
open scoped Classical BigOperators NNReal
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus
open PaperA.Ising.StaticWinding PaperA.Ising.FreeLatticeBox

variable {L : ℕ} [NeZero L]

private theorem torusBubble_ge_one (K : ℝ≥0) : 1 ≤ torusBubble L (K : ℝ) := by
  have tanh0 : 0 ≤ Real.tanh (K : ℝ) := by
    rcases K.property.eq_or_lt with h | h
    · have zero : (K : ℝ) = 0 := h.symm
      rw [zero,Real.tanh_zero]
    · exact (PaperA.Ising.Xi.native_xi_positive_tanh h).le
  have zero : torusSpatialCorrelation (K : ℝ) (0 : Vertex L) = 1 := by
    exact (isingCorrelation_eq_source (graph L) (fun _ => (K : ℝ)) (fun _ => K.property) 0 0).trans
      (sourceCorrelation_self (graph L) (fun _ => Real.tanh (K : ℝ)) (fun _ => tanh0) 0)
  have term := Finset.single_le_sum (f := fun z : Vertex L => (torusSpatialCorrelation (K : ℝ) z)^2)
    (fun z _ => sq_nonneg _) (Finset.mem_univ (0 : Vertex L))
  simpa only [zero,one_pow,torusBubble] using term

set_option maxHeartbeats 1300000 in
/-- The magnetic field curvature with the periodic bubble factor and
explicit constants uniform on a closed interval of couplings. -/
theorem torusMagneticCurvature_ge_guarded (hL : 5 ≤ L) (K t : ℝ≥0) (o : Vertex L)
    {kMin kMax : ℝ} (kPos : 0 < kMin) (low : kMin ≤ (K : ℝ)) (high : (K : ℝ) ≤ kMax)
    (tPos : 0 < (t : ℝ)) :
    let m := uniformFieldMagnetization (graph L) (fun _ => (K : ℝ)) o
    let B := torusBubble L (K : ℝ)
    let a := 8*kMin/(1+16*kMax)
    let c := 12288*kMax^2+a+1
    2*(t : ℝ)*B ≤ m (t : ℝ) →
      a^2/(4*c)/(1+B)^3*(t : ℝ)*(deriv m (t : ℝ))^4 ≤ -deriv (deriv m) (t : ℝ) := by
  intro m B a c guard
  let G := graph L
  let M := m (t : ℝ)
  let χ := deriv m (t : ℝ)
  let D := deriv (fun s : ℝ => uniformFieldMagnetization G (fun _ => s) o (t : ℝ)) (K : ℝ)
  let N := (Fintype.card (Vertex L) : ℝ)
  let T := magneticTotalAnchoredPairMass G (fun _ => K) (fun _ => t)
  let A := magneticSitePairQuadratic G (fun _ => K) t M
  let R := ∑ u, ∑ k, ∑ r, ∑ x, A u k * magneticDoubleHitMass G (fun _ => K) (fun _ => t) r x u k
  let Q := -deriv (deriv m) (t : ℝ)
  have kMaxPos := kPos.trans_le (low.trans high)
  have Npos : 0 < N := by
    change 0 < (Fintype.card (Vertex L) : ℝ)
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨(0 : Vertex L)⟩)
  have Bpos : 0 < B := zero_lt_one.trans_le (torusBubble_ge_one K)
  have Mpos : 0 < M := (by positivity : 0 < 2*(t : ℝ)*B).trans_le guard
  have aPos : 0 < a := by unfold a; positivity
  have cPos : 0 < c := by unfold c; positivity
  have ca : a ≤ 2*c := by unfold c; nlinarith only [aPos, sq_nonneg kMax]
  have translated (u : Vertex L) : uniformFieldMagnetization G (fun _ => (K : ℝ)) u = m :=
    funext fun s => uniformFieldMagnetization_torus_eq hL (K : ℝ) s u o
  have cap (u : Vertex L) : uniformFieldMagnetization G (fun _ => (K : ℝ)) u (t : ℝ) ≤ M :=
    le_of_eq (congrFun (translated u) (t : ℝ))
  have siteSum (u : Vertex L) : (∑ y, fieldIsingCovariance G (fun _ => (K : ℝ)) (fun _ => (t : ℝ))
      (siteSpin u) (siteSpin y)) = χ := by
    exact (covarianceSum_eq_deriv_uniformField G (fun _ => (K : ℝ)) u (t : ℝ)).symm.trans
      (congrArg (fun f => deriv f (t : ℝ)) (translated u))
  have χ0 : 0 ≤ χ := by
    rw [← siteSum o]
    exact Finset.sum_nonneg fun y _ => fieldIsingCovariance_site_nonneg G _ (fun _ => K.property) _ o y
  have field : (t : ℝ)*χ ≤ M := by
    have h := uniformFieldSusceptibility_le_magnetization_bound_div G (fun _ => (K : ℝ))
      (fun _ => K.property) o tPos (cap o)
    rw [siteSum] at h
    exact (by simpa only [mul_comm] using (le_div_iff₀ tPos).mp h)
  have moment : χ^2 ≤ T/N := by
    apply (le_div_iff₀ Npos).mpr
    have h := magneticTotalAnchoredPairMass_ge_susceptibilitySquares G (fun _ => K) (fun _ => t)
    simp_rw [siteSum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
    simpa only [N,T,mul_comm] using h
  have T0 : 0 ≤ T := by
    exact (mul_nonneg (sq_nonneg χ) Npos.le).trans ((le_div_iff₀ Npos).mp moment)
  have flip (y : Vertex L) : fieldIsingCovariance G (fun _ => (K : ℝ)) (fun _ => (t : ℝ))
      (siteSpin y) (siteSpin o) =
      fieldIsingCovariance G (fun _ => (K : ℝ)) (fun _ => (t : ℝ)) (siteSpin o) (siteSpin y) := by
    unfold fieldIsingCovariance
    rw [show (fun σ => siteSpin y σ * siteSpin o σ) = (fun σ => siteSpin o σ * siteSpin y σ)
      from funext fun _ => mul_comm _ _,mul_comm]
  have slope := deriv_torusMagnetization_ge_guarded hL K t o guard
  change 4*M*(∑ y, fieldIsingCovariance G (fun _ => (K : ℝ)) (fun _ => (t : ℝ))
    (siteSpin y) (siteSpin o)) / (1 + 16*(K : ℝ)*B) ≤ D at slope
  have sumFlip : (∑ y, fieldIsingCovariance G (fun _ => (K : ℝ)) (fun _ => (t : ℝ))
      (siteSpin y) (siteSpin o)) = χ :=
    (Finset.sum_congr rfl fun y _ => flip y).trans (siteSum o)
  rw [sumFlip] at slope
  have denom : 0 < 1 + 16*(K : ℝ)*B := by positivity
  have D0 : 0 ≤ D := (div_nonneg (by positivity) denom.le).trans slope
  have linear : a*M*χ/(1+B) ≤ 2*(K : ℝ)*D := by
    have ordered : 1 + 16*(K : ℝ)*B ≤ (1+16*kMax)*(1+B) := by
      have h := mul_le_mul_of_nonneg_right high Bpos.le
      nlinarith only [h, Bpos.le, kMaxPos.le]
    calc
      _ = (2*kMin)*(4*M*χ/((1+16*kMax)*(1+B))) := by
        unfold a
        have h₁ : 0 < 1+16*kMax := by positivity
        have h₂ : 0 < 1+B := by positivity
        field_simp [h₁.ne',h₂.ne'] <;> ring
      _ ≤ (2*kMin)*D := mul_le_mul_of_nonneg_left
        ((div_le_div_of_nonneg_left (by positivity) denom ordered).trans slope) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by gcongr) D0
  let row := 3072*(K : ℝ)^2*(M^2/(t : ℝ))*B
  have rowBound (u : Vertex L) : (∑ k, A u k * isingCorrelation G (fun _ => (K : ℝ)) u k) ≤ row :=
    sum_torusMagneticSitePairQuadratic_row_le_bubble hL K t M u
  have colBound (k : Vertex L) : (∑ u, A u k * isingCorrelation G (fun _ => (K : ℝ)) u k) ≤ row := by
    have same : (∑ u, A u k * isingCorrelation G (fun _ => (K : ℝ)) u k) =
        ∑ u, A k u * isingCorrelation G (fun _ => (K : ℝ)) k u := by
      apply Finset.sum_congr rfl
      intro u _
      rw [show A u k = A k u from magneticSitePairQuadratic_torus_symm K t M u k,isingCorrelation_swap]
    exact same.trans_le (rowBound k)
  have Rbound : R ≤ 2*row*T := sum_magneticDoubleHitMass_le_anchoredMass G (fun _ => K) (fun _ => t)
    A row (fun u k => Finset.sum_nonneg fun ef _ => mul_nonneg
      (mul_nonneg (bondEndpointCount_nonneg G ef.1 u) (bondEndpointCount_nonneg G ef.2 k))
      (magneticBondQuadratic_nonneg G (fun _ => K) t M Mpos.le ef.1 ef.2)) rowBound colBound
  have Rfactor : 4*row ≤ c*(1+B)*M^2/(t : ℝ) := by
    have sq : (K : ℝ)^2 ≤ kMax^2 := by gcongr
    have first : 12288*(K : ℝ)^2 ≤ c := by
      unfold c
      nlinarith only [sq,aPos]
    have second : 12288*(K : ℝ)^2*B ≤ c*(1+B) := by
      exact (mul_le_mul_of_nonneg_right first Bpos.le).trans
        (mul_le_mul_of_nonneg_left (by linarith) cPos.le)
    have final := mul_le_mul_of_nonneg_right second (show 0 ≤ M^2/(t : ℝ) by positivity)
    convert final using 1
    · unfold row
      ring
    · ring
  have quadratic : 2*R ≤ (c*(1+B)*M^2/(t : ℝ))*T := by
    have h := mul_le_mul_of_nonneg_left Rbound (show 0 ≤ (2 : ℝ) by norm_num)
    exact (h.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_right Rfactor T0)
  have estimates (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
      (p*(a*M*χ/(1+B)) - p^2*(c*(1+B)*M^2/(t : ℝ)))*(T/N) ≤ Q := by
    let pairs (u : Vertex L) := ∑ r, ∑ x, magneticAnchoredPairMass G (fun _ => K) (fun _ => t) u r x
    have linearSum : (∑ u, magneticSiteLinear G (fun _ => K) t u * pairs u) = (2*(K : ℝ)*D)*T := by
      calc
        _ = ∑ u, (2*(K : ℝ)*D) * pairs u := Finset.sum_congr rfl fun u _ =>
          congrArg (· * pairs u) (magneticSiteLinear_torus_eq_couplingSlope hL K t u o)
        _ = _ := (Finset.mul_sum _ _ _).symm
    have curvatureSum : (∑ u, -deriv (deriv (uniformFieldMagnetization G (fun _ => (K : ℝ)) u))
        (t : ℝ)) = N*Q := by
      calc
        _ = ∑ _ : Vertex L, Q := Finset.sum_congr rfl fun u _ =>
          congrArg (fun f => -deriv (deriv f) (t : ℝ)) (translated u)
        _ = _ := by simp only [N,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    have emitted := sum_neg_deriv2_uniformFieldMagnetization_ge_endpointDilution G (fun _ => K)
      t tPos M Mpos.le cap p hp
    change 2*((p/2)*(∑ u, magneticSiteLinear G (fun _ => K) t u * pairs u) - p^2*R) ≤
      ∑ u, -deriv (deriv (uniformFieldMagnetization G (fun _ => (K : ℝ)) u)) (t : ℝ) at emitted
    rw [linearSum,curvatureSum] at emitted
    have hl := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left linear hp.1) T0
    have hr := mul_le_mul_of_nonneg_left quadratic (sq_nonneg p)
    apply le_of_mul_le_mul_right _ Npos
    calc
      _ = p*(a*M*χ/(1+B))*T - p^2*((c*(1+B)*M^2/(t : ℝ))*T) := by
        field_simp [Npos.ne'] <;> ring
      _ ≤ p*(2*(K : ℝ)*D)*T - p^2*(2*R) := sub_le_sub hl hr
      _ = 2*((p/2)*(2*(K : ℝ)*D*T) - p^2*R) := by ring
      _ ≤ Q*N := emitted.trans_eq (mul_comm _ _)
  exact magneticCurvature_of_dilution_controls tPos Mpos χ0 Bpos.le aPos cPos ca field moment estimates

end
end PaperA.Ising.GaussianReflection

namespace PaperA.CompletePauliLift
noncomputable section
open scoped Classical NNReal
open Filter PaperA.Ising.Xi PaperA.Ising.GaussianReflection PaperA.Ising.StaticWinding
open PaperA.Cubical PaperA.FK.Torus PaperA.LowTemperature

/-- The required ray bound follows from the uniform periodic response
on the interval from half the critical coupling to the critical coupling. -/
theorem nativeRayGuardedMagneticBubbleResponseLower : NativeRayGuardedMagneticBubbleResponseLower := by
  let k := plusCriticalCoupling
  let a := 8*(k/2)/(1+16*k)
  let c := 12288*k^2+a+1
  have kPos : 0 < k := plusCriticalCoupling_pos
  have aPos : 0 < a := by unfold a; positivity
  have cPos : 0 < c := by unfold c; positivity
  refine ⟨a^2/(4*c),by positivity,k/2,by positivity,?_⟩
  intro δ hδ _
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with N _
  intro _ large o t ht
  dsimp only
  intro guard
  let K : ℝ≥0 := ⟨k-δ,by linarith only [kPos,hδ.2]⟩
  let field : ℝ≥0 := ⟨t,ht.1.le⟩
  exact torusMagneticCurvature_ge_guarded large K field o (show 0 < k/2 by positivity)
    (show k/2 ≤ (K : ℝ) by change k/2 ≤ k-δ; linarith only [hδ.2])
    (show (K : ℝ) ≤ k from sub_le_self _ hδ.1.le) ht.1 guard

/-- Proposition O.3 for every homogeneous penalty at or above the
transition. -/
theorem native_critical_protection : UniformNativeCriticalProtection :=
  native_critical_protection_of_guardedMagneticBubble nativeRayGuardedMagneticBubbleResponseLower

end
end PaperA.CompletePauliLift

namespace PaperA.LowTemperature
noncomputable section
open PaperA.Targets PaperA.Ising.Xi
open PaperA.CompletePauliLift PaperA.NativeDavies PaperA.PairChainSurvival PaperA.Relay PaperA.Relay.Tube

/-- The three native lifetime regimes of III.1. -/
theorem native_thermal_frame_threshold (F : NativeLowTemperatureFamily)
    {w γ g ε : ℝ} (hw : 0 < w) (hγ : 0 < γ) (hg : 0 < g) (hε : admissible ε)
    (cap : ∀ L [NeZero L] (hL : 5 ≤ L), (F w L hL).rates.gamma0 = γ)
    (floor : ∀ L [NeZero L] (hL : 5 ≤ L), NativeHomogeneousBathFloor hL (F w L hL) w g) :
    NativeThermalFrameThreshold F w γ g ε :=
  native_thermal_frame_threshold_of_uniform_protection native_critical_protection F hw hγ hg hε cap floor

end
end PaperA.LowTemperature

end
end NativeTorusMagneticCurvature
-/
-- P1 END PaperA.NativeTorusMagneticCurvature

-- P1 SOURCE PaperA.NativeTorusMagneticDilutionLinear block
/-
module

public import PaperA.NativeMagneticDoubleHit
public import PaperA.NativeMagneticSlopeBondFeedback
public import PaperA.NativeMagneticDilutionLocal
public import PaperA.NativeTorusSusceptibilitySummation
public import PaperA.NativeTorusMagneticSlopeSummation
public import PaperA.IsingStaticFieldRelabel

section NativeMagneticRootedDilutionWeight

/-! Express the field curvature and the extra hits using the same
rooted current probabilities. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators ENNReal NNReal
open PaperA.FK PaperA.Ising PaperA.Relay.Current

variable {V E : Type*} [Fintype V] [Fintype E]

def magneticRootedClusterWeight (G : Graph V E) (K : E → ℝ≥0) (b : V → ℝ≥0)
    (o x : V) (S : Finset (Option V)) : ℝ :=
  let H := fieldGhostGraph G
  let J := Sum.elim K b
  if none ∉ S then (rootedPairMass H J (some o) (some x) S).toReal /
    ((currentPartition H Finset.univ J 0).toReal)^2 else 0

theorem magneticRootedClusterWeight_nonneg (G : Graph V E) (K : E → ℝ≥0) (b : V → ℝ≥0)
    (o x : V) (S : Finset (Option V)) : 0 ≤ magneticRootedClusterWeight G K b o x S := by
  unfold magneticRootedClusterWeight
  split
  · exact div_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  · exact le_rfl

set_option maxHeartbeats 600000 in
theorem magneticDoubleHitMass_eq_rootedClusterWeights (G : Graph V E) (K : E → ℝ≥0) (b : V → ℝ≥0)
    (o x u k : V) :
    magneticDoubleHitMass G K b o x u k =
      ∑ S, if some u ∈ S ∧ some k ∈ S then magneticRootedClusterWeight G K b o x S else 0 := by
  let H := fieldGhostGraph G
  let J := Sum.elim K b
  let a := twoSource (some o) (some x)
  let eligible (S : Finset (Option V)) := none ∉ S ∧ some u ∈ S ∧ some k ∈ S
  let W := rootedPairMass H J (some o) (some x)
  have equivalent (q : E ⊕ V → ℕ) :
      some o ∉ totalCurrentRootCluster H q none ↔ none ∉ totalCurrentRootCluster H q (some o) := by
    simp only [mem_totalCurrentRootCluster,← componentOf_eq_iff_reach]
    exact ⟨Ne.symm,Ne.symm⟩
  have events :
      (fun q => some o ∉ totalCurrentRootCluster H q none ∧
        some u ∈ totalCurrentRootCluster H q (some o) ∧ some k ∈ totalCurrentRootCluster H q (some o)) =
      (fun q => eligible (totalCurrentRootCluster H q (some o))) := by
    funext q
    apply propext
    apply and_congr_left
    intro _
    exact equivalent q
  have split := totalCurrentEventMass_sum_over_clusters H J a 0 (some o) eligible
  change _ = ∑ S, @ite ℝ≥0∞ (eligible S) (Classical.propDecidable _) (W S) 0 at split
  unfold magneticDoubleHitMass
  dsimp only
  rw [events,split,ENNReal.toReal_sum]
  · rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro S _
    by_cases h : none ∉ S <;> by_cases hit : some u ∈ S ∧ some k ∈ S <;>
      simp [eligible,h,hit,magneticRootedClusterWeight,W,H,J]
  · intro S _
    by_cases h : eligible S
    · rw [ite_eq_left h]
      exact eventMass_ne_top_on_full_graph H J _ _ _
    · simp [h]

set_option maxHeartbeats 650000 in
/-- The twice-differentiated magnetization is the averaged loss of the
real deleted-component Gibbs law. -/
theorem neg_deriv2_uniformFieldMagnetization_eq_rootedDilutionLoss (G : Graph V E)
    (K : E → ℝ≥0) (t : ℝ≥0) (o : V) :
    -deriv (deriv (uniformFieldMagnetization G (fun d => K d) o)) (t : ℝ) =
      2 * ∑ x, ∑ S, magneticRootedClusterWeight G K (fun _ => t) o x S *
        magneticClusterSiteTotalLoss G K t S := by
  let H := fieldGhostGraph G
  let J : E ⊕ V → ℝ≥0 := Sum.elim K (fun _ => t)
  let Z := ((currentPartition H Finset.univ J 0).toReal)^2
  let W (x : V) := rootedPairMass H J (some o) (some x)
  let loss (S : Finset (Option V)) (y : V) :=
    fieldIsingAverage G (fun d => K d) (fun _ => (t : ℝ)) (siteSpin y) -
      magneticClusterExteriorMagnetization G K (fun _ => t) S y
  have form (x y : V) :
      magneticClusterMagnetizationLoss G K (fun _ => t) o x y =
        ∑ S, magneticRootedClusterWeight G K (fun _ => t) o x S * loss S y := by
    have eq := magneticClusterMagnetizationLoss_eq_sum G K (fun _ => t) o x y
    dsimp only at eq
    change _ = (∑ S : Finset (Option V), if some o ∈ S ∧ none ∉ S
      then (W x S).toReal * loss S y else 0) / Z at eq
    rw [eq,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro S _
    by_cases h : none ∉ S
    · by_cases root : some o ∈ S
      · rw [ite_eq_left ⟨root,h⟩,show magneticRootedClusterWeight G K (fun _ => t) o x S =
          (W x S).toReal/Z from ite_eq_left h]
        ring
      · have zero : W x S = 0 := rootedPairMass_eq_zero_of_missing_endpoint H J (some o) (some x) S
          (fun h => root h.1)
        rw [ite_eq_right (fun hs => root hs.1),show magneticRootedClusterWeight G K (fun _ => t) o x S =
          (W x S).toReal/Z from ite_eq_left h,zero]
        simp
    · rw [ite_eq_right (fun hs => h hs.2),show magneticRootedClusterWeight G K (fun _ => t) o x S =
        0 from ite_eq_right h]
      simp
  rw [neg_deriv2_uniformFieldMagnetization_eq_two_magneticClusterLoss_sum]
  simp_rw [form]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  simp only [magneticClusterSiteTotalLoss,Finset.mul_sum,loss]

end
end PaperA.Ising.StaticWinding

end
end NativeMagneticRootedDilutionWeight

section NativeMagneticDilutionAssembly

/-! Record the endpoints of the incident physical bonds before
averaging over the original rooted current component. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators NNReal
open PaperA.FK PaperA.Ising

variable {V E : Type*} [Fintype V] [Fintype E]

def bondEndpointCount (G : Graph V E) (e : E) (u : V) : ℝ :=
  (if u = G.src e then 1 else 0) + (if u = G.dst e then 1 else 0)

omit [Fintype V] [Fintype E] in
theorem bondEndpointCount_nonneg (G : Graph V E) (e : E) (u : V) : 0 ≤ bondEndpointCount G e u := by
  have f (v : V) : 0 ≤ (if u = v then (1 : ℝ) else 0) := by split <;> norm_num
  exact add_nonneg (f _) (f _)

def magneticSiteLinear (G : Graph V E) (K : E → ℝ≥0) (t : ℝ≥0) (u : V) : ℝ :=
  ∑ e, bondEndpointCount G e u * magneticBondLinear G K t e

def magneticSitePairQuadratic (G : Graph V E) (K : E → ℝ≥0) (t : ℝ≥0) (M : ℝ) (u k : V) : ℝ :=
  ∑ ef : E × E, bondEndpointCount G ef.1 u * bondEndpointCount G ef.2 k *
    magneticBondQuadratic G K t M ef.1 ef.2

theorem magneticBondLinear_nonneg (G : Graph V E) (K : E → ℝ≥0) (t : ℝ≥0) (e : E) :
    0 ≤ magneticBondLinear G K t e :=
  mul_nonneg (K e).property (Finset.sum_nonneg fun y _ =>
    fieldIsingCovariance_site_bond_nonneg G K (fun _ => t) y e)

theorem bondEndpointCorrelationSum_nonneg (G : Graph V E) (K : E → ℝ≥0) (e f : E) :
    0 ≤ bondEndpointCorrelationSum G K e f :=
  add_nonneg (add_nonneg (add_nonneg (zeroFieldCorrelation_nonneg G K _ _)
    (zeroFieldCorrelation_nonneg G K _ _)) (zeroFieldCorrelation_nonneg G K _ _))
    (zeroFieldCorrelation_nonneg G K _ _)

theorem magneticBondQuadratic_nonneg (G : Graph V E) (K : E → ℝ≥0) (t : ℝ≥0)
    (M : ℝ) (hM : 0 ≤ M) (e f : E) : 0 ≤ magneticBondQuadratic G K t M e f :=
  mul_nonneg (mul_nonneg (K e).property (K f).property)
    (mul_nonneg (by norm_num) (mul_nonneg
      (mul_nonneg (div_nonneg hM t.property) (bondEndpointCorrelationSum_nonneg G K e f)) hM))

omit [Fintype E] in
private theorem sum_endpointCount_in_component (G : Graph V E) (e : E) (S : Finset (Option V)) :
    (∑ u, if some u ∈ S then bondEndpointCount G e u else 0) =
      (if some (G.src e) ∈ S then 1 else 0) + (if some (G.dst e) ∈ S then 1 else 0) := by
  have entry (u : V) :
      (if some u ∈ S then bondEndpointCount G e u else 0) =
        (if u = G.src e then (if some (G.src e) ∈ S then 1 else 0) else 0) +
        (if u = G.dst e then (if some (G.dst e) ∈ S then 1 else 0) else 0) := by
    have piece (v : V) :
        (if some u ∈ S then (if u = v then (1 : ℝ) else 0) else 0) =
          if u = v then (if some v ∈ S then 1 else 0) else 0 := by
      by_cases h : u = v <;> simp [h]
    rw [← piece (G.src e),← piece (G.dst e)]
    by_cases h : some u ∈ S <;> simp [bondEndpointCount,h]
  simp_rw [entry,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

set_option maxHeartbeats 800000 in
/-- The sampled loss as a linear endpoint term minus a two-endpoint
remainder. Both endpoints of an incident bond may contribute. -/
theorem magneticClusterSiteTotalLoss_ge_endpointDilution (G : Graph V E) (K : E → ℝ≥0)
    (t : ℝ≥0) (positive : 0 < (t : ℝ)) (M : ℝ) (hM : 0 ≤ M)
    (meanCap : ∀ y, uniformFieldMagnetization G (fun d => K d) y (t : ℝ) ≤ M)
    (S : Finset (Option V)) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (p / 2)*(∑ u, if some u ∈ S then magneticSiteLinear G K t u else 0) -
        p^2*(∑ q : V × V, if some q.1 ∈ S ∧ some q.2 ∈ S then magneticSitePairQuadratic G K t M q.1 q.2 else 0) ≤
      magneticClusterSiteTotalLoss G K t S := by
  let C := clusterIncidentBonds G S
  let L := magneticBondLinear G K t
  let T := magneticBondQuadratic G K t M
  let d (e : E) (u : V) := if some u ∈ S then bondEndpointCount G e u else 0
  let N (e : E) := ∑ u, d e u
  have N0 (e : E) : 0 ≤ N e := Finset.sum_nonneg fun u _ => by
    change 0 ≤ if some u ∈ S then _ else _
    split
    · exact bondEndpointCount_nonneg G e u
    · exact le_rfl
  have Ncap (e : E) : N e ≤ 2*(if e ∈ C then (1 : ℝ) else 0) := by
    rw [show N e = _ from sum_endpointCount_in_component G e S]
    by_cases a : some (G.src e) ∈ S <;> by_cases b : some (G.dst e) ∈ S <;>
      norm_num [C,clusterIncidentBonds,a,b]
  have Nhit (e : E) (he : e ∈ C) : 1 ≤ N e := by
    rw [show N e = _ from sum_endpointCount_in_component G e S]
    rcases (Finset.mem_filter.mp he).2 with a | b
    · by_cases h : some (G.dst e) ∈ S <;> norm_num [a,h]
    · by_cases h : some (G.src e) ∈ S <;> norm_num [b,h]
  have linear : (∑ u, if some u ∈ S then magneticSiteLinear G K t u else 0) = ∑ e, N e * L e := by
    calc
      _ = ∑ u, ∑ e, d e u * L e := by
        apply Finset.sum_congr rfl
        intro u _
        by_cases hu : some u ∈ S <;> simp [hu,d,L,magneticSiteLinear]
      _ = _ := by rw [Finset.sum_comm]; simp [N,Finset.sum_mul]
  have quadratic :
      (∑ q : V × V, if some q.1 ∈ S ∧ some q.2 ∈ S then magneticSitePairQuadratic G K t M q.1 q.2 else 0) =
        ∑ ef : E × E, (N ef.1 * N ef.2) * T ef.1 ef.2 := by
    calc
      _ = ∑ q : V × V, ∑ ef : E × E, (d ef.1 q.1 * d ef.2 q.2) * T ef.1 ef.2 := by
        apply Finset.sum_congr rfl
        rintro ⟨u,k⟩ _
        by_cases hu : some u ∈ S <;> by_cases hk : some k ∈ S <;>
          simp [hu,hk,d,T,magneticSitePairQuadratic]
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro ef _
        simp only [Fintype.sum_prod_type,N,Finset.sum_mul,Finset.mul_sum,mul_assoc]
        rw [Finset.sum_comm]
  have leading : (∑ e, N e * L e) ≤ 2*(∑ e ∈ C, L e) := by
    rw [Finset.mul_sum]
    have bound := Finset.sum_le_sum (s := (Finset.univ : Finset E))
      (fun e _ => mul_le_mul_of_nonneg_right (Ncap e) (magneticBondLinear_nonneg G K t e))
    refine bound.trans_eq ?_
    conv_rhs => rw [show C = (Finset.univ : Finset E).filter (fun e => e ∈ C) by ext e; simp,
      Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : e ∈ C <;> simp [h,L]
  have remainder :
      (∑ ef : E × E, if ef.1 ∈ C ∧ ef.2 ∈ C ∧ ef.1 ≠ ef.2 then T ef.1 ef.2 else 0) ≤
        ∑ ef : E × E, (N ef.1 * N ef.2)*T ef.1 ef.2 := by
    apply Finset.sum_le_sum
    rintro ⟨e,f⟩ _
    by_cases h : e ∈ C ∧ f ∈ C ∧ e ≠ f
    · rw [ite_eq_left h]
      exact le_mul_of_one_le_left (magneticBondQuadratic_nonneg G K t M hM e f)
        (one_le_mul_of_one_le_of_one_le (Nhit e h.1) (Nhit f h.2.1))
    · rw [ite_eq_right h]
      exact mul_nonneg (mul_nonneg (N0 e) (N0 f)) (magneticBondQuadratic_nonneg G K t M hM e f)
  rw [linear,quadratic]
  have first := mul_le_mul_of_nonneg_left leading (div_nonneg hp.1 (by norm_num : (0 : ℝ) ≤ 2))
  have second := mul_le_mul_of_nonneg_left remainder (sq_nonneg p)
  have old := magneticClusterSiteTotalLoss_ge_dilution G K t positive M hM meanCap S p hp
  change p*(∑ e ∈ C, L e) - p^2*(∑ ef : E × E,
    if ef.1 ∈ C ∧ ef.2 ∈ C ∧ ef.1 ≠ ef.2 then T ef.1 ef.2 else 0) ≤ _ at old
  nlinarith only [first,second,old]

private theorem sum_weighted_indicator {S I : Type*} [Fintype S] [Fintype I]
    (w : S → ℝ) (f : I → ℝ) (A : S → I → Prop) [∀ s i, Decidable (A s i)] :
    (∑ s, w s * ∑ i, if A s i then f i else 0) =
      ∑ i, f i * ∑ s, if A s i then w s else 0 := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : A s i <;> simp [h,mul_comm]

/-- Sum the first and second terms of the dilution estimate over the
physical roots with the original component probabilities. -/
theorem sum_neg_deriv2_uniformFieldMagnetization_ge_endpointDilution (G : Graph V E) (K : E → ℝ≥0)
    (t : ℝ≥0) (positive : 0 < (t : ℝ)) (M : ℝ) (hM : 0 ≤ M)
    (meanCap : ∀ y, uniformFieldMagnetization G (fun d => K d) y (t : ℝ) ≤ M)
    (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    let b := fun _ : V => t
    let A := magneticAnchoredPairMass G K b
    let R := magneticDoubleHitMass G K b
    let linear := ∑ u, magneticSiteLinear G K t u * (∑ o, ∑ x, A u o x)
    let quadratic := ∑ u, ∑ k, ∑ o, ∑ x, magneticSitePairQuadratic G K t M u k * R o x u k
    2*((p/2)*linear - p^2*quadratic) ≤
      ∑ o, -deriv (deriv (uniformFieldMagnetization G (fun d => K d) o)) (t : ℝ) := by
  intro b A R linear quadratic
  let W := magneticRootedClusterWeight G K b
  let L := magneticSiteLinear G K t
  let Q := magneticSitePairQuadratic G K t M
  have localBound (o x : V) :
      (p/2)*(∑ u, L u * A u o x) - p^2*(∑ q : V × V, Q q.1 q.2 * R o x q.1 q.2) ≤
        ∑ S, W o x S * magneticClusterSiteTotalLoss G K t S := by
    have bound := Finset.sum_le_sum (s := (Finset.univ : Finset (Finset (Option V))))
      (fun S _ => mul_le_mul_of_nonneg_left
        (magneticClusterSiteTotalLoss_ge_endpointDilution G K t positive M hM meanCap S p hp)
        (magneticRootedClusterWeight_nonneg G K b o x S))
    simp only [mul_sub,mul_left_comm,Finset.sum_sub_distrib,← Finset.mul_sum] at bound
    have lin := sum_weighted_indicator (W o x) L (fun S u => some u ∈ S)
    have quad := sum_weighted_indicator (W o x) (fun q : V × V => Q q.1 q.2)
      (fun S q => some q.1 ∈ S ∧ some q.2 ∈ S)
    have diag (u : V) :
        (∑ S, if some u ∈ S then W o x S else 0) = A u o x := by
      change _ = magneticAnchoredPairMass G K b u o x
      rw [← magneticDoubleHitMass_diag G K b o x u,magneticDoubleHitMass_eq_rootedClusterWeights]
      simp [W]
    have off (u k : V) :
        (∑ S, if some u ∈ S ∧ some k ∈ S then W o x S else 0) = R o x u k :=
      (magneticDoubleHitMass_eq_rootedClusterWeights G K b o x u k).symm
    have linearTerm : (∑ S, W o x S * ∑ u, if some u ∈ S then L u else 0) = ∑ u, L u * A u o x := by
      refine lin.trans (Finset.sum_congr rfl fun u _ => ?_)
      exact congrArg (L u * ·) (diag u)
    have quadraticTerm : (∑ S, W o x S * ∑ q : V × V, if some q.1 ∈ S ∧ some q.2 ∈ S then Q q.1 q.2 else 0) =
        ∑ q : V × V, Q q.1 q.2 * R o x q.1 q.2 := by
      refine quad.trans (Finset.sum_congr rfl fun q _ => ?_)
      exact congrArg (Q q.1 q.2 * ·) (off q.1 q.2)
    dsimp only [W,L,Q] at linearTerm quadraticTerm
    rw [linearTerm,quadraticTerm] at bound
    exact bound
  have total := Finset.sum_le_sum (s := (Finset.univ : Finset V))
    (fun o _ => Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun x _ => localBound o x))
  have lEq : (∑ o, ∑ x, ∑ u, L u * A u o x) = linear := by
    have swap (o : V) : (∑ x, ∑ u, L u * A u o x) = ∑ u, ∑ x, L u * A u o x := Finset.sum_comm
    simp_rw [swap]
    rw [Finset.sum_comm]
    unfold linear
    simp only [L,Finset.mul_sum]
  have qEq : (∑ o, ∑ x, ∑ q : V × V, Q q.1 q.2 * R o x q.1 q.2) = quadratic := by
    have swap (o : V) : (∑ x, ∑ q : V × V, Q q.1 q.2 * R o x q.1 q.2) =
        ∑ q : V × V, ∑ x, Q q.1 q.2 * R o x q.1 q.2 := Finset.sum_comm
    simp_rw [swap]
    rw [Finset.sum_comm,Fintype.sum_prod_type]
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum,lEq,qEq] at total
  simp_rw [neg_deriv2_uniformFieldMagnetization_eq_rootedDilutionLoss,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left total (by norm_num)

end
end PaperA.Ising.StaticWinding

end
end NativeMagneticDilutionAssembly

section NativeTorusMagneticDilutionRows

/-! The seam-inclusive periodic endpoint sums in the quadratic
magnetic response are bounded by the zero-field bubble. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.GaussianReflection
noncomputable section
open scoped Classical BigOperators NNReal
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus
open PaperA.Ising.StaticWinding PaperA.Relay.Current

variable {L : ℕ} [NeZero L]

theorem sum_torusBond_endpointCount (hL : 5 ≤ L) (u : Vertex L) :
    (∑ e : Bond L, bondEndpointCount (graph L) e u) = (8 : ℝ) := by
  let f (z : Vertex L) : ℝ := if z = u then 1 else 0
  have compare : (∑ e : Bond L, bondEndpointCount (graph L) e u) =
      ∑ e : Bond L, (f ((graph L).src e) + f ((graph L).dst e)) := by
    apply Finset.sum_congr rfl
    intro e _
    by_cases hs : u = (graph L).src e <;> by_cases hd : u = (graph L).dst e
    · simp only [bondEndpointCount,f,if_pos hs,if_pos hd,if_pos hs.symm,if_pos hd.symm]
    · simp only [bondEndpointCount,f,if_pos hs,if_neg hd,if_pos hs.symm,if_neg (Ne.symm hd)]
    · simp only [bondEndpointCount,f,if_neg hs,if_pos hd,if_neg (Ne.symm hs),if_pos hd.symm]
    · simp only [bondEndpointCount,f,if_neg hs,if_neg hd,if_neg (Ne.symm hs),if_neg (Ne.symm hd)]
  rw [compare,← sum_torus_orientedBond hL (fun z _ => f z),sum_torus_orientedBond_first hL f]
  simp [f,nsmul_eq_mul]

theorem sum_torusBond_endpointRowSquares (hL : 5 ≤ L) (K : ℝ≥0) (u : Vertex L) :
    let g := isingCorrelation (graph L) (fun _ => (K : ℝ))
    (∑ e : Bond L, ((g u ((graph L).src e))^2 + (g u ((graph L).dst e))^2)) =
      8 * torusBubble L (K : ℝ) := by
  intro g
  let f (v : Vertex L) := (g u v)^2
  change (∑ e : Bond L, (f ((graph L).src e) + f ((graph L).dst e))) = _
  rw [← sum_torus_orientedBond hL (fun z _ => f z),sum_torus_orientedBond_first hL f,nsmul_eq_mul]
  congr 1
  exact sum_torusCorrelation_row hL K u (fun a => a^2)

omit [NeZero L] in
theorem sum_endpointCount_mul {V E : Type*} [Fintype V] (G : Graph V E) (e : E)
    (f : V → ℝ) :
    (∑ u, bondEndpointCount G e u * f u) = f (G.src e) + f (G.dst e) := by
  have point (u : V) :
      bondEndpointCount G e u * f u =
        (if u = G.src e then f (G.src e) else 0) + (if u = G.dst e then f (G.dst e) else 0) := by
    rw [bondEndpointCount,add_mul]
    have term (v : V) : (if u = v then (1 : ℝ) else 0) * f u =
        if u = v then f v else 0 := by
      by_cases h : u = v <;> simp [h]
    rw [term,term]
  simp_rw [point,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

set_option maxHeartbeats 600000 in
theorem sum_torusMagneticEndpointCorrelations_mul_le_bubble (hL : 5 ≤ L) (K : ℝ≥0)
    (u : Vertex L) (e : Bond L) :
    let g := isingCorrelation (graph L) (fun _ => (K : ℝ))
    (∑ f : Bond L, bondEndpointCorrelationSum (graph L) (fun _ => K) e f *
      (g u ((graph L).src f) + g u ((graph L).dst f))) ≤ 32 * torusBubble L (K : ℝ) := by
  intro g
  let G := graph L
  let B := torusBubble L (K : ℝ)
  let F (a : Vertex L) (f : Bond L) := g a (G.src f) + g a (G.dst f)
  have one (a : Vertex L) : (∑ f : Bond L, F a f * F u f) ≤ 16*B := by
    calc
      _ ≤ ∑ f : Bond L, ((g a (G.src f))^2 + (g a (G.dst f))^2 +
          ((g u (G.src f))^2 + (g u (G.dst f))^2)) := by
        apply Finset.sum_le_sum
        intro f _
        dsimp only [F]
        nlinarith only [sq_nonneg (g a (G.src f) - g u (G.src f)),
          sq_nonneg (g a (G.src f) - g u (G.dst f)),
          sq_nonneg (g a (G.dst f) - g u (G.src f)),
          sq_nonneg (g a (G.dst f) - g u (G.dst f))]
      _ = _ := by
        rw [Finset.sum_add_distrib,sum_torusBond_endpointRowSquares hL K a,sum_torusBond_endpointRowSquares hL K u]
        unfold B
        ring
  have expanded : (∑ f : Bond L, bondEndpointCorrelationSum G (fun _ => K) e f * F u f) =
      (∑ f : Bond L, F (G.src e) f * F u f) + ∑ f : Bond L, F (G.dst e) f * F u f := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro f _
    unfold bondEndpointCorrelationSum F g
    ring
  change (∑ f : Bond L, bondEndpointCorrelationSum G (fun _ => K) e f * F u f) ≤ _
  rw [expanded]
  exact (add_le_add (one (G.src e)) (one (G.dst e))).trans_eq (by ring)

set_option maxHeartbeats 750000 in
/-- The quadratic coefficient's rows are bounded uniformly on the
periodic graph, including both orientations at each endpoint. -/
theorem sum_torusMagneticSitePairQuadratic_row_le_bubble (hL : 5 ≤ L) (K t : ℝ≥0)
    (M : ℝ) (u : Vertex L) :
    let G := graph L
    (∑ k, magneticSitePairQuadratic G (fun _ => K) t M u k *
      isingCorrelation G (fun _ => (K : ℝ)) u k) ≤
      3072 * (K : ℝ)^2 * (M^2/(t : ℝ)) * torusBubble L (K : ℝ) := by
  intro G
  let g := isingCorrelation G (fun _ => (K : ℝ))
  let d := bondEndpointCount G
  let B := torusBubble L (K : ℝ)
  let R := bondEndpointCorrelationSum G (fun _ => K)
  let c := (K : ℝ)^2 * 12 * (M^2/(t : ℝ))
  let Q (k : Vertex L) := ∑ ef : Bond L × Bond L, d ef.1 u * d ef.2 k * R ef.1 ef.2
  have form (k : Vertex L) : magneticSitePairQuadratic G (fun _ => K) t M u k = c * Q k := by
    unfold magneticSitePairQuadratic Q
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    unfold magneticBondQuadratic c R
    ring
  change (∑ k, magneticSitePairQuadratic G (fun _ => K) t M u k * g u k) ≤ _
  simp_rw [form,mul_assoc,← Finset.mul_sum]
  have arrange : (∑ k, Q k * g u k) =
      ∑ e : Bond L, d e u * ∑ f : Bond L, R e f * (g u (G.src f) + g u (G.dst f)) := by
    unfold Q
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro e _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f _
    rw [← sum_endpointCount_mul G f (g u)]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [arrange]
  have summation : (∑ e : Bond L, d e u * ∑ f : Bond L, R e f * (g u (G.src f) + g u (G.dst f))) ≤ 256*B := by
    refine (Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left
      (sum_torusMagneticEndpointCorrelations_mul_le_bubble hL K u e) (bondEndpointCount_nonneg G e u))).trans_eq ?_
    rw [← Finset.sum_mul,show (∑ e : Bond L, d e u) = 8 from sum_torusBond_endpointCount hL u]
    ring
  exact (mul_le_mul_of_nonneg_left summation (show 0 ≤ c by unfold c; positivity)).trans_eq (by unfold c B; ring)

theorem magneticSitePairQuadratic_torus_symm (K t : ℝ≥0) (M : ℝ) (u k : Vertex L) :
    magneticSitePairQuadratic (graph L) (fun _ => K) t M u k =
      magneticSitePairQuadratic (graph L) (fun _ => K) t M k u := by
  unfold magneticSitePairQuadratic
  let G := graph L
  let F (a b : Vertex L) (ef : Bond L × Bond L) :=
    bondEndpointCount G ef.1 a * bondEndpointCount G ef.2 b *
      magneticBondQuadratic G (fun _ => K) t M ef.1 ef.2
  change (∑ ef, F u k ef) = ∑ ef, F k u ef
  calc
    _ = ∑ ef : Bond L × Bond L, F k u (ef.2,ef.1) := by
      apply Finset.sum_congr rfl
      intro ef _
      have symmetry : bondEndpointCorrelationSum G (fun _ => K) ef.2 ef.1 =
          bondEndpointCorrelationSum G (fun _ => K) ef.1 ef.2 := by
        dsimp only [bondEndpointCorrelationSum]
        have flip (a b : Vertex L) :
            isingCorrelation G (fun _ => (K : ℝ)) a b =
              isingCorrelation G (fun _ => (K : ℝ)) b a :=
          isingCorrelation_swap (fun _ => (K : ℝ)) a b
        rw [flip (G.src ef.2) (G.src ef.1),flip (G.src ef.2) (G.dst ef.1),
          flip (G.dst ef.2) (G.src ef.1),flip (G.dst ef.2) (G.dst ef.1)]
        ring
      simp only [F,magneticBondQuadratic,symmetry]
      ring
    _ = _ := Equiv.sum_comp (Equiv.prodComm (Bond L) (Bond L)) (F k u)

end
end PaperA.Ising.GaussianReflection

end
end NativeTorusMagneticDilutionRows

section NativeTorusMagneticDilutionLinear

/-! The leading dilution term sums the physical bond response over
translations of the same periodic Gibbs law. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators NNReal
open PaperA.FK PaperA.Ising

variable {V W E F : Type*} [Fintype V] [Fintype W] [Fintype E] [Fintype F]

/-- Relabeling spins carries their full Gibbs averages, with the
observable pulled back along the same spin relabeling. -/
theorem fieldIsingAverage_relabel {G : Graph V E} {H : Graph W F}
    (r : GraphRelabel G H) (K : E → ℝ) (J : F → ℝ) (b : V → ℝ) (c : W → ℝ)
    (couplings : ∀ e, J (r.edge e) = K e) (fields : ∀ v, c (r.vertex v) = b v)
    (P : Bits W → ℝ) :
    fieldIsingAverage H J c P =
      fieldIsingAverage G K b (fun σ => P (spinConfigurationRelabel r.vertex σ)) := by
  let ψ := spinConfigurationRelabel r.vertex
  have weight (s : Bits V) : fieldIsingWeight H J c 1 (ψ s) = fieldIsingWeight G K b 1 s :=
    fieldIsingWeight_relabel r K J b c couplings fields 1 s
  unfold fieldIsingAverage fieldIsingPartition
  congr 1
  · calc
      _ = ∑ σ, P (ψ σ) * fieldIsingWeight H J c 1 (ψ σ) :=
        (Equiv.sum_comp ψ (fun σ => P σ * fieldIsingWeight H J c 1 σ)).symm
      _ = _ := Finset.sum_congr rfl fun s _ => by rw [weight]
  · calc
      _ = ∑ σ, fieldIsingWeight H J c 1 (ψ σ) := (Equiv.sum_comp ψ (fieldIsingWeight H J c 1)).symm
      _ = _ := Finset.sum_congr rfl fun s _ => weight s

theorem fieldIsingCovariance_site_bond_relabel {G : Graph V E} {H : Graph W F}
    (r : GraphRelabel G H) (K : E → ℝ) (J : F → ℝ) (b : V → ℝ) (c : W → ℝ)
    (couplings : ∀ e, J (r.edge e) = K e) (fields : ∀ v, c (r.vertex v) = b v)
    (u : V) (e : E) :
    fieldIsingCovariance H J c (siteSpin (r.vertex u)) (bondSpin H (r.edge e)) =
      fieldIsingCovariance G K b (siteSpin u) (bondSpin G e) := by
  let ψ := spinConfigurationRelabel r.vertex
  have s (σ : Bits V) : siteSpin (r.vertex u) (ψ σ) = siteSpin u σ := by simp [siteSpin,ψ]
  have d (σ : Bits V) : bondSpin H (r.edge e) (ψ σ) = bondSpin G e σ := by
    rcases r.ends e with h | h <;> simp [bondSpin,h.1,h.2,ψ,add_comm]
  unfold fieldIsingCovariance
  rw [fieldIsingAverage_relabel r K J b c couplings fields,
    fieldIsingAverage_relabel r K J b c couplings fields,
    fieldIsingAverage_relabel r K J b c couplings fields]
  dsimp only [ψ] at s d
  simp only [s,d]

end
end PaperA.Ising.StaticWinding

namespace PaperA.Ising.GaussianReflection
noncomputable section
open scoped Classical BigOperators NNReal
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus
open PaperA.Ising.StaticWinding

variable {L : ℕ} [NeZero L]

private theorem magneticBondLinear_translate (hL : 5 ≤ L) (K t : ℝ≥0)
    (s : Vertex L) (e : Bond L) :
    magneticBondLinear (graph L) (fun _ => K) t (translateBond hL s e) =
      magneticBondLinear (graph L) (fun _ => K) t e := by
  let r := translationRelabel hL s
  let C (u : Vertex L) (e : Bond L) := fieldIsingCovariance (graph L)
    (fun _ => (K : ℝ)) (fun _ => (t : ℝ)) (siteSpin u) (bondSpin (graph L) e)
  change (K : ℝ) * (∑ u, C u (r.edge e)) = (K : ℝ) * (∑ u, C u e)
  congr 1
  calc
    _ = ∑ u, C (r.vertex u) (r.edge e) := (Equiv.sum_comp r.vertex (fun u => C u (r.edge e))).symm
    _ = _ := Finset.sum_congr rfl (fun u _ =>
      fieldIsingCovariance_site_bond_relabel r _ _ _ _ (fun _ => rfl) (fun _ => rfl) u e)

private theorem endpointCount_translate (hL : 5 ≤ L) (s u : Vertex L) (e : Bond L) :
    bondEndpointCount (graph L) (translateBond hL s e) (translateVertex s u) =
      bondEndpointCount (graph L) e u := by
  let r := translationRelabel hL s
  change bondEndpointCount (graph L) (r.edge e) (r.vertex u) = _
  rcases r.ends e with h | h
  · simp [bondEndpointCount,h.1,h.2] <;> split_ifs <;> rfl
  · simp [bondEndpointCount,h.1,h.2,add_comm] <;> split_ifs <;> rfl

theorem magneticSiteLinear_torus_eq (hL : 5 ≤ L) (K t : ℝ≥0) (u v : Vertex L) :
    magneticSiteLinear (graph L) (fun _ => K) t u =
      magneticSiteLinear (graph L) (fun _ => K) t v := by
  let s := u-v
  have moved : translateVertex s v = u := by
    change v + (u-v) = u
    abel
  rw [← moved]
  unfold magneticSiteLinear
  calc
    _ = ∑ e, bondEndpointCount (graph L) (translateBond hL s e) (translateVertex s v) *
        magneticBondLinear (graph L) (fun _ => K) t (translateBond hL s e) :=
      (Equiv.sum_comp (translateBond hL s) _).symm
    _ = _ := by simp only [endpointCount_translate hL s,magneticBondLinear_translate hL K t s]

private theorem magneticBondLinear_sum_eq_couplingSlope (hL : 5 ≤ L) (K t : ℝ≥0) (o : Vertex L) :
    let m (c : ℝ) := uniformFieldMagnetization (graph L) (fun _ => c) o (t : ℝ)
    (∑ e : Bond L, magneticBondLinear (graph L) (fun _ => K) t e) =
      (Fintype.card (Vertex L) : ℝ) * ((K : ℝ) * deriv m (K : ℝ)) := by
  intro m
  let G := graph L
  let D (u : Vertex L) := deriv (fun c : ℝ => uniformFieldMagnetization G (fun _ => c) u (t : ℝ)) (K : ℝ)
  let C (u : Vertex L) (e : Bond L) := fieldIsingCovariance G (fun _ => (K : ℝ))
    (fun _ => (t : ℝ)) (siteSpin u) (bondSpin G e)
  have row (u : Vertex L) : (∑ e, C u e) = D u := by
    unfold D
    rw [deriv_uniformCouplingMagnetization_eq_sum_siteBondCovariance]
    apply Finset.sum_congr rfl
    intro e _
    unfold C fieldIsingCovariance
    rw [show (fun σ => siteSpin u σ * bondSpin G e σ) = (fun σ => bondSpin G e σ * siteSpin u σ)
      from funext (fun _ => mul_comm _ _),mul_comm]
  have constant (u : Vertex L) : D u = D o := congrArg (fun f : ℝ → ℝ => deriv f (K : ℝ))
    (funext fun s => uniformFieldMagnetization_torus_eq hL s (t : ℝ) u o)
  change (∑ e : Bond L, (K : ℝ) * ∑ u, C u e) = _
  rw [← Finset.mul_sum,Finset.sum_comm]
  simp_rw [row,constant,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  change (K : ℝ) * ((Fintype.card (Vertex L) : ℝ) * D o) = _ * ((K : ℝ) * D o)
  ring

theorem magneticSiteLinear_torus_eq_couplingSlope (hL : 5 ≤ L) (K t : ℝ≥0) (u o : Vertex L) :
    let m (c : ℝ) := uniformFieldMagnetization (graph L) (fun _ => c) o (t : ℝ)
    magneticSiteLinear (graph L) (fun _ => K) t u = 2*(K : ℝ)*deriv m (K : ℝ) := by
  intro m
  let G := graph L
  let C := (Fintype.card (Vertex L) : ℝ)
  let P := magneticSiteLinear G (fun _ => K) t
  let F := magneticBondLinear G (fun _ => K) t
  have pos : 0 < C := by
    change 0 < (Fintype.card (Vertex L) : ℝ)
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨(0 : Vertex L)⟩)
  apply mul_left_cancel₀ pos.ne'
  calc
    _ = ∑ v, P v := by
      change C * P u = _
      simp_rw [show ∀ v, P v = P u from fun v => magneticSiteLinear_torus_eq hL K t v u]
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,C]
    _ = 2*(∑ e, F e) := by
      unfold P magneticSiteLinear
      rw [Finset.sum_comm,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      change (∑ v, bondEndpointCount G e v * F e) = _
      rw [sum_endpointCount_mul]
      ring
    _ = _ := by rw [magneticBondLinear_sum_eq_couplingSlope hL K t o]; ring

end
end PaperA.Ising.GaussianReflection

end
end NativeTorusMagneticDilutionLinear
-/
-- P1 END PaperA.NativeTorusMagneticDilutionLinear

-- P1 SOURCE PaperA.NativeTorusSusceptibilityCrossPairs block
/-
module

public import PaperA.NativeCurrentPairClusterCut
public import PaperA.NativeTorusSusceptibilityCurrentResponse

/-! Express the native inverse-susceptibility slope using the two
cross pairings in the current expansion. The exterior factors are
the restricted zero-field correlations of the selected components. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Relay.Current

noncomputable section
open scoped Classical BigOperators ENNReal NNReal
open PaperA.FK PaperA.Ising

variable {V E : Type*} [Fintype V] [Fintype E]

omit [Fintype V] in
private theorem pairTotal_swap (G : Graph V E) (a b : Bits V)
    (p : CurrentOn G Finset.univ a × CurrentOn G Finset.univ b) :
    pairTotal (p.2,p.1) = pairTotal p := by
  funext e
  exact Nat.add_comm _ _

theorem totalCurrentEventMass_swap (G : Graph V E) (K : E → ℝ≥0)
    (a b : Bits V) (A : (E → ℕ) → Prop) :
    totalCurrentEventMass G Finset.univ Finset.univ K a b A =
      totalCurrentEventMass G Finset.univ Finset.univ K b a A := by
  unfold totalCurrentEventMass
  rw [totalMass_eq_pair_tsum,totalMass_eq_pair_tsum]
  let P := CurrentOn G Finset.univ a
  let Q := CurrentOn G Finset.univ b
  let w (p : Q × P) := if A (pairTotal p)
    then currentWeight K p.1.val * currentWeight K p.2.val else 0
  trans (∑' p : P × Q, w (p.2,p.1))
  · apply tsum_congr
    intro p
    dsimp only [w]
    rw [pairTotal_swap G a b p,mul_comm (currentWeight K p.2.val)]
  · exact (Equiv.prodComm P Q).tsum_eq w

private theorem crossPair_reach_endpoints (G : Graph V E) (K : E → ℝ≥0) (a b u v : V) :
    totalCurrentEventMass G Finset.univ Finset.univ K (twoSource a u) (twoSource b v)
      (fun q => ¬ Reach G (commonPositive q Finset.univ Finset.univ) u v) =
    totalCurrentEventMass G Finset.univ Finset.univ K (twoSource a u) (twoSource b v)
      (fun q => ¬ Reach G (commonPositive q Finset.univ Finset.univ) a b) := by
  unfold totalCurrentEventMass
  rw [totalMass_eq_pair_tsum,totalMass_eq_pair_tsum]
  apply tsum_congr
  intro p
  let H := commonPositive (pairTotal p) (Finset.univ : Finset E) Finset.univ
  have au : Reach G H a u := by
    have h := currentPair_blue_sources_connected G Finset.univ (twoSource b v) a u (p.2,p.1)
    rwa [pairTotal_swap G _ _ p] at h
  have bv : Reach G H b v := currentPair_blue_sources_connected G Finset.univ (twoSource a u) b v p
  have equivalent : Reach G H u v ↔ Reach G H a b := by
    rw [← componentOf_eq_iff_reach] at au bv ⊢
    rw [← componentOf_eq_iff_reach G H a b,au,bv]
  rw [show (¬ Reach G H u v) ↔ ¬ Reach G H a b from not_congr equivalent]

/-- The first current carries the marked root and one end of the bond.
The second current carries the other end and the susceptibility site. -/
def crossPairExteriorMass (G : Graph V E) (K : E → ℝ≥0) (a b u v : V) : ℝ≥0∞ :=
  ∑ S : Finset V, if a ∈ S ∧ b ∉ S ∧ v ∉ S then
    totalCurrentEventMass G Finset.univ Finset.univ K (twoSource a u) 0 (fun q => totalCurrentRootCluster G q a = S) *
      ENNReal.ofReal (sourceCorrelationOn G (fun e => Real.tanh (K e)) (internalEdges G (Finset.univ \ S)) b v)
    else 0

private theorem crossPair_disconnected_eq_exterior (G : Graph V E) (K : E → ℝ≥0) (a b u v : V) :
    totalCurrentEventMass G Finset.univ Finset.univ K (twoSource b v) (twoSource a u)
      (fun q => ¬ Reach G (commonPositive q Finset.univ Finset.univ) u v) =
    crossPairExteriorMass G K a b u v := by
  rw [totalCurrentEventMass_swap,crossPair_reach_endpoints,totalCurrent_crossPair_disconnected_eq_sum_outside]
  rfl

theorem fourSource_disconnectedMass_eq_exterior (G : Graph V E) (K : E → ℝ≥0) (a b u v : V) :
    totalCurrentEventMass G Finset.univ Finset.univ K (twoSource a b + twoSource u v) 0
      (fun q => ¬ Reach G (commonPositive q Finset.univ Finset.univ) u v) =
    crossPairExteriorMass G K a b u v + crossPairExteriorMass G K a b v u := by
  rw [fourSource_disconnectedMass_eq_crossPairMasses,crossPair_disconnected_eq_exterior]
  have equivalent (q : E → ℕ) :
      Reach G (commonPositive q Finset.univ Finset.univ) u v ↔
      Reach G (commonPositive q Finset.univ Finset.univ) v u := by
    rw [← componentOf_eq_iff_reach,← componentOf_eq_iff_reach,eq_comm]
  have swapEvent :
      (fun q => ¬ Reach G (commonPositive q Finset.univ Finset.univ) u v) =
        (fun q => ¬ Reach G (commonPositive q Finset.univ Finset.univ) v u) :=
    funext fun q => propext (not_congr (equivalent q))
  rw [swapEvent,crossPair_disconnected_eq_exterior]

end
end PaperA.Relay.Current

namespace PaperA.Ising.GaussianReflection

noncomputable section
open scoped Classical BigOperators ENNReal NNReal
open Filter PaperA.Cubical PaperA.FK.Torus PaperA.Ising PaperA.Ising.Xi PaperA.Relay.Current

theorem deriv_torusSusceptibility_eq_exterior_crossPairs (L : ℕ) [NeZero L] (K : ℝ≥0) :
    let G := graph L
    deriv (torusSusceptibility L) (K : ℝ) =
      (∑ z : Vertex L, ∑ e : Bond L,
        (crossPairExteriorMass G (fun _ => K) 0 z (G.src e) (G.dst e) +
          crossPairExteriorMass G (fun _ => K) 0 z (G.dst e) (G.src e)).toReal) /
        ((currentPartition G Finset.univ (fun _ => K) 0).toReal)^2 := by
  intro G
  simp only [G,deriv_torusSusceptibility_eq_currentResponse,torusSusceptibilityCurrentResponse,
    fourSource_disconnectedMass_eq_exterior]

/-- The uniform lower bound still needed from the disconnected
current mass. The susceptibility squared is the product scale before
discarding the intersecting currents. -/
def NativeCurrentSusceptibilityLower : Prop :=
  ∃ c > (0 : ℝ), ∀ K₁ ∈ Set.Ioo (plusCriticalCoupling/2) plusCriticalCoupling,
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero (2*N)], ∀ _ : 5 ≤ 2*N,
      ∀ K ∈ Set.Icc (plusCriticalCoupling/2) K₁,
        ∀ h : 0 ≤ K, c*(torusSusceptibility (2*N) K)^2 ≤
          (1+torusBubble (2*N) K)*torusSusceptibilityCurrentResponse (2*N) ⟨K,h⟩

theorem nativeInverseSusceptibilityLower_iff_currentSusceptibilityLower :
    NativeInverseSusceptibilityLower ↔ NativeCurrentSusceptibilityLower := by
  have equivalent (L : ℕ) [NeZero L] (K : ℝ≥0) (c : ℝ) :
      c ≤ (1+torusBubble L (K : ℝ)) * (-deriv (fun t => (torusSusceptibility L t)⁻¹) (K : ℝ)) ↔
      c*(torusSusceptibility L (K : ℝ))^2 ≤
        (1+torusBubble L (K : ℝ))*torusSusceptibilityCurrentResponse L K := by
    rw [neg_deriv_inverse_torusSusceptibility_eq_currentResponse,← mul_div_assoc]
    exact le_div_iff₀ (sq_pos_of_pos (zero_lt_one.trans_le (one_le_torusSusceptibility K.property)))
  constructor
  · rintro ⟨c,hc,rate⟩
    refine ⟨c,hc,fun K₁ hK₁ => ?_⟩
    filter_upwards [rate K₁ hK₁] with N estimate
    intro _ hL K hK nonneg
    exact (equivalent (2*N) ⟨K,nonneg⟩ c).mp (estimate hL K hK)
  · rintro ⟨c,hc,rate⟩
    refine ⟨c,hc,fun K₁ hK₁ => ?_⟩
    filter_upwards [rate K₁ hK₁] with N estimate
    intro _ hL K hK
    have nonneg : 0 ≤ K := by linarith only [hK₁.1,hK₁.2,hK.1]
    exact (equivalent (2*N) ⟨K,nonneg⟩ c).mpr (estimate hL K hK nonneg)

end
end PaperA.Ising.GaussianReflection
-/
-- P1 END PaperA.NativeTorusSusceptibilityCrossPairs

-- P1 SOURCE PaperA.NativeTorusSusceptibilityCurrentResponse block
/-
module

public import PaperA.NativeZeroFieldCurrentCovariance
public import PaperA.NativeFourDimensionalSusceptibility
public import PaperA.IsingCriticalFieldInterpolation

/-! The derivative of the native torus susceptibility is a sum of
nonnegative disconnected-current masses on the same torus. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.StaticWinding

noncomputable section
open scoped Classical BigOperators ENNReal NNReal
open PaperA.FK PaperA.Ising PaperA.Relay.Current

variable {V E : Type*} [Fintype V] [Fintype E]

def zeroFieldSpinCharacter (a : Bits V) (s : Bits V) : ℝ := spinSign (dotProduct a s)

private theorem zeroFieldSpinCharacter_twoSource (u v : V) (s : Bits V) :
    zeroFieldSpinCharacter (twoSource u v) s = spinSign (s u + s v) := by
  unfold zeroFieldSpinCharacter twoSource
  rw [add_dotProduct,single_dotProduct,single_dotProduct,one_mul,one_mul]

private theorem zeroFieldWeight_eq_isingWeight (G : Graph V E) (K : E → ℝ) (s : Bits V) :
    fieldIsingWeight G K (fun _ => 0) 1 s = isingWeight G K s := by
  simp [fieldIsingWeight,fieldSpinScore]

private theorem zeroFieldAverage_eq_sourceRatio (G : Graph V E) (K : E → ℝ) (a : Bits V) :
    fieldIsingAverage G K (fun _ => 0) (zeroFieldSpinCharacter a) =
      sourceSum G (fun e => Real.tanh (K e)) a / sourceSum G (fun e => Real.tanh (K e)) 0 := by
  have weight (s : Bits V) : isingWeight G K s = (∏ e, Real.cosh (K e)) *
      highTempSpinWeight G (fun e => Real.tanh (K e)) s := by
    rw [isingWeight,Real.exp_sum,highTempSpinWeight,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro e _
    rw [Real.tanh_eq_sinh_div_cosh]
    have cancel : Real.cosh (K e) * (Real.sinh (K e) / Real.cosh (K e)) = Real.sinh (K e) := by
      field_simp [(Real.cosh_pos (K e)).ne']
    rcases bit_eq_zero_or_one (s (G.src e) + s (G.dst e)) with h | h
    · simp only [h,spinSign_zero,mul_one,mul_add,cancel,Real.cosh_add_sinh]
    · rw [h,spinSign_one,mul_neg_one,mul_neg_one,← sub_eq_add_neg,mul_sub,mul_one,
          cancel,Real.cosh_sub_sinh]
  have zero := highTemp_spin_expansion G (fun e => Real.tanh (K e)) (0 : Bits V)
  simp only [zero_dotProduct,spinSign_zero,one_mul] at zero
  unfold fieldIsingAverage fieldIsingPartition zeroFieldSpinCharacter
  simp_rw [zeroFieldWeight_eq_isingWeight,weight,← mul_left_comm (∏ e, Real.cosh (K e)),← Finset.mul_sum]
  rw [highTemp_spin_expansion,zero,← mul_assoc,← mul_assoc,mul_div_mul_left _ _ (by positivity)]

/-- The mean of a zero-field spin character, with sources specified by
its binary exponent, is the normalized current partition. -/
theorem zeroFieldAverage_eq_currentRatio (G : Graph V E) (K : E → ℝ≥0) (a : Bits V) :
    fieldIsingAverage G (fun e => K e) (fun _ => 0) (zeroFieldSpinCharacter a) =
      (currentPartition G Finset.univ K a).toReal / (currentPartition G Finset.univ K 0).toReal := by
  have mask : maskedTanh Finset.univ K = (fun e => Real.tanh (K e)) := by
    funext e
    exact ite_eq_left (Finset.mem_univ e)
  have nonneg (z : Bits V) : 0 ≤ sourceSum G (maskedTanh Finset.univ K) z := by
    unfold sourceSum
    apply Finset.sum_nonneg
    intro P _
    split
    · exact Finset.prod_nonneg fun e _ => maskedTanh_nonneg _ _ _
    · exact le_rfl
  rw [zeroFieldAverage_eq_sourceRatio,currentPartition_eq_cosh_masked_sourceSum,
    currentPartition_eq_cosh_masked_sourceSum,ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (nonneg a),ENNReal.toReal_ofReal (nonneg 0),
    mul_div_mul_left _ _ (ENNReal.toReal_ne_zero.mpr ⟨coshFactor_ne_zero _ _,coshFactor_ne_top _ _⟩),mask]

private theorem zeroFieldAverage_twoSource_eq_correlation (G : Graph V E) (K : E → ℝ) (u v : V) :
    fieldIsingAverage G K (fun _ => 0) (zeroFieldSpinCharacter (twoSource u v)) = isingCorrelation G K u v := by
  simp only [fieldIsingAverage,fieldIsingPartition,zeroFieldWeight_eq_isingWeight,zeroFieldSpinCharacter_twoSource,
    isingCorrelation]

private theorem totalCurrentEventMass_ne_top (G : Graph V E) (K : E → ℝ≥0)
    (a b : Bits V) (A : (E → ℕ) → Prop) :
    totalCurrentEventMass G Finset.univ Finset.univ K a b A ≠ ⊤ := by
  have bound : totalCurrentEventMass G Finset.univ Finset.univ K a b A ≤
      totalCurrentEventMass G Finset.univ Finset.univ K a b (fun _ => True) := by
    apply tsum_le_tsum
    intro q
    by_cases h : A q <;> simp [h]
  rw [totalCurrentEventMass_true] at bound
  exact ((lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top (currentPartition_ne_top _ _ _ _)
    (currentPartition_ne_top _ _ _ _))).trans_le' bound).ne

/-- A source observable of arbitrary parity paired with a bond.
The disconnected mass is taken between the two endpoints of the bond. -/
theorem zeroField_sourceBondCovariance_eq_disconnectedMass (G : Graph V E)
    (K : E → ℝ≥0) (a : Bits V) (e : E) :
    let u := G.src e
    let v := G.dst e
    fieldIsingCovariance G (fun j => K j) (fun _ => 0) (zeroFieldSpinCharacter a) (bondSpin G e) =
      (totalCurrentEventMass G Finset.univ Finset.univ K (a + twoSource u v) 0
        (fun q => ¬ Reach G (commonPositive q Finset.univ Finset.univ) u v)).toReal /
          ((currentPartition G Finset.univ K 0).toReal)^2 := by
  intro u v
  have bond : bondSpin G e = zeroFieldSpinCharacter (twoSource u v) := by
    funext σ
    exact (zeroFieldSpinCharacter_twoSource u v σ).symm
  have product : (fun σ => zeroFieldSpinCharacter a σ * zeroFieldSpinCharacter (twoSource u v) σ) =
      zeroFieldSpinCharacter (a + twoSource u v) := by
    funext σ
    unfold zeroFieldSpinCharacter
    rw [add_dotProduct,spinSign_add]
  unfold fieldIsingCovariance
  rw [bond,product,zeroFieldAverage_eq_currentRatio,zeroFieldAverage_eq_currentRatio,zeroFieldAverage_eq_currentRatio]
  have split :
      currentPartition G Finset.univ K (a + twoSource u v) * currentPartition G Finset.univ K 0 =
        currentPartition G Finset.univ K a * currentPartition G Finset.univ K (twoSource u v) +
          totalCurrentEventMass G Finset.univ Finset.univ K (a + twoSource u v) 0
            (fun q => ¬ Reach G (commonPositive q Finset.univ Finset.univ) u v) := by
    rw [currentPartition_product_eq_connectedMass G Finset.univ K a u v,← totalCurrentEventMass_true]
    simpa only [true_and] using
      (totalCurrentEventMass_add_complement G Finset.univ Finset.univ K (a + twoSource u v) 0
        (fun _ => True) (fun q => Reach G (commonPositive q Finset.univ Finset.univ) u v)).symm
  have identity := congrArg ENNReal.toReal split
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (currentPartition_ne_top _ _ _ _)
    (currentPartition_ne_top _ _ _ _)) (totalCurrentEventMass_ne_top _ _ _ _ _),
    ENNReal.toReal_mul,ENNReal.toReal_mul] at identity
  have nonzero : (currentPartition G Finset.univ K 0).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨currentPartition_zero_ne_zero _ _ _,currentPartition_ne_top _ _ _ _⟩
  field_simp [nonzero]
  linarith only [identity]

theorem zeroField_spinBondCovariance_eq_disconnectedMass (G : Graph V E)
    (K : E → ℝ≥0) (a b : V) (e : E) :
    let u := G.src e
    let v := G.dst e
    fieldIsingCovariance G (fun j => K j) (fun _ => 0) (zeroFieldSpinCharacter (twoSource a b)) (bondSpin G e) =
      (totalCurrentEventMass G Finset.univ Finset.univ K (twoSource a b + twoSource u v) 0
        (fun q => ¬ Reach G (commonPositive q Finset.univ Finset.univ) u v)).toReal /
          ((currentPartition G Finset.univ K 0).toReal)^2 :=
  zeroField_sourceBondCovariance_eq_disconnectedMass G K (twoSource a b) e

private theorem hasDerivAt_zeroField_isingCorrelation_uniform (G : Graph V E) (a b : V) (K : ℝ) :
    HasDerivAt (fun t => isingCorrelation G (fun _ => t) a b)
      (∑ e, fieldIsingCovariance G (fun _ => K) (fun _ => 0) (zeroFieldSpinCharacter (twoSource a b)) (bondSpin G e)) K := by
  have coupling (t : ℝ) : isingAffineCouplings (fun _ : E => 0) (fun _ => 1) t = (fun _ => t) := by
    funext e
    simp [isingAffineCouplings]
  simpa only [coupling,zero_mul,mul_zero,zero_add,mul_one,one_mul,Finset.sum_const_zero,add_zero,
    zeroFieldAverage_twoSource_eq_correlation] using
    hasDerivAt_fieldIsingAverage_affine G (fun _ => 0) (fun _ => 1)
      (fun _ => 0) (fun _ => 0) (zeroFieldSpinCharacter (twoSource a b)) K

end
end PaperA.Ising.StaticWinding

namespace PaperA.Ising.GaussianReflection

open scoped Classical BigOperators ENNReal NNReal
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.StaticWinding PaperA.Ising.Torus PaperA.Relay.Current

noncomputable section

def torusSusceptibilityCurrentResponse (L : ℕ) [NeZero L] (K : ℝ≥0) : ℝ :=
  let G := graph L
  (∑ z : Vertex L, ∑ e : Bond L,
    (totalCurrentEventMass G Finset.univ Finset.univ (fun _ => K)
      (twoSource 0 z + twoSource (G.src e) (G.dst e)) 0
      (fun q => ¬ Reach G (commonPositive q Finset.univ Finset.univ) (G.src e) (G.dst e))).toReal) /
    ((currentPartition G Finset.univ (fun _ => K) 0).toReal)^2

theorem deriv_torusSusceptibility_eq_currentResponse (L : ℕ) [NeZero L] (K : ℝ≥0) :
    deriv (torusSusceptibility L) (K : ℝ) = torusSusceptibilityCurrentResponse L K := by
  have h := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Vertex L)))
    (fun z _ => hasDerivAt_zeroField_isingCorrelation_uniform (graph L) 0 z (K : ℝ))
  rw [show torusSusceptibility L = (fun t => ∑ z : Vertex L, isingCorrelation (graph L) (fun _ => t) 0 z) from rfl, h.deriv]
  simp only [torusSusceptibilityCurrentResponse,zeroField_spinBondCovariance_eq_disconnectedMass,Finset.sum_div]

theorem neg_deriv_inverse_torusSusceptibility_eq_currentResponse (L : ℕ) [NeZero L] (K : ℝ≥0) :
    -deriv (fun t => (torusSusceptibility L t)⁻¹) (K : ℝ) =
      torusSusceptibilityCurrentResponse L K / torusSusceptibility L (K : ℝ)^2 := by
  have pos : 0 < torusSusceptibility L (K : ℝ) := zero_lt_one.trans_le (one_le_torusSusceptibility K.property)
  have h := ((differentiable_torusSusceptibility L (K : ℝ)).hasDerivAt.inv pos.ne').deriv
  change -deriv ((torusSusceptibility L)⁻¹) (K : ℝ) = _
  rw [h,deriv_torusSusceptibility_eq_currentResponse,neg_div,neg_neg]

end
end PaperA.Ising.GaussianReflection
-/
-- P1 END PaperA.NativeTorusSusceptibilityCurrentResponse

-- P1 SOURCE PaperA.NativeTorusSusceptibilitySummation block
/-
module

public import PaperA.NativeCurrentSusceptibilityNormalized
public import PaperA.IsingTorusLaplacian

/-! Sum over the actual seam-inclusive torus bonds, with each bond
counted in both directions. -/

set_option autoImplicit false

@[expose] public section
namespace PaperA.Ising.GaussianReflection

noncomputable section
open scoped Classical BigOperators ENNReal NNReal
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.FK.Torus.IsingGeometry
open PaperA.Ising PaperA.Ising.Torus PaperA.Relay.Current

variable {L : ℕ} [NeZero L]

abbrev TorusOrientedBond (L : ℕ) [NeZero L] := Bond L × Vertex L × Vertex L

theorem torus_bond_endpoints_ne (hL : 5 ≤ L) (e : Bond L) :
    (graph L).src e ≠ (graph L).dst e := by
  obtain ⟨⟨d,x⟩,rfl⟩ := (bondAnchorEquiv hL).symm.surjective e
  intro same
  change (graph L).src (bondOfAnchor hL d x) = (graph L).dst (bondOfAnchor hL d x) at same
  have pair := graph_endpoints_bondOfAnchor hL d x
  rw [same] at pair
  simp only [Finset.insert_eq_of_mem (Finset.mem_singleton_self _)] at pair
  have xm : x ∈ ({(graph L).dst (bondOfAnchor hL d x)} : Finset (Vertex L)) :=
    pair.symm ▸ Finset.mem_insert_self _ _
  have ym : Function.update x d (x d + 1) ∈ ({(graph L).dst (bondOfAnchor hL d x)} : Finset (Vertex L)) :=
    pair.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have sameAt := congrFun ((Finset.mem_singleton.mp xm).trans (Finset.mem_singleton.mp ym).symm) d
  rw [Function.update_self] at sameAt
  have zero : (0 : Fin L) = 1 := add_left_cancel (by simpa only [add_zero] using sameAt)
  have impossible := congrArg Fin.val zero
  rw [Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < L)] at impossible
  simp at impossible

theorem sum_torus_orientedBond {A : Type*} [AddCommMonoid A] (hL : 5 ≤ L)
    (F : Vertex L → Vertex L → A) :
    (∑ e ∈ currentFirstExitIndex (graph L) ∅, F e.2.1 e.2.2) =
      ∑ e : Bond L, (F ((graph L).src e) ((graph L).dst e) + F ((graph L).dst e) ((graph L).src e)) := by
  let code (p : Bond L × Bool) : TorusOrientedBond L :=
    if p.2 then (p.1,(graph L).src p.1,(graph L).dst p.1)
    else (p.1,(graph L).dst p.1,(graph L).src p.1)
  have injective : Function.Injective code := by
    rintro ⟨b,i⟩ ⟨c,j⟩ eq
    have same := congrArg Prod.fst eq
    have bc : b = c := by cases i <;> cases j <;> simpa [code] using same
    subst c
    have distinct := torus_bond_endpoints_ne hL b
    cases i <;> cases j <;> simp [code,distinct,Ne.symm distinct] at eq ⊢
  have image : (Finset.univ : Finset (Bond L × Bool)).image code = currentFirstExitIndex (graph L) ∅ := by
    ext p
    simp only [Finset.mem_image,Finset.mem_univ,true_and,currentFirstExitIndex,Finset.mem_filter,
      Finset.notMem_empty,not_false_eq_true]
    constructor
    · rintro ⟨⟨e,b⟩,rfl⟩
      cases b <;> simp [code]
    · rcases p with ⟨e,u,v⟩
      rintro (⟨hs,hd⟩ | ⟨hs,hd⟩)
      · exact ⟨(e,true),by simp [code,hs,hd]⟩
      · exact ⟨(e,false),by simp [code,hs,hd]⟩
  rw [← image,Finset.sum_image injective.injOn,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e _
  simp [code]

/-- In the directed sum each vertex occurs exactly eight times at a
given endpoint, including bonds across the periodic seams. -/
theorem sum_torus_orientedBond_first {A : Type*} [AddCommMonoid A] (hL : 5 ≤ L) (f : Vertex L → A) :
    (∑ e ∈ currentFirstExitIndex (graph L) ∅, f e.2.1) = 8 • (∑ v : Vertex L, f v) := by
  rw [sum_torus_orientedBond hL (fun u _ => f u)]
  rw [← Equiv.sum_comp (bondAnchorEquiv hL).symm, Fintype.sum_prod_type]
  have row (i : Axis) : (∑ x : Vertex L, (f ((graph L).src ((bondAnchorEquiv hL).symm (i,x))) +
      f ((graph L).dst ((bondAnchorEquiv hL).symm (i,x))))) = 2 • (∑ x : Vertex L, f x) := by
    have map (x : Vertex L) : f ((graph L).src (bondOfAnchor hL i x)) + f ((graph L).dst (bondOfAnchor hL i x)) =
        f x + f (forwardVertex i x) := by
      have pairs := graph_endpoints_bondOfAnchor hL i x
      rcases ordered_or_swapped_of_pair_eq pairs with ⟨a,b⟩ | ⟨a,b⟩
      · rw [a,b,forwardVertex_eq]
      · rw [a,b,forwardVertex_eq,add_comm]
    have changeRow : (∑ x : Vertex L, (f ((graph L).src ((bondAnchorEquiv hL).symm (i,x))) +
        f ((graph L).dst ((bondAnchorEquiv hL).symm (i,x))))) = ∑ x : Vertex L, (f x + f (forwardVertex i x)) :=
      Finset.sum_congr rfl (fun x _ => map x)
    rw [changeRow,Finset.sum_add_distrib]
    have shifted : (∑ x : Vertex L, f (forwardVertex i x)) = ∑ x : Vertex L, f x := by
      simpa only [translateVertex_apply,forwardVertex_eq_add_step] using
        Equiv.sum_comp (translateVertex (torusCoordinateStep i)) f
    rw [shifted,two_nsmul]
  simp_rw [row]
  rw [Finset.sum_const,Finset.card_univ,show Fintype.card Axis = 4 from rfl,smul_smul]
  rfl

theorem sum_torus_orientedBond_second {A : Type*} [AddCommMonoid A] (hL : 5 ≤ L) (f : Vertex L → A) :
    (∑ e ∈ currentFirstExitIndex (graph L) ∅, f e.2.2) = 8 • (∑ v : Vertex L, f v) := by
  rw [← sum_torus_orientedBond_first hL f,sum_torus_orientedBond hL (fun _ v => f v),
    sum_torus_orientedBond hL (fun u _ => f u)]
  apply Finset.sum_congr rfl
  intro e _
  exact add_comm _ _

theorem torusCorrelation_eq_displacement (hL : 5 ≤ L) (K : ℝ≥0) (u v : Vertex L) :
    isingCorrelation (graph L) (fun _ => (K : ℝ)) u v = torusSpatialCorrelation (K : ℝ) (v-u) := by
  have translated := (isingCorrelation_translation hL K.property (-u) u v).symm
  rw [add_neg_cancel,← sub_eq_add_neg] at translated
  exact translated

theorem sum_torusCorrelation_row (hL : 5 ≤ L) (K : ℝ≥0) (u : Vertex L) (f : ℝ → ℝ) :
    (∑ v, f (isingCorrelation (graph L) (fun _ => (K : ℝ)) u v)) =
      ∑ v : Vertex L, f (torusSpatialCorrelation (K : ℝ) v) := by
  simp_rw [torusCorrelation_eq_displacement hL]
  simpa only [translateVertex_apply,sub_eq_add_neg] using
    Equiv.sum_comp (translateVertex (-u)) (fun v => f (torusSpatialCorrelation (K : ℝ) v))

private theorem crossPairExteriorMass_eq_separated {V E : Type*} (G : Graph V E) [Fintype V] [Fintype E]
    (K : E → ℝ≥0) (o x u v : V) :
    crossPairExteriorMass G K o x u v = separatedCurrentMass G K o u x v := by
  unfold separatedCurrentMass
  simp only [mem_totalCurrentRootCluster,totalCurrent_crossPair_disconnected_eq_sum_outside]
  rfl

theorem deriv_torusSusceptibility_eq_oriented_separated (hL : 5 ≤ L) (K : ℝ≥0) :
    let D := separatedCurrentProbability (graph L) (fun _ => K)
    deriv (torusSusceptibility L) (K : ℝ) =
      ∑ x : Vertex L, ∑ e ∈ currentFirstExitIndex (graph L) ∅, D 0 e.2.1 x e.2.2 := by
  intro D
  rw [deriv_torusSusceptibility_eq_exterior_crossPairs]
  simp_rw [crossPairExteriorMass_eq_separated]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_div,sum_torus_orientedBond hL (fun u v => D 0 u x v)]
  apply Finset.sum_congr rfl
  intro e _
  let M := separatedCurrentMass (graph L) (fun _ => K)
  have fin (u v : Vertex L) : M 0 u x v ≠ ⊤ := by
    have below : M 0 u x v ≤ totalCurrentEventMass (graph L) Finset.univ Finset.univ (fun _ => K)
        (twoSource 0 u) (twoSource x v) (fun _ => True) := by
      unfold M separatedCurrentMass totalCurrentEventMass
      apply tsum_le_tsum
      intro q
      by_cases h : x ∈ totalCurrentRootCluster (graph L) q 0 <;> simp [h]
    rw [totalCurrentEventMass_true] at below
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (currentPartition_ne_top _ _ _ _)
      (currentPartition_ne_top _ _ _ _)) below
  rw [ENNReal.toReal_add (fin _ _) (fin _ _),add_div]
  rfl

end
end PaperA.Ising.GaussianReflection
-/
-- P1 END PaperA.NativeTorusSusceptibilitySummation
