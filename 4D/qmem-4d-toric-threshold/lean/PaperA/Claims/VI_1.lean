module

public import PaperA.NativeStrictHotKMSLifetime

/-!
# VI.1 · Polynomial thermal-frame lifetime

Paper label: sharp:thm:subexponential.

Checked Lean declarations:
- `PaperA.LowTemperature.native_strict_hot_kms_polynomial_lifetime`
- `PaperA.LowTemperature.native_strict_hot_kms_polynomial_lifetime_uniform`

The following Lean source blocks belong to this result. The build restores each
block to its original module so that shared imports and private declarations
retain their original scope.
-/

-- P1 SOURCE PaperA.BernoulliPrimitiveCoupling block
/-
module

public import PaperA.SlabMacroBadEvents

/-! Conditional primitive thinning on the original finite sample. The
density of the lower field is fixed even when the actual connector
probabilities depend on the complete first stage. -/

@[expose] public section
namespace PaperA.FK

noncomputable section
open scoped BigOperators Classical
open PaperA.FiniteBadEvents

/-- Conditional lower bit given the sampled actual bit. At inactive
interfaces it is an independent dummy bit. -/
def primitiveThinningGiven (a p : ℝ) (force y x : Bool) : ℝ :=
  if force then primitiveSuccessMass (if y then a / p else 0) x else primitiveSuccessMass a x

theorem primitiveThinningGiven_sum (a p : ℝ) (force y : Bool) :
    ∑ x, primitiveThinningGiven a p force y x = 1 := by
  cases force <;> cases y <;> simp [Fintype.univ_bool, primitiveThinningGiven, primitiveSuccessMass]

theorem primitiveThinningGiven_nonneg {a p : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hp : 0 ≤ p)
    (force y x : Bool) (hf : force = true → a ≤ p) : 0 ≤ primitiveThinningGiven a p force y x := by
  have hn (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1) : 0 ≤ primitiveSuccessMass q x := by
    cases x <;> simp [primitiveSuccessMass, hq, hq']
  by_cases ht : force = true
  · have hap := hf ht
    have hr : a / p ≤ 1 := by
      by_cases hp' : p = 0
      · simp [hp']
      · exact (div_le_iff₀ (lt_of_le_of_ne hp (Ne.symm hp'))).mpr (by simpa using hap)
    cases y
    · simpa [primitiveThinningGiven, ht] using hn 0 le_rfl (by norm_num)
    · simpa [primitiveThinningGiven, ht] using hn (a / p) (div_nonneg ha hp) hr
  · simpa [primitiveThinningGiven, ht] using hn a ha ha'

theorem primitiveThinningGiven_mul_actual {a p : ℝ} (ha : 0 ≤ a)
    (force y x : Bool) (hf : force = true → a ≤ p) :
    primitiveThinningGiven a p force y x * primitiveSuccessMass p y =
      primitiveThinningMass a p force x y := by
  cases force
  · rfl
  · have hle := hf rfl
    by_cases hz : p = 0
    · have hza : a = 0 := le_antisymm (hz ▸ hle) ha
      subst p a
      cases y <;> cases x <;> simp [primitiveThinningGiven, primitiveSuccessMass, primitiveThinningMass]
    · cases y <;> cases x <;>
        simp [primitiveThinningGiven, primitiveSuccessMass, primitiveThinningMass, sub_mul, div_mul_cancel₀ _ hz]

variable {Ω Index : Type*} [Fintype Index]

/-- Joint mass of the original sample and a lower primitive field sampled
conditional on the actual indicators read from that same sample. -/
def realizedPrimitiveMass (a : ℝ) (μ : Ω → ℝ) (force : Index → Bool)
    (p : Index → ℝ) (outcome : Ω → Index → Bool) (x : Index → Bool) (ω : Ω) : ℝ :=
  μ ω * ∏ i, primitiveThinningGiven a (p i) (force i) (outcome ω i) (x i)

theorem realizedPrimitiveMass_nonneg (a : ℝ) (μ : Ω → ℝ) (force : Index → Bool) (p : Index → ℝ)
    (outcome : Ω → Index → Bool) (x : Index → Bool) (ω : Ω)
    (hμ : 0 ≤ μ ω) (ha : 0 ≤ a) (ha' : a ≤ 1) (hp : ∀ i, 0 ≤ p i)
    (hforce : ∀ i, force i = true → a ≤ p i) :
    0 ≤ realizedPrimitiveMass a μ force p outcome x ω :=
  mul_nonneg hμ (Finset.prod_nonneg fun i _ =>
    primitiveThinningGiven_nonneg ha ha' (hp i) _ _ _ (hforce i))

theorem realizedPrimitiveMass_actual [DecidableEq Index] (a : ℝ) (μ : Ω → ℝ) (force : Index → Bool) (p : Index → ℝ)
    (outcome : Ω → Index → Bool) (ω : Ω) :
    ∑ x, realizedPrimitiveMass a μ force p outcome x ω = μ ω := by
  unfold realizedPrimitiveMass
  rw [← Finset.mul_sum, ← Fintype.prod_sum]
  simp only [primitiveThinningGiven_sum, Finset.prod_const_one, mul_one]

theorem realizedPrimitiveMass_forbidden (a : ℝ) (μ : Ω → ℝ) (force : Index → Bool) (p : Index → ℝ)
    (outcome : Ω → Index → Bool) (x : Index → Bool) (ω : Ω) (i : Index)
    (hf : force i = true) (hx : x i = true) (hy : outcome ω i = false) :
    realizedPrimitiveMass a μ force p outcome x ω = 0 := by
  unfold realizedPrimitiveMass
  rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
  simp [primitiveThinningGiven, primitiveSuccessMass, hf, hx, hy]

/-- The lower field retains its product law when its bits are coupled to
the original sample, rather than only to an independently resampled copy
of the interface indicators. -/
theorem realizedPrimitiveMass_lower [Fintype Ω] (a : ℝ) (μ : Ω → ℝ) (force : Index → Bool) (p : Index → ℝ)
    (outcome : Ω → Index → Bool) (x : Index → Bool) (ha : 0 ≤ a)
    (hforce : ∀ i, force i = true → a ≤ p i)
    (hactual : ∀ y, eventMass μ (fun ω => outcome ω = y) = ∏ i, primitiveSuccessMass (p i) (y i)) :
    ∑ ω, realizedPrimitiveMass a μ force p outcome x ω = ∏ i, primitiveSuccessMass a (x i) := by
  let W (y : Index → Bool) := ∏ i, primitiveThinningGiven a (p i) (force i) (y i) (x i)
  have he : (∑ ω, μ ω * W (outcome ω)) =
      ∑ y, eventMass μ (fun ω => outcome ω = y) * W y := by
    symm
    unfold eventMass
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro ω _
    simp [ite_mul]
  change ∑ ω, μ ω * W (outcome ω) = _
  rw [he]
  calc
    _ = ∑ y, conditionalPrimitiveThinningMass a (fun _ : Unit => force) (fun _ => p) () x y := by
      apply Finset.sum_congr rfl
      intro y _
      rw [hactual y, mul_comm]
      dsimp only [W]
      rw [← Finset.prod_mul_distrib, conditionalPrimitiveThinningMass]
      exact Finset.prod_congr rfl (fun i _ => primitiveThinningGiven_mul_actual ha _ _ _ (hforce i))
    _ = _ := by
      simpa only [one_mul] using conditionalPrimitiveThinning_independent a (fun _ : Unit => 1)
        (fun _ => force) (fun _ => p) () x

end
end PaperA.FK
-/
-- P1 END PaperA.BernoulliPrimitiveCoupling

-- P1 SOURCE PaperA.FKAnnularIterationScale block
/-
module

public import PaperA.FKAnnularLocalUniqueness

/-! At the manuscript scale there are enough eight-level blocks for the
seed count, and at most square-root many blocks for the union bound. -/

@[expose] public section
namespace PaperA.FK.AnnularHalving

noncomputable section
open scoped Classical
open Filter Asymptotics
open PaperA.FiniteBadEvents PaperA.Ising.FreeLatticeBox PaperA.FK.LocalArmDensity

set_option maxHeartbeats 1500000 in
theorem eventually_annularStage_budget {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) :
    ∀ᶠ T : ℕ in atTop,
      let R := ⌊(a/8) * (T : ℝ)⌋₊
      let blocks := annularStages T (R/2) (R/4) / 8
      R ≤ T ∧ 0 < R/2 ∧ 80*T^3 ≤ 2^blocks ∧ (blocks : ℝ) ≤ Real.sqrt (T : ℝ) := by
  have natTop := tendsto_natCast_atTop_atTop (R := ℝ)
  have sqrtTop := Real.tendsto_sqrt_atTop.comp natTop
  have wide := natTop.eventually_ge_atTop (128/a)
  have many := sqrtTop.eventually_ge_atTop (2048/a)
  let c := (a/2048) * Real.log 2
  have hc : 0 < c := mul_pos (by positivity) (Real.log_pos (by norm_num))
  have smallLog := natTop.eventually
    ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).def (show 0 < c/6 by positivity))
  have constSmall := sqrtTop.eventually_ge_atTop (2*Real.log 80/c)
  filter_upwards [wide, many, smallLog, constSmall, eventually_ge_atTop (1 : ℕ)]
    with T hwide hmany hlog hconst hT
  let R := ⌊(a/8) * (T : ℝ)⌋₊
  let b := R/2
  let inner := R/4
  let span := b-inner
  let d := annularStride T
  let blocks := annularStages T b inner / 8
  let S := Real.sqrt (T : ℝ)
  have hTR : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hTp : 0 < (T : ℝ) := zero_lt_one.trans_le hTR
  have hS : 0 < S := Real.sqrt_pos.mpr hTp
  have hS₁ : 1 ≤ S := Real.one_le_sqrt.mpr hTR
  have square : S*S = (T : ℝ) := Real.mul_self_sqrt hTp.le
  have dLower : S ≤ (d : ℝ) := Nat.le_ceil _
  have dUpper : (d : ℝ) ≤ 2*S := by
    have hceil : (d : ℝ) < S+1 := Nat.ceil_lt_add_one hS.le
    linarith
  have hd : 0 < d := Nat.cast_pos.mp (hS.trans_le dLower)
  have hR : R ≤ T := by
    have hfloor : (R : ℝ) ≤ (a/8) * (T : ℝ) := Nat.floor_le (by positivity)
    have hmul := mul_le_mul_of_nonneg_right ha₁ hTp.le
    exact_mod_cast (show (R : ℝ) ≤ (T : ℝ) by linarith)
  have realSpan : a*(T : ℝ)/64 ≤ (span : ℝ) := by
    have hfloor : (a/8) * (T : ℝ) < (R : ℝ)+1 := Nat.lt_floor_add_one _
    have halves : R ≤ 4*span+3 := by dsimp [span, b, inner]; omega
    have halvesR : (R : ℝ) ≤ 4*(span : ℝ)+3 := by exact_mod_cast halves
    have large : 128 ≤ a * (T : ℝ) := by
      simpa only [mul_comm] using (div_le_iff₀ ha).mp hwide
    linarith
  have spanPos : 0 < span := Nat.cast_pos.mp ((by positivity : 0 < a*(T : ℝ)/64).trans_le realSpan)
  have hb₀ : 0 < b := spanPos.trans_le (Nat.sub_le ..)
  have blockEq : blocks = span/(8*d) := by
    unfold blocks annularStages span
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm d 8]
  have belowNext : span ≤ (8*d)*(blocks+1) := by
    have remainder := Nat.mod_lt span (Nat.mul_pos (by decide : 0 < 8) hd)
    have split := Nat.mod_add_div span (8*d)
    rw [← blockEq] at split
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have blockLower : (a/2048)*S ≤ (blocks : ℝ) := by
    have realNext : (span : ℝ) ≤ (8*(d : ℝ))*((blocks : ℝ)+1) := by exact_mod_cast belowNext
    have scaled := realSpan.trans (realNext.trans
      (mul_le_mul_of_nonneg_right (show 8*(d : ℝ) ≤ 16*S by linarith) (by positivity)))
    have oneMargin : 1 ≤ (a/2048)*S := by
      have h := (div_le_iff₀ ha).mp hmany
      change 2048 ≤ S*a at h
      linarith
    have twoMargin : (a/1024)*S ≤ (blocks : ℝ)+1 := by
      refine le_of_mul_le_mul_right ?_ hS
      calc
        _ = a*(T : ℝ)/1024 := by rw [← square]; ring
        _ ≤ _ := by linarith
    linarith
  have blockUpper : (blocks : ℝ) ≤ S := by
    refine le_of_mul_le_mul_right ?_ hS
    have fits : blocks*d ≤ T := calc
      _ ≤ annularStages T b inner * d :=
        Nat.mul_le_mul_right _ (Nat.div_le_self _ _)
      _ ≤ span := Nat.div_mul_le_self _ _
      _ ≤ b := Nat.sub_le ..
      _ ≤ T := (Nat.div_le_self _ _).trans hR
    calc
      _ ≤ (blocks : ℝ)*(d : ℝ) := mul_le_mul_of_nonneg_left dLower (Nat.cast_nonneg _)
      _ ≤ (T : ℝ) := by exact_mod_cast fits
      _ = S*S := square.symm
  have enough : 80*T^3 ≤ 2^blocks := by
    have hlogT : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg hTR
    change ‖Real.log (T : ℝ)‖ ≤ (c/6) * ‖(T : ℝ) ^ (1/2 : ℝ)‖ at hlog
    rw [← Real.sqrt_eq_rpow, Real.norm_of_nonneg hlogT, Real.norm_of_nonneg hS.le] at hlog
    have hconst' := (div_le_iff₀ hc).mp hconst
    change 2*Real.log 80 ≤ S*c at hconst'
    rw [mul_comm S c] at hconst'
    have tripleLog : 3 * Real.log (T : ℝ) ≤ c*S/2 := calc
      _ ≤ 3*(c/6*S) := mul_le_mul_of_nonneg_left hlog (by norm_num)
      _ = _ := by ring
    have cap : (80 : ℝ)*(T : ℝ)^3 ≤ (2 : ℝ)^blocks := by
      apply (Real.le_pow_iff_log_le (by positivity) (by norm_num)).mpr
      rw [Real.log_mul (by norm_num) (pow_pos hTp _).ne', Real.log_pow]
      calc
        _ ≤ c*S := by
          push_cast
          linarith only [tripleLog, hconst']
        _ = ((a/2048)*S)*Real.log 2 := by unfold c; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right blockLower (Real.log_nonneg (by norm_num))
    exact_mod_cast cap
  exact ⟨hR, hb₀, enough, blockUpper⟩

def localUniquenessSprinklingBound (T : ℕ) : ℝ :=
  (3*80^3 : ℝ) * (T : ℝ)^(19/2 : ℝ) * Real.exp (-((T : ℝ)^(1/4 : ℝ)))

set_option maxHeartbeats 1100000 in
/-- The sprinkling contribution to the suitable-scale local uniqueness
error, after fixing a base configuration in the density event. -/
theorem eventually_localUniqueness_failure_le {a C σ : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1)
    (hC : 0 < C) (hσ : 0 < σ) (hσ₁ : σ ≤ 1) :
    ∀ᶠ T : ℕ in atTop,
      let R := ⌊(a/8) * (T : ℝ)⌋₊
      ∀ ω : Finset (BoxBond T), BaseDense T R (densitySpacing C T) ω →
        eventMass (bernoulliMass σ) (fun γ => ¬ LocalUniqueness T R ω γ) ≤
          localUniquenessSprinklingBound T := by
  filter_upwards [eventually_annularStage_budget ha ha₁, eventually_densitySpacing_le_eighth ha hC,
    eventually_localUniqueness_failure_le_of_seed_capacity hC hσ hσ₁, eventually_ge_atTop (1 : ℕ)]
    with T budget mesh main hT
  dsimp only
  intro ω dense
  let R := ⌊(a/8) * (T : ℝ)⌋₊
  let b := R/2
  let blocks := annularStages T b (R/4)/8
  obtain ⟨hR,hb,capacity,many⟩ := budget
  have hbT : b ≤ T := (Nat.div_le_self _ _).trans hR
  have bCubed : b ≤ b^3 := by
    calc
      b = b^1 := (pow_one b).symm
      _ ≤ b^3 := Nat.pow_le_pow_right hb (by decide)
  have enough : (boundarySeeds T b (internalCubeBonds T R ω)).card ≤ 2^blocks := calc
    _ ≤ 64*b^3 + 16*b := boundarySeeds_card_le hbT hb _
    _ ≤ 80*b^3 := by omega
    _ ≤ 80*T^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbT 3)
    _ ≤ _ := capacity
  refine (main hR hb mesh.2 ω dense enough).trans ?_
  have nonneg : 0 ≤ annularHalvingBound T := by unfold annularHalvingBound; positivity
  have hTR : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have power : Real.sqrt (T : ℝ) * (T : ℝ)^9 = (T : ℝ)^(19/2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (T : ℝ) 9, ← Real.rpow_add hTR]
    norm_num
  calc
    _ ≤ Real.sqrt (T : ℝ) * annularHalvingBound T := mul_le_mul_of_nonneg_right many nonneg
    _ = (3*80^3 : ℝ) * (Real.sqrt (T : ℝ) * (T : ℝ)^9) *
        Real.exp (-((T : ℝ)^(1/4 : ℝ))) := by unfold annularHalvingBound; ring
    _ = _ := by rw [power]; rfl

end
end PaperA.FK.AnnularHalving
-/
-- P1 END PaperA.FKAnnularIterationScale

-- P1 SOURCE PaperA.FKBernoulliEmbedding block
/-
module

public import PaperA.BernoulliHaloConditioning

/-! Bernoulli event masses are unchanged by reading injectively indexed edges. -/

@[expose] public section
namespace PaperA.FK

noncomputable section
open scoped Classical BigOperators
open PaperA.FiniteBadEvents

private theorem bernoulliMass_map_equiv {A E : Type*} [Fintype A] [Fintype E]
    (e : A ≃ E) (σ : ℝ) (s : Finset A) :
    bernoulliMass σ (s.map e.toEmbedding) = bernoulliMass σ s := by
  unfold bernoulliMass selected
  symm
  refine Finset.prod_equiv e (fun _ => by simp only [Finset.mem_univ]) ?_
  intro a _
  simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply]

/-- In the restricted product field each edge retains its original label and
Bernoulli parameter. This identity applies to any event on the restricted field. -/
theorem bernoulliEvent_restrict_embedding {A E : Type*} [Fintype A] [Fintype E]
    (e : A ↪ E) (σ : ℝ) (P : Finset A → Prop) :
    eventMass (bernoulliMass σ) (fun ω => P (restrictEdges e ω)) =
      eventMass (bernoulliMass σ) P := by
  let inside := (· ∈ Set.range e)
  let t : A ≃ {a : E // inside a} := Equiv.ofInjective e e.injective
  let Q (ω : Finset {a : E // inside a}) := P (ω.map t.symm.toEmbedding)
  let mass (inst : Fintype {a : E // inside a}) :=
    @eventMass _ (@Finset.fintype _ inst) (@bernoulliMass _ inst σ) Q
  have sameMass (a b : Fintype {a : E // inside a}) : mass a = mass b :=
    congrArg mass (Subsingleton.elim a b)
  have read (ω : Finset E) : (restrictTo inside ω).map t.symm.toEmbedding = restrictEdges e ω := by
    ext a
    rw [Finset.mem_map_equiv, mem_restrictTo, mem_restrictEdges]
    rfl
  calc
    _ = eventMass (bernoulliMass σ) (fun ω => Q (restrictTo inside ω)) := by
      apply congrArg (eventMass (bernoulliMass σ))
      funext ω
      exact (congrArg P (read ω)).symm
    _ = eventMass (bernoulliMass σ) Q := (bernoulliEvent_restrict inside σ Q).trans (sameMass _ _)
    _ = _ := by
      unfold eventMass
      rw [← Equiv.sum_comp (Equiv.finsetCongr t)]
      apply Finset.sum_congr rfl
      intro s _
      change (if P ((s.map t.toEmbedding).map t.symm.toEmbedding) then
        bernoulliMass σ (s.map t.toEmbedding) else 0) = (if P s then bernoulliMass σ s else 0)
      have remap : (s.map t.toEmbedding).map t.symm.toEmbedding = s := by
        ext a
        simp only [Finset.mem_map_equiv, Equiv.symm_symm, Equiv.symm_apply_apply]
      rw [remap, bernoulliMass_map_equiv]

end
end PaperA.FK
-/
-- P1 END PaperA.FKBernoulliEmbedding

-- P1 SOURCE PaperA.FKFreeLeafMarginal block
/-
module

public import PaperA.FKSubgraph
public import Mathlib.Data.Finset.Sum

/-! Marginalize free edges with one endpoint a leaf. -/

@[expose] public section
namespace PaperA.FK

noncomputable section
open scoped BigOperators Classical

variable {V E S : Type*}

/-- Attach one pendant edge for each exterior vertex. Several leaves may
have the same attachment vertex. -/
def Graph.attachLeaves (G : Graph V E) (attach : S → V) (flip : S → Bool) :
    Graph (V ⊕ S) (E ⊕ S) where
  src := Sum.elim (Sum.inl ∘ G.src) (fun s => if flip s then Sum.inr s else Sum.inl (attach s))
  dst := Sum.elim (Sum.inl ∘ G.dst) (fun s => if flip s then Sum.inl (attach s) else Sum.inr s)

def Graph.leafEmbedding (G : Graph V E) (attach : S → V) (flip : S → Bool) :
    G.Embedding (G.attachLeaves attach flip) where
  vertex := Function.Embedding.inl
  edge := Function.Embedding.inl
  src_eq _ := rfl
  dst_eq _ := rfl

private theorem leaf_spin_eq (G : Graph V E) (attach : S → V) (flip : S → Bool)
    (x : V ⊕ S → Bit) (s : S) :
    (x ((G.attachLeaves attach flip).src (.inr s)) = x ((G.attachLeaves attach flip).dst (.inr s))) ↔
      x (.inl (attach s)) = x (.inr s) := by
  cases h : flip s with
  | false => simp only [Graph.attachLeaves, Sum.elim_inr, h, Bool.false_eq_true, ite_false]
  | true =>
    simp only [Graph.attachLeaves, Sum.elim_inr, h, ite_true]
    exact eq_comm

private def leafSpinEquiv (G : Graph V E) (attach : S → V) (flip : S → Bool)
    (η : Finset E) (γ : Finset S) :
    spins (G.attachLeaves attach flip) (η.disjSum γ) ≃ spins G η × ({s : S // s ∉ γ} → Bit) where
  toFun x := ⟨⟨fun u => x.val (Sum.inl u), fun e he =>
    x.property (Sum.inl e) (Finset.inl_mem_disjSum.mpr he)⟩, fun s => x.val (Sum.inr s.val)⟩
  invFun x := ⟨Sum.elim x.1.val (fun s => if hs : s ∈ γ then x.1.val (attach s) else x.2 ⟨s,hs⟩), by
    rintro (e | s) he
    · exact x.1.property e (Finset.inl_mem_disjSum.mp he)
    · apply (leaf_spin_eq G attach flip _ s).2
      change x.1.val (attach s) = (if hs : s ∈ γ then x.1.val (attach s) else x.2 ⟨s,hs⟩)
      rw [dite_eq_left (Finset.inr_mem_disjSum.mp he)]⟩
  left_inv x := by
    apply Subtype.ext
    funext u
    cases u with
    | inl v => rfl
    | inr s =>
      change (if hs : s ∈ γ then x.val (Sum.inl (attach s)) else x.val (Sum.inr s)) = _
      by_cases hs : s ∈ γ
      · rw [dite_eq_left hs]
        exact (leaf_spin_eq G attach flip x.val s).1
          (x.property (Sum.inr s) (Finset.inr_mem_disjSum.mpr hs))
      · rw [dite_eq_right hs]
  right_inv x := by
    apply Prod.ext
    · rfl
    · funext s
      change (if hs : s.val ∈ γ then x.1.val (attach s.val) else x.2 ⟨s.val,hs⟩) = x.2 s
      rw [dite_eq_right s.property]

variable [Fintype V] [Fintype E] [Fintype S]

private theorem spin_count {X Y : Type*} [Fintype X] (G : Graph X Y) (η : Finset Y) :
    Nat.card (spins G η) = 2 ^ clusters G η := by
  rw [Module.natCard_eq_pow_finrank (K := Bit), Nat.card_zmod, spin_dimension]

omit [Fintype E] in
private theorem attached_cluster_factor (G : Graph V E) (attach : S → V) (flip : S → Bool)
    (η : Finset E) (γ : Finset S) :
    (2 : ℝ) ^ clusters (G.attachLeaves attach flip) (η.disjSum γ) =
      2 ^ clusters G η * 2 ^ Nat.card {s : S // s ∉ γ} := by
  have h := Nat.card_congr (leafSpinEquiv G attach flip η γ)
  rw [Nat.card_prod, Nat.card_fun, Nat.card_zmod, spin_count, spin_count] at h
  exact_mod_cast h

private def leafFactor (q : S → ℝ) (γ : Finset S) : ℝ :=
  2 ^ Nat.card {s : S // s ∉ γ} * ∏ s : S, bondFactor q γ s

private theorem attached_weight (G : Graph V E) (attach : S → V) (flip : S → Bool)
    (p : E → ℝ) (q : S → ℝ)
    (η : Finset E) (γ : Finset S) :
    weight (G.attachLeaves attach flip) (Sum.elim p q) (η.disjSum γ) =
      weight G p η * leafFactor q γ := by
  unfold weight leafFactor
  rw [attached_cluster_factor G attach flip η γ, Fintype.prod_sum_type]
  simp only [bondFactor, Sum.elim_inl, Sum.elim_inr, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum]
  ring

private theorem attached_partition (G : Graph V E) (attach : S → V) (flip : S → Bool)
    (p : E → ℝ) (q : S → ℝ) :
    partition (G.attachLeaves attach flip) (Sum.elim p q) = partition G p * ∑ γ, leafFactor q γ := by
  unfold partition
  rw [← Equiv.sum_comp Finset.sumEquiv.toEquiv.symm, Fintype.sum_prod_type]
  change (∑ η : Finset E, ∑ γ : Finset S,
    weight (G.attachLeaves attach flip) (Sum.elim p q) (η.disjSum γ)) = _
  simp_rw [attached_weight, ← Finset.mul_sum]
  rw [← Finset.sum_mul]

/-- At free boundary conditions the marginal of every event on the internal
edges is identical after attaching any family of leaves. -/
theorem graphEvent_attachLeaves (G : Graph V E) (attach : S → V) (flip : S → Bool)
    {p : E → ℝ} {q : S → ℝ}
    (hp : admissible p) (hq : admissible q) (A : Finset E → Prop) :
    graphEvent (G.attachLeaves attach flip) (Sum.elim p q)
        (fun ω => A ((G.leafEmbedding attach flip).restrict ω)) = graphEvent G p A := by
  have all : admissible (Sum.elim p q) := by
    rintro (e | s)
    · exact hp e
    · exact hq s
  have factor : (∑ γ, leafFactor q γ) ≠ 0 := by
    intro h
    have pos := partition_pos (G.attachLeaves attach flip) all
    rw [attached_partition, h, mul_zero] at pos
    exact lt_irrefl _ pos
  have marginal (η : Finset E) :
      (∑ γ, graphLaw (G.attachLeaves attach flip) (Sum.elim p q) (η.disjSum γ)) = graphLaw G p η := by
    simp only [graphLaw, attached_weight, ← Finset.sum_div, ← Finset.mul_sum, attached_partition,
      mul_div_mul_right _ _ factor]
  have restrict (η : Finset E) (γ : Finset S) :
      (G.leafEmbedding attach flip).restrict (η.disjSum γ) = η := by
    ext e
    exact (Graph.Embedding.mem_restrict _ _ _).trans Finset.inl_mem_disjSum
  unfold graphEvent
  rw [← Equiv.sum_comp Finset.sumEquiv.toEquiv.symm, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro η _
  change (∑ γ : Finset S, if A ((G.leafEmbedding attach flip).restrict (η.disjSum γ)) then
    graphLaw (G.attachLeaves attach flip) (Sum.elim p q) (η.disjSum γ) else 0) = _
  simp_rw [restrict]
  by_cases h : A η
  · simpa only [h, ite_true] using marginal η
  · simp [h]

end
end PaperA.FK
-/
-- P1 END PaperA.FKFreeLeafMarginal

-- P1 SOURCE PaperA.FKHalfBoxComplexContact block
/-
module

public import PaperA.IsingLeeYangSurfaceResponse
public import PaperA.FKHalfSpaceSpinLimit
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The finite contact spins of the two actual half-box exhaustions are
holomorphic in the positive-field half-plane and uniformly locally bounded. -/

@[expose] public section
namespace PaperA.FK.LocalArmDensity

noncomputable section
open scoped Classical BigOperators
open Filter Set Complex PaperA.Ising PaperA.Ising.FreeLatticeBox PaperA.Ising.LeeYang

private theorem halfBoxMixed_src_of_base {k : ℕ} (e : HalfBoxBond k)
    (h : halfBoxBase k ((halfBoxGraph k).src e)) :
    (halfBoxMixedGraph k).src e = Sum.inl () :=
  boundaryVertex_eq_wired h

private theorem halfBoxMixed_dst_of_base {k : ℕ} (e : HalfBoxBond k)
    (h : halfBoxBase k ((halfBoxGraph k).dst e)) :
    (halfBoxMixedGraph k).dst e = Sum.inl () :=
  boundaryVertex_eq_wired h

private theorem halfBoxWired_src_of_base {k : ℕ} (e : HalfBoxBond k)
    (h : halfBoxBase k ((halfBoxGraph k).src e)) :
    (halfBoxWiredGraph k).src e = Sum.inl () := by
  change boundaryVertex (halfBoxBoundary k) ((halfBoxMixedGraph k).src e) = _
  rw [halfBoxMixed_src_of_base e h]
  exact boundaryVertex_eq_wired trivial

private theorem halfBoxWired_dst_of_base {k : ℕ} (e : HalfBoxBond k)
    (h : halfBoxBase k ((halfBoxGraph k).dst e)) :
    (halfBoxWiredGraph k).dst e = Sum.inl () := by
  change boundaryVertex (halfBoxBoundary k) ((halfBoxMixedGraph k).dst e) = _
  rw [halfBoxMixed_dst_of_base e h]
  exact boundaryVertex_eq_wired trivial

private theorem halfBoxMixed_marked {k : ℕ} (e : HalfBoxBond k) (hm : e ∈ halfBoxFaceBonds k) :
    (halfBoxMixedGraph k).src e = Sum.inl () ∨ (halfBoxMixedGraph k).dst e = Sum.inl () :=
  ((Finset.mem_filter.mp hm).2).imp (halfBoxMixed_src_of_base e) (halfBoxMixed_dst_of_base e)

private theorem halfBoxWired_marked {k : ℕ} (e : HalfBoxBond k) (hm : e ∈ halfBoxFaceBonds k) :
    (halfBoxWiredGraph k).src e = Sum.inl () ∨ (halfBoxWiredGraph k).dst e = Sum.inl () :=
  ((Finset.mem_filter.mp hm).2).imp (halfBoxWired_src_of_base e) (halfBoxWired_dst_of_base e)

private theorem surfaceFieldMultiplicity_dst_pos {V E : Type*} (G : Graph V E) (M : Finset E)
    {e : E} (he : e ∈ M) : 0 < surfaceFieldMultiplicity G M (G.dst e) := by
  unfold surfaceFieldMultiplicity
  have one_le : 1 ≤ ∑ a ∈ M, if G.dst e = G.src a ∨ G.dst e = G.dst a then (1:ℕ) else 0 := by
    have term_le := Finset.single_le_sum
      (f := fun a => if G.dst e = G.src a ∨ G.dst e = G.dst a then (1:ℕ) else 0)
      (fun _ _ => Nat.zero_le _) he
    simpa only [or_true, ite_true] using term_le
  omega

def halfBoxContactComplex (full : Bool) (n : ℕ) (β : ℝ) (h : ℂ) : ℂ :=
  let k := n+1
  let e := halfBoxContact (Nat.succ_pos n)
  let z := Complex.exp ((-2*(β:ℂ))*h)
  if full then surfaceFieldResponse (halfBoxWiredGraph k) (halfBoxFaceBonds k) (.inl ())
    ((halfBoxWiredGraph k).dst e) β z
  else surfaceFieldResponse (halfBoxMixedGraph k) (halfBoxFaceBonds k) (.inl ())
    ((halfBoxMixedGraph k).dst e) β z

private theorem isingCorrelation_fintype_congr {V E : Type*} (G : Graph V E) (K : E → ℝ)
    (u v : V) (fV gV : Fintype V) (fE gE : Fintype E) :
    @isingCorrelation V E fV fE G K u v = @isingCorrelation V E gV gE G K u v := by
  cases Subsingleton.elim fV gV
  cases Subsingleton.elim fE gE
  rfl

set_option maxHeartbeats 1100000 in
theorem halfBoxContactComplex_ofReal (full : Bool) (n : ℕ) (β h : ℝ) :
    halfBoxContactComplex full n β (h : ℂ) = (halfBoxContactSpin full n β h : ℂ) := by
  let e := halfBoxContact (Nat.succ_pos n)
  have contact : halfBoxBase (n+1) ((halfBoxGraph (n+1)).src e) := rfl
  have z : Complex.exp ((-2*(β:ℂ))*(h:ℂ)) = (Real.exp (-2*(β*h)) : ℂ) := by
    rw [ofReal_exp]
    push_cast
    ring_nf
  cases full
  · simp only [halfBoxContactComplex, halfBoxContactSpin, Bool.false_eq_true, ite_false, z,
      halfBoxMixed_src_of_base (halfBoxContact (Nat.succ_pos n)) contact, halfBoxCouplings]
    have key := surfaceFieldResponse_eq_isingCorrelation (halfBoxMixedGraph (n+1)) (halfBoxFaceBonds (n+1))
      (.inl ()) ((halfBoxMixedGraph (n+1)).dst e) (fun a ha => halfBoxMixed_marked a ha) β h
    refine key.trans (congrArg Complex.ofReal ?_)
    apply isingCorrelation_fintype_congr
  · simp only [halfBoxContactComplex, halfBoxContactSpin, ite_true, z,
      halfBoxWired_src_of_base (halfBoxContact (Nat.succ_pos n)) contact, halfBoxCouplings]
    have key := surfaceFieldResponse_eq_isingCorrelation (halfBoxWiredGraph (n+1)) (halfBoxFaceBonds (n+1))
      (.inl ()) ((halfBoxWiredGraph (n+1)).dst e) (fun a ha => halfBoxWired_marked a ha) β h
    refine key.trans (congrArg Complex.ofReal ?_)
    apply isingCorrelation_fintype_congr

private theorem norm_surfaceActivity {β : ℝ} (h : ℂ) :
    ‖Complex.exp ((-2*(β:ℂ))*h)‖ = Real.exp (-2*β*h.re) := by
  have hc : -2*(β:ℂ) = ((-2*β : ℝ) : ℂ) := by push_cast; ring
  rw [hc, Complex.norm_exp, mul_re]
  simp only [ofReal_re, ofReal_im, zero_mul, sub_zero]

private theorem analyticAt_surfaceResponse_exp {V E : Type*} [Fintype V] [Fintype E]
    (G : Graph V E) (M : Finset E) (g v : V) {β : ℝ} (hβ : 0 < β)
    {h : ℂ} (hh : 0 < h.re) :
    AnalyticAt ℂ (fun w => surfaceFieldResponse G M g v β (Complex.exp ((-2*(β:ℂ))*w))) h := by
  let a (w : ℂ) := Complex.exp ((-2*(β:ℂ))*w)
  have act : AnalyticAt ℂ a h := by dsimp [a]; fun_prop
  have hz : ‖a h‖ < 1 := by
    change ‖Complex.exp ((-2*(β:ℂ))*h)‖ < 1
    rw [norm_surfaceActivity, Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (by linarith) hh
  have ha := surfaceFieldResponse_analyticAt G M g v hβ.le hz
  change AnalyticAt ℂ ((surfaceFieldResponse G M g v β) ∘ a) h
  exact AnalyticAt.comp (f := a) (x := h) ha act

set_option maxHeartbeats 1100000 in
theorem halfBoxContactComplex_analyticAt (full : Bool) (n : ℕ) {β : ℝ} (hβ : 0 < β)
    {h : ℂ} (hh : 0 < h.re) : AnalyticAt ℂ (halfBoxContactComplex full n β) h := by
  let e := halfBoxContact (Nat.succ_pos n)
  cases full
  · let G := halfBoxMixedGraph (n+1)
    exact analyticAt_surfaceResponse_exp G (halfBoxFaceBonds (n+1)) (.inl ()) (G.dst e) hβ hh
  · let G := halfBoxWiredGraph (n+1)
    exact analyticAt_surfaceResponse_exp G (halfBoxFaceBonds (n+1)) (.inl ()) (G.dst e) hβ hh

/-- Uniform in the depth of the box and in its boundary condition. -/
theorem halfBoxContactComplex_norm_le (full : Bool) (n : ℕ) {β d : ℝ}
    (hβ : 0 < β) (hd : 0 < d) {h : ℂ} (hh : d ≤ h.re) :
    ‖halfBoxContactComplex full n β h‖ ≤ (1+Real.exp (-2*β*d))/(1-Real.exp (-2*β*d)) := by
  let z := Complex.exp ((-2*(β:ℂ))*h)
  let R := Real.exp (-2*β*d)
  have hR : R < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by linarith) hd)
  have az : ‖z‖ ≤ R := by
    rw [show ‖z‖ = Real.exp (-2*β*h.re) from norm_surfaceActivity h]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hh (by linarith))
  have hz := az.trans_lt hR
  have estimate : ‖halfBoxContactComplex full n β h‖ ≤ (1+‖z‖)/(1-‖z‖) := by
    have he := halfBoxContact_marked (Nat.succ_pos n)
    cases full
    · exact surfaceFieldResponse_norm_le _ _ _ _ hβ.le hz
        (Or.inr (surfaceFieldMultiplicity_dst_pos (halfBoxMixedGraph _) _ he))
    · exact surfaceFieldResponse_norm_le _ _ _ _ hβ.le hz
        (Or.inr (surfaceFieldMultiplicity_dst_pos (halfBoxWiredGraph _) _ he))
  refine estimate.trans ?_
  apply (div_le_div_iff₀ (sub_pos.mpr hz) (sub_pos.mpr hR)).2
  exact (mul_le_mul_of_nonneg_right (by linarith only [az] : 1+‖z‖ ≤ 1+R) (sub_nonneg.mpr hR.le)).trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_left az 1) (by positivity))

end
end PaperA.FK.LocalArmDensity
-/
-- P1 END PaperA.FKHalfBoxComplexContact

-- P1 SOURCE PaperA.FKLocalDensityScale block
/-
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic

/-! Quantitative factors in the four-dimensional local density bound. -/

@[expose] public section
namespace PaperA.FK.LocalArmDensity

open Filter Asymptotics

/-- The spacing is taken after selecting the arm exponent. -/
noncomputable def densitySpacing (C : ℝ) (T : ℕ) : ℕ :=
  ⌈C * Real.log (T : ℝ) ^ (1 / 3 : ℝ)⌉₊

/-- For the doubled suitable cube, each translated test fits, and its
arm has enough radius to exit the central cube. -/
theorem doubledCube_radius_geometry {a : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) (t : ℕ) :
    let R := ⌊(a / 8) * ((2 * t : ℕ) : ℝ)⌋₊
    R + t ≤ 2 * t ∧ 3 * R ≤ ⌊a * (t : ℝ)⌋₊ := by
  let R := ⌊(a / 8) * ((2 * t : ℕ) : ℝ)⌋₊
  change R + t ≤ 2 * t ∧ 3 * R ≤ ⌊a * (t : ℝ)⌋₊
  have Rle : (R : ℝ) ≤ (a / 8) * ((2 * t : ℕ) : ℝ) := Nat.floor_le (by positivity)
  push_cast at Rle
  have hat := mul_le_mul_of_nonneg_right ha₁ (Nat.cast_nonneg t)
  have ht : (R : ℝ) ≤ (t : ℝ) := by nlinarith
  have hnat : R ≤ t := by exact_mod_cast ht
  refine ⟨by omega, Nat.le_floor ?_⟩
  push_cast
  nlinarith [mul_nonneg ha (Nat.cast_nonneg t : (0 : ℝ) ≤ (t : ℝ))]

/-- The rounded logarithmic spacing is positive and fits inside the
eighth-radius cube on every sufficiently large scale. -/
theorem eventually_densitySpacing_le_eighth {a C : ℝ} (ha : 0 < a) (hC : 0 < C) :
    ∀ᶠ T : ℕ in atTop, 0 < densitySpacing C T ∧ densitySpacing C T ≤ ⌊(a/8) * (T : ℝ)⌋₊ / 8 := by
  have small : (fun x : ℝ => C * Real.log x ^ (1 / 3 : ℝ)) =o[atTop] fun x => x := by
    simpa only [Real.rpow_one] using
      (isLittleO_log_rpow_rpow_atTop (1 / 3) (s := 1) (by norm_num)).const_mul_left C
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (small.def (show 0 < a / 512 by positivity))
  have hlarge : ∀ᶠ T : ℕ in atTop, 1024 / a ≤ (T : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop _
  filter_upwards [hn, hlarge, eventually_ge_atTop (2 : ℕ)] with T ht hbig h₂
  have hT : (1 : ℝ) < (T : ℝ) := by exact_mod_cast (show 1 < T by omega)
  have hf : 0 < C * Real.log (T : ℝ) ^ (1 / 3 : ℝ) :=
    mul_pos hC (Real.rpow_pos_of_pos (Real.log_pos hT) _)
  change ‖C * Real.log (T : ℝ) ^ (1 / 3 : ℝ)‖ ≤ (a / 512) * ‖(T : ℝ)‖ at ht
  rw [Real.norm_of_nonneg hf.le, Real.norm_of_nonneg (Nat.cast_nonneg T)] at ht
  have hceil : (densitySpacing C T : ℝ) < C * Real.log (T : ℝ) ^ (1 / 3 : ℝ) + 1 := Nat.ceil_lt_add_one hf.le
  have hfloor : (a/8) * (T : ℝ) < (⌊(a/8) * (T : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have habig : 1024 ≤ a * (T : ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ ha).mp hbig
  have bound : 8 * densitySpacing C T ≤ ⌊(a/8) * (T : ℝ)⌋₊ := by
    exact_mod_cast (show 8 * (densitySpacing C T : ℝ) ≤ (⌊(a/8) * (T : ℝ)⌋₊ : ℝ) by nlinarith)
  have pos : 0 < densitySpacing C T := Nat.cast_pos.mp (hf.trans_le (Nat.le_ceil _))
  exact ⟨pos, (Nat.le_div_iff_mul_le (by decide : 0 < 8)).mpr (by omega)⟩

/-- The ceiling and the choice of the constant pay for six powers of
the system size in the single-cube arm failure probability. -/
theorem six_log_le_arm_exponent {a C : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C) (hlarge : 6 ≤ a * C^3)
    {T : ℕ} (hT : 1 ≤ T) : 6 * Real.log (T : ℝ) ≤ a * (densitySpacing C T : ℝ)^3 := by
  have hlog : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (by exact_mod_cast hT)
  let x := Real.log (T : ℝ) ^ (1 / 3 : ℝ)
  have hx : 0 ≤ x := Real.rpow_nonneg hlog _
  have hcube : x ^ 3 = Real.log (T : ℝ) := by
    change (Real.log (T : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = _
    rw [← Real.rpow_mul_natCast hlog]
    norm_num
  have hceil : C * x ≤ (densitySpacing C T : ℝ) := Nat.le_ceil _
  calc
    _ ≤ (a * C^3) * Real.log (T : ℝ) := mul_le_mul_of_nonneg_right hlarge hlog
    _ = a * (C * x)^3 := by rw [mul_pow, hcube, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hC hx) hceil _) ha

/-- There are at most `81(T/m)^4` tested cubes. Combined with the
single-test failure bound, this gives the decay in Appendix I. -/
theorem fourDimensional_density_error_le {T R m : ℕ} (hm₀ : 0 < m) (hm : m ≤ R) (hR : R ≤ T)
    {a : ℝ} (hexp : 6 * Real.log (T : ℝ) ≤ a * (m : ℝ)^3) :
    ((2 * ((R - m) / m) + 1 : ℕ) : ℝ)^4 * Real.exp (-(a * (m : ℝ)^3)) ≤
      81 / ((T : ℝ)^2 * (m : ℝ)^4) := by
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm₀
  have hT : 0 < (T : ℝ) := Nat.cast_pos.mpr (hm₀.trans_le (hm.trans hR))
  have hsmall : (((R-m)/m : ℕ) : ℝ) ≤ (T : ℝ) / (m : ℝ) := by
    apply (le_div_iff₀ hm').mpr
    exact_mod_cast (Nat.div_mul_le_self (R - m) m).trans ((Nat.sub_le ..).trans hR)
  have hn : (1 : ℝ) ≤ (T : ℝ) / (m : ℝ) := by
    apply (le_div_iff₀ hm').mpr
    simpa only [one_mul] using (show (m : ℝ) ≤ (T : ℝ) by exact_mod_cast hm.trans hR)
  have hcount : ((2 * ((R-m)/m) + 1 : ℕ) : ℝ) ≤ 3 * ((T : ℝ) / (m : ℝ)) := by
    push_cast
    linarith
  have hdecay : Real.exp (-(a * (m : ℝ)^3)) ≤ ((T : ℝ)^6)⁻¹ := by
    calc
      _ ≤ Real.exp (-(6 * Real.log (T : ℝ))) := Real.exp_le_exp.mpr (neg_le_neg hexp)
      _ = _ := by
        rw [Real.exp_neg, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hT]
  calc
    _ ≤ (3 * ((T : ℝ) / (m : ℝ)))^4 * ((T : ℝ)^6)⁻¹ :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hcount _) hdecay (Real.exp_pos _).le (by positivity)
    _ = _ := by
      field_simp
      <;> ring

end PaperA.FK.LocalArmDensity
-/
-- P1 END PaperA.FKLocalDensityScale

-- P1 SOURCE PaperA.FKRectIncident block
/-
module

public import PaperA.FKFreeBoxIncidentLaw
public import PaperA.IsingFreeRectangles

/-! Incident bond labels for rectangles of arbitrary side lengths. -/

@[expose] public section
namespace PaperA.Ising.FreeLatticeBox

noncomputable section
open scoped Classical
open PaperA.FK PaperA.Cubical

/-- Add one exterior lattice layer on each side. -/
def paddedRect (top : Axis → ℕ) : Axis → ℕ := fun j => top j + 2

/-- The interior endpoint specifies the other three coordinates of the
exterior neighbor. The two sides of each face are distinguished even at radius zero. -/
@[ext] structure RectIncidentLeaf (top : Axis → ℕ) where
  axis : Axis
  lower : Bool
  inside : RectVertex top
  onFace : (inside axis).val = if lower then 0 else top axis

instance (top : Axis → ℕ) : Finite (RectIncidentLeaf top) :=
  Finite.of_injective (fun x : RectIncidentLeaf top => (x.axis,x.lower,x.inside)) (by
    intro a b eq
    exact RectIncidentLeaf.ext (congrArg Prod.fst eq)
      (congrArg (fun z => z.2.1) eq) (congrArg (fun z => z.2.2) eq))

instance (top : Axis → ℕ) : Fintype (RectIncidentLeaf top) := Fintype.ofFinite _

/-- Shift the original rectangle into the padded rectangle. -/
def rectInner (top : Axis → ℕ) : (rectGraph top).Embedding (rectGraph (paddedRect top)) :=
  rectEmbedding (fun _ => 1) (fun j => by change 1 + top j ≤ top j + 2; omega)

@[simp] theorem rectInner_val {top : Axis → ℕ} (u : RectVertex top) (j : Axis) :
    ((rectInner top).vertex u j).val = (u j).val+1 := rfl

def rectLeafVertex {top : Axis → ℕ} (x : RectIncidentLeaf top) : RectVertex (paddedRect top) :=
  Function.update ((rectInner top).vertex x.inside) x.axis
    ⟨if x.lower then 0 else top x.axis + 2, by change (if x.lower then 0 else top x.axis + 2) < top x.axis + 2 + 1; split <;> omega⟩

theorem rectLeafVertex_val {top : Axis → ℕ} (x : RectIncidentLeaf top) (j : Axis) :
    (rectLeafVertex x j).val =
      if j = x.axis then (if x.lower then 0 else top x.axis + 2) else (x.inside j).val+1 := by
  by_cases same : j = x.axis
  · subst j
    simp [rectLeafVertex]
  · simp [rectLeafVertex, same]

private theorem rectLeaf_far {top : Axis → ℕ} (x : RectIncidentLeaf top) (u : RectVertex top) :
    rectLeafVertex x ≠ (rectInner top).vertex u := by
  intro eq
  have h := congrArg (fun v : RectVertex (paddedRect top) => (v x.axis).val) eq
  rw [rectLeafVertex_val, ite_eq_left rfl, rectInner_val] at h
  have fit := (u x.axis).isLt
  split at h <;> omega

private theorem rectLeafVertex_injective (top : Axis → ℕ) :
    Function.Injective (rectLeafVertex (top := top)) := by
  intro a b eq
  have normal := congrArg (fun v : RectVertex (paddedRect top) => (v a.axis).val) eq
  rw [rectLeafVertex_val, ite_eq_left rfl, rectLeafVertex_val] at normal
  have axis : a.axis = b.axis := by
    by_contra ne
    rw [ite_eq_right ne] at normal
    have fit := (b.inside a.axis).isLt
    split at normal <;> omega
  rw [ite_eq_left axis] at normal
  have side : a.lower = b.lower := by
    cases ha : a.lower <;> cases hb : b.lower <;> simp [ha,hb] at normal ⊢
  apply RectIncidentLeaf.ext axis side
  funext j
  apply Fin.ext
  by_cases hj : j = a.axis
  · rw [hj, a.onFace, axis, b.onFace, side]
  · have h := congrArg (fun v : RectVertex (paddedRect top) => (v j).val) eq
    rw [rectLeafVertex_val, rectLeafVertex_val, ite_eq_right hj,
      ite_eq_right (by rwa [← axis])] at h
    omega

def rectLeafBond {top : Axis → ℕ} (x : RectIncidentLeaf top) : RectBond (paddedRect top) :=
  ⟨(x.axis, if x.lower then rectLeafVertex x else (rectInner top).vertex x.inside), by
    change ((if x.lower then rectLeafVertex x else (rectInner top).vertex x.inside) x.axis).val < top x.axis + 2
    cases hl : x.lower
    · have h := (x.inside x.axis).isLt
      simpa only [hl, Bool.false_eq_true, ite_false, rectInner_val] using
        (show (x.inside x.axis).val+1 < top x.axis + 2 by omega)
    · simp [hl, rectLeafVertex_val]⟩

private theorem rectLeafBond_dst {top : Axis → ℕ} (x : RectIncidentLeaf top) :
    (rectGraph (paddedRect top)).dst (rectLeafBond x) =
      if x.lower then (rectInner top).vertex x.inside else rectLeafVertex x := by
  funext j
  apply Fin.ext
  rw [rectGraph_dst_val]
  change ((if x.lower then rectLeafVertex x else (rectInner top).vertex x.inside) j).val
      + (if j = x.axis then 1 else 0) = _
  have face := x.onFace
  by_cases hj : j = x.axis
  · subst j
    cases hl : x.lower <;> simp [hl,rectLeafVertex_val] at face ⊢ <;> omega
  · cases hl : x.lower <;> simp [hl,hj,rectLeafVertex_val]

def rectIncidentGraph (top : Axis → ℕ) : Graph (RectVertex top ⊕ RectIncidentLeaf top) (RectBond top ⊕ RectIncidentLeaf top) :=
  (rectGraph top).attachLeaves RectIncidentLeaf.inside RectIncidentLeaf.lower

def rectIncidentVertex (top : Axis → ℕ) : (RectVertex top ⊕ RectIncidentLeaf top) ↪ RectVertex (paddedRect top) where
  toFun := Sum.elim (rectInner top).vertex rectLeafVertex
  inj' := by
    intro a b eq
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl ((rectInner top).vertex.injective eq)
      | inr b => exact (rectLeaf_far b a eq.symm).elim
    | inr a =>
      cases b with
      | inl b => exact (rectLeaf_far a b eq).elim
      | inr b => exact congrArg Sum.inr (rectLeafVertex_injective top eq)

def rectIncidentBond (top : Axis → ℕ) : RectBond top ⊕ RectIncidentLeaf top → RectBond (paddedRect top) :=
  Sum.elim (rectInner top).edge rectLeafBond

private theorem rectIncidentBond_src (top : Axis → ℕ) (e : RectBond top ⊕ RectIncidentLeaf top) :
    (rectGraph (paddedRect top)).src (rectIncidentBond top e) = rectIncidentVertex top ((rectIncidentGraph top).src e) := by
  cases e with
  | inl e => exact (rectInner top).src_eq e
  | inr x => cases h : x.lower <;> simp [rectIncidentBond, rectLeafBond, rectGraph,
      rectIncidentGraph, Graph.attachLeaves, rectIncidentVertex, h]

private theorem rectIncidentBond_dst (top : Axis → ℕ) (e : RectBond top ⊕ RectIncidentLeaf top) :
    (rectGraph (paddedRect top)).dst (rectIncidentBond top e) = rectIncidentVertex top ((rectIncidentGraph top).dst e) := by
  cases e with
  | inl e => exact (rectInner top).dst_eq e
  | inr x => cases h : x.lower <;> simp [rectIncidentBond, rectLeafBond_dst,
      rectIncidentGraph, Graph.attachLeaves, rectIncidentVertex, h]

/-- Every incident bond is read as an actual unit edge in the padded rectangle. -/
def rectIncidentIntoNext (top : Axis → ℕ) : (rectIncidentGraph top).Embedding (rectGraph (paddedRect top)) where
  vertex := rectIncidentVertex top
  edge := ⟨rectIncidentBond top, by
    intro e f eq
    have src := (rectIncidentVertex top).injective ((rectIncidentBond_src top e).symm.trans
      ((congrArg (rectGraph (paddedRect top)).src eq).trans (rectIncidentBond_src top f)))
    have dst := (rectIncidentVertex top).injective ((rectIncidentBond_dst top e).symm.trans
      ((congrArg (rectGraph (paddedRect top)).dst eq).trans (rectIncidentBond_dst top f)))
    rcases e with (e | e) <;> rcases f with (f | f)
    · exact congrArg Sum.inl ((rectInner top).edge.injective eq)
    · cases h : f.lower <;>
        simp [rectIncidentGraph, Graph.attachLeaves, h] at src dst
    · cases h : e.lower <;>
        simp [rectIncidentGraph, Graph.attachLeaves, h] at src dst
    · cases he : e.lower <;> cases hf : f.lower <;>
        simp [rectIncidentGraph, Graph.attachLeaves, he, hf] at src dst
      · exact congrArg Sum.inr dst
      · exact congrArg Sum.inr src⟩
  src_eq := by exact rectIncidentBond_src top
  dst_eq := by exact rectIncidentBond_dst top

private theorem mem_rectInner_of_between {top : Axis → ℕ} (u : RectVertex (paddedRect top))
    (h : ∀ j, 1 ≤ (u j).val ∧ (u j).val ≤ top j+1) :
    u ∈ Set.range (rectInner top).vertex := by
  let v : RectVertex top := fun j => ⟨(u j).val-1, by have := (h j).2; omega⟩
  refine ⟨v, ?_⟩
  funext j
  apply Fin.ext
  rw [rectInner_val]
  change (u j).val-1+1 = (u j).val
  have := (h j).1
  omega

private theorem rectIncident_range_of_src {top : Axis → ℕ} (e : RectBond (paddedRect top)) (u : RectVertex top)
    (inner : (rectInner top).vertex u = (rectGraph (paddedRect top)).src e) :
    e ∈ Set.range (rectIncidentIntoNext top).edge := by
  let a := e.val.1
  have src : (rectInner top).vertex u = e.val.2 := inner
  by_cases atTopFace : (u a).val = top a
  · let leaf : RectIncidentLeaf top := ⟨a,false,u,atTopFace⟩
    refine ⟨.inr leaf, ?_⟩
    exact Subtype.ext (Prod.ext rfl src)
  · let b : RectBond top := ⟨(a,u), by
      have fit := (u a).isLt
      change (u a).val < top a
      omega⟩
    refine ⟨.inl b, ?_⟩
    exact Subtype.ext (Prod.ext rfl src)

private theorem rectIncident_range_of_dst {top : Axis → ℕ} (e : RectBond (paddedRect top)) (u : RectVertex top)
    (inner : (rectInner top).vertex u = (rectGraph (paddedRect top)).dst e) :
    e ∈ Set.range (rectIncidentIntoNext top).edge := by
  let a := e.val.1
  have step (j : Axis) : (e.val.2 j).val + (if j = a then 1 else 0) = (u j).val+1 := by
    rw [← rectInner_val, inner, rectGraph_dst_val]
  by_cases bottom : (u a).val = 0
  · let leaf : RectIncidentLeaf top := ⟨a,true,u,bottom⟩
    refine ⟨.inr leaf, Subtype.ext (Prod.ext rfl ?_)⟩
    change rectLeafVertex leaf = e.val.2
    funext j
    apply Fin.ext
    rw [rectLeafVertex_val]
    have h := step j
    by_cases hj : j = a
    · subst j
      have lowStep : (e.val.2 a).val+1 = (u a).val+1 := by simpa using step a
      have lowAnchor : (e.val.2 a).val = 0 := by omega
      simpa [leaf] using lowAnchor.symm
    · simp [leaf, hj] at h ⊢
      omega
  · obtain ⟨v, hv⟩ := mem_rectInner_of_between e.val.2 (fun j => by
      have h := step j
      have hu := (u j).isLt
      by_cases hj : j = a
      · subst j
        simp only [ite_true] at h
        omega
      · simp only [hj, ite_false, Nat.add_zero] at h
        omega)
    exact rectIncident_range_of_src e v hv

/-- The included edges are precisely the bonds with an endpoint in the
interior rectangle, with no bonds between distinct exterior neighbors. -/
theorem mem_rectIncident_range_iff {top : Axis → ℕ} (e : RectBond (paddedRect top)) :
    e ∈ Set.range (rectIncidentIntoNext top).edge ↔
      (rectGraph (paddedRect top)).src e ∈ Set.range (rectInner top).vertex ∨
      (rectGraph (paddedRect top)).dst e ∈ Set.range (rectInner top).vertex := by
  constructor
  · rintro ⟨b,rfl⟩
    cases b with
    | inl b => exact Or.inl ⟨(rectGraph top).src b, ((rectInner top).src_eq b).symm⟩
    | inr s =>
      have src := (rectIncidentIntoNext top).src_eq (.inr s)
      have dst := (rectIncidentIntoNext top).dst_eq (.inr s)
      cases h : s.lower
      · exact Or.inl ⟨s.inside, by
          simpa [rectIncidentIntoNext,rectIncidentGraph,Graph.attachLeaves,rectIncidentVertex,h] using src.symm⟩
      · exact Or.inr ⟨s.inside, by
          simpa [rectIncidentIntoNext,rectIncidentGraph,Graph.attachLeaves,rectIncidentVertex,h] using dst.symm⟩
  · rintro (⟨u,hu⟩ | ⟨u,hu⟩)
    · exact rectIncident_range_of_src e u hu
    · exact rectIncident_range_of_dst e u hu


end
end PaperA.Ising.FreeLatticeBox
-/
-- P1 END PaperA.FKRectIncident

-- P1 SOURCE PaperA.FKSlabCoarseCrossings block
/-
module

public import PaperA.FKSlabCoarseRectangles
public import PaperA.FKNetworkTail

/-! The four actual crossing tests per coarse vertex and their combined failure estimate. -/

@[expose] public section
namespace PaperA.FK.SlabEnlargement

noncomputable section
open scoped Classical Fin.NatCast
open PaperA.FiniteBadEvents

/-- Longitudinal and transverse coarse indices; the two flags select a corridor
(vs. a junction) and a vertical (vs. horizontal) crossing. -/
abbrev CoarseCrossingIndex (n : ℕ) := Bool × Bool × Fin n × Fin n

variable {L h r s R : ℕ}

def crossingGap (hr : 0 < r) (mesh : 6*r < L) (i : CoarseCrossingIndex (L/r)) : ℕ :=
  if i.1 then coarseFineGap L r hr mesh i.2.2.1 else 0

theorem crossingGap_lt (hr : 0 < r) (mesh : 6*r < L) (i : CoarseCrossingIndex (L/r)) :
    crossingGap hr mesh i < 2*r := by
  unfold crossingGap
  split
  · exact coarseFineGap_lt hr mesh _
  · omega

def crossingWidth (hh : 0 < h) (hr : 0 < r) (mesh : 6*r < L) (i : CoarseCrossingIndex (L/r)) :=
  coarseFineCount L r hh i.2.2.1 (crossingGap hr mesh i)

def crossingHeight (hh : 0 < h) (r : ℕ) (i : CoarseCrossingIndex (L/r)) :=
  coarseFineCount L r hh i.2.2.2 0

variable [NeZero L] [NeZero (L/h)]

def crossingRectangle (hh : 0 < h) (hr : 0 < r) (sizes : 100*h ≤ r) (mesh : 6*r < L)
    (i : CoarseCrossingIndex (L/r)) :
    RectangleSite (crossingWidth hh hr mesh i) (crossingHeight hh r i) ↪ SlabFineSite L h :=
  if i.2.1 then
    (Equiv.prodComm _ _).toEmbedding.trans
      (coarseFineRectangle hh sizes mesh i.2.2.2 i.2.2.1 (by omega : 0 < 2*r) (crossingGap_lt hr mesh i))
  else
    coarseFineRectangle hh sizes mesh i.2.2.1 i.2.2.2 (crossingGap_lt hr mesh i) (by omega : 0 < 2*r)

def coarseCrossingGood (fit : 2*s+1 ≤ L) (R : ℕ) (hh : 0 < h) (hr : 0 < r)
    (sizes : 100*h ≤ r) (mesh : 6*r < L) (i : CoarseCrossingIndex (L/r))
    (x : Finset (Edge L (2*s+3)) × Finset (Edge L (2*s+3))) : Prop :=
  hasGoodLeftRight (fun v => slabFineSiteGood fit R (crossingRectangle hh hr sizes mesh i v) x)

/-- Count all four crossing tests on the physical rectangles. The only geometric
premise is the deterministic gluing of successful crossings into the native network. -/
theorem badNetworkMass_le_of_coarseCrossings (fit : 2*s+1 ≤ L) (hh : 0 < h) (hr : 0 < r)
    (sizes : 100*h ≤ r) (mesh : 6*r < L) {p q σ : ℝ} (hp : 0 < p) (hq : q < 1)
    (hs : 0 < σ) (sprinkle : 2*σ ≤ q-p)
    (joint : ∀ A : Finset (SlabFineSite L h), eventMass (slabPairMass L (2*s+3) p σ)
      (allBad (fun u x => ¬ slabFineSiteGood fit R u x) A) ≤ (1/32 : ℝ)^A.card)
    (glue : ∀ ω γ, (∀ i, coarseCrossingGood fit R hh hr sizes mesh i (ω, γ)) →
      meshGoodNetwork L (2*s+3) r hr mesh (ω ∪ γ)) :
    badNetworkMass q L (2*s+3) r hr mesh ≤
      20 * (L : ℝ)^2 * Real.exp (-(Real.log 4/(50*h))*r) := by
  classical
  let e : Fin (4*(L/r)^2) ≃ CoarseCrossingIndex (L/r) := Fintype.equivOfCardEq (by
    simp [CoarseCrossingIndex, pow_two]; ring)
  apply badNetworkMass_le_of_rectangles L (2*s+3) r h hr mesh hh hp hq hs sprinkle
  refine ⟨fun j x => ¬ coarseCrossingGood fit R hh hr sizes mesh (e j) x,
    fun j => crossingWidth hh hr mesh (e j), fun j => crossingHeight hh r (e j), ?_, ?_, ?_, ?_⟩
  · intro j
    apply (le_div_iff₀ (by exact_mod_cast hh : (0:ℝ) < h)).mpr
    exact_mod_cast (coarseFineCount_bounds hh sizes mesh (e j).2.2.1 (crossingGap_lt hr mesh (e j))).2.2.2
  · intro j
    apply (div_le_iff₀ (by positivity : 0 < 50*(h:ℝ))).mpr
    have low := (coarseFineCount_bounds hh sizes mesh (e j).2.2.2 (by omega : 0 < 2*r)).2.2.1
    change (r : ℝ) ≤ (coarseFineCount L r hh (e j).2.2.2 0 : ℝ) * (50*h)
    rw [mul_left_comm]
    exact_mod_cast low
  · intro j
    exact slabFine_rectangle_failure_le fit (crossingRectangle hh hr sizes mesh (e j))
      (coarseFineCount_bounds hh sizes mesh _ (crossingGap_lt hr mesh (e j))).1
      (coarseFineCount_bounds hh sizes mesh _ (by omega : 0 < 2*r)).1
      ⟨hp.le, by linarith⟩ ⟨hs.le, by linarith⟩ joint
  · intro ω γ bad
    by_contra! allGood
    exact bad (glue ω γ (fun i => by simpa using allGood (e.symm i)))

end
end PaperA.FK.SlabEnlargement
-/
-- P1 END PaperA.FKSlabCoarseCrossings

-- P1 SOURCE PaperA.FKSlabCoarseGlue block
/-
module

public import PaperA.FKSlabCoarseCrossings
public import PaperA.FKSlabCoarseEndpoints
public import PaperA.FKSlabCoarseMarkContainment

/-! Successful crossings of the actual coarse rectangles give a slab network. -/

@[expose] public section
namespace PaperA.FK.SlabEnlargement

noncomputable section
open scoped Classical Fin.NatCast
open PaperA.FiniteBadEvents
open PaperA.SlabNetworkFilms PaperA.SlabNetworkFilms.ScanMesh
open PaperA.Ising.FreeLatticeBox PaperA.FK.LocalArmDensity

variable {L h r s R : ℕ} [NeZero L] [NeZero (L/h)]

private theorem rectangleNearest_swap {W H : ℕ} {a b : RectangleSite W H}
    (near : rectangleNearest a b) :
    rectangleNearest (a.2,a.1) (b.2,b.1) :=
  near.elim Or.inr Or.inl

private theorem coarseFineRectangle_nearest (hh : 0 < h) (sizes : 100*h ≤ r)
    (mesh : 6*r < L) (u v : Fin (L/r)) {gx gy : ℕ} (hx : gx < 2*r) (hy : gy < 2*r)
    {a b : RectangleSite (coarseFineCount L r hh u gx) (coarseFineCount L r hh v gy)}
    (near : rectangleNearest a b) :
    slabFineNearest (coarseFineRectangle hh sizes mesh u v hx hy a)
      (coarseFineRectangle hh sizes mesh u v hx hy b) :=
  slabFineRectangle_nearest _ _ _ near

private theorem crossingRectangle_nearest (hh : 0 < h) (hr : 0 < r)
    (sizes : 100*h ≤ r) (mesh : 6*r < L) (i : CoarseCrossingIndex (L/r))
    {a b : RectangleSite (crossingWidth hh hr mesh i) (crossingHeight hh r i)}
    (near : rectangleNearest a b) :
    slabFineNearest (crossingRectangle hh hr sizes mesh i a)
      (crossingRectangle hh hr sizes mesh i b) := by
  have zeroGap : 0 < 2*r := by omega
  rcases i with ⟨corridor, vertical, u, v⟩
  cases vertical
  · exact coarseFineRectangle_nearest hh sizes mesh u v (crossingGap_lt hr mesh _) zeroGap near
  · exact coarseFineRectangle_nearest hh sizes mesh v u zeroGap (crossingGap_lt hr mesh _)
      (rectangleNearest_swap near)

omit [NeZero L] in
private theorem castLE_eq_natCast {w : ℕ} (fit : w ≤ L/h) (j : Fin w) :
    Fin.castLE fit j = (j.val : Fin (L/h)) :=
  Fin.ext (Fin.val_cast_of_lt (j.isLt.trans_le fit)).symm

private theorem coarseFineRectangle_eq (hh : 0 < h) (sizes : 100*h ≤ r)
    (mesh : 6*r < L) (u v : Fin (L/r)) {gx gy : ℕ} (hx : gx < 2*r) (hy : gy < 2*r)
    (z : RectangleSite (coarseFineCount L r hh u gx) (coarseFineCount L r hh v gy)) :
    coarseFineRectangle hh sizes mesh u v hx hy z =
      (((fineFirst L hh (coarseFineLeft L r u) + z.1.val : ℕ) : Fin (L/h)),
       ((fineFirst L hh (coarseFineLeft L r v) + z.2.val : ℕ) : Fin (L/h))) := by
  change (_, _) = (_, _)
  simp only [Nat.cast_add, castLE_eq_natCast]

private theorem crossingRectangle_column_agree (hh : 0 < h) (hr : 0 < r)
    (sizes : 100*h ≤ r) (mesh : 6*r < L) (c t : Bool) (u v endpoint : Fin (L/r))
    (lo : ℕ) (fits : lo + coarseFineCount L r hh endpoint 0 ≤
      crossingWidth hh hr mesh (c,t,u,v))
    (same : ∀ j : Fin (coarseFineCount L r hh endpoint 0),
      ((fineFirst L hh (coarseFineLeft L r u) + lo + j.val : ℕ) : Fin (L/h)) =
      ((fineFirst L hh (coarseFineLeft L r endpoint) + j.val : ℕ) : Fin (L/h)))
    (z : RectangleSite (coarseFineCount L r hh endpoint 0) (coarseFineCount L r hh v 0)) :
    crossingRectangle hh hr sizes mesh (c,t,u,v) (rectangleColumnEmbedding lo fits z) =
      crossingRectangle hh hr sizes mesh (false,!t,v,endpoint) (z.2,z.1) := by
  have zeroGap : 0 < 2*r := by omega
  have gap := crossingGap_lt hr mesh (c,t,u,v)
  cases t
  · have fits' : lo + coarseFineCount L r hh endpoint 0 ≤
        coarseFineCount L r hh u (crossingGap hr mesh (c,false,u,v)) := fits
    change coarseFineRectangle hh sizes mesh u v gap zeroGap (rectangleColumnEmbedding lo fits' z) =
      coarseFineRectangle hh sizes mesh endpoint v zeroGap zeroGap z
    rw [coarseFineRectangle_eq, coarseFineRectangle_eq]
    exact Prod.ext (by
      change ((fineFirst L hh (coarseFineLeft L r u) + (lo + z.1.val) : ℕ) : Fin (L/h)) = _
      rw [← Nat.add_assoc]
      exact same z.1) rfl
  · change coarseFineRectangle hh sizes mesh v u zeroGap gap
      ((rectangleColumnEmbedding lo fits z).2,(rectangleColumnEmbedding lo fits z).1) =
      coarseFineRectangle hh sizes mesh v endpoint zeroGap zeroGap (z.2,z.1)
    rw [coarseFineRectangle_eq, coarseFineRectangle_eq]
    exact Prod.ext rfl (by
      change ((fineFirst L hh (coarseFineLeft L r u) + (lo + z.1.val) : ℕ) : Fin (L/h)) = _
      rw [← Nat.add_assoc]
      exact same z.1)

omit [NeZero L] [NeZero (L/h)] in
private theorem coarseFineCount_start_le (hh : 0 < h) (hL : h ≤ L) (u : Fin (L/r)) (gap : ℕ) :
    coarseFineCount L r hh u 0 ≤ coarseFineCount L r hh u gap := by
  unfold coarseFineCount fineCount
  apply Nat.sub_le_sub_right
  apply (fineFirst_le_iff hh hL ..).mpr
  exact (by simp [coarseFineRight] : coarseFineRight L r u 0 + 1 ≤ coarseFineRight L r u gap + 1)
    |>.trans (fineFirst_bracket hh hL _).1

omit [NeZero (L/h)] in
private theorem crossingMarks_overlap (fit : 2*s+1 ≤ L) (x : SlabSamplingPair L s)
    {W H w : ℕ} (lo : ℕ) (hw : 0 < w) (fits : lo+w ≤ W)
    (a : RectangleSite W H ↪ SlabFineSite L h) (b : RectangleSite H w ↪ SlabFineSite L h)
    {goodA : RectangleSite W H → Prop} {goodB : RectangleSite H w → Prop}
    (A : LeftRightWalk goodA) (B : LeftRightWalk goodB)
    (agree : ∀ z : RectangleSite w H, a (rectangleColumnEmbedding lo fits z) = b (z.2,z.1)) :
    (slabFineMarksUnion fit R (A.sites.map a) x ∩ slabFineMarksUnion fit R (B.sites.map b) x).Nonempty := by
  let swap : RectangleSite H w → RectangleSite w H := fun z => (z.2,z.1)
  have walk := B.walk.map swap (fun _ _ _ _ step => rectangleNearest_swap step)
  obtain ⟨z, hz, hzA⟩ := corridor_crossing_meets_vertical_junction lo hw fits
    A.walk walk A.from_left A.to_right B.from_left B.to_right
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨p, hp⟩ := slabFineMark_nonempty fit R (b y) x
  refine ⟨p, ⟨_, Finset.mem_map_of_mem a hzA, ?_⟩, ⟨_, Finset.mem_map_of_mem b hy, hp⟩⟩
  rw [agree]
  exact hp

set_option maxHeartbeats 1600000 in
/-- The two walks in a junction and all incident tubes share one connected
junction, allowing one choice of physical endpoint per coarse vertex. -/
theorem meshGoodNetwork_of_coarseCrossings (fit : 2*s+1 < L) (hh : 0 < h) (hr : 0 < r)
    (sizes : 100*h ≤ r) (mesh : 6*r < L) (margin : (r/10)/2+R ≤ r/10)
    (hR : R ≤ s) (hstep : 32*h ≤ R) (x : SlabSamplingPair L s)
    (success : ∀ i, coarseCrossingGood fit.le R hh hr sizes mesh i x) :
    meshGoodNetwork L (2*s+3) r hr mesh (x.1 ∪ x.2) := by
  have : NeZero (L/r) := ⟨(Nat.div_pos (by omega) hr).ne'⟩
  let walk (i : CoarseCrossingIndex (L/r)) :=
    Classical.choice (LeftRightWalk.of_crossing (success i))
  let marks (i : CoarseCrossingIndex (L/r)) :=
    slabFineMarksUnion fit.le R ((walk i).sites.map (crossingRectangle hh hr sizes mesh i)) x
  have connected (i : CoarseCrossingIndex (L/r)) : ConnectedIn (x.1 ∪ x.2) (marks i) := by
    let e := crossingRectangle hh hr sizes mesh i
    have lifted : SiteWalkTo slabFineNearest (e (walk i).start) (e (walk i).finish)
        (walk i).length ((walk i).sites.map e) := by
      rw [Finset.map_eq_image]
      exact (walk i).walk.map e (fun _ _ _ _ near => crossingRectangle_nearest hh hr sizes mesh i near)
    have allGood : ∀ u ∈ (walk i).sites.map e, slabFineSiteGood fit.le R u x := by
      intro u hu
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hu
      exact (walk i).all_good z hz
    have conn := slabFineMarksUnion_connected_of_walk fit hh hR hstep x lifted allGood
    exact conn
  have nonempty (i : CoarseCrossingIndex (L/r)) : (marks i).Nonempty := by
    let e := crossingRectangle hh hr sizes mesh i
    obtain ⟨p,hp⟩ := slabFineMark_nonempty fit.le R (e (walk i).start) x
    exact ⟨p, _, Finset.mem_map_of_mem e (walk i).walk.start_mem, hp⟩
  have overlap (c t : Bool) (u v endpoint : Fin (L/r)) (lo : ℕ)
      (fits : lo+coarseFineCount L r hh endpoint 0 ≤ crossingWidth hh hr mesh (c,t,u,v))
      (same : ∀ j : Fin (coarseFineCount L r hh endpoint 0),
        ((fineFirst L hh (coarseFineLeft L r u) + lo + j.val : ℕ) : Fin (L/h)) =
        ((fineFirst L hh (coarseFineLeft L r endpoint) + j.val : ℕ) : Fin (L/h))) :
      (marks (c,t,u,v) ∩ marks (false,!t,v,endpoint)).Nonempty :=
    crossingMarks_overlap fit.le x lo
      (coarseFineCount_bounds hh sizes mesh endpoint (by omega : 0 < 2*r)).1 fits
      _ _ (walk (c,t,u,v)) (walk (false,!t,v,endpoint))
      (crossingRectangle_column_agree hh hr sizes mesh c t u v endpoint lo fits same)
  have startOverlap (t : Bool) (u v : Fin (L/r)) :
      (marks (true,t,u,v) ∩ marks (false,!t,v,u)).Nonempty := by
    apply overlap true t u v u 0
    · rw [Nat.zero_add]
      exact coarseFineCount_start_le hh (by omega) u (coarseFineGap L r hr mesh u)
    · intro j
      rw [Nat.add_zero]
  have endOverlap (t : Bool) (u v : Fin (L/r)) :
      (marks (true,t,u,v) ∩ marks (false,!t,v,u+1)).Nonempty := by
    obtain ⟨width, same⟩ := coarse_endpoint_columns hh hr (by omega) mesh u
    exact overlap true t u v (u+1) _ width.le same
  let J (v : CoarseVertex (L/r)) := marks (false,false,v.1,v.2) ∪ marks (false,true,v.2,v.1)
  let C (e : CoarseEdge (L/r)) :=
    e.elim (fun v => marks (true,false,v.1,v.2)) (fun v => marks (true,true,v.2,v.1))
  change goodNetwork (ScanMesh.atSpacing L r hr mesh) (x.1 ∪ x.2)
  refine goodNetwork_of_connected_junctions _ _ J C ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro v
    obtain ⟨p,hp⟩ := nonempty (false,false,v.1,v.2)
    exact ⟨p, Or.inl hp⟩
  · intro v
    apply connectedIn_union_of_overlap (connected _) (connected _)
    exact overlap false false v.1 v.2 v.1 0
      (by rw [Nat.zero_add]; exact le_rfl)
      (fun _ => by rw [Nat.add_zero])
  · intro v p hp
    rcases hp with (⟨u,hu,hp⟩ | ⟨u,hu,hp⟩)
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hu
      exact coarseJunctionMark_inZone fit.le hh hr sizes mesh margin v.1 v.2 z x
        ((walk _).all_good z hz) hp
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hu
      exact coarseJunctionMark_inZone fit.le hh hr sizes mesh margin v.1 v.2 (z.2,z.1) x
        ((walk _).all_good z hz) hp
  · rintro (v | v)
    · exact connected (true,false,v.1,v.2)
    · exact connected (true,true,v.2,v.1)
  · rintro (v | v) p ⟨u,hu,hp⟩
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hu
      exact coarseHorizontalMark_inTube fit.le hh hr sizes mesh margin v.1 v.2 z x
        ((walk _).all_good z hz) hp
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hu
      exact coarseVerticalMark_inTube fit.le hh hr sizes mesh margin v.1 v.2 (z.2,z.1) x
        ((walk _).all_good z hz) hp
  · rintro (v | v)
    · obtain ⟨p,hC,hJ⟩ := startOverlap false v.1 v.2
      exact ⟨p,Or.inr hJ,hC⟩
    · obtain ⟨p,hC,hJ⟩ := startOverlap true v.2 v.1
      exact ⟨p,Or.inl hJ,hC⟩
  · rintro (v | v)
    · obtain ⟨p,hC,hJ⟩ := endOverlap false v.1 v.2
      exact ⟨p,Or.inr hJ,hC⟩
    · obtain ⟨p,hC,hJ⟩ := endOverlap true v.2 v.1
      exact ⟨p,Or.inl hJ,hC⟩

omit [NeZero L] [NeZero (L/h)] in
/-- The finite-slab network estimate of Appendix I follows from the uniform
free-box arm lower bound at a strictly smaller FK parameter. -/
theorem exists_admissibleTriple_of_uniform_free_arm {a p q : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1)
    (hp : 0 < p) (hpq : p < q) (hq : q < 1)
    (free : ∀ t₀ : ℕ, ∃ t ≥ t₀, ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ a*(t : ℝ) →
      1 - Real.exp (-(a*(m : ℝ)^3)) ≤ graphEvent (boxGraph t) (fun _ => p)
        (FreeArm t m ⌊a * (t : ℝ)⌋₊)) :
    ∃ k c r₀, AdmissibleTriple q k c r₀ := by
  let σ : ℝ := (q-p)/2
  have hσ : 0 < σ := by dsimp [σ]; linarith
  have hσ₁ : σ ≤ 1 := by dsimp [σ]; linarith
  have sprinkle : 2*σ ≤ q-p := by dsimp [σ]; linarith
  obtain ⟨s, _, hh, hR, _, _, joint⟩ :=
    exists_slabFine_jointBad_scale_of_uniform_free_arm ha ha₁ ⟨hp,hpq.trans hq⟩ hσ hσ₁ free
  let R := ⌊(a/8)*(s : ℝ)⌋₊
  let h := R/32
  let r₀ := 1000*(s+2+h*(⌈512/(a/8)⌉₊+20))
  have hh' : 0 < h := hh
  have Rle : R ≤ s := hR
  refine ⟨2*s+3, Real.log 4/(50*(h:ℝ)), r₀, by omega, ?_, ?_, ?_⟩
  · exact div_pos (Real.log_pos (by norm_num)) (by positivity)
  · dsimp [r₀]; omega
  · intro L r hr mesh large
    have base : 1000*(s+2) ≤ r := by dsimp [r₀] at large; omega
    have hstep : 32*h ≤ R := Nat.mul_div_le R 32
    have fit : 2*s+1 < L := by omega
    have sizes : 100*h ≤ r := by omega
    have margin : (r/10)/2+R ≤ r/10 := by omega
    have : NeZero L := ⟨(show 0 < L by omega).ne'⟩
    have : NeZero (L/h) := ⟨(Nat.div_pos (by omega) hh').ne'⟩
    exact badNetworkMass_le_of_coarseCrossings fit.le hh' hr sizes mesh hp hq hσ sprinkle
      (joint r L large mesh) (fun ω γ success =>
        meshGoodNetwork_of_coarseCrossings fit hh' hr sizes mesh margin Rle hstep (ω,γ) success)

end
end PaperA.FK.SlabEnlargement
-/
-- P1 END PaperA.FKSlabCoarseGlue

-- P1 SOURCE PaperA.FKSlabFineMarkWalks block
/-
module

public import PaperA.FKSlabFineMarks
public import PaperA.SlabRectangleMarks

/-! Lift fine walks to connected unions of actual slab marks. -/

@[expose] public section
namespace PaperA.FK.SlabEnlargement

noncomputable section
open scoped Classical
open PaperA.FiniteBadEvents

variable {L h s R : ℕ} [NeZero L]

theorem connectedIn_union_of_overlap {k : ℕ} {ω : Finset (Edge L k)}
    {A B : Set (Vertex L k)} (a : ConnectedIn ω A) (b : ConnectedIn ω B)
    (overlap : (A ∩ B).Nonempty) : ConnectedIn ω (A ∪ B) := by
  obtain ⟨z,hzA,hzB⟩ := overlap
  let rel (u v : Vertex L k) := u ∈ A ∪ B ∧ v ∈ A ∪ B ∧ openBondStep ω u v
  have left {u v : Vertex L k} (hu : u ∈ A) (hv : v ∈ A) : Relation.ReflTransGen rel u v :=
    Relation.ReflTransGen.mono (fun _ _ h => ⟨Or.inl h.1,Or.inl h.2.1,h.2.2⟩) _ _ (a u hu v hv)
  have right {u v : Vertex L k} (hu : u ∈ B) (hv : v ∈ B) : Relation.ReflTransGen rel u v :=
    Relation.ReflTransGen.mono (fun _ _ h => ⟨Or.inr h.1,Or.inr h.2.1,h.2.2⟩) _ _ (b u hu v hv)
  intro u hu v hv
  have hz₁ := hu.elim (fun h => left h hzA) (fun h => right h hzB)
  have hz₂ := hv.elim (fun h => left hzA h) (fun h => right hzB h)
  exact hz₁.trans hz₂

def slabFineMarksUnion (fit : 2*s+1 ≤ L) (R : ℕ) (A : Finset (SlabFineSite L h))
    (x : SlabSamplingPair L s) : Set (Vertex L (2*s+3)) :=
  {p | ∃ u ∈ A, p ∈ slabFineMark fit R u x}

private theorem slabFineMarksUnion_insert (fit : 2*s+1 ≤ L) (R : ℕ) (u : SlabFineSite L h)
    (A : Finset (SlabFineSite L h)) (x : SlabSamplingPair L s) :
    letI : DecidableEq (SlabFineSite L h) := Classical.decEq _
    slabFineMarksUnion fit R (insert u A) x = slabFineMark fit R u x ∪ slabFineMarksUnion fit R A x := by
  letI : DecidableEq (SlabFineSite L h) := Classical.decEq _
  ext p
  constructor
  · rintro ⟨v,hv,hp⟩
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact Or.inl hp
    · exact Or.inr ⟨v,hv,hp⟩
  · rintro (hp | ⟨v,hv,hp⟩)
    · exact ⟨u,Finset.mem_insert_self _ _,hp⟩
    · exact ⟨v,Finset.mem_insert_of_mem hv,hp⟩

set_option maxHeartbeats 1300000 in
/-- All marks of a fine good walk form a connected union using the same
global base and sprinkling sample. -/
theorem slabFineMarksUnion_connected_of_walk [NeZero (L/h)] (fit : 2*s+1 < L)
    (hh : 0 < h) (hR : R ≤ s) (hstep : 32*h ≤ R) (x : SlabSamplingPair L s)
    {u v : SlabFineSite L h} {n : ℕ} {A : Finset (SlabFineSite L h)}
    (walk : SiteWalkTo slabFineNearest u v n A) (good : ∀ i ∈ A, slabFineSiteGood fit.le R i x) :
    letI : DecidableEq (Edge L (2*s+3)) := Classical.decEq _
    ConnectedIn (x.1∪x.2) (slabFineMarksUnion fit.le R A x) := by
  letI : DecidableEq (Edge L (2*s+3)) := Classical.decEq _
  letI : DecidableEq (SlabFineSite L h) := Classical.decEq _
  induction walk with
  | nil u =>
    have eq : slabFineMarksUnion fit.le R {u} x = slabFineMark fit.le R u x := by
      ext z
      simp [slabFineMarksUnion]
    rw [eq]
    exact slabLocalMark_connected fit.le (slabFineCenter u) R x
  | @cons u v w n A link rest ih =>
    rw [slabFineMarksUnion_insert]
    have hv : v ∈ A := rest.start_mem
    have gu := good u (Finset.mem_insert_self _ _)
    have gv := good v (Finset.mem_insert_of_mem hv)
    obtain ⟨z,hzu,hzv⟩ := slabFineMarks_intersect_of_nearest fit hh hR hstep link x gu gv
    exact connectedIn_union_of_overlap (slabLocalMark_connected fit.le (slabFineCenter u) R x)
      (ih fun i hi => good i (Finset.mem_insert_of_mem hi)) ⟨z,hzu,⟨v,hv,hzv⟩⟩

private theorem castLE_add_one_of_adjacent {m n : ℕ} [NeZero n] (fit : m ≤ n) {i j : Fin m}
    (next : i.val+1 = j.val) : Fin.castLE fit i+1 = Fin.castLE fit j := by
  apply Fin.ext
  have room : (Fin.castLE fit i).val+1 < n := by
    change i.val+1 < n
    rw [next]
    exact j.isLt.trans_le fit
  rw [Fin.val_add_one_of_lt' room]
  exact next

/-- Every nearest-neighbor step of a lifted rectangle is a nearest-neighbor
step of the cyclic fine grid. -/
theorem slabFineRectangle_nearest [NeZero (L/h)] {W H : ℕ} (start : SlabFineSite L h)
    (width : W ≤ L/h) (height : H ≤ L/h) {u v : RectangleSite W H}
    (near : rectangleNearest u v) :
    slabFineNearest (slabFineRectangle start width height u) (slabFineRectangle start width height v) := by
  have next {m : ℕ} (fit : m ≤ L/h) (o : Fin (L/h)) {a b : Fin m} (step : a.val+1 = b.val) :
      (o+Fin.castLE fit a)+1 = o+Fin.castLE fit b := by
    rw [add_assoc, castLE_add_one_of_adjacent fit step]
  rcases near with ⟨eq,steps⟩ | ⟨eq,steps⟩
  · exact Or.inl ⟨congrArg (fun z => start.1+Fin.castLE width z) (Fin.ext eq),
      steps.imp (next height start.2) (next height start.2)⟩
  · exact Or.inr ⟨congrArg (fun z => start.2+Fin.castLE height z) (Fin.ext eq),
      steps.imp (next width start.1) (next width start.1)⟩

private theorem mapFineWalk {I V : Type*} {rel : I → I → Prop} {rel' : V → V → Prop}
    (e : I ↪ V) (mapStep : ∀ a b, rel a b → rel' (e a) (e b)) {u v : I} {n : ℕ} {A : Finset I}
    (walk : SiteWalkTo rel u v n A) : SiteWalkTo rel' (e u) (e v) n (A.map e) := by
  rw [Finset.map_eq_image]
  exact walk.map e (fun a _ b _ step => mapStep a b step)

theorem slabFineMarksUnion_connected_of_rectangle_walk [NeZero (L/h)] (fit : 2*s+1 < L)
    (hh : 0 < h) (hR : R ≤ s) (hstep : 32*h ≤ R) (x : SlabSamplingPair L s)
    {W H : ℕ} (start : SlabFineSite L h) (width : W ≤ L/h) (height : H ≤ L/h)
    {u v : RectangleSite W H} {n : ℕ} {A : Finset (RectangleSite W H)}
    (walk : SiteWalkTo rectangleNearest u v n A)
    (good : ∀ w ∈ A, slabFineSiteGood fit.le R (slabFineRectangle start width height w) x) :
    letI : DecidableEq (Edge L (2*s+3)) := Classical.decEq _
    ConnectedIn (x.1∪x.2) (slabFineMarksUnion fit.le R (A.map (slabFineRectangle start width height)) x) := by
  letI : DecidableEq (Edge L (2*s+3)) := Classical.decEq _
  let rect := slabFineRectangle start width height
  have physicalWalk := mapFineWalk rect (fun _ _ h => slabFineRectangle_nearest start width height h) walk
  have physicalGood : ∀ v ∈ A.map rect, slabFineSiteGood fit.le R v x := by
    intro v hv
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hv
    exact good q hq
  exact slabFineMarksUnion_connected_of_walk fit hh hR hstep x physicalWalk physicalGood

set_option maxHeartbeats 1300000 in
/-- A rectangular good crossing gives a connected slab subgraph that
contains the full marks of all sites on its chosen walk. -/
theorem slabFine_connected_marks_of_crossing [NeZero (L/h)] (fit : 2*s+1 < L)
    (hh : 0 < h) (hR : R ≤ s) (hstep : 32*h ≤ R) (x : SlabSamplingPair L s)
    {W H : ℕ} (start : SlabFineSite L h) (width : W ≤ L/h) (height : H ≤ L/h)
    (crossing : hasGoodLeftRight (fun v => slabFineSiteGood fit.le R (slabFineRectangle start width height v) x)) :
    letI : DecidableEq (Edge L (2*s+3)) := Classical.decEq _
    let rect := slabFineRectangle start width height
    ∃ walk : LeftRightWalk (fun v => slabFineSiteGood fit.le R (rect v) x),
      let U := slabFineMarksUnion fit.le R (walk.sites.map rect) x
      U.Nonempty ∧ ConnectedIn (x.1∪x.2) U := by
  letI : DecidableEq (Edge L (2*s+3)) := Classical.decEq _
  let rect := slabFineRectangle start width height
  obtain ⟨walk⟩ := LeftRightWalk.of_crossing crossing
  obtain ⟨z,hz⟩ := slabFineMark_nonempty fit.le R (rect walk.start) x
  exact ⟨walk, ⟨z,rect walk.start,Finset.mem_map_of_mem rect walk.walk.start_mem,hz⟩,
    slabFineMarksUnion_connected_of_rectangle_walk fit hh hR hstep x start width height walk.walk walk.all_good⟩

/-- Perpendicular good crossings give one connected junction by sharing
the same microscopic mark at their common fine site. -/
theorem slabFine_junction_connected [NeZero (L/h)] (fit : 2*s+1 < L)
    (hh : 0 < h) (hR : R ≤ s) (hstep : 32*h ≤ R) (x : SlabSamplingPair L s)
    {W H : ℕ} (start : SlabFineSite L h) (width : W ≤ L/h) (height : H ≤ L/h)
    {p q u v : RectangleSite W H} {n m : ℕ} {A B : Finset (RectangleSite W H)}
    (horizontal : SiteWalkTo rectangleNearest p q n A) (vertical : SiteWalkTo rectangleNearest u v m B)
    (left : p.1.val = 0) (right : q.1.val+1 = W) (bottom : u.2.val = 0) (top : v.2.val+1 = H)
    (good : ∀ i ∈ A ∪ B, slabFineSiteGood fit.le R (slabFineRectangle start width height i) x) :
    letI : DecidableEq (Edge L (2*s+3)) := Classical.decEq _
    let rect := slabFineRectangle start width height
    let U := slabFineMarksUnion fit.le R (A.map rect) x ∪ slabFineMarksUnion fit.le R (B.map rect) x
    U.Nonempty ∧ ConnectedIn (x.1∪x.2) U := by
  letI : DecidableEq (Edge L (2*s+3)) := Classical.decEq _
  let rect := slabFineRectangle start width height
  obtain ⟨i,hiA,hiB⟩ := perpendicular_crossings_meet horizontal vertical left right bottom top
  obtain ⟨z,hz⟩ := slabFineMark_nonempty fit.le R (rect i) x
  have a : z ∈ slabFineMarksUnion fit.le R (A.map rect) x := ⟨rect i,Finset.mem_map_of_mem rect hiA,hz⟩
  have b : z ∈ slabFineMarksUnion fit.le R (B.map rect) x := ⟨rect i,Finset.mem_map_of_mem rect hiB,hz⟩
  exact ⟨⟨z,Or.inl a⟩, connectedIn_union_of_overlap
    (slabFineMarksUnion_connected_of_rectangle_walk fit hh hR hstep x start width height horizontal
      (fun i hi => good i (Finset.mem_union_left _ hi)))
    (slabFineMarksUnion_connected_of_rectangle_walk fit hh hR hstep x start width height vertical
      (fun i hi => good i (Finset.mem_union_right _ hi))) ⟨z,a,b⟩⟩

/-- The horizontal corridor meets the vertical mark union in a full-height
column interval. Either endpoint junction is an instance of this interval. -/
theorem slabFine_corridor_meets_junction [NeZero (L/h)] (fit : 2*s+1 ≤ L)
    (R : ℕ) (x : SlabSamplingPair L s) {W H w : ℕ}
    (start : SlabFineSite L h) (width : W ≤ L/h) (height : H ≤ L/h)
    (lo : ℕ) (hw : 0 < w) (inside : lo+w ≤ W)
    {p q : RectangleSite W H} {u v : RectangleSite w H} {n m : ℕ}
    {A : Finset (RectangleSite W H)} {B : Finset (RectangleSite w H)}
    (horizontal : SiteWalkTo rectangleNearest p q n A) (vertical : SiteWalkTo rectangleNearest u v m B)
    (left : p.1.val = 0) (right : q.1.val+1 = W) (bottom : u.2.val = 0) (top : v.2.val+1 = H) :
    let rect := slabFineRectangle start width height
    let junction := (rectangleColumnEmbedding lo inside).trans rect
    (slabFineMarksUnion fit R (A.map rect) x ∩ slabFineMarksUnion fit R (B.map junction) x).Nonempty := by
  let rect := slabFineRectangle start width height
  let junction := (rectangleColumnEmbedding lo inside).trans rect
  obtain ⟨i,hiB,hiA⟩ :=
    corridor_crossing_meets_vertical_junction lo hw inside horizontal vertical left right bottom top
  obtain ⟨z,hz⟩ := slabFineMark_nonempty fit R (junction i) x
  exact ⟨z,⟨junction i,Finset.mem_map_of_mem rect hiA,hz⟩,
    ⟨junction i,Finset.mem_map_of_mem junction hiB,hz⟩⟩

end
end PaperA.FK.SlabEnlargement
-/
-- P1 END PaperA.FKSlabFineMarkWalks

-- P1 SOURCE PaperA.IsingLayeredWettingFields block
/-
module

public import PaperA.IsingLayeredWetting
public import PaperA.IsingStaticFieldOrder
public import PaperA.IsingStaticBoundaryMarginals

/-! The two fixed boundary spins of a layered box can be represented as
ordinary one-site fields on its dynamic spins. -/

@[expose] public section
namespace PaperA.Ising

noncomputable section
open scoped BigOperators Classical
open PaperA.FK PaperA.Ising.StaticWinding

variable {X E B : Type*} [Fintype X] [Fintype E] [Fintype B]

abbrev LayeredInteriorVertex (X : Type*) (m : ℕ) := Fin (m+1) × X

abbrev LayeredInteriorBond (X E : Type*) (m : ℕ) := (Fin (m+1) × E) ⊕ (Fin m × X)

def layeredInteriorGraph (G : Graph X E) (m : ℕ) :
    Graph (LayeredInteriorVertex X m) (LayeredInteriorBond X E m) where
  src
    | .inl (i,e) => (i,G.src e)
    | .inr (i,x) => (i.castSucc,x)
  dst
    | .inl (i,e) => (i,G.dst e)
    | .inr (i,x) => (i.succ,x)

/-- The upper/lateral field is scaled by the specified outer spin. The
bottom field is always `β*h`, independently of the outer spin. -/
def layeredSiteField (attach : B → X) (m : ℕ) (β h outer : ℝ)
    (v : LayeredInteriorVertex X m) : ℝ :=
  (∑ e : Fin (m+1) × B, if (e.1,attach e.2) = v then β*outer else 0) +
  (∑ x : X, if ((0 : Fin (m+1)),x) = v then β*h else 0) +
  (∑ x : X, if (Fin.last m,x) = v then β*outer else 0)

private def layeredWithRoots (m : ℕ) (b : Bit) (s : Bits (LayeredInteriorVertex X m)) :
    Bits (LayeredVertex X m) :=
  Sum.elim (fun a => if a then b else 0) s

private theorem fieldSpinScore_incidence {V F : Type*} [Fintype V] [Fintype F] [DecidableEq V]
    (dst : F → V) (w : F → ℝ) (s : Bits V) :
    fieldSpinScore (fun v => ∑ e, if dst e = v then w e else 0) s =
      ∑ e, w e * spinSign (s (dst e)) := by
  unfold fieldSpinScore
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

private theorem layered_siteField_weight (G : Graph X E) (attach : B → X) (m : ℕ)
    (β h : ℝ) (b : Bit) (s : Bits (LayeredInteriorVertex X m)) :
    isingWeight (layeredGraph G attach m) (isingAffineCouplings (layeredBase m β) (layeredField m β) h)
        (layeredWithRoots m b s) =
      fieldIsingWeight (layeredInteriorGraph G m) (fun _ => β)
        (layeredSiteField attach m β h (spinSign b)) 1 s := by
  have add_score (a c : LayeredInteriorVertex X m → ℝ) :
      fieldSpinScore (fun v => a v + c v) s = fieldSpinScore a s + fieldSpinScore c s := by
    unfold fieldSpinScore
    simp only [add_mul,Finset.sum_add_distrib]
  unfold fieldIsingWeight
  have score : fieldSpinScore (layeredSiteField attach m β h (spinSign b)) s =
      (∑ e : Fin (m+1) × B, β * spinSign b * spinSign (s (e.1,attach e.2))) +
      (∑ x : X, β * h * spinSign (s (0,x))) +
      (∑ x : X, β * spinSign b * spinSign (s (Fin.last m,x))) := by
    unfold layeredSiteField
    rw [add_score, add_score]
    rw [fieldSpinScore_incidence (fun e : Fin (m+1) × B => (e.1,attach e.2)) (fun _ => β*spinSign b) s,
      fieldSpinScore_incidence (fun x : X => ((0 : Fin (m+1)),x)) (fun _ => β*h) s,
      fieldSpinScore_incidence (fun x : X => (Fin.last m,x)) (fun _ => β*spinSign b) s]
  rw [score,one_mul]
  simp only [isingWeight, Fintype.sum_sum_type, isingAffineCouplings, layeredBase, layeredField,
    layeredGraph, layeredInteriorGraph, layeredWithRoots, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true,
    ite_false, ite_true, mul_zero, add_zero, zero_add]
  rw [← Real.exp_add]
  congr 1
  simp only [spinSign_add, mul_comm h β]
  simp only [mul_left_comm β (spinSign b), mul_comm, mul_assoc]
  ring

/-- The conditioned sum over a pair of boundary roots is an ordinary sum
over all dynamic spins, with the corresponding site field. -/
theorem layeredBottomMagnetization_eq_siteField (G : Graph X E) (attach : B → X)
    (m : ℕ) (β h : ℝ) (b : Bit) (x : X) :
    layeredBottomMagnetization G attach m β h b x =
      fieldIsingMagnetization (layeredInteriorGraph G m) (fun _ => β)
        (layeredSiteField attach m β h (spinSign b)) (0,x) 1 := by
  letI : DecidableEq (LayeredVertex X m) := Classical.decEq _
  letI : DecidableEq (LayeredInteriorVertex X m) := Classical.decEq _
  let p (s : Bits (LayeredVertex X m)) := s (.inl false) = 0 ∧ s (.inl true) = b
  let read (s : Bits (LayeredVertex X m)) : Bits (LayeredInteriorVertex X m) := fun v => s (.inr v)
  have read_eq {s : Bits (LayeredVertex X m)} (hs : p s) : layeredWithRoots m b (read s) = s := by
    funext v
    rcases v with v | v
    · cases v
      · exact hs.1.symm
      · exact hs.2.symm
    · rfl
  have sum_restrict (f : Bits (LayeredVertex X m) → ℝ) :
      (∑ s, if p s then f s else 0) = ∑ t, f (layeredWithRoots m b t) := by
    rw [← Finset.sum_filter]
    apply Finset.sum_bij (fun s _ => read s)
    · intro s hs
      exact Finset.mem_univ _
    · intro s hs t ht eq
      rw [← read_eq (Finset.mem_filter.mp hs).2,← read_eq (Finset.mem_filter.mp ht).2,eq]
    · intro t _
      exact ⟨layeredWithRoots m b t, Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,rfl⟩,rfl⟩
    · intro s hs
      rw [read_eq (Finset.mem_filter.mp hs).2]
  unfold layeredBottomMagnetization isingTwoFaceSiteExpectation isingTwoFacePartition
    fieldIsingMagnetization fieldIsingPartition
  rw [sum_restrict, sum_restrict]
  simp_rw [layered_siteField_weight]
  rfl

private theorem fieldIsingMagnetization_le {V F : Type*} [Fintype V] [Fintype F]
    (G : Graph V F) (K : F → ℝ) (hK : ∀ e, 0 ≤ K e) {a b : V → ℝ} (le : ∀ x, a x ≤ b x)
    (x : V) :
    fieldIsingMagnetization G K a x 1 ≤ fieldIsingMagnetization G K b x 1 := by
  obtain ⟨mass,h⟩ := fieldOrderedBondCouplings_of_nonneg G K hK a b x x le
  rw [← fieldIsingBondMarginal_first_mean G K a 1 x x,
    ← fieldIsingBondMarginal_first_mean G K b 1 x x]
  unfold spinPairExpectation
  calc
    (∑ y, spinSign y.1 * fieldIsingBondMarginal G K a 1 x x y) =
        ∑ y, ∑ z, spinSign y.1 * mass y z := by simp only [← Finset.mul_sum,h.lowerMarginal]
    _ ≤ ∑ y, ∑ z, spinSign z.1 * mass y z := by
      refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => ?_
      rcases (h.nonneg y z).eq_or_lt with he | hp
      · rw [← he,mul_zero,mul_zero]
      · exact mul_le_mul_of_nonneg_right (h.ordered y z hp).1 hp.le
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum,h.upperMarginal]

/-- At fixed surface field, the bottom magnetization is monotone in the
outer field, even when the latter is negative. -/
theorem layeredSiteMagnetization_mono_outer (G : Graph X E) (attach : B → X) (m : ℕ)
    {β : ℝ} (hβ : 0 ≤ β) (h : ℝ) {a b : ℝ} (hab : a ≤ b) (x : X) :
    fieldIsingMagnetization (layeredInteriorGraph G m) (fun _ => β)
        (layeredSiteField attach m β h a) (0,x) 1 ≤
      fieldIsingMagnetization (layeredInteriorGraph G m) (fun _ => β)
        (layeredSiteField attach m β h b) (0,x) 1 := by
  apply fieldIsingMagnetization_le _ _ (fun _ => hβ) _ (0,x)
  intro v
  have each (c : Prop) [Decidable c] : (if c then β*a else 0) ≤ if c then β*b else 0 := by
    split <;> first | exact mul_le_mul_of_nonneg_left hab hβ | exact le_rfl
  unfold layeredSiteField
  apply add_le_add
  · apply add_le_add
    · exact Finset.sum_le_sum fun e _ => each ((e.1,attach e.2) = v)
    · exact le_rfl
  · exact Finset.sum_le_sum fun x _ => each ((Fin.last m,x) = v)

/-- The two fixed-boundary models bracket the cylinder with free top and
lateral boundaries, obtained by setting the outer site field to zero. -/
theorem layeredBottomMagnetization_bounds_free (G : Graph X E) (attach : B → X) (m : ℕ)
    {β : ℝ} (hβ : 0 ≤ β) (h : ℝ) (x : X) :
    let free := fieldIsingMagnetization (layeredInteriorGraph G m) (fun _ => β)
      (layeredSiteField attach m β h 0) (0,x) 1
    layeredBottomMagnetization G attach m β h 1 x ≤ free ∧
      free ≤ layeredBottomMagnetization G attach m β h 0 x := by
  dsimp only
  rw [layeredBottomMagnetization_eq_siteField,layeredBottomMagnetization_eq_siteField,
    spinSign_one,spinSign_zero]
  exact ⟨layeredSiteMagnetization_mono_outer G attach m hβ h (by norm_num) x,
    layeredSiteMagnetization_mono_outer G attach m hβ h (by norm_num) x⟩

end
end PaperA.Ising
-/
-- P1 END PaperA.IsingLayeredWettingFields

-- P1 SOURCE PaperA.IsingWettingRectRelabel block
/-
module

public import PaperA.FKRectIncident
public import PaperA.IsingStaticFieldRelabel
public import PaperA.FKHalfBoxWettingPressure

/-! Exact identification of the layered pressure model with a rectangular
nearest-neighbor graph and its incident boundary fields. -/

@[expose] public section
namespace PaperA.FK.LocalArmDensity

noncomputable section
open scoped Classical BigOperators
open PaperA.Ising PaperA.FK PaperA.Cubical PaperA.Ising.StaticWinding PaperA.Ising.FreeLatticeBox

def wettingRectWidth (w m : ℕ) (j : Axis) : ℕ := if j = Fin.last 3 then m else w

@[simp] theorem wettingRectWidth_last (w m : ℕ) : wettingRectWidth w m (Fin.last 3) = m :=
  ite_eq_left rfl

@[simp] theorem wettingRectWidth_cast (w m : ℕ) (j : Fin 3) : wettingRectWidth w m j.castSucc = w :=
  ite_eq_right (Fin.castSucc_ne_last j)

def wettingRectSite (w m : ℕ) (v : LayeredInteriorVertex (WettingBaseVertex w) m) :
    RectVertex (wettingRectWidth w m) :=
  Fin.lastCases ⟨v.1.val,by simpa only [wettingRectWidth_last] using v.1.isLt⟩
    (fun j => ⟨(v.2 j).val,by simpa only [wettingRectWidth_cast] using (v.2 j).isLt⟩)

@[simp] theorem wettingRectSite_last (w m : ℕ) (v : LayeredInteriorVertex (WettingBaseVertex w) m) :
    (wettingRectSite w m v (Fin.last 3)).val = v.1.val := by simp only [wettingRectSite,Fin.lastCases_last]

@[simp] theorem wettingRectSite_cast (w m : ℕ) (v : LayeredInteriorVertex (WettingBaseVertex w) m)
    (j : Fin 3) : (wettingRectSite w m v j.castSucc).val = (v.2 j).val := by simp only [wettingRectSite,Fin.lastCases_castSucc]

def wettingRectSiteEquiv (w m : ℕ) :
    LayeredInteriorVertex (WettingBaseVertex w) m ≃ RectVertex (wettingRectWidth w m) where
  toFun := wettingRectSite w m
  invFun v :=
    (⟨(v (Fin.last 3)).val,by simpa only [wettingRectWidth_last] using (v (Fin.last 3)).isLt⟩,
      fun j => ⟨(v j.castSucc).val,by simpa only [wettingRectWidth_cast] using (v j.castSucc).isLt⟩)
  left_inv v := by
    apply Prod.ext
    · apply Fin.ext
      exact wettingRectSite_last w m v
    · funext j
      apply Fin.ext
      exact wettingRectSite_cast w m v j
  right_inv v := by
    funext j
    apply Fin.ext
    induction j using Fin.lastCases with
    | last => simp only [wettingRectSite_last]
    | cast j => simp only [wettingRectSite_cast]

def wettingRectBond (w m : ℕ) :
    LayeredInteriorBond (WettingBaseVertex w) (WettingBaseBond w) m → RectBond (wettingRectWidth w m)
  | .inl (i,e) => ⟨(e.val.1.castSucc,wettingRectSite w m (i,e.val.2)),by
      simpa only [wettingRectSite_cast,wettingRectWidth,Fin.castSucc_ne_last,ite_false] using e.property⟩
  | .inr (i,x) => ⟨(Fin.last 3,wettingRectSite w m (i.castSucc,x)),by
      simpa only [wettingRectSite_last,wettingRectWidth,ite_true,Fin.val_castSucc] using i.isLt⟩

def wettingRectBondEquiv (w m : ℕ) :
    LayeredInteriorBond (WettingBaseVertex w) (WettingBaseBond w) m ≃ RectBond (wettingRectWidth w m) :=
  Equiv.ofBijective (wettingRectBond w m) (by
    constructor
    · intro a b eq
      have axis := congrArg (fun e : RectBond (wettingRectWidth w m) => e.val.1) eq
      have source := congrArg (fun e : RectBond (wettingRectWidth w m) => e.val.2) eq
      rcases a with ⟨i,e⟩ | ⟨i,x⟩ <;> rcases b with ⟨j,f⟩ | ⟨j,y⟩
      · change e.val.1.castSucc = f.val.1.castSucc at axis
        have coords : (i,e.val.2) = (j,f.val.2) := (wettingRectSiteEquiv w m).injective source
        have levels := congrArg (fun z : LayeredInteriorVertex (WettingBaseVertex w) m => z.1) coords
        have sites := congrArg (fun z : LayeredInteriorVertex (WettingBaseVertex w) m => z.2) coords
        exact congrArg Sum.inl (Prod.ext levels
          (Subtype.ext (Prod.ext (Fin.castSucc_injective _ axis) sites)))
      · exact (Fin.castSucc_ne_last _ axis).elim
      · exact (Fin.castSucc_ne_last _ axis.symm).elim
      · have coords : (i.castSucc,x) = (j.castSucc,y) := (wettingRectSiteEquiv w m).injective source
        have levels := congrArg (fun z : LayeredInteriorVertex (WettingBaseVertex w) m => z.1) coords
        have sites := congrArg (fun z : LayeredInteriorVertex (WettingBaseVertex w) m => z.2) coords
        exact congrArg Sum.inr (Prod.ext (Fin.castSucc_injective _ levels) sites)
    · intro e
      let v := (wettingRectSiteEquiv w m).symm e.val.2
      have atSrc : wettingRectSite w m v = e.val.2 := (wettingRectSiteEquiv w m).apply_symm_apply _
      have valid : (wettingRectSite w m v e.val.1).val < wettingRectWidth w m e.val.1 := atSrc.symm ▸ e.property
      revert valid
      generalize ea : e.val.1 = a
      intro valid
      induction a using Fin.lastCases with
      | last =>
        have hi : v.1.val < m := by simpa only [wettingRectWidth_last,wettingRectSite_last] using valid
        let i : Fin m := ⟨v.1.val,hi⟩
        have iv : i.castSucc = v.1 := Fin.ext rfl
        refine ⟨.inr (i,v.2),Subtype.ext (Prod.ext ea.symm ?_)⟩
        change wettingRectSite w m (i.castSucc,v.2) = _
        rw [iv]
        exact atSrc
      | cast a =>
        have ha : (v.2 a).val < w := by simpa only [wettingRectWidth_cast,wettingRectSite_cast] using valid
        refine ⟨.inl (v.1,⟨(a,v.2),ha⟩),Subtype.ext (Prod.ext ea.symm ?_)⟩
        exact atSrc)

def wettingRectRelabel (w m : ℕ) :
    GraphRelabel (layeredInteriorGraph (wettingBaseGraph w) m) (rectGraph (wettingRectWidth w m)) where
  vertex := wettingRectSiteEquiv w m
  edge := wettingRectBondEquiv w m
  ends e := Or.inl (by
    rcases e with ⟨i,e⟩ | ⟨i,x⟩
    · refine ⟨rfl,?_⟩
      funext a
      apply Fin.ext
      change ((rectGraph (wettingRectWidth w m)).dst (wettingRectBond w m (.inl (i,e))) a).val =
        (wettingRectSite w m (i,(wettingBaseGraph w).dst e) a).val
      rw [rectGraph_dst_val]
      induction a using Fin.lastCases with
      | last =>
        simp only [wettingRectBond,wettingRectSite_last,Ne.symm (Fin.castSucc_ne_last _),ite_false,Nat.add_zero]
      | cast a =>
        by_cases same : a = e.val.1
        · subst a
          simp [wettingRectBond,wettingBaseGraph,Function.update_self]
        · have ne : a.castSucc ≠ e.val.1.castSucc := fun eq => same (Fin.castSucc_injective _ eq)
          simp [wettingRectBond,wettingBaseGraph,Function.update_of_ne same,ne]
    · refine ⟨rfl,?_⟩
      funext a
      apply Fin.ext
      change ((rectGraph (wettingRectWidth w m)).dst (wettingRectBond w m (.inr (i,x))) a).val =
        (wettingRectSite w m (i.succ,x) a).val
      rw [rectGraph_dst_val]
      induction a using Fin.lastCases with
      | last => simp only [wettingRectBond,wettingRectSite_last,ite_true,Fin.val_castSucc,Fin.val_succ]
      | cast a => simp only [wettingRectBond,wettingRectSite_cast,Fin.castSucc_ne_last,ite_false,Nat.add_zero])

end
end PaperA.FK.LocalArmDensity
-/
-- P1 END PaperA.IsingWettingRectRelabel

-- P1 SOURCE PaperA.NativeStrictHotKMSLifetime block
/-
module

public import PaperA.NativeThermalFrameInterface
public import PaperA.NativeStrictHotFiberGap
public import PaperA.NativeWarmSourceDefectDecay
public import PaperA.NativeLowTemperaturePaperCoefficient
public import PaperA.GibbsRegionalLifetime

/-! Polynomial thermal-frame loss for complete KMS rates on the strict
hot side (VI.1). The reference heat-bath form is compared at the actual
realized attempt floor of the family. -/

@[expose] public section
namespace PaperA.LowTemperature
noncomputable section

open scoped ENNReal Topology
open Filter PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.ThermalFrameBridge
open PaperA.NativeDavies PaperA.PauliQuotient PaperA.LogicalFiber PaperA.CompletePauliLift
open PaperA.GibbsRegional PaperA.Targets PaperA.Ising.Xi PaperA.NativeCellGap
open PaperA.PauliSlabScan PaperA.PauliCommonDeadline PaperA.FK.SlabEnlargement

def nativeRealizedAttemptFactor {L : ℕ} [NeZero L] (hL : 5 ≤ L)
    (F : NativeLowTemperatureData hL) (w : ℝ) (a : SingleFaceLabel L) (s : Syndrome (L := L)) : ℝ :=
  let ω := bohrDrop hL (fun _ => w) (fun _ => w) a s
  F.rates.rate a ω * (1 + Real.exp (-ω))

def nativeRealizedAttemptFactors (F : NativeLowTemperatureFamily) (w : ℝ) : Set ℝ :=
  {u | ∃ (L : ℕ) (hL : 5 ≤ L),
    let : NeZero L := ⟨by omega⟩
    ∃ (a : SingleFaceLabel L) (s : Syndrome (L := L)),
      u = nativeRealizedAttemptFactor hL (F w L hL) w a s}

/-- The infimum over all realized frequencies and individual labels,
across every allowed period of the given bath family. -/
def nativeRealizedAttemptFloor (F : NativeLowTemperatureFamily) (w : ℝ) : ℝ :=
  sInf (nativeRealizedAttemptFactors F w)

private theorem realized_attempt_floor_bounds (F : NativeLowTemperatureFamily) (w g : ℝ)
    (floor : ∀ L [NeZero L] (hL : 5 ≤ L), NativeHomogeneousBathFloor hL (F w L hL) w g) :
    g ≤ nativeRealizedAttemptFloor F w ∧
      ∀ L [NeZero L] (hL : 5 ≤ L) a s,
        nativeRealizedAttemptFloor F w ≤ nativeRealizedAttemptFactor hL (F w L hL) w a s := by
  have nonempty : (nativeRealizedAttemptFactors F w).Nonempty := by
    let : NeZero 5 := ⟨by decide⟩
    have hSize : 5 ≤ (5 : ℕ) := le_rfl
    have cardPos : 0 < Fintype.card (SingleFaceLabel 5) := by
      rw [native_singleFaceLabel_card hSize]
      decide
    obtain ⟨a⟩ := Fintype.card_pos_iff.mp cardPos
    exact ⟨_, 5, hSize, a, zeroSyndrome, rfl⟩
  have lower : g ∈ lowerBounds (nativeRealizedAttemptFactors F w) := by
    intro u hu
    obtain ⟨L, hL, actual⟩ := hu
    let : NeZero L := ⟨by omega⟩
    obtain ⟨a, s, rfl⟩ := actual
    let F₀ := F w L hL
    let ω := bohrDrop hL (fun _ => w) (fun _ => w) a s
    change g ≤ F₀.rates.rate a ω * (1 + Real.exp (-ω))
    exact (floor L hL a s).trans
      (le_mul_of_one_le_right (F₀.rates.rate_nonneg a ω) (by linarith [Real.exp_pos (-ω)]))
  refine ⟨le_csInf nonempty lower, ?_⟩
  intro L inst hL a s
  exact csInf_le ⟨g, lower⟩ ⟨L, hL, a, s, rfl⟩

private theorem native_homogeneous_no_jump_lifetime_bound {L : ℕ} [NeZero L]
    (hL : 5 ≤ L) (F : NativeLowTemperatureData hL) (w : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal (ε / (24 * F.rates.gamma0 * (L : ℝ)^4)) ≤
      lifetime (nativeLowTemperatureError hL F w .optimal) ε := by
  let scale := 24 * F.rates.gamma0 * (L : ℝ)^4
  let time := ε / scale
  have hSize : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hScale : 0 < scale := by dsimp [scale]; positivity [F.rates.gamma0_pos]
  have hTime : 0 ≤ time := (div_pos hε hScale).le
  have fullMass : syndromeEventMass (fun _ => w) (fun _ => w)
      (fun s => s ∉ (∅ : Set (Syndrome (L := L)))) ≤ 1 := by
    have normalized := (syndromeGibbsLaw (L := L) (fun _ => w) (fun _ => w)).normalized
    simpa [syndromeEventMass, syndromeGibbsLaw_weight] using normalized.le
  change ENNReal.ofReal time ≤ _
  apply lifetime_lower_of_interval_bound _ _ _ hTime
  intro t ht
  have decoded := (native_thermal_frame_interface hL F (fun _ => w) (fun _ => w)
    ∅ (by simp) fullMass t ht.1).2
  calc
    _ ≤ nativeLowTemperatureError hL F w .prescribed t :=
      native_low_temperature_error_le_prescribed hL F w .optimal t
    _ ≤ 24 * F.rates.gamma0 * t * (L : ℝ)^4 * 1 := decoded.trans (min_le_right _ _)
    _ = scale * t := by dsimp [scale]; ring
    _ ≤ scale * time := mul_le_mul_of_nonneg_left ht.2 hScale.le
    _ = ε := by dsimp only [time]; field_simp [hScale.ne']

private theorem log_rate_of_polynomial_lifetime_envelopes (time : ℕ → ℝ≥0∞)
    {a b J r : ℝ} (ha : 0 < a) (hb : 0 < b) (hJ : 0 < J)
    (low : ∀ᶠ L : ℕ in atTop, ENNReal.ofReal (a / (L : ℝ)^4) ≤ time L)
    (high : ∀ᶠ L : ℕ in atTop, time L ≤ ENNReal.ofReal (b * (L : ℝ)^r)) :
    Tendsto (fun L : ℕ => Real.log (J * (time L).toReal) / (L : ℝ)) atTop (𝓝 0) := by
  have hJb : 0 < J*b := mul_pos hJ hb
  have loLimit : Tendsto (fun L : ℕ => Real.log (J*a / (L : ℝ)^4) / (L : ℝ)) atTop (𝓝 0) := by
    simpa only [zero_mul, Real.exp_zero, mul_one] using log_poly_exp_rate (J*a) 0 (mul_pos hJ ha) 4
  have castLimit : Tendsto (fun L : ℕ => (L : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have logLimit : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
  have constLimit : Tendsto (fun L : ℕ => Real.log (J*b) / (L : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp castLimit).const_mul (Real.log (J*b))
  have hiLimit : Tendsto (fun L : ℕ => Real.log (J*b * (L : ℝ)^r) / (L : ℝ)) atTop (𝓝 0) := by
    have limit : Tendsto (fun L : ℕ => Real.log (J*b) / (L : ℝ) + r * (Real.log (L : ℝ) / (L : ℝ)))
        atTop (𝓝 0) := by
      simpa using constLimit.add ((logLimit.comp castLimit).const_mul r)
    apply limit.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with L hL
    have hSize : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
    rw [Real.log_mul hJb.ne' (Real.rpow_pos_of_pos hSize r).ne', Real.log_rpow hSize]
    ring
  have squeeze : ∀ᶠ L : ℕ in atTop,
      Real.log (J*a / (L : ℝ)^4) / (L : ℝ) ≤ Real.log (J * (time L).toReal) / (L : ℝ) ∧
      Real.log (J * (time L).toReal) / (L : ℝ) ≤ Real.log (J*b * (L : ℝ)^r) / (L : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ), low, high] with L hL lower upper
    have hSize : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
    have loPos : 0 < a / (L : ℝ)^4 := div_pos ha (pow_pos hSize _)
    have hiPos : 0 < b * (L : ℝ)^r := mul_pos hb (Real.rpow_pos_of_pos hSize r)
    have finite : time L < ⊤ := upper.trans_lt ENNReal.ofReal_lt_top
    have loReal := ENNReal.toReal_mono finite.ne lower
    have hiReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top upper
    rw [ENNReal.toReal_ofReal loPos.le] at loReal
    rw [ENNReal.toReal_ofReal hiPos.le] at hiReal
    have logLo := Real.log_le_log (mul_pos hJ loPos) (mul_le_mul_of_nonneg_left loReal hJ.le)
    have logHi := Real.log_le_log (mul_pos hJ (loPos.trans_le loReal))
      (mul_le_mul_of_nonneg_left hiReal hJ.le)
    rw [← mul_div_assoc] at logLo
    rw [← mul_assoc] at logHi
    exact ⟨div_le_div_of_nonneg_right logLo hSize.le, div_le_div_of_nonneg_right logHi hSize.le⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' loLimit hiLimit
    (squeeze.mono fun _ h => h.1) (squeeze.mono fun _ h => h.2)

/-- The rate cap and the realized attempt floor give the paper's two
life bounds and the zero log rate for all sufficiently large periods. -/
theorem native_strict_hot_kms_polynomial_lifetime {w ε : ℝ}
    (hw : 0 < w) (hot : w < plusCriticalPenalty) (hε : admissible ε) :
    ∃ (k rMin : ℕ) (c : ℝ),
      AdmissibleTriple (2 * Real.exp (-w) / (1 + Real.exp (-w))) k c rMin ∧
      ∃ (C₁ : ℝ) (L₀ : ℕ),
        let r := filmGammaExponent k w c
        0 < C₁ ∧ 0 ≤ r ∧
        ∀ (F : NativeLowTemperatureFamily) {γ₀ g : ℝ}, 0 < γ₀ → 0 < g →
          (∀ L [NeZero L] (hL : 5 ≤ L), (F w L hL).rates.gamma0 = γ₀) →
          (∀ L [NeZero L] (hL : 5 ≤ L), NativeHomogeneousBathFloor hL (F w L hL) w g) →
          let aStar := nativeRealizedAttemptFloor F w
          let time := nativeLowTemperatureLife F w ε .optimal
          g ≤ aStar ∧
            (∀ L ≥ L₀, ENNReal.ofReal (ε / (24 * γ₀ * (L : ℝ)^4)) ≤ time L ∧
              time L ≤ ENNReal.ofReal ((C₁/aStar) * (L : ℝ)^r)) ∧
            Tendsto (fun L : ℕ => Real.log (g * (time L).toReal) / (L : ℝ)) atTop (𝓝 0) := by
  obtain ⟨k, ell, rMin, c, triple, L₀, hA, hr, fiber⟩ := native_strict_hot_heat_bath_fiber_gap hw hot
  let A := 2 * filmGammaConstant k w / cellCoercivityConstant w (4 * (ell+1)^2 * k^2)
  let r := filmGammaExponent k w c
  let logFactor := Real.log (Real.sqrt 4095 / (replacementThreshold - ε))
  let C₁ := 2 * A * logFactor
  have hLog : 0 < logFactor := replacement_log_pos hε
  have hC : 0 < C₁ := by dsimp only [C₁]; positivity [hA]
  refine ⟨k, rMin, c, triple, C₁, max 5 L₀, hC, hr, ?_⟩
  intro F γ₀ g hγ₀ hg cap floor
  obtain ⟨attempt_ge, pointwise⟩ := realized_attempt_floor_bounds F w g floor
  let aStar := nativeRealizedAttemptFloor F w
  let time := nativeLowTemperatureLife F w ε .optimal
  have hAttempt : 0 < aStar := hg.trans_le attempt_ge
  have estimates (L : ℕ) (above : max 5 L₀ ≤ L) :
      ENNReal.ofReal (ε / (24 * γ₀ * (L : ℝ)^4)) ≤ time L ∧
        time L ≤ ENNReal.ofReal ((C₁/aStar) * (L : ℝ)^r) := by
    have hL : 5 ≤ L := (le_max_left _ _).trans above
    let : NeZero L := ⟨by omega⟩
    obtain ⟨_, reference⟩ := fiber L ((le_max_right _ _).trans above)
    let F₀ := F w L hL
    let gap := polynomialFiberGap L aStar A r
    have first := native_homogeneous_no_jump_lifetime_bound hL F₀ w hε.1
    rw [show F₀.rates.gamma0 = γ₀ from cap L hL] at first
    change _ ≤ nativeLowTemperatureLife F w ε .optimal L ∧
      nativeLowTemperatureLife F w ε .optimal L ≤ _
    rw [nativeLowTemperatureLife, dite_eq_left hL]
    refine ⟨first, ?_⟩
    have hSize : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
    have hPower : 0 < (L : ℝ)^r := Real.rpow_pos_of_pos hSize _
    have hGapPos : 0 < gap := by dsimp only [gap, polynomialFiberGap]; positivity [hA]
    have hGap (f : PauliClass L → ℝ) (hf : logicalAverage hL f = 0) :
        gap * weightedNormSq hL (fun _ => w) (fun _ => w) f ≤
          dirichletForm hL (fun _ => w) (fun _ => w) F₀.rates.rate f :=
      ((reference aStar hAttempt).1 f hf).trans
        (attemptScaledHeatBathForm_le hL w aStar F₀.rates.rate
          (fun x a => pointwise L hL a (syndrome hL x)) f)
    have upper := native_optimalLifetime_le_of_fiberGap hL (fun _ => w) (fun _ => w) F₀.rates.rate
      F₀.rates.rate_nonneg F₀.rates.kms F₀.lambShift F₀.lambShift_allowed F₀.lambShift_selfAdjoint
      (canonicalR1BFullData hL) F₀.basis F₀.basis_isometry F₀.basis_code gap hGapPos hGap ε hε.1 hε.2
    refine upper.trans_eq (congrArg ENNReal.ofReal ?_)
    change logFactor / gap = (C₁/aStar) * (L : ℝ)^r
    dsimp only [gap, polynomialFiberGap, C₁]
    field_simp [hAttempt.ne', hA.ne', hPower.ne']
  refine ⟨attempt_ge, estimates, ?_⟩
  have eventual := (eventually_ge_atTop (max 5 L₀)).mono (fun L h => estimates L h)
  apply log_rate_of_polynomial_lifetime_envelopes time
    (div_pos hε.1 (by positivity : 0 < 24 * γ₀)) (div_pos hC hAttempt) hg
  · filter_upwards [eventual] with L h
    simpa only [div_div] using h.1
  · exact eventual.mono fun _ h => h.2

/-- The quantifier order of Theorem VI.1 as stated in the manuscript: the
slab triple, hence the exponent `C_pol(w) = filmGammaExponent k w c`, and the
starting size are chosen from `w` alone, before the tolerance; only the
prefactor `C₁(w, ε)` depends on the tolerance. -/
theorem native_strict_hot_kms_polynomial_lifetime_uniform {w : ℝ}
    (hw : 0 < w) (hot : w < plusCriticalPenalty) :
    ∃ (k rMin : ℕ) (c : ℝ),
      AdmissibleTriple (2 * Real.exp (-w) / (1 + Real.exp (-w))) k c rMin ∧
      ∃ L₀ : ℕ,
        let r := filmGammaExponent k w c
        0 ≤ r ∧
        ∀ ε : ℝ, admissible ε → ∃ C₁ : ℝ, 0 < C₁ ∧
          ∀ (F : NativeLowTemperatureFamily) {γ₀ g : ℝ}, 0 < γ₀ → 0 < g →
            (∀ L [NeZero L] (hL : 5 ≤ L), (F w L hL).rates.gamma0 = γ₀) →
            (∀ L [NeZero L] (hL : 5 ≤ L), NativeHomogeneousBathFloor hL (F w L hL) w g) →
            let aStar := nativeRealizedAttemptFloor F w
            let time := nativeLowTemperatureLife F w ε .optimal
            g ≤ aStar ∧
              (∀ L ≥ L₀, ENNReal.ofReal (ε / (24 * γ₀ * (L : ℝ)^4)) ≤ time L ∧
                time L ≤ ENNReal.ofReal ((C₁/aStar) * (L : ℝ)^r)) ∧
              Tendsto (fun L : ℕ => Real.log (g * (time L).toReal) / (L : ℝ)) atTop (𝓝 0) := by
  obtain ⟨k, ell, rMin, c, triple, L₀, hA, hr, fiber⟩ := native_strict_hot_heat_bath_fiber_gap hw hot
  let A := 2 * filmGammaConstant k w / cellCoercivityConstant w (4 * (ell+1)^2 * k^2)
  let r := filmGammaExponent k w c
  refine ⟨k, rMin, c, triple, max 5 L₀, hr, ?_⟩
  intro ε hε
  let logFactor := Real.log (Real.sqrt 4095 / (replacementThreshold - ε))
  let C₁ := 2 * A * logFactor
  have hLog : 0 < logFactor := replacement_log_pos hε
  have hC : 0 < C₁ := by dsimp only [C₁]; positivity [hA]
  refine ⟨C₁, hC, ?_⟩
  intro F γ₀ g hγ₀ hg cap floor
  obtain ⟨attempt_ge, pointwise⟩ := realized_attempt_floor_bounds F w g floor
  let aStar := nativeRealizedAttemptFloor F w
  let time := nativeLowTemperatureLife F w ε .optimal
  have hAttempt : 0 < aStar := hg.trans_le attempt_ge
  have estimates (L : ℕ) (above : max 5 L₀ ≤ L) :
      ENNReal.ofReal (ε / (24 * γ₀ * (L : ℝ)^4)) ≤ time L ∧
        time L ≤ ENNReal.ofReal ((C₁/aStar) * (L : ℝ)^r) := by
    have hL : 5 ≤ L := (le_max_left _ _).trans above
    let : NeZero L := ⟨by omega⟩
    obtain ⟨_, reference⟩ := fiber L ((le_max_right _ _).trans above)
    let F₀ := F w L hL
    let gap := polynomialFiberGap L aStar A r
    have first := native_homogeneous_no_jump_lifetime_bound hL F₀ w hε.1
    rw [show F₀.rates.gamma0 = γ₀ from cap L hL] at first
    change _ ≤ nativeLowTemperatureLife F w ε .optimal L ∧
      nativeLowTemperatureLife F w ε .optimal L ≤ _
    rw [nativeLowTemperatureLife, dite_eq_left hL]
    refine ⟨first, ?_⟩
    have hSize : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
    have hPower : 0 < (L : ℝ)^r := Real.rpow_pos_of_pos hSize _
    have hGapPos : 0 < gap := by dsimp only [gap, polynomialFiberGap]; positivity [hA]
    have hGap (f : PauliClass L → ℝ) (hf : logicalAverage hL f = 0) :
        gap * weightedNormSq hL (fun _ => w) (fun _ => w) f ≤
          dirichletForm hL (fun _ => w) (fun _ => w) F₀.rates.rate f :=
      ((reference aStar hAttempt).1 f hf).trans
        (attemptScaledHeatBathForm_le hL w aStar F₀.rates.rate
          (fun x a => pointwise L hL a (syndrome hL x)) f)
    have upper := native_optimalLifetime_le_of_fiberGap hL (fun _ => w) (fun _ => w) F₀.rates.rate
      F₀.rates.rate_nonneg F₀.rates.kms F₀.lambShift F₀.lambShift_allowed F₀.lambShift_selfAdjoint
      (canonicalR1BFullData hL) F₀.basis F₀.basis_isometry F₀.basis_code gap hGapPos hGap ε hε.1 hε.2
    refine upper.trans_eq (congrArg ENNReal.ofReal ?_)
    change logFactor / gap = (C₁/aStar) * (L : ℝ)^r
    dsimp only [gap, polynomialFiberGap, C₁]
    field_simp [hAttempt.ne', hA.ne', hPower.ne']
  refine ⟨attempt_ge, estimates, ?_⟩
  have eventual := (eventually_ge_atTop (max 5 L₀)).mono (fun L h => estimates L h)
  apply log_rate_of_polynomial_lifetime_envelopes time
    (div_pos hε.1 (by positivity : 0 < 24 * γ₀)) (div_pos hC hAttempt) hg
  · filter_upwards [eventual] with L h
    simpa only [div_div] using h.1
  · exact eventual.mono fun _ h => h.2

end
end PaperA.LowTemperature
-/
-- P1 END PaperA.NativeStrictHotKMSLifetime

-- P1 SOURCE PaperA.NativeWarmSourceDefectDecay block
/-
module

public import PaperA.NativeWarmSourcePosterior
public import PaperA.PauliSlabIntegratedPotential
public import PaperA.PauliSlabNetworkBound
public import PaperA.NativeLowTemperatureFiberReference
public import PaperA.FiniteBernoulliFields
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! E.4 uses the differential inequality only on the evolving initialized source. -/

@[expose] public section
namespace PaperA.CompletePauliLift
noncomputable section

open scoped BigOperators Classical Matrix Matrix.Norms.Operator
open Matrix PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.PauliQuotient PaperA.LogicalFiber PaperA.FiniteChainEvolution
open PaperA.NativeDavies PaperA.FK PaperA.PauliGibbs PaperA.PauliFiberDecay
open PaperA.PauliKilledReduction PaperA.PauliSlabPotential PaperA.PauliSlabScan
open PaperA.LogicalSignDecomposition PaperA.LowTemperature PaperA.FK.Slab

variable {L : ℕ} [NeZero L]

/-- At every time the original centered density stays in the logical mean-zero
subspace and stays between its two initial values. -/
theorem centeredWarmDensity_evolve_bounds (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (r : Rates L) (hkms : ∀ a ω, r a (-ω) = Real.exp (-ω) * r a ω)
    (hr : ∀ a ω, 0 ≤ r a ω) (origin : Syndrome (L := L) → PauliClass L)
    (ho : ∀ s, syndrome hL (origin s) = s) (t : ℝ) (ht : 0 ≤ t) :
    let h := evolve (generator hL wX wZ r) t (centeredWarmDensity hL origin)
    logicalAverage hL h = 0 ∧ ∀ x, -1 ≤ h x ∧ h x ≤ 4095 := by
  dsimp only
  constructor
  · rw [logicalAverage_evolve, logicalAverage_centeredWarmDensity hL origin ho, evolve, Matrix.mulVec_zero]
  · intro x
    let s := syndrome hL x
    let q := warmSourcePosterior hL wX wZ r origin t
    let z : SyndromeFiber hL s := ⟨x, rfl⟩
    have nonneg (y : PauliClass L) : 0 ≤ q y := warmSourcePosterior_nonneg hL wX wZ r hkms hr origin t ht y
    have upper : q x ≤ 1 := by
      rw [← warmSourcePosterior_sum_fiber hL wX wZ r origin ho t s]
      exact Finset.single_le_sum (f := fun y : SyndromeFiber hL s => q y.val)
        (fun y _ => nonneg y.val) (Finset.mem_univ z)
    have lower := nonneg x
    unfold q warmSourcePosterior at lower upper
    constructor <;> linarith

private theorem weightedNormSq_evolve_hasDerivAt (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (r : Rates L) (hkms : ∀ a ω, r a (-ω) = Real.exp (-ω) * r a ω)
    (f : PauliClass L → ℝ) (t : ℝ) :
    HasDerivAt (fun s => weightedNormSq hL wX wZ (evolve (generator hL wX wZ r) s f))
      (-2 * dirichletForm hL wX wZ r (evolve (generator hL wX wZ r) t f)) t := by
  let Q := generator hL wX wZ r
  let u (s : ℝ) := evolve Q s f
  rw [dirichletForm_eq_neg_weighted hL wX wZ r hkms, neg_mul_neg, Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro x _
  let A : Matrix (PauliClass L) (PauliClass L) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => (M *ᵥ f) x
        map_add' := by intro M N; simp [Matrix.add_mulVec]
        map_smul' := by intro c M; simp [Matrix.smul_mulVec] }
  have h := A.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' Q t)
  change HasDerivAt (fun s => u s x) (((Q * NormedSpace.exp (t • Q)) *ᵥ f) x) t at h
  rw [← Matrix.mulVec_mulVec] at h
  change HasDerivAt (fun s => u s x) ((Q *ᵥ u t) x) t at h
  have hsq := (h.pow 2).const_mul (weight hL wX wZ x)
  convert hsq using 1
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  change 2 * (weight hL wX wZ x * u t x * (Q *ᵥ u t) x) = _
  ring

/-- An energy estimate with a defect along the actual source gives
the exponential bound with the exact residual factor in E.4. -/
theorem centeredWarmDensity_evolve_le_of_defective_form (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (r : Rates L) (hkms : ∀ a ω, r a (-ω) = Real.exp (-ω) * r a ω)
    (origin : Syndrome (L := L) → PauliClass L) (ho : ∀ s, syndrome hL (origin s) = s)
    (Γ p : ℝ)
    (hform : ∀ s ≥ 0,
      let h := evolve (generator hL wX wZ r) s (centeredWarmDensity hL origin)
      Γ * (weightedNormSq hL wX wZ h - 3*4096^2*p) ≤ dirichletForm hL wX wZ r h)
    (t : ℝ) (ht : 0 ≤ t) :
    weightedNormSq hL wX wZ (evolve (generator hL wX wZ r) t (centeredWarmDensity hL origin)) ≤
      4095 * Real.exp (-(2*Γ*t)) + 3*4096^2*p * (1 - Real.exp (-(2*Γ*t))) := by
  let f := centeredWarmDensity hL origin
  let u s := evolve (generator hL wX wZ r) s f
  let N s := weightedNormSq hL wX wZ (u s)
  let M := 3*4096^2*p
  let G (s : ℝ) := Real.exp (2*Γ*s) * (N s - M)
  have hD (s : ℝ) : HasDerivAt G
      (Real.exp (2*Γ*s) * (2*Γ*(N s - M) - 2*dirichletForm hL wX wZ r (u s))) s := by
    have hN := (weightedNormSq_evolve_hasDerivAt hL wX wZ r hkms f s).sub_const M
    have h := (((hasDerivAt_id s).const_mul (2*Γ)).exp).mul hN
    change HasDerivAt G (Real.exp (2*Γ*s) * (2*Γ*1) * (N s - M) +
      Real.exp (2*Γ*s) * (-2*dirichletForm hL wX wZ r (u s))) s at h
    convert h using 1
    ring
  have hAnti : AntitoneOn G (Set.Ici 0) := by
    have hd : Differentiable ℝ G := fun s => (hD s).differentiableAt
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0) hd.continuous.continuousOn hd.differentiableOn
    intro s hs
    rw [(hD s).deriv]
    apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _)
    have hs0 : 0 ≤ s := (interior_subset hs : s ∈ Set.Ici 0)
    have hE : Γ * (N s - M) ≤ dirichletForm hL wX wZ r (u s) := hform s hs0
    linarith
  have h := hAnti (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr ht) ht
  change Real.exp (2*Γ*t) * (N t - M) ≤
    Real.exp (2*Γ*0) * (weightedNormSq hL wX wZ
      (evolve (generator hL wX wZ r) 0 (centeredWarmDensity hL origin)) - M) at h
  simp only [mul_zero, Real.exp_zero, one_mul, evolve_zero, centeredWarmDensity_normSq hL wX wZ origin ho] at h
  have hdecay : N t - M ≤ (4095 - M) * Real.exp (-(2*Γ*t)) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact h
  change N t ≤ 4095 * Real.exp (-(2*Γ*t)) + M * (1 - Real.exp (-(2*Γ*t)))
  linarith [hdecay]

/-- The physical comparison to heat bath at a common lower bound on
the bath's attempt factor, using only realized Bohr frequencies. -/
theorem attemptScaledHeatBathForm_le (hL : 5 ≤ L) (w attempt : ℝ)
    (r : Rates L)
    (hfloor : ∀ (x : PauliClass L) (a : SingleFaceLabel L),
      attempt ≤ rate hL (fun _ => w) (fun _ => w) r x a *
        (1 + Real.exp (-bohrDrop hL (fun _ => w) (fun _ => w) a (syndrome hL x))))
    (f : PauliClass L → ℝ) :
    pauliDirichletForm hL w attempt f ≤ dirichletForm hL (fun _ => w) (fun _ => w) r f := by
  unfold pauliDirichletForm dirichletForm
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ =>
    Finset.sum_le_sum fun a _ => ?_) (by norm_num)
  have rate_le : PauliQuotient.rate hL w attempt x a ≤ rate hL (fun _ => w) (fun _ => w) r x a := by
    unfold PauliQuotient.rate
    exact (div_le_iff₀ (by positivity)).2 (hfloor x a)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left rate_le (pauliGibbsWeight_pos hL w x).le) (sq_nonneg _)

/-- The residual is averaged over all packed slabs and the actual stationary law. -/
def warmSourceSlabFailureAverage (hL : 5 ≤ L) {k : ℕ} (hk : 0 < k) (hsize : k < L)
    (r₀ : ℕ) (hr₀ : 0 < r₀) (hmesh : 6 * r₀ < L) (w : ℝ) : ℝ :=
  (∑ j : SlabDirection, ∑ x, pauliGibbsWeight hL w x *
    ((((L / k : ℕ) : ℝ) ^ 2)⁻¹ *
      ∑ B, physicalSlabBadMass hL hk hsize r₀ hr₀ hmesh w j B (syndrome hL x))) / 12

/-- Bounded observables with zero logical mean obey the physical defective
energy inequality, using the true averaged slab failure mass. -/
theorem native_warmSourceSlab_defective_form (hL : 5 ≤ L) {k : ℕ} (hk : 0 < k) (hsize : k < L)
    (r₀ : ℕ) (hr₀ : 0 < r₀) (hmesh : 6 * r₀ < L) (w attempt : ℝ) (hw : 0 ≤ w) (ha : 0 ≤ attempt)
    (r : Rates L)
    (hfloor : ∀ (x : PauliClass L) (a : SingleFaceLabel L),
      attempt ≤ rate hL (fun _ => w) (fun _ => w) r x a *
        (1 + Real.exp (-bohrDrop hL (fun _ => w) (fun _ => w) a (syndrome hL x))))
    (f : PauliClass L → ℝ) (hcenter : logicalAverage hL f = 0)
    (hbound : ∀ x, -1 ≤ f x ∧ f x ≤ 4095) :
    filmGamma L k r₀ w attempt * (weightedNormSq hL (fun _ => w) (fun _ => w) f -
      3*4096^2 * warmSourceSlabFailureAverage hL hk hsize r₀ hr₀ hmesh w) ≤
      dirichletForm hL (fun _ => w) (fun _ => w) r f := by
  let ξ := pauliGibbsWeight hL w
  let b := logicalMembraneBasis hL
  let β (j : SlabDirection) (s : Syndrome (L := L)) :=
    (((L / k : ℕ) : ℝ) ^ 2)⁻¹ * ∑ B, physicalSlabBadMass hL hk hsize r₀ hr₀ hmesh w j B s
  let v := physicalAveragedSlabPotential hL hk hsize r₀ hr₀ hmesh w
  let J (j : SlabDirection) (x : PauliClass L) := (f x - f (x + (b j).val))^2
  have hβ (j : SlabDirection) (s : Syndrome (L := L)) : 0 ≤ β j s := by
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro B _
    unfold physicalSlabBadMass
    apply Finset.sum_nonneg
    intro η _
    split
    · exact bernoulliMass_nonneg (Real.exp_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw)) _
    · exact le_rfl
  have hJ (j : SlabDirection) (x : PauliClass L) : J j x ≤ 4096^2 := by
    have h1 := hbound x
    have h2 := hbound (x + (b j).val)
    have h : |f x - f (x + (b j).val)| ≤ (4096 : ℝ) := abs_le.mpr
      ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
    rw [show J j x = |f x - f (x + (b j).val)|^2 by unfold J; rw [sq_abs]]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hcomp (j : SlabDirection) :
      pauliTranslationForm hL w (b j) (v j) f = ∑ x, (ξ x * J j x - ξ x * β j (syndrome hL x) * J j x) := by
    unfold pauliTranslationForm
    apply Finset.sum_congr rfl
    intro x _
    rw [show v j (syndrome hL x) = 1 - β j (syndrome hL x) from
      physicalAveragedSlabPotential_eq_one_sub_mean_badMass hL hk hsize r₀ hr₀ hmesh w j (syndrome hL x)]
    change ξ x * (1 - β j (syndrome hL x)) * J j x = _
    ring
  have hgap : 4 * weightedNormSq hL (fun _ => w) (fun _ => w) f ≤ (∑ j, ∑ x, ξ x * J j x) := by
    have h := logical_reference_gap_two hL (fun _ => w) (fun _ => w)
      (b : SlabDirection → logicalKernel hL) b.span_eq f hcenter
    have hform : logicalReferenceForm hL (fun _ => w) (fun _ => w) b f =
        (1/2 : ℝ) * (∑ j, ∑ x, ξ x * J j x) := by
      unfold logicalReferenceForm
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro x _
      change ξ x * (f (x + (b j).val) - f x)^2 = ξ x * J j x
      unfold J
      ring
    rw [hform] at h
    linarith
  have hdefect : (∑ j, ∑ x, ξ x * β j (syndrome hL x) * J j x) ≤
      4096^2 * (∑ j, ∑ x, ξ x * β j (syndrome hL x)) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun x _ =>
      (mul_le_mul_of_nonneg_left (hJ j x)
        (mul_nonneg (pauliGibbsWeight_pos hL w x).le (hβ j _))).trans_eq (mul_comm _ _)
  have hpotential : 4 * (weightedNormSq hL (fun _ => w) (fun _ => w) f -
      3*4096^2 * warmSourceSlabFailureAverage hL hk hsize r₀ hr₀ hmesh w) ≤
      ∑ j : SlabDirection, pauliTranslationForm hL w (b j) (v j) f := by
    simp only [hcomp, Finset.sum_sub_distrib]
    change 4 * (_ - 3*4096^2 * ((∑ j, ∑ x, ξ x * β j (syndrome hL x)) / 12)) ≤ _
    linarith only [hgap, hdefect]
  have hΓ : 0 ≤ filmGamma L k r₀ w attempt / 4 := by
    have hpath := filmPathScale_pos r₀ hr₀ hmesh hk w
    unfold filmGamma filmKappa
    positivity
  have h := (mul_le_mul_of_nonneg_left hpotential hΓ).trans
    (pauliDirichletForm_ge_physicalAveragedSlabPotential hL hk hsize r₀ hr₀ hmesh w attempt hw ha f)
  have hscaled := h.trans (attemptScaledHeatBathForm_le hL w attempt r hfloor f)
  linarith only [hscaled]

/-- The E.4 decay estimate with the averaged probability computed on the
physical quotient, for the original complete generator. -/
theorem native_warmSourceSlab_decay (hL : 5 ≤ L) {k : ℕ} (hk : 0 < k) (hsize : k < L)
    (r₀ : ℕ) (hr₀ : 0 < r₀) (hmesh : 6 * r₀ < L) (w attempt : ℝ) (hw : 0 ≤ w) (ha : 0 ≤ attempt)
    (r : Rates L) (hkms : ∀ a ω, r a (-ω) = Real.exp (-ω) * r a ω)
    (hr : ∀ a ω, 0 ≤ r a ω)
    (hfloor : ∀ (x : PauliClass L) (a : SingleFaceLabel L),
      attempt ≤ rate hL (fun _ => w) (fun _ => w) r x a *
        (1 + Real.exp (-bohrDrop hL (fun _ => w) (fun _ => w) a (syndrome hL x))))
    (origin : Syndrome (L := L) → PauliClass L) (ho : ∀ s, syndrome hL (origin s) = s) (t : ℝ) (ht : 0 ≤ t) :
    let Γ := filmGamma L k r₀ w attempt
    let p := warmSourceSlabFailureAverage hL hk hsize r₀ hr₀ hmesh w
    weightedNormSq hL (fun _ => w) (fun _ => w)
      (evolve (generator hL (fun _ => w) (fun _ => w) r) t (centeredWarmDensity hL origin)) ≤
      4095 * Real.exp (-(2*Γ*t)) + 3*4096^2*p * (1 - Real.exp (-(2*Γ*t))) := by
  dsimp only
  apply centeredWarmDensity_evolve_le_of_defective_form hL (fun _ => w) (fun _ => w) r hkms origin ho _ _ _ t ht
  intro s hs
  have hu := centeredWarmDensity_evolve_bounds hL (fun _ => w) (fun _ => w) r hkms hr origin ho s hs
  exact native_warmSourceSlab_defective_form hL hk hsize r₀ hr₀ hmesh w attempt hw ha r hfloor _ hu.1 hu.2

/-- The factor-four affine transfer passes from each actual orbit to the
stationary average of all packed slabs. -/
theorem warmSourceSlabFailureAverage_le_four (hL : 5 ≤ L) {k : ℕ} (hk : 0 < k) (hsize : k < L)
    (r₀ : ℕ) (hr₀ : 0 < r₀) (hmesh : 6 * r₀ < L) (w δ : ℝ) (hw : 0 ≤ w)
    (hδ : ∀ (j : SlabDirection) (B : SlabBlock L k),
      graphEvent (slabGraph j B) (parameter (fun _ => w))
        (fun ω => ¬ physicalSlabGraphGood hL j B hk hsize r₀ hr₀ hmesh ω) ≤ δ) :
    warmSourceSlabFailureAverage hL hk hsize r₀ hr₀ hmesh w ≤ 4 * δ := by
  let ξ := pauliGibbsWeight hL w
  let β (j : SlabDirection) (B : SlabBlock L k) (x : PauliClass L) :=
    physicalSlabBadMass hL hk hsize r₀ hr₀ hmesh w j B (syndrome hL x)
  let N := ((L / k : ℕ) : ℝ)^2
  have hN0 : N ≠ 0 := by
    have hq : 0 < L / k := Nat.div_pos hsize.le hk
    have hq' : 0 < ((L / k : ℕ) : ℝ) := by exact_mod_cast hq
    unfold N
    positivity
  have local_bound (j : SlabDirection) (B : SlabBlock L k) : ∑ x, ξ x * β j B x ≤ 4 * δ := by
    apply pauliStationary_expectation_le_of_slabOrbit hL j B w _ (β j B)
    intro base
    have h := physicalSlabBadMass_orbit_le_fk hL j B hk hsize r₀ hr₀ hmesh w hw base
    exact h.1.trans (h.2.trans (mul_le_mul_of_nonneg_left (hδ j B) (by norm_num)))
  have avg (j : SlabDirection) : (∑ x, ξ x * (N⁻¹ * ∑ B, β j B x)) ≤ 4 * δ := by
    have hswap : (∑ x, ξ x * (N⁻¹ * ∑ B, β j B x)) =
        N⁻¹ * ∑ B : SlabBlock L k, ∑ x, ξ x * β j B x := by
      simp only [mul_left_comm (ξ _) N⁻¹, Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [hswap]
    calc
      _ ≤ N⁻¹ * (∑ _B : SlabBlock L k, 4 * δ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun B _ => local_bound j B) (by positivity)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, slabBlock_card, nsmul_eq_mul, Nat.cast_pow]
        change N⁻¹ * (N * (4 * δ)) = _
        rw [← mul_assoc, inv_mul_cancel₀ hN0, one_mul]
  have hcount : Fintype.card SlabDirection = 12 := by decide
  unfold warmSourceSlabFailureAverage
  apply (div_le_iff₀ (by norm_num)).2
  calc
    _ ≤ ∑ _j : SlabDirection, 4 * δ := Finset.sum_le_sum fun j _ => avg j
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, hcount, nsmul_eq_mul]
      ring

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.NativeWarmSourceDefectDecay

-- P1 SOURCE PaperA.SlabFineAllSizes block
/-
module

public import PaperA.SlabFineLocalResults
public import PaperA.SlabFineScaleChoice

/-! Fix the macroscopic width and logarithmic decay before increasing
the system size, given one suitable microscopic scale. -/

@[expose] public section
namespace PaperA.NativeCellGap

noncomputable section
open PaperA.FK PaperA.PauliKilledReduction PaperA.PauliSlabPotential PaperA.PauliSlabScan
open PaperA.ThermalFrame PaperA.ThermalDynamics

local notation "threshold[" w "]" => 2 * Real.exp (-w) / (1 + Real.exp (-w))
local notation "density₂[" w "," p₁ "]" => min ((threshold[w] - p₁) / 2) (Real.exp (-w) / 2)

set_option maxHeartbeats 1300000 in
/-- The polynomial killed inequality at all sufficiently large integer
periods, with one cell size and one decay fixed before the period. -/
theorem exists_logarithmic_killed_of_uniform_fine_halo
    (k s R h J : ℕ) (hthick : 2 * s + 3 ≤ k)
    (hh : 0 < h) (hR : R ≤ s) (hRh : 32 * h ≤ R) (hJ : 4 * s ≤ h * J)
    (w p₀ p₁ c₀ : ℝ) (hw : 0 < w) (hp₀ : 0 < p₀) (h₁ : p₀ < p₁)
    (h₂ : p₁ < threshold[w]) (hc₀ : 0 < c₀)
    (localBound : ∀ (L ell r : ℕ) [NeZero L] (g : MacroScanGeometry L ell r)
      (_ : 2 * s + 3 ≤ ell) (hL : 5 ≤ L) (hproper : k < L) (j : SlabDirection),
        g.GridUniformFineHaloFailure hL (by omega : 0 < k) hproper j s R h J p₀ ((p₁ - p₀) / 2)) :
    ∃ (ell : ℕ) (c : ℝ), 0 < c ∧ c ≤ c₀ ∧
      ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ [NeZero L],
        let r := ⌈(4 / c) * Real.log (L : ℝ)⌉₊
        let A := 2 * filmGammaConstant k w / cellCoercivityConstant w (4 * (ell + 1)^2 * k^2)
        let p := filmGammaExponent k w c
        ∃ (g : MacroScanGeometry L ell r) (hL : 5 ≤ L) (hproper : k < L),
          0 < A ∧ 0 ≤ p ∧ ∀ (j : SlabDirection) (γ : ℝ), 0 ≤ γ → ∀ f : Syndrome (L := L) → ℝ,
            (γ / (A * (L : ℝ) ^ p)) * syndromeWeightedNormSq w f ≤
              syndromeDirichletForm hL w γ f + filmGamma L k r w γ * syndromePotentialForm w
                (physicalAveragedSlabPotential hL (by omega : 0 < k) hproper r g.mesh_pos g.mesh_short w j) f := by
  have hζ : 0 < density₂[w,p₁] :=
    lt_min (div_pos (sub_pos.mpr h₂) (by norm_num)) (div_pos (Real.exp_pos _) (by norm_num))
  obtain ⟨minimum, width⟩ := exists_balanced_cell_scale_for_seams s R h hh _ hζ
  let ell := max minimum 1
  obtain ⟨hwcell, hband, htrim, hrows, hboundary, hseam⟩ := width ell (le_max_left _ _)
  let c := min c₀ (seamDecay ell)
  let δ : ℝ := ((160 : ℝ)⁻¹)^2
  have hpos : 0 < ell := by dsimp [ell]; omega
  have hdecay : 0 < seamDecay ell := by
    unfold seamDecay
    exact div_pos (Real.log_pos (by norm_num)) (by positivity)
  have hc : 0 < c := lt_min hc₀ hdecay
  refine ⟨ell, c, hc, min_le_left _ _, ?_⟩
  obtain ⟨L₀, geometry⟩ := eventually_logarithmicMacroGeometry ell k hpos c hc
  refine ⟨L₀, fun L hlarge => ?_⟩
  intro inst
  let r := ⌈(4 / c) * Real.log (L : ℝ)⌉₊
  obtain ⟨⟨g⟩, hL₇, hwidth, hr₂₀⟩ := geometry L hlarge
  have hℓL : ell ≤ L := by
    have hmul : ell ≤ ell ^ 2 := by
      simpa only [one_mul, pow_two] using Nat.mul_le_mul_right ell (show 1 ≤ ell by omega)
    exact hmul.trans g.cell_size
  letI : NeZero (L / ell) := ⟨Nat.ne_of_gt (Nat.div_pos hℓL hpos)⟩
  letI : NeZero (L / r) := ⟨Nat.ne_of_gt (Nat.div_pos (by have := g.mesh_short; omega) g.mesh_pos)⟩
  have hL : 5 ≤ L := by omega
  have hproper : k < L := by omega
  have hK : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨g, hL, hproper, ?_, ?_, ?_⟩
  · dsimp [filmGammaConstant, cellCoercivityConstant]
    positivity
  · dsimp [filmGammaExponent]
    positivity
  · intro j γ hγ f
    exact g.syndromeKilled_polynomial_of_uniform_fine_halo hL hL₇ (by omega) hwidth hthick hwcell hh hR hRh J hJ
      hrows htrim hband w p₀ p₁ δ c γ hw hp₀ h₁ h₂ le_rfl hseam hboundary hc (min_le_right _ _) hγ rfl hr₂₀
      (localBound L ell r g hwcell hL hproper j) f

end
end PaperA.NativeCellGap
-/
-- P1 END PaperA.SlabFineAllSizes

-- P1 SOURCE PaperA.SlabFineArmPrefixes block
/-
module

public import PaperA.SlabFineHaloGeometry
public import PaperA.RectangleSiteSeparation

/-! Stop a microscopic base arm at its first visit to the half-box
boundary of a neighboring fine site. -/

@[expose] public section
namespace PaperA.NativeCellGap

open PaperA.Cubical PaperA.FiniteBadEvents PaperA.SlabNetworkFilms
open PaperA.PauliSlabPotential PaperA.PauliSlabScan

def fineCube (c : LiftedVertex) (r : ℕ) (x : LiftedVertex) : Prop :=
  ∀ a, nearPort r (c a) (x a)

def fineCubeBoundary (c : LiftedVertex) (r : ℕ) (x : LiftedVertex) : Prop :=
  fineCube c r x ∧ ∃ a, x a = c a + r ∨ c a = x a + r

private def fineCubeInterior (c : LiftedVertex) (r : ℕ) (x : LiftedVertex) : Prop :=
  ∀ a, x a < c a + r ∧ c a < x a + r

def fineCubeStep {V : Type*} (coord : V → LiftedVertex) (step : V → V → Prop)
    (c : LiftedVertex) (r : ℕ) (x y : V) : Prop :=
  step x y ∧ fineCube c r (coord x) ∧ fineCube c r (coord y)

private theorem fineCubeInterior_inside {c x : LiftedVertex} {r : ℕ}
    (hx : fineCubeInterior c r x) : fineCube c r x :=
  fun a => ⟨(hx a).1.le, (hx a).2.le⟩

private theorem fineCubeBoundary_of_not_interior {c x : LiftedVertex} {r : ℕ}
    (hx : fineCube c r x) (hi : ¬fineCubeInterior c r x) : fineCubeBoundary c r x := by
  have fail : ∃ a, ¬(x a < c a + r ∧ c a < x a + r) := not_forall.mp hi
  obtain ⟨a, ha⟩ := fail
  obtain ⟨hl, hh⟩ := hx a
  exact ⟨hx, a, by omega⟩

private theorem first_boundary_or_path_inside {V : Type*} {coord : V → LiftedVertex}
    {step : V → V → Prop} (unit : ∀ u v, step u v → fineCube (coord u) 1 (coord v))
    {c : LiftedVertex} {r : ℕ} {u v : V} (hu : fineCubeInterior c r (coord u))
    (path : Relation.ReflTransGen step u v) :
    (∃ z, fineCubeBoundary c r (coord z) ∧ Relation.ReflTransGen (fineCubeStep coord step c r) u z) ∨
      (fineCubeInterior c r (coord v) ∧ Relation.ReflTransGen (fineCubeStep coord step c r) u v) := by
  classical
  induction path with
  | refl => exact Or.inr ⟨hu, .refl⟩
  | @tail p q _ edge ih =>
    rcases ih with boundary | ⟨hp, initial⟩
    · exact Or.inl boundary
    · have hq : fineCube c r (coord q) := by
        intro a
        obtain ⟨h₁,h₂⟩ := unit p q edge a
        obtain ⟨h₃,h₄⟩ := hp a
        exact ⟨by omega, by omega⟩
      have extended : Relation.ReflTransGen (fineCubeStep coord step c r) u q :=
        initial.tail ⟨edge, fineCubeInterior_inside hp, hq⟩
      by_cases h : fineCubeInterior c r (coord q)
      · exact Or.inr ⟨h,extended⟩
      · exact Or.inl ⟨q, fineCubeBoundary_of_not_interior hq h, extended⟩

private theorem finePortCenter_near {start s h i i' : ℕ}
    (hi : i ≤ i' + 1 ∧ i' ≤ i + 1) :
    nearPort h (finePortCenter start s h i) (finePortCenter start s h i') := by
  have cases_i : i = i' ∨ i + 1 = i' ∨ i' + 1 = i := by omega
  unfold nearPort
  rcases cases_i with rfl | eq | eq
  · omega
  · rw [← eq, finePortCenter, finePortCenter, Nat.mul_add, Nat.mul_one]
    omega
  · rw [← eq, finePortCenter, finePortCenter, Nat.mul_add, Nat.mul_one]
    omega

/-- A path from the cube to a point on or outside the cube has an
initial path to the boundary whose edges lie inside the cube. -/
theorem fineCubeReach_boundary_of_exit {V : Type*} {coord : V → LiftedVertex}
    {step : V → V → Prop} (unit : ∀ u v, step u v → fineCube (coord u) 1 (coord v))
    {c : LiftedVertex} {r : ℕ} {u v : V}
    (start : fineCube c r (coord u))
    (exit : ∃ a, c a + r ≤ coord v a ∨ coord v a + r ≤ c a)
    (path : Relation.ReflTransGen step u v) :
    ∃ z, fineCubeBoundary c r (coord z) ∧ Relation.ReflTransGen (fineCubeStep coord step c r) u z := by
  classical
  by_cases interior : fineCubeInterior c r (coord u)
  · rcases first_boundary_or_path_inside unit interior path with boundary | ⟨inside, _⟩
    · exact boundary
    · obtain ⟨a, ha⟩ := exit
      obtain ⟨h₁, h₂⟩ := inside a
      omega
  · exact ⟨u, fineCubeBoundary_of_not_interior start interior, .refl⟩

variable {L ell k s h : ℕ} [NeZero L]

omit [NeZero L] in
/-- Nearest neighbors in an actual balanced fine cell have the same
transverse center and move by at most one fine spacing in each coordinate. -/
theorem gridFineCenter_near_of_nearest (B : SlabBlock L k) (v : CoarseVertex (L / ell))
    {x y : GridFineSite L ell s h v} (hxy : rectangleNearest x y) :
    fineCube (gridFineCenter B v x) h (gridFineCenter B v y) := by
  have hx : x.1.val ≤ y.1.val + 1 ∧ y.1.val ≤ x.1.val + 1 := by
    unfold rectangleNearest gridNearest at hxy
    dsimp only at hxy
    omega
  have hy : x.2.val ≤ y.2.val + 1 ∧ y.2.val ≤ x.2.val + 1 := by
    unfold rectangleNearest gridNearest at hxy
    dsimp only at hxy
    omega
  intro a
  fin_cases a
  · exact finePortCenter_near hx
  · exact finePortCenter_near hy
  · exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
  · exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩

/-- In the neighboring cube, the inner endpoint of the base arm is
within radius `R/4`. Its first half-box boundary prefix uses only edges
internal to both full radius-`R` cubes. -/
theorem fineCubeArm_crosses_neighbor {V : Type*} {coord : V → LiftedVertex}
    {step : V → V → Prop} {c d : LiftedVertex} {h R : ℕ}
    (unit : ∀ u v, fineCubeStep coord step d R u v → fineCube (coord u) 1 (coord v))
    (hh : 0 < h) (hR : 32 * h ≤ R)
    (close : fineCube c h d) {u v : V} (hu : fineCube d (R / 8) (coord u))
    (hv : fineCubeBoundary d R (coord v))
    (path : Relation.ReflTransGen (fineCubeStep coord step d R) u v) :
    fineCube c (R / 4) (coord u) ∧ ∃ z, fineCubeBoundary c (R / 2) (coord z) ∧
      Relation.ReflTransGen (fineCubeStep coord (fineCubeStep coord step d R) c R) u z := by
  have start : fineCube c (R / 4) (coord u) := by
    intro a
    obtain ⟨h₁,h₂⟩ := close a
    obtain ⟨h₃,h₄⟩ := hu a
    exact ⟨by omega, by omega⟩
  have inside : fineCubeInterior c (R / 2) (coord u) := by
    intro a
    obtain ⟨h₁,h₂⟩ := start a
    exact ⟨by omega, by omega⟩
  have outside : ¬fineCubeInterior c (R / 2) (coord v) := by
    intro h
    obtain ⟨a, ha⟩ := hv.2
    obtain ⟨h₁,h₂⟩ := close a
    obtain ⟨h₃,h₄⟩ := h a
    omega
  rcases first_boundary_or_path_inside unit inside path with
    ⟨z, hz, initial⟩ | ⟨hv', _⟩
  · have widen (x : V) (hx : fineCube c (R / 2) (coord x)) : fineCube c R (coord x) := by
      intro a
      obtain ⟨h₁,h₂⟩ := hx a
      exact ⟨by omega, by omega⟩
    have lift (x y : V) (edge : fineCubeStep coord (fineCubeStep coord step d R) c (R / 2) x y) :
        fineCubeStep coord (fineCubeStep coord step d R) c R x y :=
      ⟨edge.1, widen x edge.2.1, widen y edge.2.2⟩
    exact ⟨start, z, hz, Relation.ReflTransGen.mono lift _ _ initial⟩
  · exact (outside hv').elim

end PaperA.NativeCellGap
-/
-- P1 END PaperA.SlabFineArmPrefixes

-- P1 SOURCE PaperA.SlabFineHaloComparison block
/-
module

public import PaperA.FKAnnularLocalConditional
public import PaperA.SlabFineLatticePaths
public import PaperA.SlabFineLocalResults

/-! Compare the two local failure events on the same induced FK and
independent Bernoulli fields of the balanced-cell sampling halo. -/

@[expose] public section
namespace PaperA.NativeCellGap.MacroScanGeometry

noncomputable section
open scoped Classical
open PaperA.ContractibleCell PaperA.FK PaperA.FK.AnnularHalving PaperA.FiniteBadEvents
open PaperA.PauliSlabPotential PaperA.PauliSlabScan

private def inducedHaloPairEventMass {W F X Y : Type} {H : Graph W F} {K : Graph X Y}
    (halo : K.Embedding H) (p σ : ℝ) (fixed : Finset F)
    (edgeFintype : Fintype {f // f ∈ Set.range halo.edge})
    (bad : Finset {f // f ∈ Set.range halo.edge} × Finset {f // f ∈ Set.range halo.edge} → Prop) :
    ℝ :=
  let inside := (· ∈ Set.range halo.edge)
  letI : Fintype {f // inside f} := edgeFintype
  eventMass (fun x : Finset {f // inside f} × Finset {f // inside f} =>
    graphLaw (inducedHaloGraph H inside fixed) (fun _ => p) x.1 * bernoulliMass σ x.2) bad

private theorem haloEventMass_le_uniquenessFailure {T : ℕ} {W F X Y : Type}
    [Fintype F] [Fintype Y] {H : Graph W F} {K : Graph X Y}
    (halo : K.Embedding H) (host : (PaperA.Ising.FreeLatticeBox.boxGraph T).Embedding H)
    (R : ℕ) {p σ : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (hσ : 0 ≤ σ ∧ σ ≤ 1)
    (hins : ∀ e, host.edge e ∈ Set.range halo.edge) (fixed : Finset F)
    (edgeFintype : Fintype {f // f ∈ Set.range halo.edge})
    (bad : Finset {f // f ∈ Set.range halo.edge} × Finset {f // f ∈ Set.range halo.edge} → Prop)
    (compare : ∀ x, bad x → haloLocalUniquenessFailure halo host R x.1 x.2) :
    inducedHaloPairEventMass halo p σ fixed edgeFintype bad ≤
      inducedHaloUniquenessFailure halo host R p σ fixed := by
  have same : edgeFintype = Set.fintypeRange halo.edge := Subsingleton.elim _ _
  subst edgeFintype
  unfold inducedHaloPairEventMass
  dsimp only
  refine le_trans (eventMass_mono ?_ compare) (haloLocalUniquenessFailure_mass_eq halo host R hins p σ fixed).le
  intro x
  exact mul_nonneg (graphLaw_nonneg (inducedHaloGraph H (· ∈ Set.range halo.edge) fixed)
    (fun _ => hp) x.1) (bernoulliMass_nonneg hσ.1 hσ.2 x.2)

variable {L ell k s R h J r : ℕ} [NeZero L]

set_option maxHeartbeats 550000 in
/-- Lattice uniqueness bounds failure of the physical fine-site test.
Both events read the same retained FK configuration and the same
independent sprinkling field. -/
theorem gridUniformFineHaloFailure_of_induced_uniqueness (g : MacroScanGeometry L ell r)
    (hL : 5 ≤ L) (hk : 0 < k) (hproper : k < L)
    (hwidth : 2 * s + 3 ≤ ell) (hthick : 2 * s + 3 ≤ k)
    (hh : 0 < h) (hhR : 32 * h ≤ R) (hR : R ≤ s)
    (j : SlabDirection) {p σ : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (hσ : 0 ≤ σ ∧ σ ≤ 1)
    (bound : ∀ (i : GridCell L k ell) (z : GridFineSite L ell s h i.2) fixed,
      let halo := gridFineHaloEmbedding hL j i.1 i.2 g.cell_pos g.cell_size hk hproper z
      let host := fineLatticeEmbedding hL j i.1 i.2 g.cell_pos g.cell_size hk hproper hwidth hthick z
      inducedHaloUniquenessFailure halo host R p σ fixed ≤ (1 / (2 : ℝ)^512) ^ ((2 * J + 1)^2)) :
    g.GridUniformFineHaloFailure hL hk hproper j s R h J p σ := by
  rintro ⟨B, v⟩ z fixed
  let C := gridCellArcs j hk hproper g.cell_pos g.cell_size (B,v)
  let halo := gridFineHaloEmbedding hL j B v g.cell_pos g.cell_size hk hproper z
  let host := fineLatticeEmbedding hL j B v g.cell_pos g.cell_size hk hproper hwidth hthick z
  let inside := (· ∈ Set.range halo.edge)
  let lift : {f // inside f} ↪ BoxEdge (slabKind j) C := ⟨Subtype.val, Subtype.val_injective⟩
  let bad (x : Finset {f // inside f} × Finset {f // inside f}) :=
    g.fineSiteHaloFailure hk hproper v hL z R x.1 x.2
  have hins : ∀ e, host.edge e ∈ Set.range halo.edge :=
    fineLatticeEmbedding_edge_mem_halo hL j B v g.cell_pos g.cell_size hk hproper hwidth hthick z
  have hcompare : ∀ x, bad x → haloLocalUniquenessFailure halo host R x.1 x.2 := by
    intro x fail unique
    exact fail (g.fineSiteLocalGood_of_latticeUniqueness hk hproper v hL hwidth hthick z
      hh hhR hR (x.1.map lift, x.2.map lift) unique)
  let edgeFintype : Fintype {f // inside f} := Set.fintypeRange halo.edge
  have localBound := (haloEventMass_le_uniquenessFailure halo host R hp hσ hins fixed edgeFintype bad hcompare).trans
    (bound (B,v) z fixed)
  dsimp only [inducedHaloPairEventMass, edgeFintype, inside, halo, bad] at localBound ⊢
  exact localBound

end
end PaperA.NativeCellGap.MacroScanGeometry
-/
-- P1 END PaperA.SlabFineHaloComparison

-- P1 SOURCE PaperA.SlabFineScaleChoice block
/-
module

public import PaperA.SlabSeamConnectorProbability
public import PaperA.SlabMacroScanGeometry

/-! Fix the macroscopic cell size before the period. The same thinning
error controls the fine boundary probability and the reserved connections. -/

@[expose] public section
namespace PaperA.NativeCellGap

noncomputable section
open PaperA.FK

/-- Choose the cell width using the manuscript's actual row trimming,
connector budget, and common primitive error. -/
theorem exists_balanced_cell_scale_for_seams (s R h : ℕ) (hh : 0 < h) (ζ : ℝ) (hζ : 0 < ζ) :
    ∃ ℓ₀ : ℕ, ∀ ell ≥ ℓ₀,
      2 * s + 3 ≤ ell ∧ 2 * connectorBandWidth s R h < ell ∧
      32 * finePortTrim s R h ≤ finePortRowCount ell s h ∧ 2 ≤ finePortRowCount ell s h ∧
      2 * (1 / 2 : ℝ) ^ (10 * finePortRowCount ell s h) ≤ ((160 : ℝ)⁻¹)^2 ∧
      seamBridgeFailure ell s R h ζ ≤ ((160 : ℝ)⁻¹)^2 := by
  have hD : 0 < portSeparationBudget R h := by unfold portSeparationBudget; omega
  obtain ⟨ℓ₀, hℓ₀⟩ := exists_cell_size_for_macro_errors s R h
    (finePortTrim s R h) (portSeparationBudget R h) hh hD ζ hζ
  refine ⟨ℓ₀, fun ell hlarge => ?_⟩
  obtain ⟨hwide, htrim, htwo, herrors⟩ := hℓ₀ ell hlarge
  have hcell := (le_max_left _ _).trans herrors
  have hseam := (le_max_right _ _).trans herrors
  refine ⟨by omega, by unfold connectorBandWidth; omega, htrim, htwo, ?_, hseam⟩
  rw [one_div, inv_pow, ← div_eq_mul_inv]
  exact hcell

/-- After the cell width, thickness, and decay are fixed, every sufficiently
large integer period admits the original logarithmic macro scan. -/
theorem eventually_logarithmicMacroGeometry (ell k : ℕ) (hℓ : 0 < ell) (c : ℝ) (hc : 0 < c) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀,
      let r := ⌈(4 / c) * Real.log (L : ℝ)⌉₊
      Nonempty (MacroScanGeometry L ell r) ∧ 7 ≤ L ∧ 2 * k ≤ L ∧ 20 ≤ r := by
  let spacing := 1000 * (3 * (ell + 1) + ell + 1)
  obtain ⟨L₁, hL₁⟩ := exists_logarithmicMesh_sizes c hc spacing
  refine ⟨max L₁ (max 7 (max (2 * k) (ell ^ 2))), fun L hL => ?_⟩
  have hl := (le_max_left L₁ _).trans hL
  have hb := (le_max_right L₁ _).trans hL
  have hL₇ := (le_max_left 7 _).trans hb
  have hk := (le_max_left (2 * k) _).trans ((le_max_right 7 _).trans hb)
  have hsize := (le_max_right (2 * k) (ell ^ 2)).trans ((le_max_right 7 _).trans hb)
  obtain ⟨hr, hshort⟩ := hL₁ L hl
  dsimp only
  have hr₂₀ := (le_max_left 20 spacing).trans hr
  exact ⟨⟨⟨hℓ, hsize, by omega, hshort, (le_max_right 20 spacing).trans hr⟩⟩, hL₇, hk, hr₂₀⟩

end
end PaperA.NativeCellGap
-/
-- P1 END PaperA.SlabFineScaleChoice

-- P1 SOURCE PaperA.SlabScanMacroWindows block
/-
module

public import PaperA.SlabBalancedCutLifts
public import PaperA.SlabMacroRectangle

/-! The paper's junction and corridor windows have enough lifted macro
centres in each direction. The margin also contains the full macro marks
in the padded arc of the original physical scan. -/

@[expose] public section
namespace PaperA.NativeCellGap

noncomputable section
open scoped Classical Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid PaperA.SlabNetworkFilms

variable {L ell : ℕ}

def scanJunctionHalfWidth (r : ℕ) : ℕ := (r / 10) / 2

def scanWindowLo (c r : ℕ) : ℕ := c - scanJunctionHalfWidth r

/-- The extra longitudinal span is zero for a junction window and one
coarse gap for the long side of a corridor. -/
def scanWindowHi (c r span : ℕ) : ℕ := c + span + scanJunctionHalfWidth r

theorem scanJunctionHalfWidth_eq_div (r : ℕ) : scanJunctionHalfWidth r = r / 20 := by
  rw [scanJunctionHalfWidth, Nat.div_div_eq_div_mul]

theorem scanJunction_radius_budget (r R ell : ℕ) (h : 1000 * (R + ell + 1) ≤ r) :
    scanJunctionHalfWidth r + R ≤ r / 10 := by
  have hr : 2 * R ≤ r / 10 := (Nat.le_div_iff_mul_le (by decide : 0 < 10)).mpr (by omega)
  have hdiv := Nat.div_mul_le_self (r / 10) 2
  unfold scanJunctionHalfWidth
  omega

/-- The manuscript's numerical lower and upper bounds on the number of
macro centres in any junction or corridor window. -/
theorem balancedWindowCount_scan_bounds (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L)
    (r lo hi : ℕ) (hr : 1000 * (ell + 1) ≤ r)
    (hmin : lo + 2 * scanJunctionHalfWidth r ≤ hi) (hmax : hi ≤ lo + 3 * r) :
    let N := balancedWindowCount hℓ hsize lo hi
    0 < N ∧ (r : ℝ) / (100 * ell) ≤ N ∧ (N : ℝ) ≤ 10 * r / ell := by
  let N := balancedWindowCount hℓ hsize lo hi
  let b := scanJunctionHalfWidth r
  have hN := balancedWindowCount_bounds hℓ hsize lo hi (by omega)
  change hi + 1 ≤ lo + ell + N * (ell + 1) ∧ lo + N * ell ≤ hi + 1 + ell at hN
  have hx : r ≤ 20 * b + 19 := by
    have hm := Nat.mod_add_div r 20
    have hrmod := Nat.mod_lt r (by decide : 0 < 20)
    dsimp [b]
    rw [scanJunctionHalfWidth_eq_div]
    omega
  have hlen : 2 * b + 1 ≤ ell + N * (ell + 1) := by
    change lo + 2 * b ≤ hi at hmin
    omega
  have hpos : 0 < N := by
    by_contra! h
    have he : N = 0 := by omega
    rw [he, zero_mul, add_zero] at hlen
    omega
  have hbound : ell + N * (ell + 1) ≤ 3 * (N * ell) := by
    have h₁ : ell ≤ N * ell := Nat.le_mul_of_pos_left _ hpos
    have h₂ : N * (ell + 1) ≤ N * (2 * ell) := Nat.mul_le_mul_left N (by omega)
    exact (Nat.add_le_add h₁ h₂).trans (by ring_nf; exact le_rfl)
  have hmul := Nat.mul_pos hpos hℓ
  have hlo : r ≤ 100 * (N * ell) := by
    have h := hlen.trans hbound
    omega
  have hhi : N * ell ≤ 10 * r := by omega
  refine ⟨hpos, ?_, ?_⟩
  · have hn : (0 : ℝ) < ell := by exact_mod_cast hℓ
    apply (div_le_iff₀ (by positivity)).mpr
    exact_mod_cast (show r ≤ N * (100 * ell) from by simpa only [Nat.mul_left_comm 100] using hlo)
  · have hn : (0 : ℝ) < ell := by exact_mod_cast hℓ
    apply (le_div_iff₀ hn).mpr
    exact_mod_cast hhi

theorem scan_lifted_window_counts (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L)
    (r c span : ℕ) (hL : 6 * r < L) (hr : 1000 * (ell + 1) ≤ r)
    (hc : r / 10 ≤ c) (hspan : span ≤ 2 * r) :
    let N := balancedWindowCount hℓ hsize (scanWindowLo c r) (scanWindowHi c r span)
    0 < N ∧ N ≤ L / ell ∧ (r : ℝ) / (100 * ell) ≤ N ∧ (N : ℝ) ≤ 10 * r / ell := by
  have hb : 2 * scanJunctionHalfWidth r ≤ r := by
    have h := (Nat.div_mul_le_self (r / 10) 2).trans (Nat.div_le_self r 10)
    simpa only [scanJunctionHalfWidth, Nat.mul_comm] using h
  have hc' : scanJunctionHalfWidth r ≤ c :=
    (Nat.div_le_self (r / 10) 2).trans hc
  have hlo : scanWindowLo c r + 2 * scanJunctionHalfWidth r ≤ scanWindowHi c r span := by
    unfold scanWindowLo scanWindowHi
    omega
  have hhi : scanWindowHi c r span ≤ scanWindowLo c r + 3 * r := by
    unfold scanWindowLo scanWindowHi
    omega
  have hperiod : scanWindowHi c r span < scanWindowLo c r + L := by omega
  obtain ⟨hp, hlow, hhigh⟩ := balancedWindowCount_scan_bounds hℓ hsize r _ _ hr hlo hhi
  exact ⟨hp, balancedWindowCount_le_period hℓ hsize _ _ hperiod, hlow, hhigh⟩

variable [NeZero L]

/-- Every point within radius `R` of a centre with the corresponding
two-sided margin lies in the same physical arc. -/
theorem arc_contains_of_near_lift (A : Arc L) (start center R : ℕ)
    (ha : A.start = (start : Fin L)) (hl : start + R ≤ center) (hr : center + R ≤ start + A.width)
    {v : Fin L} (hv : withinCyclicRadius R (center : Fin L) v) : A.contains v := by
  let t := center - start
  have ht : start + t = center := by omega
  have he : A.start + (t : Fin L) = (center : Fin L) := by rw [ha, ← Nat.cast_add, ht]
  rcases hv with hf | hb
  · let d := (v - (center : Fin L)).val
    have hsum : v - A.start = ((t + d : ℕ) : Fin L) := by
      rw [Nat.cast_add, Fin.cast_val_eq_self, ← he]
      abel
    change (v - A.start).val ≤ A.width
    rw [hsum, Fin.val_natCast]
    have hd : d ≤ R := hf
    exact (Nat.mod_le _ _).trans (by omega)
  · let d := ((center : Fin L) - v).val
    have hd : d ≤ R := hb
    have hdt : d ≤ t := by omega
    have he' : ((t - d : ℕ) : Fin L) + ((center : Fin L) - v) = (t : Fin L) := by
      conv_lhs => arg 2; rw [← Fin.cast_val_eq_self ((center : Fin L) - v)]
      rw [← Nat.cast_add, Nat.sub_add_cancel hdt]
    have hsub : v - A.start = ((t - d : ℕ) : Fin L) := by
      calc
        _ = (t : Fin L) - ((center : Fin L) - v) := by rw [← he]; abel
        _ = _ := by rw [← he', add_sub_cancel_right]
    change (v - A.start).val ≤ A.width
    rw [hsub, Fin.val_natCast]
    exact (Nat.mod_le _ _).trans (by omega)

theorem paddedScanArc_contains_mark (A : Arc L) (r c span R : ℕ)
    (hc : r / 10 ≤ c) (hmargin : scanJunctionHalfWidth r + R ≤ r / 10)
    (hstart : A.start = ((c - r / 10 : ℕ) : Fin L))
    (hwidth : A.width = span + 2 * (r / 10)) {z : ℕ}
    (hpos : scanWindowLo c r ≤ z ∧ z ≤ scanWindowHi c r span)
    {v : Fin L} (hv : withinCyclicRadius R (z : Fin L) v) : A.contains v := by
  apply arc_contains_of_near_lift A (c - r / 10) z R hstart _ _ hv
  · unfold scanWindowLo at hpos
    omega
  · unfold scanWindowHi at hpos
    omega

end
end PaperA.NativeCellGap
-/
-- P1 END PaperA.SlabScanMacroWindows

-- P1 SOURCE PaperA.SlabSeamCorridors block
/-
module

public import PaperA.SlabCellSeamGeometry

/-! Deterministic disjointness of the horizontal and vertical connector
corridors of the balanced cell tiling, including the periodic interfaces. -/

@[expose] public section
namespace PaperA.NativeCellGap

noncomputable section
open scoped Classical Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid

variable {L ell : ℕ} [NeZero L]

/-- A lift of the band of width `W` on each side of the positive seam. -/
def seamBand (W : ℕ) (i : Fin (L / ell)) : Set (Fin L) :=
  {v | ∃ z : ℕ, balancedCut L ell (i.val + 1) - W ≤ z ∧
    z ≤ balancedCut L ell (i.val + 1) + W ∧ (z : Fin L) = v}

/-- The portion of the cell strictly farther than `W` from both of its cuts. -/
def trimmedCellInterior (W : ℕ) (i : Fin (L / ell)) : Set (Fin L) :=
  {v | balancedCut L ell i.val + W < v.val ∧ v.val + W < balancedCut L ell (i.val + 1)}

omit [NeZero L] in
theorem balancedCut_gap_le (hℓ : 0 < ell) {a b : ℕ} (hab : a < b) :
    balancedCut L ell a + ell ≤ balancedCut L ell b := by
  have ha : balancedCut L ell a + ell ≤ balancedCut L ell (a + 1) := by
    rw [balancedCut_succ]
    split <;> omega
  exact ha.trans ((balancedCut_strictMono L ell hℓ).monotone (Nat.succ_le_of_lt hab))

omit [NeZero L] in
private theorem mod_injective_on_seam_lifts (W : ℕ) (hWL : W < L) {x y : ℕ}
    (hx : W < x ∧ x ≤ L + W) (hy : W < y ∧ y ≤ L + W) (he : x % L = y % L) : x = y := by
  have hwrap (t : ℕ) (h : L ≤ t) (ht : t ≤ L + W) : t % L = t - L := by
    conv_lhs => rw [show t = L + (t - L) by omega]
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : t - L < L)]
  by_cases hx' : x < L <;> by_cases hy' : y < L
  · rwa [Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt hy'] at he
  · rw [Nat.mod_eq_of_lt hx', hwrap y (by omega) hy.2] at he
    omega
  · rw [hwrap x (by omega) hx.2, Nat.mod_eq_of_lt hy'] at he
    omega
  · rw [hwrap x (by omega) hx.2, hwrap y (by omega) hy.2] at he
    omega

omit [NeZero L] in
private theorem seamLift_bounds (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L) (W : ℕ) (hW : 2 * W < ell)
    (i : Fin (L / ell)) {z : ℕ} (h₁ : balancedCut L ell (i.val + 1) - W ≤ z)
    (h₂ : z ≤ balancedCut L ell (i.val + 1) + W) : W < z ∧ z ≤ L + W := by
  have hc := (balancedCut_cell_bounds hℓ hsize i).2
  have he := balancedCut_gap_le (L := L) hℓ (show 0 < i.val + 1 by omega)
  have hzero : balancedCut L ell 0 = 0 := by simp [balancedCut]
  rw [hzero, zero_add] at he
  exact ⟨by omega, h₂.trans (Nat.add_le_add_right hc _)⟩

theorem seamBand_disjoint (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L) (W : ℕ) (hW : 2 * W < ell) :
    Pairwise fun i j : Fin (L / ell) => Disjoint (seamBand W i) (seamBand W j) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro v hi hj
  obtain ⟨x, hix, hix', hvx⟩ := hi
  obtain ⟨y, hjy, hjy', hvy⟩ := hj
  have hx := seamLift_bounds hℓ hsize W hW i hix hix'
  have hy := seamLift_bounds hℓ hsize W hW j hjy hjy'
  have hWL : W < L := by
    have hc := (balancedCut_cell_bounds hℓ hsize i).2
    have hg := balancedCut_gap_le (L := L) hℓ (show 0 < i.val + 1 by omega)
    omega
  have hm := congrArg (fun u : Fin L => u.val) (hvx.trans hvy.symm)
  rw [Fin.val_natCast, Fin.val_natCast] at hm
  have he := mod_injective_on_seam_lifts W hWL hx hy hm
  rcases lt_or_gt_of_ne (Fin.val_injective.ne hij) with h | h
  · have hg : balancedCut L ell (i.val + 1) + ell ≤ balancedCut L ell (j.val + 1) :=
      balancedCut_gap_le (L := L) hℓ (Nat.succ_lt_succ h)
    omega
  · have hg : balancedCut L ell (j.val + 1) + ell ≤ balancedCut L ell (i.val + 1) :=
      balancedCut_gap_le (L := L) hℓ (Nat.succ_lt_succ h)
    omega

theorem seamBand_disjoint_trimmedCell (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L) (W : ℕ) (hW : 2 * W < ell)
    (i j : Fin (L / ell)) : Disjoint (seamBand W i) (trimmedCellInterior W j) := by
  apply Set.disjoint_left.mpr
  intro v hi hj
  obtain ⟨x, hix, hix', hvx⟩ := hi
  have hx := seamLift_bounds hℓ hsize W hW i hix hix'
  have hj' : balancedCut L ell j.val + W < v.val ∧ v.val + W < balancedCut L ell (j.val + 1) := hj
  have hLt := v.isLt
  have hy : W < v.val ∧ v.val ≤ L + W := by omega
  have hm := congrArg (fun u : Fin L => u.val) hvx
  rw [Fin.val_natCast] at hm
  have he := mod_injective_on_seam_lifts W (by omega) hx hy
    (hm.trans (Nat.mod_eq_of_lt v.isLt).symm)
  let C := (balancedCut_strictMono L ell hℓ).monotone
  by_cases h : i.val < j.val
  · have hc : balancedCut L ell (i.val + 1) ≤ balancedCut L ell j.val := C (Nat.succ_le_of_lt h)
    omega
  · have hc : balancedCut L ell (j.val + 1) ≤ balancedCut L ell (i.val + 1) := C (by omega)
    omega

theorem trimmedCellInterior_disjoint (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L) (W : ℕ) :
    Pairwise fun i j : Fin (L / ell) => Disjoint (trimmedCellInterior W i) (trimmedCellInterior W j) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro v hi hj
  have hm (a : Fin (L / ell)) (ha : v ∈ trimmedCellInterior W a) :
      (balancedArc hℓ hsize a).contains v := by
    apply (balancedArc_contains_iff hℓ hsize a v).mpr
    change balancedCut L ell a.val + W < v.val ∧ v.val + W < balancedCut L ell (a.val + 1) at ha
    omega
  exact hij (balancedArc_eq_of_contains hℓ hsize (hm i hi) (hm j hj))

/-- The seam band meets only its two endpoint intervals, with the right
interval at the origin for the closing seam. -/
theorem seamBand_in_adjacentCells (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L) (W : ℕ) (hW : W < ell)
    (i : Fin (L / ell)) {v : Fin L} (hv : v ∈ seamBand W i) :
    (balancedArc hℓ hsize i).contains v ∨ (balancedArc hℓ hsize (nextBalancedCell i)).contains v := by
  obtain ⟨z, hz₁, hz₂, rfl⟩ := hv
  have hc := (balancedCut_cell_bounds hℓ hsize i).2
  have hwidth : balancedCut L ell i.val + ell ≤ balancedCut L ell (i.val + 1) :=
    balancedCut_gap_le hℓ (Nat.lt_succ_self _)
  by_cases h : z < balancedCut L ell (i.val + 1)
  · left
    apply (balancedArc_contains_iff hℓ hsize i _).mpr
    rw [Fin.val_natCast, Nat.mod_eq_of_lt (h.trans_le hc)]
    exact ⟨by omega, h⟩
  · right
    let j := nextBalancedCell i
    have hnext : balancedCut L ell j.val + ell ≤ balancedCut L ell (j.val + 1) :=
      balancedCut_gap_le hℓ (Nat.lt_succ_self _)
    have hjL := (balancedCut_cell_bounds hℓ hsize j).2
    apply (balancedArc_contains_iff hℓ hsize j _).mpr
    rw [Fin.val_natCast]
    by_cases hw : i.val + 1 < L / ell
    · have he : j.val = i.val + 1 := Nat.mod_eq_of_lt hw
      rw [he] at hnext ⊢
      rw [he] at hjL
      rw [Nat.mod_eq_of_lt (by omega : z < L)]
      omega
    · have hend : i.val + 1 = L / ell := by have hi := i.isLt; omega
      have hcut : balancedCut L ell (i.val + 1) = L := by
        rw [hend, balancedCut_end L ell hℓ hsize]
      have hj : j.val = 0 := by
        change (i.val + 1) % (L / ell) = 0
        rw [hend, Nat.mod_self]
      have hjzero : balancedCut L ell j.val = 0 := by rw [hj]; simp [balancedCut]
      have hzL : z = L + (z - L) := by omega
      rw [hzL, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : z - L < L), hjzero]
      omega

theorem trimmedCellInterior_in_cell (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L) (W : ℕ)
    (i : Fin (L / ell)) {v : Fin L} (hv : v ∈ trimmedCellInterior W i) :
    (balancedArc hℓ hsize i).contains v := by
  apply (balancedArc_contains_iff hℓ hsize i v).mpr
  change balancedCut L ell i.val + W < v.val ∧ v.val + W < balancedCut L ell (i.val + 1) at hv
  omega

/-- Each key consists of a direction, a seam index, and the index of the
other tangent interval. The two directions use different thin bands. -/
def seamCorridor (frame : Equiv.Perm Axis) (W : ℕ) (key : Bool × Fin (L / ell) × Fin (L / ell)) : Set (Vertex L) :=
  match key with
  | (false, i, j) => {v | v (frame 0) ∈ seamBand W i ∧ v (frame 1) ∈ trimmedCellInterior W j}
  | (true, i, j) => {v | v (frame 1) ∈ seamBand W i ∧ v (frame 0) ∈ trimmedCellInterior W j}

/-- Distinct interfaces, including different orientations and the closing
interfaces, have disjoint physical corridor sets. -/
theorem seamCorridor_disjoint (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L) (W : ℕ) (hW : 2 * W < ell)
    (frame : Equiv.Perm Axis) :
    Pairwise fun i j : Bool × Fin (L / ell) × Fin (L / ell) =>
      Disjoint (seamCorridor (L := L) (ell := ell) frame W i) (seamCorridor frame W j) := by
  rintro ⟨d, i, j⟩ ⟨e, i', j'⟩ hkey
  apply Set.disjoint_left.mpr
  intro v hv hv'
  cases d <;> cases e
  · by_cases hi : i = i'
    · subst i'
      have hj : j ≠ j' := fun hj => hkey (by rw [hj])
      exact Set.disjoint_left.mp (trimmedCellInterior_disjoint hℓ hsize W hj) hv.2 hv'.2
    · exact Set.disjoint_left.mp (seamBand_disjoint hℓ hsize W hW hi) hv.1 hv'.1
  · exact Set.disjoint_left.mp (seamBand_disjoint_trimmedCell hℓ hsize W hW i j') hv.1 hv'.2
  · exact Set.disjoint_left.mp (seamBand_disjoint_trimmedCell hℓ hsize W hW i j') hv.1 hv'.2
  · by_cases hi : i = i'
    · subst i'
      have hj : j ≠ j' := fun hj => hkey (by rw [hj])
      exact Set.disjoint_left.mp (trimmedCellInterior_disjoint hℓ hsize W hj) hv.2 hv'.2
    · exact Set.disjoint_left.mp (seamBand_disjoint hℓ hsize W hW hi) hv.1 hv'.1

end
end PaperA.NativeCellGap
-/
-- P1 END PaperA.SlabSeamCorridors
