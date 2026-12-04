module

public import PaperA.RelayPaperColdEstimates
public import PaperA.RelayTubeProbability

/-!
# K.2 · Winding weight in a tube

Paper label: relay:lem:tube.

Checked Lean declarations:
- `PaperA.FK.windingWeight_ge_of_tube_events`
- `PaperA.Relay.Tube.relay_tube_weight_at_homological_rate_of_strict_cold_coupling`

The following Lean source blocks belong to this result. The build restores each
block to its original module so that shared imports and private declarations
retain their original scope.
-/

-- P1 SOURCE PaperA.FKExteriorConditioning block
/-
module

public import PaperA.FKSubgraph

/-! The restriction comparison also holds conditionally on each exterior
configuration. Forced exterior bonds express that conditioning directly. -/

@[expose] public section
namespace PaperA.FK
noncomputable section
open scoped BigOperators Classical

variable {V E W F : Type*} [Fintype V] [Fintype E] [Fintype W] [Fintype F]
variable {G : Graph V E} {H : Graph W F}

/-- Agreement with a specified exterior configuration. Interior edges are free. -/
def Graph.Embedding.agreesOutside (i : G.Embedding H) (outside ω : Finset F) : Prop :=
  ∀ f ∉ Set.range i.edge, f ∈ ω ↔ f ∈ outside

/-- Retain all interior probabilities and pin the exterior edges. -/
def Graph.Embedding.exteriorParameter (i : G.Embedding H) (p : F → ℝ)
    (outside : Finset F) (f : F) : ℝ :=
  if f ∈ Set.range i.edge then p f else if f ∈ outside then 1 else 0

omit [Fintype V] [Fintype W] [Fintype F] in
theorem Graph.Embedding.exteriorParameter_admissible (i : G.Embedding H)
    {p : F → ℝ} (hp : admissible p) (outside : Finset F) :
    admissible (i.exteriorParameter p outside) := by
  intro f
  by_cases hf : f ∈ Set.range i.edge
  · simpa [Graph.Embedding.exteriorParameter, hf] using hp f
  · by_cases ho : f ∈ outside <;> simp [Graph.Embedding.exteriorParameter, hf, ho]

private def exteriorFactor (i : G.Embedding H) (p : F → ℝ) (outside : Finset F) : ℝ :=
  ∏ f, if f ∈ Set.range i.edge then 1 else bondFactor p outside f

omit [Fintype V] [Fintype W] in
private theorem exterior_weight (i : G.Embedding H) (p : F → ℝ) (outside ω : Finset F) :
    (if i.agreesOutside outside ω then weight H p ω else 0) =
      exteriorFactor i p outside * weight H (i.exteriorParameter p outside) ω := by
  by_cases h : i.agreesOutside outside ω
  · rw [ite_eq_left h, exteriorFactor, weight, weight, ← mul_left_comm, ← Finset.prod_mul_distrib]
    apply congrArg ((2 : ℝ) ^ clusters H ω * ·)
    apply Finset.prod_congr rfl
    intro f _
    by_cases hf : f ∈ Set.range i.edge
    · simp [bondFactor, Graph.Embedding.exteriorParameter, hf]
    · have he := h f hf
      by_cases ho : f ∈ outside
      · simp [bondFactor, Graph.Embedding.exteriorParameter, hf, ho, he.mpr ho]
      · have hn : f ∉ ω := fun hω => ho (he.mp hω)
        simp [bondFactor, Graph.Embedding.exteriorParameter, hf, ho, hn]
  · rw [ite_eq_right h]
    obtain ⟨f, hf, hne⟩ : ∃ f ∉ Set.range i.edge, ¬ (f ∈ ω ↔ f ∈ outside) := by
      by_contra! hn
      exact h (fun f hf => hn f hf)
    have hz : bondFactor (i.exteriorParameter p outside) ω f = 0 := by
      by_cases ho : f ∈ outside <;> by_cases hw : f ∈ ω <;>
        simp [bondFactor, Graph.Embedding.exteriorParameter, hf, ho, hw] at hne ⊢
    rw [weight, Finset.prod_eq_zero (Finset.mem_univ f) hz, mul_zero, mul_zero]

omit [Fintype V] [Fintype W] in
/-- Conditioning the ordinary FK law on any fixed exterior configuration
is exactly the FK law with the corresponding exterior parameters pinned. -/
theorem graphEvent_cond_exterior_eq (i : G.Embedding H) {p : F → ℝ}
    (hp : ∀ f, 0 < p f ∧ p f < 1) (outside : Finset F) (A : Finset F → Prop) :
    graphEvent H p (fun ω => i.agreesOutside outside ω ∧ A ω) /
        graphEvent H p (i.agreesOutside outside) =
      graphEvent H (i.exteriorParameter p outside) A := by
  let q := i.exteriorParameter p outside
  have hpₐ : admissible p := fun f => ⟨(hp f).1.le, (hp f).2.le⟩
  have hqₐ : admissible q := i.exteriorParameter_admissible hpₐ outside
  have hZp := partition_pos H hpₐ
  have hZq := partition_pos H hqₐ
  have hFactor : 0 < exteriorFactor i p outside := by
    apply Finset.prod_pos
    intro f _
    by_cases hf : f ∈ Set.range i.edge
    · simp [hf]
    · rw [ite_eq_right hf]
      unfold bondFactor
      split
      · exact (hp f).1
      · exact sub_pos.mpr (hp f).2
  let scale := exteriorFactor i p outside * partition H q / partition H p
  have hScale : 0 < scale := div_pos (mul_pos hFactor hZq) hZp
  have hpoint (ω : Finset F) :
      (if i.agreesOutside outside ω then graphLaw H p ω else 0) = scale * graphLaw H q ω := by
    have h := exterior_weight i p outside ω
    calc
      _ = (if i.agreesOutside outside ω then weight H p ω else 0) / partition H p := by
        by_cases hω : i.agreesOutside outside ω <;> simp [graphLaw, hω]
      _ = _ := by
        rw [h]
        change exteriorFactor i p outside * weight H q ω / partition H p =
          (exteriorFactor i p outside * partition H q / partition H p) *
            (weight H q ω / partition H q)
        field_simp [hZp.ne', hZq.ne']
  have hmass (B : Finset F → Prop) :
      graphEvent H p (fun ω => i.agreesOutside outside ω ∧ B ω) = scale * graphEvent H q B := by
    unfold graphEvent
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ω _
    by_cases hb : B ω
    · simpa only [hb, and_true, ite_true] using hpoint ω
    · simp [hb]
  have hden : graphEvent H p (i.agreesOutside outside) = scale := by
    simpa only [and_true, graphEvent, ite_true, graphLaw_sum H hqₐ, mul_one] using hmass (fun _ => True)
  rw [hmass, hden, mul_div_cancel_left₀ _ hScale.ne']

/-- Uniform version of the subgraph restriction comparison for each
exterior configuration with positive FK probability. -/
theorem graphEvent_restrict_cond_exterior_ge (i : G.Embedding H) {p : F → ℝ}
    (hp : ∀ f, 0 < p f ∧ p f < 1) (outside : Finset F) (B : Finset E → Prop)
    (hB : ∀ a b, a ⊆ b → B a → B b) :
    graphEvent G (p ∘ i.edge) B ≤
      graphEvent H p (fun ω => i.agreesOutside outside ω ∧ B (i.restrict ω)) /
        graphEvent H p (i.agreesOutside outside) := by
  rw [graphEvent_cond_exterior_eq i hp outside (fun ω => B (i.restrict ω))]
  have hpₐ : admissible p := fun f => ⟨(hp f).1.le, (hp f).2.le⟩
  have hi : i.exteriorParameter p outside ∘ i.edge = p ∘ i.edge := by
    funext e
    have he : i.edge e ∈ Set.range i.edge := ⟨e, rfl⟩
    simp [Graph.Embedding.exteriorParameter, he]
  rw [← hi]
  exact graphEvent_restrict_ge i (i.exteriorParameter_admissible hpₐ outside) B hB

end
end PaperA.FK
-/
-- P1 END PaperA.FKExteriorConditioning

-- P1 SOURCE PaperA.FKFiniteSprinkling block
/-
module

public import PaperA.FKSubgraph
public import PaperA.FKAffineJoint

/-! Appendix I's finite sprinkling comparison (sharp:eq:finite-sprinkling).
We compare the point weights of the independently sprinkled field to the
upper FK weights by single-edge insertions, then apply finite Holley. -/

@[expose] public section
namespace PaperA.FK
noncomputable section
open scoped BigOperators Classical

variable {V E : Type*} [Fintype V] [Fintype E] (G : Graph V E)

/-- The point law of an FK configuration union independent Bernoulli edges. -/
def sprinkledPoint (p σ : ℝ) (ω : Finset E) : ℝ :=
  ∑ η, graphLaw G (fun _ => p) η * bernoulliUnionMass σ η ω

/-- Probability of the event on the union of the two independent fields. -/
def sprinkledEvent (p σ : ℝ) (B : Finset E → Prop) : ℝ :=
  ∑ ω, if B ω then sprinkledPoint G p σ ω else 0

omit [Fintype V] in
/-- Integrating an observable of the union under the independent product law. -/
theorem sprinkledPoint_weighted_sum (p σ : ℝ) (f : Finset E → ℝ) :
    (∑ ω, sprinkledPoint G p σ ω * f ω) =
      ∑ η, ∑ γ, graphLaw G (fun _ => p) η * bernoulliMass σ γ * f (η ∪ γ) := by
  unfold sprinkledPoint bernoulliUnionMass
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro η _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro γ _
  simp only [mul_ite, ite_mul, mul_zero, zero_mul]
  have h (ω : Finset E) :
      (if η ∪ γ = ω then graphLaw G (fun _ => p) η * bernoulliMass σ γ * f ω else 0) =
      if ω = η ∪ γ then graphLaw G (fun _ => p) η * bernoulliMass σ γ * f (η ∪ γ) else 0 := by
    by_cases he : ω = η ∪ γ
    · subst ω
      simp
    · simp [he, Ne.symm he]
  simp_rw [h]
  simp

omit [Fintype V] in
theorem sprinkledEvent_eq_independent (p σ : ℝ) (B : Finset E → Prop) :
    sprinkledEvent G p σ B =
      ∑ η, ∑ γ, if B (η ∪ γ) then graphLaw G (fun _ => p) η * bernoulliMass σ γ else 0 := by
  simpa only [mul_ite, mul_one, mul_zero, sprinkledEvent] using
    sprinkledPoint_weighted_sum G p σ (fun ω => if B ω then 1 else 0)

omit [Fintype V] in
theorem sprinkledPoint_sum {p σ : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (hσ : 0 < σ) :
    ∑ ω, sprinkledPoint G p σ ω = 1 := by
  unfold sprinkledPoint
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, bernoulliUnionMass_sum σ hσ, mul_one]
  exact graphLaw_sum G (fun _ => hp)

omit [Fintype V] in
private theorem sprinkledPoint_nonneg {p σ : ℝ} (hp : 0 ≤ p ∧ p ≤ 1)
    (hσ : 0 ≤ σ ∧ σ ≤ 1) (ω : Finset E) : 0 ≤ sprinkledPoint G p σ ω := by
  apply Finset.sum_nonneg
  intro η _
  apply mul_nonneg (graphLaw_nonneg G (fun _ => hp) η)
  apply Finset.sum_nonneg
  intro γ _
  split
  · rw [bernoulliMass_eq_pow]
    exact mul_nonneg (pow_nonneg hσ.1 _) (pow_nonneg (sub_nonneg.mpr hσ.2) _)
  · exact le_rfl

omit [Fintype E] in
private theorem clusters_le_succ_insert (e : E) (η : Finset E) :
    clusters G η ≤ clusters G (insert e η) + 1 := by
  let eval : Bits V →ₗ[Bit] Bit :=
    LinearMap.proj (R := Bit) (φ := fun _ : V => Bit) (G.src e) -
      LinearMap.proj (R := Bit) (φ := fun _ : V => Bit) (G.dst e)
  let delta : spins G η →ₗ[Bit] Bit := eval.comp (spins G η).subtype
  have hker : LinearMap.ker delta ≃ₗ[Bit] spins G (insert e η) :=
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
  have hdim := delta.finrank_range_add_finrank_ker
  rw [hker.finrank_eq, spin_dimension, spin_dimension] at hdim
  have hle := (LinearMap.range delta).finrank_le
  rw [Module.finrank_self] at hle
  omega

private def oddsWeight (t : ℝ) (η : Finset E) : ℝ :=
  (2 : ℝ) ^ clusters G η * t ^ η.card

private def mixedTerm (a b : ℝ) (ω η : Finset E) : ℝ :=
  oddsWeight G a η * b ^ (ω.card - η.card)

private def mixedWeight (a b : ℝ) (ω : Finset E) : ℝ :=
  ∑ η ∈ ω.powerset, mixedTerm G a b ω η

omit [Fintype V] [Fintype E] in
private theorem mixedWeight_insert (a b : ℝ) (ω : Finset E) (e : E) (he : e ∉ ω) :
    mixedWeight G a b (insert e ω) =
      ∑ η ∈ ω.powerset,
        (b * mixedTerm G a b ω η +
          a * (2 : ℝ) ^ clusters G (insert e η) * a ^ η.card * b ^ (ω.card - η.card)) := by
  unfold mixedWeight
  have heη (η : Finset E) (hη : η ∈ ω.powerset) : e ∉ η :=
    fun h => he (Finset.mem_powerset.mp hη h)
  rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image, ← Finset.sum_add_distrib]
  · apply Finset.sum_congr rfl
    intro η hη
    have hcard := Finset.card_le_card (Finset.mem_powerset.mp hη)
    have hsub : ω.card + 1 - η.card = ω.card - η.card + 1 := by omega
    simp only [mixedTerm, oddsWeight, Finset.card_insert_of_notMem he,
      Finset.card_insert_of_notMem (heη η hη), Nat.add_sub_add_right, hsub, pow_succ]
    ring
  · intro η hη ζ hζ h
    have hh := congrArg (fun s : Finset E => s.erase e) h
    simpa [heη η hη, heη ζ hζ] using hh
  · refine Finset.disjoint_left.mpr fun η hη hi => ?_
    obtain ⟨ζ, _, rfl⟩ := Finset.mem_image.mp hi
    exact heη _ hη (Finset.mem_insert_self _ _)

omit [Fintype E] in
private theorem mixedWeight_insert_cross {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : a + 2 * b ≤ c) (ω : Finset E) (e : E) (he : e ∉ ω) :
    mixedWeight G a b (insert e ω) * oddsWeight G c ω ≤
      mixedWeight G a b ω * oddsWeight G c (insert e ω) := by
  rw [mixedWeight_insert G a b ω e he, mixedWeight, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro η hη
  have hsub := Finset.mem_powerset.mp hη
  have hs : insert e η ∩ ω = η := by
    ext f
    by_cases h : f = e
    · subst f
      have heη : e ∉ η := fun hf => he (hsub hf)
      simp [he, heη]
    · simpa [h] using fun hf : f ∈ η => hsub hf
  have hu : insert e η ∪ ω = insert e ω := by grind
  have hsuper := clusters_supermodular G (insert e η) ω
  rw [hs, hu] at hsuper
  have hpow : (2 : ℝ) ^ clusters G (insert e η) * 2 ^ clusters G ω ≤
      2 ^ clusters G η * 2 ^ clusters G (insert e ω) := by
    simp only [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hsuper
  have hclose : (2 : ℝ) ^ clusters G ω ≤ 2 * 2 ^ clusters G (insert e ω) := by
    rw [mul_comm, ← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (clusters_le_succ_insert G e ω)
  have hc₀ : 0 ≤ c := by linarith
  have A := mul_le_mul_of_nonneg_left hpow ha
  have B := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hclose (by positivity : 0 ≤ (2 : ℝ) ^ clusters G η)) hb
  have C := mul_le_mul_of_nonneg_right hc (by positivity :
    0 ≤ (2 : ℝ) ^ clusters G η * 2 ^ clusters G (insert e ω))
  have main :
      (b * (2 : ℝ) ^ clusters G η + a * 2 ^ clusters G (insert e η)) * 2 ^ clusters G ω ≤
        c * (2 ^ clusters G η * 2 ^ clusters G (insert e ω)) := by
    linarith only [A, B, C]
  have := mul_le_mul_of_nonneg_right main (by positivity :
    0 ≤ a ^ η.card * b ^ (ω.card - η.card) * c ^ ω.card)
  simpa only [mixedTerm, oddsWeight, Finset.card_insert_of_notMem he, pow_succ,
    add_mul, mul_add, mul_assoc, mul_comm, mul_left_comm] using this

omit [Fintype E] in
private theorem mixedRatio_antitone {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 < c) (hgap : a + 2 * b ≤ c) :
    Antitone (fun ω : Finset E => mixedWeight G a b ω / oddsWeight G c ω) := by
  have pos (ω : Finset E) : 0 < oddsWeight G c ω := by unfold oddsWeight; positivity
  intro x y hxy
  induction y using Finset.strongInduction with
  | H y ih =>
    by_cases heq : y = x
    · subst y
      exact le_rfl
    · have hne : (y \ x).Nonempty := Finset.sdiff_nonempty.mpr (fun hyx => heq (Finset.Subset.antisymm hyx hxy))
      obtain ⟨e, he⟩ := hne
      obtain ⟨hey, hex⟩ := Finset.mem_sdiff.mp he
      have hxy' : x ⊆ y.erase e := fun f hf => Finset.mem_erase.mpr ⟨fun h => hex (h ▸ hf), hxy hf⟩
      have hstep := mixedWeight_insert_cross G ha hb hgap (y.erase e) e (Finset.notMem_erase e y)
      rw [Finset.insert_erase hey] at hstep
      exact ((div_le_div_iff₀ (pos y) (pos (y.erase e))).mpr hstep).trans
        (ih _ (Finset.erase_ssubset hey) hxy')

private theorem odds_gap {p q σ : ℝ} (hp : 0 < p) (hq : q < 1)
    (hσ : 0 < σ) (hgap : 2 * σ ≤ q - p) :
    p / (1 - p) / (1 - σ) + 2 * (σ / (1 - σ)) ≤ q / (1 - q) := by
  have hp₁ : 0 < 1 - p := by linarith
  have hq₁ : 0 < 1 - q := by linarith
  have hσ₁ : 0 < 1 - σ := by linarith
  have hprod : (1 - p) * (2 - q) ≤ 2 := by
    calc
      _ ≤ 1 * (2 - q) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ ≤ _ := by linarith
  have hs := mul_le_mul_of_nonneg_left hprod hσ.le
  have key : σ * ((1 - p) * (2 - q)) ≤ q - p := by linarith
  field_simp [hp₁, hq₁, hσ₁]
  linarith only [key]

omit [Fintype V] in
private theorem weight_const_eq_scaled_odds {p : ℝ} (hp : p < 1) (η : Finset E) :
    weight G (fun _ => p) η = (1 - p) ^ Fintype.card E * oddsWeight G (p / (1 - p)) η := by
  have hcard : Fintype.card E - η.card + η.card = Fintype.card E :=
    Nat.sub_add_cancel (Finset.card_le_univ η)
  have heq : ∏ e, bondFactor (fun _ : E => p) η e =
      p ^ η.card * (1 - p) ^ (Fintype.card E - η.card) := by
    change bernoulliMass p η = _
    exact bernoulliMass_eq_pow p η
  have hpow := congrArg (fun n : ℕ => (1 - p) ^ n) hcard
  rw [pow_add] at hpow
  rw [weight, heq, oddsWeight, div_pow, ← hpow]
  field_simp [sub_ne_zero.mpr (Ne.symm (ne_of_lt hp))]

omit [Fintype V] in
private theorem sprinkledPoint_eq_scaled {p σ : ℝ} (hp : p < 1) (hσ : 0 < σ) (hσ₁ : σ < 1)
    (ω : Finset E) :
    sprinkledPoint G p σ ω =
      ((1 - p) ^ Fintype.card E / partition G (fun _ => p) * (1 - σ) ^ Fintype.card E) *
        mixedWeight G (p / (1 - p) / (1 - σ)) (σ / (1 - σ)) ω := by
  unfold sprinkledPoint mixedWeight
  rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ ω.powerset)]
  · apply Finset.sum_congr rfl
    intro η hη
    have hsub := Finset.mem_powerset.mp hη
    have hcard : Fintype.card E - ω.card + (ω.card - η.card) + η.card = Fintype.card E := by
      have h₁ : ω.card ≤ Fintype.card E := Finset.card_le_univ ω
      have h₂ := Finset.card_le_card hsub
      omega
    have hUnion : bernoulliUnionMass σ η ω = σ ^ (ω.card - η.card) *
        (1 - σ) ^ (Fintype.card E - ω.card) := by
      have h := coveringWeight_eq_pow_mul_unionMass σ η ω
      rw [coveringWeight, ite_eq_left hsub, bernoulliMass_eq_pow] at h
      apply mul_left_cancel₀ (pow_ne_zero η.card hσ.ne')
      rw [← h, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (Finset.card_le_card hsub)]
    have hσne : 1 - σ ≠ 0 := by linarith
    rw [graphLaw, weight_const_eq_scaled_odds G hp, hUnion, mixedTerm, oddsWeight, oddsWeight]
    simp only [div_pow]
    have hpow := congrArg (fun n : ℕ => (1 - σ) ^ n) hcard
    rw [pow_add, pow_add] at hpow
    rw [← hpow]
    field_simp [hσne]
  · intro η _ hη
    have hz : bernoulliUnionMass σ η ω = 0 := by
      apply Finset.sum_eq_zero
      intro γ _
      have h : η ∪ γ ≠ ω := fun he => hη (Finset.mem_powerset.mpr (he ▸ Finset.subset_union_left))
      simp [h]
    rw [hz, mul_zero]

omit [Fintype V] in
theorem graphLaw_const_pos {p : ℝ} (hp : 0 < p) (hp₁ : p < 1) (ω : Finset E) :
    0 < graphLaw G (fun _ => p) ω := by
  rw [graphLaw, weight_const_eq_scaled_odds G hp₁, oddsWeight]
  exact div_pos (by positivity) (partition_pos G (fun _ => ⟨hp.le, hp₁.le⟩))

omit [Fintype V] in
theorem sprinkledPoint_pos {p σ : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    (hσ : 0 < σ) (hσ₁ : σ < 1) (ω : Finset E) : 0 < sprinkledPoint G p σ ω := by
  unfold sprinkledPoint
  apply Finset.sum_pos'
  · intro η _
    apply mul_nonneg (graphLaw_nonneg G (fun _ => ⟨hp.le, hp₁.le⟩) η)
    apply Finset.sum_nonneg
    intro γ _
    split
    · rw [bernoulliMass_eq_pow]
      positivity
    · exact le_rfl
  · refine ⟨∅, Finset.mem_univ _, mul_pos (graphLaw_const_pos G hp hp₁ ∅) ?_⟩
    rw [bernoulliUnionMass]
    simp only [Finset.empty_union]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true, bernoulliMass_eq_pow]
    positivity

/-- Holley's cross inequality for the sprinkled and upper FK point laws. -/
theorem sprinkledPoint_cross {p q σ : ℝ} (hp : 0 < p) (hq : q < 1)
    (hσ : 0 < σ) (hgap : 2 * σ ≤ q - p) (x y : Finset E) :
    sprinkledPoint G p σ x * graphLaw G (fun _ => q) y ≤
      sprinkledPoint G p σ (x ∩ y) * graphLaw G (fun _ => q) (x ∪ y) := by
  have hp₁ : p < 1 := by linarith
  have hq₀ : 0 < q := by linarith
  have hσ₁ : σ < 1 := by linarith
  let a := p / (1 - p) / (1 - σ)
  let b := σ / (1 - σ)
  let c := q / (1 - q)
  let μ := sprinkledPoint G p σ
  let ν := graphLaw G (fun _ => q)
  have ha : 0 ≤ a := by
    change 0 ≤ p / (1 - p) / (1 - σ)
    positivity
  have hb : 0 ≤ b := by
    change 0 ≤ σ / (1 - σ)
    positivity
  have hc : 0 < c := by
    change 0 < q / (1 - q)
    positivity
  have hμ : 0 ≤ μ := sprinkledPoint_nonneg G ⟨hp.le, hp₁.le⟩ ⟨hσ.le, hσ₁.le⟩
  have hν : 0 ≤ ν := graphLaw_nonneg G (fun _ => ⟨hq₀.le, hq.le⟩)
  have hpos : ∀ ω, 0 < ν ω := graphLaw_const_pos G hq₀ hq
  have hanti : Antitone (fun ω => μ ω / ν ω) := by
    have hrel (ω : Finset E) : μ ω / ν ω =
        ((1 - p) ^ Fintype.card E / partition G (fun _ => p) * (1 - σ) ^ Fintype.card E /
            ((1 - q) ^ Fintype.card E / partition G (fun _ => q))) *
          (mixedWeight G a b ω / oddsWeight G c ω) := by
      dsimp only [μ, ν]
      rw [sprinkledPoint_eq_scaled G hp₁ hσ hσ₁, graphLaw, weight_const_eq_scaled_odds G hq]
      simp only [a, b, c, div_eq_mul_inv, mul_inv, mul_comm, mul_left_comm, mul_assoc]
    intro x y hxy
    change μ y / ν y ≤ μ x / ν x
    rw [hrel, hrel]
    apply mul_le_mul_of_nonneg_left
    · exact mixedRatio_antitone G ha hb hc (odds_gap hp hq hσ hgap) hxy
    · have hpz := partition_pos G (fun _ => ⟨hp.le, hp₁.le⟩)
      have hqz := partition_pos G (fun _ => ⟨hq₀.le, hq.le⟩)
      positivity
  have hcross : ν x * ν y ≤ ν (x ⊓ y) * ν (x ⊔ y) := by
    simp only [ν, graphLaw, div_mul_div_comm]
    exact div_le_div_of_nonneg_right
      (weight_cross G (fun _ => ⟨hq₀.le, hq.le⟩) (fun _ => ⟨hq₀.le, hq.le⟩) (fun _ => le_rfl) x y)
      (mul_self_nonneg _)
  change μ x * ν y ≤ μ (x ⊓ y) * ν (x ⊔ y)
  calc
    μ x * ν y = (μ x / ν x) * (ν x * ν y) := by field_simp [(hpos x).ne']
    _ ≤ (μ (x ⊓ y) / ν (x ⊓ y)) * (ν (x ⊓ y) * ν (x ⊔ y)) :=
      mul_le_mul (hanti inf_le_left) hcross (mul_nonneg (hν x) (hν y)) (div_nonneg (hμ _) (hν _))
    _ = _ := by field_simp [(hpos (x ⊓ y)).ne']

/-- Appendix I, sharp:eq:finite-sprinkling. For any finite labelled graph
and any fixed vertex identifications (included in the vertex type), the
independently sprinkled lower FK law is dominated on increasing events. -/
theorem finite_sprinkling {p q σ : ℝ} (hp : 0 < p) (hq : q < 1)
    (hσ : 0 < σ) (hgap : 2 * σ ≤ q - p)
    (B : Finset E → Prop) (hB : ∀ a b, a ⊆ b → B a → B b) :
    sprinkledEvent G p σ B ≤ graphEvent G (fun _ => q) B := by
  have hp₁ : p < 1 := by linarith
  have hq₀ : 0 < q := by linarith
  have hσ₁ : σ < 1 := by linarith
  let μ := sprinkledPoint G p σ
  let ν := graphLaw G (fun _ => q)
  have hμ : 0 ≤ μ := sprinkledPoint_nonneg G ⟨hp.le, hp₁.le⟩ ⟨hσ.le, hσ₁.le⟩
  have hν : 0 ≤ ν := graphLaw_nonneg G (fun _ => ⟨hq₀.le, hq.le⟩)
  let obs (ω : Finset E) : ℝ := if B ω then 1 else 0
  have hn : 0 ≤ obs := fun ω => by dsimp [obs]; split <;> norm_num
  have hm : Monotone obs := by
    intro x y hxy
    by_cases h : B x
    · simp [obs, h, hB x y hxy h]
    · simp only [obs, ite_eq_right h]
      split <;> norm_num
  have hSum := (sprinkledPoint_sum G ⟨hp.le, hp₁.le⟩ hσ).trans
    (graphLaw_sum G (fun _ => ⟨hq₀.le, hq.le⟩)).symm
  simpa only [obs, μ, ν, ite_mul, one_mul, zero_mul, sprinkledEvent, graphEvent] using
    holley μ ν obs hn hμ hν hm hSum (sprinkledPoint_cross G hp hq hσ hgap)

/-- The form used to transfer a tail estimate for an increasing network event. -/
theorem finite_sprinkling_bad_event {p q σ : ℝ} (hp : 0 < p) (hq : q < 1)
    (hσ : 0 < σ) (hgap : 2 * σ ≤ q - p)
    (B : Finset E → Prop) (hB : ∀ a b, a ⊆ b → B a → B b) :
    graphEvent G (fun _ => q) (fun ω => ¬ B ω) ≤ sprinkledEvent G p σ (fun ω => ¬ B ω) := by
  have hp₁ : p < 1 := by linarith
  have hq₀ : 0 < q := by linarith
  have hcompl : sprinkledEvent G p σ (fun ω => ¬ B ω) = 1 - sprinkledEvent G p σ B := by
    apply eq_sub_of_add_eq
    unfold sprinkledEvent
    rw [← Finset.sum_add_distrib, ← sprinkledPoint_sum G ⟨hp.le, hp₁.le⟩ hσ]
    apply Finset.sum_congr rfl
    intro ω _
    by_cases h : B ω <;> simp [h]
  rw [hcompl, graphEvent_compl _ (fun _ => ⟨hq₀.le, hq.le⟩)]
  exact sub_le_sub_left (finite_sprinkling G hp hq hσ hgap B hB) 1

end
end PaperA.FK
-/
-- P1 END PaperA.FKFiniteSprinkling

-- P1 SOURCE PaperA.IsingStaticBoundaryMixtureCoupling block
/-
module

public import PaperA.IsingStaticBoundaryMarginals

/-! Ordered interior couplings to the same all-plus law average over
the exact exterior marginal, preserving their common upper law. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.Ising

theorem upperBondCoupling_mixture {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hSum : ∑ i, w i = 1)
    (lower : Ω → BondSpins → ℝ) (upper : BondSpins → ℝ)
    (joint : Ω → BondSpins → BondSpins → ℝ)
    (hJoint : ∀ i, UpperBondCoupling (lower i) upper (joint i)) :
    UpperBondCoupling (fun a => ∑ i, w i * lower i a) upper
      (fun a b => ∑ i, w i * joint i a b) := by
  constructor
  · intro a b
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) ((hJoint i).nonneg a b)
  · intro a
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.mul_sum,(hJoint i).lowerMarginal]
  · intro b
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, (hJoint _).upperMarginal,← Finset.sum_mul,hSum,one_mul]
  · intro a b hPositive
    obtain ⟨i,hi⟩ : ∃ i, 0 < w i * joint i a b := by
      by_contra! h
      exact (not_le_of_gt hPositive) (Finset.sum_nonpos fun i _ => h i)
    have hpos : 0 < joint i a b := by
      by_contra! h
      exact (not_le_of_gt hi) (mul_nonpos_of_nonneg_of_nonpos (hw i) h)
    exact (hJoint i).ordered a b hpos

variable {V E : Type*} [Fintype V] [Fintype E]

/-- The monotonicity input is finite-volume spin order under
pointwise increases of the external field. -/
def FieldOrderedBondCouplings (G : Graph V E) (K : E → ℝ) : Prop :=
  ∀ (b₁ b₂ : V → ℝ) (u v : V), (∀ z, b₁ z ≤ b₂ z) →
    ∃ joint, UpperBondCoupling (fieldIsingBondMarginal G K b₁ 1 u v)
      (fieldIsingBondMarginal G K b₂ 1 u v) joint

def allPlusInteriorBondMarginal (G : Graph V E) (B : Finset V) (K : E → ℝ)
    (u v : ↥B) : BondSpins → ℝ :=
  fieldIsingBondMarginal (interiorGraph G B) (fun e => K e.val) (exteriorSpinField G B K 0) 1 u v

theorem isingBondMarginal_ordered_below_all_plus (G : Graph V E) (B : Finset V) (K : E → ℝ)
    (hK : ∀ e, 0 ≤ K e) (u v : ↥B)
    (hOrder : FieldOrderedBondCouplings (interiorGraph G B) (fun e => K e.val)) :
    ∃ joint, UpperBondCoupling (isingBondMarginal G K u.val v.val)
      (allPlusInteriorBondMarginal G B K u v) joint := by
  let plus := allPlusInteriorBondMarginal G B K u v
  let lower (ξ : ExteriorSpins B) := fieldIsingBondMarginal (interiorGraph G B) (fun e => K e.val)
    (exteriorSpinField G B K (extendExteriorSpins B ξ)) 1 u v
  have localJoint (ξ : ExteriorSpins B) : ∃ joint, UpperBondCoupling (lower ξ) plus joint :=
    hOrder _ _ u v (exteriorSpinField_le_all_plus G B K hK (extendExteriorSpins B ξ))
  choose joint hJoint using localJoint
  have h := upperBondCoupling_mixture (exteriorSpinLaw G B K) (exteriorSpinLaw_nonneg G B K)
    (exteriorSpinLaw_sum G B K) lower plus joint hJoint
  have hμ : isingBondMarginal G K u.val v.val =
      fun z => ∑ ξ : ExteriorSpins B, exteriorSpinLaw G B K ξ * lower ξ z :=
    funext (isingBondMarginal_eq_exterior_mixture G B K u v)
  exact ⟨_,hμ.symm ▸ h⟩

theorem allPlusInterior_bond_mean_sum_le_response (G : Graph V E) (B : Finset V) (K : E → ℝ)
    (u v : ↥B)
    (hConcave : ∀ q : ↥B, ConcaveOn ℝ (Set.Icc (0 : ℝ) 1)
      (fieldIsingMagnetization (interiorGraph G B) (fun e => K e.val) (exteriorSpinField G B K 0) q)) :
    spinPairExpectation (allPlusInteriorBondMarginal G B K u v) (fun p => spinSign p.1) +
        spinPairExpectation (allPlusInteriorBondMarginal G B K u v) (fun p => spinSign p.2) ≤
      ∑ z : ↥B, exteriorSpinField G B K 0 z *
        (isingCorrelation (interiorGraph G B) (fun e => K e.val) u z +
          isingCorrelation (interiorGraph G B) (fun e => K e.val) v z) := by
  unfold allPlusInteriorBondMarginal
  rw [fieldIsingBondMarginal_first_mean,fieldIsingBondMarginal_second_mean]
  have hu := fieldIsingMagnetization_one_le_response (interiorGraph G B) (fun e => K e.val)
    (exteriorSpinField G B K 0) u (hConcave u)
  have hv := fieldIsingMagnetization_one_le_response (interiorGraph G B) (fun e => K e.val)
    (exteriorSpinField G B K 0) v (hConcave v)
  simpa only [mul_add,Finset.sum_add_distrib] using add_le_add hu hv

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticBoundaryMixtureCoupling

-- P1 SOURCE PaperA.IsingStaticCylinder block
/-
module

public import PaperA.IsingStaticClosingBond
public import PaperA.IsingTorusBondAnchors

/-! The free cylinder of Appendix T embedded into the native torus.
The transverse interval has been translated to start at zero. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators Fin.NatCast
open PaperA.FK PaperA.FK.Torus PaperA.FK.Torus.IsingGeometry
open PaperA.Cubical

variable {L : ℕ} [NeZero L]

def cylinderMax (L : ℕ) (axis i : Axis) : ℕ :=
  if i = axis then L - 1 else 2 * ((L - 2) / 2)

abbrev CylinderVertex (L : ℕ) (axis : Axis) :=
  {v : Vertex L // ∀ i, (v i).val ≤ cylinderMax L axis i}

abbrev CylinderBond (L : ℕ) [NeZero L] (axis : Axis) :=
  {e : Bond L // (∀ i, ((graph L).src e i).val ≤ cylinderMax L axis i) ∧
    (∀ i, ((graph L).dst e i).val ≤ cylinderMax L axis i) ∧
    ∀ k, cutValue k e.val = 0}

instance (axis : Axis) : Fintype (CylinderVertex L axis) := Fintype.ofFinite _
instance (axis : Axis) : Fintype (CylinderBond L axis) := Fintype.ofFinite _

def cylinderGraph (L : ℕ) [NeZero L] (axis : Axis) :
    Graph (CylinderVertex L axis) (CylinderBond L axis) where
  src e := ⟨(graph L).src e.val, e.property.1⟩
  dst e := ⟨(graph L).dst e.val, e.property.2.1⟩

def cylinderEmbedding (axis : Axis) : (cylinderGraph L axis).Embedding (graph L) where
  vertex := ⟨Subtype.val, Subtype.val_injective⟩
  edge := ⟨Subtype.val, Subtype.val_injective⟩
  src_eq _ := rfl
  dst_eq _ := rfl

def cylinderRoot (axis : Axis) : CylinderVertex L axis :=
  ⟨fun i => if i = axis then 0 else (((L - 2) / 2 : ℕ) : Fin L), by
    intro i
    by_cases hi : i = axis
    · simp [hi, cylinderMax]
    · have hsmall : (L - 2) / 2 < L := by
        have := NeZero.ne L
        omega
      simp only [cylinderMax, hi, ite_false, Fin.val_natCast, Nat.mod_eq_of_lt hsmall]
      omega⟩

def cylinderEnd (axis : Axis) : CylinderVertex L axis :=
  ⟨Function.update (cylinderRoot axis).val axis (-1), by
    intro i
    by_cases h : i = axis
    · subst i
      simp [Function.update_self, cylinderMax]
      have h := (-1 : Fin L).isLt
      omega
    · simpa only [Function.update_of_ne h] using (cylinderRoot (L := L) axis).property i⟩

theorem cylinderRoot_axis (axis : Axis) : (cylinderRoot (L := L) axis).val axis = 0 := by
  simp [cylinderRoot]

theorem cylinderEnd_axis_value (axis : Axis) :
    ((cylinderEnd (L := L) axis).val axis).val = L - 1 := by
  have h := (-1 : Fin L).isLt
  have hh : (-1 : Fin L).val + 1 = L := by
    by_contra hn
    have hv := Fin.val_add_one_of_lt' (by omega : (-1 : Fin L).val + 1 < L)
    rw [neg_add_cancel, Fin.val_zero] at hv
    omega
  simp only [cylinderEnd, Function.update_self]
  omega

theorem cylinderEndpoints_transverse_value (axis i : Axis) (hi : i ≠ axis) :
    ((cylinderRoot (L := L) axis).val i).val = (L-2)/2 ∧
      ((cylinderEnd (L := L) axis).val i).val = (L-2)/2 := by
  have hsmall : (L - 2) / 2 < L := by
    have := NeZero.ne L
    omega
  simp [cylinderEnd, cylinderRoot, hi, Fin.val_natCast,
    Nat.mod_eq_of_lt hsmall]

def cylinderClosingBond (hL : 5 ≤ L) (axis : Axis) : Bond L :=
  bondOfAnchor hL axis (cylinderEnd axis).val

theorem cylinderClosingBond_src (hL : 5 ≤ L) (axis : Axis) :
    (graph L).src (cylinderClosingBond hL axis) = (cylinderRoot axis).val := by
  rw [cylinderClosingBond, graph_src_bondOfAnchor]
  funext i
  by_cases h : i = axis
  · subst i
    simp [cylinderEnd, cylinderRoot]
  · simp [cylinderEnd, Function.update_of_ne h]

theorem cylinderClosingBond_dst (hL : 5 ≤ L) (axis : Axis) :
    (graph L).dst (cylinderClosingBond hL axis) = (cylinderEnd axis).val := by
  rw [cylinderClosingBond, graph_dst_bondOfAnchor]
  funext i
  by_cases h : i = axis
  · subst i
    simp [cylinderEnd]
  · simp [cylinderEnd, Function.update_of_ne h]

theorem cylinderClosingBond_cut (hL : 5 ≤ L) (axis k : Axis) :
    cutValue k (cylinderClosingBond hL axis).val = (Pi.single axis 1 : Bits Axis) k := by
  have ha : (cylinderClosingBond hL axis).val.axis = axis := rfl
  have he : (cylinderClosingBond hL axis).val.shape axis = (0, -1) := by
    apply Prod.ext
    · change (graph L).src (cylinderClosingBond hL axis) axis = 0
      simpa [cylinderRoot] using congrFun (cylinderClosingBond_src hL axis) axis
    · change (graph L).dst (cylinderClosingBond hL axis) axis = -1
      simpa [cylinderEnd] using congrFun (cylinderClosingBond_dst hL axis) axis
  by_cases h : k = axis
  · subst k
    simp [cutValue, ha, he]
  · simp [cutValue, ha, Ne.symm h, h]

theorem cylinderClosingBond_outside (hL : 5 ≤ L) (axis : Axis) :
    cylinderClosingBond hL axis ∉ Set.range (cylinderEmbedding axis).edge := by
  rintro ⟨e, he⟩
  have h := e.property.2.2 axis
  change e.val = cylinderClosingBond hL axis at he
  rw [he, cylinderClosingBond_cut] at h
  simp at h

private theorem winding_edgeBits_apply (A : Finset (Bond L)) (k : Axis) :
    h (edgeBits A) k = ∑ e ∈ A, cutValue k e.val := by
  change winding k (edgeEncoding (edgeBits A)) = _
  simp [edgeEncoding, Fintype.linearCombination_apply, edgeBits, winding, atom]

private theorem edgeBits_insert_disjoint (A : Finset (Bond L)) (e : Bond L) (he : e ∉ A) :
    edgeBits (insert e A) = edgeBits ({e} : Finset (Bond L)) + edgeBits A := by
  funext b
  by_cases h : b = e
  · subst b
    simp [edgeBits, he]
  · simp [edgeBits, h]

theorem cylinder_connection_supplies_winding (hL : 5 ≤ L) (axis : Axis)
    (A : Finset (Bond L))
    (hConn : Reach (cylinderGraph L axis) ((cylinderEmbedding axis).restrict A)
      (cylinderRoot axis) (cylinderEnd axis))
    (hClose : cylinderClosingBond hL axis ∈ A) :
    admissibleClass (graph L) h (Pi.single axis 1) A := by
  let i := cylinderEmbedding (L := L) axis
  let e := cylinderClosingBond hL axis
  let channel : Finset (Bond L) := Finset.univ.map i.edge
  have hr : i.restrict (A ∩ channel) = i.restrict A := by
    ext b
    simp [channel]
  have hConn' : Reach (cylinderGraph L axis) (i.restrict (A ∩ channel))
      (cylinderRoot axis) (cylinderEnd axis) := by
    rw [hr]
    exact hConn
  have hReach := reach_restrict_image i (A ∩ channel) hConn'
  change Reach (graph L) (A ∩ channel) (cylinderRoot axis).val (cylinderEnd axis).val at hReach
  obtain ⟨P, S, hP, hp⟩ := hReach.exists_simplePath
  have heP : e ∉ P := by
    intro he
    obtain ⟨b, _, hb⟩ := Finset.mem_map.mp (Finset.mem_inter.mp (hP he)).2
    exact cylinderClosingBond_outside hL axis ⟨b, hb⟩
  have hW (b : Bond L) (hb : b ∈ P) (k : Axis) : cutValue k b.val = 0 := by
    obtain ⟨d, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_inter.mp (hP hb)).2
    exact d.property.2.2 k
  let C := insert e P
  have hSub : C ⊆ A := Finset.insert_subset hClose (fun _ hb => (Finset.mem_inter.mp (hP hb)).1)
  have hEven : even (graph L) (edgeBits C) := by
    unfold even
    rw [show C = insert e P from rfl, edgeBits_insert_disjoint P e heP,
      map_add, boundary_singleton, hp.boundary,
      show (graph L).src e = (cylinderRoot axis).val from cylinderClosingBond_src hL axis,
      show (graph L).dst e = (cylinderEnd axis).val from cylinderClosingBond_dst hL axis,
      ZModModule.add_self]
  refine ⟨⟨edgeBits C, hEven, fun b hb => ?_⟩, ?_⟩
  · have hbC : b ∉ C := fun he => hb (hSub he)
    simp [edgeBits, hbC]
  · funext k
    change h (edgeBits C) k = _
    rw [winding_edgeBits_apply, show C = insert e P from rfl, Finset.sum_insert heP,
      Finset.sum_eq_zero (fun b hb => hW b hb k), add_zero]
    exact cylinderClosingBond_cut hL axis k

def cylinderConnection (w : ℝ) (axis : Axis) : ℝ :=
  graphEvent (cylinderGraph L axis) (parameter (fun _ => w))
    (fun A => Reach (cylinderGraph L axis) A (cylinderRoot axis) (cylinderEnd axis))

/-- Appendix T, forward comparison on the native graph, with the factor
`p / 16` and the actual one-axis homology class. -/
theorem native_winding_ratio_ge_cylinder (hL : 5 ≤ L) (w : ℝ) (hw : 0 ≤ w) (axis : Axis) :
    (2 * Real.exp (-w) / (1 + Real.exp (-w))) / 16 * cylinderConnection (L := L) w axis ≤
      nativeWindingRatio (L := L) w axis :=
  winding_ratio_ge_free_channel (cylinderEmbedding axis) w hw h (Pi.single axis 1)
    (cylinderRoot axis) (cylinderEnd axis) (cylinderClosingBond hL axis)
    (cylinderClosingBond_outside hL axis) (cylinderClosingBond_src hL axis)
    (cylinderClosingBond_dst hL axis) (cylinder_connection_supplies_winding hL axis)

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticCylinder

-- P1 SOURCE PaperA.IsingStaticCylinderStitching block
/-
module

public import PaperA.IsingStaticCylinderRectangle
public import PaperA.IsingStaticRateOnTorus

/-! Embed and stitch the finite free boxes in the native free cylinder.
The axis tails use straight retained paths. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.Ising.FreeLatticeBox PaperA.Ising.Xi

variable {L : ℕ} [NeZero L]

theorem cylinder_connection_le_freeLimit (hL : 5 ≤ L) (w : ℝ) (hw : 0 ≤ w) (d : Axis) :
    cylinderConnection (L := L) w d ≤ freeLimitCorrelation (Real.exp (-w)) (latticeAxisPoint d (L-1 : ℕ)) := by
  let x := Real.exp (-w)
  have hx : 0 ≤ x := (Real.exp_pos _).le
  have hx1 : x ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw)
  let P := (L-2)/2
  let off (j : Axis) := if j = d then L else L-P
  have hFit (j : Axis) : off j + cylinderMax L d j ≤ 2*L := by
    by_cases hj : j=d <;> simp [off, cylinderMax, hj, P] <;> omega
  let u := cylinderRectLane (L := L) d 0 (Nat.zero_le _)
  let v := cylinderRectLane (L := L) d (L-1) le_rfl
  let a : BoxVertex L := rectShiftVertex off hFit u
  let b : BoxVertex L := rectShiftVertex off hFit v
  have ha : cubeLatticePoint L a = 0 := by
    funext j
    by_cases hj : j=d <;> simp [cubeLatticePoint, a, off, u, cylinderRectLane, hj, P] <;> omega
  have hb : cubeLatticePoint L b = latticeAxisPoint d (L-1 : ℕ) := by
    funext j
    by_cases hj : j=d <;> simp [cubeLatticePoint, latticeAxisPoint, b, off, v, cylinderRectLane, hj, P] <;> omega
  rw [nativeCylinderConnection_eq_rect hL w hw d]
  apply (rectCorrelation_le_shift hx hx1 off hFit u v).trans
  have h := cubeCorrelation_le_freeLimitPair hx hx1 L a b
  rw [ha,hb] at h
  exact h

private theorem cylinderRectLane_is_axisLane (d : Axis) (a b : ℕ) (ha : a ≤ L-1) (hb : b ≤ L-1) :
    axisLane d (cylinderRectLane (L := L) d a ha) ⟨b, by simp [cylinderMax]; omega⟩ =
      cylinderRectLane (L := L) d b hb := by
  funext j
  apply Fin.ext
  by_cases hj : j=d
  · subst j
    simp [axisLane, cylinderRectLane]
  · simp [axisLane, cylinderRectLane, hj]

private theorem cylinderRectLane_congr (d : Axis) {a b : ℕ} (h : a = b)
    (ha : a ≤ L-1) (hb : b ≤ L-1) :
    cylinderRectLane (L := L) d a ha = cylinderRectLane d b hb := by
  subst b
  rfl

private theorem cylinder_axis_tail {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (d : Axis) (a k : ℕ) (hk : a+k ≤ L-1) :
    x^k ≤ rectCorrelation (cylinderMax L d) x
      (cylinderRectLane d a (by omega)) (cylinderRectLane d (a+k) hk) := by
  let u := cylinderRectLane (L := L) d a (by omega)
  let a₀ : Fin (cylinderMax L d d+1) := ⟨a, by simp [cylinderMax]; omega⟩
  have h : a₀.val+k ≤ cylinderMax L d d := by simpa [a₀,cylinderMax] using hk
  have hLower := rectCorrelation_axisLane_lower hx hx1 d u a₀ k h
  have hstart : axisLane d u a₀ = cylinderRectLane (L := L) d a (by omega) :=
    cylinderRectLane_is_axisLane d a a (by omega) (by omega)
  have hEnd : axisLane d u ⟨a₀.val+k, by omega⟩ = cylinderRectLane d (a+k) hk :=
    cylinderRectLane_is_axisLane d a (a+k) (by omega) hk
  rwa [hstart,hEnd] at hLower

private theorem cylinder_box_chunk_lower {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (d : Axis) {n m a : ℕ} (hn : 0 < n) (hFit : a+n+2*m ≤ L-1) :
    axisBoxConnection x d n m ≤ rectCorrelation (cylinderMax L d) x
      (cylinderRectLane d (a+m) (by omega)) (cylinderRectLane d (a+m+n) (by omega)) := by
  let P := (L-2)/2
  let off (j : Axis) := if j = d then a else P-m
  have hm : m ≤ P := by dsimp [P]; omega
  have hfit (j : Axis) : off j + axisBoxTop d n m j ≤ cylinderMax L d j := by
    by_cases hj : j=d <;> simp [off, axisBoxTop, cylinderMax, hj, P] <;> omega
  have hRoot : rectShiftVertex off hfit (axisBoxStart d n m) =
      cylinderRectLane d (a+m) (by omega) := by
    funext j
    apply Fin.ext
    by_cases hj : j=d <;> simp [axisBoxStart,off,cylinderRectLane,hj,P] <;> omega
  have hEnd : rectShiftVertex off hfit (axisBoxFinish d n m) =
      cylinderRectLane d (a+m+n) (by omega) := by
    funext j
    apply Fin.ext
    by_cases hj : j=d <;> simp [axisBoxFinish,off,cylinderRectLane,hj,P] <;> omega
  have h := rectCorrelation_le_shift hx hx1 off hfit (axisBoxStart d n m) (axisBoxFinish d n m)
  rwa [hRoot,hEnd] at h

theorem cylinder_connection_stitch (hL : 5 ≤ L) (w : ℝ) (hw : 0 ≤ w) (d : Axis)
    (n m : ℕ) (hn : 0 < n) (hLfit : 2*m+n+1 ≤ L) :
    (Real.exp (-w))^(2*m + (L-1-2*m)%n) *
      (axisBoxConnection (Real.exp (-w)) d n m)^((L-1-2*m)/n) ≤
      cylinderConnection (L := L) w d := by
  let x := Real.exp (-w)
  have hx : 0 ≤ x := (Real.exp_pos _).le
  have hx1 : x ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw)
  let t := axisBoxConnection x d n m
  have ht : 0 ≤ t := sourceCorrelation_nonneg _ _ (fun _ => hx) _ _
  let k := (L-1-2*m)/n
  let r := (L-1-2*m)%n
  let top := cylinderMax L d
  have hKr : k*n+r = L-1-2*m := by
    simpa [k,r, Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div (L-1-2*m) n
  have hnFit (j : ℕ) (hj : j ≤ k) : 2*m+j*n ≤ L-1 := by
    have h := Nat.mul_le_mul_right n hj
    omega
  have hLeft : m ≤ L-1 := by omega
  have hRight : m+k*n+(m+r) = L-1 := by omega
  let start := cylinderRectLane (L := L) d 0 (Nat.zero_le _)
  let mid (j : ℕ) (hj : j ≤ k) := cylinderRectLane (L := L) d (m+j*n) (by have := hnFit j hj; omega)
  let finish := cylinderRectLane (L := L) d (L-1) le_rfl
  have hpre : x^m ≤ rectCorrelation top x start (mid 0 (Nat.zero_le _)) := by
    have h := cylinder_axis_tail (L := L) hx hx1 d 0 m (by omega)
    have he : cylinderRectLane (L := L) d (0+m) (by omega) = mid 0 (Nat.zero_le _) :=
      cylinderRectLane_congr d (by simp) _ _
    rw [he] at h
    exact h
  have hpost : x^(m+r) ≤ rectCorrelation top x (mid k le_rfl) finish := by
    have h := cylinder_axis_tail (L := L) hx hx1 d (m+k*n) (m+r) hRight.le
    have hPV : cylinderRectLane (L := L) d (m+k*n+(m+r)) hRight.le = finish :=
      cylinderRectLane_congr d hRight _ _
    rw [hPV] at h
    exact h
  have hmiddle (j : ℕ) (hj : j ≤ k) : t^j ≤ rectCorrelation top x (mid 0 (Nat.zero_le _)) (mid j hj) := by
    induction j with
    | zero =>
      rw [pow_zero]
      exact (sourceCorrelation_self (rectGraph top) (fun _ => x) (fun _ => hx) (mid 0 hj)).ge
    | succ j ih =>
      have hj' : j ≤ k := by omega
      have hf : j*n+n+2*m ≤ L-1 := by
        have h := hnFit (j+1) hj
        have he : (j+1)*n = j*n+n := Nat.succ_mul j n
        rw [he] at h
        omega
      have hchunk :
          t ≤ rectCorrelation top x (mid j hj') (mid (j+1) hj) := by
        have h := cylinder_box_chunk_lower (L := L) hx hx1 d hn hf
        have hu : cylinderRectLane (L := L) d (j*n+m) (by omega) = mid j hj' :=
          cylinderRectLane_congr d (Nat.add_comm _ _) _ _
        have hIndex : j*n+m+n = m+(j+1)*n := by ring
        have hv : cylinderRectLane (L := L) d (j*n+m+n) (by omega) = mid (j+1) hj :=
          cylinderRectLane_congr d hIndex _ _
        rw [hu,hv] at h
        exact h
      rw [pow_succ]
      exact (mul_le_mul (ih hj') hchunk ht (sourceCorrelation_nonneg _ _ (fun _ => hx) _ _)).trans
        (sourceCorrelation_ge_mul _ _ (fun _ => ⟨hx,hx1⟩) _ _ _)
  have hJoint : x^m*t^k ≤ rectCorrelation top x start (mid k le_rfl) :=
    (mul_le_mul hpre (hmiddle k le_rfl) (pow_nonneg ht _) (sourceCorrelation_nonneg _ _ (fun _ => hx) _ _)).trans
      (sourceCorrelation_ge_mul _ _ (fun _ => ⟨hx,hx1⟩) _ _ _)
  have hTotal : x^m*t^k*x^(m+r) ≤ rectCorrelation top x start finish :=
    (mul_le_mul hJoint hpost (pow_nonneg hx _) (sourceCorrelation_nonneg _ _ (fun _ => hx) _ _)).trans
      (sourceCorrelation_ge_mul _ _ (fun _ => ⟨hx,hx1⟩) _ _ _)
  rw [nativeCylinderConnection_eq_rect hL w hw d]
  apply le_trans _ hTotal
  change x^(2*m+r)*t^k ≤ x^m*t^k*x^(m+r)
  rw [show 2*m+r = m+(m+r) by omega, pow_add]
  apply le_of_eq
  ring

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticCylinderStitching

-- P1 SOURCE PaperA.IsingStaticLiftConsistency block
/-
module

public import PaperA.IsingStaticCylinderRectangle
public import PaperA.IsingStaticRateOnTorus

/-! A consistent nearest-neighbour lift makes every physical seam cut a
binary vertex coboundary on the lifted support. Hence every supported
even chain has zero torus homology. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators Fin.NatCast
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.FK.Torus.IsingGeometry
open PaperA.Ising.Torus

variable {L : ℕ} [NeZero L]

def liftCoordinate (sheets : Vertex L → Axis → ℤ) (v : Vertex L) (j : Axis) : ℤ :=
  ((v j).val : ℤ) + (L : ℤ) * sheets v j

/-- Every active positive-coordinate bond advances by one in its own
coordinate in the lifted graph, with the physical vertex residues. -/
def ConsistentBondLift (A : Finset (Bond L)) (sheets : Vertex L → Axis → ℤ) : Prop :=
  ∀ e ∈ A, ∀ j,
    liftCoordinate sheets (forwardVertex (bondAnchor e).1 (bondAnchor e).2) j -
      liftCoordinate sheets (bondAnchor e).2 j = if j = (bondAnchor e).1 then 1 else 0

private theorem seam_cut_on_anchored_bond (hL : 5 ≤ L) (d : Axis) (x : Vertex L)
    (sheets : Vertex L → Axis → ℤ)
    (hLift : ∀ j, liftCoordinate sheets (forwardVertex d x) j -
      liftCoordinate sheets x j = if j=d then 1 else 0) (j : Axis) :
    cutValue j (bondOfAnchor hL d x).val =
      (sheets x j : Bit) + (sheets (forwardVertex d x) j : Bit) := by
  let y := forwardVertex d x
  have hL0 : (L : ℤ) ≠ 0 := by exact_mod_cast (NeZero.ne L)
  have h := hLift j
  change ((y j).val : ℤ) + (L : ℤ)*sheets y j -
    (((x j).val : ℤ) + (L : ℤ)*sheets x j) = (if j=d then 1 else 0) at h
  by_cases hj : j=d
  · subst j
    rw [ite_eq_left rfl] at h
    by_cases hw : (x d).val+1<L
    · have hval : (y d).val = (x d).val+1 := by
        change (Function.update x d (x d+1) d).val = _
        rw [Function.update_self, Fin.val_add_one_of_lt' hw]
      have hval' : ((y d).val : ℤ) = ((x d).val : ℤ) + 1 := by exact_mod_cast hval
      have hmul : (L : ℤ)*(sheets y d - sheets x d) = 0 := by rw [mul_sub]; linarith
      have hs := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hL0)
      rw [(anchor_bond_cut_zero_iff_nonwrap hL d x).mpr hw]
      change (0 : Bit) = (sheets x d : Bit) + (sheets y d : Bit)
      rw [hs, ZModModule.add_self]
    · have hv : (x d).val+1 = L := by have := (x d).isLt; omega
      have hx : x d = -1 := by apply Fin.ext; rw [finNegOne_val d]; omega
      have hy : y d = 0 := by simp [y, forwardVertex, hx]
      have hv' : ((x d).val : ℤ) + 1 = (L : ℤ) := by exact_mod_cast hv
      have hy' : ((y d).val : ℤ) = 0 := by simp [hy]
      have hmul : (L : ℤ)*(sheets y d - sheets x d - 1) = 0 := by
        rw [mul_sub, mul_sub, mul_one]
        linarith
      have hs : sheets y d = sheets x d+1 := by
        have hh := (mul_eq_zero.mp hmul).resolve_left hL0
        omega
      have hn : cutValue d (bondOfAnchor hL d x).val ≠ 0 := fun hz =>
        hw ((anchor_bond_cut_zero_iff_nonwrap hL d x).mp hz)
      have hcut : cutValue d (bondOfAnchor hL d x).val = 1 := by
        unfold cutValue
        split
        · rfl
        · rename_i hNo
          exact (hn (ite_eq_right hNo)).elim
      rw [hcut]
      change (1 : Bit) = (sheets x d : Bit) + (sheets y d : Bit)
      rw [hs, Int.cast_add, Int.cast_one, ← add_assoc, ZModModule.add_self, zero_add]
  · have hy : y j = x j := by simp [y, forwardVertex, hj]
    rw [ite_eq_right hj] at h
    have hmul : (L : ℤ)*(sheets y j - sheets x j) = 0 := by rw [mul_sub]; rw [hy] at h; linarith
    have hs := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hL0)
    have hcut : cutValue j (bondOfAnchor hL d x).val = 0 := by
      have hd : (bondOfAnchor hL d x).val.axis = d := rfl
      simp [cutValue, hd, Ne.symm hj]
    rw [hcut]
    change (0 : Bit) = (sheets x j : Bit) + (sheets y j : Bit)
    rw [hs, ZModModule.add_self]

theorem seam_cut_coboundary_of_consistent_lift (hL : 5 ≤ L)
    (A : Finset (Bond L)) (sheets : Vertex L → Axis → ℤ) (hLift : ConsistentBondLift A sheets)
    (e : Bond L) (he : e ∈ A) (j : Axis) :
    cutValue j e.val =
      (sheets ((graph L).src e) j : Bit) + (sheets ((graph L).dst e) j : Bit) := by
  obtain ⟨⟨d,x⟩, rfl⟩ := (bondAnchorEquiv hL).symm.surjective e
  rw [show (bondAnchorEquiv hL).symm (d,x) = bondOfAnchor hL d x from rfl] at he ⊢
  have h := hLift (bondOfAnchor hL d x) he
  rw [bondAnchor_bondOfAnchor] at h
  have hs := seam_cut_on_anchored_bond hL d x sheets h j
  have hpair := graph_endpoints_bondOfAnchor hL d x
  change ({(graph L).src (bondOfAnchor hL d x), (graph L).dst (bondOfAnchor hL d x)} : Finset (Vertex L)) =
    {x, forwardVertex d x} at hpair
  rcases ordered_or_swapped_of_pair_eq hpair with he | he
  · rwa [he.1, he.2]
  · rw [he.1, he.2, add_comm]
    exact hs

private theorem pairing_incidence {V E : Type*} [Fintype V] [Fintype E]
    (G : Graph V E) (s : Bits E) (p : Bits V) :
    (∑ e, s e * (p (G.src e) + p (G.dst e))) =
      ∑ v, p v * (incident G).mulVecLin s v := by
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp only [incident, add_mul, mul_add, Finset.sum_add_distrib, ite_mul, mul_ite, one_mul, zero_mul,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- A lift consistent on the entire occupied support rules out every
nonzero binary homology class carried by that support. -/
theorem supported_winding_eq_zero_of_consistent_lift (hL : 5 ≤ L)
    (A : Finset (Bond L)) (sheets : Vertex L → Axis → ℤ) (hLift : ConsistentBondLift A sheets)
    (s : cycles (graph L) A) : h s.val = 0 := by
  funext j
  let p : Bits (Vertex L) := fun v => sheets v j
  have hz : (incident (graph L)).mulVecLin s.val = 0 := s.property.1
  calc
    h s.val j = ∑ e : Bond L, s.val e * cutValue j e.val := by
      change winding j (edgeEncoding s.val) = _
      simp [edgeEncoding, Fintype.linearCombination_apply, winding, atom, smul_eq_mul]
    _ = ∑ e : Bond L, s.val e * (p ((graph L).src e) + p ((graph L).dst e)) := by
      apply Finset.sum_congr rfl
      intro e _
      by_cases he : e ∈ A
      · rw [seam_cut_coboundary_of_consistent_lift hL A sheets hLift e he j]
      · have hs : s.val e = 0 := s.property.2 e he
        simp only [hs, zero_mul]
    _ = _ := by
      rw [pairing_incidence, hz]
      simp

theorem winding_support_forces_inconsistent_lift (hL : 5 ≤ L) (axis : Axis) (n : Bond L → ℕ)
    (hWind : hasAxialWindingSupport axis n) :
    ¬ ∃ sheets, ConsistentBondLift (currentSupport n) sheets := by
  rintro ⟨sheets,hLift⟩
  obtain ⟨s,hs⟩ := hWind
  have hzero := supported_winding_eq_zero_of_consistent_lift hL _ sheets hLift s
  rw [hs] at hzero
  have h := congrFun hzero axis
  simp at h

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticLiftConsistency

-- P1 SOURCE PaperA.IsingStaticNativeCollisionMass block
/-
module

public import PaperA.IsingStaticWindingCollisionCover
public import PaperA.IsingStaticFixedHistorySwitch
public import PaperA.IsingStaticHistoryMass

/-! The tested history of the native finite exploration specifies exactly
the totals on its matched pairs. Switching on the positive collision path
therefore preserves the history, including its zero answers. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical ENNReal NNReal
open PaperA.FK PaperA.Cubical PaperA.Cubical.Grid PaperA.FK.Torus
open PaperA.Ising.FreeLatticeBox PaperA.Ising.Xi PaperA.Relay.Current

variable {L : ℕ} [NeZero L]

abbrev NativeCollisionState (L : ℕ) [NeZero L] :=
  CollisionScan (Bond L) (BoxBond (L^4)) (BoxVertex (L^4))

def CollisionScan.testRecords {B E X : Type*} (s : CollisionScan B E X) : List (E × ℕ) :=
  s.history.map fun t => (t.1.bond,t.2)

def CollisionScan.testedBonds {B E X : Type*} (s : CollisionScan B E X) : Finset E :=
  (s.history.map fun t => t.1.bond).toFinset

theorem mem_scan_testedBonds {B E X : Type*} {s : CollisionScan B E X} {e : E} :
    e ∈ s.testedBonds ↔ ∃ t ∈ s.history, t.1.bond = e := by
  simp [CollisionScan.testedBonds]

theorem CollisionScan.tested_bonds_inj {V B E X : Type*} (G : CollisionGeometry V B X E)
    {r : X} {level : X → ℕ} {total : B → E → ℕ} {s : CollisionScan B E X}
    (hInv : s.Invariant G r level total) :
    Set.InjOn G.bond (↑s.testedBonds : Set E) := by
  intro e he f hf hef
  obtain ⟨t,ht,rfl⟩ := mem_scan_testedBonds.mp he
  obtain ⟨u,hu,rfl⟩ := mem_scan_testedBonds.mp hf
  have hk : t.1.key = u.1.key := (hInv.recorded t ht).1.symm.trans (hef.trans (hInv.recorded u hu).1)
  rw [List.inj_on_of_nodup_map hInv.distinct ht hu hk]

theorem nativeCollisionScan_eq_iff_historyTotals (hL : 5 ≤ L) (root : Vertex L)
    (m m' : BoxBond (L^4) → ℕ) (n n' : Bond L → ℕ) {s : NativeCollisionState L}
    (href : nativeCollisionScan hL root m n = s) :
    nativeCollisionScan hL root m' n' = s ↔
      historyTotalsHold (rootedBondProjection hL root) s.testRecords m' n' := by
  rw [← href]
  constructor
  · intro h t ht
    obtain ⟨a,ha,haeq⟩ := List.mem_map.mp ht
    subst t
    have ha' : a ∈ (nativeCollisionScan hL root m' n').history := h.symm ▸ ha
    obtain ⟨hb,hk,_,_⟩ := (nativeCollisionScan_invariant hL root m' n').recorded a ha'
    change rootedBondProjection hL root a.1.bond = a.1.key at hb
    change a.2 = m' a.1.bond + n' a.1.key at hk
    simpa only [hb] using hk.symm
  · intro h
    symm
    apply nativeCollisionScan_eq_of_tested
    intro a ha
    obtain ⟨hb,hk,_,_⟩ := (nativeCollisionScan_invariant hL root m n).recorded a ha
    change rootedBondProjection hL root a.1.bond = a.1.key at hb
    change a.2 = m a.1.bond + n a.1.key at hk
    have ht' : (a.1.bond,a.2) ∈ (nativeCollisionScan hL root m n).testRecords :=
      List.mem_map.mpr ⟨a,ha,rfl⟩
    have ht := h _ ht'
    change m' a.1.bond + n' (rootedBondProjection hL root a.1.bond) = a.2 at ht
    rw [hb] at ht
    exact hk.symm.trans ht.symm

set_option maxHeartbeats 900000 in
theorem nativeCollisionHistory_mass_le (hL : 5 ≤ L) (root : Vertex L) (w : ℝ)
    (u v : BoxVertex (L^4)) (s : NativeCollisionState L) (hClash : s.collision = some (u,v)) :
    (∑' p : CollisionFreeCurrent L × CollisionTorusCurrent L,
      if nativeCollisionScan hL root p.1.val p.2.val = s then collisionPairWeight w p else 0) ≤
    ∑' p : CurrentOn (boxGraph (L^4)) Finset.univ (twoSource u v) × CollisionTorusCurrent L,
      if nativeCollisionScan hL root p.1.val p.2.val = s then
        currentWeight (fun _ => isingCoupling w) p.1.val *
        currentWeight (fun _ => isingCoupling w) p.2.val else 0 := by
  by_cases hRef : ∃ p : CollisionFreeCurrent L × CollisionTorusCurrent L,
    nativeCollisionScan hL root p.1.val p.2.val = s
  · obtain ⟨p,hp⟩ := hRef
    have hclash : (nativeCollisionScan hL root p.1.val p.2.val).collision = some (u,v) := hp ▸ hClash
    have hinv := nativeCollisionScan_invariant hL root p.1.val p.2.val
    obtain ⟨_,hClose,_⟩ := hinv.witness u v hclash
    obtain ⟨_,P,S,hP,hPath,_,_⟩ := nativeCollisionScan_path hL root p.1.val p.2.val hclash
    have hInj := CollisionScan.tested_bonds_inj _ hinv
    change Set.InjOn (rootedBondProjection (R := L^4) hL root)
      (↑(nativeCollisionScan hL root p.1.val p.2.val).testedBonds : Set (BoxBond (L^4))) at hInj
    rw [hp] at hInj hP
    have hRec (t : BoxBond (L^4) × ℕ) (ht : t ∈ s.testRecords) : t.1 ∈ s.testedBonds := by
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
      exact mem_scan_testedBonds.mpr ⟨a,ha,rfl⟩
    have hPos (e : BoxBond (L^4)) (he : e ∈ P) : ∃ k, (e,k) ∈ s.testRecords ∧ 0 < k := by
      obtain ⟨a,ha,haPos,haeq⟩ := mem_scan_positiveBonds.mp (hP he)
      exact ⟨a.2,List.mem_map.mpr ⟨a,ha,Prod.ext haeq rfl⟩,haPos⟩
    apply le_of_eq
    have hIff (m' : BoxBond (L^4) → ℕ) (n' : Bond L → ℕ) :=
      nativeCollisionScan_eq_iff_historyTotals hL root p.1.val m' p.2.val n' hp
    simp only [hIff,collisionPairWeight]
    change currentHistoryMass (boxGraph (L^4)) (graph L) (isingCoupling w) 0 0
      (rootedBondProjection hL root) s.testRecords =
        currentHistoryMass (boxGraph (L^4)) (graph L) (isingCoupling w) (twoSource u v) 0
          (rootedBondProjection hL root) s.testRecords
    simpa only [zero_add] using currentHistoryMass_switch (boxGraph (L^4)) (graph L)
      (isingCoupling w) 0 0 u v (rootedBoxProjection root) (rootedBondProjection hL root)
      s.testRecords s.testedBonds P S hInj hRec hPath hPos
      (fun e _ => rootedBondProjection_endpoints hL root e) hClose
  · push_neg at hRef
    simp only [hRef,ite_false,tsum_zero,zero_le]

theorem native_collision_event_input (hL : 5 ≤ L) {w : ℝ} (hw : 0 < w)
    (event : (Bond L → ℕ) → Prop)
    (hEvent : ∀ n, event n → ¬ ∃ sheets, ConsistentBondLift (currentSupport n) sheets) :
    CollisionEventInput L w event := by
  let observed (i : CollisionIndex L) (p : CollisionFreeCurrent L × CollisionTorusCurrent L) :=
    (nativeCollisionScan hL i.1 p.1.val p.2.val).collision = some i.2
  refine ⟨observed,?_,?_,?_⟩
  · intro p hp
    obtain ⟨a,u,v,h⟩ := nativeCollisionScan_nonliftable_cover hL p.1.val p.2.val (hEvent _ hp)
    exact ⟨(a,u,v),h⟩
  · intro i p h
    exact (nativeCollisionScan_path hL i.1 p.1.val p.2.val h).1
  · intro i
    exact collision_pair_mass_le_of_history_fibres hw i.2.1 i.2.2
      (fun p => nativeCollisionScan hL i.1 p.1.val p.2.val)
      (fun p => nativeCollisionScan hL i.1 p.1.val p.2.val)
      (fun s => s.collision = some i.2)
      (fun s hs => nativeCollisionHistory_mass_le hL i.1 w i.2.1 i.2.2 s hs)

theorem native_collision_observation_input (hL : 5 ≤ L) {w : ℝ} (hw : 0 < w) (axis : Axis) :
    CollisionObservationInput L w axis :=
  native_collision_event_input hL hw _ (winding_support_forces_inconsistent_lift hL axis)

theorem native_winding_rate_of_free_decay {w : ℝ} (hw : 0 < w)
    (hDecay : FreeLimitSubcriticalDecay (Real.exp (-w))) :
    Filter.Tendsto (fun L : ℕ => -Real.log (windingRatioAtSize w 0 L) / (L : ℝ))
        Filter.atTop (nhds (sInf (finiteBoxCosts (axisBoxConnection (Real.exp (-w)) 0)))) ∧
      0 < sInf (finiteBoxCosts (axisBoxConnection (Real.exp (-w)) 0)) := by
  apply native_winding_rate_of_observations hw hDecay
  intro L hL
  letI : NeZero L := ⟨by omega⟩
  exact native_collision_observation_input hL hw 0

theorem native_winding_rate_of_seven_activity_lt_one {w : ℝ} (hw : 0 < w)
    (hSmall : 7 * Real.exp (-w) < 1) :
    Filter.Tendsto (fun L : ℕ => -Real.log (windingRatioAtSize w 0 L) / (L : ℝ))
        Filter.atTop (nhds (sInf (finiteBoxCosts (axisBoxConnection (Real.exp (-w)) 0)))) ∧
      0 < sInf (finiteBoxCosts (axisBoxConnection (Real.exp (-w)) 0)) :=
  native_winding_rate_of_free_decay hw
    (freeLimitSubcriticalDecay_of_seven_activity_lt_one (Real.exp_pos _) hSmall)

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticNativeCollisionMass

-- P1 SOURCE PaperA.IsingStaticProtectionPrefix block
/-
module

public import PaperA.GibbsRegionalLifetime
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Topology.Order.LiminfLimsup

/-! Consume the finite protection inequality on the entire time prefix,
with the same tolerance for the prescribed and optimized recovery. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped ENNReal Topology
open Filter PaperA.Targets

def protectionLogRate (time : ℕ → ℝ≥0∞) (L : ℕ) : EReal :=
  ((L : ℝ)⁻¹ : EReal) * ENNReal.log (time L)

theorem protection_liminf_of_exponential_prefix (time : ℕ → ℝ≥0∞) (c : ℝ)
    (hPrefix : ∀ δ > 0, ∀ᶠ (L : ℕ) in atTop,
      ENNReal.ofReal (Real.exp ((c-δ)*(L : ℝ))) ≤ time L) :
    (c : EReal) ≤ liminf (protectionLogRate time) atTop := by
  by_contra! hContra
  obtain ⟨r,hlo,hhi⟩ := EReal.lt_iff_exists_real_btwn.mp hContra
  have hr : r < c := by exact_mod_cast hhi
  have hLower : ∀ᶠ (L : ℕ) in atTop, (r : EReal) ≤ protectionLogRate time L := by
    filter_upwards [eventually_gt_atTop (0 : ℕ), hPrefix (c-r) (sub_pos.mpr hr)] with L hL h
    have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
    have hLog := ENNReal.log_monotone h
    rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp] at hLog
    have hm := mul_le_mul_of_nonneg_left hLog (EReal.coe_nonneg.mpr (inv_nonneg.mpr hL'.le))
    have heq : (L : ℝ)⁻¹ * ((c-(c-r))*(L : ℝ)) = r := by
      field_simp
      ring
    rw [← EReal.coe_mul, heq] at hm
    exact hm
  exact hlo.not_ge (le_liminf_of_le (h := hLower))

theorem prescribed_frameLife_le_readout_of_nonneg (experiment : Experiment) (L : ℕ)
    (ε : ℝ) (X : Readout)
    (hRecovery : ∀ t (D : experiment.Recovery L 64),
      0 ≤ experiment.error L 64 (experiment.frame L) D t) :
    frameLife experiment L ε .prescribed ≤ frameLife experiment L ε X := by
  cases X
  · exact le_rfl
  · unfold frameLife lifetime optimalError
    refine iSup_le fun T => iSup_le fun hT => iSup_le fun hgood => ?_
    apply le_iSup_of_le T
    apply le_iSup_of_le hT
    refine le_iSup_of_le ?_ le_rfl
    intro t ht
    refine (ciInf_le ?_ (experiment.decoder L)).trans (hgood t ht)
    exact ⟨0, by
      rintro _ ⟨D,rfl⟩
      exact hRecovery t D⟩

/-- The analytic consumer of the exact finite residual inequality. -/
theorem frame_protection_prefix_of_residual (experiment : Experiment)
    (mismatch residual : ℕ → ℝ) {γ m ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε)
    (hMismatch : Tendsto mismatch atTop (𝓝 0))
    (hResidual : ∀ δ > 0, ∀ᶠ (L : ℕ) in atTop,
      residual L ≤ Real.exp (-(2*m-δ)*(L : ℝ)))
    (hError : ∀ᶠ (L : ℕ) in atTop, ∀ t ≥ 0,
      experiment.error L 64 (experiment.frame L) (experiment.decoder L) t ≤
        min 2 (4*mismatch L + 48*γ*(L : ℝ)^4*t*residual L))
    (hRecovery : ∀ L t (D : experiment.Recovery L 64),
      0 ≤ experiment.error L 64 (experiment.frame L) D t) :
    ∀ X : Readout, ∀ δ > 0, ∀ᶠ (L : ℕ) in atTop,
      ENNReal.ofReal (Real.exp ((2*m-δ)*(L : ℝ))) ≤
        ENNReal.ofReal γ * frameLife experiment L ε X := by
  intro X δ hδ
  let T (L : ℕ) : ℝ := Real.exp ((2*m-δ)*(L : ℝ)) / γ
  have hδ' : 0 < δ/2 := by positivity
  have hPoly : Tendsto (fun L : ℕ => (L : ℝ)^4 * Real.exp (-(δ/2)*(L : ℝ))) atTop (𝓝 0) := by
    have hp := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (4 : ℝ) (δ/2) hδ').comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    change Tendsto (fun L : ℕ => (L : ℝ)^((4 : ℕ) : ℝ) * Real.exp (-(δ/2)*(L : ℝ))) atTop (𝓝 0) at hp
    simpa only [Real.rpow_natCast] using hp
  have hEnvelope : Tendsto (fun L => 4*mismatch L +
      48*((L : ℝ)^4 * Real.exp (-(δ/2)*(L : ℝ)))) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using (hMismatch.const_mul 4).add (hPoly.const_mul 48)
  filter_upwards [hResidual (δ/2) hδ', hError, (tendsto_order.mp hEnvelope).2 ε hε] with L hN hE hSmall
  have hT : 0 ≤ T L := (div_pos (Real.exp_pos _) hγ).le
  have hc : ENNReal.ofReal (T L) ≤ frameLife experiment L ε .prescribed := by
    apply PaperA.GibbsRegional.lifetime_lower_of_interval_bound _ _ _ hT
    intro t ht
    apply le_trans ((hE t ht.1).trans (min_le_right _ _))
    apply le_trans _ hSmall.le
    have htime := ht.2
    have hpos : 0 ≤ 48*γ*(L : ℝ)^4 := by positivity
    have hBound : 48*γ*(L : ℝ)^4*t*residual L ≤
        48*γ*(L : ℝ)^4*T L*Real.exp (-(2*m-δ/2)*(L : ℝ)) :=
      (mul_le_mul_of_nonneg_left hN (mul_nonneg hpos ht.1)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htime hpos) (Real.exp_pos _).le)
    have hCancel :
        48*γ*(L : ℝ)^4*T L*Real.exp (-(2*m-δ/2)*(L : ℝ)) =
          48*((L : ℝ)^4 * Real.exp (-(δ/2)*(L : ℝ))) := by
      calc
        _ = 48*((L : ℝ)^4 * (Real.exp ((2*m-δ)*(L : ℝ)) *
            Real.exp (-(2*m-δ/2)*(L : ℝ)))) := by
              unfold T
              field_simp
        _ = _ := by
          have he : (2*m-δ)*(L : ℝ) + -(2*m-δ/2)*(L : ℝ) = -(δ/2)*(L : ℝ) := by ring
          rw [← Real.exp_add,he]
    rw [hCancel] at hBound
    exact add_le_add_right hBound _
  have hX := hc.trans (prescribed_frameLife_le_readout_of_nonneg experiment L ε X (hRecovery L))
  have hmul : ENNReal.ofReal γ * ENNReal.ofReal (T L) ≤
      ENNReal.ofReal γ * frameLife experiment L ε X := by gcongr
  rw [← ENNReal.ofReal_mul hγ.le] at hmul
  have hγT : γ*T L = Real.exp ((2*m-δ)*(L : ℝ)) := by
    unfold T
    field_simp
  simpa only [hγT] using hmul

theorem frame_protection_liminf_of_residual (experiment : Experiment)
    (mismatch residual : ℕ → ℝ) {γ m ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε)
    (hMismatch : Tendsto mismatch atTop (𝓝 0))
    (hResidual : ∀ δ > 0, ∀ᶠ (L : ℕ) in atTop,
      residual L ≤ Real.exp (-(2*m-δ)*(L : ℝ)))
    (hError : ∀ᶠ (L : ℕ) in atTop, ∀ t ≥ 0,
      experiment.error L 64 (experiment.frame L) (experiment.decoder L) t ≤
        min 2 (4*mismatch L + 48*γ*(L : ℝ)^4*t*residual L))
    (hRecovery : ∀ L t (D : experiment.Recovery L 64),
      0 ≤ experiment.error L 64 (experiment.frame L) D t)
    (X : Readout) :
    ((2*m : ℝ) : EReal) ≤ liminf
      (protectionLogRate fun L => ENNReal.ofReal γ * frameLife experiment L ε X) atTop :=
  protection_liminf_of_exponential_prefix _ _
    (frame_protection_prefix_of_residual experiment mismatch residual hγ hε hMismatch
      hResidual hError hRecovery X)

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticProtectionPrefix

-- P1 SOURCE PaperA.IsingStaticProtectionResidual block
/-
module

public import PaperA.IsingStaticNonliftable
public import PaperA.IsingStaticProtectionRadii
public import PaperA.IsingStaticProtectionPrefix

/-! The static estimates on the base and doubled tori have the right
exponent for the near/far residual comparison. The comparison itself
and the dynamical finite inequality are explicit inputs. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped ENNReal Topology
open Filter PaperA.Targets PaperA.Ising.Xi

private def HasUpperRate (f : ℕ → ℝ) (a : ℝ) : Prop :=
  ∀ δ > 0, ∀ᶠ (L : ℕ) in atTop, f L ≤ Real.exp ((a+δ)*(L : ℝ))

private theorem hasUpperRate_of_eventually_le {f g : ℕ → ℝ} {a : ℝ}
    (hfg : ∀ᶠ (L : ℕ) in atTop, f L ≤ g L) (hg : HasUpperRate g a) : HasUpperRate f a :=
  fun δ hδ => hfg.mp ((hg δ hδ).mono fun _ h hl => hl.trans h)

private theorem hasUpperRate_polynomial (C : ℝ) (k : ℕ) :
    HasUpperRate (fun L => C*(L : ℝ)^k) 0 := by
  intro δ hδ
  have hp := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) δ hδ).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hk : Tendsto (fun L : ℕ => C*((L : ℝ)^k * Real.exp (-(δ*(L : ℝ))))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, Real.rpow_natCast, neg_mul, mul_zero] using hp.const_mul C
  filter_upwards [(tendsto_order.mp hk).2 (1 : ℝ) (by norm_num)] with L hL
  have hpos := Real.exp_pos (δ*(L : ℝ))
  rw [Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv] at hL
  simpa only [zero_add,one_mul] using (div_lt_iff₀ hpos).mp hL |>.le

private theorem hasUpperRate_const (C : ℝ) : HasUpperRate (fun _ => C) 0 := by
  simpa only [pow_zero,mul_one] using hasUpperRate_polynomial C 0

private theorem hasUpperRate_mul {f g : ℕ → ℝ} {a b : ℝ}
    (hf : HasUpperRate f a) (hg : HasUpperRate g b)
    (hG0 : ∀ᶠ (L : ℕ) in atTop, 0 ≤ g L) :
    HasUpperRate (fun L => f L * g L) (a+b) := by
  intro δ hδ
  have hδ' : 0 < δ/2 := by positivity
  filter_upwards [hf (δ/2) hδ', hg (δ/2) hδ', hG0] with L hf hg hg0
  calc
    _ ≤ Real.exp ((a+δ/2)*(L : ℝ)) * Real.exp ((b+δ/2)*(L : ℝ)) :=
      mul_le_mul hf hg hg0 (Real.exp_pos _).le
    _ = _ := by
      rw [← Real.exp_add]
      congr 1
      ring

private theorem hasUpperRate_add {f g : ℕ → ℝ} {a : ℝ}
    (hf : HasUpperRate f a) (hg : HasUpperRate g a) :
    HasUpperRate (fun L => f L + g L) a := by
  intro δ hδ
  have hδ' : 0 < δ/2 := by positivity
  filter_upwards [hf (δ/2) hδ', hg (δ/2) hδ', hasUpperRate_const 2 (δ/2) hδ'] with L hf hg h2
  calc
    _ ≤ 2 * Real.exp ((a+δ/2)*(L : ℝ)) := by linarith
    _ ≤ Real.exp ((0+δ/2)*(L : ℝ)) * Real.exp ((a+δ/2)*(L : ℝ)) :=
      mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = _ := by
      rw [← Real.exp_add]
      congr 1
      ring

private theorem hasUpperRate_exp_of_sublinear {f : ℕ → ℝ}
    (hf : Tendsto (fun L : ℕ => f L / (L : ℝ)) atTop (𝓝 0)) :
    HasUpperRate (fun L => Real.exp (f L)) 0 := by
  intro δ hδ
  filter_upwards [eventually_gt_atTop (0 : ℕ), (tendsto_order.mp hf).2 δ hδ] with L hL hh
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  exact Real.exp_le_exp.mpr (by simpa only [zero_add] using ((div_lt_iff₀ hL').mp hh).le)

private theorem hasUpperRate_exp (a : ℝ) : HasUpperRate (fun L => Real.exp (a*(L : ℝ))) a := by
  intro δ hδ
  exact Eventually.of_forall fun L => Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hδ.le) (by positivity))

private theorem windingPrefactor_le_poly (L : ℕ) (hL : 1 ≤ L) :
    windingPrefactor L ≤ (16*3^8 : ℝ)*(L : ℝ)^36 := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hOne : (1 : ℝ) ≤ (L : ℝ)^4 := one_le_pow₀ hL'
  unfold windingPrefactor
  calc
    _ ≤ 16*(L : ℝ)^4*(3*(L : ℝ)^4)^8 := by
      gcongr
      linarith
    _ = _ := by ring

/-- Uniform envelope for all nonzero homology ratios at size L. -/
def windingProtectionEnvelope (m : ℝ) (L : ℕ) : ℝ :=
  windingPrefactor L * Real.exp (-(m*(L : ℝ)))

/-- The nonliftability estimate in the all-homology even measure at 2L. -/
def doubledProtectionEnvelope (m : ℝ) (L : ℕ) : ℝ :=
  currentCollisionPrefactor (2*L) * Real.exp (-(2*m*(L : ℝ)))

def staticProtectionEnvelope (w m C c : ℝ) (L : ℕ) : ℝ :=
  15*(1+Real.exp (2*w*(protectionRadius L : ℝ)))*(windingProtectionEnvelope m L)^2 +
    16*(L : ℝ)^4*Real.exp (protectionCavityCost C c L)*doubledProtectionEnvelope m L

theorem static_protection_envelope_rate (w m : ℝ) {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c) :
    ∀ δ > 0, ∀ᶠ (L : ℕ) in atTop,
      staticProtectionEnvelope w m C c L ≤ Real.exp (-(2*m-δ)*(L : ℝ)) := by
  have hWpoly : HasUpperRate windingPrefactor 0 :=
    hasUpperRate_of_eventually_le ((eventually_ge_atTop (1 : ℕ)).mono fun L hL => windingPrefactor_le_poly L hL)
      (hasUpperRate_polynomial _ 36)
  have hDpoly : HasUpperRate (fun L => currentCollisionPrefactor (2*L)) 0 := by
    refine hasUpperRate_of_eventually_le ?_ (hasUpperRate_polynomial (3^8*2^36) 36)
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with L hL
    unfold currentCollisionPrefactor
    calc
      _ ≤ ((16*3^8 : ℝ)*((2*L : ℕ) : ℝ)^36)/16 :=
        div_le_div_of_nonneg_right (windingPrefactor_le_poly (2*L) (by omega)) (by norm_num)
      _ = _ := by push_cast; ring
  have hW : HasUpperRate (windingProtectionEnvelope m) (-m) := by
    unfold windingProtectionEnvelope
    simpa only [zero_add,neg_mul] using
      hasUpperRate_mul hWpoly (hasUpperRate_exp (-m))
        (Eventually.of_forall fun _ => (Real.exp_pos _).le)
  have hD : HasUpperRate (doubledProtectionEnvelope m) (-(2*m)) := by
    unfold doubledProtectionEnvelope
    simpa only [zero_add,neg_mul] using
      hasUpperRate_mul hDpoly (hasUpperRate_exp (-(2*m)))
        (Eventually.of_forall fun _ => (Real.exp_pos _).le)
  have hW0 : ∀ᶠ L in atTop, 0 ≤ windingProtectionEnvelope m L :=
    Eventually.of_forall fun _ => by unfold windingProtectionEnvelope windingPrefactor; positivity
  have hD0 : ∀ᶠ L in atTop, 0 ≤ doubledProtectionEnvelope m L :=
    Eventually.of_forall fun _ => by unfold doubledProtectionEnvelope currentCollisionPrefactor windingPrefactor; positivity
  have hR : HasUpperRate (fun L => Real.exp (2*w*(protectionRadius L : ℝ))) 0 :=
    hasUpperRate_exp_of_sublinear (by
      simpa only [mul_zero,mul_div_assoc] using protectionRadius_sublinear.const_mul (2*w))
  have hκ : HasUpperRate (fun L => Real.exp (protectionCavityCost C c L)) 0 :=
    hasUpperRate_exp_of_sublinear ((protectionCavityCost_tendsto hC hc).div_atTop tendsto_natCast_atTop_atTop)
  have hNearFactor : HasUpperRate (fun L => 15*(1+Real.exp (2*w*(protectionRadius L : ℝ)))) 0 := by
    simpa only [add_zero] using hasUpperRate_mul (hasUpperRate_const 15)
      (hasUpperRate_add (hasUpperRate_const 1) hR) (Eventually.of_forall fun _ => by positivity)
  have hSquare : HasUpperRate (fun L => (windingProtectionEnvelope m L)^2) (-(2*m)) := by
    have hc : -m + -m = -(2*m) := by ring
    simpa only [pow_two,hc] using hasUpperRate_mul hW hW hW0
  have hFarFactor : HasUpperRate (fun L => 16*(L : ℝ)^4*Real.exp (protectionCavityCost C c L)) 0 := by
    simpa only [add_zero] using hasUpperRate_mul (hasUpperRate_polynomial 16 4)
      hκ (Eventually.of_forall fun _ => (Real.exp_pos _).le)
  have hne := hasUpperRate_mul hNearFactor hSquare (Eventually.of_forall fun _ => sq_nonneg _)
  have hfa := hasUpperRate_mul hFarFactor hD hD0
  have hsum : HasUpperRate (staticProtectionEnvelope w m C c) (0+ -(2*m)) := hasUpperRate_add hne hfa
  intro δ hδ
  refine (hsum δ hδ).mono fun L hL => ?_
  have he : (0 + -(2*m) + δ)*(L : ℝ) = -(2*m-δ)*(L : ℝ) := by ring
  rwa [he] at hL

theorem frame_protection_at_native_static_rate_of_near_far (experiment : Experiment)
    (mismatch residual : ℕ → ℝ) {w C c γ ε : ℝ} (hw : 0 < w)
    (hC : 0 ≤ C) (hc : 0 < c) (hγ : 0 < γ) (hε : 0 < ε)
    (hMismatch : Tendsto mismatch atTop (𝓝 0))
    (hComparison : ∀ᶠ (L : ℕ) in atTop,
      residual L ≤ staticProtectionEnvelope w
        (nativeAxialMass (Real.exp_pos (-w)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le))) C c L)
    (hError : ∀ᶠ (L : ℕ) in atTop, ∀ t ≥ 0,
      experiment.error L 64 (experiment.frame L) (experiment.decoder L) t ≤
        min 2 (4*mismatch L + 48*γ*(L : ℝ)^4*t*residual L))
    (hRecovery : ∀ L t (D : experiment.Recovery L 64),
      0 ≤ experiment.error L 64 (experiment.frame L) D t) (X : Readout) :
    (↑(2*nativeAxialMass (Real.exp_pos (-w))
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le))) : EReal) ≤ liminf
      (protectionLogRate fun L => ENNReal.ofReal γ * frameLife experiment L ε X) atTop := by
  apply frame_protection_liminf_of_residual experiment mismatch residual hγ hε hMismatch _ hError hRecovery X
  intro δ hδ
  filter_upwards [hComparison,static_protection_envelope_rate w _ hC hc δ hδ] with L hc hrate
  exact hc.trans hrate

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticProtectionResidual

-- P1 SOURCE PaperA.RelayBoxedEndpointGauge block
/-
module

public import PaperA.RelayLaneEndpointCaps
public import PaperA.IsingSyndromeMass

/-! A syndrome section whose small components use the certified box
fillings. Its two sector representatives depend on their respective
syndromes, so the spectator sector cancels between endpoints. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.FK.Torus
open PaperA.Ising PaperA.Ising.Torus PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.PauliQuotient PaperA.Relay.Tube PaperA.Relay.Current PaperA.Relay.Density PaperA.Relay.Exchange

variable {L : ℕ} [NeZero L]

theorem sectorBoundary_of_bondMask_boundary (hL : 5 ≤ L) (F : TwoChain L) (A : Finset (Bond L))
    (bd : d 4 F.val = bondMaskChain A) : sectorBoundary hL (sectorClass F) = edgeEncoding (edgeBits A) := by
  rw [sectorBoundary_class]
  have legal : ∀ f ∈ (faceCoordinates F.val).support, legalFace f := faceCoordinates_legal _
  have read : recode edgeKey (boundary₂ (faceCoordinates F.val)) = recode edgeKey (edgeEncoding (edgeBits A)) := by
    rw [← d_faces _ legal,face_roundtrip hL _ (fun _ hw => F.property hw),bd]
    rfl
  apply Finsupp.mapDomain_injOn {e | legalEdge e}
    (fun _ h₁ _ h₂ h => key_injective hL h₁ h₂ h)
    (fun {_} hz => boundary₂_valid_of_faces legal _ hz)
    (fun {_} hz => encoding_legal _ _ hz)
  exact read

def fillableSectorClass (hL : 5 ≤ L) (s : EC L) (fillable : FillableSector s) : SectorClass L :=
  sectorClass (⟨recode faceKey fillable.choose,recode_faces_grade hL _ fillable.choose_spec.1⟩ : TwoChain L)

theorem fillableSectorClass_boundary (hL : 5 ≤ L) (s : EC L) (fillable : FillableSector s) :
    sectorBoundary hL (fillableSectorClass hL s fillable) = s := by
  rw [fillableSectorClass,sectorBoundary_class]
  change boundary₂ (faceCoordinates (recode faceKey fillable.choose)) = s
  rw [physical_roundtrip hL fillable.choose_spec.1,fillable.choose_spec.2]

def boxedSectorClass (hL : 5 ≤ L) (τ : ℕ) (room : 2*τ+1 < L) (A : PhysicalSector L) : SectorClass L :=
  let S := edgeSupport A.val
  have phys : physical (edgeBits S) := by rw [show edgeBits S = A.val from edgeBits_edgeSupport A.val]; exact A.property
  if small : ¬Large (graph L) supDistance (τ+1) S then
    sectorClass (endpointTwoChain hL S ((physical_iff hL _).mp phys).1 room small)
  else fillableSectorClass hL (edgeEncoding A.val) A.property

set_option maxHeartbeats 850000 in
theorem boxedSectorClass_boundary (hL : 5 ≤ L) (τ : ℕ) (room : 2*τ+1 < L) (A : PhysicalSector L) :
    sectorBoundary hL (boxedSectorClass hL τ room A) = edgeEncoding A.val := by
  unfold boxedSectorClass
  dsimp only
  split
  · rename_i small
    have phys : physical (edgeBits (edgeSupport A.val)) := by rw [edgeBits_edgeSupport]; exact A.property
    have evenA := ((physical_iff hL _).mp phys).1
    let F := endpointTwoChain hL (edgeSupport A.val) evenA room small
    have bd : d 4 F.val = bondMaskChain (edgeSupport A.val) :=
      (endpointFillingSum_spec hL (edgeSupport A.val) evenA room small).2
    change sectorBoundary hL (sectorClass F) = edgeEncoding A.val
    rw [sectorBoundary_of_bondMask_boundary hL F (edgeSupport A.val) bd,edgeBits_edgeSupport]
  · exact fillableSectorClass_boundary hL _ A.property

theorem boxedSectorClass_eq_endpoint (hL : 5 ≤ L) (τ : ℕ) (room : 2*τ+1 < L) (S : Finset (Bond L))
    (phys : physical (edgeBits S)) (small : ¬Large (graph L) supDistance (τ+1) S) :
    boxedSectorClass hL τ room (⟨edgeBits S,phys⟩ : PhysicalSector L) =
      sectorClass (endpointTwoChain hL S ((physical_iff hL _).mp phys).1 room small) := by
  unfold boxedSectorClass
  simp only [edgeSupport_edgeBits,dite_eq_left small]

def boxedEndpointSyndromeSection (hL : 5 ≤ L) (τ : ℕ) (room : 2*τ+1 < L) : SyndromeSection hL :=
  fun s =>
    let p : PhysicalSector L × PhysicalSector L := physicalSectorsEquiv.symm s
    ⟨(boxedSectorClass hL τ room p.1, boxedSectorClass hL τ room p.2),by
      calc
        syndrome hL (boxedSectorClass hL τ room p.1, boxedSectorClass hL τ room p.2) = physicalSectorsEquiv p := by
          apply Subtype.ext
          exact Prod.ext (boxedSectorClass_boundary hL τ room p.1) (boxedSectorClass_boundary hL τ room p.2)
        _ = s := physicalSectorsEquiv.apply_symm_apply s⟩

def syndromeWithActiveMask (kind : PauliKind) (A B : PhysicalSector L) : Syndrome (L := L) :=
  match kind with
  | .z => physicalSectorsEquiv (A,B)
  | .x => physicalSectorsEquiv (B,A)

theorem boxedEndpointSection_active_mask (hL : 5 ≤ L) (τ : ℕ) (room : 2*τ+1 < L) (kind : PauliKind)
    (S : Finset (Bond L)) (phys : physical (edgeBits S)) (small : ¬Large (graph L) supDistance (τ+1) S)
    (B : PhysicalSector L) :
    (boxedEndpointSyndromeSection hL τ room (syndromeWithActiveMask kind ⟨edgeBits S,phys⟩ B)).val =
      placeSector kind (sectorClass (endpointTwoChain hL S ((physical_iff hL _).mp phys).1 room small))
        (boxedSectorClass hL τ room B) := by
  cases kind <;> simp only [boxedEndpointSyndromeSection,syndromeWithActiveMask,Equiv.symm_apply_apply,
    placeSector,boxedSectorClass_eq_endpoint hL τ room S phys small]

theorem laneNativeWord_endState_active_mask (lane : Lane L) (hL : 5 ≤ L) {τ B : ℕ}
    (cut : 4*τ+2 < L) (gap : τ+2 < 3*lane.b) (fits : LaneSweepFits lane τ B)
    {u : LaneTuple lane} (dom : lane.densityDomain τ u) (kind : PauliKind) (other : PhysicalSector L)
    (phys : physical (edgeBits (lane.run (lane.M+2) u).1)) :
    endState hL (syndromeWithActiveMask kind ⟨edgeBits u.1,dom.1.1⟩ other) (laneNativeWord lane hL fits u kind) =
      syndromeWithActiveMask kind ⟨edgeBits (lane.run (lane.M+2) u).1,phys⟩ other := by
  apply Subtype.ext
  rw [← nativeFaceWord_lane, nativeFaceWord_endState, ← faceWordMask_encoding,
    laneFaceWord_mask_eq_endpointXor lane hL cut gap fits dom,edgeBits_scanDifference,map_add]
  have key := ZModModule.add_self (edgeEncoding (edgeBits u.1))
  cases kind <;> simp only [syndromeWithActiveMask,physicalSectorsEquiv,Equiv.coe_fn_mk,
    Prod.mk_add_mk, ←add_assoc,key,zero_add,add_zero]

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayBoxedEndpointGauge

-- P1 SOURCE PaperA.RelayColdConsequences block
/-
module

public import PaperA.RelayColdScale
public import PaperA.RelayGoodEndpoints

/-! Appendix U at the actual logarithmic radii, with constants shared
between the cavity, pair, and schedule bounds. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical
open PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Cubical PaperA.FiniteBadEvents
open PaperA.Relay.Current PaperA.Relay.Marked PaperA.Relay.Exchange PaperA.Relay.Density

variable {L m : ℕ} [NeZero L] {w C c A : ℝ}

theorem ColdScale.cavity_tails (scale : ColdScale L m w C c A)
    (hw : 0 < w) (hC : 0 ≤ C) (hc : 0 ≤ c) (hA : 40 ≤ c * A) (H₁ H₂ : Finset (Bond L)) :
    let r := logRadius A L
    eventMass (nullPairLaw (graph L) H₁ H₂ (fun _ => currentCoupling w) h)
        (fun P => (Large (graph L) supDistance r P.1 ∨ Large (graph L) supDistance r P.2) ∨
          CommonLarge (graph L) supDistance r H₁ H₂ P) ≤ cavityTail L r C c ∧
      cavityTail L r C c ≤ (32 * C + 256 * C ^ 2) / (L : ℝ) ^ 30 := by
  intro r
  have size := scale.sizes.torus
  exact ⟨torus_uniform_cavity_tails H₁ H₂ hw hC hc r scale.homogeneous_decay,
    cavityTail_logarithmic L (by omega) hC hc hA⟩

theorem ColdScale.separated_pairs (scale : ColdScale L m w C c A)
    (hw : 0 < w) (hC : 0 ≤ C) (hc : 0 ≤ c) (i : Axis) (a b : Vertex L)
    (apart : ∀ u ∈ tube i (m + logRadius A L) a, ∀ v ∈ tube i (m + logRadius A L) b,
      3 * boxEdgeBound (logRadius A L) ≤ supDistance u v) :
    let x := Real.exp (-w)
    let ρ := m + logRadius A L
    let wind : Bits (Fin 4) := Pi.single i 1
    let W := windingWeight x (tube i ρ a) wind
    let probability := eventMass (sectorLaw L x) (PairType (tube i ρ a) (tube i ρ b) wind)
    let z := pairMarkSum x (tube i ρ a) (tube i ρ b) wind
    1 / 512 * W ^ 2 ≤ probability ∧ probability ≤ z ∧ z ≤ 257 * W ^ 2 := by
  intro x ρ wind W probability z
  let τ := logRadius A L - 1
  have room : 2 * τ < L := by have := scale.sizes.room_box; dsimp only [τ]; omega
  have bg : boxEdgeBound τ ≤ boxEdgeBound (logRadius A L) := boxEdgeBound_mono (Nat.sub_le _ _)
  have small : 4 * (2 * τ + 1) ^ 4 < L := bg.trans_lt scale.sizes.background_smaller
  have sep : τ + 1 + 2 ≤ 3 * boxEdgeBound (logRadius A L) := by
    have := scale.sizes.separation_margin
    dsimp only [τ]
    omega
  have tail : individualTail L (τ + 1) C c ≤ 1 / 32 := by
    dsimp only [τ]
    rw [scale.radius_eq]
    exact scale.tail_small
  exact separated_winding_pair_bounds_from_decay scale.sizes.torus room small i ρ a b
    (fun u hu v hv => sep.trans (apart u hu v hv)) hw hC hc scale.homogeneous_decay tail

set_option maxHeartbeats 800000 in
theorem ColdScale.good_schedule (scale : ColdScale L m w C c A)
    (hw : 0 < w) (hC : 0 ≤ C) (hc : 0 ≤ c) (hA : 40 ≤ c * A)
    (f : Directions) (a : Vertex L) :
    let lane := laneOfSizes f a scale.sizes
    let x := Real.exp (-w)
    let r := logRadius A L
    let ratio : ℝ := 257 / (1 / 512)
    let ε := individualTail L r C c + cavityTail L r C c * (2 * ratio + lane.M * L * ratio ^ 2)
    let K := 32 * C + 256 * C ^ 2
    (1 - ε) * eventMass (tupleLaw x) (lane.typeAt 0) ≤ eventMass (tupleLaw x)
      (fun t => lane.typeAt 0 t ∧ (∀ i, lane.goodAt (r - 1) i (lane.run i.val t)) ∧
        ¬Large (graph L) supDistance r (lane.run (lane.M + 2) t).1 ∧
        (∀ D, Whole (graph L) t.1 D → D.card ≤ lane.b) ∧
        (∀ D, Whole (graph L) (lane.run (lane.M + 2) t).1 D → D.card ≤ lane.b)) ∧
      ε ≤ (K + K * (2 * ratio + ratio ^ 2)) * ((lane.M : ℝ) + 2) / (L : ℝ) ^ 29 := by
  intro lane x r ratio ε K
  let τ := r - 1
  have radius : τ + 1 = r := scale.radius_eq
  have cut : 4 * τ + 2 < L := scale.sizes.room_box
  have gap : τ + 2 < 3 * lane.b := scale.sizes.separation_margin
  have room : 2 * τ < L := by omega
  have hL := scale.sizes.torus
  have bg : boxEdgeBound τ ≤ lane.b := boxEdgeBound_mono (Nat.sub_le _ _)
  have small : 4 * (2 * τ + 1) ^ 4 < L := bg.trans_lt scale.sizes.background_smaller
  have tail : individualTail L (τ + 1) C c ≤ 1 / 32 := by rw [radius]; exact scale.tail_small
  constructor
  · have good := lane_good_probability_from_decay lane hL cut gap small hw hC hc scale.homogeneous_decay tail
    dsimp only at good
    rw [radius] at good
    refine good.trans (eventMass_mono (tupleLaw_nonneg (Real.exp_pos (-w)).le) ?_)
    rintro t ⟨initial,all,terminal⟩
    have endSmall := lane_good_endpoint_components_le lane hL room bg t all (by rwa [radius])
    exact ⟨initial,all,terminal,endSmall.1,endSmall.2⟩
  · exact lane_good_logarithmic_error L lane.M (by omega) hC hc hA (by positivity)

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayColdConsequences

-- P1 SOURCE PaperA.RelayCriticalIncidentEmbedding block
/-
module

public import PaperA.RelayCriticalPlusCenters

/-! The all-plus conditional law depends only on the interior vertices
and all incident bonds, including bonds to exterior fixed spins. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.Ising

variable {V W E F : Type*} [Fintype V] [Fintype W] [Fintype E] [Fintype F]

def mapInteriorVerts (i : V ↪ W) (S : Finset V) : ↥S ≃ ↥(S.map i) :=
  Equiv.ofBijective (fun u => ⟨i u.val,Finset.mem_map.mpr ⟨u.val,u.property,rfl⟩⟩)
    ⟨fun a b h => Subtype.ext (i.injective (congrArg Subtype.val h)), by
      intro b
      obtain ⟨a,ha,hab⟩ := Finset.mem_map.mp b.property
      exact ⟨⟨a,ha⟩,Subtype.ext hab⟩⟩

private def plusRelativeWeight (G : Graph V E) (K : E → ℝ) (s : Bits V) : ℝ :=
  Real.exp (∑ e, K e * (spinSign (s (G.src e)+s (G.dst e))-1))

omit [Fintype V] in
private theorem isingWeight_eq_relative_times (G : Graph V E) (K : E → ℝ) (s : Bits V) :
    isingWeight G K s = plusRelativeWeight G K s * Real.exp (∑ e, K e) := by
  unfold isingWeight plusRelativeWeight
  rw [← Real.exp_add]
  simp_rw [mul_sub,mul_one,Finset.sum_sub_distrib,sub_add_cancel]

omit [Fintype V] in
private theorem exteriorConditionalSpinMass_plus_relative (G : Graph V E) (S : Finset V) (K : E → ℝ)
    (s : Bits (↥S)) :
    exteriorConditionalSpinMass G S K 0 s =
      plusRelativeWeight G K (fillInteriorSpins S 0 s) /
        ∑ t : Bits (↥S), plusRelativeWeight G K (fillInteriorSpins S 0 t) := by
  unfold exteriorConditionalSpinMass
  simp_rw [isingWeight_eq_relative_times,← Finset.sum_mul]
  exact mul_div_mul_right _ _ (Real.exp_pos _).ne'

omit [Fintype V] [Fintype W] in
private theorem fillPlus_image (i : V ↪ W) (S : Finset V) (s : Bits (↥(S.map i))) (v : V) :
    fillInteriorSpins (S.map i) 0 s (i v) =
      fillInteriorSpins S 0 (fun u => s (mapInteriorVerts i S u)) v := by
  by_cases hv : v ∈ S
  · simp [fillInteriorSpins,hv]
    rfl
  · simp [fillInteriorSpins,hv]

omit [Fintype V] [Fintype W] in
/-- Comparison with an actual lattice cube need only preserve all bonds
that touch its variable spins. Frozen-exterior bonds cancel on normalization. -/
theorem conditionalCenterMean_allPlus_of_incident_embedding (G : Graph V E) (H : Graph W F)
    (S : Finset V) (i : V ↪ W) (j : E ↪ F) (K : E → ℝ) (J : F → ℝ)
    (hK : ∀ e, J (j e) = K e)
    (hEnds : ∀ e,
      (H.src (j e) = i (G.src e) ∧ H.dst (j e) = i (G.dst e)) ∨
      (H.src (j e) = i (G.dst e) ∧ H.dst (j e) = i (G.src e)))
    (hCover : ∀ f, H.src f ∈ S.map i ∨ H.dst f ∈ S.map i → f ∈ Set.range j)
    (u : ↥S) :
    conditionalCenterMean H (S.map i) J (mapInteriorVerts i S u) 0 =
      conditionalCenterMean G S K u 0 := by
  let relabel := mapInteriorVerts i S
  let eSpin : Bits (↥(S.map i)) ≃ Bits (↥S) :=
    { toFun := fun s u => s (relabel u)
      invFun := fun s w => s (relabel.symm w)
      left_inv := fun s => by funext w; simp
      right_inv := fun s => by funext v; simp }
  have hW (s : Bits (↥(S.map i))) :
      plusRelativeWeight H J (fillInteriorSpins (S.map i) 0 s) =
        plusRelativeWeight G K (fillInteriorSpins S 0 (eSpin s)) := by
    let σ := fillInteriorSpins (S.map i) 0 s
    let τ := fillInteriorSpins S 0 (eSpin s)
    let w (f : F) := J f * (spinSign (σ (H.src f)+σ (H.dst f))-1)
    apply congrArg Real.exp
    calc
      (∑ f : F, w f) = ∑ f ∈ Finset.univ.map j, w f := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro f _ hf
        have hn : f ∉ Set.range j := by simpa using hf
        have hs : H.src f ∉ S.map i := fun h => hn (hCover f (Or.inl h))
        have hd : H.dst f ∉ S.map i := fun h => hn (hCover f (Or.inr h))
        unfold w σ fillInteriorSpins
        rw [dite_eq_right hs,dite_eq_right hd]
        simp [spinSign_zero]
      _ = ∑ e : E, K e * (spinSign (τ (G.src e)+τ (G.dst e))-1) := by
        rw [Finset.sum_map]
        apply Finset.sum_congr rfl
        intro e _
        rcases hEnds e with ⟨ha,hb⟩ | ⟨ha,hb⟩
        · simp only [w,ha,hb,hK,σ,fillPlus_image]
          rfl
        · simp only [w,ha,hb,hK,σ,fillPlus_image]
          rw [add_comm]
          rfl
  unfold conditionalCenterMean
  simp_rw [exteriorConditionalSpinMass_plus_relative,hW]
  rw [Equiv.sum_comp eSpin (fun t => plusRelativeWeight G K (fillInteriorSpins S 0 t))]
  exact Equiv.sum_comp eSpin (fun t => spinSign (t u) *
    (plusRelativeWeight G K (fillInteriorSpins S 0 t) /
      ∑ v : Bits (↥S), plusRelativeWeight G K (fillInteriorSpins S 0 v)))

end
end PaperA.Ising.StaticWinding





-/
-- P1 END PaperA.RelayCriticalIncidentEmbedding

-- P1 SOURCE PaperA.RelayCriticalProtectionAtPair block
/-
module

public import PaperA.RelayCriticalProtectionBound
public import PaperA.RelayCriticalArmLocality
public import PaperA.IsingFiniteSet

/-! The finite physical and decoded critical-protection bounds for all
homogeneous cold-side penalties follow from a bound on the single
critical axial two-point function. Incoming decoder locality is proved. -/

@[expose] public section
namespace PaperA.CompletePauliLift
noncomputable section
open scoped Classical NNReal Fin.NatCast Matrix
open Matrix PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus
open PaperA.ThermalFrame PaperA.ThermalFrameBridge PaperA.ThermalDynamics
open PaperA.NativePauli PaperA.NativeCheckAlgebra PaperA.NativeDavies PaperA.DiamondNorm
open PaperA.Relay.Current

variable {L : ℕ} [NeZero L]

private theorem positive_tanh_of_positive_critical {Kc : ℝ≥0} (hK : 0 < (Kc : ℝ)) :
    0 < Real.tanh (Kc : ℝ) := by
  rw [Real.tanh_eq]
  exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith)))
    (add_pos (Real.exp_pos _) (Real.exp_pos _))

theorem criticalAxialPair_le_criticalCoupling {w : ℝ} {Kc : ℝ≥0} (hK : 0 < (Kc : ℝ))
    (cold : -Real.log (Real.tanh (Kc : ℝ)) ≤ w) :
    criticalAxialPair L (currentCoupling w) ≤ criticalAxialPair L Kc := by
  let x := Real.tanh (Kc : ℝ)
  have xPos : 0 < x := positive_tanh_of_positive_critical hK
  have xLt : x < 1 := Real.tanh_lt_one _
  have hw : 0 < w := (neg_pos.mpr (Real.log_neg xPos xLt)).trans_le cold
  have hx : Real.exp (-w) ≤ x :=
    (Real.exp_le_exp.mpr (show -w ≤ Real.log x by dsimp [x] at *; linarith)).trans_eq (Real.exp_log xPos)
  let d := axialDisplacement (0 : Axis) ((2 * (L / 16) : ℕ) : Fin L)
  change isingCorrelation (graph L) (fun _ => (currentCoupling w : ℝ)) 0 d ≤
    isingCorrelation (graph L) (fun _ => (Kc : ℝ)) 0 d
  rw [isingCorrelation_eq_source (graph L) (fun _ => (currentCoupling w : ℝ))
    (fun _ => (currentCoupling w).property),
    isingCorrelation_eq_source (graph L) (fun _ => (Kc : ℝ)) (fun _ => Kc.property),
    tanh_currentCoupling hw]
  simpa only [sourceCorrelationOn_univ] using
    sourceCorrelationOn_mono (graph L) Finset.univ (fun _ => (Real.exp_pos (-w)).le)
      (fun _ => xLt.le) (fun _ => hx) (0 : Vertex L) d

/-- Conditional form of crit:prop:protection on the full cold side. One
critical axial two-point bound supplies a constant valid for every
finite homogeneous penalty above the critical penalty. -/
theorem native_critical_protection_of_critical_pair (hL : 5 ≤ L) (large : 16 ≤ L)
    {w : ℝ} {Kc : ℝ≥0} (hK : 0 < (Kc : ℝ)) (cold : -Real.log (Real.tanh (Kc : ℝ)) ≤ w)
    (rates : SingleFaceKMSRates (L := L)) (HLS : NativeOperator L)
    (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : nativeSyndromeProjector hL zeroSyndrome * V = V)
    (C : ℝ) (criticalPair : criticalAxialPair L Kc ≤ C*(Real.log L)^5/(L : ℝ)^2)
    (t : ℝ) (ht : 0 ≤ t) :
    let R := canonicalR1BFullData hL
    let W := (fun _ : Edge (Fin L) => w)
    let E := encodedEvolution hL W W rates.rate HLS R V t
    let cap := min 2 ((12288*C)*rates.gamma0*t*(L : ℝ)^2*(Real.log L)^5)
    diamondNorm (E - thermalEncoder hL R W W V) ≤ cap ∧
      diamondNorm ((nativePrescribedRecovery hL R V hV hCode).val.comp E - LinearMap.id) ≤ cap := by
  have xPos := positive_tanh_of_positive_critical hK
  have hw : 0 < w := (neg_pos.mpr (Real.log_neg xPos (Real.tanh_lt_one _))).trans_le cold
  exact native_critical_errors_le_log_fifth hL hw rates HLS ha hs V hV hCode
    (canonicalR1B_increment_zero_of_no_critical_arm hL large) C
    ((criticalAxialPair_le_criticalCoupling hK cold).trans criticalPair) t ht

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.RelayCriticalProtectionAtPair

-- P1 SOURCE PaperA.RelayDensityJointSector block
/-
module

public import PaperA.RelayDensityUniform
public import PaperA.RelayCavityIndependence

/-! The untouched CSS sector factors out of the selected-sector
conditioning and has its original marginal at every slot. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Cubical PaperA.FiniteBadEvents
open PaperA.Relay.Marked PaperA.Relay.Exchange

variable {L : ℕ} [NeZero L]

def Lane.conditionedJointMass {U : Type*} [Fintype U] (lane : Lane L) (x : ℝ) (τ : ℕ)
    (T : LaneTuple lane → LaneTuple lane) (ν : U → ℝ) (s : Finset (Bond L)) (u : U) : ℝ :=
  let law := fun p : LaneTuple lane × U => tupleLaw x p.1 * ν p.2
  eventMass law (fun p => (lane.densityDomain τ p.1 ∧ (T p.1).1 = s) ∧ p.2 = u) /
    eventMass law (fun p => lane.densityDomain τ p.1 ∧ True)

theorem Lane.conditioned_joint_mass_eq {U : Type*} [Fintype U] (lane : Lane L) (x : ℝ) (τ : ℕ)
    (T : LaneTuple lane → LaneTuple lane) (ν : U → ℝ) (mass : ∑ u, ν u = 1)
    (s : Finset (Bond L)) (u : U) :
    lane.conditionedJointMass x τ T ν s u = lane.conditionedFirstMass x τ T s * ν u := by
  dsimp only [Lane.conditionedJointMass, Lane.conditionedFirstMass]
  rw [eventMass_product (tupleLaw x) ν (fun t => lane.densityDomain τ t ∧ (T t).1 = s) (· = u),
    eventMass_product (tupleLaw x) ν (lane.densityDomain τ) (fun _ => True),eventMass_singleton]
  have total : eventMass ν (fun _ => True) = 1 := by simpa only [eventMass,ite_true] using mass
  rw [total,mul_one,mul_div_right_comm]

theorem Lane.conditioned_joint_density {U : Type*} [Fintype U] (lane : Lane L)
    {x : ℝ} (τ : ℕ) (T : LaneTuple lane → LaneTuple lane) (ν : U → ℝ)
    (mass : ∑ u, ν u = 1) (s : Finset (Bond L)) (u : U) (hu : 0 ≤ ν u) {D : ℝ}
    (bound : lane.conditionedFirstMass x τ T s ≤ D * sectorLaw L x s) :
    lane.conditionedJointMass x τ T ν s u ≤ D * (sectorLaw L x s * ν u) := by
  rw [lane.conditioned_joint_mass_eq x τ T ν mass s u]
  exact lane.conditioned_density_with_independent_sector τ T s ν u hu bound

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayDensityJointSector

-- P1 SOURCE PaperA.RelayDensityStaticBridge block
/-
module

public import PaperA.RelaySpectatorScan
public import PaperA.RelayActiveFailure
public import PaperA.IsingStaticProtectionComparison

/-! A whole winding spectator gives a charged subchain of the partner in
the zero sector. Its mass is bounded by the squared static class ratios. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Cubical PaperA.FiniteBadEvents
open PaperA.Ising.StaticWinding PaperA.Ising.Xi
open PaperA.Relay.Current PaperA.Relay.Marked PaperA.Relay.Exchange

variable {L : ℕ} [NeZero L]

theorem eventMass_sector_eq_zeroClassSupportProbability (w : ℝ) (P : Finset (Bond L) → Prop) :
    eventMass (sectorLaw L (Real.exp (-w))) P = zeroClassSupportProbability L w P := by
  let x := Real.exp (-w)
  let G := graph L
  let f := nullPoint G (fun _ => x) h
  let valid (X : Finset (Bond L)) := even G (edgeBits X) ∧ h (edgeBits X) = 0
  have point (X : Finset (Bond L)) : f X = if valid X then x ^ X.card else 0 := by
    change nullPoint G (fun _ => x) h X = _
    rw [nullPoint_eq_weight_ite]
    have weight : sourceWeight (fun _ : Bond L => x) X = x ^ X.card := by simp [sourceWeight]
    rw [weight]
    by_cases v : valid X
    · have n : NullSubgraph G h X := v
      simp only [n,v,ite_true]
    · have n : ¬ NullSubgraph G h X := v
      simp only [n,v,ite_false]
  have events (Q : Finset (Bond L) → Prop) : eventMass f Q =
      ∑ S : EvenHomologyClass G h 0, if Q S.val then x ^ S.val.card else 0 := by
    have switch : eventMass f Q =
        eventMass (fun X => if Q X then x ^ X.card else 0) valid := by
      unfold eventMass
      apply Finset.sum_congr rfl
      intro X _
      rw [point]
      by_cases good : valid X <;> by_cases q : Q X <;> simp only [good,q,ite_true,ite_false]
    rw [switch]
    calc
      _ = ∑ X : Finset (Bond L), if valid X then (if Q X then x ^ X.card else 0) else 0 := by
        unfold eventMass
        apply Finset.sum_congr rfl
        intro X _
        by_cases good : valid X <;> simp only [good,ite_true,ite_false]
      _ = ∑ X ∈ Finset.univ.filter valid, if Q X then x ^ X.card else 0 := by
        exact (Finset.sum_filter (s := Finset.univ) valid (fun X => if Q X then x ^ X.card else 0)).symm
      _ = _ := Finset.sum_subtype _ (fun S => by simp [valid]) _
  have denominator : nullPartition G (fun _ => x) h = classPartition G (fun _ => w) h 0 := by
    rw [classPartition_eq_evenHomologyClass_sum]
    have same := events (fun _ => True)
    simpa only [eventMass,ite_true,nullPartition] using same
  change eventMass (fun X => f X / nullPartition G (fun _ => x) h) P = _
  rw [eventMass_div,events P,denominator]
  rfl

theorem whole_winding_gives_charged_subchain {X : Finset (Bond L)}
    (evenX : even (graph L) (edgeBits X))
    (winding : hasNonzeroWindingComponent X) : hasNonzeroChargedSubchain X := by
  obtain ⟨A,whole,nz⟩ := winding
  exact ⟨h (edgeBits A),nz,⟨⟨A,boundary_of_closed_subset whole.subset whole.closed evenX,rfl⟩,whole.subset⟩⟩

theorem charged_subchain_gives_nonliftability (hL : 5 ≤ L) {X : Finset (Bond L)}
    (charged : hasNonzeroChargedSubchain X) : NonliftableSupport X := by
  rintro ⟨sheets,lift⟩
  obtain ⟨b,nonzero,U,sub⟩ := charged
  let cycle : cycles (graph L) X := ⟨edgeBits U.val,U.property.1,fun e none => by
    rw [edgeBits,ite_eq_right (fun he => none (sub he))]⟩
  exact nonzero (U.property.2.symm.trans (supported_winding_eq_zero_of_consistent_lift hL X sheets lift cycle))

theorem winding_partner_event_le_nonliftable (hL : 5 ≤ L) (w : ℝ) :
    eventMass (sectorLaw L (Real.exp (-w))) hasNonzeroWindingComponent ≤
      zeroClassSupportProbability L w NonliftableSupport := by
  let x := Real.exp (-w)
  rw [← eventMass_sector_eq_zeroClassSupportProbability w NonliftableSupport]
  unfold eventMass
  apply Finset.sum_le_sum
  intro X _
  by_cases good : hasNonzeroWindingComponent X
  · by_cases phys : physical (edgeBits X)
    · have h := charged_subchain_gives_nonliftability hL
        (whole_winding_gives_charged_subchain ((physical_iff hL _).mp phys).1 good)
      simp only [good,h,ite_true,le_rfl]
    · have zero := sectorLaw_zero_of_not_physical hL x X phys
      rw [zero,ite_eq_left good,ite_self]
  · rw [ite_eq_right good]
    split
    · exact sectorLaw_nonneg L (Real.exp_pos _).le X
    · exact le_rfl

theorem winding_partner_event_le_squared_static_bound (hL : 5 ≤ L) {w : ℝ} (hw : 0 < w)
    (decay : FreeLimitSubcriticalDecay (Real.exp (-w))) :
    let m := nativeAxialMass (Real.exp_pos (-w)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le))
    eventMass (sectorLaw L (Real.exp (-w))) hasNonzeroWindingComponent ≤
      15 * (windingPrefactor L * Real.exp (-(m * (L : ℝ)))) ^ 2 := by
  intro m
  have bound := native_marked_bridge_near_bound hL hw decay 0 (fun S => hasNonzeroWindingComponent S.val) (by
    intro S marked
    obtain ⟨b,hb,hS⟩ := whole_winding_gives_charged_subchain S.property.1 marked
    exact ⟨b,hb,∅,by simp,by simpa only [Finset.union_empty] using hS⟩)
  rw [eventMass_sector_eq_zeroClassSupportProbability]
  simpa only [zeroClassSupportProbability,Nat.mul_zero,pow_zero,one_mul] using bound

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayDensityStaticBridge

-- P1 SOURCE PaperA.RelayFKBoundaryMagnetization block
/-
module

public import PaperA.RelayCriticalSeparatedMeans
public import PaperA.RelayFKPivotalCut
public import PaperA.FKLocalBoundaryComparison
public import PaperA.IsingFiniteSet

/-! Free FK boundary arms are dominated by the all-plus Ising center
magnetization. Wiring the boundary identifies a single ghost spin. -/

@[expose] public section
namespace PaperA.FK
noncomputable section
open scoped Classical BigOperators
open PaperA.Ising PaperA.Ising.StaticWinding

variable {V E : Type*} [Fintype V] [Fintype E]

def variableInterior (B : Finset V) : Finset V := Finset.univ \ B

omit [Fintype E] in
theorem mem_variableInterior (B : Finset V) (v : V) :
    v ∈ variableInterior B ↔ v ∉ B := by simp [variableInterior]

omit [Fintype E] in
private def wiredSpinEquiv (B : Finset V) :
    (Bit × Bits (↥(variableInterior B))) ≃ Bits (BoundaryVertex (· ∈ B)) where
  toFun p := Sum.elim (fun _ => p.1) fun v =>
    p.2 ⟨v.val,(mem_variableInterior B v.val).mpr v.property⟩ + p.1
  invFun q := (q (.inl ()),fun v =>
    q (.inr ⟨v.val,(mem_variableInterior B v.val).mp v.property⟩) - q (.inl ()))
  left_inv p := by
    apply Prod.ext
    · rfl
    · funext v
      exact add_sub_cancel_right _ _
  right_inv q := by
    funext v
    cases v with
    | inl v => cases v; rfl
    | inr v => exact sub_add_cancel _ _

omit [Fintype E] in
private theorem wiredSpinEquiv_vertex (B : Finset V) (s : Bit × Bits (↥(variableInterior B))) (v : V) :
    wiredSpinEquiv B s (boundaryVertex (· ∈ B) v) =
      fillInteriorSpins (variableInterior B) 0 s.2 v + s.1 := by
  by_cases hv : v ∈ B
  · have hn : v ∉ variableInterior B := fun h => (mem_variableInterior B v).mp h hv
    rw [boundaryVertex_eq_wired hv]
    simp [wiredSpinEquiv,fillInteriorSpins,hn]
  · have hi : v ∈ variableInterior B := (mem_variableInterior B v).mpr hv
    rw [boundaryVertex_eq_free hv]
    simp [wiredSpinEquiv,fillInteriorSpins,hi]

omit [Fintype V] [Fintype E] in
private theorem reach_collapseBoundary (G : Graph V E) (P : V → Prop) (ω : Finset E)
    {u v : V} (hr : Reach G ω u v) :
    Reach (G.collapseBoundary P) ω (boundaryVertex P u) (boundaryVertex P v) := by
  induction hr with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨e,he,ends⟩ := step
    refine ih.tail ⟨e,he,?_⟩
    rcases ends with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> simp [Graph.collapseBoundary,ha,hb]

set_option maxHeartbeats 1000000 in
theorem isingCorrelation_wired_eq_plus_center (G : Graph V E) (B : Finset V) (K : E → ℝ)
    (u : ↥(variableInterior B)) :
    isingCorrelation (G.collapseBoundary (· ∈ B)) K (boundaryVertex (· ∈ B) u.val) (.inl ()) =
      conditionalCenterMean G (variableInterior B) K u 0 := by
  let _ : DecidableEq (BoundaryVertex (· ∈ B)) := Classical.decEq _
  let S := variableInterior B
  let J := G.collapseBoundary (· ∈ B)
  let W := BoundaryVertex (· ∈ B)
  let w (s : Bits (↥S)) := isingWeight G K (fillInteriorSpins S 0 s)
  let a := boundaryVertex (· ∈ B) u.val
  let g : W := .inl ()
  have shifted (p : Bit × Bits (↥S)) (e : E) :
      wiredSpinEquiv B p (J.src e) + wiredSpinEquiv B p (J.dst e) =
        fillInteriorSpins S 0 p.2 (G.src e) + fillInteriorSpins S 0 p.2 (G.dst e) := by
    change wiredSpinEquiv B p (boundaryVertex (· ∈ B) (G.src e)) +
      wiredSpinEquiv B p (boundaryVertex (· ∈ B) (G.dst e)) = _
    rw [wiredSpinEquiv_vertex,wiredSpinEquiv_vertex]
    calc
      _ = (fillInteriorSpins S 0 p.2 (G.src e) + fillInteriorSpins S 0 p.2 (G.dst e)) +
          (p.1+p.1) := by dsimp [S]; abel
      _ = _ := by rw [ZModModule.add_self,add_zero]
  have weights (p : Bit × Bits (↥S)) : isingWeight J K (wiredSpinEquiv B p) = w p.2 := by
    simp only [w,isingWeight,shifted]
  have inserted (p : Bit × Bits (↥S)) :
      spinSign (wiredSpinEquiv B p a + wiredSpinEquiv B p g) = spinSign (p.2 u) := by
    have hg : wiredSpinEquiv B p g = p.1 := rfl
    rw [hg,show a = boundaryVertex (· ∈ B) u.val from rfl,wiredSpinEquiv_vertex]
    rw [add_assoc,ZModModule.add_self,add_zero]
    simp [fillInteriorSpins,u.property]
  have Z : (∑ q : Bits (BoundaryVertex (· ∈ B)), isingWeight J K q) =
      (Fintype.card Bit : ℝ) * ∑ s : Bits (↥S), w s := by
    rw [← Equiv.sum_comp (wiredSpinEquiv B) (isingWeight J K),Fintype.sum_prod_type]
    simp only [weights,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    congr 1
  have N : (∑ q : Bits (BoundaryVertex (· ∈ B)), spinSign (q a+q g) * isingWeight J K q) =
      (Fintype.card Bit : ℝ) * ∑ s : Bits (↥S), spinSign (s u) * w s := by
    rw [← Equiv.sum_comp (wiredSpinEquiv B) (fun q => spinSign (q a+q g) * isingWeight J K q),
      Fintype.sum_prod_type]
    simp only [inserted,weights,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    congr 1
  unfold isingCorrelation
  change (∑ q : Bits (BoundaryVertex (· ∈ B)), spinSign (q a+q g) * isingWeight J K q) /
      (∑ q : Bits (BoundaryVertex (· ∈ B)), isingWeight J K q) = _
  rw [N,Z,mul_div_mul_left _ _ (by positivity : (Fintype.card Bit : ℝ) ≠ 0)]
  unfold conditionalCenterMean exteriorConditionalSpinMass
  rw [Finset.sum_div]
  apply Finset.sum_congr (by ext s; simp)
  intro s _
  exact mul_div_assoc _ _ _

theorem fk_reachSet_le_plus_center (G : Graph V E) (B : Finset V) (hub : V) (hHub : hub ∈ B)
    (K : E → ℝ) (hK : ∀ e, 0 ≤ K e) (u : ↥(variableInterior B)) :
    graphEvent G (bondFromActivity fun e => Real.tanh (K e)) (fun ω => reachSet G B ω u.val) ≤
      conditionalCenterMean G (variableInterior B) K u 0 := by
  let x (e : E) := Real.tanh (K e)
  have hx (e : E) : 0 ≤ x e ∧ x e ≤ 1 := by
    refine ⟨?_,(Real.tanh_lt_one _).le⟩
    change 0 ≤ Real.tanh (K e)
    rw [Real.tanh_eq]
    exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith [hK e])))
      (add_pos (Real.exp_pos _) (Real.exp_pos _)).le
  let J := G.collapseBoundary (· ∈ B)
  let a := boundaryVertex (· ∈ B) u.val
  let g : BoundaryVertex (· ∈ B) := .inl ()
  let F (ω : Finset E) := reachSet G B ω u.val
  have monotoneBoundary := graphEvent_le_collapseBoundary G (· ∈ B) hub hHub
    (bondFromActivity_mem x hx) F (fun _ _ h hR => reachSet_mono G B h hR)
  have force : graphEvent J (bondFromActivity x) F ≤ graphEvent J (bondFromActivity x) (fun ω => Reach J ω a g) := by
    apply graphEvent_mono_event J (bondFromActivity_mem x hx)
    rintro ω ⟨v,hv,hr⟩
    have h := reach_collapseBoundary G (· ∈ B) ω hr
    rw [boundaryVertex_eq_wired hv] at h
    exact h
  have inter := monotoneBoundary.trans force
  change graphEvent G (bondFromActivity x) F ≤ graphEvent J (bondFromActivity x) (fun ω => Reach J ω a g) at inter
  apply inter.trans
  rw [← sourceCorrelation_eq_fk_connected J x hx a g,← isingCorrelation_eq_source J K hK a g]
  exact (isingCorrelation_wired_eq_plus_center G B K u).le

end
end PaperA.FK






-/
-- P1 END PaperA.RelayFKBoundaryMagnetization

-- P1 SOURCE PaperA.RelayFKFiniteSharpness block
/-
module

public import PaperA.RelayFKPivotalCut
public import PaperA.RelayFKPivotalResponse
public import PaperA.IsingCertificateEmbedding

/-! No contracting finite set in a box forces a uniform lower response
of the free FK probability of connecting to its boundary. -/

@[expose] public section
namespace PaperA.FK
noncomputable section
open scoped Classical BigOperators
open PaperA.Ising PaperA.Ising.StaticWinding

variable {V E : Type*} [Fintype V] [Fintype E]

def finiteExitCoefficient (G : Graph V E) (x : ℝ) (S : Finset V) (u : V) : ℝ :=
  ∑ j : E × V × V, exitWeight G (fun _ => x) S u j

def fkActivityFromParameter (p : ℝ) : ℝ := p / (2-p)

theorem fkActivityFromParameter_properties {p : ℝ} (hp : 0 ≤ p) (h₁ : p < 1) :
    0 ≤ fkActivityFromParameter p ∧ fkActivityFromParameter p ≤ 1 ∧
      2 * fkActivityFromParameter p / (1 + fkActivityFromParameter p) = p := by
  have hd : 0 < 2-p := by linarith
  have hx : 0 ≤ fkActivityFromParameter p := div_nonneg hp hd.le
  refine ⟨hx,?_ ,?_⟩
  · exact (div_le_iff₀ hd).mpr (by linarith)
  · unfold fkActivityFromParameter
    field_simp
    ring

private theorem restricted_source_eq_interior_reach (G : Graph V E) (S : Finset V)
    {p : ℝ} (hp : 0 ≤ p) (hp₁ : p < 1) (u a : ↥S) :
    sourceCorrelationOn G (fun _ => fkActivityFromParameter p) (internalEdges G S) u.val a.val =
      graphEvent (interiorGraph G S) (fun _ => p) (fun η => Reach (interiorGraph G S) η u a) := by
  let i := sharpnessInteriorEmbedding G S
  have edges : (Finset.univ : Finset (InteriorBond G S)).map i.edge = internalEdges G S := by
    ext e
    simp only [Finset.mem_map,Finset.mem_univ,true_and,internalEdges,Finset.mem_filter]
    change e ∈ Set.range i.edge ↔ _
    exact mem_sharpnessInterior_range G S e
  have h := i.sourceCorrelationOn_map (fun _ => fkActivityFromParameter p) Finset.univ u a
  change sourceCorrelationOn G (fun _ => fkActivityFromParameter p)
    (Finset.univ.map i.edge) u.val a.val = _ at h
  rw [← edges,h,sourceCorrelationOn_univ]
  obtain ⟨hn,ho,hr⟩ := fkActivityFromParameter_properties hp hp₁
  change sourceCorrelation (interiorGraph G S) (fun _ => fkActivityFromParameter p) u a = _
  rw [sourceCorrelation_eq_fk_connected _ _ (fun _ => ⟨hn,ho⟩)]
  have he : bondFromActivity (fun _ : InteriorBond G S => fkActivityFromParameter p) = fun _ => p := by
    funext e
    exact hr
  rw [he]

private theorem exit_sum_of_crossing (G : Graph V E) (S : Finset V) (u : V) (x : ℝ)
    (e : E) {a b : V} (h : Crosses G S e a b) :
    (∑ v : V, ∑ z : V, exitWeight G (fun _ => x) S u (e,v,z)) =
      x * sourceCorrelationOn G (fun _ => x) (internalEdges G S) u a := by
  have unique (v z : V) : Crosses G S e v z ↔ v = a ∧ z = b := by
    constructor
    · intro other
      have ha := h.1
      have hb := h.2.1
      have hv := other.1
      have hz := other.2.1
      rcases h.2.2 with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;>
        rcases other.2.2 with ⟨g₁,g₂⟩ | ⟨g₁,g₂⟩
      · exact ⟨g₁.symm.trans h₁,g₂.symm.trans h₂⟩
      · exact (hb ((g₂.symm.trans h₂) ▸ hv)).elim
      · exact (hb ((g₁.symm.trans h₁) ▸ hv)).elim
      · exact ⟨g₂.symm.trans h₂,g₁.symm.trans h₁⟩
    · rintro ⟨rfl,rfl⟩
      exact h
  have term (v z : V) : exitWeight G (fun _ => x) S u (e,v,z) =
      if v = a ∧ z = b then x * sourceCorrelationOn G (fun _ => x) (internalEdges G S) u a else 0 := by
    by_cases h : v = a ∧ z = b
    · obtain ⟨rfl,rfl⟩ := h
      rw [exitWeight,ite_eq_left ((unique _ _).mpr ⟨rfl,rfl⟩)]
      simp
    · rw [exitWeight,ite_eq_right (fun k => h ((unique _ _).mp k)),ite_eq_right h]
  simp_rw [term]
  simp [ite_and]

private def supportedCuts (B : Finset V) (u : V) : Finset (Finset V) :=
  Finset.univ.filter fun S => u ∈ S ∧ Disjoint S B

private theorem graphEvent_sum_unreached (G : Graph V E) (p : E → ℝ)
    (B : Finset V) (u : V) (A : Finset E → Prop) (support : ∀ ω, A ω → ¬reachSet G B ω u) :
    graphEvent G p A = ∑ S ∈ supportedCuts B u,
      graphEvent G p (fun ω => A ω ∧ unreachedVertices G B ω = S) := by
  unfold graphEvent
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : A ω
  · have hs : unreachedVertices G B ω ∈ supportedCuts B u := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (mem_unreachedVertices G B ω u).mpr (support ω h),unreachedVertices_disjoint G B ω⟩
    simp only [h,true_and,ite_true,Finset.sum_ite_eq,hs]
  · simp [h]

private theorem exit_times_cutMass_le_pivotal (G : Graph V E) {p : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    (B S : Finset V) {u : V} (hu : u ∈ S) (e : E) :
    (∑ a : V, ∑ b : V, exitWeight G (fun _ => fkActivityFromParameter p) S u (e,a,b)) *
      graphEvent G (fun _ => p) (fun ω => unreachedVertices G B ω = S) ≤
    fkActivityFromParameter p * graphEvent G (fun _ => p)
      (fun ω => (¬reachSet G B ω u ∧ reachSet G B (insert e ω) u) ∧ unreachedVertices G B ω = S) := by
  let x := fkActivityFromParameter p
  let A (ω : Finset E) := unreachedVertices G B ω = S
  let pivot (ω : Finset E) := ¬reachSet G B ω u ∧ reachSet G B (insert e ω) u
  have hx : 0 ≤ x := (fkActivityFromParameter_properties hp.le hp₁).1
  have unit : admissible (fun _ : E => p) := fun _ => ⟨hp.le,hp₁.le⟩
  by_cases crossing : ∃ a b, Crosses G S e a b
  · obtain ⟨a,b,crossing⟩ := crossing
    let i := sharpnessInteriorEmbedding G S
    let P (η : Finset (InteriorBond G S)) := Reach (interiorGraph G S) η ⟨u,hu⟩ ⟨a,crossing.1⟩
    have ext (ξ ω : Finset E) (agree : i.agreesOutside ξ ω) : A ξ ↔ A ω := by
      refine ⟨fun h => unreachedVertices_eq_of_agreesOutside G B S ξ ω h agree,fun h => ?_⟩
      exact unreachedVertices_eq_of_agreesOutside G B S ω ξ h (fun f hf => (agree f hf).symm)
    have h := graphEvent_restrict_ge_on_exterior_event i (fun _ => ⟨hp,hp₁⟩) A ext P
      (fun _ _ h hr => reach_mono _ h hr)
    have mono : graphEvent G (fun _ => p) (fun ω => A ω ∧ P (i.restrict ω)) ≤
        graphEvent G (fun _ => p) (fun ω => pivot ω ∧ A ω) :=
      graphEvent_mono_event G unit fun ω ⟨hA,hP⟩ =>
        ⟨closed_pivotal_of_cut_crossing G B S ω hA hu crossing hP,hA⟩
    rw [exit_sum_of_crossing G S u x e crossing]
    have eq := restricted_source_eq_interior_reach G S hp.le hp₁ ⟨u,hu⟩ ⟨a,crossing.1⟩
    change sourceCorrelationOn G (fun _ => x) (internalEdges G S) u a =
      graphEvent (interiorGraph G S) (fun _ => p) P at eq
    change (x*sourceCorrelationOn G (fun _ => x) (internalEdges G S) u a) *
      graphEvent G (fun _ => p) A ≤ x * graphEvent G (fun _ => p) (fun ω => pivot ω ∧ A ω)
    rw [eq,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.trans mono) hx
  · have zero (a b : V) : exitWeight G (fun _ => x) S u (e,a,b) = 0 := by
      rw [exitWeight,ite_eq_right (fun h => crossing ⟨a,b,h⟩)]
    change (∑ a : V, ∑ b : V, exitWeight G (fun _ => x) S u (e,a,b)) *
      graphEvent G (fun _ => p) A ≤ x * graphEvent G (fun _ => p) (fun ω => pivot ω ∧ A ω)
    simp_rw [zero,Finset.sum_const_zero,zero_mul]
    apply mul_nonneg hx
    unfold graphEvent
    apply Finset.sum_nonneg
    intro ω _
    split
    · exact graphLaw_nonneg G unit _
    · exact le_rfl

set_option maxHeartbeats 1000000 in
theorem failure_le_sum_closed_pivotal_of_no_contraction (G : Graph V E) (B : Finset V) (u : V)
    {p : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    (noCert : ∀ S : Finset V, u ∈ S → Disjoint S B → 1 ≤ finiteExitCoefficient G (fkActivityFromParameter p) S u) :
    graphEvent G (fun _ => p) (fun ω => ¬reachSet G B ω u) ≤
      ∑ e, closedPivotalMass G (fun _ => p) (fun ω => ¬reachSet G B ω u) e := by
  let x := fkActivityFromParameter p
  let q := fun _ : E => p
  let D (ω : Finset E) := ¬reachSet G B ω u
  let M (S : Finset V) := graphEvent G q (fun ω => unreachedVertices G B ω = S)
  let pivot (e : E) (ω : Finset E) := D ω ∧ reachSet G B (insert e ω) u
  let cuts := supportedCuts B u
  have unit : admissible q := fun _ => ⟨hp.le,hp₁.le⟩
  have nonneg (A : Finset E → Prop) : 0 ≤ graphEvent G q A := by
    unfold graphEvent
    apply Finset.sum_nonneg
    intro ω _
    split
    · exact graphLaw_nonneg G unit _
    · exact le_rfl
  have parts : graphEvent G q D = ∑ S ∈ cuts, M S := by
    rw [graphEvent_sum_unreached G q B u D (fun _ h => h)]
    apply Finset.sum_congr rfl
    intro S hS
    have hu := (Finset.mem_filter.mp hS).2.1
    have eq : (fun ω => D ω ∧ unreachedVertices G B ω = S) =
        (fun ω => unreachedVertices G B ω = S) := by
      funext ω
      exact propext ⟨And.right,fun h => ⟨(mem_unreachedVertices G B ω u).mp (h.symm ▸ hu),h⟩⟩
    rw [eq]
  have pivparts (e : E) : graphEvent G q (pivot e) =
      ∑ S ∈ cuts, graphEvent G q (fun ω => pivot e ω ∧ unreachedVertices G B ω = S) :=
    graphEvent_sum_unreached G q B u _ (fun _ h => h.1)
  have heqp (e : E) : closedPivotalMass G q D e = graphEvent G q (pivot e) := by
    unfold closedPivotalMass
    congr 1
    funext ω
    exact propext (and_congr_right (fun _ => not_not))
  calc
    graphEvent G q D = ∑ S ∈ cuts, M S := parts
    _ ≤ ∑ S ∈ cuts, finiteExitCoefficient G x S u * M S := by
      apply Finset.sum_le_sum
      intro S hS
      have h := (Finset.mem_filter.mp hS).2
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (noCert S h.1 h.2) (nonneg _)
    _ = ∑ e, ∑ S ∈ cuts, (∑ a : V, ∑ b : V, exitWeight G (fun _ => x) S u (e,a,b)) * M S := by
      unfold finiteExitCoefficient
      simp only [Fintype.sum_prod_type,Finset.sum_mul]
      exact Finset.sum_comm
    _ ≤ ∑ e, ∑ S ∈ cuts, x * graphEvent G q (fun ω => pivot e ω ∧ unreachedVertices G B ω = S) := by
      apply Finset.sum_le_sum
      intro e _
      exact Finset.sum_le_sum fun S hS =>
        exit_times_cutMass_le_pivotal G hp hp₁ B S (Finset.mem_filter.mp hS).2.1 e
    _ = x * ∑ e, closedPivotalMass G q D e := by simp_rw [← Finset.mul_sum,← pivparts,heqp]
    _ ≤ _ := mul_le_of_le_one_left (Finset.sum_nonneg fun e _ => by rw [heqp]; exact nonneg _)
      (fkActivityFromParameter_properties hp.le hp₁).2.1

theorem deriv_log_fk_failure_le_of_no_contraction (G : Graph V E) (B : Finset V) {u : V}
    (hu : u ∉ B) {p : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    (noCert : ∀ S : Finset V, u ∈ S → Disjoint S B → 1 ≤ finiteExitCoefficient G (fkActivityFromParameter p) S u) :
    deriv (fun t => Real.log (graphEvent G (fun _ => t) (fun ω => ¬reachSet G B ω u))) p ≤ -(1/2 : ℝ) := by
  let D (ω : Finset E) := ¬reachSet G B ω u
  have empty : D ∅ := by
    rintro ⟨v,hv,hr⟩
    have eq : u = v := by
      induction hr with
      | refl => rfl
      | tail _ step _ => obtain ⟨e,he,_⟩ := step; exact (Finset.notMem_empty e he).elim
    exact hu (eq.symm ▸ hv)
  have hpos := graphEvent_pos_of_empty G (fun _ => ⟨hp.le,hp₁⟩) D empty
  have h := deriv_log_graphEvent_le_closed_pivotal G D
    (fun _ _ sub h hr => h (reachSet_mono G B sub hr)) hp hp₁ hpos
  apply h.trans
  apply (div_le_iff₀ (mul_pos (by norm_num) hpos)).mpr
  have lower := failure_le_sum_closed_pivotal_of_no_contraction G B u hp hp₁ noCert
  change graphEvent G (fun _ => p) D ≤ _ at lower
  linarith only [lower]

end
end PaperA.FK


-/
-- P1 END PaperA.RelayFKFiniteSharpness

-- P1 SOURCE PaperA.RelayLaneScanDensity block
/-
module

public import PaperA.RelayLaneScanSchedule
public import PaperA.RelayDensityRate
public import PaperA.IsingXiExplicitDecay

/-! Appendix U, relay:lem:density, on the constructed native scan.
The subcritical free-limit estimate remains an explicit input. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical Topology
open Filter PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus
open PaperA.Ising.StaticWinding PaperA.Ising.Xi
open PaperA.ThermalDynamics PaperA.Relay.Tube PaperA.Relay.Density

def NativeScanDensityStatement {w : ℝ} (hw : 0 < w) (α δ : ℝ) (f : Directions) : Prop :=
    let x := Real.exp (-w)
    let mass := nativeAxialMass (Real.exp_pos (-w)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le))
    ∃ (m : ℕ), 0 < m ∧ ∃ A > (0 : ℝ), ∃ C > (0 : ℝ), ∃ c > (0 : ℝ),
      40 < c * A ∧ ∀ᶠ L : ℕ in atTop, ∀ [NeZero L],
        ∃ scale : ColdScale L m w C c A, ∀ a : Vertex L,
          let lane := laneOfSizes f a scale.sizes
          let r := logRadius A L
          let τ := r - 1
          let C₀ := (1 - scheduleLoss L lane.M r C c)⁻¹
          let D := Real.exp ((2 * mass + 4 * α + δ) * L)
          ∃ fits : LaneSweepFits lane τ (nativeScanBudget L),
            (∀ n, (n = 0 ∨ n = lane.M + 2) → ∀ s,
              lane.conditionedFirstMass x τ (lane.run n) s ≤ C₀ * sectorLaw L x s) ∧
            C₀ - 1 ≤ 6 * scheduleLossConstant C / (L : ℝ)^28 ∧
            (∀ i : Fin (lane.M + 2), ∀ n : ℕ,
              let mask := fun X => faceWordMask ((stageFaceWord lane scale.sizes.torus i τ (fits.room i) X).take n)
              Function.Injective (lane.scanAt i mask) ∧
                ∀ (s u : Finset (Bond L)) (physS : physical (edgeBits s)) (physU : physical (edgeBits u)),
                  lane.conditionedJointMass x τ (lane.scanAt i mask) (sectorLaw L x) s u ≤
                    D * (syndromeGibbsLaw (fun _ => w) (fun _ => w)).weight
                      (Ising.Torus.physicalSectorsEquiv (⟨edgeBits s,physS⟩,⟨edgeBits u,physU⟩)))

set_option maxHeartbeats 850000 in
theorem relay_actual_native_scan_density_eventually_of_free_limit {w α δ : ℝ} (hw : 0 < w)
    (freeDecay : FreeLimitSubcriticalDecay (Real.exp (-w))) (hα : 0 < α) (hδ : 0 < δ)
    (f : Directions) : NativeScanDensityStatement hw α δ f := by
  unfold NativeScanDensityStatement
  intro x mass
  obtain ⟨m,hm,A,hA,C,hC,c,hc,fast,density⟩ :=
    relay_fixed_slot_density_eventually_of_free_limit hw freeDecay hα hδ f
      (by norm_num : (0 : ℝ) ≤ 120) nativeScanBudget_eventually
  refine ⟨m,hm,A,hA,C,hC,c,hc,fast,?_⟩
  filter_upwards [density,eventually_lane_sweep_fits m hA] with L bounds numeric
  intro _
  obtain ⟨scale,proofs⟩ := bounds
  refine ⟨scale,fun a => ?_⟩
  let lane := laneOfSizes f a scale.sizes
  let τ := logRadius A L-1
  have fits : LaneSweepFits lane τ (nativeScanBudget L) := numeric f a scale.sizes
  obtain ⟨endpoints,shrinks,_,scans⟩ := proofs a
  refine ⟨fits,endpoints,shrinks,?_⟩
  intro i n mask
  have admissible : ScanPrefix lane τ i (nativeScanBudget L) mask :=
    scanPrefix_of_stageFaceWord lane scale.sizes.torus i scale.sizes.room_box scale.sizes.separation_margin
      (fits.room i) (fits.fit i) fits.wide (fits.cap i) n
  refine ⟨lane.scanAt_injective i mask,fun s u physS physU => ?_⟩
  exact lane.conditioned_joint_density_native scale.sizes.torus w τ (lane.scanAt i mask) s u physS physU
    (scans i mask admissible s)

theorem relay_actual_native_scan_density_eventually_of_seven_activity_lt_one
    {w α δ : ℝ} (hw : 0 < w) (cold : 7 * Real.exp (-w) < 1)
    (hα : 0 < α) (hδ : 0 < δ) (f : Directions) : NativeScanDensityStatement hw α δ f :=
  relay_actual_native_scan_density_eventually_of_free_limit hw
    (freeLimitSubcriticalDecay_of_seven_activity_lt_one (Real.exp_pos _) cold) hα hδ f

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayLaneScanDensity

-- P1 SOURCE PaperA.RelayLatticeSharpnessBoxes block
/-
module

public import PaperA.RelayCriticalProtectionAtLatticeBox
public import PaperA.RelayFKBoundaryMagnetization
public import PaperA.RelayFKFiniteSharpness

/-! The finite free-box criterion and the standard plus-boundary cube
use the same nearest-neighbour lattice and its full incident edge set. -/

@[expose] public section
namespace PaperA.Ising.Xi
noncomputable section
open scoped Classical BigOperators NNReal
open PaperA.Cubical PaperA.FK PaperA.Ising.FreeLatticeBox PaperA.Ising.StaticWinding
open PaperA.CompletePauliLift

def boxOuterBoundary (n : ℕ) : Finset (BoxVertex n) :=
  Finset.univ.filter fun v => ∃ j : Axis, (v j).val = 0 ∨ (v j).val = 2*n

theorem not_mem_boxOuterBoundary_iff {n : ℕ} (u : BoxVertex n) :
    u ∉ boxOuterBoundary n ↔ ∀ j : Axis, 0 < (u j).val ∧ (u j).val < 2*n := by
  simp only [boxOuterBoundary,Finset.mem_filter,Finset.mem_univ,true_and,not_exists,not_or]
  constructor
  · intro h j
    have := (u j).isLt
    obtain ⟨hl,hr⟩ := h j
    omega
  · intro h j
    exact ⟨by have := (h j).1; omega,by have := (h j).2; omega⟩

theorem center_not_mem_boxOuterBoundary {n : ℕ} (h : 0 < n) :
    center n ∉ boxOuterBoundary n :=
  (not_mem_boxOuterBoundary_iff _).mpr fun j => by
    change 0 < n ∧ n < 2*n
    omega

def boxArmCenter (r : ℕ) : ↥(variableInterior (boxOuterBoundary (r+1))) :=
  ⟨center _, (mem_variableInterior _ _).mpr (center_not_mem_boxOuterBoundary (by omega))⟩

theorem latticeBoxPlus_eq_small_box (K : ℝ≥0) (r : ℕ) :
    latticeBoxPlus K r =
      conditionalCenterMean (boxGraph (r+1)) (variableInterior (boxOuterBoundary (r+1)))
        (fun _ => (K : ℝ)) (boxArmCenter r) 0 := by
  let S := variableInterior (boxOuterBoundary (r+1))
  let R := 4*r+1
  have fit : r+1 ≤ R := by dsimp [R]; omega
  let i := centerEmbedding fit
  have localBox : S = centeredCube (Nat.le_succ r) := by
    ext u
    rw [mem_variableInterior,not_mem_boxOuterBoundary_iff,mem_centeredCube]
    constructor <;> intro h j <;> have := h j <;> omega
  have mapSet : S.map i.vertex = latticePlusInterior r := by
    change S.map (centerVertices fit) = _
    rw [localBox,centeredCube_nested]
    ext u
    rw [mem_centeredCube]
    simp only [latticePlusInterior,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor <;> intro h j <;> have := h j <;> dsimp [R] at * <;> omega
  have covered (f : BoxBond R) :
      (boxGraph R).src f ∈ S.map i.vertex ∨ (boxGraph R).dst f ∈ S.map i.vertex →
        f ∈ Set.range i.edge :=
    centerEmbedding_covers_interior fit S
      (fun v hv => (not_mem_boxOuterBoundary_iff v).mp ((mem_variableInterior _ v).mp hv)) f
  have mean := conditionalCenterMean_allPlus_of_incident_embedding (boxGraph (r+1)) (boxGraph R)
    S i.vertex i.edge (fun _ => (K : ℝ)) (fun _ => (K : ℝ)) (fun _ => rfl)
    (fun e => Or.inl ⟨i.src_eq e,i.dst_eq e⟩) covered (boxArmCenter r)
  have transport (T : Finset (BoxVertex R)) (hT : S.map i.vertex = T)
      (v : ↥T) (hv : v.val = center R) :
      conditionalCenterMean (boxGraph R) T (fun _ => (K : ℝ)) v 0 =
        conditionalCenterMean (boxGraph (r+1)) S (fun _ => (K : ℝ)) (boxArmCenter r) 0 := by
    subst T
    have center_map : i.vertex (boxArmCenter r).val = center R := centerVertices_center fit
    have eq : v = mapInteriorVerts i.vertex S (boxArmCenter r) := Subtype.ext (hv.trans center_map.symm)
    rw [eq]
    exact mean
  exact transport _ mapSet (latticePlusCenter r) rfl

theorem box_free_arm_le_latticeBoxPlus (K : ℝ≥0) (r : ℕ) :
    graphEvent (boxGraph (r+1)) (bondFromActivity fun _ => Real.tanh (K : ℝ))
      (fun ω => reachSet (boxGraph (r+1)) (boxOuterBoundary (r+1)) ω (center (r+1))) ≤ latticeBoxPlus K r := by
  let hub : BoxVertex (r+1) := 0
  have hHub : hub ∈ boxOuterBoundary (r+1) := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,0,Or.inl rfl⟩
  rw [latticeBoxPlus_eq_small_box]
  exact fk_reachSet_le_plus_center _ _ hub hHub _ (fun _ => K.property) (boxArmCenter r)

theorem latticeSharpnessInput_of_box_exit_lt_one {K : ℝ} (n : ℕ) (S : Finset (BoxVertex n))
    (hRoot : center n ∈ S) (hInterior : Disjoint S (boxOuterBoundary n))
    (hExit : finiteExitCoefficient (boxGraph n) (Real.tanh K) S (center n) < 1) :
    LatticeSharpnessInput K := by
  let R := 4*n+1
  have fit : n ≤ R := by dsimp [R]; omega
  let i := centerEmbedding fit
  let T := S.map i.vertex
  let a := max (finiteExitCoefficient (boxGraph n) (Real.tanh K) S (center n)) 0
  let α := (a+1)/2
  have ha0 : 0 ≤ a := le_max_right _ _
  have ha1 : a < 1 := max_lt hExit (by norm_num)
  have covered (f : BoxBond R) :
      (boxGraph R).src f ∈ T ∨ (boxGraph R).dst f ∈ T → f ∈ Set.range i.edge :=
    centerEmbedding_covers_interior fit S (fun v hv =>
      (not_mem_boxOuterBoundary_iff v).mp (Finset.disjoint_left.mp hInterior hv)) f
  have center_map : i.vertex (center n) = center R := centerVertices_center fit
  have coeff := i.sum_exitWeight_map (fun _ => Real.tanh K) S (center n) covered
  rw [center_map] at coeff
  refine ⟨R,α,by dsimp [R]; omega,by dsimp [α]; linarith,
    by dsimp [α]; linarith,?_⟩
  refine ⟨⟨T,?_,?_,?_⟩⟩
  · exact Finset.mem_map.mpr ⟨center n,hRoot,center_map⟩
  · intro v hv
    obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hv
    change radialDistance R (centerVertices fit u) < R
    rw [centerVertices_radialDistance]
    have lower := radialDistance_le_four_mul n u
    dsimp [R]
    omega
  · change (∑ e, exitWeight (boxGraph R) (fun _ => Real.tanh K) (S.map i.vertex) (center R) e) ≤ α
    rw [coeff]
    change finiteExitCoefficient (boxGraph n) (Real.tanh K) S (center n) ≤ α
    have le : finiteExitCoefficient (boxGraph n) (Real.tanh K) S (center n) ≤ a := le_max_left _ _
    exact le.trans (show a ≤ α by dsimp [α]; linarith only [ha1])

end
end PaperA.Ising.Xi


-/
-- P1 END PaperA.RelayLatticeSharpnessBoxes

-- P1 SOURCE PaperA.RelayNativeGlobalDensity block
/-
module

public import PaperA.RelayNativeSlotLaw

/-! Appendix U's endpoint and all-slot density bounds on the actual
concatenated native scan, with the free-limit input made explicit. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical Topology
open Filter PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus
open PaperA.Ising.StaticWinding PaperA.Ising.Xi
open PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.Relay.Tube PaperA.Relay.Density PaperA.Relay.Current

private theorem slot_division (q r k : ℕ) (hq : 0 < q) (hr : 0 < r) (hk : k ≤ q*r) :
    ∃ (i : Fin q) (n : ℕ), n ≤ r ∧ k = i.val*r+n := by
  by_cases last : k = q*r
  · have eq : q-1+1 = q := by omega
    refine ⟨⟨q-1,by omega⟩,r,le_rfl,?_⟩
    change k = (q-1)*r+r
    calc
      k = q*r := last
      _ = (q-1+1)*r := congrArg (·*r) eq.symm
      _ = _ := by rw [Nat.add_mul,one_mul]
  · have hi : k/r < q := (Nat.div_lt_iff_lt_mul hr).mpr (by omega)
    exact ⟨⟨k/r,hi⟩,k%r,(Nat.mod_lt _ hr).le,by
      change k = k/r*r+k%r
      rw [mul_comm (k/r) r,Nat.div_add_mod]⟩

private theorem exists_syndrome_active_masks {L : ℕ} [NeZero L] (kind : PauliKind)
    (s : Syndrome (L := L)) :
    ∃ (S U : Finset (Bond L)) (pS : physical (edgeBits S)) (pU : physical (edgeBits U)),
      s = syndromeWithActiveMask kind ⟨edgeBits S,pS⟩ ⟨edgeBits U,pU⟩ := by
  obtain ⟨⟨A,B⟩,h⟩ := physicalSectorsEquiv.surjective s
  have mask (X : PhysicalSector L) : ∃ (T : Finset (Bond L)) (p : physical (edgeBits T)),
      (⟨edgeBits T,p⟩ : PhysicalSector L) = X := by
    refine ⟨edgeSupport X.val,?_,Subtype.ext (edgeBits_edgeSupport X.val)⟩
    rw [edgeBits_edgeSupport]
    exact X.property
  obtain ⟨S,pS,rfl⟩ := mask A
  obtain ⟨U,pU,rfl⟩ := mask B
  cases kind
  · exact ⟨U,S,pU,pS,h.symm⟩
  · exact ⟨S,U,pS,pU,h.symm⟩

/-- Transfer the exact endpoint and prefix caps from the active sector
to arbitrary physical syndromes at the actual global clock slots. -/
theorem native_global_slot_bounds_of_sector_slots {L : ℕ} [NeZero L]
    (lane : Lane L) (hL : 5 ≤ L) {τ B : ℕ} (cut : 4*τ+2 < L) (gap : τ+2 < 3*lane.b)
    (fits : LaneSweepFits lane τ B) (w C D : ℝ)
    (endpoint : ∀ j, (j = 0 ∨ j = lane.M+2) → ∀ S,
      lane.conditionedFirstMass (Real.exp (-w)) τ (lane.run j) S ≤ C * sectorLaw L (Real.exp (-w)) S)
    (scans : ∀ (i : Fin (lane.M+2)) (mask : Finset (Bond L) → Finset (Bond L)),
      ScanPrefix lane τ i B mask → ∀ S,
        lane.conditionedFirstMass (Real.exp (-w)) τ (lane.scanAt i mask) S ≤ D * sectorLaw L (Real.exp (-w)) S) :
    let x := Real.exp (-w)
    let π := (syndromeGibbsLaw (fun _ => w) (fun _ => w)).weight
    (∀ kind j, (j = 0 ∨ j = lane.M+2) → ∀ s,
      nativeGlobalSlotMass lane hL fits x kind (j*L^2) s ≤ C*π s) ∧
    (∀ kind k, k ≤ (lane.M+2)*L^2 → ∀ s,
      nativeGlobalSlotMass lane hL fits x kind k s ≤ D*π s) := by
  intro x π
  constructor
  · intro kind j hj s
    obtain ⟨S,U,pS,pU,rfl⟩ := exists_syndrome_active_masks kind s
    exact nativeGlobalSlotMass_le_endpoint_density lane hL cut gap fits _ _ kind j hj S U pS pU
      (endpoint j hj S)
  · intro kind k hk s
    obtain ⟨i,n,hn,rfl⟩ := slot_division (lane.M+2) (L^2) k (by omega)
      (pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) _) hk
    obtain ⟨S,U,pS,pU,rfl⟩ := exists_syndrome_active_masks kind s
    let mask := fun X => faceWordMask ((stageFaceWord lane hL i τ (fits.room i) X).take n)
    have admissible : ScanPrefix lane τ i B mask :=
      scanPrefix_of_stageFaceWord lane hL i cut gap (fits.room i) (fits.fit i) fits.wide (fits.cap i) n
    exact nativeGlobalSlotMass_le_bookkeeping_density lane hL cut gap fits _ _ kind i n hn S U pS pU
      (scans i mask admissible S)

def ActualNativeGlobalDensity {w : ℝ} (hw : 0 < w) (α δ : ℝ) (f : Directions) : Prop :=
  let x := Real.exp (-w)
  let μ := nativeAxialMass (Real.exp_pos (-w)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le))
  ∃ (m : ℕ), 0 < m ∧ ∃ A > (0 : ℝ), ∃ C > (0 : ℝ), ∃ c > (0 : ℝ),
    40 < c*A ∧ ∀ᶠ L : ℕ in atTop, ∀ [NeZero L],
      ∃ scale : ColdScale L m w C c A, ∀ a : Vertex L,
        let lane := laneOfSizes f a scale.sizes
        let r := logRadius A L
        let τ := r-1
        let C₀ := (1-scheduleLoss L lane.M r C c)⁻¹
        let D := Real.exp ((2*μ+4*α+δ)*L)
        let π := (syndromeGibbsLaw (fun _ => w) (fun _ => w)).weight
        ∃ fits : LaneSweepFits lane τ (nativeScanBudget L),
          C₀-1 ≤ 6*scheduleLossConstant C/(L : ℝ)^28 ∧
          (∀ kind j, (j = 0 ∨ j = lane.M+2) → ∀ s,
            nativeGlobalSlotMass lane scale.sizes.torus fits x kind (j*L^2) s ≤ C₀*π s) ∧
          (∀ kind k, k ≤ (lane.M+2)*L^2 → ∀ s,
            nativeGlobalSlotMass lane scale.sizes.torus fits x kind k s ≤ D*π s) ∧
          (∀ (i : Fin (lane.M+2)) n,
            let mask := fun X => faceWordMask ((stageFaceWord lane scale.sizes.torus i τ (fits.room i) X).take n)
            Function.Injective (lane.scanAt i mask))

set_option maxHeartbeats 1500000 in
theorem relay_actual_global_slot_density_eventually_of_free_limit {w α δ : ℝ} (hw : 0 < w)
    (freeDecay : FreeLimitSubcriticalDecay (Real.exp (-w))) (hα : 0 < α) (hδ : 0 < δ)
    (f : Directions) : ActualNativeGlobalDensity hw α δ f := by
  unfold ActualNativeGlobalDensity
  intro x μ
  obtain ⟨m,hm,A,hA,C,hC,c,hc,fast,density⟩ :=
    relay_fixed_slot_density_eventually_of_free_limit hw freeDecay hα hδ f
      (by norm_num : (0 : ℝ) ≤ 120) nativeScanBudget_eventually
  refine ⟨m,hm,A,hA,C,hC,c,hc,fast,?_⟩
  filter_upwards [density,eventually_lane_sweep_fits m hA] with L bounds numeric
  intro _
  obtain ⟨scale,proofs⟩ := bounds
  refine ⟨scale,fun a => ?_⟩
  let lane := laneOfSizes f a scale.sizes
  let τ := logRadius A L-1
  let fits : LaneSweepFits lane τ (nativeScanBudget L) := numeric f a scale.sizes
  let hL := scale.sizes.torus
  have cut := scale.sizes.room_box
  have gap := scale.sizes.separation_margin
  obtain ⟨endpoint,near,_,scans⟩ := proofs a
  have native := native_global_slot_bounds_of_sector_slots lane hL cut gap fits w _ _ endpoint scans
  refine ⟨fits,near,native.1,native.2,?_⟩
  · intro i n mask
    exact lane.scanAt_injective i mask

theorem relay_actual_global_slot_density_eventually_of_seven_activity_lt_one {w α δ : ℝ}
    (hw : 0 < w) (cold : 7*Real.exp (-w) < 1) (hα : 0 < α) (hδ : 0 < δ) (f : Directions) :
    ActualNativeGlobalDensity hw α δ f :=
  relay_actual_global_slot_density_eventually_of_free_limit hw
    (freeLimitSubcriticalDecay_of_seven_activity_lt_one (Real.exp_pos _) cold) hα hδ f

end
end PaperA.Relay.Scan

-/
-- P1 END PaperA.RelayNativeGlobalDensity

-- P1 SOURCE PaperA.RelayTubeProbability block
/-
module

public import PaperA.FKConditioning
public import PaperA.FKDecreasingTilt
public import PaperA.FKExteriorConditioning
public import PaperA.FKFiniteSprinkling
public import PaperA.FiniteBadEvents

/-! Finite probabilistic steps in relay:lem:tube. The geometry supplies
the box connections and the linear winding witness on the no-escape event. -/

@[expose] public section
namespace PaperA.FK

noncomputable section
open scoped BigOperators Classical
open PaperA.FiniteBadEvents

variable {V E W F : Type*} [Fintype V] [Fintype E] [Fintype W] [Fintype F]

private theorem eventMass_partition {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ)
    (A B : Ω → Prop) :
    eventMass μ (fun ω => A ω ∧ B ω) + eventMass μ (fun ω => ¬ A ω ∧ B ω) = eventMass μ B := by
  unfold eventMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases ha : A ω <;> by_cases hb : B ω <;> simp [ha, hb]

omit [Fintype W] [Fintype F] in
theorem graphEvent_inter_ge_mul (G : Graph V E) {p : E → ℝ} (hp : admissible p)
    (A B : Finset E → Prop)
    (hA : ∀ a b, a ⊆ b → A a → A b) (hB : ∀ a b, a ⊆ b → B a → B b) :
    graphEvent G p A * graphEvent G p B ≤ graphEvent G p (fun ω => A ω ∧ B ω) := by
  have h := graphEvent_inter_le_mul G hp A (fun ω => ¬ B ω) hA
    (fun a b hab hb ha => hb (hB a b hab ha))
  rw [graphEvent_compl G hp B] at h
  have hs : graphEvent G p (fun ω => A ω ∧ B ω) +
      graphEvent G p (fun ω => A ω ∧ ¬ B ω) = graphEvent G p A := by
    unfold graphEvent
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ω _
    by_cases ha : A ω <;> by_cases hb : B ω <;> simp [ha, hb]
  linarith only [h, hs]

omit [Fintype W] [Fintype F] in
theorem graphEvent_all_ge_prod (G : Graph V E) {p : E → ℝ} (hp : admissible p)
    {I : Type*} (indices : Finset I) (A : I → Finset E → Prop)
    (hA : ∀ i a b, a ⊆ b → A i a → A i b) :
    (∏ i ∈ indices, graphEvent G p (A i)) ≤
      graphEvent G p (fun ω => ∀ i ∈ indices, A i ω) := by
  classical
  induction indices using Finset.induction_on with
  | empty => simp [graphEvent, graphLaw_sum G hp]
  | @insert i T hi ih =>
    rw [Finset.prod_insert hi]
    have ha : 0 ≤ graphEvent G p (A i) := by
      apply Finset.sum_nonneg
      intro ω _
      split
      · exact graphLaw_nonneg G hp _
      · exact le_rfl
    have h := graphEvent_inter_ge_mul G hp (A i) (fun ω => ∀ j ∈ T, A j ω)
      (hA i) (fun a b hab hax j hj => hA j a b hab (hax j hj))
    have he : (fun ω => ∀ j ∈ insert i T, A j ω) = (fun ω => A i ω ∧ ∀ j ∈ T, A j ω) := by
      funext ω
      exact propext (by simp only [Finset.forall_mem_insert])
    rw [he]
    exact (mul_le_mul_of_nonneg_left ih ha).trans h

variable {G : Graph V E} {H : Graph W F}

abbrev Exterior (i : G.Embedding H) := {e : F // e ∉ Set.range i.edge}

def exteriorObservation (i : G.Embedding H) (ω : Finset F) : Finset (Exterior i) :=
  Finset.univ.filter fun e => e.val ∈ ω

/-- The FK lower bound survives intersection with any event measurable in
the exterior field. This is the finite conditioning step of the tube proof. -/
theorem graphEvent_inter_exterior_ge (i : G.Embedding H) {p : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    (A : Finset E → Prop) (hA : ∀ a b, a ⊆ b → A a → A b)
    (B : Finset (Exterior i) → Prop) :
    graphEvent G (fun _ => p) A * graphEvent H (fun _ => p) (fun ω => B (exteriorObservation i ω)) ≤
      graphEvent H (fun _ => p) (fun ω => A (i.restrict ω) ∧ B (exteriorObservation i ω)) := by
  let μ := graphLaw H (fun _ => p)
  let ext := exteriorObservation i
  let g := graphEvent G (fun _ => p) A
  have agree (t : Finset (Exterior i)) (ω : Finset F) :
      i.agreesOutside (t.map ⟨Subtype.val, Subtype.val_injective⟩) ω ↔ ext ω = t := by
    constructor
    · intro h
      ext e
      have he := h e.val e.property
      simpa [ext, exteriorObservation] using he
    · intro he e hn
      have h := Finset.ext_iff.mp he (⟨e, hn⟩ : Exterior i)
      have h' : e ∈ ω ↔ (⟨e, hn⟩ : Exterior i) ∈ t := by
        simpa [ext, exteriorObservation] using h
      rw [h']
      constructor
      · exact fun hz => Finset.mem_map_of_mem _ hz
      · intro hz
        obtain ⟨v, hv, heq⟩ := Finset.mem_map.mp hz
        exact (Subtype.ext heq : v = ⟨e, hn⟩) ▸ hv
  have hfiber (t : Finset (Exterior i)) :
      eventMass μ (fun ω => ¬ A (i.restrict ω) ∧ ext ω = t) ≤
        (1 - g) * eventMass μ (fun ω => ext ω = t) := by
    let rep : Finset F := t.map ⟨Subtype.val, Subtype.val_injective⟩
    have hd : 0 < eventMass μ (fun ω => ext ω = t) := by
      apply Finset.sum_pos'
      · intro ω _
        split
        · exact (graphLaw_const_pos H hp hp₁ _).le
        · exact le_rfl
      · have ho : ext rep = t := (agree t rep).1 (fun _ _ => Iff.rfl)
        refine ⟨rep, Finset.mem_univ _, ?_⟩
        simpa only [ho, ite_true] using graphLaw_const_pos H hp hp₁ rep
    have h := graphEvent_restrict_cond_exterior_ge i (fun _ => ⟨hp, hp₁⟩) rep A hA
    have h' : g ≤ (eventMass μ (fun ω => A (i.restrict ω) ∧ ext ω = t)) /
        eventMass μ (fun ω => ext ω = t) := by
      change g ≤ eventMass μ (fun ω => i.agreesOutside rep ω ∧ A (i.restrict ω)) /
        eventMass μ (i.agreesOutside rep) at h
      have he : i.agreesOutside rep = fun ω => ext ω = t :=
        funext fun ω => propext (agree t ω)
      rw [he] at h
      have hac : (fun ω => ext ω = t ∧ A (i.restrict ω)) =
          fun ω => A (i.restrict ω) ∧ ext ω = t := funext fun _ => propext and_comm
      rwa [hac] at h
    have hlo := (le_div_iff₀ hd).mp h'
    have hs := eventMass_partition μ (fun ω => A (i.restrict ω)) (fun ω => ext ω = t)
    linarith only [hlo, hs]
  have h := eventMass_inter_le_of_fiber μ ext (fun ω => ¬ A (i.restrict ω)) B (1 - g) hfiber
  have hs := eventMass_partition μ (fun ω => A (i.restrict ω)) (fun ω => B (ext ω))
  change g * eventMass μ (fun ω => B (ext ω)) ≤
    eventMass μ (fun ω => A (i.restrict ω) ∧ B (ext ω))
  linarith only [h, hs]

omit [Fintype V] [Fintype E] [Fintype W] [Fintype F] in
/-- A nonzero binary winding functional is uniform on the two parity values. -/
theorem uniform_one_of_nonzero {M : Type*} [AddCommGroup M] [Module Bit M] [Finite M]
    (H₀ : M →ₗ[Bit] Bit) (u : M) (hu : H₀ u = 1) :
    uniform (fun s : M => H₀ s = 1) = 1 / 2 := by
  let e : M ≃ LinearMap.ker H₀ × Bit :=
    { toFun := fun x => (⟨x - H₀ x • u, by simp [hu]⟩, H₀ x)
      invFun := fun z => z.1.val + z.2 • u
      left_inv := fun _ => sub_add_cancel _ _
      right_inv := by
        rintro ⟨x, b⟩
        have hx := LinearMap.mem_ker.mp x.property
        have hb : H₀ (x.val + b • u) = b := by simp [hx, hu]
        apply Prod.ext
        · apply Subtype.ext
          change x.val + b • u - H₀ (x.val + b • u) • u = x.val
          rw [hb, add_sub_cancel_right]
        · exact hb }
  let f : {x : M // H₀ x = 1} ≃ LinearMap.ker H₀ :=
    { toFun := fun x => ⟨x.val - u, by simp [x.property, hu]⟩
      invFun := fun x => ⟨x.val + u, by simp [LinearMap.mem_ker.mp x.property, hu]⟩
      left_inv := fun _ => Subtype.ext (sub_add_cancel _ _)
      right_inv := fun _ => Subtype.ext (add_sub_cancel_right _ _) }
  unfold uniform
  rw [Nat.card_congr f, Nat.card_congr e, Nat.card_prod, Nat.card_zmod]
  push_cast
  have hp : (0 : ℝ) < Nat.card (LinearMap.ker H₀) := by exact_mod_cast Nat.card_pos
  field_simp

omit [Fintype V] [Fintype W] [Fintype F] in
theorem evenEvent_ge_half_graphEvent (G : Graph V E) {p : E → ℝ} (hp : admissible p)
    (A : Finset E → Prop) (B : Bits E → Prop)
    (witness : ∀ ω, A ω → ∃ (H₀ : cycles G ω →ₗ[Bit] Bit) (u : cycles G ω),
      H₀ u = 1 ∧ ∀ s : cycles G ω, H₀ s = 1 → B s.val) :
    graphEvent G p A / 2 ≤ ∑ s, if B s then marginal G p s else 0 := by
  rw [← joint_event G p B, graphEvent, Finset.sum_div]
  apply Finset.sum_le_sum
  intro ω _
  by_cases ha : A ω
  · obtain ⟨H₀, u, hu, hB⟩ := witness ω ha
    rw [ite_eq_left ha, div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (graphLaw_nonneg G hp ω)
    have h := uniform_mono hB
    rw [uniform_one_of_nonzero H₀ u hu] at h
    simpa only [one_div] using h
  · rw [ite_eq_right ha, zero_div]
    exact mul_nonneg (graphLaw_nonneg G hp ω) (uniform_nonneg _)

omit [Fintype W] [Fintype F] in
theorem boxAndRemainder_mass_ge (G : Graph V E) {p x t : ℝ} (hp : 0 ≤ p ∧ p ≤ 1)
    (hx : 0 ≤ x ∧ x ≤ 1) (ht : 0 ≤ t) (L n : ℕ) (hn : 0 < n)
    (box : Fin (L / n) → Finset E → Prop) (tail : Fin (L % n) → E)
    (mono : ∀ j a b, a ⊆ b → box j a → box j b)
    (hbox : ∀ j, t ≤ graphEvent G (fun _ => p) (box j))
    (htail : ∀ j, x ≤ graphEvent G (fun _ => p) (fun ω => tail j ∈ ω)) :
    x ^ n * t ^ (L / n) ≤ graphEvent G (fun _ => p)
      (fun ω => (∀ j, box j ω) ∧ ∀ j, tail j ∈ ω) := by
  let p' : E → ℝ := fun _ => p
  have hlarge : t ^ (L / n) ≤ graphEvent G p' (fun ω => ∀ j, box j ω) := by
    have h := graphEvent_all_ge_prod G (fun _ => hp) Finset.univ box mono
    have hl := Finset.prod_le_prod₀ (s := Finset.univ) (fun j (_ : j ∈ Finset.univ) => ht)
      (fun j _ => hbox j)
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.mem_univ, true_implies]
      using hl.trans h
  have hsmall : x ^ n ≤ graphEvent G p' (fun ω => ∀ j, tail j ∈ ω) := by
    have h := graphEvent_all_ge_prod G (fun _ => hp) Finset.univ (fun j ω => tail j ∈ ω)
      (fun _ _ _ hab hj => hab hj)
    have hl := Finset.prod_le_prod₀ (s := Finset.univ) (fun j (_ : j ∈ Finset.univ) => hx.1)
      (fun j _ => htail j)
    have h' : x ^ (L % n) ≤ graphEvent G p' (fun ω => ∀ j, tail j ∈ ω) := by
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.mem_univ, true_implies]
        using hl.trans h
    exact (pow_le_pow_of_le_one hx.1 hx.2 (Nat.mod_lt L hn).le).trans h'
  rw [mul_comm]
  apply le_trans _ (graphEvent_inter_ge_mul G (fun _ => hp) _ _
    (fun a b hab ha j => mono j a b hab (ha j)) (fun a b hab ha j => hab (ha j)))
  exact mul_le_mul hlarge hsmall (pow_nonneg hx.1 _) ((pow_nonneg ht _).trans hlarge)

/-- The finite winding weight estimate, given the tube geometry and the
whole-component comparison with the unconditioned even-subgraph law. -/
theorem windingWeight_ge_of_tube_events (i : G.Embedding H) {p x t δ weight : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    (hx : 0 ≤ x ∧ x ≤ 1) (ht : 0 ≤ t) (hδ : δ ≤ 1) (L n : ℕ) (hn : 0 < n)
    (box : Fin (L / n) → Finset E → Prop) (tail : Fin (L % n) → E)
    (mono : ∀ j a b, a ⊆ b → box j a → box j b)
    (hbox : ∀ j, t ≤ graphEvent G (fun _ => p) (box j))
    (htail : ∀ j, x ≤ graphEvent G (fun _ => p) (fun ω => tail j ∈ ω))
    (escape : Finset (Exterior i) → Prop)
    (hescape : graphEvent H (fun _ => p) (fun ω => escape (exteriorObservation i ω)) ≤ δ)
    (whole : Bits F → Prop)
    (witness : ∀ ω, ((∀ j, box j (i.restrict ω)) ∧ ∀ j, tail j ∈ i.restrict ω) →
      ¬ escape (exteriorObservation i ω) → ∃ (H₀ : cycles H ω →ₗ[Bit] Bit) (u : cycles H ω),
        H₀ u = 1 ∧ ∀ s : cycles H ω, H₀ s = 1 → whole s.val)
    (hwhole : (∑ s, if whole s then marginal H (fun _ => p) s else 0) ≤ 16 * weight) :
    (1 - δ) * (x ^ n * t ^ (L / n)) / 32 ≤ weight := by
  let A (ω : Finset E) := (∀ j, box j ω) ∧ ∀ j, tail j ∈ ω
  let B (ω : Finset (Exterior i)) := ¬ escape ω
  let Good (ω : Finset F) := A (i.restrict ω) ∧ B (exteriorObservation i ω)
  let lower := x ^ n * t ^ (L / n)
  have hp' : 0 ≤ p ∧ p ≤ 1 := ⟨hp.le, hp₁.le⟩
  have ha : lower ≤ graphEvent G (fun _ => p) A :=
    boxAndRemainder_mass_ge G hp' hx ht L n hn box tail mono hbox htail
  have hb : 1 - δ ≤ graphEvent H (fun _ => p) (fun ω => B (exteriorObservation i ω)) := by
    change 1 - δ ≤ graphEvent H (fun _ => p) (fun ω => ¬ escape (exteriorObservation i ω))
    rw [graphEvent_compl H (fun _ => hp')]
    exact sub_le_sub_left hescape 1
  have hjoint : lower * (1 - δ) ≤ graphEvent H (fun _ => p) Good :=
    (mul_le_mul ha hb (sub_nonneg.mpr hδ)
      ((show 0 ≤ lower from mul_nonneg (pow_nonneg hx.1 _) (pow_nonneg ht _)).trans ha)).trans
      (graphEvent_inter_exterior_ge i hp hp₁ A
        (fun a b hab ha => ⟨fun j => mono j a b hab (ha.1 j), fun j => hab (ha.2 j)⟩) B)
  have hw : graphEvent H (fun _ => p) Good / 2 ≤ 16 * weight := by
    exact (evenEvent_ge_half_graphEvent H (fun _ => hp') Good whole
      (fun ω h => witness ω h.1 h.2)).trans hwhole
  have hl := (div_le_div_of_nonneg_right hjoint (by norm_num : (0 : ℝ) ≤ 2)).trans hw
  change (1 - δ) * lower / 32 ≤ weight
  nlinarith only [hl]

omit [Fintype V] [Fintype E] [Fintype W] [Fintype F] in
/-- Explicit positive constant for the eventual exponential lower
bound when the escape error is at most one half. -/
theorem windingWeight_exponential_from_finite {x t δ β weight : ℝ}
    (hx : 0 < x) (hβ : 0 ≤ β) (hδ : δ ≤ 1 / 2) (L n : ℕ)
    (ht : Real.exp (-β * n) ≤ t)
    (hfinite : (1 - δ) * (x ^ n * t ^ (L / n)) / 32 ≤ weight) :
    (x ^ n / 64) * Real.exp (-β * L) ≤ weight := by
  have hdiv : ((L / n : ℕ) : ℝ) * n ≤ L := by exact_mod_cast Nat.div_mul_le_self L n
  have he : Real.exp (-β * L) ≤ t ^ (L / n) := by
    calc
      _ ≤ Real.exp (((L / n : ℕ) : ℝ) * (-β * n)) := by
        apply Real.exp_le_exp.mpr
        have h := mul_le_mul_of_nonpos_left hdiv (neg_nonpos.mpr hβ)
        convert h using 1
        ring
      _ = Real.exp (-β * n) ^ (L / n) := Real.exp_nat_mul ..
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le ht _
  apply le_trans _ hfinite
  have h := mul_le_mul (by linarith : (1 / 2 : ℝ) ≤ 1 - δ)
    (mul_le_mul_of_nonneg_left he (pow_nonneg hx.le n)) (by positivity) (by linarith)
  nlinarith only [h]

end
end PaperA.FK
-/
-- P1 END PaperA.RelayTubeProbability
