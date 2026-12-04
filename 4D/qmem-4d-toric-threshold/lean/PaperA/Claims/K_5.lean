module

public import PaperA.RelayConcreteExchange
public import PaperA.RelayLaneScale
public import PaperA.RelayTypeTranslation

/-!
# K.5 · Full exchange and type transfer

Paper label: relay:lem:exchange.

Checked Lean declarations:
- `PaperA.Relay.Tube.eventually_lane_sizes`
- `PaperA.Relay.Tube.nucleation_on_lane`
- `PaperA.Relay.Tube.relay_on_lane`
- `PaperA.Relay.Tube.closure_on_lane`
- `PaperA.Relay.Tube.relay_partner_type_mass_eq`

The following Lean source blocks belong to this result. The build restores each
block to its original module so that shared imports and private declarations
retain their original scope.
-/

-- P1 SOURCE PaperA.IsingFiniteSet block
/-
module

public import PaperA.IsingFirstExit
public import PaperA.IsingSpinBond
public import PaperA.FKSubgraph
public import PaperA.GibbsRegionalTail

/-! Iterating the finite Simon–Lieb inequality with a local coefficient
certificate, and transferring the result to finite FK shell events. -/

@[expose] public section
namespace PaperA.Ising
noncomputable section
open scoped Classical BigOperators
open PaperA.FK

variable {V E : Type*} [Fintype V] [Fintype E]

theorem sourceCorrelation_eq_fk_connected (G : Graph V E) (x : E → ℝ)
    (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1) (u v : V) :
    sourceCorrelation G x u v =
      graphEvent G (bondFromActivity x) (fun A => Reach G A u v) :=
  (spinCorrelation_eq_sourceCorrelation G x (fun e => (hx e).1) u v).symm.trans
    (spinCorrelation_eq_fk_connected G (bondFromActivity x) u v)

theorem sourceCorrelation_nonneg (G : Graph V E) (x : E → ℝ) (hx : ∀ e, 0 ≤ x e)
    (u v : V) : 0 ≤ sourceCorrelation G x u v := by
  apply div_nonneg _ (sourceSum_zero_pos G x hx).le
  unfold sourceSum
  exact Finset.sum_nonneg fun A _ => by
    split
    · exact Finset.prod_nonneg fun e _ => hx e
    · exact le_rfl

theorem sourceCorrelationOn_nonneg (G : Graph V E) (x : E → ℝ) (hx : ∀ e, 0 ≤ x e)
    (A : Finset E) (u v : V) : 0 ≤ sourceCorrelationOn G x A u v := by
  simp only [sourceCorrelationOn, sourceSumOn_eq_zero_extension]
  exact sourceCorrelation_nonneg G _ (fun e => by split <;> first | exact hx e | rfl) u v

theorem sourceCorrelation_le_one (G : Graph V E) (x : E → ℝ) (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1)
    (u v : V) : sourceCorrelation G x u v ≤ 1 := by
  rw [sourceCorrelation_eq_fk_connected G x hx, ← graphLaw_sum G (bondFromActivity_mem x hx)]
  exact Finset.sum_le_sum fun A _ => by
    split
    · exact le_rfl
    · exact graphLaw_nonneg G (bondFromActivity_mem x hx) _

omit [Fintype V] [Fintype E] in
private theorem bondFromActivity_le {x y : E → ℝ} (hx : ∀ e, 0 ≤ x e)
    (hxy : ∀ e, x e ≤ y e) (e : E) : bondFromActivity x e ≤ bondFromActivity y e := by
  unfold bondFromActivity
  have h₁ : 0 < 1 + x e := by linarith [hx e]
  have h₂ : 0 < 1 + y e := by linarith [hx e, hxy e]
  apply (div_le_div_iff₀ h₁ h₂).mpr
  nlinarith only [hxy e]

theorem sourceCorrelationOn_mono (G : Graph V E) {x y : E → ℝ} (A : Finset E)
    (hx : ∀ e, 0 ≤ x e) (hy : ∀ e, y e ≤ 1) (hxy : ∀ e, x e ≤ y e) (u v : V) :
    sourceCorrelationOn G x A u v ≤ sourceCorrelationOn G y A u v := by
  let xA (e : E) := if e ∈ A then x e else 0
  let yA (e : E) := if e ∈ A then y e else 0
  have hxA (e : E) : 0 ≤ xA e ∧ xA e ≤ 1 := by
    by_cases h : e ∈ A
    · simpa [xA, h] using And.intro (hx e) ((hxy e).trans (hy e))
    · simp [xA, h]
  have hyA (e : E) : 0 ≤ yA e ∧ yA e ≤ 1 := by
    by_cases h : e ∈ A
    · simpa [yA, h] using And.intro ((hx e).trans (hxy e)) (hy e)
    · simp [yA, h]
  have hxyA : ∀ e, xA e ≤ yA e := by intro e; by_cases h : e ∈ A <;> simp [xA, yA, h, hxy]
  simp only [sourceCorrelationOn, sourceSumOn_eq_zero_extension]
  change sourceCorrelation G xA u v ≤ sourceCorrelation G yA u v
  rw [sourceCorrelation_eq_fk_connected G xA hxA, sourceCorrelation_eq_fk_connected G yA hyA]
  exact fk_monotone G (bondFromActivity_mem xA hxA) (bondFromActivity_mem yA hyA)
    (bondFromActivity_le (fun e => (hxA e).1) hxyA) _
    (fun _ _ h hr => reach_mono G h hr)

def exitWeight (G : Graph V E) (x : E → ℝ) (S : Finset V) (u : V)
    (j : E × V × V) : ℝ :=
  if Crosses G S j.1 j.2.1 j.2.2 then
    x j.1 * sourceCorrelationOn G x (internalEdges G S) u j.2.1 else 0

theorem exitWeight_mono (G : Graph V E) {x y : E → ℝ} (S : Finset V)
    (hx : ∀ e, 0 ≤ x e) (hy : ∀ e, y e ≤ 1) (hxy : ∀ e, x e ≤ y e)
    (u : V) (j : E × V × V) : exitWeight G x S u j ≤ exitWeight G y S u j := by
  unfold exitWeight
  split
  · exact mul_le_mul (hxy _) (sourceCorrelationOn_mono G _ hx hy hxy _ _)
      (sourceCorrelationOn_nonneg G _ hx _ _ _) ((hx _).trans (hxy _))
  · exact le_rfl

/-- Local homogeneous coefficients suffice on every translate, even though
the actual finite graph may have inhomogeneous activities. -/
theorem finite_set_correlation_bound (G : Graph V E) {x y : E → ℝ}
    (hx : ∀ e, 0 ≤ x e) (hy : ∀ e, y e ≤ 1) (hxy : ∀ e, x e ≤ y e)
    (distance : V → V → ℕ)
    (triangle : ∀ u b v, distance u v ≤ distance u b + distance b v)
    (neighbourhood : V → Finset V) {R : ℕ} (hR : 0 < R)
    (hroot : ∀ u, u ∈ neighbourhood u)
    (hnear : ∀ u a, a ∈ neighbourhood u → distance u a < R)
    (hexit : ∀ u e a b, Crosses G (neighbourhood u) e a b → distance u b ≤ R)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hcert : ∀ u, ∑ j : E × V × V, exitWeight G y (neighbourhood u) u j ≤ α) :
    ∀ u v, sourceCorrelation G x u v ≤ α ^ (distance u v / R) ∧
      sourceCorrelation G x u v ≤ α⁻¹ * Real.exp (-(GibbsRegional.isingDecay α R) * distance u v) := by
  have hx1 (e : E) : 0 ≤ x e ∧ x e ≤ 1 := ⟨hx e, (hxy e).trans (hy e)⟩
  have hbound (n : ℕ) : ∀ u v, n ≤ distance u v → sourceCorrelation G x u v ≤ α ^ (n / R) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro u v huv
      by_cases hn : n < R
      · simpa [Nat.div_eq_of_lt hn] using sourceCorrelation_le_one G x hx1 u v
      · have hv : v ∉ neighbourhood u := fun h => hn (huv.trans_lt (hnear u v h))
        have hstep := sourceCorrelation_le_first_exit G x hx (neighbourhood u) (hroot u) hv
        have hsum : (∑ j : E × V × V, exitWeight G x (neighbourhood u) u j) ≤ α :=
          (Finset.sum_le_sum fun j _ => exitWeight_mono G _ hx hy hxy u j).trans (hcert u)
        have hf : n / R = (n - R) / R + 1 := by
          conv_lhs => rw [← Nat.sub_add_cancel (Nat.le_of_not_gt hn)]
          exact Nat.add_div_right _ hR
        calc
          _ ≤ _ := hstep
          _ ≤ ∑ j : E × V × V, exitWeight G x (neighbourhood u) u j * α ^ ((n - R) / R) := by
            apply Finset.sum_le_sum
            intro j _
            by_cases hc : Crosses G (neighbourhood u) j.1 j.2.1 j.2.2
            · have hb := hexit u j.1 j.2.1 j.2.2 hc
              have hd := triangle u j.2.2 v
              have hsub : n - R ≤ distance j.2.2 v := by omega
              simp only [exitWeight, hc, ite_true]
              exact mul_le_mul_of_nonneg_left (ih (n - R) (by omega) _ _ hsub)
                (mul_nonneg (hx _) (sourceCorrelationOn_nonneg G x hx _ _ _))
            · simp [exitWeight, hc]
          _ ≤ α * α ^ ((n - R) / R) := by
            rw [← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right hsum (pow_nonneg hα.le _)
          _ = _ := by rw [hf, pow_succ, mul_comm]
  intro u v
  have h := hbound (distance u v) u v le_rfl
  exact ⟨h, h.trans (GibbsRegional.certificate_power_le hα hα1 hR _)⟩

omit [Fintype V] in
theorem graphEvent_exists_le {D : Type*} (G : Graph V E) {p : E → ℝ}
    (hp : admissible p) (S : Finset D) (A : D → Finset E → Prop) :
    graphEvent G p (fun ω => ∃ j ∈ S, A j ω) ≤ ∑ j ∈ S, graphEvent G p (A j) := by
  simp only [graphEvent]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro ω _
  have hω := graphLaw_nonneg G hp ω
  by_cases h : ∃ j ∈ S, A j ω
  · obtain ⟨j, hj, hj'⟩ := h
    rw [ite_eq_left ⟨j, hj, hj'⟩]
    exact (le_of_eq (ite_eq_left hj').symm).trans
      (Finset.single_le_sum (f := fun i => if A i ω then graphLaw G p ω else 0)
        (fun i _ => by split <;> first | exact hω | rfl) hj)
  · rw [ite_eq_right h]
    exact Finset.sum_nonneg fun j _ => by split <;> first | exact hω | rfl

/-- A finite FK shell event is controlled by one correlation per possible
first-hit vertex. The geometric first-hit implication can be applied before
this bound, retaining all graph connections across a periodic seam. -/
theorem fk_shell_bound (G : Graph V E) (x : E → ℝ) (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1)
    (distance : V → V → ℕ) (u : V) (shell : Finset V) {k R : ℕ} {α : ℝ}
    (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hd : ∀ v ∈ shell, k ≤ distance u v)
    (hCorr : ∀ v, sourceCorrelation G x u v ≤ α ^ (distance u v / R)) :
    graphEvent G (bondFromActivity x) (fun A => ∃ v ∈ shell, Reach G A u v) ≤
      (shell.card : ℝ) * α ^ (k / R) := by
  apply (graphEvent_exists_le G (bondFromActivity_mem x hx) shell _).trans
  calc
    _ = ∑ v ∈ shell, sourceCorrelation G x u v := by simp only [sourceCorrelation_eq_fk_connected G x hx]
    _ ≤ ∑ _v ∈ shell, α ^ (k / R) := Finset.sum_le_sum fun v hv =>
      (hCorr v).trans (pow_le_pow_of_le_one hα hα1 (Nat.div_le_div_right (hd v hv)))
    _ = _ := by simp

end
end PaperA.Ising
-/
-- P1 END PaperA.IsingFiniteSet

-- P1 SOURCE PaperA.IsingFirstExit block
/-
module

public import PaperA.IsingSourcePaths
public import PaperA.IsingSimonLiebAlgebra

/-! Finite first-exit switching. The original symmetric difference is recovered
from the outputs and the crossing bond, so the prefix is recoverable as well. -/

@[expose] public section
namespace PaperA.Ising
noncomputable section
open scoped Classical BigOperators symmDiff
open PaperA.FK

variable {V E : Type*} [Fintype V] [Fintype E]

def internalEdges (G : Graph V E) (S : Finset V) : Finset E :=
  Finset.univ.filter fun e => G.src e ∈ S ∧ G.dst e ∈ S

def Crosses (G : Graph V E) (S : Finset V) (e : E) (a b : V) : Prop :=
  a ∈ S ∧ b ∉ S ∧
    ((G.src e = a ∧ G.dst e = b) ∨ (G.src e = b ∧ G.dst e = a))

omit [Fintype V] [Fintype E] in
theorem Crosses.boundaryEnds {G : Graph V E} {S : Finset V} {e : E} {a b : V}
    (h : Crosses G S e a b) : twoSource (G.src e) (G.dst e) = twoSource a b := by
  rcases h.2.2 with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> simp [hs, hd, twoSource, add_comm]

omit [Fintype V] in
theorem Crosses.not_internal {G : Graph V E} {S : Finset V} {e : E} {a b : V}
    (h : Crosses G S e a b) : e ∉ internalEdges G S := by
  rcases h.2.2 with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> simp [internalEdges, hs, hd, h.2.1]

omit [Fintype V] in
private theorem Reach.exists_first_exit {G : Graph V E} {A : Finset E} {u v : V}
    (h : Reach G A u v) (S : Finset V) (hu : u ∈ S) (hv : v ∉ S) :
    ∃ e ∈ A, ∃ a b, Crosses G S e a b ∧ Reach G (A ∩ internalEdges G S) u a := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact (hv hu).elim
  | @head u w step rest ih =>
    obtain ⟨e, he, ends⟩ := step
    by_cases hw : w ∈ S
    · obtain ⟨f, hf, a, b, hc, hp⟩ := ih hw
      have hlocal : e ∈ internalEdges G S := by
        rcases ends with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> simp [internalEdges, hs, hd, hu, hw]
      exact ⟨f, hf, a, b, hc, hp.head ⟨e, Finset.mem_inter.mpr ⟨he, hlocal⟩, ends⟩⟩
    · exact ⟨e, he, u, w, ⟨hu, hw, ends⟩, .refl⟩

private structure Prefix (G : Graph V E) (S : Finset V) (u : V) (A : Finset E) where
  e : E
  a : V
  b : V
  path : Finset E
  crossing : Crosses G S e a b
  e_mem : e ∈ A
  path_mem : path ⊆ A ∩ internalEdges G S
  boundary : (incident G).mulVecLin (edgeBits path) = twoSource u a

private theorem exists_prefix (G : Graph V E) (S : Finset V) {u v : V} {A : Finset E}
    (hu : u ∈ S) (hv : v ∉ S) (hA : (incident G).mulVecLin (edgeBits A) = twoSource u v) :
    Nonempty (Prefix G S u A) := by
  obtain ⟨e, he, a, b, hc, hr⟩ := (reach_of_boundary hA).exists_first_exit S hu hv
  obtain ⟨P, T, hP, hp⟩ := hr.exists_simplePath
  exact ⟨⟨e, a, b, P, hc, he, hP, hp.boundary⟩⟩

omit [Fintype V] [Fintype E] in
theorem edgeBits_symmDiff (A B : Finset E) : edgeBits (A ∆ B) = edgeBits A + edgeBits B := by
  funext e
  by_cases ha : e ∈ A <;> by_cases hb : e ∈ B <;>
    simp [edgeBits, Finset.mem_symmDiff, ha, hb, show (1 : Bit) + 1 = 0 by decide]

omit [Fintype V] [Fintype E] in
private theorem twoSource_switch (u v a b : V) :
    twoSource u v + twoSource u a + twoSource a b = twoSource b v := by
  unfold twoSource
  calc
    _ = (Pi.single b 1 + Pi.single v 1) +
        ((Pi.single u 1 + Pi.single u 1) + (Pi.single a 1 + Pi.single a 1)) := by abel
    _ = _ := by simp [ZModModule.add_self]

omit [Fintype V] in
private theorem sourceWeight_switch (x : E → ℝ) {F H P : Finset E} (hP : P ⊆ F ∆ H) :
    sourceWeight x F * sourceWeight x H = sourceWeight x (F ∆ P) * sourceWeight x (H ∆ P) := by
  have hw (A : Finset E) : sourceWeight x A = ∏ e : E, if e ∈ A then x e else 1 := by
    rw [← Finset.prod_filter]
    simp [sourceWeight]
  simp only [hw, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro e _
  by_cases hp : e ∈ P
  · have hh := Finset.mem_symmDiff.mp (hP hp)
    rcases hh with ⟨hf, hh⟩ | ⟨hf, hh⟩ <;> simp [Finset.mem_symmDiff, hp, hf, hh, mul_comm]
  · simp [Finset.mem_symmDiff, hp]

omit [Fintype E] in
private theorem recover_diff (F H P : Finset E) (e : E) :
    ((((F ∆ P) ∆ {e}) ∆ (H ∆ P)) ∆ {e}) = F ∆ H := by
  ext a
  simp only [Finset.mem_symmDiff]
  tauto

omit [Fintype E] in
private theorem recover_left (F P : Finset E) (e : E) : (((F ∆ P) ∆ {e}) ∆ {e}) ∆ P = F := by
  ext a
  simp only [Finset.mem_symmDiff]
  tauto

omit [Fintype E] in
private theorem recover_right (H P : Finset E) : (H ∆ P) ∆ P = H := by
  ext a
  simp only [Finset.mem_symmDiff]
  tauto

def sourceSumOn (G : Graph V E) (x : E → ℝ) (allowed : Finset E) (ξ : Bits V) : ℝ :=
  ∑ A : Finset E, if A ⊆ allowed ∧ (incident G).mulVecLin (edgeBits A) = ξ
    then sourceWeight x A else 0

def sourceCorrelationOn (G : Graph V E) (x : E → ℝ) (allowed : Finset E)
    (u v : V) : ℝ :=
  sourceSumOn G x allowed (twoSource u v) / sourceSumOn G x allowed 0

theorem sourceSumOn_zero_pos (G : Graph V E) (x : E → ℝ) (hx : ∀ e, 0 ≤ x e)
    (allowed : Finset E) : 0 < sourceSumOn G x allowed 0 := by
  unfold sourceSumOn
  apply Finset.sum_pos' (fun A _ => by split <;> first | exact Finset.prod_nonneg (fun e _ => hx e) | rfl)
  refine ⟨∅, Finset.mem_univ _, ?_⟩
  have hz : edgeBits (∅ : Finset E) = 0 := by funext e; simp [edgeBits]
  simp [hz, sourceWeight]

theorem sourceSumOn_eq_zero_extension (G : Graph V E) (x : E → ℝ) (allowed : Finset E)
    (ξ : Bits V) :
    sourceSumOn G x allowed ξ = sourceSum G (fun e => if e ∈ allowed then x e else 0) ξ := by
  unfold sourceSumOn sourceSum
  apply Finset.sum_congr rfl
  intro A _
  by_cases h : (incident G).mulVecLin (edgeBits A) = ξ
  · by_cases hA : A ⊆ allowed
    · simp only [h, hA, and_self, ite_true]
      exact Finset.prod_congr rfl fun e he => (ite_eq_left (hA he)).symm
    · have hnot : ∃ e ∈ A, e ∉ allowed := by simpa [Finset.subset_iff] using hA
      obtain ⟨e, he, hnot⟩ := hnot
      have hz : sourceWeight (fun e => if e ∈ allowed then x e else 0) A = 0 :=
        Finset.prod_eq_zero he (by simp [hnot])
      simp only [h, hA, false_and, ite_false, ite_true, hz]
  · simp only [h, and_false, ite_false]

set_option maxHeartbeats 600000 in
/-- The finite Simon–Lieb inequality, proved by switching along a prefix of
the symmetric difference and removing its first crossing bond. -/
theorem sourceCorrelation_le_first_exit (G : Graph V E) (x : E → ℝ) (hx : ∀ e, 0 ≤ x e)
    (S : Finset V) {u v : V} (hu : u ∈ S) (hv : v ∉ S) :
    sourceCorrelation G x u v ≤ ∑ j : E × V × V,
      if Crosses G S j.1 j.2.1 j.2.2 then
        x j.1 * sourceCorrelationOn G x (internalEdges G S) u j.2.1 *
          sourceCorrelation G x j.2.2 v else 0 := by
  let within := internalEdges G S
  let B := (incident G).mulVecLin
  let InOK (p : Finset E × Finset E) : Prop :=
    B (edgeBits p.1) = twoSource u v ∧ p.2 ⊆ within ∧ B (edgeBits p.2) = 0
  let OutOK (q : (E × V × V) × Finset E × Finset E) : Prop :=
    Crosses G S q.1.1 q.1.2.1 q.1.2.2 ∧
      q.2.1 ⊆ within ∧ B (edgeBits q.2.1) = twoSource u q.1.2.1 ∧
      B (edgeBits q.2.2) = twoSource q.1.2.2 v
  let dom := Finset.univ.filter InOK
  let cod := Finset.univ.filter OutOK
  let inWeight (p : Finset E × Finset E) := sourceWeight x p.1 * sourceWeight x p.2
  let outWeight (q : (E × V × V) × Finset E × Finset E) :=
    x q.1.1 * sourceWeight x q.2.1 * sourceWeight x q.2.2
  let diff (p : Finset E × Finset E) := p.1 ∆ p.2
  have inValid (p : dom) : InOK p.val := (Finset.mem_filter.mp p.property).2
  have diffBoundary (p : dom) : B (edgeBits (diff p.val)) = twoSource u v := by
    have h := inValid p
    change B (edgeBits (p.val.1 ∆ p.val.2)) = _
    rw [edgeBits_symmDiff, map_add, h.1, h.2.2, add_zero]
  let chargeSupports := {A : Finset E // B (edgeBits A) = twoSource u v}
  let choose (A : chargeSupports) : Prefix G S u A.val :=
    Classical.choice (exists_prefix G S hu hv A.property)
  let K (p : dom) := choose ⟨diff p.val, diffBoundary p⟩
  let transfer (p : dom) : (E × V × V) × Finset E × Finset E :=
    (((K p).e, (K p).a, (K p).b), p.val.2 ∆ (K p).path, (p.val.1 ∆ (K p).path) ∆ {(K p).e})
  have hImage (p : dom) : transfer p ∈ cod := by
    have h := inValid p
    let k := K p
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, k.crossing, ?_, ?_, ?_⟩
    · exact SwitchingAlgebra.symmDiff_subset_of_subsets h.2.1
        (fun e he => (Finset.mem_inter.mp (k.path_mem he)).2)
    · change B (edgeBits (p.val.2 ∆ k.path)) = twoSource u k.a
      rw [edgeBits_symmDiff, map_add, h.2.2, zero_add]
      exact k.boundary
    · change B (edgeBits ((p.val.1 ∆ k.path) ∆ {k.e})) = twoSource k.b v
      rw [edgeBits_symmDiff, edgeBits_symmDiff, map_add, map_add, h.1, k.boundary]
      change twoSource u v + twoSource u k.a + (incident G).mulVecLin (edgeBits {k.e}) = _
      rw [boundary_singleton, k.crossing.boundaryEnds, twoSource_switch]
  have hinj : Function.Injective transfer := by
    intro p q hh
    have hrecover (p : dom) :
        ((transfer p).2.2 ∆ (transfer p).2.1) ∆ {(transfer p).1.1} = diff p.val :=
      recover_diff _ _ _ _
    have hd : diff p.val = diff q.val := by rw [← hrecover p, ← hrecover q, hh]
    have hP : (K p).path = (K q).path := by
      change (choose ⟨diff p.val, diffBoundary p⟩).path =
        (choose ⟨diff q.val, diffBoundary q⟩).path
      have hEq : (⟨diff p.val, diffBoundary p⟩ : chargeSupports) =
          ⟨diff q.val, diffBoundary q⟩ := Subtype.ext hd
      exact congrArg (fun A => (choose A).path) hEq
    apply Subtype.ext
    apply Prod.ext
    · have hf (p : dom) : (((transfer p).2.2 ∆ {(transfer p).1.1}) ∆ (K p).path) = p.val.1 :=
        recover_left _ _ _
      rw [← hf p, ← hf q, hh, hP]
    · have hf (p : dom) : ((transfer p).2.1 ∆ (K p).path) = p.val.2 := recover_right _ _
      rw [← hf p, ← hf q, hh, hP]
  have hweight (p : dom) : inWeight p.val = outWeight (transfer p) := by
    let k := K p
    have hsub : k.path ⊆ diff p.val := fun e he => (Finset.mem_inter.mp (k.path_mem he)).1
    have heH : k.e ∉ p.val.2 := fun h => k.crossing.not_internal ((inValid p).2.1 h)
    have heF : k.e ∈ p.val.1 := by
      rcases Finset.mem_symmDiff.mp k.e_mem with h | h
      · exact h.1
      · exact (heH h.1).elim
    have heP : k.e ∉ k.path := fun h =>
      k.crossing.not_internal ((Finset.mem_inter.mp (k.path_mem h)).2)
    have hmem : k.e ∈ p.val.1 ∆ k.path := Finset.mem_symmDiff.mpr (Or.inl ⟨heF, heP⟩)
    change sourceWeight x p.val.1 * sourceWeight x p.val.2 =
      x k.e * sourceWeight x (p.val.2 ∆ k.path) * sourceWeight x ((p.val.1 ∆ k.path) ∆ {k.e})
    rw [sourceWeight_switch x (show k.path ⊆ p.val.1 ∆ p.val.2 from hsub),
      ← SwitchingAlgebra.erase_eq_symmDiff_singleton _ hmem]
    have hDel : sourceWeight x (p.val.1 ∆ k.path) =
        sourceWeight x ((p.val.1 ∆ k.path).erase k.e) * x k.e :=
      (Finset.prod_erase_mul _ _ hmem).symm
    rw [hDel]
    ring
  have hmon : (∑ p ∈ dom, inWeight p) ≤ ∑ q ∈ cod, outWeight q := by
    rw [← Finset.sum_attach]
    apply Finset.sum_le_sum_of_injOn transfer
    · exact hinj.injOn
    · intro q hq
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hq
      exact hImage p
    · intro p _
      exact (hweight p).le
    · intro q _ _
      exact mul_nonneg (mul_nonneg (hx q.1.1) (Finset.prod_nonneg fun e _ => hx e))
        (Finset.prod_nonneg fun e _ => hx e)
  have hinput : (∑ p ∈ dom, inWeight p) = sourceSum G x (twoSource u v) * sourceSumOn G x within 0 := by
    dsimp only [dom]
    rw [Finset.sum_filter, Fintype.sum_prod_type, sourceSum, sourceSumOn, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro F _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro H _
    change (if B (edgeBits F) = twoSource u v ∧ H ⊆ within ∧ B (edgeBits H) = 0
      then sourceWeight x F * sourceWeight x H else 0) =
      (if B (edgeBits F) = twoSource u v then sourceWeight x F else 0) *
        (if H ⊆ within ∧ B (edgeBits H) = 0 then sourceWeight x H else 0)
    by_cases hF : B (edgeBits F) = twoSource u v <;>
      by_cases hH : H ⊆ within ∧ B (edgeBits H) = 0 <;>
      simp only [hF, hH, true_and, false_and, ite_true, ite_false, zero_mul, mul_zero]
  have houtput : (∑ q ∈ cod, outWeight q) = ∑ j : E × V × V,
      if Crosses G S j.1 j.2.1 j.2.2 then
        x j.1 * sourceSumOn G x within (twoSource u j.2.1) * sourceSum G x (twoSource j.2.2 v) else 0 := by
    dsimp only [cod]
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    rw [Fintype.sum_prod_type]
    by_cases hc : Crosses G S j.1 j.2.1 j.2.2
    · simp only [outWeight, hc, true_and, ite_true, sourceSumOn, sourceSum]
      conv_rhs => arg 1; rw [Finset.mul_sum]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro H _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro F _
      change (if H ⊆ within ∧ B (edgeBits H) = twoSource u j.2.1 ∧
          B (edgeBits F) = twoSource j.2.2 v
        then x j.1 * sourceWeight x H * sourceWeight x F else 0) =
        x j.1 * (if H ⊆ within ∧ B (edgeBits H) = twoSource u j.2.1 then sourceWeight x H else 0) *
          (if B (edgeBits F) = twoSource j.2.2 v then sourceWeight x F else 0)
      by_cases hsub : H ⊆ within <;>
        by_cases hH : B (edgeBits H) = twoSource u j.2.1 <;>
        by_cases hF : B (edgeBits F) = twoSource j.2.2 v <;>
        simp only [hsub, hF, hH, true_and, false_and, ite_true, ite_false, zero_mul, mul_zero]
    · simp only [hc, false_and, ite_false, Finset.sum_const_zero]
  rw [hinput, houtput] at hmon
  have hg := sourceSum_zero_pos G x hx
  have hl := sourceSumOn_zero_pos G x hx within
  refine le_of_mul_le_mul_right ?_ (mul_pos hl hg)
  calc
    sourceCorrelation G x u v * (sourceSumOn G x within 0 * sourceSum G x 0) =
        sourceSum G x (twoSource u v) * sourceSumOn G x within 0 := by
      unfold sourceCorrelation
      field_simp
    _ ≤ _ := hmon
    _ = _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hc : Crosses G S j.1 j.2.1 j.2.2
      · dsimp only [within] at hl ⊢
        simp only [hc, ite_true, sourceCorrelationOn, sourceCorrelation]
        field_simp
      · simp [hc]

end
end PaperA.Ising
-/
-- P1 END PaperA.IsingFirstExit

-- P1 SOURCE PaperA.IsingOrderedMemory block
/-
module

public import PaperA.IsingFiniteSet
public import PaperA.IsingProjectionTail
public import PaperA.IsingSyndromeMass

/-! The finite-torus certificate in the physical Gibbs syndrome measure, and
the ordered-phase memory estimate after the stated thermal interface. -/

@[expose] public section
namespace PaperA.Ising.Torus
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.FK.Torus PaperA.Cubical PaperA.Cubical.Grid

variable {L : ℕ} [NeZero L]

/-- The finite-set sharpness input transported to actual torus neighborhoods.
It is a coefficient bound on the homogeneous profiles on the same graph.
The finite Simon–Lieb inequality and the iteration are proved separately. -/
structure FiniteCertificate (L : ℕ) [NeZero L] (w : ℝ) (R : ℕ) (α : ℝ) where
  neighbourhood : Vertex L → Finset (Vertex L)
  root_mem : ∀ u, u ∈ neighbourhood u
  within_radius : ∀ u v, v ∈ neighbourhood u → distance u v < R
  crossing_sum : ∀ u,
    (∑ j : Bond L × Vertex L × Vertex L,
      exitWeight (graph L) (fun _ => Real.exp (-w)) (neighbourhood u) u j) ≤ α

theorem finite_certificate_torus_correlation (hL : 5 ≤ L) {w α : ℝ} {R : ℕ}
    (hw : 0 ≤ w) (hα : 0 < α) (hα1 : α < 1) (hR : 0 < R)
    (C : FiniteCertificate L w R α) (penalties : Bond L → ℝ)
    (hpenalties : ∀ e, w ≤ penalties e) :
    ∀ u v : Vertex L,
      sourceCorrelation (graph L) (fun e => Real.exp (-penalties e)) u v ≤ α ^ (distance u v / R) ∧
      sourceCorrelation (graph L) (fun e => Real.exp (-penalties e)) u v ≤
        α⁻¹ * Real.exp (-(GibbsRegional.isingDecay α R) * distance u v) := by
  apply finite_set_correlation_bound (graph L)
    (fun e => (Real.exp_pos (-penalties e)).le)
    (fun _ => Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw))
    (fun e => Real.exp_le_exp.mpr (neg_le_neg (hpenalties e)))
    distance distance_triangle C.neighbourhood hR C.root_mem C.within_radius _ hα hα1 C.crossing_sum
  intro u e a b h
  have hr := C.within_radius u a h.1
  have hab : Step (graph L) Finset.univ a b := ⟨e, Finset.mem_univ _, h.2.2⟩
  have hu := distance_triangle u a b
  have hb := step_distance_le_one hL hab
  omega

theorem supShell_card_real (u : Vertex L) {k : ℕ} (hk0 : 1 ≤ k) (hk : 2 * k < L) :
    ((supShell u k).card : ℝ) = GibbsRegional.shell k := by
  have hsub : (2 * (k - 1) + 1) ^ 4 ≤ (2 * k + 1) ^ 4 :=
    Nat.pow_le_pow_left (by omega) _
  rw [supShell_card u hk, Nat.cast_sub hsub]
  unfold GibbsRegional.shell
  push_cast [Nat.cast_sub hk0]
  ring

theorem fk_shell_at_root_le (hL : 5 ≤ L) {w α : ℝ} {R : ℕ}
    (hw : 0 ≤ w) (hα : 0 < α) (hα1 : α < 1) (hR : 0 < R)
    (C : FiniteCertificate L w R α) (penalties : Bond L → ℝ) (hp : ∀ e, w ≤ penalties e)
    (u : Vertex L) {k : ℕ} (hk0 : 1 ≤ k) (hk : 2 * k < L) :
    graphEvent (graph L) (parameter penalties)
      (fun ω => ∃ v ∈ supShell u k, Reach (graph L) ω u v) ≤
        GibbsRegional.shell k * α ^ (k / R) := by
  have hx (e : Bond L) : 0 ≤ Real.exp (-penalties e) ∧ Real.exp (-penalties e) ≤ 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hw.trans (hp e)))⟩
  have h := fk_shell_bound (graph L) (fun e => Real.exp (-penalties e)) hx
    distance u (supShell u k) (R := R) (α := α) hα.le hα1.le
    (fun _ hv => supShell_distance hv)
    (fun v => (finite_certificate_torus_correlation hL hw hα hα1 hR C penalties hp u v).1)
  rw [supShell_card_real u hk0 hk] at h
  exact h

theorem fk_some_shell_le (hL : 5 ≤ L) {w α : ℝ} {R : ℕ}
    (hw : 0 ≤ w) (hα : 0 < α) (hα1 : α < 1) (hR : 0 < R)
    (C : FiniteCertificate L w R α) (penalties : Bond L → ℝ) (hp : ∀ e, w ≤ penalties e)
    {k : ℕ} (hk0 : 1 ≤ k) (hk : 2 * k < L) :
    graphEvent (graph L) (parameter penalties) (hasShellConnection k) ≤
      (L : ℝ) ^ 4 * (GibbsRegional.shell k * α ^ (k / R)) := by
  have h := graphEvent_exists_le (graph L) (parameter_mem (fun e => hw.trans (hp e)))
    (Finset.univ : Finset (Vertex L))
    (fun u ω => ∃ v ∈ supShell u k, Reach (graph L) ω u v)
  have he : (fun ω => ∃ u ∈ (Finset.univ : Finset (Vertex L)),
      ∃ v ∈ supShell u k, Reach (graph L) ω u v) = hasShellConnection k := by
    funext ω
    exact propext (by simp [hasShellConnection])
  rw [he] at h
  apply h.trans
  calc
    _ ≤ ∑ _u : Vertex L, GibbsRegional.shell k * α ^ (k / R) :=
      Finset.sum_le_sum fun u _ => fk_shell_at_root_le hL hw hα hα1 hR C penalties hp u hk0 hk
    _ = _ := by simp [Vertex, Axis, Nat.cast_pow]

/-- The original physical bad-mass bound, with independent primal and
shifted-dual penalties and a factor of sixteen in each sector. -/
theorem native_bad_mass_of_finite_certificate (hL : 5 ≤ L) {w α : ℝ} {R τ : ℕ}
    (hw : 0 ≤ w) (hα : 0 < α) (hα1 : α < 1) (hR : 0 < R)
    (C : FiniteCertificate L w R α) (hcut : 4 * τ + 2 < L)
    (wX wZ : Edge (Fin L) → ℝ)
    (hx : ∀ e : Bond L, w ≤ sectorPenalties wX e)
    (hz : ∀ e : Bond L, w ≤ sectorPenalties wZ e) :
    nativeBadMass wX wZ τ ≤
      32 * (L : ℝ) ^ 4 * GibbsRegional.shell (τ + 1) * α ^ ((τ + 1) / R) := by
  have hB := nativeBadMass_le_fk hL wX wZ (fun e => hw.trans (hx e))
    (fun e => hw.trans (hz e)) τ (hasShellConnection (τ + 1))
    (fun ω s hBad => by
      by_contra hn
      exact hBad (good_of_no_shell hL hcut s hn))
  have hsz : 2 * (τ + 1) < L := by omega
  have hX := fk_some_shell_le hL hw hα hα1 hR C (sectorPenalties wX) hx (by omega) hsz
  have hZ := fk_some_shell_le hL hw hα hα1 hR C (sectorPenalties wZ) hz (by omega) hsz
  refine hB.trans ((add_le_add (mul_le_mul_of_nonneg_left hX (by norm_num))
    (mul_le_mul_of_nonneg_left hZ (by norm_num))).trans_eq ?_)
  ring

def orderedCutoff (L : ℕ) : ℕ := (L - 3) / 4

def orderedConstant (α lam : ℝ) : ℝ :=
  61440 * α⁻¹ * (6 / (Real.exp 1 * lam)) ^ 3 * Real.exp (lam / 4)

private theorem ordered_shell_envelope {α : ℝ} {L R : ℕ} (hL : 5 ≤ L)
    (hα : 0 < α) (hα1 : α < 1) (hR : 0 < R) :
    let k := orderedCutoff L + 1
    let lam := GibbsRegional.isingDecay α R
    768 * GibbsRegional.shell k * α ^ (k / R) ≤
      orderedConstant α lam * Real.exp (-(lam * L / 8)) := by
  let k := orderedCutoff L + 1
  let lam := GibbsRegional.isingDecay α R
  have hks : L - 2 ≤ 4 * k := by
    dsimp only [k, orderedCutoff]
    omega
  have hc : ((L + 1 : ℕ) : ℝ) - 2 * ((0 : ℕ) : ℝ) - 3 ≤ 4 * (k : ℝ) := by
    have hNat : L ≤ 2 + 4 * k := by omega
    have hReal : (L : ℝ) ≤ 2 + 4 * (k : ℝ) := by exact_mod_cast hNat
    push_cast
    linarith
  let A := (((L + 1 : ℕ) : ℝ)) ^ 4
  have ha : 0 < A := by dsimp [A]; positivity
  have h := GibbsRegional.regional_mass_envelope (L := L + 1) (r := 0) hα hα1 hR
    (k := k) (by dsimp only [k]; omega) hc
    (pB := 32 * A * GibbsRegional.shell k * α ^ (k / R)) le_rfl
  change 32 * A * GibbsRegional.shell k * α ^ (k / R) ≤
    GibbsRegional.regionalTailConstant α lam 0 * A * Real.exp (-(lam * ((L + 1 : ℕ) : ℝ) / 8)) at h
  change 768 * GibbsRegional.shell k * α ^ (k / R) ≤
    orderedConstant α lam * Real.exp (-(lam * (L : ℝ) / 8))
  refine le_of_mul_le_mul_right ?_ ha
  calc
    _ = 24 * (32 * A * GibbsRegional.shell k * α ^ (k / R)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by norm_num)
    _ = _ := by
      unfold orderedConstant GibbsRegional.regionalTailConstant
      push_cast
      have he : lam * (2 * (0 : ℝ) + 3) / 8 + -(lam * ((L : ℝ) + 1) / 8) =
          lam / 4 + -(lam * (L : ℝ) / 8) := by ring
      have hExp : Real.exp (lam * (2 * (0 : ℝ) + 3) / 8) * Real.exp (-(lam * ((L : ℝ) + 1) / 8)) =
          Real.exp (lam / 4) * Real.exp (-(lam * (L : ℝ) / 8)) := by
        rw [← Real.exp_add, ← Real.exp_add, he]
      calc
        _ = (61440 * α⁻¹ * (6 / (Real.exp 1 * lam)) ^ 3 * A) *
            (Real.exp (lam * (2 * (0 : ℝ) + 3) / 8) * Real.exp (-(lam * ((L : ℝ) + 1) / 8))) := by ring
        _ = _ := by rw [hExp]; ring

/-- The finite and exponential envelopes in the ordered-phase memory
theorem, using the thermal interface for the actual decoded error. -/
theorem ordered_phase_thermal_memory (hL : 32 ≤ L) {w α : ℝ} {R : ℕ}
    (hw : 0 ≤ w) (hα : 0 < α) (hα1 : α < 1) (hR : 0 < R)
    (C : FiniteCertificate L w R α)
    (wX wZ : Edge (Fin L) → ℝ)
    (hx : ∀ e : Bond L, w ≤ sectorPenalties wX e)
    (hz : ∀ e : Bond L, w ≤ sectorPenalties wZ e)
    (error : ℝ → ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (hInterface : ∀ t ≥ 0, error t ≤ min 2 (24 * γ * t * (L : ℝ) ^ 4 *
      nativeBadMass wX wZ (orderedCutoff L))) :
    ∀ t ≥ 0, let k := orderedCutoff L + 1
      let lam := GibbsRegional.isingDecay α R
      error t ≤ min 2 (768 * γ * t * (L : ℝ) ^ 8 * GibbsRegional.shell k * α ^ (k / R)) ∧
        error t ≤ min 2 (orderedConstant α lam * γ * t * (L : ℝ) ^ 8 *
          Real.exp (-(lam * (L : ℝ) / 8))) := by
  intro t ht k lam
  have hcut : 4 * orderedCutoff L + 2 < L := by unfold orderedCutoff; omega
  have hmass := native_bad_mass_of_finite_certificate (show 5 ≤ L by omega)
    hw hα hα1 hR C hcut wX wZ hx hz
  have hscale : 0 ≤ 24 * γ * t * (L : ℝ) ^ 4 := by positivity
  have hfin : error t ≤ min 2 (768 * γ * t * (L : ℝ) ^ 8 * GibbsRegional.shell k * α ^ (k / R)) :=
    (hInterface t ht).trans (min_le_min_left (2 : ℝ)
      ((mul_le_mul_of_nonneg_left hmass hscale).trans_eq (by dsimp only [k]; ring)))
  refine ⟨hfin, hfin.trans (min_le_min_left (2 : ℝ) ?_)⟩
  have h := ordered_shell_envelope (L := L) (show 5 ≤ L by omega) hα hα1 hR
  calc
    _ = (γ * t * (L : ℝ) ^ 8) * (768 * GibbsRegional.shell k * α ^ (k / R)) := by ring
    _ ≤ (γ * t * (L : ℝ) ^ 8) * (orderedConstant α lam * Real.exp (-(lam * (L : ℝ) / 8))) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

end
end PaperA.Ising.Torus
-/
-- P1 END PaperA.IsingOrderedMemory

-- P1 SOURCE PaperA.RelayCavityNullLaw block
/-
module

public import PaperA.RelayCavitySwitchBound
public import PaperA.FKConditioning
public import PaperA.IsingFiniteSet

/-! The finite even-subgraph law with zero winding, including graphs with
activity zero on the deleted bonds. -/

@[expose] public section
namespace PaperA.Relay.Current
noncomputable section
open scoped Classical BigOperators ENNReal NNReal
open PaperA.FK PaperA.Ising PaperA.FiniteBadEvents

variable {V E : Type*} [Fintype V] [Fintype E]

def edgeSupport (s : Bits E) : Finset E := Finset.univ.filter fun e => s e ≠ 0

theorem mem_edgeSupport {s : Bits E} {e : E} : e ∈ edgeSupport s ↔ s e ≠ 0 := by
  simp [edgeSupport]

theorem edgeSupport_edgeBits (A : Finset E) : edgeSupport (edgeBits A) = A := by
  ext e
  by_cases h : e ∈ A <;> simp [mem_edgeSupport,edgeBits,h]

theorem edgeBits_edgeSupport (s : Bits E) : edgeBits (edgeSupport s) = s := by
  funext e
  by_cases h : s e = 0
  · simp [edgeBits,mem_edgeSupport,h]
  · have one : s e = 1 := (ZMod.val_eq_one (by decide) _).mp (by
      have h₀ : (s e).val ≠ 0 := h ∘ (ZMod.val_eq_zero _).mp
      have h₂ := ZMod.val_lt (s e)
      omega)
    simp [edgeBits,mem_edgeSupport,one]

def edgeBitsEquiv : Finset E ≃ Bits E :=
  ⟨edgeBits, edgeSupport,edgeSupport_edgeBits,edgeBits_edgeSupport⟩

theorem marginal_activity (G : Graph V E) (x : E → ℝ)
    (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1) (A : Finset E) :
    marginal G (bondFromActivity x) (edgeBits A) =
      prefactor G (bondFromActivity x) * sourcePoint G x 0 A := by
  by_cases hA : even G (edgeBits A)
  · rw [even_marginal _ _ _ hA]
    have hs : (incident G).mulVecLin (edgeBits A) = 0 := hA
    rw [sourcePoint,ite_eq_left hs,prefactor,sourceWeight]
    have iu : (Finset.univ.filter fun e => e ∈ A) = A := by ext e; simp
    rw [← iu,Finset.prod_filter,mul_assoc,← Finset.prod_mul_distrib]
    congr 1
    apply Finset.prod_congr rfl
    intro e _
    by_cases he : e ∈ A
    · have hpos : 1 + x e ≠ 0 := ne_of_gt (by linarith [(hx e).1])
      simp [edgeBits,he,bondFromActivity]
      field_simp
      ring
    · simp [edgeBits,he]
  · have hs : (incident G).mulVecLin (edgeBits A) ≠ 0 := hA
    have hc (η : Finset E) : edgeBits A ∉ cycles G η := fun h => hA h.1
    rw [sourcePoint,ite_eq_right hs]
    simp [marginal,jointPoint,hc]

theorem joint_activity_event (G : Graph V E) (x : E → ℝ)
    (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1) (B : Finset E → Prop) :
    (∑ η, graphLaw G (bondFromActivity x) η *
        uniform (fun s : cycles G η => B (edgeSupport s))) =
      prefactor G (bondFromActivity x) * eventMass (sourcePoint G x 0) B := by
  rw [joint_event G (bondFromActivity x) (fun s : Bits E => B (edgeSupport s))]
  rw [← Equiv.sum_comp edgeBitsEquiv (fun s : Bits E =>
    if B (edgeSupport s) then marginal G (bondFromActivity x) s else 0)]
  rw [eventMass,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro A _
  change (if B (edgeSupport (edgeBits A)) then marginal G (bondFromActivity x) (edgeBits A) else 0) =
    prefactor G (bondFromActivity x) * (if B A then sourcePoint G x 0 A else 0)
  rw [edgeSupport_edgeBits,marginal_activity G x hx]
  split <;> simp

def nullPoint (G : Graph V E) (x : E → ℝ) (W : Bits E →ₗ[Bit] Bits (Fin 4))
    (A : Finset E) : ℝ :=
  if W (edgeBits A) = 0 then sourcePoint G x 0 A else 0

def nullPartition (G : Graph V E) (x : E → ℝ) (W : Bits E →ₗ[Bit] Bits (Fin 4)) : ℝ :=
  ∑ A : Finset E, nullPoint G x W A

def nullSubgraphLaw (G : Graph V E) (x : E → ℝ) (W : Bits E →ₗ[Bit] Bits (Fin 4))
    (A : Finset E) : ℝ :=
  nullPoint G x W A / nullPartition G x W

omit [Fintype V] in
theorem nullPoint_nonneg (G : Graph V E) {x : E → ℝ} (hx : ∀ e, 0 ≤ x e)
    (W : Bits E →ₗ[Bit] Bits (Fin 4)) (A : Finset E) : 0 ≤ nullPoint G x W A := by
  unfold nullPoint
  split
  · exact sourcePoint_nonneg G hx _ _
  · exact le_rfl

omit [Fintype V] in
theorem nullPartition_pos (G : Graph V E) {x : E → ℝ} (hx : ∀ e, 0 ≤ x e)
    (W : Bits E →ₗ[Bit] Bits (Fin 4)) : 0 < nullPartition G x W := by
  apply Finset.sum_pos' (fun A _ => nullPoint_nonneg G hx W A)
  refine ⟨∅,Finset.mem_univ _,?_⟩
  have zero : edgeBits (∅ : Finset E) = 0 := by funext e; simp [edgeBits]
  simp [nullPoint,sourcePoint,sourceWeight,zero]

omit [Fintype V] in
theorem nullPartition_eq_event (G : Graph V E) (x : E → ℝ)
    (W : Bits E →ₗ[Bit] Bits (Fin 4)) :
    eventMass (sourcePoint G x 0) (fun A => W (edgeBits A) = 0) = nullPartition G x W := by
  unfold eventMass nullPartition nullPoint
  apply Finset.sum_congr rfl
  intro A _
  by_cases h : W (edgeBits A) = 0 <;> simp [h]

theorem sum_sourcePoint (G : Graph V E) (x : E → ℝ) (a : Bits V) :
    (∑ A, sourcePoint G x a A) = sourceSum G x a := by
  unfold sourceSum
  apply Finset.sum_congr rfl
  intro A _
  by_cases h : (incident G).mulVecLin (edgeBits A) = a <;> simp only [sourcePoint,h,ite_false,ite_true]

theorem normalization_activity (G : Graph V E) (x : E → ℝ)
    (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1) (W : Bits E →ₗ[Bit] Bits (Fin 4)) :
    normalizer G (bondFromActivity x) W = nullPartition G x W / sourceSum G x 0 := by
  have nz := joint_activity_event G x hx (fun A => W (edgeBits A) = 0)
  have nall := joint_activity_event G x hx (fun _ => True)
  simp only [edgeBits_edgeSupport,nullPartition_eq_event] at nz
  change normalizer G (bondFromActivity x) W =
    prefactor G (bondFromActivity x) * nullPartition G x W at nz
  have uniformTrue (η : Finset E) : uniform (fun _ : cycles G η => True) = 1 := by
    let c : {s : cycles G η // True} ≃ cycles G η :=
      ⟨Subtype.val,fun s => ⟨s,trivial⟩,fun _ => rfl,fun _ => rfl⟩
    have pos : (0 : ℝ) < Nat.card (cycles G η) := Nat.cast_pos.mpr Nat.card_pos
    rw [uniform,Nat.card_congr c,div_self pos.ne']
  simp only [uniformTrue,mul_one,graphLaw_sum G (bondFromActivity_mem x hx),eventMass,ite_true] at nall
  rw [sum_sourcePoint G x 0] at nall
  have prod : prefactor G (bondFromActivity x) * sourceSum G x 0 = 1 := nall.symm
  rw [nz]
  apply (eq_div_iff (sourceSum_zero_pos G x (fun e => (hx e).1)).ne').mpr
  calc
    _ = (prefactor G (bondFromActivity x) * sourceSum G x 0) * nullPartition G x W := by ring
    _ = _ := by rw [prod,one_mul]

theorem nullPartition_lower (G : Graph V E) (x : E → ℝ)
    (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1) (W : Bits E →ₗ[Bit] Bits (Fin 4)) :
    sourceSum G x 0 / 16 ≤ nullPartition G x W := by
  have h := (rank_normalizer G (bondFromActivity_mem x hx) W).2
  rw [normalization_activity G x hx W] at h
  have h' := (le_div_iff₀ (sourceSum_zero_pos G x (fun e => (hx e).1))).mp h
  convert h' using 1
  ring

theorem conditioned_activity (G : Graph V E) (x : E → ℝ)
    (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1) (W : Bits E →ₗ[Bit] Bits (Fin 4))
    (B : Finset E → Prop) :
    conditioned G (bondFromActivity x) W (fun s => B (edgeSupport s)) =
      eventMass (nullSubgraphLaw G x W) B := by
  have h := joint_activity_event G x hx (fun A => W (edgeBits A) = 0 ∧ B A)
  simp only [edgeBits_edgeSupport] at h
  have n := joint_activity_event G x hx (fun A => W (edgeBits A) = 0)
  simp only [edgeBits_edgeSupport,nullPartition_eq_event] at n
  change normalizer G (bondFromActivity x) W =
    prefactor G (bondFromActivity x) * nullPartition G x W at n
  rw [conditioned,h,n,mul_div_mul_left _ _ (prefactor_pos G (bondFromActivity_mem x hx)).ne']
  unfold eventMass
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro A _
  by_cases hW : W (edgeBits A) = 0 <;> by_cases hB : B A <;>
    simp [nullSubgraphLaw,nullPoint,hW,hB]

theorem single_connection_null_le (G : Graph V E) (x : E → ℝ)
    (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1) (W : Bits E →ₗ[Bit] Bits (Fin 4)) (u v : V) :
    eventMass (nullSubgraphLaw G x W) (fun A => Reach G A u v) ≤
      16 * sourceCorrelation G x u v := by
  rw [← conditioned_activity G x hx W]
  have p := bondFromActivity_mem x hx
  have h := conditioned_event G p W (fun s => Reach G (edgeSupport s) u v)
    (fun η => Reach G η u v) (fun η s _ path =>
      reach_mono G (fun e he => by
        by_contra hn
        exact (mem_edgeSupport.mp he) (s.property.2 e hn)) path)
  refine h.trans ?_
  rw [← sourceCorrelation_eq_fk_connected G x hx]
  have hn := (rank_normalizer G p W).2
  have hs := sourceCorrelation_nonneg G x (fun e => (hx e).1) u v
  have hpos : 0 < normalizer G (bondFromActivity x) W := lt_of_lt_of_le (by norm_num) hn
  apply (div_le_iff₀ hpos).mpr
  nlinarith

end
end PaperA.Relay.Current
-/
-- P1 END PaperA.RelayCavityNullLaw

-- P1 SOURCE PaperA.RelayCavitySwitchBound block
/-
module

public import PaperA.RelayCurrentParity
public import PaperA.FiniteBadEvents

/-! The two-point product bound for connectivity in the union of two even
subgraphs, restricted to edges present in both cavity graphs. -/

@[expose] public section
namespace PaperA.Relay.Current
noncomputable section
open scoped Classical BigOperators ENNReal NNReal
open PaperA.FK PaperA.Ising PaperA.FiniteBadEvents

variable {V E : Type*} [Fintype E]

def sourcePoint (G : Graph V E) (x : E → ℝ) (a : Bits V) (A : Finset E) : ℝ :=
  if (incident G).mulVecLin (edgeBits A) = a then sourceWeight x A else 0

theorem sourcePoint_nonneg (G : Graph V E) {x : E → ℝ} (hx : ∀ e, 0 ≤ x e)
    (a : Bits V) (A : Finset E) : 0 ≤ sourcePoint G x a A := by
  unfold sourcePoint
  split
  · exact Finset.prod_nonneg fun e _ => hx e
  · exact le_rfl

def parityPairMass (G : Graph V E) (H₁ H₂ : Finset E) (K : E → ℝ≥0)
    (a b : Bits V) (B : Finset E × Finset E → Prop) : ℝ :=
  eventMass (fun AB => sourcePoint G (maskedTanh H₁ K) a AB.1 *
    sourcePoint G (maskedTanh H₂ K) b AB.2) B

def currentPairMass (G : Graph V E) (H₁ H₂ : Finset E) (K : E → ℝ≥0)
    (a b : Bits V) (B : Finset E × Finset E → Prop) : ℝ≥0∞ :=
  ∑' p : CurrentOn G H₁ a × CurrentOn G H₂ b,
    if B (parity p.1.val, parity p.2.val)
      then currentWeight K p.1.val * currentWeight K p.2.val else 0

def pairParityFibreEquiv (G : Graph V E) (H₁ H₂ : Finset E) (a b : Bits V)
    (AB : Finset E × Finset E)
    (ha : (incident G).mulVecLin (edgeBits AB.1) = a)
    (hb : (incident G).mulVecLin (edgeBits AB.2) = b) :
    {p : CurrentOn G H₁ a × CurrentOn G H₂ b // (parity p.1.val,parity p.2.val) = AB} ≃
      ParityFibre H₁ AB.1 × ParityFibre H₂ AB.2 where
  toFun p := (⟨p.val.1.val,p.val.1.property.1,congrArg Prod.fst p.property⟩,
    ⟨p.val.2.val,p.val.2.property.1,congrArg Prod.snd p.property⟩)
  invFun p := ⟨(((currentEventFibreEquiv G H₁ AB.1 a ha).symm p.1).val,
    ((currentEventFibreEquiv G H₂ AB.2 b hb).symm p.2).val),
    Prod.ext p.1.property.2 p.2.property.2⟩
  left_inv _ := Subtype.ext (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl))
  right_inv _ := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)

/-- Exact product-law projection for arbitrary joint events of the two
odd supports. The prefactor is independent of the source assignment. -/
theorem currentPairMass_eq_parityPairMass (G : Graph V E) (H₁ H₂ : Finset E) (K : E → ℝ≥0)
    (a b : Bits V) (B : Finset E × Finset E → Prop) :
    currentPairMass G H₁ H₂ K a b B =
      (coshFactor H₁ K * coshFactor H₂ K) * ENNReal.ofReal (parityPairMass G H₁ H₂ K a b B) := by
  let Curr₁ := CurrentOn G H₁ a
  let Curr₂ := CurrentOn G H₂ b
  let proj (p : Curr₁ × Curr₂) := (parity p.1.val, parity p.2.val)
  let F (p : Curr₁ × Curr₂) : ℝ≥0∞ :=
    if B (proj p) then currentWeight K p.1.val * currentWeight K p.2.val else 0
  change (∑' p : Curr₁ × Curr₂, F p) = _
  unfold parityPairMass eventMass
  rw [← tsum_fiberwise F proj,tsum_fintype,ENNReal.ofReal_sum_of_nonneg,Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro AB _
    change (∑' p : {p : Curr₁ × Curr₂ // proj p = AB}, F p.val) = _
    by_cases hB : B AB
    · rw [ite_eq_left hB]
      by_cases ha : (incident G).mulVecLin (edgeBits AB.1) = a
      · by_cases hb : (incident G).mulVecLin (edgeBits AB.2) = b
        · rw [← (pairParityFibreEquiv G H₁ H₂ a b AB ha hb).symm.tsum_eq]
          have point (p : ParityFibre H₁ AB.1 × ParityFibre H₂ AB.2) :
              F ((pairParityFibreEquiv G H₁ H₂ a b AB ha hb).symm p).val =
                currentWeight K p.1.val * currentWeight K p.2.val := by
            unfold F
            rw [show proj ((pairParityFibreEquiv G H₁ H₂ a b AB ha hb).symm p).val = AB from
              ((pairParityFibreEquiv G H₁ H₂ a b AB ha hb).symm p).property,ite_eq_left hB]
            rfl
          simp only [point]
          rw [tsum_pair_mul (fun p : ParityFibre H₁ AB.1 => currentWeight K p.val)
            (fun p : ParityFibre H₂ AB.2 => currentWeight K p.val)]
          change parityMass H₁ AB.1 K * parityMass H₂ AB.2 K = _
          have hnonneg : 0 ≤ sourceWeight (maskedTanh H₁ K) AB.1 :=
            Finset.prod_nonneg fun e _ => maskedTanh_nonneg H₁ K e
          rw [parityMass_formula,parityMass_formula,sourcePoint,sourcePoint,ite_eq_left ha,ite_eq_left hb,
            ENNReal.ofReal_mul hnonneg]
          ac_rfl
        · have : IsEmpty {p : Curr₁ × Curr₂ // proj p = AB} := ⟨fun p => hb (by
            rw [← show parity p.val.2.val = AB.2 from congrArg Prod.snd p.property,
              boundary_parity,p.val.2.property.2])⟩
          simp only [sourcePoint,ite_eq_right hb,mul_zero,ENNReal.ofReal_zero,tsum_empty]
      · have : IsEmpty {p : Curr₁ × Curr₂ // proj p = AB} := ⟨fun p => ha (by
          rw [← show parity p.val.1.val = AB.1 from congrArg Prod.fst p.property,
            boundary_parity,p.val.1.property.2])⟩
        simp only [sourcePoint,ite_eq_right ha,zero_mul,ENNReal.ofReal_zero,mul_zero,tsum_empty]
    · have hF (p : {p : Curr₁ × Curr₂ // proj p = AB}) : F p.val = 0 := by
        unfold F
        rw [p.property,ite_eq_right hB]
      simp [hF,hB]
  · intro AB _
    split
    · exact mul_nonneg (sourcePoint_nonneg G (maskedTanh_nonneg H₁ K) _ _)
        (sourcePoint_nonneg G (maskedTanh_nonneg H₂ K) _ _)
    · exact le_rfl

theorem parityPairMass_nonneg (G : Graph V E) (H₁ H₂ : Finset E) (K : E → ℝ≥0)
    (a b : Bits V) (B : Finset E × Finset E → Prop) : 0 ≤ parityPairMass G H₁ H₂ K a b B := by
  unfold parityPairMass eventMass
  apply Finset.sum_nonneg
  intro AB _
  split
  · exact mul_nonneg (sourcePoint_nonneg G (maskedTanh_nonneg H₁ K) _ _)
      (sourcePoint_nonneg G (maskedTanh_nonneg H₂ K) _ _)
  · exact le_rfl

omit [Fintype E] in
theorem coshFactor_ne_zero (H : Finset E) (K : E → ℝ≥0) : coshFactor H K ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  exact fun e _ => ENNReal.ofReal_ne_zero_iff.mpr (Real.cosh_pos _)

omit [Fintype E] in
theorem coshFactor_ne_top (H : Finset E) (K : E → ℝ≥0) : coshFactor H K ≠ ⊤ :=
  ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top

theorem parityPairMass_all [Fintype V] (G : Graph V E) (H₁ H₂ : Finset E) (K : E → ℝ≥0)
    (a b : Bits V) :
    parityPairMass G H₁ H₂ K a b (fun _ => True) =
      sourceSum G (maskedTanh H₁ K) a * sourceSum G (maskedTanh H₂ K) b := by
  unfold parityPairMass eventMass sourceSum
  simp only [ite_true, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul,sourcePoint]

def CommonReach (G : Graph V E) (H₁ H₂ : Finset E) (u v : V)
    (AB : Finset E × Finset E) : Prop :=
  Reach G ((AB.1 ∪ AB.2) ∩ (H₁ ∩ H₂)) u v

theorem commonReach_even_pair_mass_le [Fintype V] (G : Graph V E) (H₁ H₂ : Finset E)
    (K : E → ℝ≥0) (u v : V) :
    parityPairMass G H₁ H₂ K 0 0 (CommonReach G H₁ H₂ u v) ≤
      sourceSum G (maskedTanh H₁ K) (twoSource u v) *
        sourceSum G (maskedTanh H₂ K) (twoSource u v) := by
  have h := connected_total_mass_le G H₁ H₂ (fun e => ↑(K e)) u v
  rw [totalMass_eq_pair_tsum] at h
  have all := totalMass_eq_pair_tsum G H₁ H₂ K (twoSource u v) (twoSource u v) (fun _ => True)
  simp only [ite_true] at all
  rw [all] at h
  have p : currentPairMass G H₁ H₂ K 0 0 (CommonReach G H₁ H₂ u v) ≤
      currentPairMass G H₁ H₂ K (twoSource u v) (twoSource u v) (fun _ => True) := by
    unfold currentPairMass
    simp only [ite_true]
    apply le_trans _ h
    apply tsum_le_tsum
    intro q
    change (if CommonReach G H₁ H₂ u v (parity q.1.val,parity q.2.val)
      then currentWeight K q.1.val * currentWeight K q.2.val else 0) ≤
      (if Reach G (commonPositive (pairTotal q) H₁ H₂) u v
        then currentWeight K q.1.val * currentWeight K q.2.val else 0)
    by_cases hc : CommonReach G H₁ H₂ u v (parity q.1.val,parity q.2.val)
    · have ht := reach_mono G (parity_union_commonPos q) hc
      rw [ite_eq_left hc,ite_eq_left ht]
    · rw [ite_eq_right hc]
      exact bot_le
  rw [currentPairMass_eq_parityPairMass,currentPairMass_eq_parityPairMass] at p
  let C := coshFactor H₁ K * coshFactor H₂ K
  have hf : C ≠ ⊤ := ENNReal.mul_ne_top (coshFactor_ne_top _ _) (coshFactor_ne_top _ _)
  have h₀ : C ≠ 0 := mul_ne_zero (coshFactor_ne_zero _ _) (coshFactor_ne_zero _ _)
  have r := (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top hf ENNReal.ofReal_ne_top)
    (ENNReal.mul_ne_top hf ENNReal.ofReal_ne_top)).mpr p
  simp only [ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (parityPairMass_nonneg _ _ _ _ _ _ _),
    C] at r
  have hr : C.toReal * parityPairMass G H₁ H₂ K 0 0 (CommonReach G H₁ H₂ u v) ≤
      C.toReal * parityPairMass G H₁ H₂ K (twoSource u v) (twoSource u v) (fun _ => True) := by
    simpa only [C,ENNReal.toReal_mul] using r
  rw [parityPairMass_all] at hr
  by_contra hn
  exact (not_lt_of_ge hr) (mul_lt_mul_of_pos_left (lt_of_not_ge hn) (ENNReal.toReal_pos h₀ hf))

end
end PaperA.Relay.Current
-/
-- P1 END PaperA.RelayCavitySwitchBound

-- P1 SOURCE PaperA.RelayConcreteExchange block
/-
module

public import PaperA.RelayStageTypes

/-! Instantiate the good-stage exchange on the actual parked, moving,
and spectator tubes of Appendix U. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising
open PaperA.Relay.Current PaperA.Relay.Exchange PaperA.Relay.Marked

variable {L : ℕ} [NeZero L]

structure Lane (L : ℕ) [NeZero L] where
  f : Directions
  a : Vertex L
  rho : ℕ
  b : ℕ
  M : ℕ
  stages_pos : 0 < M
  park_room : 2 * (2 * rho + 3 * b + 1) ≤ L
  step_gap : 2 * rho + 3 * b ≤ L / M
  step_room : 2 * (L / M + 1) ≤ L
  spectator_room : 2 * rho + 3 * b ≤ L / 2

def Lane.parked (lane : Lane L) : Set (Vertex L) :=
  tube lane.f.long lane.rho lane.a

def Lane.moving (lane : Lane L) (m : ℕ) : Set (Vertex L) :=
  tube lane.f.long lane.rho (station lane.f lane.a lane.rho lane.b lane.M m)

def Lane.spectator (lane : Lane L) (t : Fin L) : Set (Vertex L) :=
  tube lane.f.long lane.rho (spectatorAxis lane.f lane.a t)

def Lane.class (lane : Lane L) : Bits (Fin 4) := Pi.single lane.f.long 1

theorem Lane.moving_closed (lane : Lane L) : lane.moving lane.M = lane.moving 0 := by
  unfold Lane.moving
  rw [station_closed _ _ _ _ _ lane.stages_pos]

theorem Lane.parked_moving (lane : Lane L) (m : ℕ) {u v : Vertex L}
    (hu : u ∈ lane.parked) (hv : v ∈ lane.moving m) : 3 * lane.b ≤ supDistance u v :=
  park_station_separation lane.f lane.a lane.park_room hu hv

theorem Lane.moving_next (lane : Lane L) (m : ℕ) {u v : Vertex L}
    (hu : u ∈ lane.moving m) (hv : v ∈ lane.moving (m + 1)) : 3 * lane.b ≤ supDistance u v :=
  successive_stations_separation lane.f lane.a lane.step_gap lane.step_room hu hv

theorem Lane.parked_spectator (lane : Lane L) (t : Fin L) {u v : Vertex L}
    (hu : u ∈ lane.parked) (hv : v ∈ lane.spectator t) : 3 * lane.b ≤ supDistance u v :=
  park_spectator_separation lane.f lane.a t lane.spectator_room hu hv

theorem Lane.moving_spectator (lane : Lane L) (m : ℕ) (t : Fin L) {u v : Vertex L}
    (hu : u ∈ lane.moving m) (hv : v ∈ lane.spectator t) : 3 * lane.b ≤ supDistance u v :=
  station_spectator_separation lane.f lane.a t lane.spectator_room hu hv

def Lane.otherOld (lane : Lane L) (m : ℕ) (t : Fin L) : Set (Vertex L) :=
  lane.moving (m + 1) ∪ (lane.parked ∪ lane.spectator t)

def Lane.otherNext (lane : Lane L) (m : ℕ) (t : Fin L) : Set (Vertex L) :=
  lane.moving m ∪ (lane.parked ∪ lane.spectator t)

theorem Lane.old_apart (lane : Lane L) (m : ℕ) (t : Fin L) {u v : Vertex L}
    (hu : u ∈ lane.moving m) (hv : v ∈ lane.otherOld m t) : 3 * lane.b ≤ supDistance u v := by
  rcases hv with h | h | h
  · exact lane.moving_next m hu h
  · rw [supDistance_symm]
    exact lane.parked_moving m h hu
  · exact lane.moving_spectator m t hu h

theorem Lane.next_apart (lane : Lane L) (m : ℕ) (t : Fin L) {u v : Vertex L}
    (hu : u ∈ lane.moving (m + 1)) (hv : v ∈ lane.otherNext m t) :
    3 * lane.b ≤ supDistance u v := by
  rcases hv with h | h | h
  · rw [supDistance_symm]
    exact lane.moving_next m h hu
  · rw [supDistance_symm]
    exact lane.parked_moving (m + 1) h hu
  · exact lane.moving_spectator (m + 1) t hu h

theorem mark_union_cover {V E : Type*} {G : Graph V E} {A B : Finset E} {T : Set V}
    (a : ∀ e ∈ A, Inside G T e) (b : ∀ e ∈ B, Inside G T e) :
    ∀ e ∈ unionEdges (A,B), Inside G T e :=
  fun e he => ((mem_unionEdges_iff _ _).mp he).elim (a e) (b e)

theorem empty_mark_cover {V E : Type*} {G : Graph V E} {T : Set V} :
    ∀ e ∈ (∅ : Finset E), Inside G T e :=
  fun e he => (Finset.notMem_empty e he).elim

theorem nucleation_on_lane (lane : Lane L) (hL : 5 ≤ L) {τ : ℕ}
    (cut : 4 * τ + 2 < L) (gap : τ + 2 < 3 * lane.b)
    {P : Finset (Bond L) × Finset (Bond L)}
    (park : TubeComponent P.2 lane.parked lane.class)
    (first : TubeComponent P.2 (lane.moving 0) lane.class)
    (good : GoodCavities P (∅,unionEdges (park.edges,first.edges)) τ)
    (physL : physical (edgeBits P.1)) (physR : physical (edgeBits P.2)) :
    TubeExchange P lane.parked (lane.moving 0) (lane.moving 0) lane.parked τ lane.class ∧
      PairType lane.parked (lane.moving 0) lane.class
        (exchange (graph L) (lane.parked ∪ lane.moving 0) P).1 := by
  let marks := ((∅ : Finset (Bond L)),unionEdges (park.edges,first.edges))
  let m : SideMark P marks lane.parked (lane.moving 0) lane.class :=
    .right (qualifyLeft (P := P.swap) (marks := marks.swap) park first.edges rfl
      first.contained empty_mark_cover) park.winding
  let n : SideMark P marks (lane.moving 0) lane.parked lane.class :=
    .right (qualifyLeft (P := P.swap) (marks := marks.swap) first park.edges
      (unionEdges_swap (first.edges,park.edges)) park.contained empty_mark_cover) first.winding
  have hg (u v : Vertex L) (hu : u ∈ lane.parked) (hv : v ∈ lane.moving 0) :=
    gap.trans_le (lane.parked_moving 0 hu hv)
  exact ⟨tube_exchange_of_good_marks hL cut m n (fun u hu v hv => hg u v hu hv)
    (fun u hu v hv => supDistance_symm v u ▸ hg v u hv hu) (fun _ h => h) good physL physR,
    nucleation_type ⟨park,first⟩⟩

theorem closure_on_lane (lane : Lane L) (hL : 5 ≤ L) {τ : ℕ}
    (cut : 4 * τ + 2 < L) (gap : τ + 2 < 3 * lane.b)
    {P : Finset (Bond L) × Finset (Bond L)}
    (park : TubeComponent P.1 lane.parked lane.class)
    (last : TubeComponent P.1 (lane.moving lane.M) lane.class)
    (good : GoodCavities P (unionEdges (park.edges,last.edges),∅) τ)
    (physL : physical (edgeBits P.1)) (physR : physical (edgeBits P.2)) :
    TubeExchange P lane.parked (lane.moving lane.M) (lane.moving lane.M) lane.parked τ lane.class ∧
      PairType lane.parked (lane.moving 0) lane.class
        (exchange (graph L) (lane.parked ∪ lane.moving lane.M) P).2 := by
  let marks := (unionEdges (park.edges,last.edges),(∅ : Finset (Bond L)))
  let m : SideMark P marks lane.parked (lane.moving lane.M) lane.class :=
    .left (qualifyLeft (marks := marks) park last.edges rfl last.contained empty_mark_cover) park.winding
  let n : SideMark P marks (lane.moving lane.M) lane.parked lane.class :=
    .left (qualifyLeft (marks := marks) last park.edges (unionEdges_swap (last.edges,park.edges))
      park.contained empty_mark_cover) last.winding
  have hg (u v : Vertex L) (hu : u ∈ lane.parked) (hv : v ∈ lane.moving lane.M) :=
    gap.trans_le (lane.parked_moving lane.M hu hv)
  refine ⟨tube_exchange_of_good_marks hL cut m n (fun u hu v hv => hg u v hu hv)
    (fun u hu v hv => supDistance_symm v u ▸ hg v u hv hu) (fun _ h => h) good physL physR,?_⟩
  have output := closure_type (P := P) (U := lane.parked) (W := lane.moving lane.M) ⟨park,last⟩
  simpa only [lane.moving_closed] using output

theorem relay_on_lane (lane : Lane L) (hL : 5 ≤ L) (m : ℕ) (t : Fin L) {τ : ℕ}
    (cut : 4 * τ + 2 < L) (gap : τ + 2 < 3 * lane.b)
    {P : Finset (Bond L) × Finset (Bond L)}
    (park : TubeComponent P.1 lane.parked lane.class)
    (old : TubeComponent P.1 (lane.moving m) lane.class)
    (next : TubeComponent P.2 (lane.moving (m + 1)) lane.class)
    (spectator : TubeComponent P.2 (lane.spectator t) lane.class)
    (good : GoodCavities P (unionEdges (old.edges,park.edges),unionEdges (next.edges,spectator.edges)) τ)
    (physL : physical (edgeBits P.1)) (physR : physical (edgeBits P.2)) :
    TubeExchange P (lane.moving m) (lane.moving (m + 1)) (lane.otherOld m t) (lane.otherNext m t)
      τ lane.class ∧
      PairType lane.parked (lane.moving (m + 1)) lane.class
        (exchange (graph L) (lane.moving m ∪ lane.moving (m + 1)) P).1 ∧
      SpectatorType lane.f lane.a lane.rho (lane.moving m) lane.class
        (exchange (graph L) (lane.moving m ∪ lane.moving (m + 1)) P).2 := by
  let marks := (unionEdges (old.edges,park.edges),unionEdges (next.edges,spectator.edges))
  let a : SideMark P marks (lane.moving m) (lane.otherOld m t) lane.class :=
    .left (qualifyLeft (marks := marks) old park.edges rfl
      (fun e he => (park.contained e he).mono (fun _ v => .inr (.inl v)))
      (mark_union_cover (fun e he => (next.contained e he).mono (fun _ v => .inl v))
        (fun e he => (spectator.contained e he).mono (fun _ v => .inr (.inr v))))) old.winding
  let b : SideMark P marks (lane.moving (m + 1)) (lane.otherNext m t) lane.class :=
    .right (qualifyLeft (P := P.swap) (marks := marks.swap) next spectator.edges rfl
      (fun e he => (spectator.contained e he).mono (fun _ v => .inr (.inr v)))
      (mark_union_cover (fun e he => (old.contained e he).mono (fun _ v => .inl v))
        (fun e he => (park.contained e he).mono (fun _ v => .inr (.inl v))))) next.winding
  have x := tube_exchange_of_good_marks hL cut a b
    (fun _ hu _ hv => gap.trans_le (lane.old_apart m t hu hv))
    (fun _ hu _ hv => gap.trans_le (lane.next_apart m t hu hv))
    (fun _ hx => .inl hx) good physL physR
  have types := relay_types park old next spectator x
    ⟨fun _ h => .inr (.inl h),fun _ h => .inr (.inl h)⟩
    ⟨fun _ h => .inr (.inr h),fun _ h => .inr (.inr h)⟩
  exact ⟨x,types.1,t,types.2⟩

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayConcreteExchange

-- P1 SOURCE PaperA.RelayExchangeStage block
/-
module

public import PaperA.RelayCavityTails
public import PaperA.RelayExchange
public import PaperA.ProjectionSafety

/-! Locality and homology of the exchange mask on a good stage of the
seam-inclusive torus. -/

@[expose] public section
namespace PaperA.Relay.Exchange
noncomputable section
open scoped Classical BigOperators symmDiff
open PaperA.FK PaperA.Ising PaperA.Components
open PaperA.FK.Torus PaperA.Ising.Torus PaperA.Cubical
open PaperA.Relay.Current

section FiniteGraph
variable {V E : Type*}

theorem adjacent_symm {G : Graph V E} {e f : E} (h : Adjacent G e f) :
    Adjacent G f e := by
  obtain ⟨v,a,b⟩ := h
  exact ⟨v,b,a⟩

theorem closed_subset_touching {G : Graph V E} {S A : Finset E} (subset : A ⊆ S)
    (closed : ∀ e ∈ A, ∀ f ∈ S, Adjacent G e f → f ∈ A) :
    A = touching G S {v | ∃ e ∈ A, Hits G {v} e} := by
  have conn {a b : E} (h : Connected (Adjacent G) S a b) : a ∈ A ↔ b ∈ A := by
    induction h with
    | rel e f h =>
      exact ⟨fun he => closed e he f h.2.1 h.2.2,
        fun hf => closed f hf e h.1 (adjacent_symm h.2.2)⟩
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  ext e
  constructor
  · intro he
    exact mem_touching_of_hits (subset he) (.inl ⟨e,he,.inl rfl⟩)
  · intro he
    obtain ⟨_,f,hf,hit,r⟩ := Finset.mem_filter.mp he
    apply (conn r).mp
    rcases hit with ⟨a,ha,atSrc⟩ | ⟨a,ha,atDst⟩
    · exact closed a ha f hf ⟨G.src f,atSrc,.inl rfl⟩
    · exact closed a ha f hf ⟨G.dst f,atDst,.inr rfl⟩

theorem boundary_of_closed_subset [Fintype E] {G : Graph V E} {S A : Finset E}
    (subset : A ⊆ S) (closed : ∀ e ∈ A, ∀ f ∈ S, Adjacent G e f → f ∈ A)
    (boundary : (incident G).mulVecLin (edgeBits S) = 0) :
    (incident G).mulVecLin (edgeBits A) = 0 := by
  rw [closed_subset_touching subset closed]
  exact boundary_touching _ boundary

def unionEdges (P : Finset E × Finset E) : Finset E := P.1 ∪ P.2

theorem left_subset_unionEdges (P : Finset E × Finset E) : P.1 ⊆ unionEdges P :=
  fun _ h => Finset.mem_union.mpr (.inl h)

theorem right_subset_unionEdges (P : Finset E × Finset E) : P.2 ⊆ unionEdges P :=
  fun _ h => Finset.mem_union.mpr (.inr h)

def region (G : Graph V E) (P : Finset E × Finset E) (U : Set V) : Finset E :=
  touching G (unionEdges P) U

def selected (G : Graph V E) (P : Finset E × Finset E) (U : Set V) : Finset E :=
  touching G (P.1 ∆ P.2) U

def regionClass (G : Graph V E) (H : Bits E →ₗ[Bit] Bits (Fin 4))
    (P : Finset E × Finset E) (U : Set V) : Bits (Fin 4) :=
  H (edgeBits (P.1 ∩ region G P U)) + H (edgeBits (P.2 ∩ region G P U))

def omitted (G : Graph V E) (P : Finset E × Finset E) (U : Set V) : Finset E :=
  ((P.1 ∆ P.2) ∩ region G P U) \ touching G (P.1 ∆ P.2) U

theorem xor_subset_union (P : Finset E × Finset E) : P.1 ∆ P.2 ⊆ P.1 ∪ P.2 := by
  intro e he
  rcases Finset.mem_symmDiff.mp he with h | h
  · exact Finset.mem_union.mpr (.inl h.1)
  · exact Finset.mem_union.mpr (.inr h.1)

theorem selected_subset_region (G : Graph V E) (P : Finset E × Finset E) (U : Set V) :
    touching G (P.1 ∆ P.2) U ⊆ (P.1 ∆ P.2) ∩ region G P U :=
  fun _ h => Finset.mem_inter.mpr ⟨touching_subset G _ U h,touching_mono (xor_subset_union P) h⟩

theorem omitted_even [Fintype E] (G : Graph V E) (P : Finset E × Finset E) (U : Set V)
    (b₁ : (incident G).mulVecLin (edgeBits P.1) = 0)
    (b₂ : (incident G).mulVecLin (edgeBits P.2) = 0) :
    (incident G).mulVecLin (edgeBits (omitted G P U)) = 0 := by
  apply boundary_of_closed_subset (S := P.1 ∆ P.2)
  · exact fun _ h => (Finset.mem_inter.mp (Finset.mem_sdiff.mp h).1).1
  · intro e he f hf adj
    obtain ⟨⟨heX,heR⟩,heNo⟩ := (Finset.mem_sdiff.mp he).imp_left Finset.mem_inter.mp
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr
      ⟨hf,touching_closed heR (xor_subset_union P hf) adj⟩,
      fun h => heNo (touching_closed h heX (adjacent_symm adj))⟩
  · simp only [edgeBits_xor,map_add,b₁,b₂,add_zero]

theorem omitted_subset_background {G : Graph V E} (P : Finset E × Finset E) (U W : Set V)
    (B : Finset E)
    (locality : ∀ u ∈ U, ∀ v, Reach G (P.1 ∪ P.2) u v → v ∉ W)
    (background : ∀ e ∈ P.1 ∪ P.2, ¬Hits G U e → ¬Hits G W e → e ∈ B) :
    omitted G P U ⊆ B := by
  intro e he
  obtain ⟨⟨heX,heR⟩,heNo⟩ := (Finset.mem_sdiff.mp he).imp_left Finset.mem_inter.mp
  exact background e (xor_subset_union P heX)
    (fun h => heNo (mem_touching_of_hits heX h)) (touching_endpoints locality heR)

theorem selected_disjoint_of_locality {G : Graph V E} (P : Finset E × Finset E) (U W : Set V)
    (locality : ∀ u ∈ U, ∀ v, Reach G (unionEdges P) u v → v ∉ W) :
    Disjoint (selected G P U) (selected G P W) := by
  apply Finset.disjoint_left.mpr
  intro e hU hW
  obtain ⟨_,a,ha,hit,path⟩ := Finset.mem_filter.mp hW
  have along {a b : E} (r : Connected (Adjacent G) (P.1 ∆ P.2) a b) :
      a ∈ selected G P U ↔ b ∈ selected G P U := by
    induction r with
    | rel a b h =>
      exact ⟨fun hA => touching_closed hA h.2.1 h.2.2,
        fun hB => touching_closed hB h.1 (adjacent_symm h.2.2)⟩
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have aU := (along path).mpr hU
  have ar : a ∈ region G P U := touching_mono (xor_subset_union P) aU
  exact touching_endpoints locality ar hit

theorem region_restriction_even [Fintype E] {G : Graph V E} (P : Finset E × Finset E)
    (U : Set V) {S : Finset E} (subset : S ⊆ unionEdges P)
    (cycle : (incident G).mulVecLin (edgeBits S) = 0) :
    (incident G).mulVecLin (edgeBits (S ∩ region G P U)) = 0 := by
  apply boundary_of_closed_subset (Finset.inter_subset_left) _ cycle
  intro e he f hf adj
  exact Finset.mem_inter.mpr ⟨hf,touching_closed (Finset.mem_inter.mp he).2 (subset hf) adj⟩

def leftInRegion (G : Graph V E) (P : Finset E × Finset E) (U : Set V) : Finset E :=
  P.1 ∩ region G P U

def rightInRegion (G : Graph V E) (P : Finset E × Finset E) (U : Set V) : Finset E :=
  P.2 ∩ region G P U

def removeMark (R M : Finset E) : Finset E := R \ M

theorem split_mark {R M : Finset E} (subset : M ⊆ R) :
    R = M ∆ removeMark R M := by
  ext e
  have one : e ∈ M → e ∈ R := fun h => subset h
  simp only [removeMark,Finset.mem_symmDiff,Finset.mem_sdiff]
  tauto

theorem edgeBits_split_mark {R M : Finset E} (subset : M ⊆ R) :
    edgeBits R = edgeBits M + edgeBits (removeMark R M) :=
  (congrArg edgeBits (split_mark subset)).trans (edgeBits_xor _ _)

/-- A distant mark and all of its incident occupancies stay fixed when the
two selected regions avoid the vertices of that mark. -/
theorem exchange_fixes_distant_marks {G : Graph V E} (P : Finset E × Finset E)
    (U W D : Set V) (M : Finset E)
    (inside : ∀ e ∈ M, G.src e ∈ D ∧ G.dst e ∈ D)
    (localU : ∀ u ∈ U, ∀ v, Reach G (unionEdges P) u v → v ∉ D)
    (localW : ∀ u ∈ W, ∀ v, Reach G (unionEdges P) u v → v ∉ D) :
    (Whole G P.1 M → Whole G (exchange G (U ∪ W) P).1 M) ∧
      (Whole G P.2 M → Whole G (exchange G (U ∪ W) P).2 M) := by
  apply exchange_fixes_whole
  intro e he hm
  have localPair : ∀ u ∈ U ∪ W, ∀ v, Reach G (unionEdges P) u v → v ∉ D := by
    rintro u (hu | hu) v path
    · exact localU u hu v path
    · exact localW u hu v path
  have noHit := touching_endpoints localPair (touching_mono (xor_subset_union P) hm)
  apply noHit
  rcases he with he | ⟨a,ha,v,atMark,atEdge⟩
  · exact .inl (inside e he).1
  · have hv : v ∈ D := by
      rcases atMark with atSrc | atDst
      · exact Set.mem_singleton_iff.mp atSrc ▸ (inside a ha).1
      · exact Set.mem_singleton_iff.mp atDst ▸ (inside a ha).2
    rcases atEdge with atSrc | atDst
    · exact .inl ((Set.mem_singleton_iff.mp atSrc).symm ▸ hv)
    · exact .inr ((Set.mem_singleton_iff.mp atDst).symm ▸ hv)

end FiniteGraph

section Torus
variable {L : ℕ} [NeZero L]

theorem no_shell_of_small_background {B : Finset (Bond L)} {τ : ℕ}
    (small : ¬Large (graph L) supDistance (τ + 1) B) :
    ¬ hasShellConnection (τ + 1) B := by
  rintro ⟨u,v,hs,path⟩
  have hfar := (Finset.mem_sdiff.mp hs).2
  have dcap : supDistance u v ≤ τ := by
    by_contra hn
    exact small ⟨u,v,by omega,path⟩
  apply hfar
  apply mem_supBall.mpr
  intro i
  exact (Finset.le_sup (f := fun j : Axis => coordDistance (u j) (v j))
    (Finset.mem_univ i)).trans (show (Finset.univ.sup fun j : Axis => coordDistance (u j) (v j)) ≤ τ
      from dcap)

/-- Every closed subset of a small-component background has zero torus
winding, by filling each component within its own short box. -/
theorem winding_zero_of_small_background (hL : 5 ≤ L) {τ : ℕ} (hcut : 4 * τ + 2 < L)
    {S B : Finset (Bond L)} (subset : S ⊆ B)
    (boundary : (incident (graph L)).mulVecLin (edgeBits S) = 0)
    (small : ¬ Large (graph L) supDistance (τ + 1) B) :
    h (edgeBits S) = 0 := by
  let s : cycles (graph L) B := ⟨edgeBits S,boundary,fun e ho => by
    have he : e ∉ S := fun hs => ho (subset hs)
    simp [edgeBits,he]⟩
  let b := edgeEncoding s.val
  have q : good b τ := good_of_no_shell hL hcut s (no_shell_of_small_background small)
  have bClosed : boundary₁ b = 0 := (even_iff s.val).mp boundary
  have bValid : ∀ e ∈ b.support, legalEdge e := encoding_legal s.val
  have cls (C : Finset (Edge (Fin L))) (hC : C ∈ allParts meet b.support) (i : Axis) :
      winding i (edgeChain C) = 0 := by
    obtain ⟨B',_,cover⟩ := q C hC
    have sub : C ⊆ b.support := by
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hC
      exact Finset.filter_subset _ _
    have v (e : Edge (Fin L)) (he : e ∈ (edgeChain C).support) : legalEdge e :=
      bValid e (sub (edgeChain_support_le C he))
    have cf := Grid.short_cycle_fills hL B' _ v (fun e he => cover e (edgeChain_support_le C he))
      (component_closed b bClosed C hC)
    exact ((Grid.physical_iff_even_zero_winding hL _ v).mp cf).2 i
  funext i
  change winding i b = 0
  have sum : (∑ C ∈ allParts meet b.support, edgeChain C) = b :=
    (sum_parts meet b.support atom).trans (support_edgeChain b)
  have w := congrArg (winding i) sum
  rw [map_sum,Finset.sum_eq_zero (fun C hC => cls C hC i)] at w
  exact w.symm

/-- The two neighbour-edge losses in the paper's last-exit argument use
the torus sup metric, including bonds crossing a periodic seam. -/
theorem torus_reach_locality (hL : 5 ≤ L) {A B : Finset (Bond L)}
    {U W : Set (Vertex L)} (radius : ℕ)
    (sep : ∀ u ∈ U, ∀ w ∈ W, radius + 2 < supDistance u w)
    (interior : ∀ a b, a ∉ U → b ∉ U → a ∉ W → b ∉ W →
      Step (graph L) A a b → Step (graph L) B a b)
    (small : ¬Large (graph L) supDistance (radius + 1) B) :
    ∀ u ∈ U, ∀ v, Reach (graph L) A u v → v ∉ W := by
  intro u hu v path
  apply reach_avoids_of_diameter supDistance radius supDistance_self supDistance_triangle
    (fun a b step => (supDistance_le_distance a b).trans (step_distance_le_one hL step))
    sep interior _ hu path
  intro a b r
  by_contra hn
  exact small ⟨a,b,by omega,r⟩

/-- The XOR mask at a tube has the winding of the full two-copy union
region. Any omitted XOR component is supported on the small background. -/
theorem selected_class_on_good_side (hL : 5 ≤ L) {τ : ℕ} (hcut : 4 * τ + 2 < L)
    (P : Finset (Bond L) × Finset (Bond L)) (U W : Set (Vertex L)) (B : Finset (Bond L))
    (ei : Bits (Fin 4))
    (b₁ : (incident (graph L)).mulVecLin (edgeBits P.1) = 0)
    (b₂ : (incident (graph L)).mulVecLin (edgeBits P.2) = 0)
    (locality : ∀ u ∈ U, ∀ v, Reach (graph L) (unionEdges P) u v → v ∉ W)
    (background : ∀ e ∈ unionEdges P, ¬Hits (graph L) U e → ¬Hits (graph L) W e → e ∈ B)
    (small : ¬ Large (graph L) supDistance (τ + 1) B)
    (marked : regionClass (graph L) h P U = ei) :
    h (edgeBits (selected (graph L) P U)) = ei := by
  apply class_touching_of_region h U P (region (graph L) P U) ei
    (selected_subset_region _ _ _) marked
  exact winding_zero_of_small_background hL hcut
    (omitted_subset_background P U W B locality background) (omitted_even _ P U b₁ b₂) small

/-- One winding mark contributes the class of its whole union region when
all other edges in that region belong to the small background. -/
theorem region_class_of_left_mark (hL : 5 ≤ L) {τ : ℕ} (hcut : 4 * τ + 2 < L)
    (P : Finset (Bond L) × Finset (Bond L)) (U : Set (Vertex L)) (M B : Finset (Bond L))
    (b₁ : (incident (graph L)).mulVecLin (edgeBits P.1) = 0)
    (b₂ : (incident (graph L)).mulVecLin (edgeBits P.2) = 0)
    (whole : Whole (graph L) P.1 M) (inRegion : M ⊆ leftInRegion (graph L) P U)
    (remain : removeMark (leftInRegion (graph L) P U) M ⊆ B)
    (other : rightInRegion (graph L) P U ⊆ B)
    (small : ¬Large (graph L) supDistance (τ + 1) B) :
    regionClass (graph L) h P U = h (edgeBits M) := by
  have leftEven : (incident (graph L)).mulVecLin (edgeBits (leftInRegion (graph L) P U)) = 0 :=
    region_restriction_even P U (left_subset_unionEdges P) b₁
  have rightEven : (incident (graph L)).mulVecLin (edgeBits (rightInRegion (graph L) P U)) = 0 :=
    region_restriction_even P U (right_subset_unionEdges P) b₂
  have markEven := boundary_of_closed_subset whole.subset whole.closed b₁
  have leftRestEven := leftEven
  rw [edgeBits_split_mark inRegion,map_add,markEven,zero_add] at leftRestEven
  have wleft := winding_zero_of_small_background hL hcut remain leftRestEven small
  have wright := winding_zero_of_small_background hL hcut other rightEven small
  change h (edgeBits (leftInRegion (graph L) P U)) +
    h (edgeBits (rightInRegion (graph L) P U)) = h (edgeBits M)
  rw [edgeBits_split_mark inRegion,map_add,wleft,wright,add_zero,add_zero]

theorem torus_exchange_preserves_physical (hL : 5 ≤ L)
    (P : Finset (Bond L) × Finset (Bond L)) (U W : Set (Vertex L))
    (phys₁ : physical (edgeBits P.1)) (phys₂ : physical (edgeBits P.2))
    (locality : ∀ u ∈ U, ∀ v, Reach (graph L) (unionEdges P) u v → v ∉ W)
    (same : h (edgeBits (selected (graph L) P U)) = h (edgeBits (selected (graph L) P W))) :
    physical (edgeBits (exchange (graph L) (U ∪ W) P).1) ∧
      physical (edgeBits (exchange (graph L) (U ∪ W) P).2) := by
  obtain ⟨b₁,z₁⟩ := (physical_iff hL _).mp phys₁
  obtain ⟨b₂,z₂⟩ := (physical_iff hL _).mp phys₂
  obtain ⟨b₁',b₂',z₁',z₂'⟩ :=
    exchange_preserves_null (graph L) U W h P b₁ b₂ z₁ z₂
      (selected_disjoint_of_locality P U W locality) same
  exact ⟨(physical_iff hL _).mpr ⟨b₁',z₁'⟩,(physical_iff hL _).mpr ⟨b₂',z₂'⟩⟩

end Torus
end
end PaperA.Relay.Exchange
-/
-- P1 END PaperA.RelayExchangeStage

-- P1 SOURCE PaperA.RelayFluxTranslation block
/-
module

public import PaperA.IsingTorusIsometries
public import PaperA.RelayScanPhase

/-! The winding of an even subgraph can be computed on any parallel cut.
Consequently translations of the native torus preserve winding. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators Fin.NatCast
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.FK.Torus.IsingGeometry
open PaperA.Ising PaperA.Ising.Torus PaperA.Relay.Scan

variable {L : ℕ} [NeZero L]

def crossesLayer (i : Axis) (k : Fin L) (e : Bond L) : Prop :=
  (bondAnchor e).1 = i ∧ (bondAnchor e).2 i = k

def layerFlux (i : Axis) (k : Fin L) (A : Finset (Bond L)) : Bit :=
  ∑ e ∈ A, if crossesLayer i k e then 1 else 0

def sliceVertices (i : Axis) (k : Fin L) : Finset (Vertex L) :=
  Finset.univ.filter fun v => v i = k

omit [NeZero L] in
@[simp] theorem mem_sliceVertices (i : Axis) (k : Fin L) (v : Vertex L) :
    v ∈ sliceVertices i k ↔ v i = k := by simp [sliceVertices]

theorem one_ne_zero_torus (hL : 5 ≤ L) : (1 : Fin L) ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  rw [Fin.val_one',Fin.val_zero,Nat.mod_eq_of_lt (by omega : 1 < L)] at hv
  omega

theorem slice_crossing_indicator (hL : 5 ≤ L) (i : Axis) (k : Fin L) (e : Bond L) :
    (if ((graph L).src e ∈ sliceVertices i k ∧ (graph L).dst e ∉ sliceVertices i k) ∨
        ((graph L).dst e ∈ sliceVertices i k ∧ (graph L).src e ∉ sliceVertices i k)
      then (1 : Bit) else 0) =
      (if crossesLayer i k e then 1 else 0) + (if crossesLayer i (k - 1) e then 1 else 0) := by
  obtain ⟨⟨d,x⟩,rfl⟩ := (bondAnchorEquiv hL).symm.surjective e
  have ends := graph_endpoints_bondOfAnchor hL d x
  rw [← forwardVertex_eq] at ends
  have ho := ordered_or_swapped_of_pair_eq ends
  have oriented :
      (if (x ∈ sliceVertices i k ∧ forwardVertex d x ∉ sliceVertices i k) ∨
          (forwardVertex d x ∈ sliceVertices i k ∧ x ∉ sliceVertices i k)
        then (1 : Bit) else 0) =
        (if crossesLayer i k (bondOfAnchor hL d x) then 1 else 0) +
          (if crossesLayer i (k - 1) (bondOfAnchor hL d x) then 1 else 0) := by
    by_cases hd : d = i
    · subst d
      simp only [mem_sliceVertices,forwardVertex,Function.update_self,crossesLayer,
        bondAnchor_bondOfAnchor,true_and]
      have pred : x i + 1 = k ↔ x i = k - 1 := eq_sub_iff_add_eq.symm
      by_cases hx : x i = k
      · have hy : x i + 1 ≠ k := fun he =>
          one_ne_zero_torus hL (add_left_cancel (he.trans ((add_zero (x i)).trans hx).symm))
        have cut : (x i = k ∧ x i + 1 ≠ k) ∨ (x i + 1 = k ∧ x i ≠ k) := .inl ⟨hx,hy⟩
        rw [ite_eq_left cut,ite_eq_left hx,ite_eq_right (fun hs => hy (pred.mpr hs)),add_zero]
      · by_cases hy : x i + 1 = k
        · have cut : (x i = k ∧ x i + 1 ≠ k) ∨ (x i + 1 = k ∧ x i ≠ k) := .inr ⟨hy,hx⟩
          rw [ite_eq_left cut,ite_eq_right hx,ite_eq_left (pred.mp hy),zero_add]
        · have cut : ¬((x i = k ∧ x i + 1 ≠ k) ∨ (x i + 1 = k ∧ x i ≠ k)) :=
            fun h => h.elim (fun h => hx h.1) (fun h => hy h.1)
          rw [ite_eq_right cut,ite_eq_right hx,ite_eq_right (fun hs => hy (pred.mpr hs)),zero_add]
    · simp [crossesLayer,bondAnchor_bondOfAnchor,mem_sliceVertices,forwardVertex,
        Function.update_of_ne (Ne.symm hd),hd]
  change (if ((graph L).src (bondOfAnchor hL d x) ∈ sliceVertices i k ∧
      (graph L).dst (bondOfAnchor hL d x) ∉ sliceVertices i k) ∨
      ((graph L).dst (bondOfAnchor hL d x) ∈ sliceVertices i k ∧
      (graph L).src (bondOfAnchor hL d x) ∉ sliceVertices i k)
      then (1 : Bit) else 0) = (if crossesLayer i k (bondOfAnchor hL d x) then 1 else 0) +
    (if crossesLayer i (k - 1) (bondOfAnchor hL d x) then 1 else 0)
  rcases ho with ⟨hs,ht⟩ | ⟨hs,ht⟩
  · simpa only [hs,ht] using oriented
  · simpa only [hs,ht,or_comm] using oriented

theorem slice_charge_eq_fluxes (hL : 5 ≤ L) (i : Axis) (k : Fin L) (A : Finset (Bond L)) :
    (∑ v ∈ sliceVertices i k, (incident (graph L)).mulVecLin (edgeBits A) v) =
      layerFlux i k A + layerFlux i (k - 1) A := by
  rw [cut_crossing_parity]
  calc
    _ = ∑ _e ∈ cutEdges (graph L) A (sliceVertices i k), (1 : Bit) := by simp
    _ = layerFlux i k A + layerFlux i (k - 1) A := by
      simp only [cutEdges,Finset.sum_filter,layerFlux,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro e _
      by_cases hc : ((graph L).src e ∈ sliceVertices i k ∧ (graph L).dst e ∉ sliceVertices i k) ∨
          ((graph L).dst e ∈ sliceVertices i k ∧ (graph L).src e ∉ sliceVertices i k) <;>
        simpa only [hc,ite_true,ite_false] using slice_crossing_indicator hL i k e

theorem layerFlux_constant (hL : 5 ≤ L) (i : Axis) (A : Finset (Bond L))
    (even : (incident (graph L)).mulVecLin (edgeBits A) = 0) (k l : Fin L) :
    layerFlux i k A = layerFlux i l A := by
  have adj (x : Fin L) : layerFlux i (x + 1) A = layerFlux i x A := by
    have eq := slice_charge_eq_fluxes hL i (x + 1) A
    simp only [even,Pi.zero_apply,Finset.sum_const_zero,add_sub_cancel_right] at eq
    have hz := congrArg (· + layerFlux i x A) eq
    simpa only [zero_add,add_assoc,ZModModule.add_self,add_zero] using hz.symm
  have step (n : ℕ) : layerFlux i (n : Fin L) A = layerFlux i 0 A := by
    induction n with
    | zero => rfl
    | succ n ih => simpa only [Nat.cast_succ] using (adj (n : Fin L)).trans ih
  have hk := step k.val
  have hl := step l.val
  simpa using hk.trans hl.symm

theorem cutValue_eq_anchor (hL : 5 ≤ L) (i : Axis) (e : Bond L) :
    cutValue i e.val = if crossesLayer i (-1) e then 1 else 0 := by
  obtain ⟨⟨d,x⟩,rfl⟩ := (bondAnchorEquiv hL).symm.surjective e
  change cutValue i (bondOfAnchor hL d x).val =
    (if crossesLayer i (-1) (bondOfAnchor hL d x) then 1 else 0)
  unfold crossesLayer
  rw [bondAnchor_bondOfAnchor]
  by_cases hi : d = i
  · subst d
    simp only [cutValue,bondOfAnchor,cellShape,ite_true,true_and]
    by_cases hx : x i = -1
    · simp [hx]
    · have hnot : (x i).val + 1 ≠ L := by
        intro he
        apply hx
        apply Fin.ext
        have h1 := (Fin.val_neg (x := (1 : Fin L)))
        rw [ite_eq_right (one_ne_zero_torus hL),Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < L)] at h1
        omega
      have hnext := Fin.val_add_one_of_lt' (by have := (x i).isLt; omega : (x i).val + 1 < L)
      have hlt : x i < x i + 1 := Fin.lt_def.mpr (by omega)
      have hn : (x i, x i + 1) ≠ (0,-1) := by
        rintro h
        obtain ⟨h0,h₁⟩ := Prod.mk.inj h
        have hv := congrArg Fin.val h₁
        have h1 := (Fin.val_neg (x := (1 : Fin L)))
        rw [ite_eq_right (one_ne_zero_torus hL),Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < L)] at h1
        rw [hnext,h1,h0,Fin.val_zero] at hv
        omega
      simp [hx,min_eq_left hlt.le,max_eq_right hlt.le,hn]
  · simp [cutValue,bondOfAnchor,hi]

theorem winding_eq_layerFlux (hL : 5 ≤ L) (i : Axis) (A : Finset (Bond L)) :
    h (edgeBits A) i = layerFlux i (-1) A := by
  have all : Finset.univ.filter (fun e : Bond L => e ∈ A) = A := by ext e; simp
  calc
    _ = ∑ e : Bond L, edgeBits A e * cutValue i e.val := by
      simp [h,edgeEncoding,Fintype.linearCombination_apply,winding,atom,map_sum,smul_eq_mul]
    _ = ∑ e : Bond L, if e ∈ A then cutValue i e.val else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      by_cases he : e ∈ A <;> simp [edgeBits,he]
    _ = _ := by rw [← Finset.sum_filter,all]; simp only [cutValue_eq_anchor hL,layerFlux]

def translated (hL : 5 ≤ L) (s : Vertex L) (A : Finset (Bond L)) : Finset (Bond L) :=
  A.map (translateBond hL s).toEmbedding

theorem layerFlux_translate (hL : 5 ≤ L) (s : Vertex L) (i : Axis) (k : Fin L)
    (A : Finset (Bond L)) :
    layerFlux i k (translated hL s A) = layerFlux i (k - s i) A := by
  unfold layerFlux translated
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro e _
  obtain ⟨⟨d,x⟩,rfl⟩ := (bondAnchorEquiv hL).symm.surjective e
  change (if crossesLayer i k (translateBond hL s (bondOfAnchor hL d x)) then 1 else 0) =
    (if crossesLayer i (k - s i) (bondOfAnchor hL d x) then 1 else 0)
  rw [translateBond_ofAnchor]
  simp [crossesLayer,bondAnchor_bondOfAnchor, Pi.add_apply,eq_sub_iff_add_eq]

theorem winding_translate_even (hL : 5 ≤ L) (s : Vertex L) (A : Finset (Bond L))
    (even : (incident (graph L)).mulVecLin (edgeBits A) = 0) :
    h (edgeBits (translated hL s A)) = h (edgeBits A) := by
  funext i
  rw [winding_eq_layerFlux hL,winding_eq_layerFlux hL,layerFlux_translate]
  exact layerFlux_constant hL i A even _ _

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayFluxTranslation

-- P1 SOURCE PaperA.RelayLaneScale block
/-
module

public import PaperA.RelayConcreteExchange
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The numerical separations required by the concrete exchanges hold
eventually for the logarithmic radii and square-root station count in U. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical Topology
open Filter PaperA.Cubical PaperA.FK.Torus

def logRadius (A : ℝ) (L : ℕ) : ℕ := ⌈A * Real.log (L : ℝ)⌉₊

def boxEdgeBound (h : ℕ) : ℕ := 4 * (2 * h + 1) ^ 4

def stationCount (L : ℕ) : ℕ := ⌈Real.sqrt (L : ℝ)⌉₊

structure LaneSizes (L rho b M h : ℕ) : Prop where
  torus : 5 ≤ L
  radius_pos : 0 < h
  room_box : 4 * (h - 1) + 2 < L
  background_smaller : b < L
  separation_margin : (h - 1) + 2 < 3 * b
  stages_pos : 0 < M
  park_room : 2 * (2 * rho + 3 * b + 1) ≤ L
  step_gap : 2 * rho + 3 * b ≤ L / M
  step_room : 2 * (L / M + 1) ≤ L
  spectator_room : 2 * rho + 3 * b ≤ L / 2

def laneOfSizes {L rho b M h : ℕ} [NeZero L] (f : Directions) (a : Vertex L)
    (s : LaneSizes L rho b M h) : Lane L :=
  ⟨f,a,rho,b,M,s.stages_pos,s.park_room,s.step_gap,s.step_room,s.spectator_room⟩

theorem four_radius_add_two_le_boxEdgeBound (h : ℕ) : 4 * h + 2 ≤ boxEdgeBound h := by
  have p : 2 * h + 1 ≤ (2 * h + 1) ^ 4 := by
    calc
      _ = (2 * h + 1) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right' (by omega) (by decide)
  unfold boxEdgeBound
  omega

theorem lane_dimension_estimate (m : ℕ) {A : ℝ} (hA : 0 < A) :
    ∀ᶠ L : ℕ in atTop, (2 * (m + logRadius A L) + 3 * boxEdgeBound (logRadius A L) + 2 : ℝ)
      ≤ Real.sqrt (L : ℝ) / 4 := by
  let C : ℝ := 2 * ((m : ℝ) + A + 1) + 12 * (2 * A + 3) ^ 4 + 2
  have cp : 0 < C := by dsimp [C]; positivity
  have small := (isLittleO_log_rpow_rpow_atTop 4 (show 0 < (1/2 : ℝ) by norm_num)).def
    (show 0 < 1 / (4 * C) by positivity)
  have bigLog : ∀ᶠ x : ℝ in atTop, 1 ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually_ge_atTop 1
  have goodReal : ∀ᶠ x : ℝ in atTop, 1 ≤ Real.log x ∧ 0 < x ∧
      Real.log x ^ (4 : ℕ) ≤ (1 / (4 * C)) * Real.sqrt x := by
    filter_upwards [small,bigLog,eventually_gt_atTop (0 : ℝ)] with x hs hl hx
    refine ⟨hl,hx,?_⟩
    rw [Real.rpow_ofNat (Real.log x) 4,← Real.sqrt_eq_rpow] at hs
    rw [Real.norm_of_nonneg (pow_nonneg ((by norm_num : (0 : ℝ) ≤ 1).trans hl) (4 : ℕ)),
      Real.norm_of_nonneg (Real.sqrt_nonneg x)] at hs
    exact hs
  have good : ∀ᶠ L : ℕ in atTop, 1 ≤ Real.log (L : ℝ) ∧ 0 < (L : ℝ) ∧
      Real.log (L : ℝ) ^ (4 : ℕ) ≤ (1 / (4 * C)) * Real.sqrt (L : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually goodReal
  filter_upwards [good] with L hL
  obtain ⟨hl,_,hsmall⟩ := hL
  let s := Real.log (L : ℝ)
  let g : ℝ := logRadius A L
  have sn : 0 ≤ s := (by norm_num : (0 : ℝ) ≤ 1).trans hl
  have gn : 0 ≤ g := by positivity
  have hceil : g ≤ A * s + 1 := (Nat.ceil_lt_add_one (mul_nonneg hA.le sn)).le
  have gh : g ≤ (A + 1) * s := by nlinarith
  have log4 : s ≤ s ^ 4 := by
    calc
      _ = s ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hl (by decide)
  have const : (1 : ℝ) ≤ s ^ 4 := hl.trans log4
  have hr : (m : ℝ) + g ≤ ((m : ℝ) + A + 1) * s ^ 4 := by
    have t := mul_le_mul_of_nonneg_left hl (show 0 ≤ (m : ℝ) by positivity)
    calc
      _ ≤ ((m : ℝ) + A + 1) * s := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left log4 (by positivity)
  have hb : (2 * g + 1) ^ 4 ≤ (2 * A + 3) ^ 4 * s ^ 4 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) 4
  have cap : 2 * ((m : ℝ) + g) + 12 * (2 * g + 1) ^ 4 + 2 ≤ C * s ^ 4 := by
    dsimp [C]
    nlinarith
  calc
    _ = 2 * ((m : ℝ) + g) + 12 * (2 * g + 1) ^ 4 + 2 := by
      simp only [boxEdgeBound,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_one]
      change 2 * ((m : ℝ) + g) + 3 * (4 * (2 * g + 1) ^ 4) + 2 = _
      ring
    _ ≤ _ := cap
    _ ≤ C * ((1 / (4 * C)) * Real.sqrt (L : ℝ)) := mul_le_mul_of_nonneg_left hsmall cp.le
    _ = _ := by field_simp

theorem eventually_lane_sizes (m : ℕ) {A : ℝ} (hA : 0 < A) :
    ∀ᶠ L : ℕ in atTop,
      LaneSizes L (m + logRadius A L) (boxEdgeBound (logRadius A L)) (stationCount L) (logRadius A L) := by
  have goodLog : ∀ᶠ L : ℕ in atTop, 1 ≤ Real.log (L : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 1)
  filter_upwards [lane_dimension_estimate m hA,eventually_ge_atTop (9 : ℕ),goodLog] with L hd large hl
  let h := logRadius A L
  let ρ := m + h
  let b := boxEdgeBound h
  let M := stationCount L
  have Ln : (0 : ℝ) ≤ L := by positivity
  have sq : Real.sqrt (L : ℝ) ^ 2 = L := Real.sq_sqrt Ln
  have sqn : 0 ≤ Real.sqrt (L : ℝ) := Real.sqrt_nonneg _
  have three : 3 ≤ Real.sqrt (L : ℝ) := (Real.le_sqrt (by norm_num) Ln).mpr (by norm_num; exact large)
  have sL : Real.sqrt (L : ℝ) ≤ L := by nlinarith
  have Mmin : 3 ≤ M := by
    exact_mod_cast three.trans (Nat.le_ceil (Real.sqrt (L : ℝ)))
  have Mmax : (M : ℝ) ≤ 2 * Real.sqrt (L : ℝ) := by
    have h := (Nat.ceil_lt_add_one sqn).le
    dsimp [M,stationCount]
    linarith
  have hpos : 0 < h := by
    have t : 0 < A * Real.log (L : ℝ) := mul_pos hA (lt_of_lt_of_le (by norm_num) hl)
    have u := t.trans_le (Nat.le_ceil (A * Real.log (L : ℝ)))
    exact Nat.cast_pos.mp u
  have D : (2 * (ρ : ℝ) + 3 * (b : ℝ) + 2) ≤ Real.sqrt (L : ℝ) / 4 := by
    simpa only [ρ,h,b,Nat.cast_add] using hd
  have half : 2 * (2 * ρ + 3 * b + 1) ≤ L := by
    have hs : (2 : ℝ) * (2 * (ρ : ℝ) + 3 * (b : ℝ) + 1) ≤ L := by linarith
    exact_mod_cast hs
  have timing : (2 * ρ + 3 * b) * M ≤ L := by
    have bb : (2 * (ρ : ℝ) + 3 * (b : ℝ)) * (M : ℝ) ≤
        (Real.sqrt (L : ℝ) / 4) * (2 * Real.sqrt (L : ℝ)) :=
      mul_le_mul (by linarith only [D]) Mmax (by positivity) (by positivity)
    have hh : (2 * (ρ : ℝ) + 3 * (b : ℝ)) * (M : ℝ) ≤ L := by nlinarith only [bb,sq,Ln]
    exact_mod_cast hh
  have carrier : L / M ≤ L / 3 := Nat.div_le_div_left Mmin (by decide)
  have hroom : 2 * (L / M + 1) ≤ L := by omega
  have cutBound : 4 * h + 2 ≤ b := four_radius_add_two_le_boxEdgeBound h
  change LaneSizes L ρ b M h
  refine ⟨by omega,hpos,by omega,by omega,by omega,by omega,half,?_,hroom,by omega⟩
  exact (Nat.le_div_iff_mul_le (by omega : 0 < M)).mpr timing

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayLaneScale

-- P1 SOURCE PaperA.RelayMarkedStages block
/-
module

public import PaperA.RelayTubeGeometry

/-! Marked whole components determine the deleted cavities. A good stage
then supplies locality and the class of each selected XOR region. -/

@[expose] public section
namespace PaperA.Relay.Marked
noncomputable section
open scoped Classical symmDiff
open PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Cubical
open PaperA.Relay.Current PaperA.Relay.Exchange PaperA.Relay.Tube

section FiniteGraph
variable {V E : Type*}

def Inside (G : Graph V E) (U : Set V) (e : E) : Prop :=
  G.src e ∈ U ∧ G.dst e ∈ U

theorem Inside.hits {G : Graph V E} {U : Set V} {e : E} (h : Inside G U e) : Hits G U e :=
  .inl h.1

theorem Inside.mono {G : Graph V E} {U W : Set V} {e : E} (sub : U ⊆ W)
    (h : Inside G U e) : Inside G W e := ⟨sub h.1,sub h.2⟩

def markedVertices (G : Graph V E) (marks : Finset E) : Set V :=
  {v | ∃ e ∈ marks, Hits G {v} e}

theorem markedVertices_subset {G : Graph V E} {marks : Finset E} {U : Set V}
    (cover : ∀ e ∈ marks, Inside G U e) : markedVertices G marks ⊆ U := by
  rintro v ⟨e,he,h⟩
  rcases h with hs | hd
  · exact Set.mem_singleton_iff.mp hs ▸ (cover e he).1
  · exact Set.mem_singleton_iff.mp hd ▸ (cover e he).2

def cavity [Fintype E] (G : Graph V E) (marks : Finset E) : Finset E :=
  Finset.univ.filter fun e => ¬Hits G (markedVertices G marks) e

def commonBackground [Fintype E] (G : Graph V E)
    (P marks : Finset E × Finset E) : Finset E :=
  unionEdges (removeMark P.1 marks.1, removeMark P.2 marks.2) ∩
    (cavity G marks.1 ∩ cavity G marks.2)

theorem outside_marks_mem_background [Fintype E] {G : Graph V E}
    {P marks : Finset E × Finset E} {U : Set V}
    (left : ∀ e ∈ marks.1, Inside G U e) (right : ∀ e ∈ marks.2, Inside G U e)
    {e : E} (he : e ∈ unionEdges P) (outside : ¬Hits G U e) :
    e ∈ commonBackground G P marks := by
  have hl : e ∉ marks.1 := fun hm => outside ((left e hm).hits)
  have hr : e ∉ marks.2 := fun hm => outside ((right e hm).hits)
  have hc (M : Finset E) (sub : markedVertices G M ⊆ U) : e ∈ cavity G M :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hh =>
      outside (hh.imp (fun hs => sub hs) (fun hd => sub hd))⟩
  have bg : e ∈ unionEdges (removeMark P.1 marks.1, removeMark P.2 marks.2) := by
    rcases Finset.mem_union.mp he with h | h
    · exact Finset.mem_union.mpr (.inl (Finset.mem_sdiff.mpr ⟨h,hl⟩))
    · exact Finset.mem_union.mpr (.inr (Finset.mem_sdiff.mpr ⟨h,hr⟩))
  exact Finset.mem_inter.mpr ⟨bg,Finset.mem_inter.mpr
    ⟨hc _ (markedVertices_subset left),hc _ (markedVertices_subset right)⟩⟩

theorem step_in_background [Fintype E] {G : Graph V E} {P marks : Finset E × Finset E} {U : Set V}
    (left : ∀ e ∈ marks.1, Inside G U e) (right : ∀ e ∈ marks.2, Inside G U e)
    {x y : V} (hx : x ∉ U) (hy : y ∉ U) (s : Step G (unionEdges P) x y) :
    Step G (commonBackground G P marks) x y := by
  obtain ⟨e,he,ends⟩ := s
  have hout : ¬Hits G U e := by
    rcases ends with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · simpa only [Hits,h₁,h₂,not_or] using And.intro hx hy
    · simpa only [Hits,h₁,h₂,not_or] using And.intro hy hx
  exact ⟨e,outside_marks_mem_background left right he hout,ends⟩

/-- This side's mark is in the left copy; every other mark is confined to
one of the other indicated tubes. -/
structure LeftMark (G : Graph V E) (P marks : Finset E × Finset E) (U others : Set V) where
  edges : Finset E
  marked : edges ⊆ marks.1
  whole : Whole G P.1 edges
  contained : ∀ e ∈ edges, Inside G U e
  remaining : ∀ e ∈ marks.1, e ∉ edges → Inside G others e
  opposite : ∀ e ∈ marks.2, Inside G others e

theorem LeftMark.coverLeft {G : Graph V E} {P marks : Finset E × Finset E} {U others : Set V}
    (m : LeftMark G P marks U others) : ∀ e ∈ marks.1, Inside G (U ∪ others) e := by
  intro e he
  by_cases hm : e ∈ m.edges
  · exact (m.contained e hm).mono (fun _ h => .inl h)
  · exact (m.remaining e he hm).mono (fun _ h => .inr h)

theorem LeftMark.coverRight {G : Graph V E} {P marks : Finset E × Finset E} {U others : Set V}
    (m : LeftMark G P marks U others) : ∀ e ∈ marks.2, Inside G (U ∪ others) e :=
  fun e he => (m.opposite e he).mono (fun _ h => .inr h)

theorem LeftMark.inRegion {G : Graph V E} {P marks : Finset E × Finset E} {U others : Set V}
    (m : LeftMark G P marks U others) : m.edges ⊆ leftInRegion G P U :=
  fun e he => Finset.mem_inter.mpr ⟨m.whole.subset he,
    mem_touching_of_hits (left_subset_unionEdges P (m.whole.subset he)) (m.contained e he).hits⟩

theorem LeftMark.rest_in_background {G : Graph V E} {P marks : Finset E × Finset E}
    {U others : Set V} (m : LeftMark G P marks U others)
    (locality : ∀ u ∈ U, ∀ v, Reach G (unionEdges P) u v → v ∉ others) :
    removeMark (leftInRegion G P U) m.edges ⊆ removeMark P.1 marks.1 := by
  intro e he
  obtain ⟨⟨heL,heR⟩,hm⟩ := (Finset.mem_sdiff.mp he).imp_left Finset.mem_inter.mp
  exact Finset.mem_sdiff.mpr ⟨heL,fun mark => touching_endpoints locality heR (m.remaining e mark hm).hits⟩

theorem LeftMark.right_in_background {G : Graph V E} {P marks : Finset E × Finset E}
    {U others : Set V} (m : LeftMark G P marks U others)
    (locality : ∀ u ∈ U, ∀ v, Reach G (unionEdges P) u v → v ∉ others) :
    rightInRegion G P U ⊆ removeMark P.2 marks.2 := by
  intro e he
  obtain ⟨heL,heR⟩ := Finset.mem_inter.mp he
  exact Finset.mem_sdiff.mpr ⟨heL,fun mark => touching_endpoints locality heR (m.opposite e mark).hits⟩

theorem unionEdges_swap (P : Finset E × Finset E) : unionEdges P.swap = unionEdges P := by
  exact Finset.union_comm _ _

theorem commonBackground_swap [Fintype E] (G : Graph V E) (P marks : Finset E × Finset E) :
    commonBackground G P.swap marks.swap = commonBackground G P marks := by
  unfold commonBackground unionEdges
  rw [Prod.fst_swap,Prod.snd_swap,Prod.fst_swap,Prod.snd_swap,Finset.union_comm,Finset.inter_comm (cavity G marks.2)]

theorem region_swap (G : Graph V E) (P : Finset E × Finset E) (U : Set V) :
    region G P.swap U = region G P U := by rw [region,region,unionEdges_swap]

theorem selected_swap (G : Graph V E) (P : Finset E × Finset E) (U : Set V) :
    Exchange.selected G P.swap U = Exchange.selected G P U := by
  unfold Exchange.selected
  rw [Prod.fst_swap,Prod.snd_swap,symmDiff_comm]

end FiniteGraph

section Torus
variable {L : ℕ} [NeZero L]

structure GoodCavities (P marks : Finset (Bond L) × Finset (Bond L)) (τ : ℕ) : Prop where
  left : ¬ Large (graph L) supDistance (τ + 1) (removeMark P.1 marks.1)
  right : ¬ Large (graph L) supDistance (τ + 1) (removeMark P.2 marks.2)
  common : ¬ Large (graph L) supDistance (τ + 1) (commonBackground (graph L) P marks)

theorem GoodCavities.swap {P marks : Finset (Bond L) × Finset (Bond L)} {τ : ℕ}
    (g : GoodCavities P marks τ) : GoodCavities P.swap marks.swap τ :=
  ⟨g.right,g.left,by rw [commonBackground_swap]; exact g.common⟩

theorem reach_within_good_tube (hL : 5 ≤ L) {τ : ℕ}
    {P marks : Finset (Bond L) × Finset (Bond L)} {U others : Set (Vertex L)}
    (left : ∀ e ∈ marks.1, Inside (graph L) (U ∪ others) e)
    (right : ∀ e ∈ marks.2, Inside (graph L) (U ∪ others) e)
    (good : GoodCavities P marks τ)
    (apart : ∀ u ∈ U, ∀ v ∈ others, τ + 2 < supDistance u v) :
    ∀ u ∈ U, ∀ v, Reach (graph L) (unionEdges P) u v →
      v ∈ neighbourhood U (τ + 3) ∧ v ∉ others := by
  let forbidden := others ∪ (neighbourhood U (τ + 3))ᶜ
  have outside : ∀ u ∈ U, ∀ v ∈ forbidden, τ + 2 < supDistance u v := by
    intro u hu v hv
    rcases hv with hf | hf
    · exact apart u hu v hf
    · exact lt_of_le_of_lt (by omega : τ + 2 ≤ τ + 3)
        (lt_of_not_ge (fun h => hf ⟨u,hu,h⟩))
  have interior : ∀ a b, a ∉ U → b ∉ U → a ∉ forbidden → b ∉ forbidden →
      Step (graph L) (unionEdges P) a b → Step (graph L) (commonBackground (graph L) P marks) a b := by
    intro a b ha hb hfa hfb s
    exact step_in_background left right (fun h => h.elim ha (fun h => hfa (.inl h)))
      (fun h => h.elim hb (fun h => hfb (.inl h))) s
  intro u hu v path
  have avoid := torus_reach_locality hL τ outside interior good.common u hu v path
  exact ⟨not_not.mp (fun h => avoid (.inr h)),fun h => avoid (.inl h)⟩

theorem selected_endpoints_in_neighbourhood (hL : 5 ≤ L) {τ : ℕ}
    {P marks : Finset (Bond L) × Finset (Bond L)} {U others : Set (Vertex L)}
    (left : ∀ e ∈ marks.1, Inside (graph L) (U ∪ others) e)
    (right : ∀ e ∈ marks.2, Inside (graph L) (U ∪ others) e)
    (good : GoodCavities P marks τ)
    (apart : ∀ u ∈ U, ∀ v ∈ others, τ + 2 < supDistance u v) :
    ∀ e ∈ Exchange.selected (graph L) P U, Inside (graph L) (neighbourhood U (τ + 3)) e := by
  intro e he
  have locality := reach_within_good_tube hL left right good apart
  have noHit := touching_endpoints
    (W := (neighbourhood U (τ + 3))ᶜ)
    (fun u hu v p h => h (locality u hu v p).1)
    (touching_mono (xor_subset_union P) he)
  exact ⟨not_not.mp (fun h => noHit (.inl h)),not_not.mp (fun h => noHit (.inr h))⟩

theorem left_mark_winds_selected (hL : 5 ≤ L) {τ : ℕ} (hcut : 4 * τ + 2 < L)
    {P marks : Finset (Bond L) × Finset (Bond L)} {U others : Set (Vertex L)}
    (m : LeftMark (graph L) P marks U others)
    (bL : (incident (graph L)).mulVecLin (edgeBits P.1) = 0)
    (bR : (incident (graph L)).mulVecLin (edgeBits P.2) = 0)
    (good : GoodCavities P marks τ)
    (apart : ∀ u ∈ U, ∀ v ∈ others, τ + 2 < supDistance u v) :
    h (edgeBits (Exchange.selected (graph L) P U)) = h (edgeBits m.edges) := by
  have loc : ∀ u ∈ U, ∀ v, Reach (graph L) (unionEdges P) u v → v ∉ others :=
    fun u hu v p => (reach_within_good_tube hL m.coverLeft m.coverRight good apart u hu v p).2
  have cover : ∀ e ∈ unionEdges P, ¬Hits (graph L) U e → ¬Hits (graph L) others e →
      e ∈ commonBackground (graph L) P marks := by
    intro e he hU hOthers
    exact outside_marks_mem_background m.coverLeft m.coverRight he
      (fun h => h.elim (fun hs => hs.elim (fun hu => hU (.inl hu)) (fun ho => hOthers (.inl ho)))
        (fun hd => hd.elim (fun hu => hU (.inr hu)) (fun ho => hOthers (.inr ho))))
  have wRegion : regionClass (graph L) h P U = h (edgeBits m.edges) := by
    have leftEven : (incident (graph L)).mulVecLin (edgeBits (leftInRegion (graph L) P U)) = 0 :=
      region_restriction_even P U (left_subset_unionEdges P) bL
    have rightEven : (incident (graph L)).mulVecLin (edgeBits (rightInRegion (graph L) P U)) = 0 :=
      region_restriction_even P U (right_subset_unionEdges P) bR
    have markEven := boundary_of_closed_subset m.whole.subset m.whole.closed bL
    have leftRestEven := leftEven
    rw [edgeBits_split_mark m.inRegion,map_add,markEven,zero_add] at leftRestEven
    have wleft := winding_zero_of_small_background hL hcut (m.rest_in_background loc) leftRestEven good.left
    have wright := winding_zero_of_small_background hL hcut (m.right_in_background loc) rightEven good.right
    change h (edgeBits (leftInRegion (graph L) P U)) +
      h (edgeBits (rightInRegion (graph L) P U)) = h (edgeBits m.edges)
    rw [edgeBits_split_mark m.inRegion,map_add,wleft,wright,add_zero,add_zero]
  exact selected_class_on_good_side hL hcut _ U others _ _ bL bR loc cover good.common wRegion

theorem right_mark_winds_selected (hL : 5 ≤ L) {τ : ℕ} (hcut : 4 * τ + 2 < L)
    {P marks : Finset (Bond L) × Finset (Bond L)} {U others : Set (Vertex L)}
    (m : LeftMark (graph L) P.swap marks.swap U others)
    (bL : (incident (graph L)).mulVecLin (edgeBits P.1) = 0)
    (bR : (incident (graph L)).mulVecLin (edgeBits P.2) = 0)
    (good : GoodCavities P marks τ)
    (apart : ∀ u ∈ U, ∀ v ∈ others, τ + 2 < supDistance u v) :
    h (edgeBits (Exchange.selected (graph L) P U)) = h (edgeBits m.edges) := by
  rw [← selected_swap _ P U]
  exact left_mark_winds_selected hL hcut m bR bL good.swap apart

end Torus
end
end PaperA.Relay.Marked
-/
-- P1 END PaperA.RelayMarkedStages

-- P1 SOURCE PaperA.RelayStageTypes block
/-
module

public import PaperA.RelayMarkedStages

/-! Named winding types for the physical and relay coordinates, and the
type transfer caused by an exchange of two marked tube components. -/

@[expose] public section
namespace PaperA.Relay.Marked
noncomputable section
open scoped Classical symmDiff
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising
open PaperA.Relay.Current PaperA.Relay.Exchange PaperA.Relay.Tube

variable {L : ℕ} [NeZero L]

structure TubeComponent (P : Finset (Bond L)) (U : Set (Vertex L)) (w : Bits (Fin 4)) where
  edges : Finset (Bond L)
  whole : Whole (graph L) P edges
  contained : ∀ e ∈ edges, Inside (graph L) U e
  winding : h (edgeBits edges) = w

def PairType (U W : Set (Vertex L)) (w : Bits (Fin 4)) (P : Finset (Bond L)) : Prop :=
  Nonempty (TubeComponent P U w × TubeComponent P W w)

def SpectatorType (f : Directions) (a : Vertex L) (radius : ℕ)
    (U : Set (Vertex L)) (w : Bits (Fin 4)) (P : Finset (Bond L)) : Prop :=
  ∃ t : Fin L, PairType U (tube f.long radius (spectatorAxis f a t)) w P

theorem mem_unionEdges_iff {E : Type*} (P : Finset E × Finset E) (e : E) :
    e ∈ unionEdges P ↔ e ∈ P.1 ∨ e ∈ P.2 := Finset.mem_union

theorem distinct_marks {P : Finset (Bond L)} {U W : Set (Vertex L)} {w : Bits (Fin 4)}
    (m : TubeComponent P U w) (n : TubeComponent P W w) (disjoint : Disjoint U W) :
    m.edges ≠ n.edges := by
  intro heq
  obtain ⟨e,he⟩ := m.whole.nonempty
  exact Set.disjoint_left.mp disjoint (m.contained e he).1 (n.contained e (heq ▸ he)).1

def qualifyLeft {P marks : Finset (Bond L) × Finset (Bond L)}
    {U others : Set (Vertex L)} {w : Bits (Fin 4)} (m : TubeComponent P.1 U w)
    (other : Finset (Bond L)) (cover : marks.1 = unionEdges (m.edges,other))
    (same : ∀ e ∈ other, Inside (graph L) others e)
    (opposite : ∀ e ∈ marks.2, Inside (graph L) others e) :
    LeftMark (graph L) P marks U others where
  edges := m.edges
  marked := by rw [cover]; exact left_subset_unionEdges (m.edges,other)
  whole := m.whole
  contained := m.contained
  remaining := fun e he hm => same e (by
    rw [cover] at he
    rcases (mem_unionEdges_iff _ _).mp he with he | he
    · exact (hm he).elim
    · exact he)
  opposite := opposite

inductive SideMark (P marks : Finset (Bond L) × Finset (Bond L))
    (U others : Set (Vertex L)) (w : Bits (Fin 4))
  | left (m : LeftMark (graph L) P marks U others) (wind : h (edgeBits m.edges) = w)
  | right (m : LeftMark (graph L) P.swap marks.swap U others) (wind : h (edgeBits m.edges) = w)

theorem SideMark.cover {P marks : Finset (Bond L) × Finset (Bond L)}
    {U others : Set (Vertex L)} {w : Bits (Fin 4)} (m : SideMark P marks U others w) :
    (∀ e ∈ marks.1, Inside (graph L) (U ∪ others) e) ∧
      (∀ e ∈ marks.2, Inside (graph L) (U ∪ others) e) := by
  cases m with
  | left a _ => exact ⟨a.coverLeft,a.coverRight⟩
  | right a _ => exact ⟨a.coverRight,a.coverLeft⟩

theorem SideMark.selected_winding {P marks : Finset (Bond L) × Finset (Bond L)}
    {U others : Set (Vertex L)} {w : Bits (Fin 4)} {τ : ℕ}
    (m : SideMark P marks U others w) (hL : 5 ≤ L) (cut : 4 * τ + 2 < L)
    (bL : (incident (graph L)).mulVecLin (edgeBits P.1) = 0)
    (bR : (incident (graph L)).mulVecLin (edgeBits P.2) = 0)
    (good : GoodCavities P marks τ) (apart : ∀ u ∈ U, ∀ v ∈ others, τ + 2 < supDistance u v) :
    h (edgeBits (Exchange.selected (graph L) P U)) = w := by
  cases m with
  | left a wind => exact (left_mark_winds_selected hL cut a bL bR good apart).trans wind
  | right a wind => exact (right_mark_winds_selected hL cut a bL bR good apart).trans wind

structure TubeExchange (P : Finset (Bond L) × Finset (Bond L))
    (U W otherU otherW : Set (Vertex L)) (τ : ℕ) (w : Bits (Fin 4)) : Prop where
  leftLocal : ∀ u ∈ U, ∀ v, Reach (graph L) (unionEdges P) u v →
    v ∈ neighbourhood U (τ + 3) ∧ v ∉ otherU
  rightLocal : ∀ u ∈ W, ∀ v, Reach (graph L) (unionEdges P) u v →
    v ∈ neighbourhood W (τ + 3) ∧ v ∉ otherW
  leftInside : ∀ e ∈ Exchange.selected (graph L) P U, Inside (graph L) (neighbourhood U (τ + 3)) e
  rightInside : ∀ e ∈ Exchange.selected (graph L) P W, Inside (graph L) (neighbourhood W (τ + 3)) e
  partsDisjoint : Disjoint (Exchange.selected (graph L) P U) (Exchange.selected (graph L) P W)
  leftWinding : h (edgeBits (Exchange.selected (graph L) P U)) = w
  rightWinding : h (edgeBits (Exchange.selected (graph L) P W)) = w
  physicalLeft : physical (edgeBits (exchange (graph L) (U ∪ W) P).1)
  physicalRight : physical (edgeBits (exchange (graph L) (U ∪ W) P).2)

/-- Locality, winding, and admissibility of the exchange follow from
named whole marks, their tube separation, and the three cavity tests. -/
theorem tube_exchange_of_good_marks (hL : 5 ≤ L) {τ : ℕ} (cut : 4 * τ + 2 < L)
    {P marks : Finset (Bond L) × Finset (Bond L)} {U W otherU otherW : Set (Vertex L)}
    {w : Bits (Fin 4)} (m : SideMark P marks U otherU w) (n : SideMark P marks W otherW w)
    (sepU : ∀ u ∈ U, ∀ v ∈ otherU, τ + 2 < supDistance u v)
    (sepW : ∀ u ∈ W, ∀ v ∈ otherW, τ + 2 < supDistance u v)
    (opp : W ⊆ otherU) (good : GoodCavities P marks τ)
    (physL : physical (edgeBits P.1)) (physR : physical (edgeBits P.2)) :
    TubeExchange P U W otherU otherW τ w := by
  have localU := reach_within_good_tube hL m.cover.1 m.cover.2 good sepU
  have localW := reach_within_good_tube hL n.cover.1 n.cover.2 good sepW
  have noJoin (u : Vertex L) (hu : u ∈ U) (v : Vertex L)
      (p : Reach (graph L) (unionEdges P) u v) : v ∉ W :=
    fun hv => (localU u hu v p).2 (opp hv)
  have left := m.selected_winding hL cut ((physical_iff hL _).mp physL).1
    ((physical_iff hL _).mp physR).1 good sepU
  have right := n.selected_winding hL cut ((physical_iff hL _).mp physL).1
    ((physical_iff hL _).mp physR).1 good sepW
  have phys := torus_exchange_preserves_physical hL P U W physL physR noJoin (left.trans right.symm)
  exact ⟨localU,localW,
    selected_endpoints_in_neighbourhood hL m.cover.1 m.cover.2 good sepU,
    selected_endpoints_in_neighbourhood hL n.cover.1 n.cover.2 good sepW,
    selected_disjoint_of_locality P U W noJoin,left,right,phys.1,phys.2⟩

def transferLeft {P : Finset (Bond L) × Finset (Bond L)} {U active : Set (Vertex L)}
    {w : Bits (Fin 4)} (m : TubeComponent P.1 U w) (sub : U ⊆ active) :
    TubeComponent (exchange (graph L) active P).2 U w where
  edges := m.edges
  whole := (exchange_transfers_whole (fun e he => (m.contained e he).mono sub)).1 m.whole
  contained := m.contained
  winding := m.winding

def transferRight {P : Finset (Bond L) × Finset (Bond L)} {U active : Set (Vertex L)}
    {w : Bits (Fin 4)} (m : TubeComponent P.2 U w) (sub : U ⊆ active) :
    TubeComponent (exchange (graph L) active P).1 U w where
  edges := m.edges
  whole := (exchange_transfers_whole (fun e he => (m.contained e he).mono sub)).2 m.whole
  contained := m.contained
  winding := m.winding

def keepLeft {P : Finset (Bond L) × Finset (Bond L)} {U W D : Set (Vertex L)}
    {w : Bits (Fin 4)} (m : TubeComponent P.1 D w)
    (left : ∀ u ∈ U, ∀ v, Reach (graph L) (unionEdges P) u v → v ∉ D)
    (right : ∀ u ∈ W, ∀ v, Reach (graph L) (unionEdges P) u v → v ∉ D) :
    TubeComponent (exchange (graph L) (U ∪ W) P).1 D w where
  edges := m.edges
  whole := (exchange_fixes_distant_marks P U W D m.edges m.contained left right).1 m.whole
  contained := m.contained
  winding := m.winding

def keepRight {P : Finset (Bond L) × Finset (Bond L)} {U W D : Set (Vertex L)}
    {w : Bits (Fin 4)} (m : TubeComponent P.2 D w)
    (left : ∀ u ∈ U, ∀ v, Reach (graph L) (unionEdges P) u v → v ∉ D)
    (right : ∀ u ∈ W, ∀ v, Reach (graph L) (unionEdges P) u v → v ∉ D) :
    TubeComponent (exchange (graph L) (U ∪ W) P).2 D w where
  edges := m.edges
  whole := (exchange_fixes_distant_marks P U W D m.edges m.contained left right).2 m.whole
  contained := m.contained
  winding := m.winding

theorem nucleation_type {P : Finset (Bond L) × Finset (Bond L)} {U W : Set (Vertex L)}
    {w : Bits (Fin 4)} (input : PairType U W w P.2) :
    PairType U W w (exchange (graph L) (U ∪ W) P).1 := by
  obtain ⟨a,b⟩ := input
  exact ⟨transferRight a (fun _ h => .inl h),transferRight b (fun _ h => .inr h)⟩

theorem closure_type {P : Finset (Bond L) × Finset (Bond L)} {U W : Set (Vertex L)}
    {w : Bits (Fin 4)} (input : PairType U W w P.1) :
    PairType U W w (exchange (graph L) (U ∪ W) P).2 := by
  obtain ⟨a,b⟩ := input
  exact ⟨transferLeft a (fun _ h => .inl h),transferLeft b (fun _ h => .inr h)⟩

theorem relay_types {P : Finset (Bond L) × Finset (Bond L)}
    {U W A S otherU otherW : Set (Vertex L)} {w : Bits (Fin 4)} {τ : ℕ}
    (park : TubeComponent P.1 A w) (old : TubeComponent P.1 U w)
    (next : TubeComponent P.2 W w) (spectator : TubeComponent P.2 S w)
    (step : TubeExchange P U W otherU otherW τ w)
    (pa : A ⊆ otherU ∧ A ⊆ otherW) (ps : S ⊆ otherU ∧ S ⊆ otherW) :
    PairType A W w (exchange (graph L) (U ∪ W) P).1 ∧
      PairType U S w (exchange (graph L) (U ∪ W) P).2 := by
  exact ⟨⟨keepLeft park (fun u hu v p hv => (step.leftLocal u hu v p).2 (pa.1 hv))
      (fun u hu v p hv => (step.rightLocal u hu v p).2 (pa.2 hv)),
    transferRight next (fun _ h => .inr h)⟩,
    ⟨transferLeft old (fun _ h => .inl h),
      keepRight spectator (fun u hu v p hv => (step.leftLocal u hu v p).2 (ps.1 hv))
        (fun u hu v p hv => (step.rightLocal u hu v p).2 (ps.2 hv))⟩⟩

end
end PaperA.Relay.Marked
-/
-- P1 END PaperA.RelayStageTypes

-- P1 SOURCE PaperA.RelayTubeGeometry block
/-
module

public import PaperA.RelayExchangeStage

/-! Appendix U: concrete parallel tubes, the balanced cyclic relay stations,
and their transverse separations on the torus. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators Fin.NatCast
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus
open PaperA.Relay.Current PaperA.Relay.Exchange

variable {L : ℕ} [NeZero L]

def tube (long : Axis) (radius : ℕ) (centre : Vertex L) : Set (Vertex L) :=
  {v | ∀ d : Axis, d ≠ long → coordDistance (centre d) (v d) ≤ radius}

def neighbourhood (U : Set (Vertex L)) (radius : ℕ) : Set (Vertex L) :=
  {v | ∃ u ∈ U, supDistance u v ≤ radius}

def shift (d : Axis) (n : ℕ) (v : Vertex L) : Vertex L :=
  fun i => v i + if i = d then (n : Fin L) else 0

@[simp] theorem shift_at (d : Axis) (n : ℕ) (v : Vertex L) :
    shift d n v d = v d + (n : Fin L) := by simp [shift]

@[simp] theorem shift_off {d i : Axis} (ne : i ≠ d) (n : ℕ) (v : Vertex L) :
    shift d n v i = v i := by simp [shift,ne]

theorem shift_add (d : Axis) (m n : ℕ) (v : Vertex L) :
    shift d (m + n) v = shift d n (shift d m v) := by
  funext i
  by_cases h : i = d
  · subst i
    simp [Nat.cast_add,add_assoc]
  · simp [h]

@[simp] theorem shift_zero (d : Axis) (v : Vertex L) : shift d 0 v = v := by
  funext i
  by_cases h : i = d <;> simp [shift,h]

@[simp] theorem shift_period (d : Axis) (v : Vertex L) : shift d L v = v := by
  funext i
  by_cases h : i = d <;> simp [shift,h]

theorem coordDistance_forward (a : Fin L) {n : ℕ} (hn : 2 * n ≤ L) :
    coordDistance a (a + (n : Fin L)) = n := by
  by_cases hz : n = 0
  · subst n
    simp
  · have hlt : n < L := by omega
    have hc : (n : Fin L).val = n := by rw [Fin.val_natCast,Nat.mod_eq_of_lt hlt]
    have hne : (n : Fin L) ≠ 0 := by
      intro he
      rw [he,Fin.val_zero] at hc
      exact hz hc.symm
    rw [coordDistance,add_sub_cancel_left,cycleNorm,Fin.val_neg,ite_eq_right hne,hc]
    omega

theorem tube_separation {long d : Axis} (ne : d ≠ long) {radius gap : ℕ}
    {a b u v : Vertex L} (ha : u ∈ tube long radius a) (hb : v ∈ tube long radius b)
    (gapAB : 2 * radius + gap ≤ coordDistance (a d) (b d)) :
    gap ≤ supDistance u v := by
  have h₁ := coordDistance_triangle (a d) (u d) (b d)
  have h₂ := coordDistance_triangle (u d) (v d) (b d)
  have hu := ha d ne
  have hv := hb d ne
  have hs : coordDistance (u d) (v d) ≤ supDistance u v :=
    Finset.le_sup (f := fun i : Axis => coordDistance (u i) (v i)) (Finset.mem_univ d)
  rw [coordDistance_symm (v d) (b d)] at h₂
  omega

theorem supDistance_symm (u v : Vertex L) : supDistance u v = supDistance v u := by
  unfold supDistance
  apply Finset.sup_congr rfl
  intro i _
  exact coordDistance_symm _ _

structure Directions where
  axes : Fin 4 ≃ Axis

def Directions.long (f : Directions) : Axis := f.axes 0
def Directions.travel (f : Directions) : Axis := f.axes 1
def Directions.park (f : Directions) : Axis := f.axes 2
def Directions.spectator (f : Directions) : Axis := f.axes 3

theorem Directions.travel_ne_long (f : Directions) : f.travel ≠ f.long :=
  f.axes.injective.ne (by decide)

theorem Directions.park_ne_long (f : Directions) : f.park ≠ f.long :=
  f.axes.injective.ne (by decide)

theorem Directions.spectator_ne_long (f : Directions) : f.spectator ≠ f.long :=
  f.axes.injective.ne (by decide)

theorem Directions.park_ne_travel (f : Directions) : f.park ≠ f.travel :=
  f.axes.injective.ne (by decide)

theorem Directions.spectator_ne_travel (f : Directions) : f.spectator ≠ f.travel :=
  f.axes.injective.ne (by decide)

theorem Directions.spectator_ne_park (f : Directions) : f.spectator ≠ f.park :=
  f.axes.injective.ne (by decide)

/-- Place the larger steps first. This fixes a deterministic choice among
the balanced partitions of one period used in the paper. -/
def stationOffset (L M m : ℕ) : ℕ := m * (L / M) + min m (L % M)

theorem stationOffset_at_start (L M : ℕ) : stationOffset L M 0 = 0 := by
  simp [stationOffset]

theorem stationOffset_at_end (L M : ℕ) (hM : 0 < M) : stationOffset L M M = L := by
  have hrem := Nat.mod_lt L hM
  have hsum := Nat.mod_add_div L M
  unfold stationOffset
  rw [min_eq_right hrem.le]
  omega

theorem stationOffset_step (L M m : ℕ) :
    stationOffset L M (m + 1) = stationOffset L M m +
      (L / M + if m < L % M then 1 else 0) := by
  unfold stationOffset
  rw [Nat.add_mul,one_mul]
  split <;> omega

def station (f : Directions) (a : Vertex L) (radius b M m : ℕ) : Vertex L :=
  shift f.travel (stationOffset L M m) (shift f.park (2 * radius + 3 * b + 1) a)

def spectatorAxis (f : Directions) (a : Vertex L) (t : Fin L) : Vertex L :=
  shift f.travel t.val (shift f.spectator (L / 2) a)

theorem station_closed (f : Directions) (a : Vertex L) (radius b M : ℕ) (hM : 0 < M) :
    station f a radius b M M = station f a radius b M 0 := by
  simp [station,stationOffset_at_end L M hM,stationOffset_at_start]

theorem station_next (f : Directions) (a : Vertex L) (radius b M m : ℕ) :
    station f a radius b M (m + 1) =
      shift f.travel (L / M + if m < L % M then 1 else 0) (station f a radius b M m) := by
  unfold station
  rw [stationOffset_step,shift_add]

theorem park_station_separation (f : Directions) (a : Vertex L) {radius b M m : ℕ}
    (room : 2 * (2 * radius + 3 * b + 1) ≤ L)
    {u v : Vertex L} (hu : u ∈ tube f.long radius a)
    (hv : v ∈ tube f.long radius (station f a radius b M m)) :
    3 * b ≤ supDistance u v := by
  apply tube_separation f.park_ne_long hu hv
  simp only [station,shift_off f.park_ne_travel,shift_at,coordDistance_forward _ room]
  omega

theorem successive_stations_separation (f : Directions) (a : Vertex L) {radius b M m : ℕ}
    (gap : 2 * radius + 3 * b ≤ L / M) (room : 2 * (L / M + 1) ≤ L)
    {u v : Vertex L} (hu : u ∈ tube f.long radius (station f a radius b M m))
    (hv : v ∈ tube f.long radius (station f a radius b M (m + 1))) :
    3 * b ≤ supDistance u v := by
  apply tube_separation f.travel_ne_long hu hv
  rw [station_next,shift_at,coordDistance_forward]
  · split <;> omega
  · split <;> omega

theorem park_spectator_separation (f : Directions) (a : Vertex L) (t : Fin L)
    {radius b : ℕ} (room : 2 * radius + 3 * b ≤ L / 2)
    {u v : Vertex L} (hu : u ∈ tube f.long radius a)
    (hv : v ∈ tube f.long radius (spectatorAxis f a t)) :
    3 * b ≤ supDistance u v := by
  apply tube_separation f.spectator_ne_long hu hv
  simpa only [spectatorAxis,shift_off f.spectator_ne_travel,shift_at,
    coordDistance_forward _ (show 2 * (L / 2) ≤ L by omega)] using room

theorem station_spectator_separation (f : Directions) (a : Vertex L) (t : Fin L)
    {radius b M m : ℕ} (room : 2 * radius + 3 * b ≤ L / 2)
    {u v : Vertex L} (hu : u ∈ tube f.long radius (station f a radius b M m))
    (hv : v ∈ tube f.long radius (spectatorAxis f a t)) :
    3 * b ≤ supDistance u v := by
  apply tube_separation f.spectator_ne_long hu hv
  simpa only [station,spectatorAxis,shift_off f.spectator_ne_travel,shift_off f.spectator_ne_park,
    shift_at,coordDistance_forward _ (show 2 * (L / 2) ≤ L by omega)] using room

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayTubeGeometry

-- P1 SOURCE PaperA.RelayTypeTranslation block
/-
module

public import PaperA.RelayConcreteExchange
public import PaperA.RelayFluxTranslation

/-! Native torus translation transports the full spectator orbit and
preserves the zero-winding Gibbs mass of the relay partner types. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators Fin.NatCast
open PaperA.FK PaperA.FK.Torus PaperA.FK.Torus.IsingGeometry
open PaperA.Cubical PaperA.Ising PaperA.Ising.Torus PaperA.FiniteBadEvents
open PaperA.Relay.Marked PaperA.Relay.Exchange PaperA.Relay.Current PaperA.Components

section Relabel
variable {V E W D : Type*} {G : Graph V E} {H : Graph W D}

theorem relabel_hits_singleton (f : GraphRelabel G H) (v : V) (e : E) :
    Hits H {f.vertex v} (f.edge e) ↔ Hits G {v} e := by
  rcases f.ends e with ⟨hs,hd⟩ | ⟨hs,hd⟩ <;>
    simp [Hits,hs,hd,or_comm]

theorem relabel_adjacent (f : GraphRelabel G H) (a b : E) :
    Adjacent H (f.edge a) (f.edge b) ↔ Adjacent G a b := by
  constructor
  · rintro ⟨v,ha,hb⟩
    obtain ⟨u,rfl⟩ := f.vertex.surjective v
    exact ⟨u,(relabel_hits_singleton f u a).mp ha,(relabel_hits_singleton f u b).mp hb⟩
  · rintro ⟨v,ha,hb⟩
    exact ⟨f.vertex v,(relabel_hits_singleton f v a).mpr ha,(relabel_hits_singleton f v b).mpr hb⟩

theorem relabel_whole (f : GraphRelabel G H) {A C : Finset E} (whole : Whole G A C) :
    Whole H (A.map f.edge.toEmbedding) (C.map f.edge.toEmbedding) := by
  have conn {a b : E} (h : Connected (Adjacent G) C a b) :
      Connected (Adjacent H) (C.map f.edge.toEmbedding) (f.edge a) (f.edge b) := by
    induction h with
    | rel a b h =>
      exact .rel _ _ ⟨Finset.mem_map.mpr ⟨a,h.1,rfl⟩,Finset.mem_map.mpr ⟨b,h.2.1,rfl⟩,
        (relabel_adjacent f a b).mpr h.2.2⟩
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  refine ⟨whole.nonempty.map,Finset.map_subset_map.mpr whole.subset,?_,?_⟩
  · intro a ha b hb
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hb
    exact conn (whole.connected u hu v hv)
  · intro a ha b hb adj
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hb
    exact Finset.mem_map.mpr ⟨v,whole.closed u hu v hv ((relabel_adjacent f u v).mp adj),rfl⟩

end Relabel

variable {L : ℕ} [NeZero L]

theorem tube_translation (i : Axis) (r : ℕ) (u v s : Vertex L) :
    v + s ∈ tube i r (u + s) ↔ v ∈ tube i r u := by
  have eq (d : Axis) : coordDistance ((u + s) d) ((v + s) d) = coordDistance (u d) (v d) := by
    simp only [coordDistance,Pi.add_apply,add_sub_add_right_eq_sub]
  simp only [tube,Set.mem_ofPred_eq,eq]

theorem translated_even_iff (hL : 5 ≤ L) (s : Vertex L) (P : Finset (Bond L)) :
    (incident (graph L)).mulVecLin (edgeBits (translated hL s P)) = 0 ↔
      (incident (graph L)).mulVecLin (edgeBits P) = 0 := by
  exact (translationRelabel hL s).boundary_map_iff P 0

theorem translateBond_cancel (hL : 5 ≤ L) (s : Vertex L) (e : Bond L) :
    translateBond hL (-s) (translateBond hL s e) = e := by
  obtain ⟨⟨d,x⟩,rfl⟩ := (bondAnchorEquiv hL).symm.surjective e
  rw [show (bondAnchorEquiv hL).symm (d,x) = bondOfAnchor hL d x from rfl,
    translateBond_ofAnchor,translateBond_ofAnchor]
  simp

theorem translated_cancel (hL : 5 ≤ L) (s : Vertex L) (A : Finset (Bond L)) :
    translated hL (-s) (translated hL s A) = A := by
  unfold translated
  rw [Finset.map_map]
  ext e
  constructor
  · intro he
    obtain ⟨a,ha,eq⟩ := Finset.mem_map.mp he
    change translateBond hL (-s) (translateBond hL s a) = e at eq
    rw [translateBond_cancel] at eq
    exact eq ▸ ha
  · intro he
    exact Finset.mem_map.mpr ⟨e,he,translateBond_cancel hL s e⟩

def translateMark (hL : 5 ≤ L) (s : Vertex L) (i : Axis) (r : ℕ) {a : Vertex L}
    {P : Finset (Bond L)} {w : Bits (Fin 4)}
    (cycle : (incident (graph L)).mulVecLin (edgeBits P) = 0)
    (m : TubeComponent P (tube i r a) w) :
    TubeComponent (translated hL s P) (tube i r (a + s)) w where
  edges := translated hL s m.edges
  whole := relabel_whole (translationRelabel hL s) m.whole
  contained := by
    intro e he
    obtain ⟨a',ha',rfl⟩ := Finset.mem_map.mp he
    have old := m.contained a' ha'
    have hs := (tube_translation i r a _ s).mpr old.1
    have hd := (tube_translation i r a _ s).mpr old.2
    rcases (translationRelabel hL s).ends a' with ⟨e₁,e₂⟩ | ⟨e₁,e₂⟩
    · exact ⟨e₁.symm ▸ hs,e₂.symm ▸ hd⟩
    · exact ⟨e₁.symm ▸ hd,e₂.symm ▸ hs⟩
  winding := (winding_translate_even hL s _ (boundary_of_closed_subset m.whole.subset m.whole.closed cycle)).trans
    m.winding

theorem pair_type_translate_iff (hL : 5 ≤ L) (s : Vertex L) (i : Axis) (r : ℕ) (a b : Vertex L)
    {P : Finset (Bond L)} {w : Bits (Fin 4)}
    (cycle : (incident (graph L)).mulVecLin (edgeBits P) = 0) :
    PairType (tube i r (a + s)) (tube i r (b + s)) w (translated hL s P) ↔
      PairType (tube i r a) (tube i r b) w P := by
  constructor
  · rintro ⟨m,n⟩
    have tc := (translated_even_iff hL s P).mpr cycle
    have hm := translateMark hL (-s) i r tc m
    have hn := translateMark hL (-s) i r tc n
    rw [translated_cancel,add_neg_cancel_right] at hm hn
    exact ⟨hm,hn⟩
  · rintro ⟨m,n⟩
    exact ⟨translateMark hL s i r cycle m,translateMark hL s i r cycle n⟩

theorem homogeneous_point_translate (hL : 5 ≤ L) (s : Vertex L) (x : ℝ)
    (P : Finset (Bond L)) :
    nullPoint (graph L) (fun _ => x) h (translated hL s P) =
      nullPoint (graph L) (fun _ => x) h P := by
  let a := (incident (graph L)).mulVecLin
  by_cases ev : a (edgeBits P) = 0
  · have et := (translated_even_iff hL s P).mpr ev
    have wt := winding_translate_even hL s P ev
    unfold nullPoint
    rw [wt]
    by_cases hw : h (edgeBits P) = 0
    · rw [ite_eq_left hw,ite_eq_left hw,sourcePoint,sourcePoint,ite_eq_left et,ite_eq_left ev]
      exact (translationRelabel hL s).sourceWeight_map P (fun _ => x)
    · rw [ite_eq_right hw,ite_eq_right hw]
  · have ent : a (edgeBits (translated hL s P)) ≠ 0 := fun hh =>
      ev ((translated_even_iff hL s P).mp hh)
    have hz : sourcePoint (graph L) (fun _ => x) 0 P = 0 := by rw [sourcePoint,ite_eq_right ev]
    have hzt : sourcePoint (graph L) (fun _ => x) 0 (translated hL s P) = 0 := by
      rw [sourcePoint,ite_eq_right ent]
    simp only [nullPoint,hz,hzt,ite_self]

def translatedEquiv (hL : 5 ≤ L) (s : Vertex L) : Equiv.Perm (Finset (Bond L)) where
  toFun := translated hL s
  invFun := translated hL (-s)
  left_inv := translated_cancel hL s
  right_inv := by intro A; simpa only [neg_neg] using translated_cancel hL (-s) A

theorem translated_type_mass (hL : 5 ≤ L) (s : Vertex L) (x : ℝ)
    (A B : Finset (Bond L) → Prop)
    (relate : ∀ P, (incident (graph L)).mulVecLin (edgeBits P) = 0 →
      (B (translated hL s P) ↔ A P)) :
    eventMass (nullSubgraphLaw (graph L) (fun _ => x) h) B =
      eventMass (nullSubgraphLaw (graph L) (fun _ => x) h) A := by
  let μ := nullSubgraphLaw (graph L) (fun _ => x) h
  unfold eventMass
  rw [← Equiv.sum_comp (translatedEquiv hL s) (fun P => if B P then μ P else 0)]
  apply Finset.sum_congr rfl
  intro P _
  change (if B (translated hL s P) then μ (translated hL s P) else 0) =
    (if A P then μ P else 0)
  have stable : μ (translated hL s P) = μ P := by
    unfold μ nullSubgraphLaw
    rw [homogeneous_point_translate]
  rw [stable]
  by_cases ev : (incident (graph L)).mulVecLin (edgeBits P) = 0
  · by_cases hA : A P
    · simp only [(relate P ev).mpr hA,hA,ite_true]
    · have hB : ¬B (translated hL s P) := fun hB => hA ((relate P ev).mp hB)
      simp only [hB,hA,ite_false]
  · have hz : sourcePoint (graph L) (fun _ => x) 0 P = 0 := by rw [sourcePoint,ite_eq_right ev]
    have hμ : μ P = 0 := by simp [μ,nullSubgraphLaw,nullPoint,hz]
    simp [hμ]

def shiftVector (d : Axis) (t : Fin L) : Vertex L :=
  fun i => if i = d then t else 0

theorem shift_eq_add_vector (d : Axis) (n : ℕ) (a : Vertex L) :
    shift d n a = a + shiftVector d (n : Fin L) := rfl

theorem shiftVector_add (d : Axis) (s t : Fin L) :
    shiftVector d (s + t) = shiftVector d s + shiftVector d t := by
  funext i
  by_cases h : i = d <;> simp [shiftVector,h]

theorem spectatorAxis_shift (f : Directions) (a : Vertex L) (t δ : Fin L) :
    spectatorAxis f a t + shiftVector f.travel δ = spectatorAxis f a (t + δ) := by
  have castVal (v : Fin L) : ((v.val : ℕ) : Fin L) = v := by
    apply Fin.ext
    rw [Fin.val_natCast,Nat.mod_eq_of_lt v.isLt]
  simp only [spectatorAxis,shift_eq_add_vector,castVal,shiftVector_add,add_assoc]

def Lane.stepAmount (lane : Lane L) (m : ℕ) : ℕ := L / lane.M + if m < L % lane.M then 1 else 0

theorem spectator_type_advance_iff (lane : Lane L) (hL : 5 ≤ L) (m : ℕ)
    (P : Finset (Bond L)) (cycle : (incident (graph L)).mulVecLin (edgeBits P) = 0) :
    SpectatorType lane.f lane.a lane.rho (lane.moving (m+1)) lane.class
      (translated hL (shiftVector lane.f.travel (lane.stepAmount m : Fin L)) P) ↔
    SpectatorType lane.f lane.a lane.rho (lane.moving m) lane.class P := by
  let δ : Fin L := (lane.stepAmount m : Fin L)
  let s := shiftVector lane.f.travel δ
  let a := station lane.f lane.a lane.rho lane.b lane.M m
  have advancing : lane.moving (m+1) = tube lane.f.long lane.rho (a + s) := by
    unfold Lane.moving
    rw [station_next,shift_eq_add_vector]
    rfl
  rw [advancing]
  constructor
  · rintro ⟨t,mt⟩
    let t₀ := t - δ
    have back : spectatorAxis lane.f lane.a t₀ + s = spectatorAxis lane.f lane.a t := by
      rw [spectatorAxis_shift,show t₀ + δ = t by simp [t₀]]
    refine ⟨t₀,(pair_type_translate_iff hL s _ _ a (spectatorAxis lane.f lane.a t₀) cycle).mp ?_⟩
    rwa [back]
  · rintro ⟨t,mt⟩
    refine ⟨t+δ,?_⟩
    have advancedMark := (pair_type_translate_iff hL s _ _ a (spectatorAxis lane.f lane.a t) cycle).mpr mt
    rw [show spectatorAxis lane.f lane.a t + s = spectatorAxis lane.f lane.a (t+δ) from
      spectatorAxis_shift lane.f lane.a t δ] at advancedMark
    exact advancedMark

theorem relay_partner_type_mass_eq (lane : Lane L) (hL : 5 ≤ L) (m : ℕ) (x : ℝ) :
    eventMass (nullSubgraphLaw (graph L) (fun _ => x) h)
      (SpectatorType lane.f lane.a lane.rho (lane.moving (m+1)) lane.class) =
    eventMass (nullSubgraphLaw (graph L) (fun _ => x) h)
      (SpectatorType lane.f lane.a lane.rho (lane.moving m) lane.class) :=
  translated_type_mass hL (shiftVector lane.f.travel (lane.stepAmount m : Fin L)) x _ _
    (spectator_type_advance_iff lane hL m)

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayTypeTranslation
