module

public import PaperA.RelayCavityTails
public import PaperA.RelayPaperColdEstimates

/-!
# K.4 · Uniform cavity tails

Paper label: relay:lem:tails.

Checked Lean declarations:
- `PaperA.Relay.Current.torus_uniform_cavity_tails`
- `PaperA.Relay.Tube.relay_pair_and_cavity_bounds_of_strict_cold_coupling`

The following Lean source blocks belong to this result. The build restores each
block to its original module so that shared imports and private declarations
retain their original scope.
-/

-- P1 SOURCE PaperA.FKFiniteEnergyUpper block
/-
module

public import PaperA.FKDecreasingTilt
public import PaperA.FKSubgraph

/-! Single-edge upper finite energy, including conditioning on decreasing events. -/

@[expose] public section
namespace PaperA.FK

noncomputable section
open scoped BigOperators Classical

variable {V E : Type*} [Fintype V] [Fintype E]

private theorem graphLaw_insert_le (G : Graph V E) {p : E → ℝ} (hp : admissible p)
    (e : E) (A : Finset E) (he : e ∉ A) :
    graphLaw G p (insert e A) ≤ p e * (graphLaw G p A + graphLaw G p (insert e A)) := by
  have spinsLe : spins G (insert e A) ≤ spins G A := by
    intro x hx b hb
    exact hx b (Finset.mem_insert_of_mem hb)
  have count : clusters G (insert e A) ≤ clusters G A := by
    rw [← spin_dimension, ← spin_dimension]
    exact Submodule.finrank_mono spinsLe
  let U := ∏ b ∈ Finset.univ.erase e, bondFactor p A b
  have hU : 0 ≤ U := by
    apply Finset.prod_nonneg
    intro b _
    unfold bondFactor
    split
    · exact (hp b).1
    · exact sub_nonneg.mpr (hp b).2
  have closed : (∏ b, bondFactor p A b) = (1-p e)*U := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e), bondFactor, ite_eq_right he]
  have common : (∏ b ∈ Finset.univ.erase e, bondFactor p (insert e A) b) = U := by
    apply Finset.prod_congr rfl
    intro b hb
    simp [bondFactor, Finset.mem_insert, (Finset.mem_erase.mp hb).1]
  have opened : (∏ b, bondFactor p (insert e A) b) = p e*U := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e), common]
    simp [bondFactor]
  simp only [graphLaw, ← add_div, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (partition_pos G hp).le
  simp only [weight, closed, opened]
  have hcount := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) count) hU
  have hscaled := mul_le_mul_of_nonneg_left hcount (mul_nonneg (hp e).1 (sub_nonneg.mpr (hp e).2))
  calc
    _ = p e*(2 ^ clusters G (insert e A) * (p e*U)) +
          p e*(1-p e)*(2 ^ clusters G (insert e A)*U) := by ring
    _ ≤ p e*(2 ^ clusters G (insert e A) * (p e*U)) +
          p e*(1-p e)*(2 ^ clusters G A*U) := add_le_add (le_refl _) hscaled
    _ = _ := by ring

/-- Opening a bond can only reduce the cluster count, so its marginal
occupation is at most the bare bond parameter. -/
theorem graphEvent_occupied_le_parameter (G : Graph V E) {p : E → ℝ}
    (hp : admissible p) (e : E) :
    graphEvent G p (fun ω => e ∈ ω) ≤ p e := by
  let toggle (A : Finset E) := if e ∈ A then A.erase e else insert e A
  have inv : Function.Involutive toggle := by
    intro A
    by_cases h : e ∈ A <;> simp [toggle, h]
  let σ := inv.toPerm toggle
  let g := graphLaw G p
  let f (A : Finset E) := @ite ℝ (e ∈ A) (Classical.propDecidable _) (g A) 0
  have pair (A : Finset E) (h : e ∉ A) :
      f A + f (insert e A) ≤ p e*(g A + g (insert e A)) := by
    simpa [f,g,h] using graphLaw_insert_le G hp e A h
  have pointwise (A : Finset E) : f A + f (σ A) ≤ p e*(g A + g (σ A)) := by
    change f A + f (toggle A) ≤ p e*(g A + g (toggle A))
    by_cases h : e ∈ A
    · simp only [toggle, h, ite_true]
      rw [add_comm (f A), add_comm (g A)]
      simpa only [Finset.insert_erase h] using pair (A.erase e) (Finset.notMem_erase e A)
    · simpa only [toggle, h, ite_false] using pair A h
  have sum : (∑ A, (f A + f (σ A))) ≤ ∑ A, p e*(g A + g (σ A)) :=
    Finset.sum_le_sum fun A _ => pointwise A
  have mass : (∑ A, g A) = 1 := graphLaw_sum G hp
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Equiv.sum_comp σ f, Equiv.sum_comp σ g, mass] at sum
  change (∑ A, f A) ≤ p e
  linarith only [sum]

/-- The occupied-bond marginal also bounds the conditional occupation
given an event that decreases when bonds are added. -/
theorem graphEvent_decreasing_occupied_le_mul (G : Graph V E) {p : E → ℝ}
    (hp : admissible p) (D : Finset E → Prop)
    (dec : ∀ a b, a ⊆ b → D b → D a) (e : E) :
    graphEvent G p (fun ω => D ω ∧ e ∈ ω) ≤
      graphEvent G p D * graphEvent G p (fun ω => e ∈ ω) := by
  have cov := graphEvent_inter_le_mul G hp (fun ω => e ∈ ω) D
    (fun _ _ hsub he => hsub he) dec
  simpa only [and_comm (a := e ∈ _)] using cov

omit [Fintype V] in
/-- The all-closed configuration guarantees positive event mass if
every bond parameter is strictly less than one. -/
theorem graphEvent_pos_of_empty (G : Graph V E) {p : E → ℝ}
    (hp : ∀ e, 0 ≤ p e ∧ p e < 1) (D : Finset E → Prop) (hD : D ∅) :
    0 < graphEvent G p D := by
  have admiss : admissible p := fun e => ⟨(hp e).1,(hp e).2.le⟩
  have weight_pos : 0 < weight G p ∅ := by
    unfold weight
    apply mul_pos (by positivity)
    apply Finset.prod_pos
    intro e _
    simpa [bondFactor] using sub_pos.mpr (hp e).2
  unfold graphEvent
  apply Finset.sum_pos'
  · intro ω _
    split
    · exact graphLaw_nonneg G admiss ω
    · exact le_rfl
  · refine ⟨∅,Finset.mem_univ _,?_⟩
    rw [ite_eq_left hD]
    exact div_pos weight_pos (partition_pos G admiss)

end
end PaperA.FK
-/
-- P1 END PaperA.FKFiniteEnergyUpper

-- P1 SOURCE PaperA.FKHaloQuotient block
/-
module

public import PaperA.BernoulliHaloConditioning
public import PaperA.FKExteriorConditioning

/-! Contract exactly the occupied exterior edges to obtain the induced
boundary partition seen by the retained FK bonds. -/

@[expose] public section
namespace PaperA.FK

noncomputable section
open scoped BigOperators Classical
open PaperA.FiniteBadEvents

variable {W F : Type*}

/-- Put the retained open labels back together with the occupied exterior. -/
def completeHalo (inside : F → Prop) (outside : Finset F) (ω : Finset {f // inside f}) : Finset F :=
  ω.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ outside.filter (fun f => ¬inside f)

theorem mem_completeHalo (inside : F → Prop) (outside : Finset F) (ω : Finset {f // inside f}) (f : F) :
    f ∈ completeHalo inside outside ω ↔ (∃ h : inside f, (⟨f, h⟩ : {f // inside f}) ∈ ω) ∨ (f ∈ outside ∧ ¬inside f) := by
  simp only [completeHalo, Finset.mem_union, Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk]
  apply or_congr_left
  constructor
  · rintro ⟨⟨a, ha⟩, hw, rfl⟩
    exact ⟨ha, hw⟩
  · rintro ⟨h, hf⟩
    exact ⟨⟨f, h⟩, hf, rfl⟩

@[simp] theorem restrictTo_completeHalo (inside : F → Prop) (outside : Finset F)
    (ω : Finset {f // inside f}) : restrictTo inside (completeHalo inside outside ω) = ω := by
  ext e
  simp [mem_completeHalo, e.property]

/-- Quotienting the vertices by paths in the occupied exterior realizes
the induced boundary identifications. Exterior classes with no halo
vertex are isolated, so their cluster factors are constant. -/
def inducedHaloGraph (H : Graph W F) (inside : F → Prop) (outside : Finset F) :
    Graph (Component H (outside.filter (fun f => ¬inside f))) {f // inside f} where
  src e := Quot.mk _ (H.src e.val)
  dst e := Quot.mk _ (H.dst e.val)

private def component_completeHalo_equiv (H : Graph W F) (inside : F → Prop)
    (outside : Finset F) (ω : Finset {f // inside f}) :
    Component H (completeHalo inside outside ω) ≃ Component (inducedHaloGraph H inside outside) ω := by
  let J := inducedHaloGraph H inside outside
  let liftExterior : Component H (outside.filter (fun f => ¬inside f)) → Component H (completeHalo inside outside ω) :=
    Quot.lift (fun x => Quot.mk _ x) (by
      rintro x y ⟨f, hf, rfl, rfl⟩
      exact Quot.sound ⟨f, Finset.mem_union_right _ hf, rfl, rfl⟩)
  let fromVertex : W → Component J ω := fun x => Quot.mk _ (Quot.mk _ x)
  let forwards : Component H (completeHalo inside outside ω) → Component J ω := Quot.lift fromVertex (by
    rintro x y ⟨f, hf, rfl, rfl⟩
    rcases (mem_completeHalo inside outside ω f).mp hf with ⟨hf, hfω⟩ | he
    · exact Quot.sound ⟨⟨f, hf⟩, hfω, rfl, rfl⟩
    · apply congrArg (Quot.mk _)
      exact Quot.sound ⟨f, Finset.mem_filter.mpr he, rfl, rfl⟩)
  let backwards : Component J ω → Component H (completeHalo inside outside ω) := Quot.lift liftExterior (by
    rintro x y ⟨f, hf, rfl, rfl⟩
    change (Quot.mk _ (H.src f.val) : Component H (completeHalo inside outside ω)) = Quot.mk _ (H.dst f.val)
    exact Quot.sound ⟨f.val, (mem_completeHalo inside outside ω f.val).mpr (Or.inl ⟨f.property, hf⟩), rfl, rfl⟩)
  refine ⟨forwards, backwards, ?_, ?_⟩
  · intro x
    induction x using Quot.inductionOn
    rfl
  · intro x
    induction x using Quot.inductionOn with
    | _ y =>
      induction y using Quot.inductionOn
      rfl

theorem clusters_completeHalo (H : Graph W F) (inside : F → Prop)
    (outside : Finset F) (ω : Finset {f // inside f}) :
    clusters H (completeHalo inside outside ω) = clusters (inducedHaloGraph H inside outside) ω :=
  Nat.card_congr (component_completeHalo_equiv H inside outside ω)

variable {V E : Type*} [Fintype E] [Fintype F] {G : Graph V E} {H : Graph W F}

/-- After pinning the exterior, the entire weight of a valid completion
is the retained-bond FK weight on the induced quotient graph. -/
theorem weight_completeHalo (i : G.Embedding H) (p : F → ℝ) (outside : Finset F)
    (ω : Finset {f // f ∈ Set.range i.edge}) :
    let inside := (· ∈ Set.range i.edge)
    weight H (i.exteriorParameter p outside) (completeHalo inside outside ω) =
      weight (inducedHaloGraph H inside outside) (p ∘ Subtype.val) ω := by
  let inside := (· ∈ Set.range i.edge)
  let Ω := completeHalo inside outside ω
  let q := i.exteriorParameter p outside
  change weight H q Ω = weight (inducedHaloGraph H inside outside) (p ∘ Subtype.val) ω
  unfold weight
  rw [clusters_completeHalo, ← Fintype.prod_subtype_mul_prod_subtype inside]
  have hleft (f : {f // inside f}) : bondFactor q Ω f.val = bondFactor (p ∘ Subtype.val) ω f := by
    have hf : f.val ∈ Ω ↔ f ∈ ω := by rw [← mem_restrictTo inside, restrictTo_completeHalo]
    have hmem : f.val ∈ Set.range i.edge := f.property
    simp only [q, Graph.Embedding.exteriorParameter, bondFactor, hmem, ite_true, hf, Function.comp_apply]
  have hright (f : {f // ¬inside f}) : bondFactor q Ω f.val = 1 := by
    have hf : f.val ∈ Ω ↔ f.val ∈ outside := by simp [Ω, mem_completeHalo, f.property]
    have hmem : f.val ∉ Set.range i.edge := f.property
    by_cases h : f.val ∈ outside <;>
      simp [q, Graph.Embedding.exteriorParameter, bondFactor, hmem, hf, h]
  simp only [hleft, hright, Finset.prod_const_one, mul_one]
  apply congrArg ((2 : ℝ) ^ clusters (inducedHaloGraph H inside outside) ω * ·)
  apply Finset.prod_congr _ (fun _ _ => rfl)
  ext f
  simp only [Finset.mem_univ]

private theorem completeHalo_of_agreesOutside (i : G.Embedding H) (outside ω : Finset F)
    (hω : i.agreesOutside outside ω) :
    let inside := (· ∈ Set.range i.edge)
    completeHalo inside outside (restrictTo inside ω) = ω := by
  dsimp only
  ext f
  by_cases hf : f ∈ Set.range i.edge
  · simp [mem_completeHalo, hf]
  · simpa [mem_completeHalo, hf] using (hω f hf).symm

private theorem weight_pinned_zero (i : G.Embedding H) (p : F → ℝ) (outside ω : Finset F)
    (hω : ¬ i.agreesOutside outside ω) : weight H (i.exteriorParameter p outside) ω = 0 := by
  obtain ⟨f, hf, hd⟩ : ∃ f ∉ Set.range i.edge, ¬ (f ∈ ω ↔ f ∈ outside) := by
    by_contra! h
    exact hω (fun f hf => h f hf)
  have hz : bondFactor (i.exteriorParameter p outside) ω f = 0 := by
    by_cases h₁ : f ∈ ω <;> by_cases h₂ : f ∈ outside <;>
      simp [bondFactor, Graph.Embedding.exteriorParameter, hf, h₁, h₂] at hd ⊢
  rw [weight, Finset.prod_eq_zero (Finset.mem_univ f) hz, mul_zero]

private theorem sum_supported_completions (i : G.Embedding H) (outside : Finset F)
    (A : Finset F → ℝ) (hA : ∀ ω, ¬ i.agreesOutside outside ω → A ω = 0) :
    let inside := (· ∈ Set.range i.edge)
    (∑ ω, A ω) = ∑ ω : Finset {f // inside f}, A (completeHalo inside outside ω) := by
  let inside := (· ∈ Set.range i.edge)
  let e : Finset {f // inside f} ↪ Finset F := ⟨completeHalo inside outside, fun a b hab => by
    simpa only [restrictTo_completeHalo] using congrArg (restrictTo inside) hab⟩
  calc
    _ = ∑ ω ∈ Finset.univ.map e, A ω := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro ω _ hω
      apply hA
      intro hagree
      exact hω (Finset.mem_map.mpr ⟨restrictTo inside ω, Finset.mem_univ _, completeHalo_of_agreesOutside i outside ω hagree⟩)
    _ = _ := Finset.sum_map _ _ _

/-- Restricting the pinned FK field to the halo is exactly ordinary FK
with the boundary identifications induced by open exterior paths. -/
theorem graphEvent_pinned_eq_on_induced_halo (i : G.Embedding H) (p : F → ℝ) (outside : Finset F)
    (A : Finset {f // f ∈ Set.range i.edge} → Prop) :
    let inside := (· ∈ Set.range i.edge)
    graphEvent H (i.exteriorParameter p outside) (fun ω => A (restrictTo inside ω)) =
      graphEvent (inducedHaloGraph H inside outside) (p ∘ Subtype.val) A := by
  let inside := (· ∈ Set.range i.edge)
  let J := inducedHaloGraph H inside outside
  let q := i.exteriorParameter p outside
  let p' : {f // inside f} → ℝ := p ∘ Subtype.val
  have hZ : partition H q = partition J p' := by
    unfold partition
    rw [sum_supported_completions i outside _ (weight_pinned_zero i p outside)]
    exact Finset.sum_congr rfl (fun ω _ => weight_completeHalo i p outside ω)
  have hpoint (ω : Finset {f // inside f}) : graphLaw H q (completeHalo inside outside ω) = graphLaw J p' ω := by
    unfold graphLaw
    rw [hZ, weight_completeHalo i p outside]
  dsimp only
  unfold graphEvent
  rw [sum_supported_completions i outside]
  · simp only [restrictTo_completeHalo]
    apply Finset.sum_congr (by ext f; simp only [Finset.mem_univ])
    intro ω _
    by_cases hw : A ω
    · simpa only [hw, ite_true] using hpoint ω
    · simp [hw]
  · intro ω hω
    simp only [graphLaw, weight_pinned_zero i p outside ω hω, zero_div, ite_self]

end
end PaperA.FK
-/
-- P1 END PaperA.FKHaloQuotient

-- P1 SOURCE PaperA.IsingStaticExplorationInvariant block
/-
module

public import PaperA.IsingStaticExplorationCore

/-! The finite scan maintains a one-to-one set of stored lifts, a distance
bound from the root, and the exact positive trace needed to extract the
collision path. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical
open PaperA.FK

variable {V B X E : Type*} [DecidableEq B]

theorem mem_scan_keys {s : CollisionScan B E X} {k : B} :
    k ∈ s.keys ↔ ∃ t ∈ s.history, t.1.key = k := by
  simp [CollisionScan.keys,eq_comm]

theorem mem_scan_positiveBonds {s : CollisionScan B E X} {e : E} :
    e ∈ s.positiveBonds ↔ ∃ t ∈ s.history, 0 < t.2 ∧ t.1.bond = e := by
  simp [CollisionScan.positiveBonds, and_assoc, eq_comm]

inductive CollisionCommitCase (G : CollisionGeometry V B X E) (s : CollisionScan B E X)
    (test : CollisionProbe B E X) (k : ℕ) (after : CollisionScan B E X) : Prop
  | zero (hz : k = 0) (hseen : after.seen = s.seen) (hnone : after.collision = none)
  | consistent (hp : 0 < k) (hm : test.head ∈ s.seen)
      (hseen : after.seen = s.seen) (hnone : after.collision = none)
  | collision (hp : 0 < k) (old : X) (hm : old ∈ s.seen) (hne : old ≠ test.head)
      (heq : G.vertex old = G.vertex test.head)
      (hseen : after.seen = s.seen) (hclash : after.collision = some (old,test.head))
  | discover (hp : 0 < k) (hnew : ∀ z ∈ s.seen, G.vertex z ≠ G.vertex test.head)
      (hseen : after.seen = insert test.head s.seen) (hnone : after.collision = none)

theorem CollisionScan.commit_cases (G : CollisionGeometry V B X E) (s : CollisionScan B E X)
    (test : CollisionProbe B E X) (k : ℕ) (hnone : s.collision = none) :
    CollisionCommitCase G s test k (s.commit G test k) := by
  by_cases hk : k = 0
  · exact .zero hk (by simp [CollisionScan.commit,hk]) (by simp [CollisionScan.commit,hk,hnone])
  have hp : 0 < k := Nat.pos_of_ne_zero hk
  by_cases h : (s.seen.filter fun x => G.vertex x = G.vertex test.head).Nonempty
  · let x := Classical.choose (Finset.nonempty_def.mp h)
    have hx : x ∈ s.seen ∧ G.vertex x = G.vertex test.head :=
      Finset.mem_filter.mp (Classical.choose_spec (Finset.nonempty_def.mp h))
    have hcommit : s.commit G test k =
        if x = test.head then ⟨s.seen,s.history ++ [(test,k)],s.collision⟩
        else ⟨s.seen,s.history ++ [(test,k)],some (x,test.head)⟩ := by
      simp only [CollisionScan.commit, ite_eq_right hk, dite_eq_left h]
      rfl
    by_cases he : x = test.head
    · exact .consistent hp (he ▸ hx.1) (by simp [hcommit,he]) (by simp [hcommit,he,hnone])
    · exact .collision hp x hx.1 he hx.2 (by simp [hcommit,he]) (by simp [hcommit,he])
  · have hf : ∀ z ∈ s.seen, G.vertex z ≠ G.vertex test.head :=
      fun z hz he => h ⟨z,Finset.mem_filter.mpr ⟨hz,he⟩⟩
    exact .discover hp hf (by simp [CollisionScan.commit,hk,h])
      (by simp [CollisionScan.commit,hk,h,hnone])

private theorem scan_reach_symm (G : Graph X E) (A : Finset E) {u v : X} (h : Reach G A u v) :
    Reach G A v u := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact (Relation.ReflTransGen.single (step_symm G A step)).trans ih

structure CollisionScan.Invariant (G : CollisionGeometry V B X E) (root : X) (level : X → ℕ)
    (total : B → E → ℕ) (s : CollisionScan B E X) : Prop where
  rootMem : root ∈ s.seen
  vertexInj : Set.InjOn G.vertex (↑s.seen : Set X)
  localLevel : ∀ x ∈ s.seen, level x < s.seen.card
  reach : ∀ x ∈ s.seen, Reach G.lattice s.positiveBonds root x
  distinct : (s.history.map fun t => t.1.key).Nodup
  recorded : ∀ t ∈ s.history, G.bond t.1.bond = t.1.key ∧ t.2 = total t.1.key t.1.bond ∧
    OrientedEnds G.lattice t.1.bond t.1.tail t.1.head ∧
    OrientedEnds G.physical t.1.key (G.vertex t.1.tail) (G.vertex t.1.head)
  aligned : s.collision = none → ∀ t ∈ s.history, 0 < t.2 → t.1.tail ∈ s.seen ∧ t.1.head ∈ s.seen
  witness : ∀ u v, s.collision = some (u,v) → u ≠ v ∧ G.vertex u = G.vertex v ∧
    Reach G.lattice s.positiveBonds u v

theorem CollisionScan.invariant_initial (G : CollisionGeometry V B X E) (root : X)
    (level : X → ℕ) (total : B → E → ℕ) (hroot : level root = 0) :
    CollisionScan.Invariant G root level total (.initial root) := by
  refine ⟨by simp [CollisionScan.initial],?_,?_,?_,by simp [CollisionScan.initial],?_,?_,?_⟩
  · intro x hx y hy _
    have hx' : x = root := Finset.mem_singleton.mp hx
    have hy' : y = root := Finset.mem_singleton.mp hy
    exact hx'.trans hy'.symm
  · intro x hx
    have hx' : x = root := Finset.mem_singleton.mp hx
    simp [CollisionScan.initial,hx',hroot]
  · intro x hx
    have hx' : x = root := Finset.mem_singleton.mp hx
    subst x
    exact .refl
  · simp [CollisionScan.initial]
  · simp [CollisionScan.initial]
  · simp [CollisionScan.initial]

theorem CollisionScan.invariant_commit (G : CollisionGeometry V B X E) (root : X)
    (level : X → ℕ) (total : B → E → ℕ) (s : CollisionScan B E X) (p : CollisionProbe B E X)
    (hInv : s.Invariant G root level total) (hValid : p.valid G s)
    (hSlope : level p.head ≤ level p.tail + 1) :
    (s.commit G p (total p.key p.bond)).Invariant G root level total := by
  rcases hValid with ⟨hNone,hFresh,hTail,hKey,hLattice,hPhysical⟩
  let k := total p.key p.bond
  let t := s.commit G p k
  have hh : t.history = s.history ++ [(p,k)] := s.commit_history G p k
  have hs : s.seen ⊆ t.seen := by
    rcases s.commit_cases G p k hNone with
      ⟨hz,hseen,hnone'⟩ | ⟨hpos',hm,hseen,hnone'⟩ |
      ⟨hpos',old,hm,hne,heq,hseen,hclash⟩ | ⟨hpos',hnew,hseen,hnone'⟩
    · rw [hseen]
    · rw [hseen]
    · rw [hseen]
    · rw [hseen]; exact Finset.subset_insert _ _
  have hb : s.positiveBonds ⊆ t.positiveBonds := by
    intro e he
    obtain ⟨obs,hm,hpos,heq⟩ := mem_scan_positiveBonds.mp he
    exact mem_scan_positiveBonds.mpr ⟨obs,hh.symm ▸ List.mem_append_left _ hm,hpos,heq⟩
  have hg (x : X) (hx : x ∈ s.seen) : Reach G.lattice t.positiveBonds root x :=
    reach_mono _ hb (hInv.reach x hx)
  have he (hk : 0 < k) : Step G.lattice t.positiveBonds p.tail p.head :=
    ⟨p.bond,mem_scan_positiveBonds.mpr ⟨(p,k),hh.symm ▸ by simp,hk,rfl⟩,hLattice⟩
  refine ⟨hs hInv.rootMem,?_,?_,?_,?_,?_,?_,?_⟩
  · rcases s.commit_cases G p k hNone with
      ⟨hz,hseen,hnone'⟩ | ⟨hpos',hm,hseen,hnone'⟩ |
      ⟨hpos',old,hm,hne,heq,hseen,hclash⟩ | ⟨hpos',hnew,hseen,hnone'⟩
    · rw [hseen]; exact hInv.vertexInj
    · rw [hseen]; exact hInv.vertexInj
    · rw [hseen]; exact hInv.vertexInj
    · rw [hseen]
      intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with rfl | hx <;>
        rcases Finset.mem_insert.mp hy with rfl | hy
      · rfl
      · exact (hnew _ hy hxy.symm).elim
      · exact (hnew _ hx hxy).elim
      · exact hInv.vertexInj hx hy hxy
  · rcases s.commit_cases G p k hNone with
      ⟨hz,hseen,hnone'⟩ | ⟨hpos',hm,hseen,hnone'⟩ |
      ⟨hpos',old,hm,hne,heq,hseen,hclash⟩ | ⟨hpos',hnew,hseen,hnone'⟩
    · rw [hseen]; exact hInv.localLevel
    · rw [hseen]; exact hInv.localLevel
    · rw [hseen]; exact hInv.localLevel
    · have hp : p.head ∉ s.seen := fun hm => hnew _ hm rfl
      rw [hseen]
      intro x hx
      rw [Finset.card_insert_of_notMem hp]
      rcases Finset.mem_insert.mp hx with rfl | hx
      · have ht := hInv.localLevel p.tail hTail
        omega
      · exact (hInv.localLevel x hx).trans (Nat.lt_succ_self _)
  · intro x hx
    rcases s.commit_cases G p k hNone with
      ⟨hz,hseen,hnone'⟩ | ⟨hpos',hm,hseen,hnone'⟩ |
      ⟨hpos',old,hm,hne,heq,hseen,hclash⟩ | ⟨hpos',hnew,hseen,hnone'⟩
    · exact hg x (hseen ▸ hx)
    · exact hg x (hseen ▸ hx)
    · exact hg x (hseen ▸ hx)
    · rw [hseen] at hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact (hg p.tail hTail).tail (he hpos')
      · exact hg x hx
  · have hf : p.key ∉ s.history.map (fun x => x.1.key) := by
      simpa [CollisionScan.keys] using hFresh
    rw [hh,List.map_append]
    simpa only [List.concat_eq_append, List.map_cons, List.map_nil] using (List.nodup_concat _ _).mpr ⟨hf,hInv.distinct⟩
  · intro x hx
    rw [hh] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hInv.recorded x hx
    · have hxp : x = (p,k) := List.mem_singleton.mp hx
      subst x
      exact ⟨hKey,rfl,hLattice,hPhysical⟩
  · intro hnone x hx hpos
    rw [hh] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ⟨hs (hInv.aligned hNone x hx hpos).1, hs (hInv.aligned hNone x hx hpos).2⟩
    have hxp : x = (p,k) := List.mem_singleton.mp hx
    subst x
    refine ⟨hs hTail,?_⟩
    rcases s.commit_cases G p k hNone with
      ⟨hz,hseen,hnone'⟩ | ⟨hpos',hm,hseen,hnone'⟩ |
      ⟨hpos',old,hm,hne,heq,hseen,hclash⟩ | ⟨hpos',hnew,hseen,hnone'⟩
    · exact (Nat.ne_of_gt hpos hz).elim
    · exact hs hm
    · rw [hclash] at hnone
      contradiction
    · rw [hseen]
      exact Finset.mem_insert_self _ _
  · intro u v huv
    rcases s.commit_cases G p k hNone with
      ⟨hz,hseen,hnone'⟩ | ⟨hpos',hm,hseen,hnone'⟩ |
      ⟨hpos',old,hm,hne,heq,hseen,hclash⟩ | ⟨hpos',hnew,hseen,hnone'⟩
    · rw [hnone'] at huv
      contradiction
    · rw [hnone'] at huv
      contradiction
    · rw [hclash] at huv
      cases huv
      exact ⟨hne,heq,(scan_reach_symm _ _ (hg _ hm)).trans
        ((hg _ hTail).tail (he hpos'))⟩
    · rw [hnone'] at huv
      contradiction

theorem runCollisionScan_invariant [LinearOrder B] [Fintype B] (G : CollisionGeometry V B X E)
    (root : X) (level : X → ℕ) (total : B → E → ℕ)
    (s : CollisionScan B E X) (fuel : ℕ) (hInv : s.Invariant G root level total)
    (hSlope : ∀ e u v, OrientedEnds G.lattice e u v → level v ≤ level u + 1) :
    (runCollisionScan G total fuel s).Invariant G root level total := by
  induction fuel generalizing s with
  | zero => exact hInv
  | succ fuel ih =>
    cases h : nextCollisionProbe G s with
    | none => simpa [runCollisionScan,h] using hInv
    | some p =>
      simp only [runCollisionScan,h]
      have hp := nextCollisionProbe_valid G s h
      exact ih _ (s.invariant_commit G root level total p hInv hp (hSlope _ _ _ hp.2.2.2.2.1))

theorem CollisionScan.lifted_bonds_inj (G : CollisionGeometry V B X E)
    {root : X} {level : X → ℕ} {total : B → E → ℕ} {s : CollisionScan B E X}
    (hInv : s.Invariant G root level total) :
    Set.InjOn G.bond (↑s.positiveBonds : Set E) := by
  intro e he f hf hef
  obtain ⟨t,ht,_,rfl⟩ := mem_scan_positiveBonds.mp he
  obtain ⟨u,hu,_,rfl⟩ := mem_scan_positiveBonds.mp hf
  have hk : t.1.key = u.1.key := (hInv.recorded t ht).1.symm.trans (hef.trans (hInv.recorded u hu).1)
  have htu := List.inj_on_of_nodup_map hInv.distinct ht hu hk
  rw [htu]

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticExplorationInvariant

-- P1 SOURCE PaperA.IsingStaticFixedHistorySwitch block
/-
module

public import PaperA.IsingStaticHistoryMatching
public import PaperA.IsingStaticCollisionBoundary

/-! Exact switching in a fixed tested-history fibre, using the original
two current measures. Untested coordinates are retained independently. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical ENNReal NNReal
open PaperA.FK PaperA.Relay.Current

variable {V W E B : Type*} [Fintype V] [Fintype W] [Fintype E] [Fintype B]

def historyTotalsHold (f : E → B) (records : List (E × ℕ)) (m : E → ℕ) (n : B → ℕ) : Prop :=
  ∀ t ∈ records, m t.1 + n (f t.1) = t.2

def currentHistoryMass (G : Graph V E) (J : Graph W B) (k : ℝ≥0)
    (a : Bits V) (b : Bits W) (f : E → B) (records : List (E × ℕ)) : ℝ≥0∞ :=
  ∑' p : CurrentOn G Finset.univ a × CurrentOn J Finset.univ b,
    if historyTotalsHold f records p.1.val p.2.val then
      currentWeight (fun _ => k) p.1.val * currentWeight (fun _ => k) p.2.val else 0

private def indexedHistoryObservation (B : Type*) (records : List (E × ℕ)) (q : E ⊕ B → ℕ) : Prop :=
  ∀ t ∈ records, q (matchingLeft t.1) = t.2

private theorem currentHistoryMass_eq_indexed (G : Graph V E) (J : Graph W B)
    (k : ℝ≥0) (a : Bits V) (b : Bits W) (u : V) (v : W)
    (f : E → B) (records : List (E × ℕ)) (A : Finset E)
    (hInj : Set.InjOn f (↑A : Set E)) (hRec : ∀ t ∈ records, t.1 ∈ A) :
    let l := matchingLeft (E := E) (B := B)
    let r := matchingRight A f
    currentHistoryMass G J k a b f records =
      ∑' p : TwoGraphCurrent (extendCurrentGraph G l u) (extendCurrentGraph J r v)
        (currentEdgeRange l) (currentEdgeRange r) a b,
        if indexedHistoryObservation B records (twoGraphTotal p) then
          currentWeight (fun _ => k) p.1.val * currentWeight (fun _ => k) p.2.val else 0 := by
  let l := matchingLeft (E := E) (B := B)
  let r := matchingRight A f
  let e := (extendCurrentEquiv G l u a).prodCongr (extendCurrentEquiv J r v b)
  let F (p : TwoGraphCurrent (extendCurrentGraph G l u) (extendCurrentGraph J r v)
      (currentEdgeRange l) (currentEdgeRange r) a b) :=
    if indexedHistoryObservation B records (twoGraphTotal p) then
      currentWeight (fun _ => k) p.1.val * currentWeight (fun _ => k) p.2.val else 0
  change _ = ∑' p, F p
  rw [currentHistoryMass, ← e.tsum_eq F]
  apply tsum_congr
  intro p
  have hdL : (e p).1.val = extendCurrentEdge l (fun _ => 0) p.1.val := rfl
  have hdR : (e p).2.val = extendCurrentEdge r (fun _ => 0) p.2.val := rfl
  have htotal (t : E × ℕ) (ht : t ∈ records) :
      twoGraphTotal (e p) (matchingLeft t.1) = p.1.val t.1 + p.2.val (f t.1) := by
    have hr : r (f t.1) = l t.1 := matchingRight_on A f hInj (hRec t ht)
    have left := extendCurrentEdge_image l (fun _ => 0) p.1.val t.1
    have right : extendCurrentEdge r (fun _ => 0) p.2.val (l t.1) = p.2.val (f t.1) := by
      rw [← hr, extendCurrentEdge_image]
    rw [twoGraphTotal,hdL,hdR]
    exact congrArg₂ Nat.add left right
  have hobs : indexedHistoryObservation B records (twoGraphTotal (e p)) ↔
      historyTotalsHold f records p.1.val p.2.val := by
    unfold indexedHistoryObservation historyTotalsHold
    exact forall_congr' (fun t => ⟨fun h ht => (htotal t ht).symm.trans (h ht),
      fun h ht => (htotal t ht).trans (h ht)⟩)
  simp only [F,hobs,hdL,hdR,currentWeight_extend]

theorem currentHistoryMass_switch [DecidableEq W] (G : Graph V E) (J : Graph W B)
    (k : ℝ≥0) (a : Bits V) (b : Bits W) (u v : V)
    (pv : V → W) (f : E → B) (records : List (E × ℕ)) (A P : Finset E) (S : Finset V)
    (hInj : Set.InjOn f (↑A : Set E)) (hRec : ∀ t ∈ records, t.1 ∈ A)
    (hPath : SimplePath G u v P S)
    (hPos : ∀ e ∈ P, ∃ n, (e,n) ∈ records ∧ 0 < n)
    (hEnds : ∀ e ∈ P,
      ({J.src (f e), J.dst (f e)} : Finset W) = {pv (G.src e), pv (G.dst e)})
    (hClose : pv u = pv v) :
    currentHistoryMass G J k a b f records = currentHistoryMass G J k (a + twoSource u v) b f records := by
  letI : DecidableEq (E ⊕ B) := Classical.decEq _
  rw [currentHistoryMass_eq_indexed G J k a b u (pv u) f records A hInj hRec,
    currentHistoryMass_eq_indexed G J k (a + twoSource u v) b u (pv u) f records A hInj hRec]
  apply matched_observed_mass_switch
  intro q hq
  let l := matchingLeft (E := E) (B := B)
  let r := matchingRight A f
  let P' := P.image l
  have hi : Set.InjOn l (↑P : Set E) := l.injective.injOn
  have hA (e : E) (he : e ∈ P) : e ∈ A := by
    obtain ⟨n,hn,_⟩ := hPos e he
    exact hRec (e,n) hn
  have hp (z : E ⊕ B) (hz : z ∈ P') : 0 < q z := by
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨n,hn,hnpos⟩ := hPos e he
    have hh := hq (e,n) hn
    change q (l e) = n at hh
    rwa [hh]
  refine ⟨firstCopies q P' hp, ?_, ?_, ?_⟩
  · intro i hi
    have hm := ((mem_firstCopies q P' hp i).mp hi).1
    obtain ⟨e,he,heq⟩ := Finset.mem_image.mp hm
    have hr := matchingRight_on A f hInj (hA e he)
    exact Finset.mem_inter.mpr ⟨(mem_currentEdgeRange l _).mpr ⟨e,heq⟩,
      (mem_currentEdgeRange r _).mpr ⟨f e,hr.trans heq⟩⟩
  · rw [firstCopies_boundary]
    exact projected_simple_path_boundary G (extendCurrentGraph G l u) id l hPath hi
      (fun e _ => by simp)
  · rw [firstCopies_boundary]
    have hb := projected_simple_path_boundary G (extendCurrentGraph J r (pv u)) pv l
      hPath hi (fun e he => by
        have hr : r (f e) = l e := matchingRight_on A f hInj (hA e he)
        rw [← hr,extendCurrentGraph_src,extendCurrentGraph_dst]
        exact hEnds e he)
    rw [hb,hClose]
    simp [twoSource, ZModModule.add_self]

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticFixedHistorySwitch

-- P1 SOURCE PaperA.IsingStaticHistoryMass block
/-
module

public import PaperA.IsingStaticCollisionUnion

/-! Sum the switched masses over deterministic terminal histories for one
ordered pair. The two source ensembles use the same history type. No
counting factor for the number of histories is needed. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical ENNReal NNReal
open PaperA.FK PaperA.Ising.FreeLatticeBox PaperA.Ising.Xi PaperA.Relay.Current

private theorem classified_mass {A H : Type*} (weight : A → ℝ≥0∞)
    (classify : A → H) (terminal : H → Prop) :
    (∑' a, if terminal (classify a) then weight a else 0) =
      ∑' h, ∑' a, if classify a = h ∧ terminal h then weight a else 0 := by
  let f (h : H) (a : A) := if classify a = h ∧ terminal h then weight a else 0
  change _ = ∑' h, ∑' a, f h a
  rw [tsum_comm (f := f)]
  apply tsum_congr
  intro a
  rw [tsum_eq_add_tsum_ite (classify a)]
  have hzero : (∑' h, if h = classify a then (0 : ℝ≥0∞) else f h a) = 0 := by
    apply tsum_eq_zero_iff.mpr
    intro h
    by_cases he : h = classify a
    · simp [he]
    · simp [he, Ne.symm he, f]
  simp [hzero,f]

theorem history_event_mass_le_of_fibre_mass_le {A A' H : Type*}
    (weight : A → ℝ≥0∞) (weight' : A' → ℝ≥0∞)
    (classify : A → H) (classify' : A' → H) (terminal : H → Prop)
    (hFibre : ∀ h, terminal h →
      (∑' a, if classify a = h then weight a else 0) ≤
        ∑' a', if classify' a' = h then weight' a' else 0) :
    (∑' a, if terminal (classify a) then weight a else 0) ≤ ∑' a', weight' a' := by
  apply le_trans _ (tsum_le_tsum (fun a' =>
    show (if terminal (classify' a') then weight' a' else 0) ≤ weight' a' by split <;> simp))
  rw [classified_mass weight classify terminal, classified_mass weight' classify' terminal]
  apply tsum_le_tsum
  intro h
  by_cases hh : terminal h
  · simpa only [hh,and_true] using hFibre h hh
  · simp [hh]

set_option maxHeartbeats 800000 in
theorem collision_pair_mass_le_of_history_fibres {L : ℕ} [NeZero L] {w : ℝ}
    (hw : 0 < w) (u v : BoxVertex (L^4)) {H : Type*}
    (classify : CollisionFreeCurrent L × CollisionTorusCurrent L → H)
    (classify' : CurrentOn (boxGraph (L^4)) Finset.univ (twoSource u v) × CollisionTorusCurrent L → H)
    (terminal : H → Prop)
    (hFibre : ∀ h, terminal h →
      (∑' p, if classify p = h then collisionPairWeight w p else 0) ≤
        ∑' p, if classify' p = h then
          currentWeight (fun _ => isingCoupling w) p.1.val *
            currentWeight (fun _ => isingCoupling w) p.2.val else 0) :
    (∑' p, if terminal (classify p) then collisionPairWeight w p else 0) ≤
      ENNReal.ofReal (cubeCorrelation (Real.exp (-w)) (L^4) u v) *
        (collisionFreePartition L w * collisionTorusPartition L w) := by
  let shiftedWeight (p : CurrentOn (boxGraph (L^4)) Finset.univ (twoSource u v) ×
      CollisionTorusCurrent L) : ℝ≥0∞ :=
    currentWeight (fun _ => isingCoupling w) p.1.val *
      currentWeight (fun _ => isingCoupling w) p.2.val
  have hMass := history_event_mass_le_of_fibre_mass_le (collisionPairWeight w)
    shiftedWeight classify classify' terminal hFibre
  refine hMass.trans_eq ?_
  unfold shiftedWeight
  rw [tsum_prod']
  simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  change currentPartition (boxGraph (L^4)) Finset.univ (fun _ => isingCoupling w) (twoSource u v) *
    collisionTorusPartition L w = _
  rw [currentPartition_two_source_factorization, mul_assoc]
  have hx : maskedTanh (Finset.univ : Finset (BoxBond (L^4))) (fun _ => isingCoupling w) =
      fun _ => Real.exp (-w) := by
    funext e
    simp [maskedTanh, isingCoupling_activity hw]
  rw [hx]
  rfl

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticHistoryMass

-- P1 SOURCE PaperA.IsingStaticProtectionRadii block
/-
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

/-! The integer cutoff and cavity cost used in Appendix T. The scale is
sublinear, and its squared logarithm suppresses the fourth-power factor
in the cavity estimate. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open Filter
open scoped Topology

def protectionRadius (L : ℕ) : ℕ := ⌈Real.log (64*(L : ℝ)) ^ 2⌉₊

def protectionCavityCost (C c : ℝ) (L : ℕ) : ℝ :=
  C * (L : ℝ)^4 * Real.exp (-(c * ((protectionRadius L / 4 : ℕ) : ℝ)))

private theorem natScale_tendsto : Tendsto (fun L : ℕ => 64*(L : ℝ)) atTop atTop := by
  apply tendsto_atTop_mono (f := fun L : ℕ => (L : ℝ)) ?_ tendsto_natCast_atTop_atTop
  intro L
  have hn : 0 ≤ (L : ℝ) := by positivity
  linarith

theorem protectionRadius_sublinear :
    Tendsto (fun L : ℕ => (protectionRadius L : ℝ) / (L : ℝ)) atTop (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => Real.log x ^ 2 / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 (by norm_num)
  have ht' : Tendsto (fun L : ℕ => Real.log (64*(L : ℝ)) ^ 2 / (L : ℝ)) atTop (𝓝 0) := by
    apply (show Tendsto (fun L : ℕ => (64 : ℝ) * (Real.log (64*(L : ℝ)) ^ 2 / (64*(L : ℝ))))
      atTop (𝓝 0) by simpa only [mul_zero, Function.comp_apply] using (ht.comp natScale_tendsto).const_mul 64).congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with L hL
    have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
    field_simp
  have hinv : Tendsto (fun L : ℕ => (1 : ℝ) / (L : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using ht'.add hinv) (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with L hL
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  rw [← add_div]
  exact div_le_div_of_nonneg_right (Nat.ceil_lt_add_one (sq_nonneg _)).le hL'.le

theorem protectionRadius_eventually :
    ∀ᶠ (L : ℕ) in atTop, 8 ≤ protectionRadius L ∧ 4 * protectionRadius L < L := by
  have hlog := Real.tendsto_log_atTop.comp natScale_tendsto
  filter_upwards [eventually_gt_atTop (0 : ℕ), hlog.eventually_ge_atTop (3 : ℝ),
    (tendsto_order.mp protectionRadius_sublinear).2 (1/4) (by norm_num)] with L hL hLog hUpper
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  have hc : Real.log (64*(L : ℝ)) ^ 2 ≤ (protectionRadius L : ℝ) := Nat.le_ceil _
  change (3 : ℝ) ≤ Real.log (64*(L : ℝ)) at hLog
  have hs := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hLog 2
  have hlo : (8 : ℝ) ≤ protectionRadius L := by nlinarith only [hs,hc]
  have hu : (4 : ℝ) * (protectionRadius L : ℝ) < (L : ℝ) := by
    linarith [(div_lt_iff₀ hL').mp hUpper]
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast hu⟩

theorem protectionCavityCost_tendsto {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c) :
    Tendsto (protectionCavityCost C c) atTop (𝓝 0) := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hUpper : ∀ᶠ (L : ℕ) in atTop, protectionCavityCost C c L ≤ C / (L : ℝ) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ),hlog.eventually_ge_atTop (24/c),
      hlog.eventually_ge_atTop c] with L hL hz0 hzc
    let x := (L : ℝ)
    let z := Real.log x
    let r := protectionRadius L
    have hx : 0 < x := by unfold x; exact_mod_cast hL
    change 24/c ≤ z at hz0
    change c ≤ z at hzc
    have hz : 0 ≤ z := hc.le.trans hzc
    have hzle : z ≤ Real.log (64*x) := Real.log_le_log hx (by linarith)
    have hRadius : z^2 ≤ (r : ℝ) := (pow_le_pow_left₀ hz hzle 2).trans (Nat.le_ceil _)
    have hNat : r < 4*(r/4)+4 := by omega
    have hNat' : (r : ℝ) < 4*((r/4 : ℕ) : ℝ)+4 := by exact_mod_cast hNat
    have hs : z^2 / 4 - 1 ≤ ((r/4 : ℕ) : ℝ) := by linarith
    have hcz : 24 ≤ c*z := by simpa only [mul_comm] using (div_le_iff₀ hc).mp hz0
    have hmul := mul_le_mul_of_nonneg_right hcz hz
    have hcs := mul_le_mul_of_nonneg_left hs hc.le
    have hExpArg : 5*z ≤ c*((r/4 : ℕ) : ℝ) := by nlinarith only [hcs,hmul,hzc]
    have hExp : Real.exp (-(c*((r/4 : ℕ) : ℝ))) ≤ Real.exp (-(5*z)) :=
      Real.exp_le_exp.mpr (neg_le_neg hExpArg)
    unfold protectionCavityCost
    change C*x^4*Real.exp (-(c*((r/4 : ℕ) : ℝ))) ≤ C/x
    apply (mul_le_mul_of_nonneg_left hExp (by positivity : 0 ≤ C*x^4)).trans_eq
    have he : Real.exp (5*z) = x^5 := by
      rw [show 5*z = (5 : ℕ) * z from rfl,Real.exp_nat_mul,show z = Real.log x from rfl,Real.exp_log hx]
    rw [Real.exp_neg,he]
    field_simp
  have hInv : Tendsto (fun L : ℕ => C / (L : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hInv
    (Eventually.of_forall fun L => by unfold protectionCavityCost; positivity) hUpper

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticProtectionRadii

-- P1 SOURCE PaperA.IsingStaticRateLimits block
/-
module

public import PaperA.IsingStaticWinding
public import PaperA.GibbsRegionalLifetime
public import Mathlib.Analysis.Subadditive

/-! Analytic steps of the all-integer static winding rate. The graphical
box, winding, and collision comparisons appear as explicit hypotheses. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open Filter
open scoped Topology

def axialCost (g : ℕ → ℝ) (n : ℕ) : ℝ := -Real.log (g n)

def axialMass (g : ℕ → ℝ) : ℝ := sInf ((fun n : ℕ => axialCost g n / n) '' Set.Ici 1)

def finiteBoxCosts (t : ℕ → ℕ → ℝ) : Set ℝ :=
  {a | ∃ n m : ℕ, 0 < n ∧ 0 < m ∧ a = -Real.log (t n m) / n}

/-- The monotone free-box limit and the axial association inequality. -/
structure FreeAxialData where
  g : ℕ → ℝ
  t : ℕ → ℕ → ℝ
  g_pos : ∀ n, 0 < g n
  g_le_one : ∀ n, g n ≤ 1
  association : ∀ n m, g n * g m ≤ g (n + m)
  t_pos : ∀ n m, 0 < n → 0 < m → 0 < t n m
  t_le_g : ∀ n m, 0 < n → 0 < m → t n m ≤ g n
  t_limit : ∀ n, 0 < n → Tendsto (t n) atTop (𝓝 (g n))

private theorem axialCost_nonneg (D : FreeAxialData) (n : ℕ) : 0 ≤ axialCost D.g n :=
  neg_nonneg.mpr (Real.log_nonpos (D.g_pos n).le (D.g_le_one n))

private theorem axialCost_subadditive (D : FreeAxialData) : Subadditive (axialCost D.g) := by
  intro n m
  have h := Real.log_le_log (mul_pos (D.g_pos n) (D.g_pos m)) (D.association n m)
  rw [Real.log_mul (D.g_pos n).ne' (D.g_pos m).ne'] at h
  unfold axialCost
  linarith

private theorem axialRate_bddBelow (D : FreeAxialData) :
    BddBelow (Set.range fun n : ℕ => axialCost D.g n / n) :=
  ⟨0, by rintro _ ⟨n, rfl⟩; exact div_nonneg (axialCost_nonneg D n) (by positivity)⟩

theorem axial_cost_per_step_tendsto_mass (D : FreeAxialData) :
    Tendsto (fun n : ℕ => axialCost D.g n / n) atTop (𝓝 (axialMass D.g)) := by
  have h := axialCost_subadditive D
  simpa only [Subadditive.lim, axialMass] using h.tendsto_lim (axialRate_bddBelow D)

theorem axialMass_le_cost (D : FreeAxialData) {n : ℕ} (hn : 0 < n) :
    axialMass D.g ≤ axialCost D.g n / n := by
  have h := axialCost_subadditive D
  simpa only [Subadditive.lim, axialMass] using h.lim_le_div (axialRate_bddBelow D) hn.ne'

private theorem finiteBoxCosts_nonempty (D : FreeAxialData) : (finiteBoxCosts D.t).Nonempty :=
  ⟨_, 1, 1, Nat.one_pos, Nat.one_pos, rfl⟩

private theorem finiteBoxCosts_bddBelow (D : FreeAxialData) : BddBelow (finiteBoxCosts D.t) := by
  refine ⟨0, ?_⟩
  rintro a ⟨n, m, hn, hm, rfl⟩
  exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos (D.t_pos n m hn hm).le
    ((D.t_le_g n m hn hm).trans (D.g_le_one n)))) (by positivity)

theorem axialMass_eq_inf_finite_box_cost (D : FreeAxialData) :
    axialMass D.g = sInf (finiteBoxCosts D.t) := by
  apply le_antisymm
  · apply le_csInf (finiteBoxCosts_nonempty D)
    rintro a ⟨n, m, hn, hm, rfl⟩
    apply (axialMass_le_cost D hn).trans
    exact div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log (D.t_pos n m hn hm)
      (D.t_le_g n m hn hm))) (by positivity)
  · unfold axialMass
    have hne : (((fun n : ℕ => axialCost D.g n / n) '' Set.Ici 1)).Nonempty :=
      ⟨_, 1, Set.mem_Ici.mpr le_rfl, rfl⟩
    apply le_csInf hne
    rintro a ⟨n, hn, rfl⟩
    have hn0 : 0 < n := hn
    have hl := (((Real.continuousAt_log (D.g_pos n).ne').tendsto.comp
      (D.t_limit n hn0)).neg).div_const (n : ℝ)
    apply ge_of_tendsto hl
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    exact csInf_le (finiteBoxCosts_bddBelow D) ⟨n, m, hn0, hm, rfl⟩

theorem axialMass_pos_of_exponential (D : FreeAxialData) {ρ : ℝ} (hρ : 0 < ρ)
    (hexp : ∀ n, D.g n ≤ Real.exp (-(ρ * n))) : 0 < axialMass D.g := by
  apply hρ.trans_le
  unfold axialMass
  have hne : (((fun n : ℕ => axialCost D.g n / n) '' Set.Ici 1)).Nonempty :=
    ⟨_, 1, Set.mem_Ici.mpr le_rfl, rfl⟩
  apply le_csInf hne
  rintro a ⟨n, hn, rfl⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from hn)
  apply (le_div_iff₀ hn').mpr
  have h := Real.log_le_log (D.g_pos n) (hexp n)
  rw [Real.log_exp] at h
  unfold axialCost
  linarith

private theorem const_div_size_tendsto_zero (c : ℝ) :
    Tendsto (fun L : ℕ => c / (L : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

private theorem channel_cost_upper_of_boxes {x t q : ℝ} (hx : 0 < x) (hx1 : x ≤ 1)
    (ht : 0 < t) (ht1 : t ≤ 1) {L n m : ℕ} (hL : 0 < L) (hn : 0 < n)
    (h : x^(2*m + (L-1-2*m)%n) * t^((L-1-2*m)/n) ≤ q) :
    -Real.log q / (L : ℝ) ≤
      -Real.log t / (n : ℝ) + (-Real.log x * (2*m+n : ℕ)) / (L : ℝ) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hRem : ((2*m + (L-1-2*m)%n : ℕ) : ℝ) ≤ (2*m+n : ℕ) := by
    exact_mod_cast Nat.add_le_add_left (Nat.mod_lt (L-1-2*m) hn).le (2*m)
  have hDiv : (((L-1-2*m)/n : ℕ) : ℝ) * n ≤ L := by
    exact_mod_cast (Nat.div_mul_le_self (L-1-2*m) n).trans (by omega : L-1-2*m ≤ L)
  have hCount : (((L-1-2*m)/n : ℕ) : ℝ) ≤ L / (n : ℝ) := (le_div_iff₀ hn').mpr hDiv
  have hLog := Real.log_le_log (mul_pos (pow_pos hx _) (pow_pos ht _)) h
  rw [Real.log_mul (pow_pos hx _).ne' (pow_pos ht _).ne', Real.log_pow, Real.log_pow] at hLog
  have ha := mul_le_mul_of_nonneg_right hRem (neg_nonneg.mpr (Real.log_nonpos hx.le hx1))
  have hb := mul_le_mul_of_nonneg_right hCount (neg_nonneg.mpr (Real.log_nonpos ht.le ht1))
  apply (div_le_iff₀ hL').mpr
  have he : (-Real.log t / (n : ℝ) + (-Real.log x * ((2*m+n : ℕ) : ℝ)) / (L : ℝ)) * L =
      (L / (n : ℝ)) * -Real.log t + ((2*m+n : ℕ) : ℝ) * -Real.log x := by
    field_simp
  rw [he]
  linarith only [hLog, ha, hb]

/-- All-integer rate of the free channel boxes once the stitched-box
connection inequalities are supplied. -/
theorem channel_box_rate (D : FreeAxialData) (q : ℕ → ℝ) {x : ℝ}
    (hx : 0 < x) (hx1 : x ≤ 1)
    (hUpper : ∀ᶠ L in atTop, q L ≤ D.g (L - 1))
    (hBoxes : ∀ n m : ℕ, 0 < n → 0 < m → ∀ᶠ L in atTop,
      x^(2*m + (L-1-2*m)%n) * (D.t n m)^((L-1-2*m)/n) ≤ q L) :
    Tendsto (fun L : ℕ => -Real.log (q L) / (L : ℝ)) atTop (𝓝 (axialMass D.g)) := by
  have hq : ∀ᶠ L in atTop, 0 < q L := (hBoxes 1 1 Nat.one_pos Nat.one_pos).mono fun _ hv =>
    (mul_pos (pow_pos hx _) (pow_pos (D.t_pos 1 1 Nat.one_pos Nat.one_pos) _)).trans_le hv
  apply tendsto_order.mpr
  constructor
  · intro l hl
    let m := axialMass D.g
    have hlower : Tendsto (fun L : ℕ => m - m / (L : ℝ)) atTop (𝓝 m) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub (const_div_size_tendsto_zero m)
    filter_upwards [hlower.eventually (lt_mem_nhds hl), hUpper, hq,
      eventually_ge_atTop (2 : ℕ)] with L hlt hu hq hL
    apply hlt.trans_le
    have hL' : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
    have hprev : 0 < L - 1 := by omega
    have hprev' : (0 : ℝ) < (L-1 : ℕ) := by exact_mod_cast hprev
    have hm := (le_div_iff₀ hprev').mp (axialMass_le_cost D hprev)
    have hlog := neg_le_neg (Real.log_le_log hq hu)
    apply (le_div_iff₀ hL').mpr
    have he : (m - m / (L : ℝ)) * L = m * ((L-1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (show 1 ≤ L by omega)]
      push_cast
      field_simp
    rw [he]
    exact hm.trans hlog
  · intro u hu
    rw [axialMass_eq_inf_finite_box_cost] at hu
    obtain ⟨_, ⟨n, m, hn, hm, rfl⟩, huv⟩ := exists_lt_of_csInf_lt (finiteBoxCosts_nonempty D) hu
    have ht := D.t_pos n m hn hm
    have ht1 := (D.t_le_g n m hn hm).trans (D.g_le_one n)
    have hv : Tendsto (fun L : ℕ => -Real.log (D.t n m) / (n : ℝ) +
        (-Real.log x * (2*m+n : ℕ)) / (L : ℝ)) atTop
        (𝓝 (-Real.log (D.t n m) / (n : ℝ))) := by
      simpa only [add_zero] using tendsto_const_nhds.add
        (const_div_size_tendsto_zero (-Real.log x * (2*m+n : ℕ)))
    filter_upwards [hv.eventually (gt_mem_nhds huv), hBoxes n m hn hm,
      eventually_ge_atTop (1 : ℕ)] with L hlt hbox hL
    exact (channel_cost_upper_of_boxes hx hx1 ht ht1 (show 0 < L from hL) hn hbox).trans_lt hlt

def windingPrefactor (L : ℕ) : ℝ :=
  16 * (L : ℝ)^4 * (2 * (L : ℝ)^4 + 1)^8

private theorem winding_prefactor_log_rate_zero :
    Tendsto (fun L : ℕ => Real.log (windingPrefactor L) / (L : ℝ)) atTop (𝓝 0) := by
  let c : ℝ := 16 * 3^8
  have hc : 0 < c := by norm_num [c]
  have hlogr : Tendsto (fun a : ℝ => Real.log a / a) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
  have hlog := (hlogr.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (36 : ℝ)
  have hlim : Tendsto (fun L : ℕ => Real.log c / (L : ℝ) +
        36 * (Real.log (L : ℝ) / (L : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, add_zero, mul_zero] using
      (const_div_size_tendsto_zero (Real.log c)).add hlog
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with L hL
    have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
    have hOne : 1 ≤ windingPrefactor L := by
      unfold windingPrefactor
      have h4 : 1 ≤ (L : ℝ)^4 := one_le_pow₀ hL'
      have h8 : 1 ≤ (2 * (L : ℝ)^4 + 1)^8 := one_le_pow₀ (by linarith)
      nlinarith
    exact div_nonneg (Real.log_nonneg hOne) (by positivity)
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with L hL
    have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
    have hLp : (0 : ℝ) < L := by linarith
    have h4 : 1 ≤ (L : ℝ)^4 := one_le_pow₀ hL'
    have hMajor : windingPrefactor L ≤ c * (L : ℝ)^36 := by
      unfold windingPrefactor
      calc
        _ ≤ 16 * (L : ℝ)^4 * (3 * (L : ℝ)^4)^8 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
        _ = _ := by dsimp [c]; ring
    have hp : 0 < windingPrefactor L := by unfold windingPrefactor; positivity
    calc
      _ ≤ Real.log (c * (L : ℝ)^36) / (L : ℝ) :=
        div_le_div_of_nonneg_right (Real.log_le_log hp hMajor) hLp.le
      _ = _ := by rw [Real.log_mul hc.ne' (pow_pos hLp _).ne', Real.log_pow]; ring

def windingRatioAtSize (w : ℝ) (axis : Fin 4) (L : ℕ) : ℝ :=
  if h : L = 0 then 1 else
    letI : NeZero L := ⟨h⟩
    nativeWindingRatio (L := L) w axis

/-- The exact polynomial collision factor disappears from the all-integer
limit. The two graphical torus comparisons remain explicit inputs. -/
theorem native_winding_rate_of_finite_comparisons (q : ℕ → ℝ) (w m c : ℝ)
    (axis : Fin 4) (hc : 0 < c)
    (hq : ∀ᶠ L in atTop, 0 < q L)
    (hqRate : Tendsto (fun L : ℕ => -Real.log (q L) / (L : ℝ)) atTop (𝓝 m))
    (hForward : ∀ᶠ L in atTop, c * q L ≤ windingRatioAtSize w axis L)
    (hReverse : ∀ᶠ L in atTop, windingRatioAtSize w axis L ≤
      windingPrefactor L * Real.exp (-(m * (L : ℝ)))) :
    Tendsto (fun L : ℕ => -Real.log (windingRatioAtSize w axis L) / (L : ℝ)) atTop (𝓝 m) := by
  have hlo : Tendsto (fun L : ℕ => m - Real.log (windingPrefactor L) / (L : ℝ)) atTop (𝓝 m) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub winding_prefactor_log_rate_zero
  have hhi : Tendsto (fun L : ℕ => -Real.log (q L) / (L : ℝ) +
      (-Real.log c) / (L : ℝ)) atTop (𝓝 m) := by
    simpa only [add_zero] using hqRate.add (const_div_size_tendsto_zero (-Real.log c))
  have hpos : ∀ᶠ L in atTop, 0 < windingRatioAtSize w axis L := by
    filter_upwards [hq, hForward] with L hp hf
    exact (mul_pos hc hp).trans_le hf
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  · filter_upwards [hpos, hReverse, eventually_ge_atTop (1 : ℕ)] with L hp hr hL
    have hL' : (0 : ℝ) < L := by exact_mod_cast (show 0 < L from hL)
    have hA : 0 < windingPrefactor L := by unfold windingPrefactor; positivity
    have h := Real.log_le_log hp hr
    rw [Real.log_mul hA.ne' (Real.exp_pos _).ne', Real.log_exp] at h
    apply (le_div_iff₀ hL').mpr
    have he : (m - Real.log (windingPrefactor L) / (L : ℝ)) * L =
        m * L - Real.log (windingPrefactor L) := by field_simp
    rw [he]
    linarith
  · filter_upwards [hq, hForward, eventually_ge_atTop (1 : ℕ)] with L hp hf hL
    have hL' : (0 : ℝ) < L := by exact_mod_cast (show 0 < L from hL)
    have h := Real.log_le_log (mul_pos hc hp) hf
    rw [Real.log_mul hc.ne' hp.ne'] at h
    apply (div_le_iff₀ hL').mpr
    have he : (-Real.log (q L) / (L : ℝ) + -Real.log c / (L : ℝ)) * L =
        -Real.log (q L) - Real.log c := by field_simp; ring
    rw [he]
    linarith

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticRateLimits

-- P1 SOURCE PaperA.IsingStaticWindingCollisionCover block
/-
module

public import PaperA.IsingStaticNativeExploration
public import PaperA.IsingStaticLiftConsistency

/-! If the rooted scans all finish without a clash, their stored lifts can
be chosen component by component to give a consistent lift of the entire
positive torus-current support. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical Fin.NatCast
open PaperA.FK PaperA.Cubical PaperA.Cubical.Grid PaperA.FK.Torus
open PaperA.FK.Torus.IsingGeometry PaperA.Ising.Torus
open PaperA.Ising.FreeLatticeBox PaperA.Ising.Xi

variable {L R : ℕ} [NeZero L]

private theorem intCast_fin_val (v : Fin L) :
    (((v.val : ℕ) : ℤ) : ZMod L) = ZMod.finEquiv L v := by
  rw [Int.cast_natCast]
  have hv : (ZMod.finEquiv L v).val = v.val := by
    cases L with
    | zero => exact Fin.elim0 v
    | succ L => rfl
  rw [← hv, ZMod.natCast_zmod_val]

private theorem rootedProjection_coordinate_eq (a : Vertex L) (x : BoxVertex R) (j : Axis) :
    (((rootedBoxProjection a x j).val : ℤ) : ZMod L) =
      ((((a j).val : ℤ) + cubeLatticePoint R x j : ℤ) : ZMod L) := by
  simp only [Int.cast_add, intCast_fin_val, rootedBoxProjection, map_add, RingEquiv.apply_symm_apply]

theorem exists_box_sheet (a : Vertex L) (x : BoxVertex R) (j : Axis) :
    ∃ k : ℤ, ((a j).val : ℤ) + cubeLatticePoint R x j =
      ((rootedBoxProjection a x j).val : ℤ) + (L : ℤ)*k := by
  obtain ⟨k,hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ L).mp
    (rootedProjection_coordinate_eq a x j)
  exact ⟨k,by linarith⟩

def rootedBoxSheet (a : Vertex L) (x : BoxVertex R) (j : Axis) : ℤ :=
  (exists_box_sheet a x j).choose

theorem rootedBoxSheet_spec (a : Vertex L) (x : BoxVertex R) (j : Axis) :
    ((rootedBoxProjection a x j).val : ℤ) + (L : ℤ)*rootedBoxSheet a x j =
      ((a j).val : ℤ) + cubeLatticePoint R x j :=
  (exists_box_sheet a x j).choose_spec.symm

theorem nativeCollisionScan_stores_component (hL : 5 ≤ L) (root : Vertex L)
    (m : BoxBond (L^4) → ℕ) (n : Bond L → ℕ)
    (hNone : (nativeCollisionScan hL root m n).collision = none)
    {v : Vertex L} (hv : Reach (graph L) (currentSupport n) root v) :
    ∃ x ∈ (nativeCollisionScan hL root m n).seen, rootedBoxProjection root x = v := by
  induction hv with
  | refl =>
    exact ⟨center _,(nativeCollisionScan_invariant hL root m n).rootMem,
      rootedBoxProjection_center root⟩
  | @tail a b _ step ih =>
    obtain ⟨x,hx,hxa⟩ := ih
    obtain ⟨f,hf,hends⟩ := step
    have hpos : 0 < n f := (Finset.mem_filter.mp hf).2
    have hi : (graph L).src f = rootedBoxProjection root x ∨
        (graph L).dst f = rootedBoxProjection root x := by
      rw [hxa]
      exact hends.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
    obtain ⟨e,he,hsrc,hdst⟩ := nativeCollisionScan_aligned_bond hL root m n hNone x hx f hpos hi
    have hb : b ∈ ({(graph L).src f, (graph L).dst f} : Finset (Vertex L)) := by
      rcases hends with h | h <;> simp [h.1,h.2]
    rw [← he, rootedBondProjection_endpoints hL root e] at hb
    rcases Finset.mem_insert.mp hb with hs | hd
    · exact ⟨_,hsrc,hs.symm⟩
    · exact ⟨_,hdst,(Finset.mem_singleton.mp hd).symm⟩

theorem consistentBondLift_of_nativeCollisionScan_no_collision (hL : 5 ≤ L)
    (m : BoxBond (L^4) → ℕ) (n : Bond L → ℕ)
    (hNone : ∀ root, (nativeCollisionScan hL root m n).collision = none) :
    ∃ sheets, ConsistentBondLift (currentSupport n) sheets := by
  let root (v : Vertex L) : Vertex L := Quot.out (componentOf (graph L) (currentSupport n) v)
  have hroot (v : Vertex L) : componentOf (graph L) (currentSupport n) (root v) =
      componentOf (graph L) (currentSupport n) v :=
    Quot.out_eq _
  have hStored (v : Vertex L) :
      ∃ x ∈ (nativeCollisionScan hL (root v) m n).seen, rootedBoxProjection (root v) x = v :=
    nativeCollisionScan_stores_component hL _ m n (hNone _)
      ((componentOf_eq_iff_reach (graph L) (currentSupport n) _ _).mp (hroot v))
  let lift (v : Vertex L) := (hStored v).choose
  have hmem (v : Vertex L) : lift v ∈ (nativeCollisionScan hL (root v) m n).seen :=
    (hStored v).choose_spec.1
  have hproj (v : Vertex L) : rootedBoxProjection (root v) (lift v) = v :=
    (hStored v).choose_spec.2
  let sheets (v : Vertex L) (j : Axis) := rootedBoxSheet (root v) (lift v) j
  have hcoord (v : Vertex L) (j : Axis) : liftCoordinate sheets v j =
      (((root v) j).val : ℤ) + cubeLatticePoint (L^4) (lift v) j := by
    have hc := rootedBoxSheet_spec (root v) (lift v) j
    rw [hproj v] at hc
    exact hc
  refine ⟨sheets,?_⟩
  intro f hf j
  let d := (bondAnchor f).1
  let a := (bondAnchor f).2
  let b := forwardVertex d a
  have hb : ({(graph L).src f, (graph L).dst f} : Finset (Vertex L)) = {a,b} := by
    have ht := graph_endpoints_bondOfAnchor hL d a
    rw [show bondOfAnchor hL d a = f from bondOfAnchor_bondAnchor hL f] at ht
    exact ht
  have hOrder := ordered_or_swapped_of_pair_eq hb
  have hr : root a = root b := by
    have hc := componentOf_edge (graph L) hf
    apply congrArg Quot.out
    rcases hOrder with ⟨hs,hd⟩ | ⟨hs,hd⟩
    · rwa [hs,hd] at hc
    · rw [hs,hd] at hc
      exact hc.symm
  have hi : (graph L).src f = rootedBoxProjection (root a) (lift a) ∨
      (graph L).dst f = rootedBoxProjection (root a) (lift a) := by
    rw [hproj a]
    exact hOrder.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
  obtain ⟨e,he,hsrc,hdst⟩ := nativeCollisionScan_aligned_bond hL (root a) m n
    (hNone _) (lift a) (hmem a) f (Finset.mem_filter.mp hf).2 hi
  have heAnchor := congrArg bondAnchor he
  rw [rootedBondProjection, bondAnchor_bondOfAnchor] at heAnchor
  have hj : e.val.1 = d := congrArg Prod.fst heAnchor
  have hs : rootedBoxProjection (root a) ((boxGraph (L^4)).src e) = a :=
    congrArg Prod.snd heAnchor
  have ht : rootedBoxProjection (root a) ((boxGraph (L^4)).dst e) = b := by
    rw [rootedBoxProjection_dst, hj]
    change forwardVertex d (rootedBoxProjection (root a) ((boxGraph (L^4)).src e)) = b
    rw [hs]
  have hInj := (nativeCollisionScan_invariant hL (root a) m n).vertexInj
  have haLift : lift a = (boxGraph (L^4)).src e :=
    hInj (hmem a) hsrc ((hproj a).trans hs.symm)
  have hbLift : lift b = (boxGraph (L^4)).dst e := by
    apply hInj (show lift b ∈ (nativeCollisionScan hL (root a) m n).seen from hr.symm ▸ hmem b) hdst
    exact (show rootedBoxProjection (root a) (lift b) = b from hr.symm ▸ hproj b).trans ht.symm
  change liftCoordinate sheets b j - liftCoordinate sheets a j = if j = d then 1 else 0
  rw [hcoord b,hcoord a,← hr,haLift,hbLift]
  have hstep := boxBond_coordinate_step e j
  rw [hj] at hstep
  linarith

theorem nativeCollisionScan_nonliftable_cover (hL : 5 ≤ L)
    (m : BoxBond (L^4) → ℕ) (n : Bond L → ℕ)
    (hNonliftable : ¬ ∃ sheets, ConsistentBondLift (currentSupport n) sheets) :
    ∃ (root : Vertex L) (b c : BoxVertex (L^4)),
      (nativeCollisionScan hL root m n).collision = some (b,c) := by
  by_contra h
  have hn (root : Vertex L) : (nativeCollisionScan hL root m n).collision = none := by
    cases he : (nativeCollisionScan hL root m n).collision with
    | none => rfl
    | some p => exact (h ⟨root,p.1,p.2,he⟩).elim
  exact hNonliftable (consistentBondLift_of_nativeCollisionScan_no_collision hL m n hn)

theorem nativeCollisionScan_winding_cover (hL : 5 ≤ L) (axis : Axis)
    (m : BoxBond (L^4) → ℕ) (n : Bond L → ℕ) (hWind : hasAxialWindingSupport axis n) :
    ∃ (root : Vertex L) (b c : BoxVertex (L^4)),
      (nativeCollisionScan hL root m n).collision = some (b,c) :=
  nativeCollisionScan_nonliftable_cover hL m n (winding_support_forces_inconsistent_lift hL axis n hWind)

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticWindingCollisionCover

-- P1 SOURCE PaperA.RelayBatchFaceWord block
/-
module

public import PaperA.RelayNativeScanPrefix
public import PaperA.ProjectionSafety
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.PiLex

/-! Read each cubical batch as a native face word. Sorting uses lifted
anchor coordinates and then the edge-direction flags to break ties. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical BigOperators Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid Tile

variable {L : ℕ} [NeZero L]

def liftedFaceKey (o : Vertex L) (w : Grid.Word L 4) :
    Lex (Lex (Axis → ℕ) × Lex (Axis → ℕ)) :=
  toLex (toLex (fun j => (baseOf w j - o j).val),
    toLex (fun j => if activeTile (tiles w j) then 1 else 0))

theorem liftedFaceKey_injective (o : Vertex L) : Function.Injective (liftedFaceKey o) := by
  intro w z eq
  have pair := congrArg ofLex eq
  have bases := congrArg (fun p => ofLex p.1) pair
  have flags := congrArg (fun p => ofLex p.2) pair
  have sameBase : baseOf w = baseOf z := by
    funext j
    have h : (baseOf w j - o j).val = (baseOf z j - o j).val := congrFun bases j
    exact sub_left_injective (Fin.ext h)
  have sameDirs : dirs w = dirs z := by
    ext j
    have h : (if activeTile (tiles w j) then (1 : ℕ) else 0) =
        (if activeTile (tiles z j) then (1 : ℕ) else 0) := congrFun flags j
    simp only [dirs, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hw : activeTile (tiles w j) <;> cases hz : activeTile (tiles z j) <;> simp_all
  rw [← native_word w, ← native_word z, sameBase, sameDirs]

@[instance_reducible]
def batchFaceOrder (o : Vertex L) : LinearOrder (Grid.Word L 4) :=
  LinearOrder.lift' (liftedFaceKey o) (liftedFaceKey_injective o)

def sortedBatch (o : Vertex L) (C : Chain (Grid.Word L 4)) : List (Grid.Word L 4) :=
  C.support.sort (batchFaceOrder o).le

theorem mem_sortedBatch (o : Vertex L) (C : Chain (Grid.Word L 4)) (w : Grid.Word L 4) :
    w ∈ sortedBatch o C ↔ w ∈ C.support :=
  Finset.mem_sort _

theorem sortedBatch_length (o : Vertex L) (C : Chain (Grid.Word L 4)) :
    (sortedBatch o C).length = C.support.card := by
  unfold sortedBatch
  simp

def decodeBatchFace (w : Grid.Word L 4) : Option {p : Face (Fin L) // legalFace p} :=
  if h : ∃ p, legalFace p ∧ faceKey p = w then some ⟨h.choose, h.choose_spec.1⟩ else none

def batchFaceWord (o : Vertex L) (C : Chain (Grid.Word L 4)) : FaceWord L :=
  (sortedBatch o C).map decodeBatchFace

def cubicalAtomSum (ws : List (Grid.Word L 4)) : Chain (Grid.Word L 4) :=
  (ws.map atom).sum

omit [NeZero L] in
theorem cubicalAtomSum_support (ws : List (Grid.Word L 4)) :
    ∀ w ∈ (cubicalAtomSum ws).support, w ∈ ws := by
  induction ws with
  | nil => simp [cubicalAtomSum]
  | cons u us ih =>
    intro w hw
    change w ∈ (atom u + cubicalAtomSum us).support at hw
    rcases Finset.mem_union.mp (Finsupp.support_add hw) with h | h
    · exact List.mem_cons.mpr (Or.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset h)))
    · exact List.mem_cons_of_mem u (ih w h)

theorem cubicalAtomSum_sortedBatch (o : Vertex L) (C : Chain (Grid.Word L 4)) :
    cubicalAtomSum (sortedBatch o C) = C := by
  let F := C.support
  have hs : ((sortedBatch o C : List (Grid.Word L 4)) : Multiset (Grid.Word L 4)) = F.val := Finset.sort_eq _ _
  change (((sortedBatch o C : List (Grid.Word L 4)) : Multiset (Grid.Word L 4)).map atom).sum = C
  rw [hs]
  change ∑ w ∈ F, atom w = C
  rw [← expand_atoms C]
  apply Finset.sum_congr rfl
  intro w hw
  have ne := Finsupp.mem_support_iff.mp hw
  have bits : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  have one : C w = 1 := bits _ ne
  rw [one, one_smul]

theorem decodeBatchFace_chain (hL : 5 ≤ L) (ws : List (Grid.Word L 4))
    (degreeTwo : ∀ w ∈ ws, degree w = 2) :
    recode faceKey (faceWordChain (ws.map decodeBatchFace)) = cubicalAtomSum ws := by
  induction ws with
  | nil => simp [faceWordChain,cubicalAtomSum]
  | cons w ws ih =>
    have existsFace := every_face hL w (degreeTwo w List.mem_cons_self)
    have tail := ih (fun u hu => degreeTwo u (List.mem_cons_of_mem _ hu))
    simp only [List.map_cons,decodeBatchFace,dite_eq_left existsFace,faceWordChain,map_add,recode_atom]
    rw [existsFace.choose_spec.2, tail]
    rfl

theorem batchFaceWord_length (o : Vertex L) (C : Chain (Grid.Word L 4)) :
    (batchFaceWord o C).length = C.support.card := by
  rw [batchFaceWord, List.length_map, sortedBatch_length]

theorem batchFaceWord_lift (hL : 5 ≤ L) (o : Vertex L) (C : Chain (Grid.Word L 4))
    (degreeTwo : ∀ w ∈ C.support, degree w = 2) :
    recode faceKey (faceWordChain (batchFaceWord o C)) = C := by
  rw [batchFaceWord, decodeBatchFace_chain hL,
    cubicalAtomSum_sortedBatch]
  exact fun w hw => degreeTwo w ((mem_sortedBatch o C w).mp hw)

theorem batchFaceWord_prefix_lift (hL : 5 ≤ L) (o : Vertex L) (C : Chain (Grid.Word L 4))
    (degreeTwo : ∀ w ∈ C.support, degree w = 2) (k : ℕ) :
    ∃ F : Chain (Grid.Word L 4), F.support ⊆ C.support ∧
      recode faceKey (faceWordChain ((batchFaceWord o C).take k)) = F := by
  let ws := (sortedBatch o C).take k
  have mem (w : Grid.Word L 4) (hw : w ∈ ws) : w ∈ C.support :=
    (mem_sortedBatch o C w).mp (List.mem_of_mem_take hw)
  refine ⟨cubicalAtomSum ws, fun w hw => mem w (cubicalAtomSum_support ws w hw), ?_⟩
  rw [batchFaceWord, ← List.map_take]
  exact decodeBatchFace_chain hL ws (fun w hw => degreeTwo w (mem w hw))

theorem faceWordChain_append (a b : FaceWord L) :
    faceWordChain (a ++ b) = faceWordChain a + faceWordChain b := by
  induction a with
  | nil => simp [faceWordChain]
  | cons x a ih => cases x <;> simp [faceWordChain, ih, add_assoc]

def serializeBatches (o : Vertex L) (bs : List (Chain (Grid.Word L 4))) : FaceWord L :=
  bs.flatMap (batchFaceWord o)

theorem serializeBatches_length (o : Vertex L) (bs : List (Chain (Grid.Word L 4))) :
    (serializeBatches o bs).length = (bs.map (fun C => C.support.card)).sum := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [serializeBatches,List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons,
      batchFaceWord_length]
    exact congrArg (b.support.card + ·) ih

theorem serializeBatches_lift (hL : 5 ≤ L) (o : Vertex L) (bs : List (Chain (Grid.Word L 4)))
    (degreeTwo : ∀ C ∈ bs, ∀ w ∈ C.support, degree w = 2) :
    recode faceKey (faceWordChain (serializeBatches o bs)) = bs.sum := by
  induction bs with
  | nil => simp [serializeBatches,faceWordChain]
  | cons b bs ih =>
    simp only [serializeBatches,List.flatMap_cons,faceWordChain_append,map_add,List.sum_cons]
    rw [batchFaceWord_lift hL o b (degreeTwo b List.mem_cons_self)]
    change b + recode faceKey (faceWordChain (serializeBatches o bs)) = b + bs.sum
    rw [ih (fun C h => degreeTwo C (List.mem_cons_of_mem _ h))]

theorem serializeBatches_prefix_lift (hL : 5 ≤ L) (o : Vertex L) (bs : List (Chain (Grid.Word L 4)))
    (degreeTwo : ∀ C ∈ bs, ∀ w ∈ C.support, degree w = 2) (k : ℕ) :
    let F := recode faceKey (faceWordChain ((serializeBatches o bs).take k))
    F = bs.sum ∨ ∃ (i : ℕ) (hi : i < bs.length) (A : Chain (Grid.Word L 4)),
      A.support ⊆ bs[i].support ∧ F = (bs.take i).sum + A := by
  induction bs generalizing k with
  | nil => simp [serializeBatches,faceWordChain]
  | cons b bs ih =>
    let a := batchFaceWord o b
    let t := serializeBatches o bs
    let F := recode faceKey (faceWordChain ((a ++ t).take k))
    have degB := degreeTwo b List.mem_cons_self
    have degTail : ∀ C ∈ bs, ∀ w ∈ C.support, degree w = 2 :=
      fun C h => degreeTwo C (List.mem_cons_of_mem _ h)
    change F = (b :: bs).sum ∨ ∃ (i : ℕ) (hi : i < (b :: bs).length) (A : Chain (Grid.Word L 4)), _
    by_cases small : k ≤ a.length
    · obtain ⟨A,sub,lift⟩ := batchFaceWord_prefix_lift hL o b degB k
      refine Or.inr ⟨0, by simp, A, sub, ?_⟩
      change F = 0 + A
      dsimp only [F]
      rw [List.take_append_of_le_length small, zero_add]
      exact lift
    · have large := Nat.le_of_not_ge small
      have split : F = b + recode faceKey (faceWordChain (t.take (k - a.length))) := by
        dsimp only [F]
        rw [List.take_append, List.take_of_length_le large, faceWordChain_append, map_add]
        rw [show a = batchFaceWord o b from rfl, batchFaceWord_lift hL o b degB]
      rcases ih degTail (k - a.length) with full | ⟨i,hi,A,sub,eq⟩
      · exact Or.inl (split.trans (congrArg (b + ·) full))
      · refine Or.inr ⟨i + 1, by simpa only [List.length_cons, Nat.add_lt_add_iff_right] using hi, A, sub, ?_⟩
        change F = (b+(bs.take i).sum)+A
        change recode faceKey (faceWordChain (t.take (k - a.length))) = (bs.take i).sum + A at eq
        rw [split,eq,add_assoc]

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayBatchFaceWord

-- P1 SOURCE PaperA.RelayCavityTails block
/-
module

public import PaperA.RelayCavityNullLaw
public import PaperA.IsingOrderedMemory
public import Mathlib.Analysis.SpecialFunctions.Artanh

/-! Appendix U, `relay:lem:tails`: the two single-cavity events and the
common-edge union event under two independent zero-winding laws. -/

@[expose] public section
namespace PaperA.Relay.Current
noncomputable section
open scoped Classical BigOperators NNReal
open PaperA.FK PaperA.Ising PaperA.FiniteBadEvents

variable {V E : Type*} [Fintype V] [Fintype E]

omit [Fintype E] in
theorem maskedTanh_mem (H : Finset E) (K : E → ℝ≥0) (e : E) :
    0 ≤ maskedTanh H K e ∧ maskedTanh H K e ≤ 1 := by
  refine ⟨maskedTanh_nonneg H K e,?_⟩
  unfold maskedTanh
  split
  · exact (Real.tanh_lt_one _).le
  · norm_num

def nullPairLaw (G : Graph V E) (H₁ H₂ : Finset E) (K : E → ℝ≥0)
    (W : Bits E →ₗ[Bit] Bits (Fin 4)) (AB : Finset E × Finset E) : ℝ :=
  nullSubgraphLaw G (maskedTanh H₁ K) W AB.1 *
    nullSubgraphLaw G (maskedTanh H₂ K) W AB.2

omit [Fintype V] in
theorem nullSubgraphLaw_nonneg (G : Graph V E) (x : E → ℝ) (hx : ∀ e, 0 ≤ x e)
    (W : Bits E →ₗ[Bit] Bits (Fin 4)) (A : Finset E) : 0 ≤ nullSubgraphLaw G x W A :=
  div_nonneg (nullPoint_nonneg G hx W A) (nullPartition_pos G hx W).le

omit [Fintype V] in
theorem nullSubgraphLaw_sum (G : Graph V E) (x : E → ℝ) (hx : ∀ e, 0 ≤ x e)
    (W : Bits E →ₗ[Bit] Bits (Fin 4)) : ∑ A, nullSubgraphLaw G x W A = 1 := by
  unfold nullSubgraphLaw
  rw [← Finset.sum_div]
  exact div_self (nullPartition_pos G hx W).ne'

omit [Fintype V] in
theorem nullPairLaw_nonneg (G : Graph V E) (H₁ H₂ : Finset E) (K : E → ℝ≥0)
    (W : Bits E →ₗ[Bit] Bits (Fin 4)) (AB : Finset E × Finset E) :
    0 ≤ nullPairLaw G H₁ H₂ K W AB :=
  mul_nonneg (nullSubgraphLaw_nonneg G _ (maskedTanh_nonneg H₁ K) W _)
    (nullSubgraphLaw_nonneg G _ (maskedTanh_nonneg H₂ K) W _)

omit [Fintype V] in
theorem nullPoint_le_sourcePoint (G : Graph V E) (x : E → ℝ) (hx : ∀ e, 0 ≤ x e)
    (W : Bits E →ₗ[Bit] Bits (Fin 4)) (A : Finset E) :
    nullPoint G x W A ≤ sourcePoint G x 0 A := by
  unfold nullPoint
  split
  · exact le_rfl
  · exact sourcePoint_nonneg G hx 0 A

theorem common_connection_null_le (G : Graph V E) (H₁ H₂ : Finset E) (K : E → ℝ≥0)
    (W : Bits E →ₗ[Bit] Bits (Fin 4)) (u v : V) :
    eventMass (nullPairLaw G H₁ H₂ K W) (CommonReach G H₁ H₂ u v) ≤
      256 * sourceCorrelation G (maskedTanh H₁ K) u v *
        sourceCorrelation G (maskedTanh H₂ K) u v := by
  let x₁ := maskedTanh H₁ K
  let x₂ := maskedTanh H₂ K
  let n₁ := nullPartition G x₁ W
  let n₂ := nullPartition G x₂ W
  let z₁ := sourceSum G x₁ 0
  let z₂ := sourceSum G x₂ 0
  let r₁ := sourceSum G x₁ (twoSource u v)
  let r₂ := sourceSum G x₂ (twoSource u v)
  have p₁ : 0 < n₁ := nullPartition_pos G (maskedTanh_nonneg H₁ K) W
  have p₂ : 0 < n₂ := nullPartition_pos G (maskedTanh_nonneg H₂ K) W
  have q₁ : 0 < z₁ := sourceSum_zero_pos G x₁ (maskedTanh_nonneg H₁ K)
  have q₂ : 0 < z₂ := sourceSum_zero_pos G x₂ (maskedTanh_nonneg H₂ K)
  have rn₁ : 0 ≤ r₁ := by
    dsimp only [r₁]
    rw [← sum_sourcePoint]
    exact Finset.sum_nonneg fun A _ => sourcePoint_nonneg G (maskedTanh_nonneg H₁ K) _ A
  have rn₂ : 0 ≤ r₂ := by
    dsimp only [r₂]
    rw [← sum_sourcePoint]
    exact Finset.sum_nonneg fun A _ => sourcePoint_nonneg G (maskedTanh_nonneg H₂ K) _ A
  have raw (AB : Finset E × Finset E) :
      nullPairLaw G H₁ H₂ K W AB ≤
        (sourcePoint G x₁ 0 AB.1 * sourcePoint G x₂ 0 AB.2) / (n₁ * n₂) := by
    unfold nullPairLaw nullSubgraphLaw
    rw [div_mul_div_comm]
    apply div_le_div_of_nonneg_right _ (mul_nonneg p₁.le p₂.le)
    exact mul_le_mul (nullPoint_le_sourcePoint G x₁ (maskedTanh_nonneg H₁ K) W _)
      (nullPoint_le_sourcePoint G x₂ (maskedTanh_nonneg H₂ K) W _)
      (nullPoint_nonneg G (maskedTanh_nonneg H₂ K) W _)
      (sourcePoint_nonneg G (maskedTanh_nonneg H₁ K) _ _)
  have bound : eventMass (nullPairLaw G H₁ H₂ K W) (CommonReach G H₁ H₂ u v) ≤
        parityPairMass G H₁ H₂ K 0 0 (CommonReach G H₁ H₂ u v) / (n₁ * n₂) := by
    unfold parityPairMass eventMass
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro AB _
    by_cases h : CommonReach G H₁ H₂ u v AB
    · simpa only [ite_eq_left h] using raw AB
    · simp only [ite_eq_right h,zero_div,le_rfl]
  have lower : (z₁ * z₂) / 256 ≤ n₁ * n₂ := by
    calc
      _ = (z₁ / 16) * (z₂ / 16) := by ring
      _ ≤ _ := mul_le_mul (nullPartition_lower G x₁ (maskedTanh_mem H₁ K) W)
        (nullPartition_lower G x₂ (maskedTanh_mem H₂ K) W) (by positivity) p₁.le
  calc
    _ ≤ _ := bound
    _ ≤ r₁ * r₂ / (n₁ * n₂) := div_le_div_of_nonneg_right
      (commonReach_even_pair_mass_le G H₁ H₂ K u v) (mul_nonneg p₁.le p₂.le)
    _ ≤ r₁ * r₂ / ((z₁ * z₂) / 256) :=
      div_le_div_of_nonneg_left (mul_nonneg rn₁ rn₂) (by positivity) lower
    _ = _ := by
      change r₁ * r₂ / ((z₁ * z₂) / 256) = 256 * (r₁ / z₁) * (r₂ / z₂)
      field_simp

omit [Fintype V] in
theorem pair_left_event (G : Graph V E) (H₁ H₂ : Finset E) (K : E → ℝ≥0)
    (W : Bits E →ₗ[Bit] Bits (Fin 4)) (B : Finset E → Prop) :
    eventMass (nullPairLaw G H₁ H₂ K W) (fun AB => B AB.1) =
      eventMass (nullSubgraphLaw G (maskedTanh H₁ K) W) B := by
  unfold eventMass nullPairLaw
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro A _
  by_cases h : B A
  · simp only [h,ite_true,← Finset.mul_sum,
      nullSubgraphLaw_sum G _ (maskedTanh_nonneg H₂ K) W,mul_one]
  · simp [h]

omit [Fintype V] in
theorem pair_right_event (G : Graph V E) (H₁ H₂ : Finset E) (K : E → ℝ≥0)
    (W : Bits E →ₗ[Bit] Bits (Fin 4)) (B : Finset E → Prop) :
    eventMass (nullPairLaw G H₁ H₂ K W) (fun AB => B AB.2) =
      eventMass (nullSubgraphLaw G (maskedTanh H₂ K) W) B := by
  unfold eventMass nullPairLaw
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro A _
  by_cases h : B A
  · simp only [h,ite_true,← Finset.sum_mul,
      nullSubgraphLaw_sum G _ (maskedTanh_nonneg H₁ K) W,one_mul]
  · simp [h]

def Large (G : Graph V E) (d : V → V → ℕ) (radius : ℕ) (A : Finset E) : Prop :=
  ∃ u v, radius ≤ d u v ∧ Reach G A u v

omit [Fintype V] [Fintype E] in
theorem large_iff_same_component (G : Graph V E) (d : V → V → ℕ) (radius : ℕ) (A : Finset E) :
    Large G d radius A ↔ ∃ u v, radius ≤ d u v ∧ componentOf G A u = componentOf G A v := by
  simp only [Large,componentOf_eq_iff_reach]

def CommonLarge (G : Graph V E) (d : V → V → ℕ) (radius : ℕ)
    (H₁ H₂ : Finset E) (AB : Finset E × Finset E) : Prop :=
  ∃ u v, radius ≤ d u v ∧ CommonReach G H₁ H₂ u v AB

theorem far_pair_event_le {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    (d : V → V → ℕ) (radius : ℕ) (ReachEvent : V → V → Ω → Prop)
    (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ u v, radius ≤ d u v → eventMass μ (ReachEvent u v) ≤ C) :
    eventMass μ (fun ω => ∃ u v, radius ≤ d u v ∧ ReachEvent u v ω) ≤
      (Fintype.card V : ℝ) ^ 2 * C := by
  have hB := eventMass_le_sum hμ (Finset.univ : Finset (V × V))
    (fun ω => ∃ u v, radius ≤ d u v ∧ ReachEvent u v ω)
    (fun p ω => radius ≤ d p.1 p.2 ∧ ReachEvent p.1 p.2 ω)
    (fun _ ⟨u,v,h⟩ => ⟨(u,v), Finset.mem_univ _, h⟩)
  refine hB.trans ?_
  calc
    _ ≤ ∑ _p : V × V, C := Finset.sum_le_sum fun p _ => by
      by_cases hp : radius ≤ d p.1 p.2
      · simpa only [hp,true_and] using h p.1 p.2 hp
      · simpa only [hp,false_and,eventMass,ite_false,Finset.sum_const_zero] using hC
    _ = _ := by simp [Fintype.card_prod,pow_two]

theorem eventMass_or_le {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    (A B : Ω → Prop) :
    eventMass μ (fun ω => A ω ∨ B ω) ≤ eventMass μ A + eventMass μ B := by
  unfold eventMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro ω _
  by_cases ha : A ω <;> by_cases hb : B ω <;> simp [ha,hb,hμ ω]

def individualTail (L radius : ℕ) (C c : ℝ) : ℝ :=
  16 * C * (L : ℝ) ^ 8 * Real.exp (-c * radius)

def cavityTail (L radius : ℕ) (C c : ℝ) : ℝ :=
  2 * individualTail L radius C c + 256 * C ^ 2 * (L : ℝ) ^ 8 * Real.exp (-2 * c * radius)

/-- Uniform cavity tails from the single-cavity two-point decay of the paper.
The zero-winding conditioning, double-current product, finite union bound,
and constants in the final estimate are proved here. -/
theorem uniform_cavity_tails (G : Graph V E) (H₁ H₂ : Finset E) (K : E → ℝ≥0)
    (W : Bits E →ₗ[Bit] Bits (Fin 4)) (d : V → V → ℕ) (L radius : ℕ)
    (hcard : Fintype.card V = L ^ 4) {C c : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c)
    (decay₁ : ∀ u v, sourceCorrelation G (maskedTanh H₁ K) u v ≤ C * Real.exp (-c * d u v))
    (decay₂ : ∀ u v, sourceCorrelation G (maskedTanh H₂ K) u v ≤ C * Real.exp (-c * d u v)) :
    eventMass (nullPairLaw G H₁ H₂ K W) (fun AB =>
      (Large G d radius AB.1 ∨ Large G d radius AB.2) ∨ CommonLarge G d radius H₁ H₂ AB) ≤
      cavityTail L radius C c := by
  let M := C * Real.exp (-c * radius)
  let μ := nullPairLaw G H₁ H₂ K W
  have hμ := nullPairLaw_nonneg G H₁ H₂ K W
  have hsize : (Fintype.card V : ℝ) ^ 2 = (L : ℝ) ^ 8 := by
    rw [hcard,Nat.cast_pow,← pow_mul]
  have hn : 0 ≤ M := by dsimp [M]; positivity
  have weakening {u v : V} (hr : radius ≤ d u v) : C * Real.exp (-c * d u v) ≤ M := by
    apply mul_le_mul_of_nonneg_left _ hC
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr hr) (neg_nonpos.mpr hc))
  have one (H : Finset E)
      (decay : ∀ u v, sourceCorrelation G (maskedTanh H K) u v ≤ C * Real.exp (-c * d u v)) :
      eventMass (nullSubgraphLaw G (maskedTanh H K) W) (Large G d radius) ≤
        individualTail L radius C c := by
    have b := far_pair_event_le _ (nullSubgraphLaw_nonneg G _ (maskedTanh_nonneg H K) W)
      d radius (fun u v A => Reach G A u v) (16 * M) (by positivity)
      (fun u v hr => (single_connection_null_le G _ (maskedTanh_mem H K) W u v).trans
        (mul_le_mul_of_nonneg_left ((decay u v).trans (weakening hr)) (by norm_num)))
    rw [hsize] at b
    refine b.trans (le_of_eq ?_)
    dsimp only [individualTail,M]
    ring
  have left : eventMass μ (fun AB => Large G d radius AB.1) ≤ individualTail L radius C c := by
    dsimp only [μ]
    rw [pair_left_event]
    exact one H₁ decay₁
  have right : eventMass μ (fun AB => Large G d radius AB.2) ≤ individualTail L radius C c := by
    dsimp only [μ]
    rw [pair_right_event]
    exact one H₂ decay₂
  have common : eventMass μ (CommonLarge G d radius H₁ H₂) ≤
      256 * C ^ 2 * (L : ℝ) ^ 8 * Real.exp (-2 * c * radius) := by
    have b := far_pair_event_le μ hμ d radius (CommonReach G H₁ H₂) (256 * (M * M)) (by positivity)
      (fun u v hr => (common_connection_null_le G H₁ H₂ K W u v).trans (by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul ((decay₁ u v).trans (weakening hr)) ((decay₂ u v).trans (weakening hr))
          (sourceCorrelation_nonneg G _ (maskedTanh_nonneg H₂ K) u v) hn))
    rw [hsize] at b
    refine b.trans (le_of_eq ?_)
    have hexp : Real.exp (-2 * c * radius) = Real.exp (-c * radius) * Real.exp (-c * radius) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    unfold M
    ring
  have h := (eventMass_or_le μ hμ _ _).trans
    (add_le_add ((eventMass_or_le μ hμ _ _).trans (add_le_add left right)) common)
  convert h using 1
  unfold cavityTail
  ring

theorem cavityTail_le_inv_pow (L radius : ℕ) {C c : ℝ} (hL : 0 < L)
    (hC : 0 ≤ C) (hc : 0 ≤ c) (hlog : 40 * Real.log (L : ℝ) ≤ c * radius) :
    cavityTail L radius C c ≤ (32 * C + 256 * C ^ 2) / (L : ℝ) ^ 30 := by
  have hl : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have one : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have lg := Real.log_nonneg one
  have dec : Real.exp (-c * radius) ≤ ((L : ℝ) ^ 38)⁻¹ := by
    calc
      _ ≤ Real.exp (-(38 * Real.log (L : ℝ))) := Real.exp_le_exp.mpr (by linarith)
      _ = _ := by
        rw [Real.exp_neg]
        change (Real.exp ((38 : ℕ) * Real.log (L : ℝ)))⁻¹ = _
        rw [Real.exp_nat_mul,Real.exp_log hl]
  have dec₂ : Real.exp (-2 * c * radius) ≤ ((L : ℝ) ^ 38)⁻¹ := by
    refine (Real.exp_le_exp.mpr ?_).trans dec
    have h := mul_nonneg hc (show (0 : ℝ) ≤ radius by positivity)
    linarith
  have hpow : (L : ℝ) ^ 8 * ((L : ℝ) ^ 38)⁻¹ = ((L : ℝ) ^ 30)⁻¹ := by
    rw [show (L : ℝ) ^ 38 = (L : ℝ) ^ 8 * (L : ℝ) ^ 30 from (pow_add _ 8 30)]
    field_simp
  calc
    cavityTail L radius C c =
        (32 * C * (L : ℝ) ^ 8) * Real.exp (-c * radius) +
          (256 * C ^ 2 * (L : ℝ) ^ 8) * Real.exp (-2 * c * radius) := by
      unfold cavityTail individualTail
      ring
    _ ≤ (32 * C * (L : ℝ) ^ 8) * ((L : ℝ) ^ 38)⁻¹ +
          (256 * C ^ 2 * (L : ℝ) ^ 8) * ((L : ℝ) ^ 38)⁻¹ :=
      add_le_add (mul_le_mul_of_nonneg_left dec (by positivity))
        (mul_le_mul_of_nonneg_left dec₂ (by positivity))
    _ = _ := by
      rw [mul_assoc (32 * C),mul_assoc (256 * C ^ 2),hpow]
      ring

theorem cavityTail_logarithmic (L : ℕ) {C c A : ℝ} (hL : 0 < L)
    (hC : 0 ≤ C) (hc : 0 ≤ c) (hA : 40 ≤ c * A) :
    cavityTail L ⌈A * Real.log (L : ℝ)⌉₊ C c ≤ (32 * C + 256 * C ^ 2) / (L : ℝ) ^ 30 := by
  apply cavityTail_le_inv_pow L _ hL hC hc
  have hl : (1 : ℝ) ≤ L := by exact_mod_cast hL
  calc
    _ ≤ (c * A) * Real.log (L : ℝ) := mul_le_mul_of_nonneg_right hA (Real.log_nonneg hl)
    _ = c * (A * Real.log (L : ℝ)) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) hc

section Torus
open PaperA.FK.Torus PaperA.Ising.Torus PaperA.Cubical
variable {L : ℕ} [NeZero L]

def supDistance (u v : Vertex L) : ℕ :=
  Finset.univ.sup fun i : Axis => coordDistance (u i) (v i)

omit [NeZero L] in
theorem supDistance_le_distance (u v : Vertex L) : supDistance u v ≤ distance u v := by
  apply Finset.sup_le
  intro i hi
  exact Finset.single_le_sum (f := fun i : Axis => coordDistance (u i) (v i))
    (fun _ _ => Nat.zero_le _) hi

theorem supDistance_self (u : Vertex L) : supDistance u u = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  simp

theorem supDistance_triangle (u v z : Vertex L) :
    supDistance u z ≤ supDistance u v + supDistance v z := by
  apply Finset.sup_le
  intro i hi
  exact (coordDistance_triangle (u i) (v i) (z i)).trans
    (Nat.add_le_add (Finset.le_sup (f := fun j : Axis => coordDistance (u j) (v j)) hi)
      (Finset.le_sup (f := fun j : Axis => coordDistance (v j) (z j)) hi))

def currentCoupling (w : ℝ) : ℝ≥0 :=
  ⟨Real.artanh (Real.exp (-w)),Real.artanh_nonneg (Real.exp_pos _).le⟩

theorem tanh_currentCoupling {w : ℝ} (hw : 0 < w) :
    Real.tanh (currentCoupling w) = Real.exp (-w) := by
  apply Real.tanh_artanh
  exact ⟨by linarith [Real.exp_pos (-w)],Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hw)⟩

theorem deleted_sourceWeight (H A : Finset (Bond L)) {w : ℝ} (hw : 0 < w) :
    sourceWeight (maskedTanh H (fun _ => currentCoupling w)) A =
      if A ⊆ H then Real.exp (-w * A.card) else 0 := by
  by_cases hs : A ⊆ H
  · rw [ite_eq_left hs,sourceWeight]
    have hw' (e : Bond L) (he : e ∈ A) :
        maskedTanh H (fun _ => currentCoupling w) e = Real.exp (-w) := by
      simp [maskedTanh,hs he,tanh_currentCoupling hw]
    rw [Finset.prod_congr rfl hw',Finset.prod_const,mul_comm (-w),Real.exp_nat_mul]
  · rw [ite_eq_right hs,sourceWeight]
    obtain ⟨e,he,hout⟩ := Finset.not_subset.mp hs
    exact Finset.prod_eq_zero he (by simp [maskedTanh,hout])

theorem masked_correlation_le (G : Graph V E) (H : Finset E) (K : E → ℝ≥0) (u v : V) :
    sourceCorrelation G (maskedTanh H K) u v ≤
      sourceCorrelation G (fun e => Real.tanh (K e)) u v := by
  have hm := sourceCorrelationOn_mono G Finset.univ (maskedTanh_nonneg H K)
    (fun e => (Real.tanh_lt_one (K e)).le)
    (fun e => by
      by_cases he : e ∈ H
      · simp [maskedTanh,he]
      · have ht := maskedTanh_nonneg Finset.univ K e
        simpa [maskedTanh,he] using ht) u v
  simp only [sourceCorrelationOn,sourceSumOn_eq_zero_extension,Finset.mem_univ,ite_true] at hm
  exact hm

/-- The bound on the actual seam-inclusive four-torus. The input is the
homogeneous two-point bound fc:eq:two-point cited by the paper. Deletion of
bonds, winding conditioning and both cavity estimates are internal. -/
theorem torus_uniform_cavity_tails (H₁ H₂ : Finset (Bond L)) {w C c : ℝ}
    (hw : 0 < w) (hC : 0 ≤ C) (hc : 0 ≤ c) (radius : ℕ)
    (decay : ∀ u v : Vertex L, sourceCorrelation (graph L) (fun _ => Real.exp (-w)) u v ≤
      C * Real.exp (-c * supDistance u v)) :
    eventMass (nullPairLaw (graph L) H₁ H₂ (fun _ => currentCoupling w) (h (L := L)))
      (fun AB => (Large (graph L) supDistance radius AB.1 ∨ Large (graph L) supDistance radius AB.2) ∨
        CommonLarge (graph L) supDistance radius H₁ H₂ AB) ≤ cavityTail L radius C c := by
  have hd (H : Finset (Bond L)) (u v : Vertex L) :
      sourceCorrelation (graph L) (maskedTanh H (fun _ => currentCoupling w)) u v ≤
        C * Real.exp (-c * supDistance u v) := by
    apply (masked_correlation_le (graph L) H _ u v).trans
    simpa only [tanh_currentCoupling hw] using decay u v
  apply uniform_cavity_tails (graph L) H₁ H₂ _ (h (L := L)) supDistance L radius _ hC hc
    (hd H₁) (hd H₂)
  simp [Vertex,Axis]

theorem torus_uniform_cavity_tails_of_certificate (H₁ H₂ : Finset (Bond L)) (radius : ℕ)
    (hL : 5 ≤ L) {w α : ℝ} {R : ℕ} (hw : 0 < w)
    (hα : 0 < α) (hα1 : α < 1) (hR : 0 < R) (cert : FiniteCertificate L w R α) :
    eventMass (nullPairLaw (graph L) H₁ H₂ (fun _ => currentCoupling w) (h (L := L)))
      (fun AB => (Large (graph L) supDistance radius AB.1 ∨ Large (graph L) supDistance radius AB.2) ∨
        CommonLarge (graph L) supDistance radius H₁ H₂ AB) ≤
      cavityTail L radius α⁻¹ (PaperA.GibbsRegional.isingDecay α R) := by
  have hc := PaperA.GibbsRegional.isingDecay_pos hα hα1 hR
  apply torus_uniform_cavity_tails H₁ H₂ hw (inv_nonneg.mpr hα.le) hc.le radius
  intro u v
  refine (finite_certificate_torus_correlation hL hw.le hα hα1 hR cert
    (fun _ => w) (fun _ => le_rfl) u v).2.trans ?_
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hα.le)
  exact Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr (supDistance_le_distance u v)) (neg_nonpos.mpr hc.le))

end Torus

end
end PaperA.Relay.Current
-/
-- P1 END PaperA.RelayCavityTails

-- P1 SOURCE PaperA.RelayCriticalSeparatedMeans block
/-
module

public import PaperA.IsingStaticBoundaryMarginals

/-! Conditional center means factor the finite Ising two-point function
when their interiors are disjoint and no bond joins them. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.Ising

variable {V E : Type*} [Fintype V] [Fintype E]

def conditionalCenterMean (G : Graph V E) (B : Finset V) (K : E → ℝ)
    (u : ↥B) (out : Bits V) : ℝ :=
  ∑ s : Bits (↥B), spinSign (s u) * exteriorConditionalSpinMass G B K out s

theorem conditionalCenterMean_eq_field (G : Graph V E) (B : Finset V) (K : E → ℝ)
    (u : ↥B) (out : Bits V) :
    conditionalCenterMean G B K u out =
      fieldIsingMagnetization (interiorGraph G B) (fun e => K e.val)
        (exteriorSpinField G B K out) u 1 := by
  unfold conditionalCenterMean fieldIsingMagnetization
  rw [Finset.sum_div]
  apply Finset.sum_congr (by ext s; simp)
  intro s _
  rw [exterior_conditional_eq_field_spin_mass,fieldIsingSpinMass,mul_div_assoc]

private theorem mean_eq_of_boundary_agreement (G : Graph V E) (B : Finset V) (K : E → ℝ)
    (u : ↥B) {out out' : Bits V}
    (hSrc : ∀ e, G.src e ∈ B → G.dst e ∉ B → out (G.dst e) = out' (G.dst e))
    (hDst : ∀ e, G.dst e ∈ B → G.src e ∉ B → out (G.src e) = out' (G.src e)) :
    conditionalCenterMean G B K u out = conditionalCenterMean G B K u out' := by
  rw [conditionalCenterMean_eq_field,conditionalCenterMean_eq_field]
  congr 1
  unfold exteriorSpinField
  apply Finset.sum_congr rfl
  intro e _
  by_cases hs : G.src e ∈ B <;> by_cases hd : G.dst e ∈ B <;>
    simp [crossingFieldContribution,hs,hd,hSrc,hDst]

omit [Fintype V] in
private theorem exterior_config_agrees (B : Finset V) (ξ : ExteriorSpins B)
    (s : Bits (↥B)) {z : V} (hz : z ∉ B) :
    exteriorInteriorSpinEquiv B (ξ,s) z = extendExteriorSpins B ξ z := by
  simp [exteriorInteriorSpinEquiv,fillInteriorSpins,hz]

private theorem sum_weighted_conditional_center (G : Graph V E) (B : Finset V) (K : E → ℝ)
    (u : ↥B) (ξ : ExteriorSpins B) :
    (∑ s : Bits (↥B), spinSign (s u) * isingSpinMass G K (exteriorInteriorSpinEquiv B (ξ,s))) =
      conditionalCenterMean G B K u (extendExteriorSpins B ξ) * exteriorSpinLaw G B K ξ := by
  unfold conditionalCenterMean
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  rw [mul_assoc]
  apply congrArg (fun x => spinSign (s u) * x)
  unfold isingSpinMass exteriorConditionalSpinMass exteriorSpinLaw
  change _ / (∑ t, isingWeight G K t) =
    (isingWeight G K (exteriorInteriorSpinEquiv B (ξ,s)) / exteriorFiberWeight G B K ξ) *
      (exteriorFiberWeight G B K ξ / (∑ t, isingWeight G K t))
  rw [← mul_div_assoc,div_mul_cancel₀ _ (exteriorFiberWeight_pos G B K ξ).ne']

private theorem sum_spin_mass_fiber (G : Graph V E) (B : Finset V) (K : E → ℝ)
    (ξ : ExteriorSpins B) :
    (∑ s : Bits (↥B), isingSpinMass G K (exteriorInteriorSpinEquiv B (ξ,s))) =
      exteriorSpinLaw G B K ξ := by
  unfold isingSpinMass exteriorSpinLaw exteriorFiberWeight
  rw [Finset.sum_div]

/-- Replace a spin by its conditional mean in an expectation weighted by any exterior observable. -/
theorem replace_spin_by_conditional_center (G : Graph V E) (B : Finset V)
    (K : E → ℝ) (u : ↥B) (f : Bits V → ℝ)
    (hf : ∀ ξ : ExteriorSpins B, ∀ s : Bits (↥B),
      f (exteriorInteriorSpinEquiv B (ξ,s)) = f (extendExteriorSpins B ξ)) :
    (∑ σ : Bits V, (spinSign (σ u.val) * f σ) * isingSpinMass G K σ) =
      ∑ σ : Bits V, (conditionalCenterMean G B K u σ * f σ) * isingSpinMass G K σ := by
  rw [← Equiv.sum_comp (exteriorInteriorSpinEquiv B)
      (fun σ => (spinSign (σ u.val) * f σ) * isingSpinMass G K σ),
    ← Equiv.sum_comp (exteriorInteriorSpinEquiv B)
      (fun σ => (conditionalCenterMean G B K u σ * f σ) * isingSpinMass G K σ),
    Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro ξ _
  have hMean (s : Bits (↥B)) :
      conditionalCenterMean G B K u (exteriorInteriorSpinEquiv B (ξ,s)) =
        conditionalCenterMean G B K u (extendExteriorSpins B ξ) :=
    mean_eq_of_boundary_agreement G B K u
      (fun _ _ h => exterior_config_agrees B ξ s h)
      (fun _ _ h => exterior_config_agrees B ξ s h)
  simp_rw [exteriorInteriorSpinEquiv_inside,hf,hMean]
  simp_rw [mul_right_comm _ (f (extendExteriorSpins B ξ)),← Finset.sum_mul]
  rw [sum_weighted_conditional_center,← Finset.mul_sum,sum_spin_mass_fiber]

theorem isingCorrelation_eq_conditional_centers (G : Graph V E) (A B : Finset V)
    (K : E → ℝ) (u : ↥A) (v : ↥B) (hDisj : Disjoint A B)
    (hAB : ∀ e, G.src e ∈ A → G.dst e ∉ B)
    (hBA : ∀ e, G.dst e ∈ A → G.src e ∉ B) :
    isingCorrelation G K u.val v.val =
      ∑ σ : Bits V, (conditionalCenterMean G A K u σ * conditionalCenterMean G B K v σ) *
        isingSpinMass G K σ := by
  rw [← isingBondMarginal_product,spinPairExpectation_isingBondMarginal]
  change (∑ σ : Bits V, (spinSign (σ u.val) * spinSign (σ v.val)) * isingSpinMass G K σ) = _
  rw [replace_spin_by_conditional_center G A K u (fun σ => spinSign (σ v.val))
    (fun ξ s => congrArg spinSign (exterior_config_agrees A ξ s
      (fun h => Finset.disjoint_left.mp hDisj h v.property)))]
  have h := replace_spin_by_conditional_center G B K v (conditionalCenterMean G A K u)
    (fun ξ s => mean_eq_of_boundary_agreement G A K u
      (fun e h _ => exterior_config_agrees B ξ s (hAB e h))
      (fun e h _ => exterior_config_agrees B ξ s (hBA e h)))
  simpa only [mul_comm (spinSign _) (conditionalCenterMean G A K u _),
    mul_comm (conditionalCenterMean G B K v _) (conditionalCenterMean G A K u _)] using h

theorem isingCorrelation_abs_le_of_conditional_centers (G : Graph V E) (A B : Finset V)
    (K : E → ℝ) (u : ↥A) (v : ↥B) (hDisj : Disjoint A B)
    (hAB : ∀ e, G.src e ∈ A → G.dst e ∉ B)
    (hBA : ∀ e, G.dst e ∈ A → G.src e ∉ B)
    {a b : ℝ} (ha : ∀ σ, |conditionalCenterMean G A K u σ| ≤ a)
    (hb : ∀ σ, |conditionalCenterMean G B K v σ| ≤ b) :
    |isingCorrelation G K u.val v.val| ≤ a*b := by
  have hMass (s : Bits V) : 0 ≤ isingSpinMass G K s := by unfold isingSpinMass isingWeight; positivity
  have hSum : (∑ σ : Bits V, isingSpinMass G K σ) = 1 := by
    unfold isingSpinMass
    rw [← Finset.sum_div,div_self]
    have hpos := fieldIsingPartition_pos G K (fun _ => 0) 0
    simpa [fieldIsingPartition,fieldIsingWeight] using hpos.ne'
  rw [isingCorrelation_eq_conditional_centers G A B K u v hDisj hAB hBA]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ σ : Bits V, (a*b) * isingSpinMass G K σ := by
      apply Finset.sum_le_sum
      intro σ _
      rw [abs_mul,abs_mul,abs_of_nonneg (hMass σ)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (ha σ) (hb σ) (abs_nonneg _) ((abs_nonneg _).trans (ha σ))) (hMass σ)
    _ = _ := by rw [← Finset.mul_sum,hSum,mul_one]

end
end PaperA.Ising.StaticWinding





-/
-- P1 END PaperA.RelayCriticalSeparatedMeans

-- P1 SOURCE PaperA.RelayCylinderSweepScale block
/-
module

public import PaperA.RelayLayerRate

/-! The physical transverse section and matching bounds share a single
square-root scale, and the number of cleanup slices fits the layer budget. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical Topology
open Filter PaperA.Relay.Tube

theorem eventually_cylinder_sweep_budget (m : ℕ) {A : ℝ} (hA : 0 < A) :
    ∀ᶠ L : ℕ in atTop, ∀ r g j k : ℕ,
      r ≤ m + logRadius A L + boxEdgeBound (logRadius A L) + 1 →
      (g : ℝ) ≤ Real.sqrt L + 1 →
      j+k+1 ≤ 10*(m + logRadius A L + boxEdgeBound (logRadius A L) + 1) →
      let H : ℕ := max (g + 8*r + 2*((2*r+1)^3*(8*r))) (8*(2*r+1)^3)
      ((H : ℝ) ≤ 3 * Real.sqrt L) ∧ (j+k+1)*(5*H) ≤ L := by
  have conn := eventually_cylinder_cut_bound_le_three_sqrt m hA
  have sectionCap := eventually_lane_transverse_power_le_rpow m 3 hA (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 216)
  have prism := eventually_prism_face_budget m hA (by norm_num : (0 : ℝ) < 150)
  filter_upwards [conn,sectionCap,prism] with L conn sect prism
  intro r g j k rr gg widths H
  let R : ℝ := m + logRadius A L + boxEdgeBound (logRadius A L) + 1
  have Rone : 1 ≤ R := by
    change 1 ≤ (m : ℝ) + logRadius A L + boxEdgeBound (logRadius A L) + 1
    linarith only [show (0 : ℝ) ≤ (m : ℝ) + logRadius A L + boxEdgeBound (logRadius A L) by positivity]
  have rR : (r : ℝ) ≤ R := by dsimp [R]; exact_mod_cast rr
  have sect' : R^3 ≤ (1/216 : ℝ) * Real.sqrt L := by rw [← Real.sqrt_eq_rpow] at sect; exact sect
  have geom : (2*(r : ℝ)+1)^3 ≤ (3*R)^3 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [Rone,rR]) 3
  have sectBound : ((8*(2*r+1)^3 : ℕ) : ℝ) ≤ 3 * Real.sqrt L := by
    push_cast
    nlinarith only [geom,sect',Real.sqrt_nonneg (L : ℝ)]
  have cap : (H : ℝ) ≤ 3 * Real.sqrt L := by
    change ((max (g + 8*r + 2*((2*r+1)^3*(8*r))) (8*(2*r+1)^3) : ℕ) : ℝ) ≤ _
    rw [Nat.cast_max]
    exact max_le (conn r g rr gg) sectBound
  refine ⟨cap,?_⟩
  have widthR : ((j+k+1 : ℕ) : ℝ) ≤ 10*R := by dsimp [R]; exact_mod_cast widths
  push_cast at widthR
  have fit : (((j+k+1)*(5*H) : ℕ) : ℝ) ≤ L := by
    push_cast
    calc
      _ ≤ (10*R)*(5*(3*Real.sqrt L)) := by
        exact mul_le_mul widthR (mul_le_mul_of_nonneg_left cap (by norm_num : (0 : ℝ) ≤ 5))
          (show (0 : ℝ) ≤ 5 * H by positivity) (show (0 : ℝ) ≤ 10 * R by positivity)
      _ = 150*Real.sqrt L*R := by ring
      _ ≤ _ := prism
  exact_mod_cast fit

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayCylinderSweepScale

-- P1 SOURCE PaperA.RelayDensityUniform block
/-
module

public import PaperA.RelayFixedSlotDensity

/-! Absorb all six fixed-slot coefficients using the actual nucleation and
relay type probabilities. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical
open PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Cubical PaperA.FiniteBadEvents
open PaperA.Relay.Current PaperA.Relay.Marked PaperA.Relay.Exchange PaperA.Relay.Density

variable {L : ℕ} [NeZero L]

def slotDensityCap (C κ c W N : ℝ) : ℝ := (C * κ / c ^ 2) * (N / W ^ 4)

theorem slotDensityCap_mono {C κ c W N N' : ℝ} (hC : 0 ≤ C) (hκ : 0 ≤ κ) (bound : N ≤ N') :
    slotDensityCap C κ c W N ≤ slotDensityCap C κ c W N' := by
  unfold slotDensityCap
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right bound (by positivity)) (by positivity)

theorem Lane.stage_denominator_pos (lane : Lane L) {x c U W : ℝ}
    (hx : 0 ≤ x) (hc : 0 < c) (hW : 0 < W) (pairs : lane.PairEstimates x c U W)
    (i : Fin (lane.M + 2)) : 0 < lane.stageDenominator x i := by
  have low : 0 < c * W ^ 2 := by positivity
  have pn := low.trans_le pairs.lowerNucleation
  by_cases ends : i.val = 0 ∨ i.val = lane.M + 1
  · simpa only [Lane.stageDenominator,ends,ite_true] using pn
  · obtain ⟨_,right⟩ := not_or.mp ends
    have pm := low.trans_le (pairs.lowerRelay hx i.val (by have := i.isLt; omega))
    simpa only [Lane.stageDenominator,ends,ite_false] using mul_pos pn pm

theorem Lane.all_slot_coefficients (lane : Lane L) {x C κ c U W : ℝ}
    (hx : 0 ≤ x) (hC : 0 ≤ C) (hκ : 1 ≤ κ) (hc : 0 < c) (hW : 0 < W)
    (pairs : lane.PairEstimates x c U W) :
    let D := slotDensityCap C κ c W (windingPartnerMass L x)
    C ≤ D ∧ C / lane.nucleationMass x ≤ D ∧
      ∀ i : Fin (lane.M + 2), C * κ * lane.scanActiveMass x i / lane.stageDenominator x i ≤ D := by
  intro D
  have κ0 : 0 ≤ κ := zero_le_one.trans hκ
  have low : 0 < c * W ^ 2 := by positivity
  have pn := low.trans_le pairs.lowerNucleation
  have nuc := lane.nucleationMass_le_one hx
  have bridge (m : ℕ) (hm : m ≤ lane.M) :
      C * κ * windingPartnerMass L x / (lane.nucleationMass x * lane.relayMass x m) ≤ D :=
    relay_density_of_pair_mass hC κ0 (windingPartnerMass_nonneg hx) hc hW
      pairs.lowerNucleation (pairs.lowerRelay hx m hm)
  have first : 1 ≤ lane.M := lane.stages_pos
  obtain ⟨endpoints,interior,nucOrClose⟩ := other_slots_le_relay hC hκ pn nuc
    (low.trans_le (pairs.lowerRelay hx 1 first)) (lane.relayMass_le_windingPartnerMass hx 1)
  refine ⟨endpoints.trans (bridge 1 first),interior.trans (bridge 1 first),?_⟩
  intro i
  by_cases ends : i.val = 0 ∨ i.val = lane.M + 1
  · simpa only [Lane.stageDenominator,Lane.scanActiveMass,ends,ite_true,mul_one] using
      nucOrClose.trans (bridge 1 first)
  · obtain ⟨_,right⟩ := not_or.mp ends
    simpa only [Lane.stageDenominator,Lane.scanActiveMass,ends,ite_false] using
      bridge i.val (by have := i.isLt; omega)

theorem Lane.all_slot_density (lane : Lane L) (hL : 5 ≤ L) {τ : ℕ}
    (cut : 4 * τ + 2 < L) (gap : τ + 2 < 3 * lane.b) {w C c U W : ℝ} (hw : 0 < w)
    (hC : 0 ≤ C) (hc : 0 < c) (hW : 0 < W) (budget : ℕ)
    (pairs : lane.PairEstimates (Real.exp (-w)) c U W)
    (norm : 0 < eventMass (tupleLaw (Real.exp (-w))) (lane.densityDomain τ))
    (conditioning : eventMass (tupleLaw (Real.exp (-w))) (lane.typeAt 0) ≤
      C * eventMass (tupleLaw (Real.exp (-w))) (lane.densityDomain τ)) :
    let x := Real.exp (-w)
    let D := slotDensityCap C (Real.exp (2 * w * budget)) c W (windingPartnerMass L x)
    (∀ n ≤ lane.M + 2, ∀ s,
      lane.conditionedFirstMass x τ (lane.run n) s ≤ D * sectorLaw L x s) ∧
    (∀ (i : Fin (lane.M + 2)) (mask : Finset (Bond L) → Finset (Bond L)),
      ScanPrefix lane τ i budget mask → ∀ s,
        lane.conditionedFirstMass x τ (lane.scanAt i mask) s ≤ D * sectorLaw L x s) := by
  intro x D
  have hx : 0 ≤ x := (Real.exp_pos _).le
  have κ : 1 ≤ Real.exp (2 * w * (budget : ℝ)) := Real.one_le_exp_iff.mpr (by positivity)
  obtain ⟨atEnds,atInterior,atScan⟩ := lane.all_slot_coefficients hx hC κ hc hW pairs
  have pn := (show 0 < c * W ^ 2 by positivity).trans_le pairs.lowerNucleation
  constructor
  · intro n bn s
    refine (lane.boundary_density hL cut gap hx n bn s norm conditioning pn).trans
      (mul_le_mul_of_nonneg_right ?_ (sectorLaw_nonneg L hx s))
    by_cases ends : n = 0 ∨ n = lane.M + 2
    · simpa only [ends,ite_true] using atEnds
    · simpa only [ends,ite_false] using atInterior
  · intro i mask scan s
    exact (lane.scan_density hL cut gap hw i scan s norm conditioning
      (lane.stage_denominator_pos hx hc hW pairs i)).trans
        (mul_le_mul_of_nonneg_right (atScan i) (sectorLaw_nonneg L hx s))

theorem Lane.conditioned_density_with_independent_sector {U : Type*} (lane : Lane L)
    {x : ℝ} (τ : ℕ) (T : LaneTuple lane → LaneTuple lane) (s : Finset (Bond L))
    (ν : U → ℝ) (u : U) (hu : 0 ≤ ν u) {D : ℝ}
    (bound : lane.conditionedFirstMass x τ T s ≤ D * sectorLaw L x s) :
    lane.conditionedFirstMass x τ T s * ν u ≤ D * (sectorLaw L x s * ν u) := by
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right bound hu

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayDensityUniform

-- P1 SOURCE PaperA.RelayFKExteriorEvent block
/-
module

public import PaperA.FKExteriorConditioning

/-! Free FK lower comparison after conditioning on any event measurable
outside an embedded subgraph. -/

@[expose] public section
namespace PaperA.FK
noncomputable section
open scoped Classical BigOperators

variable {V E W F : Type*} [Fintype V] [Fintype E] [Fintype W] [Fintype F]
variable {G : Graph V E} {H : Graph W F}

def Graph.Embedding.outsideMask (i : G.Embedding H) (ω : Finset F) : Finset F :=
  ω.filter fun f => f ∉ Set.range i.edge

omit [Fintype V] [Fintype W] [Fintype F] in
theorem Graph.Embedding.agreesOutside_outsideMask_iff (i : G.Embedding H) (ξ ω : Finset F)
    (clean : ∀ f ∈ ξ, f ∉ Set.range i.edge) :
    i.agreesOutside ξ ω ↔ i.outsideMask ω = ξ := by
  constructor
  · intro h
    ext f
    simp only [Graph.Embedding.outsideMask,Finset.mem_filter]
    constructor
    · exact fun ⟨hw,ho⟩ => (h f ho).mp hw
    · exact fun hf => ⟨(h f (clean f hf)).mpr hf,clean f hf⟩
  · intro h f hf
    rw [← h]
    exact ⟨fun hω => Finset.mem_filter.mpr ⟨hω,hf⟩,fun hω => (Finset.mem_filter.mp hω).1⟩

omit [Fintype V] [Fintype W] [Fintype F] in
private theorem clean_outsideMask (i : G.Embedding H) (ω : Finset F) :
    ∀ f ∈ i.outsideMask ω, f ∉ Set.range i.edge :=
  fun _ hf => (Finset.mem_filter.mp hf).2

/-- On every union of exterior fibres, an increasing interior event
occurs with conditional probability at least its free FK probability. -/
theorem graphEvent_restrict_ge_on_exterior_event (i : G.Embedding H) {p : F → ℝ}
    (hp : ∀ f, 0 < p f ∧ p f < 1) (A : Finset F → Prop)
    (external : ∀ ξ ω, i.agreesOutside ξ ω → (A ξ ↔ A ω))
    (B : Finset E → Prop) (hB : ∀ a b, a ⊆ b → B a → B b) :
    graphEvent G (p ∘ i.edge) B * graphEvent H p A ≤
      graphEvent H p (fun ω => A ω ∧ B (i.restrict ω)) := by
  let S := (Finset.univ : Finset (Finset F)).filter
    (fun ξ => (∀ f ∈ ξ, f ∉ Set.range i.edge) ∧ A ξ)
  have by_fibre (D : Finset F → Prop) :
      graphEvent H p (fun ω => A ω ∧ D ω) =
        ∑ ξ ∈ S, graphEvent H p (fun ω => i.agreesOutside ξ ω ∧ D ω) := by
    unfold graphEvent
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro ω _
    have read (ξ : Finset F) (hξ : ξ ∈ S) :
        i.agreesOutside ξ ω ↔ i.outsideMask ω = ξ :=
      i.agreesOutside_outsideMask_iff ξ ω (Finset.mem_filter.mp hξ).2.1
    have test : i.outsideMask ω ∈ S ↔ A ω := by
      have clean := clean_outsideMask i ω
      have agree := (i.agreesOutside_outsideMask_iff (i.outsideMask ω) ω clean).mpr rfl
      rw [show i.outsideMask ω ∈ S ↔
          (∀ f ∈ i.outsideMask ω, f ∉ Set.range i.edge) ∧ A (i.outsideMask ω) by simp only [S,Finset.mem_filter,Finset.mem_univ,true_and]]
      exact ⟨fun h => (external _ _ agree).mp h.2,fun h => ⟨clean,(external _ _ agree).mpr h⟩⟩
    calc
      _ = ∑ ξ ∈ S, if i.outsideMask ω = ξ ∧ D ω then graphLaw H p ω else 0 := by
        by_cases hd : D ω
        · simp only [hd,and_true,Finset.sum_ite_eq,test]
        · simp [hd]
      _ = _ := Finset.sum_congr rfl fun ξ hξ => by
        by_cases h : i.agreesOutside ξ ω
        · have eq := (read ξ hξ).mp h
          simp [h,eq]
        · have neq : i.outsideMask ω ≠ ξ := fun eq => h ((read ξ hξ).mpr eq)
          simp [h,neq]
  have first := by_fibre (fun _ => True)
  simp only [and_true] at first
  rw [first,by_fibre (fun ω => B (i.restrict ω)),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro ξ _
  have bound := graphEvent_restrict_cond_exterior_ge i hp ξ B hB
  have hpUnit : admissible p := fun f => ⟨(hp f).1.le,(hp f).2.le⟩
  let m := graphEvent H p (i.agreesOutside ξ)
  have mn : 0 ≤ m := by
    unfold m graphEvent
    exact Finset.sum_nonneg fun ω _ => ite_nonneg (graphLaw_nonneg H hpUnit _) le_rfl
  change graphEvent G (p ∘ i.edge) B * m ≤ _
  rcases eq_or_lt_of_le mn with hz | hpos
  · rw [← hz,mul_zero]
    unfold graphEvent
    apply Finset.sum_nonneg
    intro ω _
    split
    · exact graphLaw_nonneg H hpUnit _
    · exact le_rfl
  · exact (le_div_iff₀ hpos).mp bound

end
end PaperA.FK



-/
-- P1 END PaperA.RelayFKExteriorEvent

-- P1 SOURCE PaperA.RelayLatticePlusSharpness block
/-
module

public import PaperA.RelayLatticeSharpnessBoxes
public import PaperA.RelayFKSharpnessArm
public import PaperA.RelayLatticeSharpness

/-! The finite-set certificate follows below the critical coupling
defined by the onset of positive plus-boundary magnetization. -/

@[expose] public section
namespace PaperA.Ising.Xi
noncomputable section
open scoped Classical BigOperators NNReal
open Set PaperA.Cubical PaperA.FK PaperA.Ising.FreeLatticeBox PaperA.CompletePauliLift

/-- Couplings whose center magnetization with plus boundary stays
strictly positive over the increasing sequence of nearest-neighbour cubes. -/
def positivePlusCouplings : Set ℝ :=
  {K | ∃ hK : 0 ≤ K, 0 < ⨅ r : ℕ, latticeBoxPlus ⟨K,hK⟩ r}

/-- Critical Ising coupling defined by spontaneous plus magnetization. -/
def plusCriticalCoupling : ℝ := sInf positivePlusCouplings

private def homogeneousFKParameter (K : ℝ) : ℝ := 1 - Real.exp (-2*K)

private theorem homogeneousFKParameter_mono : StrictMono homogeneousFKParameter := by
  intro K J h
  unfold homogeneousFKParameter
  apply sub_lt_sub_left
  exact Real.exp_lt_exp.mpr (by linarith)

private theorem homogeneousFKParameter_lt_one (K : ℝ) : homogeneousFKParameter K < 1 := by
  unfold homogeneousFKParameter
  linarith [Real.exp_pos (-2*K)]

private theorem homogeneousFKParameter_pos {K : ℝ} (hK : 0 < K) : 0 < homogeneousFKParameter K := by
  have h := Real.exp_lt_one_iff.mpr (show -2*K < 0 by linarith)
  unfold homogeneousFKParameter
  linarith

private theorem tanh_positive {K : ℝ} (hK : 0 < K) : 0 < Real.tanh K := by
  rw [Real.tanh_eq]
  exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith)))
    (add_pos (Real.exp_pos _) (Real.exp_pos _))

private theorem fkActivity_parameter (K : ℝ) (hK : 0 < K) :
    fkActivityFromParameter (homogeneousFKParameter K) = Real.tanh K := by
  let x := Real.tanh K
  have paramEq : 2*x/(1+x) = homogeneousFKParameter K := by
    exact fk_parameter_tanh (fun _ : Unit => K) ()
  have hx0 : 0 ≤ x := (tanh_positive hK).le
  have hx1 : x < 1 := Real.tanh_lt_one _
  rw [← paramEq]
  unfold fkActivityFromParameter
  have hn : 1 + x ≠ 0 := by linarith
  have hd : 2-2*x/(1+x) ≠ 0 := by
    apply sub_ne_zero.mpr
    have le : 2*x/(1+x) < 2 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
    exact le.ne'
  field_simp [hn,hd]
  ring

private theorem fkActivity_mono {p q : ℝ} (pq : p ≤ q) (hq : q < 1) :
    fkActivityFromParameter p ≤ fkActivityFromParameter q := by
  unfold fkActivityFromParameter
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith only [pq]

theorem latticeBoxPlus_uniform_pos_of_no_contraction {K : ℝ} (hK : 0 < K)
    (J : ℝ≥0) (higher : K < (J : ℝ)) (absent : ¬LatticeSharpnessInput K) :
    0 < ⨅ r : ℕ, latticeBoxPlus J r := by
  let p₀ := homogeneousFKParameter K
  let p₁ := homogeneousFKParameter (J : ℝ)
  have hlo : 0 < p₀ := homogeneousFKParameter_pos hK
  have hhi : p₁ < 1 := homogeneousFKParameter_lt_one _
  have ordered : p₀ < p₁ := homogeneousFKParameter_mono higher
  have strength : 0 < 1 - Real.exp (-(p₁-p₀)/2) := by
    have e := Real.exp_lt_one_iff.mpr (show -(p₁-p₀)/2 < 0 by linarith)
    linarith
  apply strength.trans_le
  apply le_ciInf
  intro r
  let n := r+1
  let B := boxOuterBoundary n
  let u := center n
  have eligible (t : ℝ) (ht : t ∈ Icc p₀ p₁) (S : Finset (BoxVertex n)) (hu : u ∈ S)
      (apart : Disjoint S B) :
      1 ≤ finiteExitCoefficient (boxGraph n) (fkActivityFromParameter t) S u := by
    have initial : 1 ≤ finiteExitCoefficient (boxGraph n) (Real.tanh K) S u :=
      le_of_not_gt (fun small => absent (latticeSharpnessInput_of_box_exit_lt_one n S hu apart small))
    apply initial.trans
    unfold finiteExitCoefficient
    apply Finset.sum_le_sum
    intro e _
    have ht1 := ht.2.trans_lt hhi
    have hx : Real.tanh K ≤ fkActivityFromParameter t := by
      rw [← fkActivity_parameter K hK]
      exact fkActivity_mono ht.1 ht1
    exact exitWeight_mono (boxGraph n) S (fun _ => (tanh_positive hK).le)
      (fun _ => (fkActivityFromParameter_properties (hlo.le.trans ht.1) ht1).2.1)
      (fun _ => hx) u e
  have arm := fk_reachSet_lower_of_no_contraction_between (boxGraph n) B
    (center_not_mem_boxOuterBoundary (n := n) (by dsimp [n]; omega))
    hlo hhi ordered.le eligible
  have parameter : (fun _ : BoxBond n => p₁) = bondFromActivity (fun _ => Real.tanh (J : ℝ)) := by
    funext e
    simpa only [p₁,homogeneousFKParameter] using (fk_parameter_tanh (fun _ : BoxBond n => (J : ℝ)) e).symm
  rw [parameter] at arm
  exact arm.trans (box_free_arm_le_latticeBoxPlus J r)

/-- Strictly below the plus-magnetization critical coupling, the
manuscript's finite free-set certificate exists. -/
theorem latticeSharpnessInput_of_lt_plusCriticalCoupling {K : ℝ} (hK : 0 < K)
    (cold : K < plusCriticalCoupling) : LatticeSharpnessInput K := by
  by_contra absent
  let J := (K + plusCriticalCoupling)/2
  have higher : K < J := by dsimp [J]; linarith
  have lower : J < plusCriticalCoupling := by dsimp [J]; linarith
  let Q : ℝ≥0 := ⟨J,(hK.trans higher).le⟩
  have mem : J ∈ positivePlusCouplings :=
    ⟨Q.property,latticeBoxPlus_uniform_pos_of_no_contraction hK Q higher absent⟩
  have bounded : BddBelow positivePlusCouplings := ⟨0,fun _ h => h.choose⟩
  exact (not_lt_of_ge (csInf_le bounded mem)) lower

theorem freeLimitSubcriticalDecay_of_lt_plusCriticalCoupling {K : ℝ} (hK : 0 < K)
    (cold : K < plusCriticalCoupling) : FreeLimitSubcriticalDecay (Real.tanh K) :=
  (latticeSharpnessInput_iff_freeLimitSubcriticalDecay hK).mp
    (latticeSharpnessInput_of_lt_plusCriticalCoupling hK cold)

theorem latticeSharpnessInput_of_strict_cold_coupling {w : ℝ} (hw : 0 < w)
    (cold : Real.artanh (Real.exp (-w)) < plusCriticalCoupling) :
    LatticeSharpnessInput (Real.artanh (Real.exp (-w))) := by
  have interval : Real.exp (-w) ∈ Set.Ioo (-1 : ℝ) 1 :=
    ⟨by linarith [Real.exp_pos (-w)],Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hw)⟩
  have zero : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by constructor <;> norm_num
  have hK : 0 < Real.artanh (Real.exp (-w)) := by
    simpa only [Real.artanh_zero] using
      (Real.artanh_lt_artanh_iff zero interval).mpr (Real.exp_pos (-w))
  exact latticeSharpnessInput_of_lt_plusCriticalCoupling hK cold

end
end PaperA.Ising.Xi



-/
-- P1 END PaperA.RelayLatticePlusSharpness

-- P1 SOURCE PaperA.RelayNativeGlobalSlots block
/-
module

public import PaperA.RelayBoxedEndpointGauge

/-! Each global prefix of the concatenated native scan visits the
physical syndrome read by the corresponding fixed-slot bookkeeping map. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus
open PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.Relay.Tube PaperA.Relay.Exchange PaperA.Relay.Density

variable {L : ℕ} [NeZero L]

private theorem scan_endState_append (hL : 5 ≤ L) (s : Syndrome (L := L)) (word rest : Word L) :
    endState hL s (word ++ rest) = endState hL (endState hL s word) rest := by
  induction word generalizing s with
  | nil => rfl
  | cons step word ih =>
    cases step with
    | none => exact ih s
    | some a => exact ih (updateSyndrome hL a s)

private theorem flatMap_take_slot {I A : Type*} (w : I → List A) (d : ℕ)
    (stages : List I) (lengths : ∀ i ∈ stages, (w i).length = d)
    (j n : ℕ) (hj : j < stages.length) (hn : n ≤ d) :
    (stages.flatMap w).take (j*d+n) =
      (stages.take j).flatMap w ++ (w stages[j]).take n := by
  induction j generalizing stages with
  | zero =>
    cases stages with
    | nil => simp at hj
    | cons i rest =>
      rw [Nat.zero_mul,zero_add,List.flatMap_cons,List.take_append_of_le_length (hn.trans_eq (lengths i List.mem_cons_self).symm)]
      rfl
  | succ j ih =>
    cases stages with
    | nil => simp at hj
    | cons i rest =>
      have hd := lengths i List.mem_cons_self
      have tail : j < rest.length := by simpa using hj
      have nsum : (j+1)*d+n = (w i).length + (j*d+n) := by rw [Nat.add_mul,one_mul,hd]; omega
      simp only [nsum,List.flatMap_cons,List.take_append,List.take_succ_cons,List.getElem_cons_succ]
      simp only [Nat.add_sub_cancel_left,List.take_of_length_le (Nat.le_add_right _ _)]
      rw [ih rest (fun k hk => lengths k (List.mem_cons_of_mem _ hk)) tail,List.append_assoc]

theorem stage_native_prefix_eq_bookkeeping (lane : Lane L) (hL : 5 ≤ L) {τ B : ℕ}
    (fits : LaneSweepFits lane τ B) (u : LaneTuple lane) (i : Fin (lane.M+2)) (n : ℕ)
    (kind : PauliKind) (other : PhysicalSector L) (p : physical (edgeBits (lane.run i.val u).1)) :
    let mask := fun X => faceWordMask ((stageFaceWord lane hL i τ (fits.room i) X).take n)
    let w := stageWordOnTuple lane hL fits u i
    let out := (lane.scanAt i mask u).1
    (endState hL (syndromeWithActiveMask kind ⟨edgeBits (lane.run i.val u).1,p⟩ other)
      ((nativeFaceWord hL kind w).take n)).val =
      match kind with
      | .z => (edgeEncoding (edgeBits out),edgeEncoding other.val)
      | .x => (edgeEncoding other.val,edgeEncoding (edgeBits out)) := by
  intro mask w out
  have act := congrArg Prod.fst (lane.scanAt_active i mask u)
  change out = scanDifference (lane.run i.val u).1 (faceWordMask (w.take n)) at act
  have take : (nativeFaceWord hL kind w).take n = nativeFaceWord hL kind (w.take n) := by
    exact List.map_take.symm
  rw [take,nativeFaceWord_endState,←faceWordMask_encoding,act,edgeBits_scanDifference,map_add]
  cases kind <;> simp only [syndromeWithActiveMask,physicalSectorsEquiv,Equiv.coe_fn_mk,Prod.mk_add_mk,add_zero]

theorem lane_native_completed_stages_state (lane : Lane L) (hL : 5 ≤ L) {τ B : ℕ}
    (cut : 4*τ+2 < L) (gap : τ+2 < 3*lane.b) (fits : LaneSweepFits lane τ B)
    {u : LaneTuple lane} (dom : lane.densityDomain τ u) (kind : PauliKind) (other : PhysicalSector L)
    (j : ℕ) (hj : j ≤ lane.M+2)
    (p : physical (edgeBits (lane.run j u).1)) :
    endState hL (syndromeWithActiveMask kind ⟨edgeBits u.1,dom.1.1⟩ other)
      (((List.finRange (lane.M+2)).take j).flatMap
        (fun i => nativeFaceWord hL kind (stageWordOnTuple lane hL fits u i))) =
      syndromeWithActiveMask kind ⟨edgeBits (lane.run j u).1,p⟩ other := by
  induction j with
  | zero => rfl
  | succ j ih =>
    let i : Fin (lane.M+2) := ⟨j,by omega⟩
    have phys := (lane_run_has_types lane hL cut gap u ⟨dom.1,dom.2.1⟩ j (by omega)
      (fun k _ => dom.2.2.1 k)).1.1
    have next : j < (List.finRange (lane.M+2)).length := by rw [List.length_finRange]; omega
    rw [List.take_succ_eq_append_getElem next,List.getElem_finRange,List.flatMap_append,List.flatMap_singleton,
      scan_endState_append,ih (by omega) phys]
    apply Subtype.ext
    have applied := stageWordOnTuple_native_endState lane hL cut gap fits dom i kind
      (syndromeWithActiveMask kind ⟨edgeBits (lane.run j u).1,phys⟩ other)
    change (endState hL _ (nativeFaceWord hL kind (stageWordOnTuple lane hL fits u i))).val = _
    rw [applied]
    cases kind <;> simp only [syndromeWithActiveMask,physicalSectorsEquiv,Equiv.coe_fn_mk,
      Prod.mk_add_mk,add_zero] <;>
      rw [show (lane.run (j+1) u).1 = scanDifference (lane.run j u).1 (laneStageExchangeMask lane u i)
        from lane_run_stage_first lane u i,edgeBits_scanDifference,map_add] <;> rfl

theorem lane_native_global_slot_eq_bookkeeping (lane : Lane L) (hL : 5 ≤ L) {τ B : ℕ}
    (cut : 4*τ+2 < L) (gap : τ+2 < 3*lane.b) (fits : LaneSweepFits lane τ B)
    {u : LaneTuple lane} (dom : lane.densityDomain τ u) (kind : PauliKind) (other : PhysicalSector L)
    (i : Fin (lane.M+2)) (n : ℕ) (hn : n ≤ L^2) :
    let mask := fun X => faceWordMask ((stageFaceWord lane hL i τ (fits.room i) X).take n)
    let out := (lane.scanAt i mask u).1
    (endState hL (syndromeWithActiveMask kind ⟨edgeBits u.1,dom.1.1⟩ other)
      ((laneNativeWord lane hL fits u kind).take (i.val*L^2+n))).val =
      match kind with
      | .z => (edgeEncoding (edgeBits out),edgeEncoding other.val)
      | .x => (edgeEncoding other.val,edgeEncoding (edgeBits out)) := by
  intro mask out
  have phys := (lane_run_has_types lane hL cut gap u ⟨dom.1,dom.2.1⟩ i.val (by omega)
    (fun k _ => dom.2.2.1 k)).1.1
  let stages := List.finRange (lane.M+2)
  let w (k : Fin (lane.M+2)) := nativeFaceWord hL kind (stageWordOnTuple lane hL fits u k)
  have hi : i.val < stages.length := by simp [stages]
  have hidx : stages[i.val] = i := by simp [stages]
  have chunk := flatMap_take_slot w (L^2) stages
    (fun k _ => (stageWordOnTuple_spec lane hL cut gap fits dom k kind).1) i.val n hi hn
  -- Reduce the global prefix to its completed stages and the active stage.
  change (endState hL _ ((stages.flatMap w).take (i.val*L^2+n))).val = _
  rw [chunk,hidx,scan_endState_append]
  rw [lane_native_completed_stages_state lane hL cut gap fits dom kind other i.val (by omega) phys]
  exact stage_native_prefix_eq_bookkeeping lane hL fits u i n kind other phys

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayNativeGlobalSlots

-- P1 SOURCE PaperA.RelayPairCatalogueProduct block
/-
module

public import PaperA.RelayPairDeletion

/-! On disjoint tubes, the admissible pairs are exactly the product of the
two lists of connected even winding supports. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Cubical PaperA.FiniteBadEvents
open PaperA.Relay.Current PaperA.Relay.Marked PaperA.Relay.Exchange

variable {L : ℕ} [NeZero L]

def windingCatalogue (U : Set (Vertex L)) (wind : Bits (Fin 4)) : Finset (Finset (Bond L)) :=
  Finset.univ.filter fun A => Whole (graph L) A A ∧
    (∀ e ∈ A, Inside (graph L) U e) ∧ (incident (graph L)).mulVecLin (edgeBits A) = 0 ∧
      h (edgeBits A) = wind

theorem mem_windingCatalogue {U : Set (Vertex L)} {wind : Bits (Fin 4)} {A : Finset (Bond L)} :
    A ∈ windingCatalogue U wind ↔ Whole (graph L) A A ∧
      (∀ e ∈ A, Inside (graph L) U e) ∧ (incident (graph L)).mulVecLin (edgeBits A) = 0 ∧
        h (edgeBits A) = wind := by
  simp only [windingCatalogue,Finset.mem_filter,Finset.mem_univ,true_and]

def windingWeight (x : ℝ) (U : Set (Vertex L)) (wind : Bits (Fin 4)) : ℝ :=
  ∑ A ∈ windingCatalogue U wind, oneMarkSummand (graph L) (fun _ => x) h A

theorem inside_disjoint_supports {U W : Set (Vertex L)} {A B : Finset (Bond L)}
    (apart : Disjoint U W)
    (a : ∀ e ∈ A, Inside (graph L) U e) (b : ∀ e ∈ B, Inside (graph L) W e) :
    Disjoint A B :=
  Finset.disjoint_left.mpr fun e ha hb => Set.disjoint_left.mp apart (a e ha).1 (b e hb).1

theorem inside_not_adjacent {U W : Set (Vertex L)} {e f : Bond L} (apart : Disjoint U W)
    (a : Inside (graph L) U e) (b : Inside (graph L) W f) : ¬Adjacent (graph L) e f := by
  rintro ⟨v,a',b'⟩
  have ae : v ∈ U := by
    rcases a' with ha | ha
    · exact Set.mem_singleton_iff.mp ha ▸ a.1
    · exact Set.mem_singleton_iff.mp ha ▸ a.2
  have be : v ∈ W := by
    rcases b' with hb | hb
    · exact Set.mem_singleton_iff.mp hb ▸ b.1
    · exact Set.mem_singleton_iff.mp hb ▸ b.2
  exact Set.disjoint_left.mp apart ae be

theorem whole_union_of_inside_disjoint {U W : Set (Vertex L)} {A B : Finset (Bond L)}
    (apart : Disjoint U W) (whole : Whole (graph L) A A)
    (a : ∀ e ∈ A, Inside (graph L) U e) (b : ∀ e ∈ B, Inside (graph L) W e) :
    Whole (graph L) (unionEdges (A,B)) A := by
  refine ⟨whole.nonempty,left_subset_unionEdges (A,B),whole.connected,?_⟩
  intro e he f hf ef
  rcases (mem_unionEdges_iff (A,B) f).mp hf with ha | hb
  · exact ha
  · exact (inside_not_adjacent apart (a e he) (b f hb) ef).elim

set_option maxHeartbeats 600000 in
theorem pairCatalogue_eq_product {U W : Set (Vertex L)} {wind : Bits (Fin 4)}
    (apart : Disjoint U W) :
    pairCatalogue U W wind = (windingCatalogue U wind).product (windingCatalogue W wind) := by
  ext P
  have prodMem : P ∈ (windingCatalogue U wind).product (windingCatalogue W wind) ↔
      P.1 ∈ windingCatalogue U wind ∧ P.2 ∈ windingCatalogue W wind := Finset.mem_product
  simp only [mem_pairCatalogue,prodMem,mem_windingCatalogue]
  have marksEq : markUnion (pairFamily P) = unionEdges P := markUnion_two P.1 P.2
  constructor
  · rintro ⟨fit,cyc,family⟩
    have a := family P.1 (by simp [pairFamily])
    have b := family P.2 (by simp [pairFamily])
    have ba := boundary_of_closed_subset a.subset a.closed cyc.1
    have bb := boundary_of_closed_subset b.subset b.closed cyc.1
    exact ⟨⟨whole_restrict a (fun _ h => h) a.subset,fit.insideLeft,ba,fit.classLeft⟩,
      ⟨whole_restrict b (fun _ h => h) b.subset,fit.insideRight,bb,fit.classRight⟩⟩
  · rintro ⟨⟨wa,ia,ba,ha⟩,⟨wb,ib,bb,hb⟩⟩
    have edgesDisjoint := inside_disjoint_supports apart ia ib
    have nul : NullSubgraph (graph L) h (markUnion (pairFamily P)) := by
      rw [marksEq]
      unfold NullSubgraph
      simp only [edgeBits_disjoint_union edgesDisjoint,map_add,ba,bb,ha,hb,ZModModule.add_self,and_self]
    have a : Whole (graph L) (markUnion (pairFamily P)) P.1 := by
      rw [marksEq]
      exact whole_union_of_inside_disjoint apart wa ia ib
    have b : Whole (graph L) (markUnion (pairFamily P)) P.2 := by
      rw [marksEq,← unionEdges_swap P]
      exact whole_union_of_inside_disjoint apart.symm wb ib ia
    exact ⟨⟨ia,ib,ha,hb⟩,nul,has_pair_marks (P := P) a b⟩

theorem winding_pair_product_sum (x : ℝ) (U W : Set (Vertex L)) (wind : Bits (Fin 4))
    (apart : Disjoint U W) :
    (∑ P ∈ pairCatalogue U W wind, oneMarkSummand (graph L) (fun _ => x) h P.1 *
      oneMarkSummand (graph L) (fun _ => x) h P.2) = windingWeight x U wind * windingWeight x W wind := by
  rw [pairCatalogue_eq_product apart]
  let F (A : Finset (Bond L)) := oneMarkSummand (graph L) (fun _ => x) h A
  calc
    _ = ∑ A ∈ windingCatalogue U wind, ∑ B ∈ windingCatalogue W wind, F A * F B :=
      Finset.sum_product ..
    _ = ∑ A ∈ windingCatalogue U wind, F A * (∑ B ∈ windingCatalogue W wind, F B) := by
      simp only [Finset.mul_sum]
    _ = _ := (Finset.sum_mul ..).symm

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayPairCatalogueProduct

-- P1 SOURCE PaperA.RelayTubeChannelEmbedding block
/-
module

public import PaperA.RelayTubeChannelProbability
public import PaperA.RelayTubeWindingEvent
public import PaperA.IsingStaticCylinderRectangle

/-! Embed the narrow channel in the inner tube without crossing a
torus seam. Its two lane endpoints are joined by the native closing bond. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical Fin.NatCast
open PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Cubical
open PaperA.Cubical.Grid
open PaperA.Ising.Torus PaperA.Ising.StaticWinding PaperA.Ising.FreeLatticeBox
open PaperA.Relay.Current PaperA.Relay.Marked

variable {L : ℕ} [NeZero L]

def tubeChannelOffset (L m : ℕ) (i j : Axis) : ℕ :=
  if j = i then 0 else (L - 2) / 2 - m

omit [NeZero L] in
theorem tubeChannel_fits (i : Axis) {m : ℕ} (width : 2 * m + 1 < L) (j : Axis) :
    tubeChannelOffset L m i j + tubeChannelTop L m i j ≤ cylinderMax L i j := by
  by_cases hj : j = i <;> simp [tubeChannelOffset,tubeChannelTop,cylinderMax,hj]
  all_goals omega

def tubeChannelToCylinder (hL : 5 ≤ L) (i : Axis) (m : ℕ) (width : 2 * m + 1 < L) :
    (rectGraph (tubeChannelTop L m i)).Embedding (cylinderGraph L i) where
  vertex := (rectShiftVertex _ (tubeChannel_fits i width)).trans (cylinderVertexOfRect hL i).toEmbedding
  edge := (rectShiftEdge _ (tubeChannel_fits i width)).trans (nativeCylinderRelabel hL i).edge.toEmbedding
  src_eq e := by
    change (cylinderGraph L i).src (cylinderBondOfRect hL i _) =
      cylinderVertexOfRect hL i (rectShiftVertex _ (tubeChannel_fits i width)
        ((rectGraph (tubeChannelTop L m i)).src e))
    rw [cylinderBondOfRect_src]
    exact congrArg (cylinderVertexOfRect hL i) ((rectEmbedding _ (tubeChannel_fits i width)).src_eq e)
  dst_eq e := by
    change (cylinderGraph L i).dst (cylinderBondOfRect hL i _) =
      cylinderVertexOfRect hL i (rectShiftVertex _ (tubeChannel_fits i width)
        ((rectGraph (tubeChannelTop L m i)).dst e))
    rw [cylinderBondOfRect_dst]
    exact congrArg (cylinderVertexOfRect hL i) ((rectEmbedding _ (tubeChannel_fits i width)).dst_eq e)

theorem tubeChannel_vertex_inside (hL : 5 ≤ L) (i : Axis) (m : ℕ) (width : 2 * m + 1 < L)
    (u : RectVertex (tubeChannelTop L m i)) :
    ((tubeChannelToCylinder hL i m width).vertex u).val ∈ tube i m (cylinderRoot (L := L) i).val := by
  intro j hj
  let mid := (L - 2) / 2
  let a := (cylinderRoot (L := L) i).val j
  let b := ((tubeChannelToCylinder hL i m width).vertex u).val j
  have mk : m ≤ mid := by dsimp [mid]; omega
  have av : a.val = mid := (cylinderEndpoints_transverse_value (L := L) i j hj).1
  have bv : b.val = (u j).val + (mid - m) := by
    change (u j).val + tubeChannelOffset L m i j = _
    simp only [tubeChannelOffset,hj,ite_false,mid]
  have size : (u j).val ≤ 2 * m := by
    have v := Nat.lt_succ_iff.mp (u j).isLt
    simpa only [tubeChannelTop,hj,ite_false] using v
  have aEq : a = (mid : Fin L) := by
    apply Fin.ext
    rw [av,Fin.val_natCast,Nat.mod_eq_of_lt (by dsimp [mid]; omega)]
  have bEq : b = (((u j).val + (mid - m) : ℕ) : Fin L) := by
    apply Fin.ext
    rw [bv,Fin.val_natCast,Nat.mod_eq_of_lt (by dsimp [mid] at mk ⊢; omega)]
  apply (coordDistance_le_iff_offset a b (by omega : 2 * m < L)).mpr
  rw [aEq,bEq,← Arc.cast_diff mk,Nat.cast_add,add_sub_cancel_right,Fin.val_natCast]
  exact (Nat.mod_le _ _).trans size

theorem tubeChannel_vertex_lane (hL : 5 ≤ L) (i : Axis) (m : ℕ) (width : 2 * m + 1 < L)
    (k : ℕ) (hk : k ≤ L - 1) :
    (tubeChannelToCylinder hL i m width).vertex (tubeChannelLane L m i k hk) =
      cylinderVertexOfRect hL i (cylinderRectLane i k hk) := by
  change cylinderVertexOfRect hL i (rectShiftVertex _ (tubeChannel_fits i width) _) = _
  apply congrArg (cylinderVertexOfRect hL i)
  funext j
  apply Fin.ext
  change (tubeChannelLane L m i k hk j).val + tubeChannelOffset L m i j = (cylinderRectLane i k hk j).val
  by_cases hj : j = i <;> simp only [tubeChannelLane,tubeChannelOffset,cylinderRectLane,hj,ite_true,ite_false,add_zero]
  omega

theorem tubeChannel_start_eq (hL : 5 ≤ L) (i : Axis) (m : ℕ) (width : 2 * m + 1 < L) :
    (tubeChannelToCylinder hL i m width).vertex (tubeChannelLane L m i 0 (Nat.zero_le _)) = cylinderRoot i := by
  rw [tubeChannel_vertex_lane]
  apply Subtype.ext
  funext j
  apply Fin.ext
  by_cases hj : j = i
  · subst j
    simp [cylinderVertexOfRect,cylinderRectLane,cylinderRoot_axis]
  · change (cylinderRectLane i 0 (Nat.zero_le _) j).val = ((cylinderRoot (L := L) i).val j).val
    rw [(cylinderEndpoints_transverse_value (L := L) i j hj).1]
    simp [cylinderRectLane,hj]

theorem tubeChannel_finish_eq (hL : 5 ≤ L) (i : Axis) (m : ℕ) (width : 2 * m + 1 < L) :
    (tubeChannelToCylinder hL i m width).vertex (tubeChannelLane L m i (L - 1) le_rfl) = cylinderEnd i := by
  rw [tubeChannel_vertex_lane]
  apply Subtype.ext
  funext j
  apply Fin.ext
  by_cases hj : j = i
  · subst j
    change (cylinderRectLane i (L - 1) le_rfl i).val = ((cylinderEnd (L := L) i).val i).val
    simp [cylinderRectLane,cylinderEnd_axis_value]
  · change (cylinderRectLane i (L - 1) le_rfl j).val = ((cylinderEnd (L := L) i).val j).val
    rw [(cylinderEndpoints_transverse_value (L := L) i j hj).2]
    simp [cylinderRectLane,hj]

def tubeChannelToInner (hL : 5 ≤ L) (i : Axis) (m : ℕ) (width : 2 * m + 1 < L) :
    (rectGraph (tubeChannelTop L m i)).Embedding
      (innerTubeGraph i m (cylinderRoot (L := L) i).val) where
  vertex :=
    ⟨fun u => ⟨((tubeChannelToCylinder hL i m width).vertex u).val,tubeChannel_vertex_inside hL i m width u⟩,
      fun _ _ eq => (tubeChannelToCylinder hL i m width).vertex.injective
        (Subtype.ext (congrArg (fun v : TubeVertex i m (cylinderRoot (L := L) i).val => v.val) eq))⟩
  edge :=
    ⟨fun e => ⟨((tubeChannelToCylinder hL i m width).edge e).val,by
      constructor
      · change ((cylinderGraph L i).src ((tubeChannelToCylinder hL i m width).edge e)).val ∈ _
        rw [(tubeChannelToCylinder hL i m width).src_eq]
        exact tubeChannel_vertex_inside hL i m width _
      · change ((cylinderGraph L i).dst ((tubeChannelToCylinder hL i m width).edge e)).val ∈ _
        rw [(tubeChannelToCylinder hL i m width).dst_eq]
        exact tubeChannel_vertex_inside hL i m width _⟩,
      fun _ _ eq => (tubeChannelToCylinder hL i m width).edge.injective
        (Subtype.ext (congrArg (fun b : TubeBond i m (cylinderRoot (L := L) i).val => b.val) eq))⟩
  src_eq e := by
    apply Subtype.ext
    exact congrArg (fun v : CylinderVertex L i => v.val) ((tubeChannelToCylinder hL i m width).src_eq e)
  dst_eq e := by
    apply Subtype.ext
    exact congrArg (fun v : CylinderVertex L i => v.val) ((tubeChannelToCylinder hL i m width).dst_eq e)

def tubeChannelClosing (hL : 5 ≤ L) (i : Axis) (m : ℕ) (width : 2 * m + 1 < L) :
    TubeBond i m (cylinderRoot (L := L) i).val := by
  refine ⟨cylinderClosingBond hL i,?_⟩
  constructor
  · rw [cylinderClosingBond_src]
    have inside := tubeChannel_vertex_inside hL i m width (tubeChannelLane L m i 0 (Nat.zero_le _))
    rwa [tubeChannel_start_eq] at inside
  · rw [cylinderClosingBond_dst]
    have inside := tubeChannel_vertex_inside hL i m width (tubeChannelLane L m i (L - 1) le_rfl)
    rwa [tubeChannel_finish_eq] at inside

theorem tubeChannelClosing_outside (hL : 5 ≤ L) (i : Axis) (m : ℕ) (width : 2 * m + 1 < L) :
    tubeChannelClosing hL i m width ∉ Set.range (tubeChannelToInner hL i m width).edge := by
  rintro ⟨b,eq⟩
  exact cylinderClosingBond_outside hL i
    ⟨(tubeChannelToCylinder hL i m width).edge b,congrArg Subtype.val eq⟩

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayTubeChannelEmbedding

-- P1 SOURCE PaperA.RelayTubeExteriorEscape block
/-
module

public import PaperA.RelayColdScale

/-! A path leaving the expanded tube has a suffix starting in the inner
tube and using only exterior bonds. Its FK probability has the diameter
tail of the two-point estimate. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus PaperA.Cubical
open PaperA.FiniteBadEvents PaperA.Relay.Current PaperA.Relay.Marked

section Finite
variable {V E : Type*}

def exteriorSupport (G : Graph V E) (U : Set V) (P : Finset E) : Finset E :=
  P.filter fun e => ¬Inside G U e

theorem exists_exterior_suffix {G : Graph V E} {U : Set V} {P : Finset E} {u v : V}
    (start : u ∈ U) (path : Reach G P u v) (finish : v ∉ U) :
    ∃ a ∈ U, Reach G (exteriorSupport G U P) a v := by
  induction path with
  | refl => exact (finish start).elim
  | @tail a b path step ih =>
    have last : Step G (exteriorSupport G U P) a b := by
      obtain ⟨e,he,ends⟩ := step
      refine ⟨e,Finset.mem_filter.mpr ⟨he,?_⟩,ends⟩
      intro inside
      exact finish (ends.elim (fun h => h.2 ▸ inside.2) (fun h => h.1 ▸ inside.1))
    by_cases ha : a ∈ U
    · exact ⟨a,ha,Relation.ReflTransGen.single last⟩
    · obtain ⟨z,hz,hpath⟩ := ih ha
      exact ⟨z,hz,hpath.tail last⟩

end Finite

variable {L : ℕ} [NeZero L]

omit [NeZero L] in
theorem tube_subset_expanded (i : Axis) (m r : ℕ) (a : Vertex L) :
    tube i m a ⊆ tube i (m + r) a := by
  intro u hu d hd
  exact (hu d hd).trans (Nat.le_add_right _ _)

theorem tube_exit_distance (i : Axis) {m r : ℕ} {a u v : Vertex L}
    (hu : u ∈ tube i m a) (hv : v ∉ tube i (m + r) a) : r ≤ supDistance u v := by
  change ¬∀ d : Axis, d ≠ i → coordDistance (a d) (v d) ≤ m + r at hv
  push Not at hv
  obtain ⟨d,hd,far⟩ := hv
  have near := hu d hd
  have tri := coordDistance_triangle (a d) (u d) (v d)
  have bound : r ≤ coordDistance (u d) (v d) := by omega
  exact bound.trans (Finset.le_sup (f := fun j : Axis => coordDistance (u j) (v j)) (Finset.mem_univ d))

def tubeExteriorEscape (i : Axis) (m r : ℕ) (a : Vertex L) (P : Finset (Bond L)) : Prop :=
  ∃ u ∈ tube i m a, ∃ v ∉ tube i (m + r) a,
    Reach (graph L) (exteriorSupport (graph L) (tube i m a) P) u v

theorem tubeExteriorEscape_of_reach {i : Axis} {m r : ℕ} {a u v : Vertex L} {P : Finset (Bond L)}
    (hu : u ∈ tube i m a) (hv : v ∉ tube i (m + r) a)
    (path : Reach (graph L) P u v) : tubeExteriorEscape i m r a P := by
  have hout : v ∉ tube i m a := fun h => hv (tube_subset_expanded i m r a h)
  obtain ⟨z,hz,exterior⟩ := exists_exterior_suffix hu path hout
  exact ⟨z,hz,v,hv,exterior⟩

theorem tubeExteriorEscape_mass_le (x : ℝ) (hx : 0 ≤ x) (hx₁ : x ≤ 1) {C c : ℝ}
    (hC : 0 ≤ C) (hc : 0 ≤ c) (i : Axis) (m r : ℕ) (a : Vertex L)
    (decay : ∀ u v : Vertex L, sourceCorrelation (graph L) (fun _ => x) u v ≤
      C * Real.exp (-c * supDistance u v)) :
    graphEvent (graph L) (bondFromActivity (fun _ => x)) (tubeExteriorEscape i m r a) ≤
      C * (L : ℝ) ^ 8 * Real.exp (-c * r) := by
  let p := bondFromActivity (fun _ : Bond L => x)
  let μ := graphLaw (graph L) p
  have hp := bondFromActivity_mem (fun _ : Bond L => x) (fun _ => ⟨hx,hx₁⟩)
  have dominated : eventMass μ (tubeExteriorEscape i m r a) ≤
      eventMass μ (Large (graph L) supDistance r) := by
    apply eventMass_mono (graphLaw_nonneg _ hp)
    rintro P ⟨u,hu,v,hv,path⟩
    exact ⟨u,v,tube_exit_distance i hu hv,reach_mono _ (Finset.filter_subset _ _) path⟩
  have cap (u v : Vertex L) (sep : r ≤ supDistance u v) :
      eventMass μ (fun P => Reach (graph L) P u v) ≤ C * Real.exp (-c * r) := by
    have g := sourceCorrelation_eq_fk_connected (graph L) (fun _ => x) (fun _ => ⟨hx,hx₁⟩) u v
    change sourceCorrelation (graph L) (fun _ => x) u v =
      eventMass μ (fun P => Reach (graph L) P u v) at g
    rw [← g]
    exact (decay u v).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr sep) (neg_nonpos.mpr hc))) hC)
  have bound := far_pair_event_le μ (graphLaw_nonneg _ hp) supDistance r
    (fun u v P => Reach (graph L) P u v) _ (mul_nonneg hC (Real.exp_pos _).le) cap
  have vertices : Fintype.card (Vertex L) = L ^ 4 := by simp [Vertex,Axis]
  rw [vertices,Nat.cast_pow,← pow_mul] at bound
  calc
    _ ≤ _ := dominated.trans bound
    _ = _ := by ring

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayTubeExteriorEscape

-- P1 SOURCE PaperA.RelayTubeRate block
/-
module

public import PaperA.RelayTubeChannelWinding
public import PaperA.RelayWindingWeightTranslation
public import PaperA.IsingStaticNativeRate

/-! Appendix U's winding weight lower bound at the free axial mass.
The seam-free channel uses O(m+n) straight bonds in addition to the
fixed free-box blocks, affecting only the positive prefactor. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical Topology
open Filter PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Cubical
open PaperA.Ising.StaticWinding PaperA.Ising.Xi PaperA.Relay.Current

def tubeFreeAxialData {x : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1) (i : Axis) : FreeAxialData where
  g := (nativeFreeAxialData hx hx₁).g
  t := axisBoxConnection x i
  g_pos := (nativeFreeAxialData hx hx₁).g_pos
  g_le_one := (nativeFreeAxialData hx hx₁).g_le_one
  association := (nativeFreeAxialData hx hx₁).association
  t_pos n m _ _ := (pow_pos hx n).trans_le (axisBoxConnection_ge_power hx.le hx₁ i n m)
  t_le_g n m _ _ := (axisBoxConnection_le_freeLimit hx.le hx₁ i n m).trans_eq
    (by simpa only [nativeFreeAxialData,Int.natAbs_natCast] using
      freeLimitCorrelation_change_axis hx.le hx₁ i (n : ℤ))
  t_limit n _ := by
    have h := axisBoxConnection_tendsto_freeLimit hx.le hx₁ i n
    rw [freeLimitCorrelation_change_axis hx.le hx₁ i (n : ℤ),Int.natAbs_natCast] at h
    exact h

theorem exists_tube_axis_box_near_mass {x : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1) (i : Axis)
    {α : ℝ} (hα : 0 < α) :
    0 ≤ nativeAxialMass hx hx₁ ∧
      ∃ (n m : ℕ), 0 < n ∧ 0 < m ∧
        Real.exp (-(nativeAxialMass hx hx₁ + α) * n) ≤ axisBoxConnection x i n m := by
  let D := tubeFreeAxialData hx hx₁ i
  let β := nativeAxialMass hx hx₁ + α
  have eq : nativeAxialMass hx hx₁ = sInf (finiteBoxCosts D.t) := axialMass_eq_inf_finite_box_cost D
  have nonempty : (finiteBoxCosts D.t).Nonempty :=
    ⟨_,1,1,Nat.one_pos,Nat.one_pos,rfl⟩
  have nonneg : 0 ≤ nativeAxialMass hx hx₁ := by
    rw [eq]
    apply le_csInf nonempty
    rintro a ⟨n,m,hn,hm,rfl⟩
    exact div_nonneg
      (neg_nonneg.mpr (Real.log_nonpos (D.t_pos n m hn hm).le ((D.t_le_g n m hn hm).trans (D.g_le_one n))))
      (Nat.cast_nonneg _)
  have chosen : ∃ t ∈ finiteBoxCosts D.t, t < β := by
    by_contra absent
    have lower : β ≤ sInf (finiteBoxCosts D.t) := le_csInf nonempty
      (fun t ht => le_of_not_gt (fun yes => absent ⟨t,ht,yes⟩))
    rw [← eq] at lower
    exact (not_lt_of_ge lower) (lt_add_of_pos_right _ hα)
  obtain ⟨_,⟨n,m,hn,hm,rfl⟩,high⟩ := chosen
  have rn : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have log := (div_lt_iff₀ rn).mp high
  refine ⟨nonneg,n,m,hn,hm,?_⟩
  have hz := Real.exp_log (D.t_pos n m hn hm)
  change Real.exp (-β * n) ≤ D.t n m
  rw [← hz]
  exact Real.exp_le_exp.mpr (by linarith only [log])

variable {L : ℕ} [NeZero L]

set_option maxHeartbeats 800000 in
theorem windingWeight_ge_axis_boxes (hL : 5 ≤ L) {x C c β : ℝ}
    (hx : 0 < x) (hx₁ : x < 1) (hC : 0 ≤ C) (hc : 0 ≤ c) (hβ : 0 ≤ β)
    (i : Axis) (m r n : ℕ) (a : Vertex L) (hn : 0 < n)
    (fit : 2 * m + n + 1 ≤ L) (width : 2 * (m + r) + 1 < L)
    (decay : ∀ u v : Vertex L, sourceCorrelation (graph L) (fun _ => x) u v ≤
      C * Real.exp (-c * supDistance u v))
    (small : C * (L : ℝ) ^ 8 * Real.exp (-c * r) ≤ 1 / 2)
    (box : Real.exp (-β * n) ≤ axisBoxConnection x i n m) :
    (x ^ (2 * m + n + 1) / 64) * Real.exp (-β * L) ≤
      windingWeight x (tube i (m + r) a) (Pi.single i 1) := by
  let root := (cylinderRoot (L := L) i).val
  let p : ℝ := 2 * x / (1 + x)
  let δ := C * (L : ℝ) ^ 8 * Real.exp (-c * r)
  let P := graphEvent (innerTubeGraph i m root) (fun _ => p) (innerTubeWinding i m root)
  let k := (L - 1 - 2 * m) / n
  let q := (L - 1 - 2 * m) % n
  let t := axisBoxConnection x i n m
  have bounded : (1 - δ) * P / 32 ≤ windingWeight x (tube i (m + r) root) (Pi.single i 1) :=
    windingWeight_ge_innerTube_event hL hx hx₁ hC hc i m r root width decay
  have narrow : 2 * m + 1 < L := by omega
  have joined : x * (x ^ (2 * m + q) * t ^ k) ≤ P :=
    (mul_le_mul_of_nonneg_left (tube_channel_connection_stitch hx.le hx₁.le L m i n fit) hx.le).trans
      (innerTube_winding_mass_ge_channel hL hx.le hx₁.le i m narrow)
  have divFit : k * n ≤ L := (Nat.div_mul_le_self (L - 1 - 2 * m) n).trans (by omega)
  have expFit : Real.exp (-β * L) ≤ t ^ k := by
    calc
      _ ≤ Real.exp ((k : ℝ) * (-β * n)) := by
        apply Real.exp_le_exp.mpr
        have le := mul_le_mul_of_nonpos_left
          (show (k : ℝ) * n ≤ L by exact_mod_cast divFit) (neg_nonpos.mpr hβ)
        linarith only [show (-β) * ((k : ℝ) * n) = k * (-β * n) by ring,le]
      _ = Real.exp (-β * n) ^ k := Real.exp_nat_mul ..
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le box _
  have power : x ^ (2 * m + n + 1) ≤ x * x ^ (2 * m + q) := by
    have qlt : q < n := Nat.mod_lt _ hn
    have le := pow_le_pow_of_le_one hx.le hx₁.le (show 2 * m + q + 1 ≤ 2 * m + n + 1 by omega)
    exact le.trans_eq (by rw [pow_succ,mul_comm])
  have lowP : x ^ (2 * m + n + 1) * Real.exp (-β * L) ≤ P := by
    apply le_trans _ joined
    rw [← mul_assoc]
    exact mul_le_mul power expFit (Real.exp_pos _).le (mul_nonneg hx.le (pow_nonneg hx.le _))
  have lo : (x ^ (2 * m + n + 1) / 64) * Real.exp (-β * L) ≤ (1 - δ) * P / 32 := by
    have prod := mul_le_mul (show (1 / 2 : ℝ) ≤ 1 - δ by linarith only [small]) lowP
      (by positivity) (by linarith only [small] : 0 ≤ 1 - δ)
    linarith only [prod]
  exact (lo.trans bounded).trans_eq (windingWeight_axis_independent hL x i (m + r) root a (Pi.single i 1))

set_option maxHeartbeats 900000 in
theorem relay_tube_weight_eventually_of_free_limit {w : ℝ} (hw : 0 < w)
    (freeDecay : FreeLimitSubcriticalDecay (Real.exp (-w))) (i : Axis) {α : ℝ} (hα : 0 < α) :
    let x := Real.exp (-w)
    let τ := nativeAxialMass (Real.exp_pos (-w)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le))
    ∃ (m : ℕ), 0 < m ∧ ∃ A > (0 : ℝ), ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∃ k > (0 : ℝ),
      40 < c * A ∧ ∀ᶠ L : ℕ in atTop, ∀ [NeZero L],
        ColdScale L m w C c A ∧ ∀ a : Vertex L,
          k * Real.exp (-(τ + α) * L) ≤ windingWeight x (tube i (m + logRadius A L) a) (Pi.single i 1) := by
  intro x τ
  have hx : 0 < x := Real.exp_pos _
  have hx₁ : x < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hw)
  obtain ⟨massNonneg,n,m,hn,hm,box⟩ := exists_tube_axis_box_near_mass hx hx₁.le i hα
  obtain ⟨C,c,A,hC,hc,hA,fast,scale⟩ := eventually_cold_scale_of_free_limit m hw freeDecay
  refine ⟨m,hm,A,hA,C,hC,c,hc,x ^ (2 * m + n + 1) / 64,by positivity,fast,?_⟩
  filter_upwards [scale,eventually_ge_atTop (2 * m + n + 1)] with L getScale fit
  intro _
  have use := getScale
  refine ⟨use,?_⟩
  intro a
  have hL := use.sizes.torus
  have width : 2 * (m + logRadius A L) + 1 < L := by
    have h := use.sizes.park_room
    omega
  have small : C * (L : ℝ) ^ 8 * Real.exp (-c * logRadius A L) ≤ 1 / 2 := by
    have h := use.tail_small
    unfold individualTail at h
    linarith only [h]
  exact windingWeight_ge_axis_boxes hL hx hx₁ hC.le hc.le (add_nonneg massNonneg hα.le) i m
    (logRadius A L) n a hn fit width use.homogeneous_decay small box

theorem relay_tube_weight_eventually_of_seven_activity_lt_one {w : ℝ} (hw : 0 < w)
    (small : 7 * Real.exp (-w) < 1) (i : Axis) {α : ℝ} (hα : 0 < α) :
    let x := Real.exp (-w)
    let τ := nativeAxialMass (Real.exp_pos (-w)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le))
    ∃ (m : ℕ), 0 < m ∧ ∃ A > (0 : ℝ), ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∃ k > (0 : ℝ),
      40 < c * A ∧ ∀ᶠ L : ℕ in atTop, ∀ [NeZero L],
        ColdScale L m w C c A ∧ ∀ a : Vertex L,
          k * Real.exp (-(τ + α) * L) ≤ windingWeight x (tube i (m + logRadius A L) a) (Pi.single i 1) :=
  relay_tube_weight_eventually_of_free_limit hw
    (freeLimitSubcriticalDecay_of_seven_activity_lt_one (Real.exp_pos _) small) i hα

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayTubeRate

-- P1 SOURCE PaperA.RelayTubeWindingWitness block
/-
module

public import PaperA.RelayTubeWholeMark
public import PaperA.RelayTubeExteriorEscape
public import PaperA.RelayWholeDecomposition

/-! When there is no exterior escape, a winding cycle inside the inner
tube induces a nonzero binary functional on the FK cycle space. The
odd fibres contain an actual whole winding component of the outer tube. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators Fin.NatCast
open PaperA.FK PaperA.FK.Torus PaperA.FK.Torus.IsingGeometry
open PaperA.Ising PaperA.Ising.Torus PaperA.Cubical
open PaperA.Relay.Current PaperA.Relay.Marked PaperA.Relay.Exchange

section Restriction
variable {E : Type*}

def keepBits (T : Finset E) : Bits E →ₗ[Bit] Bits E :=
  LinearMap.pi fun e => if e ∈ T then LinearMap.proj e else 0

theorem keepBits_value (T : Finset E) (x : Bits E) (e : E) :
    keepBits T x e = if e ∈ T then x e else 0 := by
  by_cases h : e ∈ T <;> simp [keepBits,h]

theorem keepBits_eq_edgeBits [Fintype E] (T : Finset E) (x : Bits E) :
    keepBits T x = edgeBits (T.filter fun e => x e ≠ 0) := by
  funext e
  rw [keepBits_value]
  change (if e ∈ T then x e else 0) = if e ∈ T.filter (fun f => x f ≠ 0) then 1 else 0
  by_cases ht : e ∈ T
  · rw [ite_eq_left ht]
    by_cases zero : x e = 0
    · have absent : e ∉ T.filter (fun f => x f ≠ 0) := fun mem => (Finset.mem_filter.mp mem).2 zero
      rw [ite_eq_right absent, zero]
    · rw [ite_eq_left (Finset.mem_filter.mpr ⟨ht,zero⟩)]
      exact (show ∀ z : Bit, z ≠ 0 → z = 1 by decide) _ zero
  · have absent : e ∉ T.filter (fun f => x f ≠ 0) := fun mem => ht (Finset.mem_filter.mp mem).1
    rw [ite_eq_right ht,ite_eq_right absent]

end Restriction

variable {L : ℕ} [NeZero L]

theorem winding_transverse_zero_of_inside (hL : 5 ≤ L) {i j : Axis} (ne : j ≠ i)
    {r : ℕ} (width : 2 * r + 1 < L) {a : Vertex L} {D : Finset (Bond L)}
    (inside : ∀ e ∈ D, Inside (graph L) (tube i r a) e)
    (even : (incident (graph L)).mulVecLin (edgeBits D) = 0) :
    h (edgeBits D) j = 0 := by
  let k := a j + ((r + 1 : ℕ) : Fin L)
  have gap : coordDistance (a j) k = r + 1 :=
    coordDistance_forward (a j) (by omega)
  have noCut (e : Bond L) (he : e ∈ D) : ¬crossesLayer j k e := by
    intro cut
    have endpoints := inside e he
    have anchor := bondAnchor_is_endpoint hL e
    have member : (bondAnchor e).2 ∈ tube i r a := by
      rcases anchor with src | dst
      · exact Set.mem_singleton_iff.mp src ▸ endpoints.1
      · exact Set.mem_singleton_iff.mp dst ▸ endpoints.2
    have max := member j ne
    rw [cut.2,gap] at max
    omega
  rw [winding_eq_layerFlux hL,layerFlux_constant hL j D even (-1) k,layerFlux]
  exact Finset.sum_eq_zero fun e he => ite_eq_right (noCut e he)

theorem touching_tube_contained_of_no_escape {i : Axis} {m r : ℕ} {a : Vertex L}
    {P : Finset (Bond L)} (safe : ¬tubeExteriorEscape i m r a P)
    {e : Bond L} (he : e ∈ touching (graph L) P (tube i m a)) :
    Inside (graph L) (tube i (m + r) a) e := by
  have noHit : ¬Hits (graph L) (tube i (m + r) a)ᶜ e :=
    touching_endpoints (fun _ hu _ path bad => safe (tubeExteriorEscape_of_reach hu bad path)) he
  exact ⟨not_not.mp (fun hn => noHit (.inl hn)),not_not.mp (fun hn => noHit (.inr hn))⟩

set_option maxHeartbeats 900000 in
theorem tube_winding_half_fibre (hL : 5 ≤ L) {i : Axis} {m r : ℕ} {a : Vertex L}
    (width : 2 * (m + r) + 1 < L) {P : Finset (Bond L)}
    (safe : ¬tubeExteriorEscape i m r a P) (u : cycles (graph L) P)
    (inner : ∀ e ∈ edgeSupport u.val, Inside (graph L) (tube i m a) e) (winds : h u.val i = 1) :
    ∃ (H₀ : cycles (graph L) P →ₗ[Bit] Bit), H₀ u = 1 ∧
      ∀ s : cycles (graph L) P, H₀ s = 1 → tubeHasWinding i (m + r) a (edgeSupport s.val) := by
  let T := touching (graph L) P (tube i m a)
  let wind : Bits (Bond L) →ₗ[Bit] Bit := (LinearMap.proj i).comp h
  let H₀ := wind.comp ((keepBits T).comp (cycles (graph L) P).subtype)
  have support (s : cycles (graph L) P) : edgeSupport s.val ⊆ P := by
    intro e he
    by_contra absent
    exact mem_edgeSupport.mp he (s.property.2 e absent)
  have eval (s : cycles (graph L) P) : H₀ s =
      wind (edgeBits (T.filter fun e => s.val e ≠ 0)) := by
    change wind (keepBits T s.val) = _
    rw [keepBits_eq_edgeBits]
  have ukeep : keepBits T u.val = u.val := by
    funext e
    rw [keepBits_value]
    by_cases nonzero : u.val e ≠ 0
    · have he := mem_edgeSupport.mpr nonzero
      rw [ite_eq_left (mem_touching_of_hits (support u he) (inner e he).hits)]
    · rw [not_not.mp nonzero,ite_self]
  refine ⟨H₀,?_,?_⟩
  · change wind (keepBits T u.val) = 1
    rw [ukeep]
    exact winds
  intro s odd
  let X := edgeSupport s.val
  let D := T.filter fun e => s.val e ≠ 0
  have dSub : D ⊆ X := fun e he => mem_edgeSupport.mpr (Finset.mem_filter.mp he).2
  have dClosed (e : Bond L) (he : e ∈ D) (f : Bond L) (hf : f ∈ X)
      (adj : Adjacent (graph L) e f) : f ∈ D :=
    Finset.mem_filter.mpr ⟨touching_closed (Finset.mem_filter.mp he).1 (support s hf) adj,mem_edgeSupport.mp hf⟩
  have nonzero : wind (edgeBits D) ≠ 0 := by rw [← eval s,odd]; decide
  obtain ⟨B,whole,nb⟩ := exists_whole_nonzero_of_linear (graph L) wind D nonzero
  have wholeX : Whole (graph L) X B :=
    ⟨whole.nonempty,whole.subset.trans dSub,whole.connected,
      fun e he f hf adj => whole.closed e he f (dClosed e (whole.subset he) f hf adj) adj⟩
  have inside (e : Bond L) (he : e ∈ B) : Inside (graph L) (tube i (m + r) a) e :=
    touching_tube_contained_of_no_escape safe (Finset.mem_filter.mp (whole.subset he)).1
  have evenX : (incident (graph L)).mulVecLin (edgeBits X) = 0 := by
    dsimp only [X]
    rw [edgeBits_edgeSupport]
    exact s.property.1
  have even := boundary_of_closed_subset wholeX.subset wholeX.closed evenX
  have cls : h (edgeBits B) = Pi.single i 1 := by
    funext j
    by_cases ej : j = i
    · subst j
      have one : h (edgeBits B) i = 1 :=
        (show ∀ z : Bit, z ≠ 0 → z = 1 by decide) _ nb
      simpa only [Pi.single_eq_same] using one
    · rw [Pi.single_eq_of_ne ej,winding_transverse_zero_of_inside hL ej width inside even]
  exact ⟨B,mem_windingCatalogue.mpr ⟨whole_restrict wholeX (fun _ h => h) wholeX.subset,inside,even,cls⟩,wholeX⟩

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayTubeWindingWitness
