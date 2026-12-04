module

public import PaperA.FKHomology

/-!
# A.1 · Even subgraphs with the physical homology constraint

Paper label: lem:FK-homology.

Checked Lean declarations:
- `PaperA.FK.Torus.fk_homology`

The following Lean source blocks belong to this result. The build restores each
block to its original module so that shared imports and private declarations
retain their original scope.
-/

-- P1 SOURCE PaperA.DecoderAgreement block
/-
module
public import PaperA.ProjectionSafety

/-! Agreement with the singleton branch on the full domain used by the lemma. -/
@[expose] public section
namespace PaperA.Cubical
noncomputable section
open scoped Classical Fin.NatCast
open PaperA.Components Grid
variable {L : ℕ} [NeZero L]

def cutValue (k : Axis) (e : Edge (Fin L)) : ZMod 2 :=
  if e.axis = k ∧ e.shape e.axis = (0,-1) then 1 else 0

def winding (k : Axis) : EC L →ₗ[ZMod 2] ZMod 2 := Finsupp.linearCombination _ (cutValue k)

theorem winding_boundary (k : Axis) (c : FC L) : winding k (boundary₂ c) = 0 := by
  have sides_zero (s : Shape (Fin L)) (i j : Axis) (h : j ≠ i) : winding k (sides s i j) = 0 := by
    simp [sides,winding,atom,cutValue,slice,Function.update_of_ne h,ZModModule.add_self]
  suffices eqn : (winding k).comp (boundary₂ (V:=Fin L)) = 0 from LinearMap.congr_fun eqn c
  apply Finsupp.lhom_ext
  intro p v
  simp [boundary₂,boundaryFace,sides_zero _ _ _ p.ordered.ne,sides_zero _ _ _ p.ordered.ne.symm]

variable [LinearOrder (Face (Fin L))]

omit [NeZero L] in
theorem preference_injective : Function.Injective (preference (L:=L)) := by
  intro a b h
  have hs : a.support = b.support := by
    simpa [preference] using congrArg (fun u : Lex (ℕ × List (Face (Fin L))) => (ofLex u).2.toFinset) h
  rw [← support_edgeChain_faces a,← support_edgeChain_faces b,hs]
where
  support_edgeChain_faces (a : FC L) : ∑ p ∈ a.support, atom p = a := by
    calc
      _ = ∑ p ∈ a.support, Finsupp.single p (a p) := by
        apply Finset.sum_congr rfl
        intro p hp
        have hn := Finsupp.mem_support_iff.mp hp
        have h : a p = 1 := by
          apply Fin.ext
          have hlt : (a p : Fin 2).val < 2 := Fin.isLt (a p)
          have nz : (a p : Fin 2).val ≠ 0 := fun hz => hn (Fin.ext hz)
          change (a p : Fin 2).val = 1
          omega
        rw [h]; rfl
      _ = _ := Finsupp.sum_single a

/-- Every covered occupied component has winding zero, the prescribed
singleton grouping, and the unique minimum in its intrinsic box ranked by
face count followed by the sorted physical list. -/
theorem singleton_decoder_agreement (hL : 5 ≤ L) {s : EC L} (valid : ∀ e ∈ s.support, legalEdge e)
    (closed : boundary₁ s = 0) {C : Finset (Edge (Fin L))} (hc : C ∈ allParts meet s.support)
    {U : ShortBox L} (cover : covers U C) :
    (∀ k, winding k (edgeChain C) = 0) ∧
    ∃ I : ShortBox L, covers I C ∧ (∀ B, covers B C → encloses B I) ∧
      ∀ c : FC L, c = localFill C ↔
        fillsInside I (edgeChain C) c ∧ ∀ d, fillsInside I (edgeChain C) d → preference c ≤ preference d := by
  obtain ⟨a,ha,eqn⟩ := Finset.mem_image.mp hc
  have nonempty : C.Nonempty := ⟨a,eqn ▸ Finset.mem_filter.mpr ⟨ha,.refl _⟩⟩
  obtain ⟨I,coverI,least⟩ := intrinsic_component nonempty cover
  have h := localFill_spec (component_candidates hL valid closed C hc cover)
  have inside (c : FC L) : c ∈ candidates C ↔ fillsInside I (edgeChain C) c := by
    refine ⟨fun hc => ⟨hc.1,fun _ hp => hc.2 _ coverI hp⟩,?_⟩
    intro hi
    refine ⟨hi.1,fun B hb p hp i => ?_⟩
    have e := hi.2 p hp i
    exact ⟨least B hb i _ e.1,least B hb i _ e.2⟩
  refine ⟨fun k => ?_,I,coverI,least,fun c => ⟨?_,?_⟩⟩
  · rw [← h.1.1.2,winding_boundary]
  · rintro rfl
    exact ⟨(inside _).mp h.1,fun d hd => h.2 d ((inside _).mpr hd)⟩
  · rintro ⟨hc,minimum⟩
    exact preference_injective (le_antisymm (minimum _ ((inside _).mp h.1)) (h.2 _ ((inside _).mpr hc)))

end
end PaperA.Cubical
-/
-- P1 END PaperA.DecoderAgreement

-- P1 SOURCE PaperA.FKClusters block
/-
module
public import PaperA.FKLaw
public import Mathlib.Combinatorics.SetFamily.FourFunctions

@[expose] public section
namespace PaperA.FK
noncomputable section
open scoped Classical BigOperators
variable {V E : Type*} [Fintype V] [Fintype E] (G : Graph V E)

def spins (η : Finset E) : Submodule Bit (Bits V) where
  carrier := {f | ∀ e ∈ η, f (G.src e) = f (G.dst e)}
  zero_mem' := by simp
  add_mem' := by intro f g hf hg e he; simp [hf e he,hg e he]
  smul_mem' := by intro a f hf e he; simp [hf e he]

instance componentFinite (η : Finset E) : Finite (Component G η) :=
  Finite.of_surjective (Quot.mk _ : V → Component G η) Quot.mk_surjective

def clusterSpins (η : Finset E) : spins G η ≃ₗ[Bit] (Component G η → Bit) where
  toFun f := Quot.lift (f : Bits V) (by rintro a b ⟨e,he,rfl,rfl⟩; exact f.2 e he)
  invFun f := ⟨fun a => f (Quot.mk _ a),
    fun e he => congrArg f (Quot.sound ⟨e,he,rfl,rfl⟩)⟩
  left_inv _ := rfl
  right_inv f := by funext x; induction x using Quot.inductionOn; rfl
  map_add' _ _ := by funext x; induction x using Quot.inductionOn; rfl
  map_smul' _ _ := by funext x; induction x using Quot.inductionOn; rfl

omit [Fintype E] in
theorem spin_dimension (η : Finset E) : Module.finrank Bit (spins G η) = clusters G η := by
  let := Fintype.ofFinite (Component G η)
  rw [(clusterSpins G η).finrank_eq,Module.finrank_pi,clusters,Nat.card_eq_fintype_card]

omit [Fintype E] in
theorem clusters_supermodular (a b : Finset E) :
    clusters G a + clusters G b ≤ clusters G (a ∩ b) + clusters G (a ∪ b) := by
  simp only [← spin_dimension]
  have unionEq : spins G (a ∪ b) = spins G a ⊓ spins G b := by
    ext f
    exact ⟨fun h => ⟨fun e he => h e (Finset.mem_union_left b he),
      fun e he => h e (Finset.mem_union_right a he)⟩,
      fun ⟨ha,hb⟩ e he => (Finset.mem_union.mp he).elim (ha e) (hb e)⟩
  have sub : spins G a ⊔ spins G b ≤ spins G (a ∩ b) :=
    sup_le (fun _ h e he => h e (Finset.mem_inter.mp he).1)
      (fun _ h e he => h e (Finset.mem_inter.mp he).2)
  rw [unionEq,← Submodule.finrank_sup_add_finrank_inf_eq]
  exact Nat.add_le_add_right (Submodule.finrank_mono sub) _

theorem weight_cross {p q : E → ℝ} (hp : admissible p) (hq : admissible q)
    (le : ∀ e, p e ≤ q e) (a b : Finset E) :
    weight G p a * weight G q b ≤ weight G p (a ∩ b) * weight G q (a ∪ b) := by
  have posfactor {u : E → ℝ} (ok : admissible u) (t : Finset E) (e : E) : 0 ≤ bondFactor u t e := by
    unfold bondFactor; split <;> linarith [(ok e).1,(ok e).2]
  have cross (e : E) : bondFactor p a e * bondFactor q b e ≤
      bondFactor p (a ∩ b) e * bondFactor q (a ∪ b) e := by
    by_cases ha : e ∈ a <;> by_cases hb : e ∈ b <;> simp [bondFactor,ha,hb]
    nlinarith [le e]
  unfold weight
  rw [mul_mul_mul_comm ((2:ℝ)^clusters G a),mul_mul_mul_comm ((2:ℝ)^clusters G (a ∩ b)),← pow_add,← pow_add,
    ← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (clusters_supermodular G a b))
    (Finset.prod_le_prod₀ (fun e _ => mul_nonneg (posfactor hp a e) (posfactor hq b e)) (fun e _ => cross e))
    (Finset.prod_nonneg fun e _ => mul_nonneg (posfactor hp a e) (posfactor hq b e)) (by positivity)

/-- Stochastic ordering is for ordinary FK and includes deterministic bonds. -/
theorem fk_monotone {p q : E → ℝ} (hp : admissible p) (hq : admissible q)
    (le : ∀ e, p e ≤ q e) (B : Finset E → Prop) (up : ∀ a b, a ⊆ b → B a → B b) :
    graphEvent G p B ≤ graphEvent G q B := by
  let obs := fun a => if B a then (1:ℝ) else 0
  have mono : Monotone obs := by
    intro a b hab
    by_cases ha : B a
    · simp [obs,ha,up a b hab ha]
    · by_cases hb : B b <;> simp [obs,ha,hb]
  have obspos : 0 ≤ obs := fun a => by dsimp [obs]; split <;> norm_num
  have cross (a b : Finset E) : graphLaw G p a * graphLaw G q b ≤
      graphLaw G p (a ⊓ b) * graphLaw G q (a ⊔ b) := by
    simp only [graphLaw,div_mul_div_comm]
    exact div_le_div_of_nonneg_right (weight_cross G hp hq le a b)
      (mul_nonneg (partition_pos G hp).le (partition_pos G hq).le)
  have comp := holley (graphLaw G p) (graphLaw G q) obs obspos (graphLaw_nonneg G hp)
    (graphLaw_nonneg G hq) mono ((graphLaw_sum G hp).trans (graphLaw_sum G hq).symm) cross
  simpa [graphEvent,obs,ite_mul] using comp

end
end PaperA.FK
-/
-- P1 END PaperA.FKClusters

-- P1 SOURCE PaperA.FKConditioning block
/-
module
public import PaperA.FKMarginal

@[expose] public section
namespace PaperA.FK
noncomputable section
open scoped Classical BigOperators
variable {V E : Type*} [Fintype V] [Fintype E] (G : Graph V E)

omit [Fintype V] in
theorem uniform_slice (p : E → ℝ) (η : Finset E) (A : Bits E → Prop) :
    graphLaw G p η * uniform (fun s : cycles G η => A s) =
      ∑ s : Bits E, if A s then jointPoint G p η s else 0 := by
  let Z := cycles G η
  let := Fintype.ofFinite {s : Z // A s}
  let := Fintype.ofFinite Z
  let T := {s : Bits E // s ∈ Z ∧ A s}
  let eqv : {s : Z // A s} ≃ T :=
    ⟨fun s => ⟨s.val.val,s.val.property,s.property⟩,
      fun s => ⟨⟨s.val,s.property.1⟩,s.property.2⟩,fun _ => rfl,fun _ => rfl⟩
  have card : Nat.card {s : Z // A s} = (Finset.univ.filter (fun s : Bits E => s ∈ Z ∧ A s)).card := by
    rw [Nat.card_congr eqv]
    simp [T,Nat.card_eq_fintype_card,Fintype.card_subtype]
  change graphLaw G p η * ((Nat.card {s : Z // A s} : ℝ) / Nat.card Z) = _
  rw [card]
  calc
    _ = ∑ _s ∈ Finset.univ.filter (fun s : Bits E => s ∈ Z ∧ A s),
        graphLaw G p η / Nat.card Z := by simp; ring
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro s _
      by_cases h : s ∈ Z <;> by_cases a : A s <;> simp [jointPoint,Z] at h ⊢ <;> simp [h,a]

omit [Fintype V] in
theorem joint_event (p : E → ℝ) (A : Bits E → Prop) :
    ∑ η, graphLaw G p η * uniform (fun s : cycles G η => A s) =
      ∑ s, if A s then marginal G p s else 0 := by
  simp_rw [uniform_slice G p _ A]
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl
  intro s _; by_cases h : A s <;> simp [h,marginal]

def nullGibbsMass (w : E → ℝ) (H : Bits E →ₗ[Bit] Bits (Fin 4)) (A : Bits E → Prop) :=
  ∑ s : Bits E, if even G s ∧ H s = 0 ∧ A s then gibbsWeight w s else 0

theorem joint_gibbs (w : E → ℝ) (H : Bits E →ₗ[Bit] Bits (Fin 4)) (A : Bits E → Prop) :
    (∑ η, graphLaw G (parameter w) η * uniform (fun s : cycles G η => H s = 0 ∧ A s)) =
      prefactor G (parameter w) * nullGibbsMass G w H A := by
  rw [joint_event G (parameter w) (fun s => H s = 0 ∧ A s),nullGibbsMass,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  by_cases he : even G s <;> by_cases hh : H s = 0 <;> by_cases ha : A s <;>
    simp [gibbs_marginal,he,hh,ha]

theorem conditioned_gibbs (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (H : Bits E →ₗ[Bit] Bits (Fin 4)) (A : Bits E → Prop) :
    conditioned G (parameter w) H A =
      nullGibbsMass G w H A / nullGibbsMass G w H (fun _ => True) := by
  have den := joint_gibbs G w H (fun _ => True)
  simp only [and_true] at den
  rw [conditioned,normalizer]
  simp only [nullRate]
  rw [joint_gibbs,den,mul_div_mul_left _ _ (prefactor_pos G (parameter_mem hw)).ne']

omit [Fintype V] in
theorem conditioned_graph_event (p : E → ℝ) (H : Bits E →ₗ[Bit] Bits (Fin 4)) (B : Finset E → Prop) :
    (∑ η, graphLaw G p η * uniform (fun s : cycles G η => H s = 0 ∧ B η)) / normalizer G p H =
      (∑ η, if B η then graphLaw G p η / (2:ℝ)^windRank G H η else 0) / normalizer G p H := by
  congr 1
  apply Finset.sum_congr rfl
  intro η _
  by_cases h : B η
  · simpa [h,nullRate,div_eq_mul_inv] using congrArg (graphLaw G p η * ·) (nullRate_eq G H η)
  · simp [h,uniform]

end
end PaperA.FK
-/
-- P1 END PaperA.FKConditioning

-- P1 SOURCE PaperA.FKCycleCount block
/-
module
public import PaperA.FKClusters

/-! Counting cycles by the binary incidence matrix, including isolated vertices. -/
@[expose] public section
namespace PaperA.FK
noncomputable section
open scoped Classical BigOperators
variable {V E : Type*} [Fintype V] [Fintype E] (G : Graph V E)

def columns (η : Finset E) : Matrix V η Bit := fun v e => incident G v e
def extendBits (η : Finset E) (s : Bits η) : Bits E :=
  fun e => if h : e ∈ η then s ⟨e,h⟩ else 0

omit [Fintype V] in
theorem extend_boundary (η : Finset E) (s : Bits η) :
    (incident G).mulVecLin (extendBits η s) = (columns G η).mulVecLin s := by
  funext v
  let f := fun e => incident G v e * extendBits η s e
  change (∑ e, f e) = ∑ e : η, columns G η v e * s e
  calc
    _ = ∑ e ∈ η, f e := (Finset.sum_subset (Finset.subset_univ _) (fun e _ h => by simp [f,extendBits,h])).symm
    _ = ∑ e : η, f e := (η.sum_coe_sort f).symm
    _ = _ := Finset.sum_congr rfl fun e _ => by simp [f,extendBits,columns,e.property]

def cycleEquiv (η : Finset E) : cycles G η ≃ LinearMap.ker (columns G η).mulVecLin where
  toFun s := ⟨fun e => s.val e,by
    rw [LinearMap.mem_ker,← extend_boundary]
    have h : extendBits η (fun e : η => s.val e) = s.val := by
      funext e; by_cases he : e ∈ η <;> simp [extendBits,he]
      exact (s.property.2 e he).symm
    rw [h]; exact s.property.1⟩
  invFun s := ⟨extendBits η s.val,
    (show (incident G).mulVecLin (extendBits η s.val) = 0 from (extend_boundary G η _).trans s.property),
    fun e he => by simp [extendBits,he]⟩
  left_inv s := by
    ext e; change extendBits η _ e = s.val e
    by_cases he : e ∈ η <;> simp [extendBits,he]
    exact (s.property.2 e he).symm
  right_inv s := by ext e; simp [extendBits]

omit [Fintype E] in
theorem transpose_apply (η : Finset E) (f : Bits V) (e : η) :
    (columns G η).transpose.mulVecLin f e = f (G.src e) + f (G.dst e) := by
  change (∑ v, ((if v = G.src e.val then 1 else 0) + (if v = G.dst e.val then 1 else 0) : Bit) * f v) = _
  simp [add_mul,ite_mul,Finset.sum_add_distrib]

omit [Fintype E] in
theorem transpose_ker (η : Finset E) : LinearMap.ker (columns G η).transpose.mulVecLin = spins G η := by
  ext f
  constructor
  · intro h e he
    have h' := congrFun (LinearMap.mem_ker.mp h) (⟨e,he⟩ : η)
    rw [transpose_apply] at h'
    exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg,ZModModule.neg_eq_self] using h')
  · intro h
    apply LinearMap.mem_ker.mpr
    funext e; rw [transpose_apply,h e e.property,ZModModule.add_self]; rfl

theorem cycle_count (η : Finset E) :
    Nat.card (cycles G η) * 2 ^ Fintype.card V = 2 ^ clusters G η * 2 ^ η.card := by
  let M := columns G η
  have d := M.mulVecLin.finrank_range_add_finrank_ker
  have t := M.transpose.mulVecLin.finrank_range_add_finrank_ker
  change M.rank + _ = _ at d
  change M.transpose.rank + _ = _ at t
  rw [Matrix.rank_transpose,transpose_ker,spin_dimension,Module.finrank_pi] at t
  rw [Module.finrank_pi,Fintype.card_coe] at d
  rw [Nat.card_congr (cycleEquiv G η),Module.natCard_eq_pow_finrank (K:=Bit),Nat.card_zmod,
    ← pow_add,← pow_add]
  congr 1
  change Module.finrank Bit (LinearMap.ker M.mulVecLin) + _ = _
  omega

end
end PaperA.FK
-/
-- P1 END PaperA.FKCycleCount

-- P1 SOURCE PaperA.FKHomology block
/-
module
public import PaperA.FKTorus
public import PaperA.TorusWinding

/-! Appendix A, lemma FK-homology, for the actual one-sector periodic face code. -/
@[expose] public section
namespace PaperA.FK.Torus
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.Cubical.Grid
variable {L : ℕ} [NeZero L]

def physical (s : Bits (Bond L)) := ∃ c, fills (edgeEncoding s) c

theorem physical_iff (size : 5 ≤ L) (s : Bits (Bond L)) :
    physical s ↔ even (graph L) s ∧ h s = 0 := by
  rw [physical,physical_iff_even_zero_winding size _ (encoding_legal s),even_iff]
  exact and_congr_right fun _ => ⟨fun z => funext z,fun z k => congrFun z k⟩

def physicalMass (w : Bond L → ℝ) (A : Bits (Bond L) → Prop) :=
  ∑ s, if physical s ∧ A s then gibbsWeight w s else 0
def physicalGibbs (w : Bond L → ℝ) (A : Bits (Bond L) → Prop) :=
  physicalMass w A / physicalMass w (fun _ => True)

theorem null_mass_physical (size : 5 ≤ L) (w : Bond L → ℝ) (A : Bits (Bond L) → Prop) :
    nullGibbsMass (graph L) w h A = physicalMass w A := by
  unfold nullGibbsMass physicalMass
  apply Finset.sum_congr (by ext; simp)
  intro s _
  by_cases he : even (graph L) s <;> by_cases hh : h s = 0 <;> simp [physical_iff size,he,hh]

theorem physical_partition_pos (w : Bond L → ℝ) : 0 < physicalMass w (fun _ => True) := by
  have hw (s : Bits (Bond L)) : 0 < gibbsWeight w s :=
    Finset.prod_pos fun e _ => by split <;> first | exact zero_lt_one | exact Real.exp_pos _
  have hz : physical (0 : Bits (Bond L)) := ⟨0,by simp [fills]⟩
  apply Finset.sum_pos' (fun s _ => by split <;> first | exact (hw s).le | exact le_rfl)
  exact ⟨0,Finset.mem_univ _,by simpa [hz] using hw 0⟩

theorem joint_conditioned_physical (size : 5 ≤ L) (w : Bond L → ℝ) (hw : ∀ e, 0 ≤ w e)
    (A : Bits (Bond L) → Prop) : conditioned (graph L) (parameter w) h A = physicalGibbs w A := by
  rw [conditioned_gibbs _ _ hw,physicalGibbs,null_mass_physical size,null_mass_physical size]

theorem physical_event_bound (size : 5 ≤ L) (w : Bond L → ℝ) (hw : ∀ e, 0 ≤ w e)
    (A : Bits (Bond L) → Prop) (B : Finset (Bond L) → Prop)
    (inc : ∀ η (s : cycles (graph L) η), physical s.val → A s.val → B η) :
    physicalGibbs w A ≤ graphEvent (graph L) (parameter w) B / normalizer (graph L) (parameter w) h := by
  rw [← joint_conditioned_physical size w hw]
  exact conditioned_event _ (parameter_mem hw) _ _ _ fun η s hs ha =>
    inc η s ((physical_iff size s.val).mpr ⟨s.property.1,hs⟩) ha

theorem physical_event_le_sixteen (size : 5 ≤ L) (w : Bond L → ℝ) (hw : ∀ e, 0 ≤ w e)
    (A : Bits (Bond L) → Prop) (B : Finset (Bond L) → Prop)
    (inc : ∀ η (s : cycles (graph L) η), physical s.val → A s.val → B η) :
    physicalGibbs w A ≤ 16 * graphEvent (graph L) (parameter w) B := by
  have lower := (torus_normalizer w hw).2
  have event : 0 ≤ graphEvent (graph L) (parameter w) B :=
    Finset.sum_nonneg fun η _ => by split <;> first | exact graphLaw_nonneg _ (parameter_mem hw) η | exact le_rfl
  apply (physical_event_bound size w hw A B inc).trans
  rw [div_eq_mul_inv,mul_comm (16 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ event
  calc
    _ ≤ ((1:ℝ)/16)⁻¹ := inv_anti₀ (by norm_num) lower
    _ = _ := by norm_num

/-- Even-subgraph marginal, conditional and averaged zero-winding probabilities,
physical Gibbs conditioning, FK domination and the conditioned event bound. -/
theorem fk_homology (size : 5 ≤ L) (w : Bond L → ℝ) (hw : ∀ e, 0 ≤ w e) :
    let G := graph L
    let p := parameter w
    (0 < prefactor G p ∧ ∀ s, marginal G p s =
      if even G s then prefactor G p * gibbsWeight w s else 0) ∧
    (∀ η, nullRate G h η = 1 / (2:ℝ)^windRank G h η) ∧
    (normalizer G p h = ∑ η, graphLaw G p η / (2:ℝ)^windRank G h η ∧ 1/16 ≤ normalizer G p h) ∧
    (0 < physicalMass w (fun _ => True) ∧ ∀ A, conditioned G p h A = physicalGibbs w A) ∧
    (∀ (q : Bond L → ℝ), admissible q → (∀ e, p e ≤ q e) → ∀ B : Finset (Bond L) → Prop,
      (∀ a b, a ⊆ b → B a → B b) → graphEvent G p B ≤ graphEvent G q B) ∧
    (∀ (A : Bits (Bond L) → Prop) (B : Finset (Bond L) → Prop),
      (∀ η (s : cycles G η), physical s.val → A s.val → B η) →
      physicalGibbs w A ≤ graphEvent G p B / normalizer G p h) :=
  ⟨⟨prefactor_pos _ (parameter_mem hw),gibbs_marginal _ w⟩,nullRate_eq _ _,
    torus_normalizer w hw,⟨physical_partition_pos w,joint_conditioned_physical size w hw⟩,
    fun _ hq hpq => fk_monotone _ (parameter_mem hw) hq hpq,physical_event_bound size w hw⟩

end
end PaperA.FK.Torus
-/
-- P1 END PaperA.FKHomology

-- P1 SOURCE PaperA.FKLaw block
/-
module
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.BigOperators.Field

/-! The two-stage FK/uniform-cycle law on a finite labelled graph. -/
@[expose] public section
namespace PaperA.FK
noncomputable section
open scoped Classical BigOperators
abbrev Bit := ZMod 2
abbrev Bits (E : Type*) := E → Bit

structure Graph (V E : Type*) where
  src : E → V
  dst : E → V

variable {V E : Type*} [Fintype E]

def incident (G : Graph V E) : Matrix V E Bit := fun x e =>
  (if x = G.src e then 1 else 0) + (if x = G.dst e then 1 else 0)

def openSpace (η : Finset E) : Submodule Bit (Bits E) where
  carrier := {s | ∀ e ∉ η, s e = 0}
  zero_mem' := by simp
  add_mem' := by intro s t hs ht e he; simp [hs e he,ht e he]
  smul_mem' := by intro a s h e he; simp [h e he]

def cycles (G : Graph V E) (η : Finset E) : Submodule Bit (Bits E) :=
  LinearMap.ker (incident G).mulVecLin ⊓ openSpace η

/-- Quotient by the identifications across all occupied edges. Isolated vertices
are included as singleton components. -/
def Component (G : Graph V E) (η : Finset E) := Quot (fun a b => ∃ e ∈ η, G.src e = a ∧ G.dst e = b)

def clusters (G : Graph V E) (η : Finset E) := Nat.card (Component G η)

def bondFactor (p : E → ℝ) (η : Finset E) (e : E) := if e ∈ η then p e else 1-p e
def weight (G : Graph V E) (p : E → ℝ) (η : Finset E) : ℝ :=
  2 ^ clusters G η * ∏ e, bondFactor p η e
def partition (G : Graph V E) (p : E → ℝ) := ∑ η : Finset E, weight G p η
def graphLaw (G : Graph V E) (p : E → ℝ) (η : Finset E) := weight G p η / partition G p
def admissible (p : E → ℝ) := ∀ e, 0 ≤ p e ∧ p e ≤ 1

def parameter (w : E → ℝ) (e : E) := 2 * Real.exp (-w e) / (1 + Real.exp (-w e))
omit [Fintype E] in
theorem parameter_mem {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) : admissible (parameter w) := by
  intro e
  have hx := Real.exp_pos (-w e)
  have upper : Real.exp (-w e) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hw e])
  exact ⟨by unfold parameter; positivity,(div_le_one (by positivity)).mpr (by linarith)⟩

theorem weight_nonneg (G : Graph V E) {p : E → ℝ} (hp : admissible p) (η : Finset E) :
    0 ≤ weight G p η := by
  apply mul_nonneg (by positivity)
  exact Finset.prod_nonneg fun e _ => by
    unfold bondFactor; split <;> linarith [(hp e).1,(hp e).2]

theorem partition_pos (G : Graph V E) {p : E → ℝ} (hp : admissible p) : 0 < partition G p := by
  let η := Finset.univ.filter fun e => p e = 1
  apply Finset.sum_pos' (fun t _ => weight_nonneg G hp t)
  refine ⟨η,Finset.mem_univ _,mul_pos (by positivity) (Finset.prod_pos fun e _ => ?_)⟩
  by_cases h : p e = 1
  · simp [bondFactor,η,h]
  · simp only [bondFactor,η,Finset.mem_filter,Finset.mem_univ,true_and,h,ite_false]
    exact sub_pos.mpr (lt_of_le_of_ne (hp e).2 h)

theorem graphLaw_nonneg (G : Graph V E) {p : E → ℝ} (hp : admissible p) (η) : 0 ≤ graphLaw G p η :=
  div_nonneg (weight_nonneg G hp η) (partition_pos G hp).le
theorem graphLaw_sum (G : Graph V E) {p : E → ℝ} (hp : admissible p) : ∑ η, graphLaw G p η = 1 := by
  simp only [graphLaw,← Finset.sum_div]
  exact div_self (partition_pos G hp).ne'

def uniform {X : Type*} [Finite X] (A : X → Prop) : ℝ := (Nat.card {x // A x} : ℝ) / Nat.card X
theorem uniform_nonneg {X : Type*} [Finite X] (A : X → Prop) : 0 ≤ uniform A := by
  unfold uniform; positivity
theorem uniform_le_one {X : Type*} [Finite X] [Nonempty X] (A : X → Prop) : uniform A ≤ 1 := by
  apply (div_le_one (by exact_mod_cast (Nat.card_pos : 0 < Nat.card X))).mpr
  exact_mod_cast Nat.card_le_card_of_injective (Subtype.val : {x // A x} → X) Subtype.val_injective
theorem uniform_mono {X : Type*} [Finite X] {A B : X → Prop} (h : ∀ x, A x → B x) :
    uniform A ≤ uniform B := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.card_le_card_of_injective (fun x : {x // A x} => (⟨x.1,h _ x.2⟩ : {x // B x}))
    (by intro x y e; exact Subtype.ext (congrArg (fun z : {x // B x} => z.val) e))

def restricted (G : Graph V E) (H : Bits E →ₗ[Bit] Bits (Fin 4)) (η : Finset E) :=
  H.comp (cycles G η).subtype
def windRank (G : Graph V E) (H : Bits E →ₗ[Bit] Bits (Fin 4)) (η : Finset E) :=
  Module.finrank Bit (LinearMap.range (restricted G H η))
def nullRate (G : Graph V E) (H : Bits E →ₗ[Bit] Bits (Fin 4)) (η : Finset E) : ℝ :=
  uniform fun s : cycles G η => H s = 0
def normalizer (G : Graph V E) (p : E → ℝ) (H : Bits E →ₗ[Bit] Bits (Fin 4)) :=
  ∑ η, graphLaw G p η * nullRate G H η

theorem rank_le_four (G : Graph V E) (H : Bits E →ₗ[Bit] Bits (Fin 4)) (η) : windRank G H η ≤ 4 := by
  simpa [windRank,Module.finrank_pi] using (LinearMap.range (restricted G H η)).finrank_le

theorem nullRate_eq (G : Graph V E) (H : Bits E →ₗ[Bit] Bits (Fin 4)) (η) :
    nullRate G H η = 1 / (2:ℝ) ^ windRank G H η := by
  let f := restricted G H η
  change (Nat.card (LinearMap.ker f) : ℝ) / Nat.card (cycles G η) = _
  rw [Module.natCard_eq_pow_finrank (K:=Bit) (V:=LinearMap.ker f),
    Module.natCard_eq_pow_finrank (K:=Bit) (V:=cycles G η),Nat.card_zmod,
    ← f.finrank_range_add_finrank_ker, pow_add]
  push_cast
  change _ = 1 / (2:ℝ)^Module.finrank Bit (LinearMap.range f)
  field_simp

theorem rank_normalizer (G : Graph V E) {p : E → ℝ} (hp : admissible p)
    (H : Bits E →ₗ[Bit] Bits (Fin 4)) :
    normalizer G p H = ∑ η, graphLaw G p η / (2:ℝ) ^ windRank G H η ∧
    1/16 ≤ normalizer G p H := by
  refine ⟨by simp [normalizer,nullRate_eq,div_eq_mul_inv],?_⟩
  calc
    (1:ℝ)/16 = (∑ η, graphLaw G p η) * (1/16) := by rw [graphLaw_sum G hp,one_mul]
    _ = _ := Finset.sum_mul ..
    _ ≤ _ := Finset.sum_le_sum fun η _ => mul_le_mul_of_nonneg_left (by
      rw [nullRate_eq]
      apply one_div_le_one_div_of_le (by positivity)
      exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (rank_le_four G H η)).trans (by norm_num))
      (graphLaw_nonneg G hp η)

/-- The numerator is measured in the joint law before conditioning. -/
def conditioned (G : Graph V E) (p : E → ℝ) (H : Bits E →ₗ[Bit] Bits (Fin 4))
    (A : Bits E → Prop) :=
  (∑ η, graphLaw G p η * uniform (fun s : cycles G η => H s = 0 ∧ A s)) / normalizer G p H
def graphEvent (G : Graph V E) (p : E → ℝ) (B : Finset E → Prop) :=
  ∑ η, if B η then graphLaw G p η else 0

theorem conditioned_event (G : Graph V E) {p : E → ℝ} (hp : admissible p)
    (H : Bits E →ₗ[Bit] Bits (Fin 4)) (A : Bits E → Prop) (B : Finset E → Prop)
    (implies : ∀ η (s : cycles G η), H s = 0 → A s → B η) :
    conditioned G p H A ≤ graphEvent G p B / normalizer G p H := by
  apply div_le_div_of_nonneg_right _ ((by norm_num : (0:ℝ) ≤ 1/16).trans (rank_normalizer G hp H).2)
  apply Finset.sum_le_sum
  intro η _
  by_cases h : B η
  · simpa only [ite_eq_left h] using mul_le_of_le_one_right (graphLaw_nonneg G hp η)
      (uniform_le_one (fun s : cycles G η => H s = 0 ∧ A s))
  · have none : IsEmpty {s : cycles G η // H s = 0 ∧ A s} :=
      ⟨fun s => h (implies η s.1 s.2.1 s.2.2)⟩
    simp [h,uniform]

end
end PaperA.FK
-/
-- P1 END PaperA.FKLaw

-- P1 SOURCE PaperA.FKMarginal block
/-
module
public import PaperA.FKCycleCount

/-! Integrating out the occupied graph gives the even-subgraph Gibbs weight. -/
@[expose] public section
namespace PaperA.FK
noncomputable section
open scoped Classical BigOperators
variable {V E : Type*} [Fintype V] [Fintype E] (G : Graph V E)

def jointPoint (p : E → ℝ) (η : Finset E) (s : Bits E) : ℝ :=
  if s ∈ cycles G η then graphLaw G p η / Nat.card (cycles G η) else 0

def marginal (p : E → ℝ) (s : Bits E) := ∑ η, jointPoint G p η s
def even (s : Bits E) := (incident G).mulVecLin s = 0
def gibbsWeight (w : E → ℝ) (s : Bits E) := ∏ e, if s e = 0 then 1 else Real.exp (-w e)
def closedFactor (p : E → ℝ) (s : Bits E) (e : E) := if s e = 0 then 1-p e else 0
def selected (η : Finset E) (a b : E → ℝ) := ∏ e, if e ∈ η then a e else b e

theorem sum_selected (a b : E → ℝ) : ∑ η : Finset E, selected η a b = ∏ e, (a e + b e) := by
  rw [Fintype.prod_add]
  apply Finset.sum_congr rfl
  intro η _
  simp [selected,Finset.prod_ite,Finset.filter_not,Finset.compl_eq_univ_sdiff]

theorem mass_per_cycle (p : E → ℝ) (η : Finset E) :
    weight G p η / Nat.card (cycles G η) =
    2 ^ Fintype.card V * selected η (fun e => p e / 2) (fun e => 1-p e) := by
  have count : (Nat.card (cycles G η) : ℝ) * 2 ^ Fintype.card V =
      2 ^ clusters G η * 2 ^ η.card := by exact_mod_cast cycle_count G η
  have prod : selected η (fun e => p e / 2) (fun e => 1-p e) =
      (∏ e, bondFactor p η e) / (2:ℝ) ^ η.card := by
    unfold selected
    have term (e : E) : (if e ∈ η then p e/2 else 1-p e) =
        bondFactor p η e / (if e ∈ η then 2 else 1) := by by_cases h : e ∈ η <;> simp [bondFactor,h]
    simp_rw [term]
    rw [Finset.prod_div_distrib]
    simp
  have pos : (0:ℝ) < Nat.card (cycles G η) := by exact_mod_cast (Nat.card_pos : 0 < Nat.card (cycles G η))
  rw [prod,weight]
  field_simp
  linear_combination -(∏ e, bondFactor p η e) * count

theorem joint_formula (p : E → ℝ) (η : Finset E) (s : Bits E) (hs : even G s) :
    jointPoint G p η s = (2 ^ Fintype.card V / partition G p) *
      selected η (fun e => p e/2) (closedFactor p s) := by
  by_cases inside : ∀ e ∉ η, s e = 0
  · have ok : s ∈ cycles G η := ⟨hs,inside⟩
    have same : selected η (fun e => p e/2) (closedFactor p s) =
        selected η (fun e => p e/2) (fun e => 1-p e) := by
      apply Finset.prod_congr rfl
      intro e _; by_cases he : e ∈ η <;> simp [closedFactor,he,inside]
    rw [jointPoint,ite_eq_left ok,graphLaw,div_right_comm,mass_per_cycle,same]; ring
  · have no : s ∉ cycles G η := fun h => inside h.2
    push Not at inside
    obtain ⟨e,he,hs'⟩ := inside
    have z : selected η (fun e => p e/2) (closedFactor p s) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ e) (by simp [he,closedFactor,hs'])
    simp [jointPoint,no,z]

theorem even_marginal (p : E → ℝ) (s : Bits E) (hs : even G s) :
    marginal G p s = (2 ^ Fintype.card V / partition G p) *
      ∏ e, if s e = 0 then 1-p e/2 else p e/2 := by
  simp only [marginal,joint_formula G p _ s hs,← Finset.mul_sum,sum_selected]
  congr 1
  apply Finset.prod_congr rfl
  intro e _
  by_cases he : s e = 0 <;> simp [closedFactor,he]
  ring

def prefactor (p : E → ℝ) := (2 ^ Fintype.card V / partition G p) * ∏ e, (1-p e/2)
theorem prefactor_pos {p : E → ℝ} (hp : admissible p) : 0 < prefactor G p := by
  exact mul_pos (div_pos (by positivity) (partition_pos G hp)) (Finset.prod_pos fun e _ => by linarith [(hp e).2])

theorem gibbs_marginal (w : E → ℝ) (s : Bits E) : marginal G (parameter w) s =
    if even G s then prefactor G (parameter w) * gibbsWeight w s else 0 := by
  by_cases hs : even G s
  · rw [ite_eq_left hs,even_marginal G _ _ hs,prefactor,gibbsWeight,mul_assoc,← Finset.prod_mul_distrib]
    congr 1
    apply Finset.prod_congr rfl
    intro e _
    by_cases he : s e = 0
    · simp [he]
    · simp only [he,ite_false,parameter]
      have h := Real.exp_pos (-w e)
      field_simp
      ring
  · have no (η) : s ∉ cycles G η := fun h => hs h.1
    simp [hs,marginal,jointPoint,no]

end
end PaperA.FK
-/
-- P1 END PaperA.FKMarginal

-- P1 SOURCE PaperA.FKTorus block
/-
module
public import PaperA.FKConditioning
public import PaperA.DecoderAgreement

/-! The paper's vertex-edge graph and winding map, in the same physical edge
coordinates used by the decoder. -/
@[expose] public section
namespace PaperA.FK.Torus
noncomputable section
open scoped Classical BigOperators Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid
variable {L : ℕ} [NeZero L]

abbrev Bond (L : ℕ) [NeZero L] := {e : Edge (Fin L) // legalEdge e}
instance bondFinite : Finite (Bond L) := Finite.of_injective
  (fun e : Bond L => (e.val.axis,e.val.shape)) (by rintro ⟨⟨i,s⟩,h⟩ ⟨⟨j,t⟩,h'⟩; simp)
noncomputable instance bondFintype : Fintype (Bond L) := Fintype.ofFinite _

def graph (L : ℕ) [NeZero L] : Graph (Vertex L) (Bond L) where
  src e i := (e.val.shape i).1
  dst e i := (e.val.shape i).2

def edgeEncoding : Bits (Bond L) →ₗ[Bit] EC L :=
  Fintype.linearCombination _ (fun e : Bond L => atom e.val)
def h : Bits (Bond L) →ₗ[Bit] Bits (Fin 4) := LinearMap.pi fun k => (winding k).comp edgeEncoding

theorem edgeEncoding_read (s : Bits (Bond L)) (e : Bond L) : edgeEncoding s e.val = s e := by
  simp [edgeEncoding,Fintype.linearCombination_apply,Finset.sum_apply',atom,Finsupp.single_apply,
    Subtype.val_injective.eq_iff]

theorem edgeEncoding_injective : Function.Injective (edgeEncoding (L:=L)) := by
  intro s t eqn; funext e
  rw [← edgeEncoding_read s e,eqn,edgeEncoding_read]

def diagonal (v : Vertex L) : Shape (Fin L) := fun i => (v i,v i)
def vertexEncoding (s : Bits (Vertex L)) := ∑ v, s v • atom (diagonal v)

omit [NeZero L] in
theorem vertexEncoding_injective : Function.Injective (vertexEncoding (L:=L)) := by
  have inj : Function.Injective (diagonal (L:=L)) := by
    intro v u h; funext i; exact congrArg (fun z : Shape (Fin L) => (z i).1) h
  have atV (s : Bits (Vertex L)) (v : Vertex L) : vertexEncoding s (diagonal v) = s v := by
    simp [vertexEncoding,Finset.sum_apply',atom,Finsupp.single_apply,inj.eq_iff]
  intro a b h
  funext v; rw [← atV a v,h,atV]

theorem boundary_single (e : Bond L) :
    boundaryEdge e.val = atom (diagonal ((graph L).src e)) + atom (diagonal ((graph L).dst e)) := by
  unfold boundaryEdge
  congr 2 <;> funext i
  · by_cases hi : i = e.val.axis <;> simp [slice,diagonal,graph,hi]
    exact Prod.ext rfl ((e.property i).2.2 hi).symm
  · by_cases hi : i = e.val.axis <;> simp [slice,diagonal,graph,hi]
    exact Prod.ext ((e.property i).2.2 hi) rfl

theorem boundary_encoding (s : Bits (Bond L)) :
    boundary₁ (edgeEncoding s) = vertexEncoding ((incident (graph L)).mulVecLin s) := by
  simp only [edgeEncoding,Fintype.linearCombination_apply,map_sum,map_smul,vertexEncoding,
    Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  have basis : boundary₁ (atom e.val) = boundaryEdge e.val := by simp [boundary₁,atom]
  rw [basis,boundary_single,smul_add]
  simp [incident,add_mul,add_smul,ite_mul,ite_smul,Finset.sum_add_distrib]

theorem even_iff (s : Bits (Bond L)) : even (graph L) s ↔ boundary₁ (edgeEncoding s) = 0 := by
  rw [boundary_encoding]
  have hz : vertexEncoding (L:=L) 0 = 0 := by simp [vertexEncoding]
  exact ⟨fun e => e ▸ hz,fun e => vertexEncoding_injective (e.trans hz.symm)⟩

theorem encoding_legal (s : Bits (Bond L)) : ∀ e ∈ (edgeEncoding s).support, legalEdge e := by
  have sub : edgeEncoding s ∈ Finsupp.supported Bit Bit {e | legalEdge e} := by
    change (∑ e : Bond L, s e • atom e.val) ∈ _
    apply Submodule.sum_mem
    intro e _
    apply Submodule.smul_mem
    exact fun _ hx => (Finset.mem_singleton.mp (Finsupp.support_single_subset hx)) ▸ e.property
  exact fun _ he => sub he

theorem all_legal_chains (b : EC L) (valid : ∀ e ∈ b.support, legalEdge e) :
    edgeEncoding (fun e : Bond L => b e.val) = b := by
  ext e
  by_cases he : legalEdge e
  · exact edgeEncoding_read _ (⟨e,he⟩ : Bond L)
  · have hz : e ∉ b.support := fun hb => he (valid e hb)
    have hz' : e ∉ (edgeEncoding (fun a : Bond L => b a.val)).support :=
      fun hb => he (encoding_legal _ e hb)
    rw [Finsupp.notMem_support_iff.mp hz,Finsupp.notMem_support_iff.mp hz']

theorem torus_normalizer (w : Bond L → ℝ) (hw : ∀ e, 0 ≤ w e) :
    normalizer (graph L) (parameter w) h =
      ∑ η, graphLaw (graph L) (parameter w) η / (2:ℝ)^windRank (graph L) h η ∧
    1/16 ≤ normalizer (graph L) (parameter w) h :=
  rank_normalizer _ (parameter_mem hw) _

end
end PaperA.FK.Torus
-/
-- P1 END PaperA.FKTorus

-- P1 SOURCE PaperA.ProjectionSafety block
/-
module
public import PaperA.CellCoordinates
public import PaperA.ComponentCycles

/-! One-sided projection safety in either sector's own cubical coordinates. -/
@[expose] public section
namespace PaperA.Cubical.Grid
noncomputable section
open scoped Classical Fin.NatCast
open PaperA.Components
variable {L : ℕ} [NeZero L]

private def validEdges : Submodule (ZMod 2) (EC L) := Finsupp.supported _ _ {e | legalEdge e}
private def validFaces : Submodule (ZMod 2) (FC L) := Finsupp.supported _ _ {p | legalFace p}

private theorem via_basis {A D : Type*} (F : Map A D) (S : Submodule (ZMod 2) (Chain D))
    (c : Chain A) (h : ∀ a ∈ c.support, F (atom a) ∈ S) : F c ∈ S := by
  rw [← expand_atoms c,map_sum]
  exact S.sum_mem fun a ha => by rw [map_smul]; exact S.smul_mem _ (h a ha)

private theorem atom_valid {p : Face (Fin L)} (hp : legalFace p) : atom p ∈ validFaces := by
  intro _ hx
  exact Finset.mem_singleton.mp (Finsupp.support_single_subset hx) ▸ hp

private theorem boundary_valid {c : FC L} (hc : c ∈ validFaces) : boundary₂ c ∈ validEdges := by
  apply via_basis boundary₂ _ c
  intro p hp
  have h : boundary₂ (atom p) = boundaryFace p := by simp [boundary₂,atom]
  rw [h]; exact fun {_} he => boundary_legal (hc hp) _ he

private theorem encoded_edges (hL : 5 ≤ L) {c : EC L} {B : ShortBox L}
    (valid : c ∈ validEdges) (loc : ∀ e ∈ c.support, localized B e.shape) :
    recode edgeKey c ∈ localChains B.arc 1 := by
  intro w hw
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
  simpa [edgeKey] using word_local hL B {e.axis} e.shape
    (by simpa [legal,legalEdge] using valid he) (loc e he)

private theorem encoded_faces (hL : 5 ≤ L) {c : FC L} {B : ShortBox L}
    (valid : c ∈ validFaces) (loc : c ∈ faceSpace B) :
    recode faceKey c ∈ localChains B.arc 2 := by
  intro w hw
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
  simpa [faceKey,p.ordered.ne] using word_local hL B {p.first,p.second} p.shape
    (by simpa [legal,legalFace] using valid hp) (loc hp)

def decodeFace (w : Word L 4) : FC L :=
  if h : ∃ p, legalFace p ∧ faceKey p = w then atom h.choose else 0

def faceCoordinates : Map (Word L 4) (Face (Fin L)) := Finsupp.linearCombination _ decodeFace

private theorem face_coordinates_valid (c : Chain (Word L 4)) : faceCoordinates c ∈ validFaces := by
  apply via_basis faceCoordinates
  intro w _
  simp only [faceCoordinates,atom,Finsupp.linearCombination_single,one_smul,decodeFace]
  split
  next h => exact atom_valid h.choose_spec.1
  next => exact Submodule.zero_mem _

/-- Decoding cubical words uses only legal physical faces. -/
theorem faceCoordinates_legal (c : Chain (Word L 4)) :
    ∀ p ∈ (faceCoordinates c).support, legalFace p :=
  face_coordinates_valid c

theorem face_roundtrip (hL : 5 ≤ L) (c : Chain (Word L 4)) (deg : ∀ w ∈ c.support, degree w = 2) :
    recode faceKey (faceCoordinates c) = c := by
  apply on_support ((recode faceKey).comp faceCoordinates) LinearMap.id c
  intro w hw
  have h := every_face hL w (deg w hw)
  simp only [LinearMap.comp_apply,faceCoordinates,atom,Finsupp.linearCombination_single,one_smul,
    decodeFace,dite_eq_left h,LinearMap.id_apply]
  exact (recode_atom faceKey h.choose).trans (congrArg atom h.choose_spec.2)

theorem faceKey_injective (hL : 5 ≤ L) {p q : Face (Fin L)} (hp : legalFace p) (hq : legalFace q)
    (eqn : faceKey p = faceKey q) : p = q := by
  obtain ⟨i,j,lt,s⟩ := p; obtain ⟨k,l,lt',t⟩ := q
  obtain ⟨di,si⟩ := word_shape hL {i,j} s (by simpa [legal,legalFace] using hp)
  obtain ⟨dj,sj⟩ := word_shape hL {k,l} t (by simpa [legal,legalFace] using hq)
  change word {i,j} s = word {k,l} t at eqn
  have equalDirs := di.symm.trans ((congrArg dirs eqn).trans dj)
  have same (a : Axis) : a = i ∨ a = j ↔ a = k ∨ a = l := by
    simpa using (show a ∈ ({i,j} : Finset Axis) ↔ a ∈ ({k,l} : Finset Axis) from equalDirs ▸ Iff.rfl)
  have hi := (same i).mp (Or.inl rfl)
  have hk := (same k).mpr (Or.inl rfl)
  have hj := (same j).mp (Or.inr rfl)
  have hik : i=k := le_antisymm
    (hk.elim (fun e => e ▸ le_refl _) (fun e => e ▸ le_of_lt lt))
    (hi.elim (fun e => e ▸ le_refl _) (fun e => e ▸ le_of_lt lt'))
  subst k
  have hjl : j=l := hj.resolve_left lt.ne.symm
  subst l
  rw [eqn,sj] at si; subst s; rfl

theorem physical_roundtrip (hL : 5 ≤ L) {c : FC L} (valid : ∀ p ∈ c.support, legalFace p) :
    faceCoordinates (recode faceKey c) = c := by
  apply on_support (faceCoordinates.comp (recode faceKey)) LinearMap.id c
  intro p hp
  have h : ∃ q, legalFace q ∧ faceKey q = faceKey p := ⟨p,valid p hp,rfl⟩
  rw [LinearMap.comp_apply,recode_atom]
  simp [faceCoordinates,atom,decodeFace,h,faceKey_injective hL h.choose_spec.1 (valid p hp) h.choose_spec.2]

theorem fills_of_word_boundary (hL : 5 ≤ L) (b : EC L) (valid : ∀ e ∈ b.support, legalEdge e)
    (q : Chain (Word L 4)) (deg : ∀ w ∈ q.support, degree w = 2)
    (eqn : d 4 q = recode edgeKey b) : ∃ c, fills b c := by
  let c := faceCoordinates q
  have hc : c ∈ validFaces := face_coordinates_valid _
  have eqc : recode faceKey c = q := face_roundtrip hL q deg
  refine ⟨c,fun _ hp => hc hp,?_⟩
  apply Finsupp.mapDomain_injOn {e | legalEdge e} (fun _ he _ hg h => key_injective hL he hg h)
    (boundary_valid hc) (fun {_} he => valid _ he)
  exact (d_faces c (fun _ hp => hc hp)).symm.trans ((congrArg (d 4) eqc).trans eqn)

theorem short_cycle_fills (hL : 5 ≤ L) (B : ShortBox L) (b : EC L)
    (valid : ∀ e ∈ b.support, legalEdge e) (loc : ∀ e ∈ b.support, localized B e.shape)
    (closed : boundary₁ b = 0) : ∃ c, fills b c := by
  let u := recode edgeKey b
  have hu := encoded_edges hL (fun {_} he => valid _ he) loc
  have hz : d 4 u = 0 := by rw [show d 4 u = _ from d_edges b valid,closed,map_zero]
  obtain ⟨hQ,eqn⟩ := box_exact B.arc (by decide : 0 < 1) u hu hz
  exact fills_of_word_boundary hL b valid _ (fun _ hw => (hQ hw).2) eqn

theorem component_candidates (hL : 5 ≤ L) {s : EC L} (valid : ∀ e ∈ s.support, legalEdge e)
    (closed : boundary₁ s = 0) (C : Finset (Edge (Fin L))) (hc : C ∈ allParts meet s.support)
    {B : ShortBox L} (cover : covers B C) : (candidates C).Nonempty := by
  have ⟨a,ha,eqn⟩ := Finset.mem_image.mp hc
  have sub : C ⊆ s.support := eqn ▸ Finset.filter_subset ..
  have nonempty : C.Nonempty := ⟨a,eqn ▸ Finset.mem_filter.mpr ⟨ha,.refl _⟩⟩
  exact candidates_nonempty nonempty cover (fun e he => valid e (sub he))
    (short_cycle_fills hL B _ (fun e he => valid e (sub (edgeChain_support_le C he)))
      (fun e he => cover e (edgeChain_support_le C he)) (component_closed s closed C hc))

/-- The six physical faces of each elementary cube, extended linearly over F₂. -/
def physicalBoundary₃ : Map (Word L 4) (Face (Fin L)) := faceCoordinates.comp (d 4)

/-- Every term decoded by the physical three-boundary map is a legal physical
face.  This public wrapper exposes the invariant needed by the native
stabilizer layer. -/
theorem physicalBoundary₃_valid (c : Chain (Word L 4)) :
    ∀ p ∈ (physicalBoundary₃ c).support, legalFace p := by
  exact face_coordinates_valid (d 4 c)

/-- The boundary of a legal physical face chain is a legal physical edge
chain. -/
theorem boundary₂_valid_of_faces {c : FC L}
    (hc : ∀ p ∈ c.support, legalFace p) :
    ∀ e ∈ (boundary₂ c).support, legalEdge e := by
  have hmem : c ∈ validFaces := by
    intro p hp
    exact hc p hp
  exact boundary_valid hmem

variable [LinearOrder (Face (Fin L))]

/-- For every physical syndrome and face, under the initial cutoff only, the
original minimum/lex short-branch residue is a sum of boundaries of genuine
three-dimensional cubes. They all belong to the same short torus box. -/
theorem projection_certificate (hL : 32 ≤ L) (s : EC L) (physical : ∃ c, fills s c)
    (f : Face (Fin L)) (hf : legalFace f) (τ : ℕ) (cut : 2*(2*τ+1)<L) (hs : good s τ) :
    let r := localCorrection s + atom f + localCorrection (s + boundaryFace f)
    ∃ (B : ShortBox L) (g : Chain (Word L 4)), g ∈ localChains B.arc 3 ∧
      (∀ p ∈ r.support, legalFace p) ∧ d 4 g = recode faceKey r ∧ physicalBoundary₃ g = r := by
  have size : 5 ≤ L := by omega
  obtain ⟨x,hx,_⟩ := (legal_iff_unique_anchor size _ _).mp hf
  let B := updateBox f x τ cut
  let t := s + boundaryFace f
  obtain ⟨p,hp⟩ := physical
  have valid : s ∈ validEdges := hp.2 ▸ boundary_valid (fun {_} h => hp.1 _ h)
  have closed : boundary₁ s = 0 := hp.2 ▸ boundary_boundary p
  have vf : boundaryFace f ∈ validEdges := fun {_} he => boundary_legal hf _ he
  have vt : t ∈ validEdges := Submodule.add_mem _ valid vf
  have zf : boundary₁ (boundaryFace f) = 0 := by simpa [boundary₂,atom] using boundary_boundary (atom f)
  have zt : boundary₁ t = 0 := by simp [t,closed,zf]
  have pre (C) (hc : C ∈ allParts meet s.support) : (candidates C).Nonempty := by
    obtain ⟨U,_,hu⟩ := hs C hc
    exact component_candidates size (fun _ he => valid he) closed C hc hu
  have post (C) (hc : C ∈ allParts meet t.support) : (candidates C).Nonempty := by
    obtain ⟨U,hu⟩ := (update_locality s f x hx.symm τ cut hs).2.1 C hc
    exact component_candidates size (fun _ he => vt he) zt C hc hu
  let r := localCorrection s + atom f + localCorrection t
  obtain ⟨loc,cycle⟩ := local_residue s f x hx.symm τ cut hs pre post
  have corr (a : EC L) (ha : ∀ C ∈ allParts meet a.support, (candidates C).Nonempty) :
      localCorrection a ∈ validFaces := by
    apply Submodule.sum_mem
    exact fun C hc {_} hp => (localFill_spec (ha C hc)).1.1.1 _ hp
  have vr : r ∈ validFaces := Submodule.add_mem _ (Submodule.add_mem _ (corr s pre) (atom_valid hf)) (corr t post)
  have rz : d 4 (recode faceKey r) = 0 := by
    rw [d_faces r (fun _ h => vr h),show boundary₂ r = 0 from cycle,map_zero]
  obtain ⟨hg,heq⟩ := box_exact B.arc (by decide : 0 < 2) _ (encoded_faces size vr loc) rz
  exact ⟨B,_,hg,fun _ hp => vr hp,heq,
    (congrArg faceCoordinates heq).trans (physical_roundtrip size fun _ h => vr h)⟩

theorem projection_safety (hL : 32 ≤ L) (s : EC L) (physical : ∃ c, fills s c)
    (f : Face (Fin L)) (hf : legalFace f) (τ : ℕ) (cut : 2*(2*τ+1)<L) (hs : good s τ) :
    ∃ (B : ShortBox L) (g : Chain (Word L 4)), g ∈ localChains B.arc 3 ∧
      physicalBoundary₃ g = localCorrection s + atom f + localCorrection (s + boundaryFace f) := by
  obtain ⟨B,g,hg,_,_,eqn⟩ := projection_certificate hL s physical f hf τ cut hs
  exact ⟨B,g,hg,eqn⟩

end
end PaperA.Cubical.Grid
-/
-- P1 END PaperA.ProjectionSafety

-- P1 SOURCE PaperA.TorusHomotopy block
/-
module
public import PaperA.PhysicalCells

/-! Periodic chain homotopy. On a circle the closing edge projects to the
whole fundamental circle, while the other positive edges project to zero. -/
@[expose] public section
namespace PaperA.Cubical.Grid
noncomputable section
open scoped Classical Fin.NatCast
open Tile
variable {L : ℕ} [NeZero L]

def circleP {n} : Tile L → Map (Word L n) (Word L (n+1))
  | vertex _ => cons (vertex 0)
  | edge x => if x.val+1=L then sweep 0 L else 0

def torusP : (n : ℕ) → Map (Word L n) (Word L n)
  | 0 => LinearMap.id
  | n+1 => extend fun a => (circleP a).comp (torusP n)

def torusH : (n : ℕ) → Map (Word L n) (Word L n)
  | 0 => 0
  | n+1 => extend fun a => (match a with
    | vertex x => sweep 0 x.val
    | edge _ => 0) + (circleP a).comp (torusH n)

theorem p_cons {n} (a : Tile L) (c : Chain (Word L n)) :
    torusP (n+1) (cons a c) = circleP a (torusP n c) := by rw [torusP,extend_cons]; rfl
theorem h_vertex {n} (x : Fin L) (c : Chain (Word L n)) :
    torusH (n+1) (cons (vertex x) c) = sweep 0 x.val c + cons (vertex 0) (torusH n c) := by
  rw [torusH,extend_cons]; rfl
theorem h_edge {n} (x : Fin L) (c : Chain (Word L n)) :
    torusH (n+1) (cons (edge x) c) = circleP (edge x) (torusH n c) := by
  rw [torusH,extend_cons]; simp

theorem d_circleP {n} (a : Tile L) (c : Chain (Word L n)) :
    d (n+1) (circleP a c) = circleP a (d n c) := by
  cases a with
  | vertex x => exact d_vertex _ _
  | edge x =>
    simp only [circleP]
    split
    · rw [d_sweep]; simp [add_assoc,ZModModule.add_self]
    · simp

private theorem sweep_step {n} (x : Fin L) (c : Chain (Word L n)) :
    sweep 0 x.val c + sweep 0 (x+1).val c = cons (edge x) c + circleP (edge x) c := by
  by_cases last : x.val+1 = L
  · have zero : x + 1 = 0 := by
      have h := congrArg (fun z : ℕ => (z : Fin L)) last
      simpa using h
    have step := sweep_succ (0 : Fin L) x.val c
    rw [last] at step
    rw [circleP,ite_eq_left last,step,zero]
    simp only [Fin.val_zero,sweep,Finset.range_zero,Finset.sum_empty,LinearMap.zero_apply,add_zero,
      Fin.cast_val_eq_self,zero_add]
    rw [add_left_comm,ZModModule.add_self,add_zero]
  · rw [circleP,ite_eq_right last,LinearMap.zero_apply,add_zero,
      Fin.val_add_one_of_lt' (by omega),sweep_succ,← add_assoc,ZModModule.add_self,zero_add]
    simp

private theorem twice {A : Type*} (a b z : Chain A) :
    (a+z)+(b+z)=a+b := by
  calc _ = a+b+(z+z) := by ac_rfl
       _ = _ := by simp [ZModModule.add_self]

theorem torus_homotopy (n : ℕ) (c : Chain (Word L n)) :
    d n (torusH n c) + torusH n (d n c) = c + torusP n c := by
  induction n with
  | zero => simp [d,torusH,torusP,ZModModule.add_self]
  | succ n ih =>
    let F := ((d (L:=L) (n+1)).comp (torusH (n+1))) + ((torusH (n+1)).comp (d (n+1)))
    let K := LinearMap.id + torusP (L:=L) (n+1)
    suffices atoms : ∀ a ∈ c.support, F (atom a) = K (atom a) by
      simpa only [F,K,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.id_apply] using on_support F K c atoms
    rintro ⟨a,w⟩ _
    simp only [F,K,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.id_apply,← cons_atom (n:=n) a w]
    let b := atom w
    cases a with
    | vertex x =>
      rw [h_vertex,map_add,d_sweep,d_vertex,d_vertex,h_vertex,p_cons]
      simp only [Fin.cast_val_eq_self,zero_add,circleP]
      have hh := congrArg (cons (vertex (0:Fin L))) (ih b)
      rw [map_add,map_add] at hh
      generalize sweep 0 x.val (d n (atom w)) = t
      change (t + _ + _ + _) + (t + _) = _
      calc
        _ = (cons (vertex x) b + cons (vertex 0) b +
          (cons (vertex 0) (d n (torusH n b)) + cons (vertex 0) (torusH n (d n b)))) + (t+t) := by ac_rfl
        _ = _ := by
          rw [hh,ZModModule.add_self,add_zero]
          calc _ = (cons (vertex x) b + cons (vertex 0) (torusP n b)) +
                   (cons (vertex 0) b + cons (vertex 0) b) := by ac_rfl
               _ = _ := by rw [ZModModule.add_self,add_zero]
    | edge x =>
      rw [h_edge,d_circleP,d_edge,map_add,map_add,h_edge,h_vertex,h_vertex,p_cons]
      change _ = cons (edge x) b + circleP (edge x) (torusP n b)
      calc
        _ = circleP (edge x) (d n (torusH n b) + torusH n (d n b)) +
          ((sweep 0 x.val b + cons (vertex 0) (torusH n b)) +
           (sweep 0 (x+1).val b + cons (vertex 0) (torusH n b))) := by rw [map_add]; ac_rfl
        _ = _ := by
          rw [twice,sweep_step,ih,map_add]
          calc _ = (cons (edge x) b + circleP (edge x) (torusP n b)) +
                   (circleP (edge x) b + circleP (edge x) b) := by ac_rfl
               _ = _ := by rw [ZModModule.add_self,add_zero]

def grade {n} (q : ℕ) : Submodule (ZMod 2) (Chain (Word L n)) :=
  Finsupp.supported _ _ {w | degree w = q}

omit [NeZero L] in
theorem grade_atom {n} (w : Word L n) : atom w ∈ grade (degree w) := by
  intro v hv
  exact Finset.mem_singleton.mp (Finsupp.support_single_subset hv) ▸ rfl

omit [NeZero L] in
private theorem grade_cons {n q} (a : Tile L) {c : Chain (Word L n)} (h : c ∈ grade q) :
    cons a c ∈ grade (match a with | vertex _ => q | edge _ => q+1) := by
  intro w hw
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
  cases a <;> simp [degree,show degree v = q from h hv]

private theorem grade_sweep {n q} (j : ℕ) {c : Chain (Word L n)} (h : c ∈ grade q) :
    sweep 0 j c ∈ grade (q+1) := by
  rw [sweep,LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun t _ => grade_cons (edge _) h

private theorem torusP_atom_grade {n : ℕ} (w : Word L n) :
    torusP n (atom w) ∈ grade (degree w) := by
  induction n with
  | zero => exact grade_atom w
  | succ n ih =>
    obtain ⟨a, w⟩ := w
    rw [← cons_atom (n := n) a w, p_cons]
    cases a with
    | vertex _ => exact grade_cons (vertex 0) (ih w)
    | edge x =>
      simp only [circleP]
      split
      · exact grade_sweep L (ih w)
      · rw [LinearMap.zero_apply]
        exact Submodule.zero_mem _

/-- The periodic chain projection preserves the grading on all chains. -/
theorem torusP_grade {n q : ℕ} {c : Chain (Word L n)} (hc : c ∈ grade q) :
    torusP n c ∈ grade q := by
  rw [← expand_atoms c, map_sum]
  apply Submodule.sum_mem
  intro w hw
  rw [map_smul, ← show degree w = q from hc hw]
  exact Submodule.smul_mem _ _ (torusP_atom_grade w)

private theorem h_grade_atom {n} (w : Word L n) : torusH n (atom w) ∈ grade (degree w+1) := by
  induction n with
  | zero => exact Submodule.zero_mem _
  | succ n ih =>
    obtain ⟨a,w⟩ := w
    rw [← cons_atom a w]
    cases a with
    | vertex x =>
      rw [h_vertex]; exact Submodule.add_mem _ (grade_sweep _ (grade_atom w)) (grade_cons (vertex 0) (ih w))
    | edge x =>
      rw [h_edge,circleP]; split
      · exact grade_sweep L (ih w)
      · exact Submodule.zero_mem _

theorem torusH_grade {n q} {c : Chain (Word L n)} (hc : c ∈ grade q) : torusH n c ∈ grade (q+1) := by
  rw [← expand_atoms c,map_sum]
  apply Submodule.sum_mem
  intro w hw
  rw [map_smul,← show degree w = q from hc hw]
  exact Submodule.smul_mem _ _ (h_grade_atom w)

end
end PaperA.Cubical.Grid
-/
-- P1 END PaperA.TorusHomotopy

-- P1 SOURCE PaperA.TorusWinding block
/-
module
public import PaperA.DecoderAgreement
public import PaperA.TorusHomotopy

@[expose] public section
namespace PaperA.Cubical.Grid
noncomputable section
open scoped Classical Fin.NatCast
variable {L : ℕ} [NeZero L]

private theorem is_last (x : Fin L) : x.val+1 = L ↔ x = -1 := by
  constructor
  · intro h
    have z : x+1 = 0 := by simpa using congrArg (fun k : ℕ => (k : Fin L)) h
    exact eq_neg_of_add_eq_zero_left z
  · intro h
    by_contra hn
    have v := Fin.val_add_one_of_lt' (by omega : x.val+1 < L)
    rw [h,neg_add_cancel,Fin.val_zero] at v
    omega

private theorem cut_pair (size : 5 ≤ L) (x : Fin L) :
    (min x (x+1),max x (x+1)) = (0,-1) ↔ x.val+1=L := by
  by_cases last : x.val+1=L
  · have eq := (is_last x).mp last
    have z : x+1=0 := by rw [eq,neg_add_cancel]
    rw [z, min_eq_right (Fin.zero_le _), max_eq_left (Fin.zero_le _)]
    exact ⟨fun _ => last,fun _ => congrArg (fun a : Fin L => ((0 : Fin L),a)) eq⟩
  · have v := Fin.val_add_one_of_lt' (by omega : x.val+1<L)
    have lt : x < x+1 := Fin.lt_def.mpr (by omega)
    simp only [min_eq_left lt.le,max_eq_right lt.le,Prod.mk.injEq,last,iff_false]
    rintro ⟨h₁,h₂⟩
    have top := (is_last (x+1)).mpr h₂
    have lo : x.val = 0 := congrArg Fin.val h₁
    omega

def circleClass (k : Axis) : Chain (Word L 4) := torusP 4 (atom (native {k} (fun _ => -1)))

private theorem p_atom {n} (a : Tile L) (w : Word L n) :
    torusP (n+1) (atom (Prod.mk a w : Word L (n+1))) = circleP a (torusP n (atom w)) := by
  rw [← cons_atom (n:=n),p_cons]

private theorem p_native (k : Axis) (x : Vertex L) :
    torusP 4 (atom (native {k} x)) = if (x k).val+1=L then circleClass k else 0 := by
  have last := (is_last (-1 : Fin L)).mpr rfl
  by_cases h : (x k).val+1=L <;> fin_cases k <;>
    simp_all [circleClass,native,four,p_atom (n:=3),p_atom (n:=2),p_atom (n:=1),p_atom (n:=0),
      circleP,show torusP (L:=L) 0 = LinearMap.id from rfl]

theorem projection_of_edge (size : 5 ≤ L) (e : Edge (Fin L)) (he : legalEdge e) :
    torusP 4 (atom (edgeKey e)) = cutValue e.axis e • circleClass e.axis := by
  obtain ⟨k,s⟩ := e
  have hl : legal (· ∈ ({k} : Finset Axis)) s := by simpa [legalEdge,legal] using he
  obtain ⟨x,hx,_⟩ := (legal_iff_unique_anchor size _ _).mp hl
  subst s
  change torusP 4 (atom (word {k} _)) = _
  rw [word_realize size,p_native]
  by_cases last : (x k).val+1=L <;> simp [cutValue,cellShape,cut_pair size,last]

theorem torus_projection (size : 5 ≤ L) (b : EC L) (valid : ∀ e ∈ b.support, legalEdge e) :
    torusP 4 (recode edgeKey b) = ∑ k, winding k b • circleClass k := by
  let F := (torusP (L:=L) 4).comp (recode edgeKey)
  let K := ∑ k : Axis, (winding (L:=L) k).smulRight (circleClass (L:=L) k)
  suffices eqn : F b = K b by simpa [F,K,LinearMap.sum_apply,LinearMap.smulRight_apply] using eqn
  apply on_support F K b
  intro e he
  have sum : ∑ k : Axis, cutValue k e • circleClass (L:=L) k = cutValue e.axis e • circleClass (L:=L) e.axis := by
    apply Finset.sum_eq_single e.axis
    · intro k _ hk; simp [cutValue,Ne.symm hk]
    · simp
  simpa [F,K,winding,LinearMap.sum_apply,atom,recode,Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single] using (projection_of_edge size e (valid e he)).trans sum.symm

theorem physical_iff_even_zero_winding (size : 5 ≤ L) (b : EC L)
    (valid : ∀ e ∈ b.support, legalEdge e) :
    (∃ c, fills b c) ↔ boundary₁ b = 0 ∧ ∀ k, winding k b = 0 := by
  constructor
  · rintro ⟨c,_,rfl⟩
    exact ⟨boundary_boundary c,fun k => winding_boundary k c⟩
  · rintro ⟨closed,zero⟩
    let u := recode edgeKey b
    have hu : u ∈ grade 1 := by
      intro w hw
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
      obtain ⟨dirsEq,_⟩ := word_shape size {e.axis} e.shape (by simpa [legal,legalEdge] using valid e he)
      change degree (edgeKey e) = 1
      simp [degree_dirs,edgeKey,dirsEq]
    have dz : d 4 u = 0 := by rw [show d 4 u = _ from d_edges b valid,closed,map_zero]
    have pz : torusP 4 u = 0 := by simp [u,torus_projection size b valid,zero]
    apply fills_of_word_boundary size b valid (torusH 4 u) (fun _ hw => (torusH_grade hu) hw)
    simpa only [dz,map_zero,pz,add_zero] using torus_homotopy 4 u

end
end PaperA.Cubical.Grid
-/
-- P1 END PaperA.TorusWinding
