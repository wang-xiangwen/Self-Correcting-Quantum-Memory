module

public import PaperA.NativeBoundedProfileLifetime

/-!
# VI.2 · Uniform bounded-coefficient loss

Paper label: sharp:cor:inhomogeneous.

Checked Lean declarations:
- `PaperA.LowTemperature.native_paper_bounded_profile_lifetime`

The following Lean source blocks belong to this result. The build restores each
block to its original module so that shared imports and private declarations
retain their original scope.
-/

-- P1 SOURCE PaperA.FKFreeBoxArmCover block
/-
module

public import PaperA.FKLocalArmDensity
public import PaperA.FKDecreasingTilt
public import PaperA.IsingStaticClosingBond

/-! The finite midplane covering in Severo's free-box arm estimate. -/

@[expose] public section
namespace PaperA.FK.LocalArmDensity

noncomputable section
open scoped BigOperators Classical
open PaperA.Cubical PaperA.Ising PaperA.Ising.FreeLatticeBox PaperA.NativeCellGap

/-- Internal crossings between the two normal faces of the centered rectangle
of tangential radius `L` and normal radius `d`, inside the free cube of radius `T`. -/
def FreeTransverseCrossing (T L d : ℕ) (ω : Finset (BoxBond T)) : Prop :=
  let inside (v : BoxVertex T) :=
    ∀ j, nearPort (if j = Fin.last 3 then d else L) T (CubeCoord v j)
  ∃ u v : BoxVertex T, inside u ∧ inside v ∧
    CubeCoord u (Fin.last 3) + d = T ∧ CubeCoord v (Fin.last 3) = T + d ∧
    Relation.ReflTransGen (fun x y => Step (boxGraph T) ω x y ∧ inside x ∧ inside y) u v

theorem FreeTransverseCrossing.mono {T L d : ℕ} {a b : Finset (BoxBond T)} (hab : a ⊆ b) :
    FreeTransverseCrossing T L d a → FreeTransverseCrossing T L d b := by
  rintro ⟨u,v,hu,hv,low,high,path⟩
  refine ⟨u,v,hu,hv,low,high,Relation.ReflTransGen.mono (fun _ _ h => ?_) _ _ path⟩
  obtain ⟨e,he,ends⟩ := h.1
  exact ⟨⟨e,hab he,ends⟩,h.2⟩

private abbrev MidplaneIndex (T m : ℕ) := Fin 3 → Fin (2*T/m+1)

private def midplaneCenter (T m : ℕ) (i : MidplaneIndex T m) : LiftedVertex :=
  Fin.lastCases T (fun j => (i j).val*m)

private theorem midplaneCenter_last (T m : ℕ) (i : MidplaneIndex T m) :
    midplaneCenter T m i (Fin.last 3) = T := Fin.lastCases_last

private theorem midplaneCenter_castSucc (T m : ℕ) (i : MidplaneIndex T m) (j : Fin 3) :
    midplaneCenter T m i j.castSucc = (i j).val*m := Fin.lastCases_castSucc j

private theorem midplaneCenter_le (T m : ℕ) (i : MidplaneIndex T m) (j : Axis) :
    midplaneCenter T m i j ≤ 2*T := by
  induction j using Fin.lastCases with
  | last =>
    rw [midplaneCenter_last]
    omega
  | cast j =>
    have hi : (i j).val ≤ 2*T/m := Nat.le_of_lt_succ (i j).isLt
    simpa only [midplaneCenter_castSucc] using
      (Nat.mul_le_mul_right m hi).trans (Nat.div_mul_le_self (2*T) m)

private theorem midplane_cover {T m : ℕ} (hm : 0 < m) (v : BoxVertex T)
    (height : CubeCoord v (Fin.last 3) = T) :
    ∃ i : MidplaneIndex T m, fineCube (midplaneCenter T m i) m (CubeCoord v) := by
  let i : MidplaneIndex T m := fun j =>
    ⟨CubeCoord v j.castSucc/m, Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt_succ (v j.castSucc).isLt))⟩
  refine ⟨i, fun j => ?_⟩
  induction j using Fin.lastCases with
  | last =>
    rw [midplaneCenter_last, height]
    exact ⟨Nat.le_add_right .., Nat.le_add_right ..⟩
  | cast j =>
    let x := CubeCoord v j.castSucc
    have hx := Nat.mod_add_div x m
    have small := Nat.mod_lt x hm
    rw [midplaneCenter_castSucc]
    change nearPort m (x/m*m) x
    unfold nearPort
    rw [Nat.mul_comm (x/m) m]
    omega

private theorem reach_suffix_at_height {T z : ℕ} {ω : Finset (BoxBond T)}
    {u v : BoxVertex T} (h : Reach (boxGraph T) ω u v)
    (low : CubeCoord u (Fin.last 3) ≤ z) (high : z ≤ CubeCoord v (Fin.last 3)) :
    ∃ w, CubeCoord w (Fin.last 3) = z ∧ Reach (boxGraph T) ω w v := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨v, le_antisymm low high, .refl⟩
  | @head u w step rest ih =>
    by_cases hz : CubeCoord u (Fin.last 3) = z
    · exact ⟨u,hz,rest.head step⟩
    · have hstep := (boxStep_unit u w step (Fin.last 3)).1
      change CubeCoord w (Fin.last 3) ≤ CubeCoord u (Fin.last 3)+1 at hstep
      exact ih (by omega)

private def translatedMidplaneArm (T m d : ℕ) (i : MidplaneIndex T m)
    (ω : Finset (BoxBond T)) : Prop :=
  ∃ u v : BoxVertex T, fineCube (midplaneCenter T m i) m (CubeCoord u) ∧
    fineCubeBoundary (midplaneCenter T m i) d (CubeCoord v) ∧ Reach (boxGraph T) ω u v

private theorem translatedMidplaneArm_mono {T m d : ℕ} (i : MidplaneIndex T m)
    {a b : Finset (BoxBond T)} (hab : a ⊆ b) :
    translatedMidplaneArm T m d i a → translatedMidplaneArm T m d i b := by
  rintro ⟨u,v,hu,hv,h⟩
  exact ⟨u,v,hu,hv,reach_mono _ hab h⟩

private theorem transverseCrossing_hits_cover {T L d m : ℕ} (hm : 0 < m) (hmd : m ≤ d)
    {ω : Finset (BoxBond T)} (crossing : FreeTransverseCrossing T L d ω) :
    ∃ i, translatedMidplaneArm T m d i ω := by
  obtain ⟨u,v,_,_,low,high,path⟩ := crossing
  have reach : Reach (boxGraph T) ω u v := Relation.ReflTransGen.mono (fun _ _ h => h.1) _ _ path
  obtain ⟨w, height, suffix⟩ := reach_suffix_at_height reach
    (by omega : CubeCoord u (Fin.last 3) ≤ T) (by omega : T ≤ CubeCoord v (Fin.last 3))
  obtain ⟨i, hi⟩ := midplane_cover hm w height
  have starts : fineCube (midplaneCenter T m i) d (CubeCoord w) := by
    intro j
    have hj := hi j
    unfold nearPort at hj ⊢
    omega
  have exits : ∃ j, midplaneCenter T m i j + d ≤ CubeCoord v j ∨
      CubeCoord v j + d ≤ midplaneCenter T m i j :=
    ⟨Fin.last 3, Or.inl (by rw [midplaneCenter_last, high])⟩
  obtain ⟨b,hb,stopped⟩ := fineCubeReach_boundary_of_exit boxStep_unit starts exits suffix
  exact ⟨i,w,b,hi,hb,Relation.ReflTransGen.mono (fun _ _ h => h.1) _ _ stopped⟩

private theorem graphEvent_decreasing_inter {V E : Type*} [Fintype V] [Fintype E]
    (G : Graph V E) {p : E → ℝ} (hp : admissible p)
    (A B : Finset E → Prop)
    (hA : ∀ a b, a ⊆ b → A b → A a) (hB : ∀ a b, a ⊆ b → B b → B a) :
    graphEvent G p A * graphEvent G p B ≤ graphEvent G p (fun ω => A ω ∧ B ω) := by
  have h := graphEvent_inter_le_mul G hp (fun ω => ¬ A ω) B
    (fun a b hab ha hb => ha (hA a b hab hb)) hB
  rw [graphEvent_compl G hp A] at h
  have split : graphEvent G p (fun ω => A ω ∧ B ω) +
      graphEvent G p (fun ω => ¬ A ω ∧ B ω) = graphEvent G p B := by
    unfold graphEvent
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ω _
    by_cases ha : A ω <;> by_cases hb : B ω <;> simp [ha,hb]
  linarith only [h,split]

private theorem graphEvent_decreasing_prod {V E I : Type*} [Fintype V] [Fintype E]
    (G : Graph V E) {p : E → ℝ} (hp : admissible p)
    (S : Finset I) (A : I → Finset E → Prop)
    (dec : ∀ i a b, a ⊆ b → A i b → A i a) :
    (∏ i ∈ S, graphEvent G p (A i)) ≤
      graphEvent G p (fun ω => ∀ i ∈ S, A i ω) := by
  induction S using Finset.induction_on with
  | empty => simp [graphEvent, graphLaw_sum G hp]
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi]
    have nonneg : 0 ≤ graphEvent G p (A i) := by
      apply Finset.sum_nonneg
      intro ω _
      split
      · exact graphLaw_nonneg G hp _
      · exact le_rfl
    simp only [Finset.forall_mem_insert]
    exact (mul_le_mul_of_nonneg_left ih nonneg).trans
      (graphEvent_decreasing_inter G hp (A i) (fun ω => ∀ j ∈ S, A j ω)
        (dec i) (fun a b hab ha j hj => dec j a b hab (ha j hj)))

private theorem midplaneIndex_card_mul_le (T m : ℕ) (hmT : m ≤ T) :
    (Fintype.card (MidplaneIndex T m) : ℝ) * (m : ℝ)^3 ≤ 27 * (T : ℝ)^3 := by
  have widthNat : (2*T/m+1)*m ≤ 3*T := by
    rw [Nat.add_mul, Nat.one_mul]
    have := Nat.div_mul_le_self (2*T) m
    omega
  have widthReal : ((2*T/m+1 : ℕ) : ℝ) * (m : ℝ) ≤ 3*(T : ℝ) := by
    exact_mod_cast widthNat
  simp only [MidplaneIndex, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  calc
    _ = (((2*T/m+1 : ℕ) : ℝ)*(m : ℝ))^3 := by ring
    _ ≤ (3*(T : ℝ))^3 := pow_le_pow_left₀ (by positivity) widthReal _
    _ = _ := by ring

private theorem translatedArm_le_centered {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) {T m d d' : ℕ}
    (i : MidplaneIndex T m) (hmd : m ≤ d') (hdd : d' ≤ d) :
    graphEvent (boxGraph T) (fun _ => p) (translatedMidplaneArm T m d i) ≤
      graphEvent (boxGraph (2*T)) (fun _ => p) (FreeArm (2*T) m d') := by
  let c := midplaneCenter T m i
  let e : (boxGraph T).Embedding (boxGraph (2*T)) :=
    offsetEmbedding (fun j => 2*T-c j) (fun j => by omega)
  have coordinate (u : BoxVertex T) (j : Axis) : CubeCoord (e.vertex u) j + c j = CubeCoord u j + 2*T := by
    change (u j).val + (2*T-c j) + c j = (u j).val + 2*T
    have := midplaneCenter_le T m i j
    change c j ≤ 2*T at this
    omega
  apply (graphEvent_restrict_ge e (fun _ => hp) (translatedMidplaneArm T m d i)
    (fun _ _ hab => translatedMidplaneArm_mono i hab)).trans
  apply graphEvent_mono_event _ (fun _ => hp)
  rintro ω ⟨u,v,hu,hv,connection⟩
  have start : fineCube (fun _ => 2*T) m (CubeCoord (e.vertex u)) := by
    intro j
    have hj := hu j
    change nearPort m (c j) (CubeCoord u j) at hj
    have he := coordinate u j
    change nearPort m (2*T) (CubeCoord (e.vertex u) j)
    unfold nearPort at hj ⊢
    exact ⟨by omega, by omega⟩
  have start' : fineCube (fun _ => 2*T) d' (CubeCoord (e.vertex u)) := by
    intro j
    have hj := start j
    change nearPort m (2*T) (CubeCoord (e.vertex u) j) at hj
    change nearPort d' (2*T) (CubeCoord (e.vertex u) j)
    unfold nearPort at hj ⊢
    exact ⟨by omega, by omega⟩
  obtain ⟨j,ends⟩ := hv.2
  change CubeCoord v j = c j + d ∨ c j = CubeCoord v j + d at ends
  have he := coordinate v j
  have exit : ∃ j, 2*T + d' ≤ CubeCoord (e.vertex v) j ∨
      CubeCoord (e.vertex v) j + d' ≤ 2*T := ⟨j, by omega⟩
  have path := StaticWinding.reach_restrict_image e ω connection
  obtain ⟨z,hz,stopped⟩ := fineCubeReach_boundary_of_exit boxStep_unit start' exit path
  exact ⟨e.vertex u,z,start,hz,Relation.ReflTransGen.mono (fun _ _ h => h.1) _ _ stopped⟩

set_option maxHeartbeats 1500000 in
/-- A bound of order `exp(-λ*T^3)` on failure to cross the rectangle gives a
centered arm bound of order `exp(-(λ/27)*m^3)` in the doubled free cube. -/
theorem freeArm_failure_le_of_transverse_disconnection {p rate : ℝ} (hp : 0 ≤ p ∧ p ≤ 1)
    (hRate : 0 ≤ rate) {T L m d d' : ℕ} (hm : 0 < m) (hmT : m ≤ T) (hmd : m ≤ d')
    (hdd : d' ≤ d)
    (surface : graphEvent (boxGraph T) (fun _ => p) (fun ω => ¬ FreeTransverseCrossing T L d ω)
      ≤ Real.exp (-(rate*(T : ℝ)^3))) :
    graphEvent (boxGraph (2*T)) (fun _ => p) (fun ω => ¬ FreeArm (2*T) m d' ω) ≤
      Real.exp (-(rate/27*(m : ℝ)^3)) := by
  let Q (i : MidplaneIndex T m) (ω : Finset (BoxBond T)) := ¬ translatedMidplaneArm T m d i ω
  have joint := graphEvent_decreasing_prod (boxGraph T) (fun _ => hp) Finset.univ Q
    (fun i a b hab hb ha => hb (translatedMidplaneArm_mono i hab ha))
  have included := graphEvent_mono_event (boxGraph T) (fun _ => hp)
    (A := fun ω => ∀ i ∈ (Finset.univ : Finset (MidplaneIndex T m)), Q i ω)
    (B := fun ω => ¬ FreeTransverseCrossing T L d ω) (fun ω all crossing => by
      obtain ⟨i,hi⟩ := transverseCrossing_hits_cover hm (hmd.trans hdd) crossing
      exact all i (Finset.mem_univ i) hi)
  have allFail := joint.trans (included.trans surface)
  by_contra! h
  have test (i : MidplaneIndex T m) :
      Real.exp (-(rate/27*(m : ℝ)^3)) < graphEvent (boxGraph T) (fun _ => p) (Q i) := by
    have comparison := translatedArm_le_centered hp i hmd hdd
    rw [graphEvent_compl _ (fun _ => hp)] at h
    unfold Q
    rw [graphEvent_compl _ (fun _ => hp)]
    linarith only [comparison,h]
  have strict := Finset.prod_lt_prod_of_nonempty₀
    (s := (Finset.univ : Finset (MidplaneIndex T m)))
    (fun _ _ => Real.exp_pos (-(rate/27*(m : ℝ)^3))) (fun i _ => test i) Finset.univ_nonempty
  have lower : Real.exp (-(rate*(T : ℝ)^3)) ≤
      ∏ _i : MidplaneIndex T m, Real.exp (-(rate/27*(m : ℝ)^3)) := by
    rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have count := mul_le_mul_of_nonneg_left (midplaneIndex_card_mul_le T m hmT)
      (show 0 ≤ rate/27 by positivity)
    linarith only [count, show rate/27 * (27*(T : ℝ)^3) = rate*(T : ℝ)^3 by ring,
      show rate/27 * ((Fintype.card (MidplaneIndex T m) : ℝ) * (m : ℝ)^3) =
        (Fintype.card (MidplaneIndex T m) : ℝ)*(rate/27*(m : ℝ)^3) by ring]
  exact (not_lt_of_ge (allFail.trans lower)) strict

end
end PaperA.FK.LocalArmDensity
-/
-- P1 END PaperA.FKFreeBoxArmCover

-- P1 SOURCE PaperA.FKFreeBoxIncidentLaw block
/-
module

public import PaperA.FKFreeLeafMarginal
public import PaperA.IsingXiBoxOffsets

/-! Identify the incident-edge convention of a free lattice cube with its
internal graph and one pendant edge for each exterior neighbor. -/

@[expose] public section
namespace PaperA.Ising.FreeLatticeBox

noncomputable section
open scoped Classical
open PaperA.FK PaperA.Cubical

/-- The interior endpoint specifies the other three coordinates of the
exterior neighbor. The two sides of each face are distinguished even at radius zero. -/
@[ext] structure IncidentLeaf (T : ℕ) where
  axis : Axis
  lower : Bool
  inside : BoxVertex T
  onFace : (inside axis).val = if lower then 0 else 2*T

instance (T : ℕ) : Finite (IncidentLeaf T) :=
  Finite.of_injective (fun x : IncidentLeaf T => (x.axis,x.lower,x.inside)) (by
    intro a b eq
    exact IncidentLeaf.ext (congrArg Prod.fst eq)
      (congrArg (fun z => z.2.1) eq) (congrArg (fun z => z.2.2) eq))

instance (T : ℕ) : Fintype (IncidentLeaf T) := Fintype.ofFinite _

/-- The radius-`T` cube in the next larger cube, after shifting all coordinates by one. -/
def boxInner (T : ℕ) : (boxGraph T).Embedding (boxGraph (T+1)) :=
  offsetEmbedding (fun _ => 1) (fun _ => by omega)

@[simp] theorem boxInner_val {T : ℕ} (u : BoxVertex T) (j : Axis) :
    ((boxInner T).vertex u j).val = (u j).val+1 := rfl

def incidentLeafVertex {T : ℕ} (x : IncidentLeaf T) : BoxVertex (T+1) :=
  Function.update ((boxInner T).vertex x.inside) x.axis
    ⟨if x.lower then 0 else 2*(T+1), by split <;> omega⟩

theorem incidentLeafVertex_val {T : ℕ} (x : IncidentLeaf T) (j : Axis) :
    (incidentLeafVertex x j).val =
      if j = x.axis then (if x.lower then 0 else 2*(T+1)) else (x.inside j).val+1 := by
  by_cases same : j = x.axis
  · subst j
    simp [incidentLeafVertex]
  · simp [incidentLeafVertex, same]

private theorem incidentLeaf_far {T : ℕ} (x : IncidentLeaf T) (u : BoxVertex T) :
    incidentLeafVertex x ≠ (boxInner T).vertex u := by
  intro eq
  have h := congrArg (fun v : BoxVertex (T+1) => (v x.axis).val) eq
  rw [incidentLeafVertex_val, ite_eq_left rfl, boxInner_val] at h
  have fit := (u x.axis).isLt
  split at h <;> omega

private theorem incidentLeafVertex_injective (T : ℕ) :
    Function.Injective (incidentLeafVertex (T := T)) := by
  intro a b eq
  have normal := congrArg (fun v : BoxVertex (T+1) => (v a.axis).val) eq
  rw [incidentLeafVertex_val, ite_eq_left rfl, incidentLeafVertex_val] at normal
  have axis : a.axis = b.axis := by
    by_contra ne
    rw [ite_eq_right ne] at normal
    have fit := (b.inside a.axis).isLt
    split at normal <;> omega
  rw [ite_eq_left axis] at normal
  have side : a.lower = b.lower := by
    cases ha : a.lower <;> cases hb : b.lower <;> simp [ha,hb] at normal ⊢
  apply IncidentLeaf.ext axis side
  funext j
  apply Fin.ext
  by_cases hj : j = a.axis
  · rw [hj, a.onFace, axis, b.onFace, side]
  · have h := congrArg (fun v : BoxVertex (T+1) => (v j).val) eq
    rw [incidentLeafVertex_val, incidentLeafVertex_val, ite_eq_right hj,
      ite_eq_right (by rwa [← axis])] at h
    omega

def incidentLeafBond {T : ℕ} (x : IncidentLeaf T) : BoxBond (T+1) :=
  ⟨(x.axis, if x.lower then incidentLeafVertex x else (boxInner T).vertex x.inside), by
    cases hl : x.lower
    · have h := (x.inside x.axis).isLt
      simpa only [hl, Bool.false_eq_true, ite_false, boxInner_val] using
        (show (x.inside x.axis).val+1 < 2*(T+1) by omega)
    · simp [hl, incidentLeafVertex_val]⟩

private theorem incidentLeafBond_dst {T : ℕ} (x : IncidentLeaf T) :
    (boxGraph (T+1)).dst (incidentLeafBond x) =
      if x.lower then (boxInner T).vertex x.inside else incidentLeafVertex x := by
  funext j
  apply Fin.ext
  rw [boxGraph_dst_val]
  change ((if x.lower then incidentLeafVertex x else (boxInner T).vertex x.inside) j).val
      + (if j = x.axis then 1 else 0) = _
  have face := x.onFace
  cases hl : x.lower <;> by_cases hj : j = x.axis <;>
    simp [hl, hj, incidentLeafVertex_val] at face ⊢ <;> omega

def boxIncidentGraph (T : ℕ) : Graph (BoxVertex T ⊕ IncidentLeaf T) (BoxBond T ⊕ IncidentLeaf T) :=
  (boxGraph T).attachLeaves IncidentLeaf.inside IncidentLeaf.lower

def boxIncidentVertex (T : ℕ) : (BoxVertex T ⊕ IncidentLeaf T) ↪ BoxVertex (T+1) where
  toFun := Sum.elim (boxInner T).vertex incidentLeafVertex
  inj' := by
    intro a b eq
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl ((boxInner T).vertex.injective eq)
      | inr b => exact (incidentLeaf_far b a eq.symm).elim
    | inr a =>
      cases b with
      | inl b => exact (incidentLeaf_far a b eq).elim
      | inr b => exact congrArg Sum.inr (incidentLeafVertex_injective T eq)

def boxIncidentBond (T : ℕ) : BoxBond T ⊕ IncidentLeaf T → BoxBond (T+1) :=
  Sum.elim (boxInner T).edge incidentLeafBond

private theorem incidentBond_src (T : ℕ) (e : BoxBond T ⊕ IncidentLeaf T) :
    (boxGraph (T+1)).src (boxIncidentBond T e) = boxIncidentVertex T ((boxIncidentGraph T).src e) := by
  cases e with
  | inl e => exact (boxInner T).src_eq e
  | inr x => cases h : x.lower <;> simp [boxIncidentBond, incidentLeafBond, boxGraph,
      boxIncidentGraph, Graph.attachLeaves, boxIncidentVertex, h]

private theorem incidentBond_dst (T : ℕ) (e : BoxBond T ⊕ IncidentLeaf T) :
    (boxGraph (T+1)).dst (boxIncidentBond T e) = boxIncidentVertex T ((boxIncidentGraph T).dst e) := by
  cases e with
  | inl e => exact (boxInner T).dst_eq e
  | inr x => cases h : x.lower <;> simp [boxIncidentBond, incidentLeafBond_dst,
      boxIncidentGraph, Graph.attachLeaves, boxIncidentVertex, h]

/-- Every incident bond is read as an actual unit edge in the next larger cube. -/
def boxIncidentIntoNext (T : ℕ) : (boxIncidentGraph T).Embedding (boxGraph (T+1)) where
  vertex := boxIncidentVertex T
  edge := ⟨boxIncidentBond T, by
    intro e f eq
    have src := (boxIncidentVertex T).injective ((incidentBond_src T e).symm.trans
      ((congrArg (boxGraph (T+1)).src eq).trans (incidentBond_src T f)))
    have dst := (boxIncidentVertex T).injective ((incidentBond_dst T e).symm.trans
      ((congrArg (boxGraph (T+1)).dst eq).trans (incidentBond_dst T f)))
    rcases e with (e | e) <;> rcases f with (f | f)
    · exact congrArg Sum.inl ((boxInner T).edge.injective eq)
    · cases h : f.lower <;>
        simp [boxIncidentGraph, Graph.attachLeaves, h] at src dst
    · cases h : e.lower <;>
        simp [boxIncidentGraph, Graph.attachLeaves, h] at src dst
    · cases he : e.lower <;> cases hf : f.lower <;>
        simp [boxIncidentGraph, Graph.attachLeaves, he, hf] at src dst
      · exact congrArg Sum.inr dst
      · exact congrArg Sum.inr src⟩
  src_eq := by exact incidentBond_src T
  dst_eq := by exact incidentBond_dst T

private theorem mem_inner_of_between {T : ℕ} (u : BoxVertex (T+1))
    (h : ∀ j, 1 ≤ (u j).val ∧ (u j).val ≤ 2*T+1) :
    u ∈ Set.range (boxInner T).vertex := by
  let v : BoxVertex T := fun j => ⟨(u j).val-1, by have := (h j).2; omega⟩
  refine ⟨v, ?_⟩
  funext j
  apply Fin.ext
  rw [boxInner_val]
  change (u j).val-1+1 = (u j).val
  have := (h j).1
  omega

private theorem incident_range_of_src {T : ℕ} (e : BoxBond (T+1)) (u : BoxVertex T)
    (inner : (boxInner T).vertex u = (boxGraph (T+1)).src e) :
    e ∈ Set.range (boxIncidentIntoNext T).edge := by
  let a := e.val.1
  have src : (boxInner T).vertex u = e.val.2 := inner
  by_cases top : (u a).val = 2*T
  · let leaf : IncidentLeaf T := ⟨a,false,u,top⟩
    refine ⟨.inr leaf, ?_⟩
    exact Subtype.ext (Prod.ext rfl src)
  · let b : BoxBond T := ⟨(a,u), by
      have fit := (u a).isLt
      change (u a).val < 2*T
      omega⟩
    refine ⟨.inl b, ?_⟩
    exact Subtype.ext (Prod.ext rfl src)

private theorem incident_range_of_dst {T : ℕ} (e : BoxBond (T+1)) (u : BoxVertex T)
    (inner : (boxInner T).vertex u = (boxGraph (T+1)).dst e) :
    e ∈ Set.range (boxIncidentIntoNext T).edge := by
  let a := e.val.1
  have step (j : Axis) : (e.val.2 j).val + (if j = a then 1 else 0) = (u j).val+1 := by
    rw [← boxInner_val, inner, boxGraph_dst_val]
  by_cases bottom : (u a).val = 0
  · let leaf : IncidentLeaf T := ⟨a,true,u,bottom⟩
    refine ⟨.inr leaf, Subtype.ext (Prod.ext rfl ?_)⟩
    change incidentLeafVertex leaf = e.val.2
    funext j
    apply Fin.ext
    rw [incidentLeafVertex_val]
    have h := step j
    by_cases hj : j = a
    · subst j
      have lowStep : (e.val.2 a).val+1 = (u a).val+1 := by simpa using step a
      have lowAnchor : (e.val.2 a).val = 0 := by omega
      simpa [leaf] using lowAnchor.symm
    · simp [leaf, hj] at h ⊢
      omega
  · obtain ⟨v, hv⟩ := mem_inner_of_between e.val.2 (fun j => by
      have h := step j
      have hu := (u j).isLt
      by_cases hj : j = a
      · subst j
        simp only [ite_true] at h
        omega
      · simp only [hj, ite_false, Nat.add_zero] at h
        omega)
    exact incident_range_of_src e v hv

/-- The included edges are precisely the bonds with an endpoint in the
smaller cube, with no bonds between distinct exterior neighbors. -/
theorem mem_boxIncident_range_iff {T : ℕ} (e : BoxBond (T+1)) :
    e ∈ Set.range (boxIncidentIntoNext T).edge ↔
      (boxGraph (T+1)).src e ∈ Set.range (boxInner T).vertex ∨
      (boxGraph (T+1)).dst e ∈ Set.range (boxInner T).vertex := by
  constructor
  · rintro ⟨b,rfl⟩
    cases b with
    | inl b => exact Or.inl ⟨(boxGraph T).src b, ((boxInner T).src_eq b).symm⟩
    | inr s =>
      have src := (boxIncidentIntoNext T).src_eq (.inr s)
      have dst := (boxIncidentIntoNext T).dst_eq (.inr s)
      cases h : s.lower
      · exact Or.inl ⟨s.inside, by
          simpa [boxIncidentIntoNext,boxIncidentGraph,Graph.attachLeaves,boxIncidentVertex,h] using src.symm⟩
      · exact Or.inr ⟨s.inside, by
          simpa [boxIncidentIntoNext,boxIncidentGraph,Graph.attachLeaves,boxIncidentVertex,h] using dst.symm⟩
  · rintro (⟨u,hu⟩ | ⟨u,hu⟩)
    · exact incident_range_of_src e u hu
    · exact incident_range_of_dst e u hu

/-- Edges incident to the central cube have parameter `p`. All other
edges of the larger cube are closed, which gives free exterior conditions. -/
def boxIncidentParameter (T : ℕ) (p : ℝ) : BoxBond (T+1) → ℝ :=
  (boxIncidentIntoNext T).closedParameter (fun _ => p)

/-- Integrating the free spokes gives the internal-cube law exactly, for
every event on the internal bonds. -/
theorem graphEvent_freeIncident_eq_box {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (T : ℕ)
    (A : Finset (BoxBond T) → Prop) :
    graphEvent (boxGraph (T+1)) (boxIncidentParameter T p)
      (fun ω => A ((boxInner T).restrict ω)) =
    graphEvent (boxGraph T) (fun _ => p) A := by
  let outer := boxIncidentIntoNext T
  let core := (boxGraph T).leafEmbedding (IncidentLeaf.inside (T := T)) IncidentLeaf.lower
  have restrict_comp (ω : Finset (BoxBond (T+1))) :
      core.restrict (outer.restrict ω) = (boxInner T).restrict ω := by
    ext e
    simp only [Graph.Embedding.mem_restrict]
    rfl
  have ev : (fun ω => A ((boxInner T).restrict ω)) = (A ∘ core.restrict) ∘ outer.restrict := by
    funext ω
    rw [Function.comp_apply, Function.comp_apply, restrict_comp]
  rw [ev, boxIncidentParameter, graphEvent_closed_restrict outer]
  have parameter : (fun _ : BoxBond (T+1) => p) ∘ outer.edge =
      Sum.elim (fun _ : BoxBond T => p) (fun _ : IncidentLeaf T => p) := by
    funext e
    cases e <;> rfl
  rw [parameter]
  exact graphEvent_attachLeaves (boxGraph T) IncidentLeaf.inside IncidentLeaf.lower
    (fun _ => hp) (fun _ => hp) A

end
end PaperA.Ising.FreeLatticeBox
-/
-- P1 END PaperA.FKFreeBoxIncidentLaw

-- P1 SOURCE PaperA.FKSlabFineJointBad block
/-
module

public import PaperA.FKSlabFineSeparation
public import PaperA.FKNetworkTail
public import PaperA.SlabFineMicroscopicScale

/-! Appendix I's dependent bad-site bound on the actual fine slab grid. -/

@[expose] public section
namespace PaperA.FK.SlabEnlargement

noncomputable section
open scoped Classical
open PaperA.FiniteBadEvents PaperA.NativeCellGap PaperA.Ising.FreeLatticeBox
open PaperA.FK.AnnularHalving PaperA.FK.LocalArmDensity

variable {L h s : ℕ} [NeZero L]

def slabFineSiteGood (fit : 2*s+1 ≤ L) (R : ℕ) (u : SlabFineSite L h)
    (x : Finset (Edge L (2*s+3)) × Finset (Edge L (2*s+3))) : Prop :=
  let cube := slabSamplingCube fit (slabFineCenter u)
  LocalUniqueness s R (cube.restrict x.1) (cube.restrict x.2)

set_option maxHeartbeats 1500000 in
/-- On one global FK/Bernoulli pair, each local failure is measurable
outside every separated site's sampling domain. The local exterior bounds
and greedy separation then give the joint `32^(-|A|)` bound. -/
theorem slabFine_jointBad_le (fit : 2*s+1 ≤ L) (hs : 0 < s) {R J : ℕ}
    (hJ : 4*s ≤ h*J) {p σ : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (hσ : 0 ≤ σ ∧ σ ≤ 1)
    (localBound : ∀ u : SlabFineSite L h,
      LocalUniquenessExteriorBound (slabSamplingHaloEmbedding fit (slabFineCenter u))
        (slabSamplingCube fit (slabFineCenter u)) R p σ ((1/32 : ℝ)^((2*J+1)^2)))
    (A : Finset (SlabFineSite L h)) :
    eventMass (slabPairMass L (2*s+3) p σ)
      (allBad (fun u x => ¬ slabFineSiteGood fit R u x) A) ≤ (1/32 : ℝ)^A.card := by
  let Ω := Finset (Edge L (2*s+3)) × Finset (Edge L (2*s+3))
  let μ : Ω → ℝ := slabPairMass L (2*s+3) p σ
  let cube (u : SlabFineSite L h) := slabSamplingCube fit (slabFineCenter u)
  let halo (u : SlabFineSite L h) := slabSamplingHaloEmbedding fit (slabFineCenter u)
  let outside (u : SlabFineSite L h) := (· ∉ Set.range (halo u).edge)
  let lift (u : SlabFineSite L h) := Function.Embedding.subtype (outside u)
  let pad (u : SlabFineSite L h) (x : Finset {f // outside u f} × Finset {f // outside u f}) : Ω :=
    (x.1.map (lift u), x.2.map (lift u))
  let ext (u : SlabFineSite L h) (x : Ω) := pad u (localUniquenessExterior (halo u) x)
  let bad (u : SlabFineSite L h) (x : Ω) := ¬ slabFineSiteGood fit R u x
  let D := (2*J+1)^2
  have pad_injective (u : SlabFineSite L h) : Function.Injective (pad u) := by
    intro x y he
    exact Prod.ext (Finset.map_injective (lift u) (congrArg Prod.fst he))
      (Finset.map_injective (lift u) (congrArg Prod.snd he))
  refine allBad_le_base_pow μ (slabPairMass_nonneg L (2*s+3) hp hσ)
    (slabPairMass_sum L (2*s+3) hp σ) bad ext (slabFineNeighbors J) D (1/32)
    (by norm_num) (by norm_num) (slabFineNeighbors_self J)
    (fun _ _ => slabFineNeighbors_symm) (slabFineNeighbors_card_le J) ?_ ?_ A
  · intro u seen
    by_cases possible : ∃ w, ext u w = seen
    · obtain ⟨w, hw⟩ := possible
      have fiber (x : Ω) : ext u x = seen ↔
          localUniquenessExterior (halo u) x = localUniquenessExterior (halo u) w := by
        rw [← hw]
        exact (pad_injective u).eq_iff
      simp only [fiber]
      exact localBound u (localUniquenessExterior (halo u) w)
    · have impossible (w : Ω) : ¬ ext u w = seen := fun h => possible ⟨w,h⟩
      simp [eventMass, impossible]
  · intro u v far
    have disjoint := slabFineSampling_ranges_disjoint fit hs hJ far
    have read (ω : Finset (Edge L (2*s+3))) :
        (cube v).restrict ((restrictTo (outside u) ω).map (lift u)) = (cube v).restrict ω := by
      ext e
      have hv : (cube v).edge e ∈ Set.range (halo v).edge :=
        slabSamplingCube_edge_mem_halo fit (slabFineCenter v) e
      have hu : outside u ((cube v).edge e) := fun hin => Set.disjoint_left.mp disjoint hin hv
      simp only [Graph.Embedding.mem_restrict]
      exact (Finset.mem_map' (lift u) (a := ⟨(cube v).edge e,hu⟩)).trans (mem_restrictTo _ _ _)
    refine ⟨bad v, fun x => ?_⟩
    change (¬ LocalUniqueness s R ((cube v).restrict x.1) ((cube v).restrict x.2)) ↔
      (¬ LocalUniqueness s R ((cube v).restrict ((restrictTo (outside u) x.1).map (lift u)))
        ((cube v).restrict ((restrictTo (outside u) x.2).map (lift u))))
    simp only [read]

set_option maxHeartbeats 1700000 in
/-- Eq. `sharp:eq:joint-bad` with the manuscript order of choices:
the deletion cap sets the local error before the sampling radius is
selected, and then all periods and coarse scales use the same fine mesh. -/
theorem exists_slabFine_jointBad_scale_of_uniform_free_arm {a p σ : ℝ}
    (ha : 0 < a) (ha₁ : a ≤ 1) (hp : 0 < p ∧ p < 1) (hσ : 0 < σ) (hσ₁ : σ ≤ 1)
    (free : ∀ t₀ : ℕ, ∃ t ≥ t₀, ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ a*(t : ℝ) →
      1 - Real.exp (-(a*(m : ℝ)^3)) ≤ graphEvent (boxGraph t) (fun _ => p)
        (FreeArm t m ⌊a * (t : ℝ)⌋₊)) :
    let δ := a/8
    let J := ⌈512/δ⌉₊+20
    ∃ s : ℕ, 512/δ ≤ (s : ℝ) ∧
      let R := ⌊δ*(s : ℝ)⌋₊
      let h := R/32
      let r₀ := 1000*(s+2+h*J)
      0 < h ∧ R ≤ s ∧ 4*s ≤ h*J ∧ 2*h ≤ R/16 ∧
        ∀ (r L : ℕ) [NeZero L] (hr : r₀ ≤ r) (hL : 6*r < L)
          (A : Finset (SlabFineSite L h)),
          let fit : 2*s+1 ≤ L := by dsimp [r₀] at hr; omega
          eventMass (slabPairMass L (2*s+3) p σ)
            (allBad (fun u x => ¬ slabFineSiteGood fit R u x) A) ≤ (1/32 : ℝ)^A.card := by
  dsimp only
  let δ := a/8
  let J := ⌈512/δ⌉₊+20
  let D := (2*J+1)^2
  let a₀ := (1/32 : ℝ)^D
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ₁ : δ ≤ 1 := by dsimp [δ]; linarith
  obtain ⟨s, hlarge, hs, uniform⟩ :=
    exists_slabLocalConditional_scale_of_uniform_free_arm ha ha₁ hp hσ hσ₁
      (show 0 < a₀ by positivity) ⌈512/δ⌉₊ free
  have hsR : 512/δ ≤ (s : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hlarge)
  let R := ⌊δ*(s : ℝ)⌋₊
  let h := R/32
  let r₀ := 1000*(s+2+h*J)
  have parameters := fineMicroscopic_parameters δ hδ hδ₁ s hsR 0
  obtain ⟨_,_,hh,hJ,hR,hRh,_⟩ := parameters
  have hRh₁ : 2*h ≤ R/16 := by omega
  refine ⟨s,hsR,hh,hR,hJ,hRh₁,?_⟩
  intro r L _ hr hL A
  have hr' : r₀ ≤ r := hr
  have fit : 2*s+1 < L := by dsimp [r₀] at hr'; omega
  exact slabFine_jointBad_le fit.le hs hJ ⟨hp.1.le,hp.2.le⟩ ⟨hσ.le,hσ₁⟩
    (fun u => uniform L fit (slabFineCenter u)) A

end
end PaperA.FK.SlabEnlargement
-/
-- P1 END PaperA.FKSlabFineJointBad

-- P1 SOURCE PaperA.FKWeightedAffineJoint block
/-
module

public import PaperA.FKAffineMarginal

/-! The finite affine joint law with edge-dependent activities.
All identities use products that remain defined at forced-open edges. -/

@[expose] public section
namespace PaperA.FK
noncomputable section

open scoped Classical

variable {E A : Type*} [Fintype E] [Fintype A]

def weightedBernoulliMass (u : E → ℝ) (ω : Finset E) : ℝ :=
  selected ω u (fun e => 1 - u e)

def weightedCoveringWeight (u : E → ℝ) (s ω : Finset E) : ℝ :=
  if s ⊆ ω then weightedBernoulliMass u ω else 0

def weightedAffinePartition (u : E → ℝ) (S : A → Finset E) : ℝ :=
  ∑ a, ∏ e ∈ S a, u e

def weightedAffineGibbs (u : E → ℝ) (S : A → Finset E) (a : A) : ℝ :=
  (∏ e ∈ S a, u e) / weightedAffinePartition u S

def weightedAffineJoint (u : E → ℝ) (S : A → Finset E) (a : A) (ω : Finset E) : ℝ :=
  weightedCoveringWeight u (S a) ω / weightedAffinePartition u S

private theorem weightedCoveringWeight_eq_selected (u : E → ℝ) (s ω : Finset E) :
    weightedCoveringWeight u s ω =
      selected ω u (fun e => if e ∈ s then 0 else 1 - u e) := by
  by_cases h : s ⊆ ω
  · rw [weightedCoveringWeight, ite_eq_left h, weightedBernoulliMass, selected, selected]
    apply Finset.prod_congr rfl
    intro e _
    by_cases he : e ∈ ω
    · simp [he]
    · have hnot : e ∉ s := fun hs => he (h hs)
      simp [he, hnot]
  · have existsMissing : ∃ e ∈ s, e ∉ ω := by
      by_contra! no
      exact h (fun e hs => no e hs)
    obtain ⟨e, he, missing⟩ := existsMissing
    have hz : selected ω u (fun e => if e ∈ s then 0 else 1 - u e) = 0 := by
      unfold selected
      exact Finset.prod_eq_zero (Finset.mem_univ e) (by simp [he, missing])
    simp [weightedCoveringWeight, h, hz]

theorem weightedCoveringWeight_sum (u : E → ℝ) (s : Finset E) :
    (∑ ω : Finset E, weightedCoveringWeight u s ω) = ∏ e ∈ s, u e := by
  simp_rw [weightedCoveringWeight_eq_selected]
  rw [sum_selected]
  have term (e : E) : u e + (if e ∈ s then 0 else 1 - u e) =
      if e ∈ s then u e else 1 := by
    by_cases he : e ∈ s <;> simp [he]
  simp_rw [term]
  simp

omit [Fintype E] in
theorem weightedAffinePartition_pos [Nonempty A] {u : E → ℝ} (hu : ∀ e, 0 < u e) (S : A → Finset E) :
    0 < weightedAffinePartition u S :=
  Finset.sum_pos (fun _ _ => Finset.prod_pos fun e _ => hu e) Finset.univ_nonempty

theorem weightedAffineJoint_nonneg [Nonempty A] {u : E → ℝ} (hu : ∀ e, 0 < u e)
    (hu1 : ∀ e, u e ≤ 1) (S : A → Finset E) (a : A) (ω : Finset E) :
    0 ≤ weightedAffineJoint u S a ω := by
  unfold weightedAffineJoint weightedCoveringWeight
  apply div_nonneg _ (weightedAffinePartition_pos hu S).le
  split
  · unfold weightedBernoulliMass selected
    exact Finset.prod_nonneg fun e _ => by
      split
      · exact (hu e).le
      · exact sub_nonneg.mpr (hu1 e)
  · exact le_rfl

theorem weightedAffineJoint_firstMarginal (u : E → ℝ) (S : A → Finset E) (a : A) :
    (∑ ω : Finset E, weightedAffineJoint u S a ω) = weightedAffineGibbs u S a := by
  simp only [weightedAffineJoint, weightedAffineGibbs, ← Finset.sum_div, weightedCoveringWeight_sum]

theorem weightedAffineJoint_sum [Nonempty A] {u : E → ℝ} (hu : ∀ e, 0 < u e) (S : A → Finset E) :
    (∑ a, ∑ ω : Finset E, weightedAffineJoint u S a ω) = 1 := by
  simp only [weightedAffineJoint_firstMarginal, weightedAffineGibbs, ← Finset.sum_div]
  exact div_self (weightedAffinePartition_pos hu S).ne'

theorem weightedBernoulliMass_zero_of_closed_forced {u : E → ℝ} {e : E} (he : u e = 1)
    {ω : Finset E} (missing : e ∉ ω) : weightedBernoulliMass u ω = 0 := by
  unfold weightedBernoulliMass selected
  exact Finset.prod_eq_zero (Finset.mem_univ e) (by simp [he, missing])

/-- Opening a prescribed set costs a product only over its previously
closed edges. This equality also gives zero old weight at a forced-open edge. -/
theorem weightedBernoulliMass_open (u : E → ℝ) (hu : ∀ e, 0 < u e) (ω D : Finset E) :
    weightedBernoulliMass u ω = weightedBernoulliMass u (ω ∪ D) *
      ∏ e ∈ D \ ω, ((1 - u e) / u e) := by
  have as_prod : (∏ e ∈ D \ ω, ((1 - u e) / u e)) =
      ∏ e, if e ∈ D \ ω then (1 - u e) / u e else 1 := by
    rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [as_prod, weightedBernoulliMass, weightedBernoulliMass, selected, selected,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro e _
  by_cases ho : e ∈ ω
  · simp [ho]
  · by_cases hd : e ∈ D
    · simp [ho, hd, mul_div_cancel₀ _ (hu e).ne']
    · simp [ho, hd]

theorem weightedAffineJoint_open (u : E → ℝ) (hu : ∀ e, 0 < u e) (S : A → Finset E)
    (x y : A) (ω D : Finset E) (hOld : S x ⊆ ω) (hNew : S y ⊆ ω ∪ D) :
    weightedAffineJoint u S x ω = weightedAffineJoint u S y (ω ∪ D) *
      ∏ e ∈ D \ ω, ((1 - u e) / u e) := by
  rw [weightedAffineJoint, weightedAffineJoint, weightedCoveringWeight, ite_eq_left hOld,
    weightedCoveringWeight, ite_eq_left hNew, weightedBernoulliMass_open u hu ω D]
  ring

omit [Fintype E] in
theorem weighted_scan_record_sum (u : E → ℝ) (hu : ∀ e, 0 < u e) (D : Finset E) :
    (∑ R ∈ D.powerset, ∏ e ∈ R, ((1 - u e) / u e)) = ∏ e ∈ D, (u e)⁻¹ := by
  rw [← Finset.prod_one_add (f := fun e => (1 - u e) / u e) D]
  apply Finset.prod_congr rfl
  intro e _
  field_simp [(hu e).ne']
  ring

omit [Fintype E] in
theorem weighted_scan_record_bound {u : E → ℝ} {w : ℝ} (hu : ∀ e, Real.exp (-w) ≤ u e)
    (D : Finset E) :
    (∑ R ∈ D.powerset, ∏ e ∈ R, ((1 - u e) / u e)) ≤ Real.exp (w * (D.card : ℝ)) := by
  have pos (e : E) : 0 < u e := (Real.exp_pos _).trans_le (hu e)
  rw [weighted_scan_record_sum u pos]
  calc
    _ ≤ ∏ _e ∈ D, Real.exp w := by
      apply Finset.prod_le_prod₀
      · intro e _
        exact inv_nonneg.mpr (pos e).le
      · intro e _
        simpa only [Real.exp_neg, inv_inv] using inv_anti₀ (Real.exp_pos (-w)) (hu e)
    _ = _ := by rw [Finset.prod_const, ← Real.exp_nat_mul, mul_comm]

end
end PaperA.FK

-/
-- P1 END PaperA.FKWeightedAffineJoint

-- P1 SOURCE PaperA.IsingWettingRectBoundary block
/-
module

public import PaperA.IsingWettingRectRelabel
public import PaperA.IsingRectIncidentSpin

/-! Exterior incidence labels and the corresponding surface fields,
including the separate incidences at a side corner. -/

@[expose] public section
namespace PaperA.FK.LocalArmDensity

noncomputable section
open scoped Classical BigOperators
open PaperA.Ising PaperA.FK PaperA.Cubical PaperA.Ising.StaticWinding PaperA.Ising.FreeLatticeBox

abbrev WettingRectExterior (w m : ℕ) :=
  (Fin (m+1) × WettingSideBond w) ⊕ (Bool × WettingBaseVertex w)

private def wettingRectLeaf (w m : ℕ) :
    WettingRectExterior w m → RectIncidentLeaf (wettingRectWidth w m)
  | .inl (i,e) =>
    ⟨e.1.1.castSucc,!e.1.2,wettingRectSite w m (i,wettingSideVertex w e),by
      simp only [wettingRectSite_cast,wettingRectWidth,Fin.castSucc_ne_last,ite_false,
        wettingSideVertex,Fin.insertNth_apply_same]
      cases e.1.2 <;> rfl⟩
  | .inr (lo,x) =>
    ⟨Fin.last 3,lo,wettingRectSite w m ((if lo then 0 else Fin.last m),x),by
      cases lo <;> rfl⟩

private def wettingRectLeafEquiv (w m : ℕ) :
    WettingRectExterior w m ≃ RectIncidentLeaf (wettingRectWidth w m) :=
  Equiv.ofBijective (wettingRectLeaf w m) (by
    constructor
    · intro a b eq
      have axis := congrArg RectIncidentLeaf.axis eq
      have side := congrArg RectIncidentLeaf.lower eq
      have src := congrArg RectIncidentLeaf.inside eq
      rcases a with ⟨i,⟨⟨j,s⟩,x⟩⟩ | ⟨s,x⟩ <;> rcases b with ⟨i',⟨⟨j',s'⟩,x'⟩⟩ | ⟨s',x'⟩
      · change j.castSucc = j'.castSucc at axis
        have axes : j = j' := Fin.castSucc_injective _ axis
        change (!s) = (!s') at side
        have sides : s = s' := by cases s <;> cases s' <;> simp_all
        subst j'
        subst s'
        have coords : (i,wettingSideVertex w ((j,s),x)) = (i',wettingSideVertex w ((j,s),x')) :=
          (wettingRectSiteEquiv w m).injective src
        have hi : i = i' := congrArg Prod.fst coords
        have hx := congrArg (fun z => Fin.removeNth j z.2) coords
        have data : x = x' := by simpa [wettingSideVertex] using hx
        rw [hi,data]
      · exact (Fin.castSucc_ne_last _ axis).elim
      · exact (Fin.castSucc_ne_last _ axis.symm).elim
      · change s = s' at side
        subst s'
        have coords : ((if s then 0 else Fin.last m),x) = ((if s then 0 else Fin.last m),x') :=
          (wettingRectSiteEquiv w m).injective src
        rw [show x = x' from congrArg Prod.snd coords]
    · intro a
      let v := (wettingRectSiteEquiv w m).symm a.inside
      have atSrc : wettingRectSite w m v = a.inside := (wettingRectSiteEquiv w m).apply_symm_apply _
      have face : (wettingRectSite w m v a.axis).val =
          if a.lower then 0 else wettingRectWidth w m a.axis := atSrc.symm ▸ a.onFace
      revert face
      generalize ea : a.axis = j
      intro face
      induction j using Fin.lastCases with
      | last =>
        rw [wettingRectSite_last,wettingRectWidth_last] at face
        have level : (if a.lower then (0 : Fin (m+1)) else Fin.last m) = v.1 := by
          apply Fin.ext
          cases hl : a.lower <;> simpa only [hl,Bool.false_eq_true,ite_true,ite_false,Fin.val_last,Fin.val_zero] using face.symm
        refine ⟨.inr (a.lower,v.2),RectIncidentLeaf.ext ea.symm rfl ?_⟩
        change wettingRectSite w m ((if a.lower then 0 else Fin.last m),v.2) = _
        rw [level]
        exact atSrc
      | cast j =>
        let e : WettingSideBond w := ((j,!a.lower),Fin.removeNth j v.2)
        rw [wettingRectSite_cast,wettingRectWidth_cast] at face
        have edgeCoord : (if (!a.lower) then Fin.last w else 0 : Fin (w+1)) = v.2 j := by
          apply Fin.ext
          cases hl : a.lower <;> simpa [hl] using face.symm
        have attach : wettingSideVertex w e = v.2 := by
          change Fin.insertNth j (if (!a.lower) then Fin.last w else 0) (Fin.removeNth j v.2) = _
          rw [edgeCoord,Fin.insertNth_self_removeNth]
        refine ⟨.inl (v.1,e),RectIncidentLeaf.ext ea.symm (by simp [wettingRectLeaf,e]) ?_⟩
        change wettingRectSite w m (v.1,wettingSideVertex w e) = _
        rw [attach]
        exact atSrc)

def rectIncidentField (full : Bool) {top : Axis → ℕ} (β h : ℝ) (v : RectVertex top) : ℝ :=
  ∑ a : RectIncidentLeaf top, if a.inside = v then rectIncidentCouplings full β h (.inr a) else 0

/-- All ghost incidences may be combined into a single field at each site. -/
theorem wettingRect_field (full : Bool) (w m : ℕ) (β h : ℝ)
    (v : LayeredInteriorVertex (WettingBaseVertex w) m) :
    rectIncidentField full β h (wettingRectSite w m v) =
      layeredSiteField (wettingSideVertex w) m β h (if full then 1 else 0) v := by
  unfold rectIncidentField
  rw [← Equiv.sum_comp (wettingRectLeafEquiv w m)]
  unfold layeredSiteField
  have side (e : Fin (m+1) × WettingSideBond w) :
      (if (wettingRectLeafEquiv w m (.inl e)).inside = wettingRectSite w m v then
        rectIncidentCouplings full β h (.inr (wettingRectLeafEquiv w m (.inl e))) else 0) =
      if (e.1,wettingSideVertex w e.2) = v then β*(if full then 1 else 0) else 0 := by
    change (if wettingRectSite w m (e.1,wettingSideVertex w e.2) = wettingRectSite w m v then
        rectIncidentCouplings full β h (.inr (wettingRectLeaf w m (.inl e))) else 0) = _
    have siteBoth : wettingRectSite w m (e.1,wettingSideVertex w e.2) = wettingRectSite w m v ↔
        (e.1,wettingSideVertex w e.2) = v := (wettingRectSiteEquiv w m).injective.eq_iff
    have nonbottom : ¬ rectBottomLeaf (wettingRectLeaf w m (.inl e)) :=
      fun h => Fin.castSucc_ne_last _ h.1
    cases full <;> simp only [siteBoth,rectIncidentCouplings,ite_eq_right nonbottom,
      Bool.false_eq_true,ite_true,ite_false,mul_one,mul_zero]
  have normal (a : Bool) (x : WettingBaseVertex w) :
      (if (wettingRectLeafEquiv w m (.inr (a,x))).inside = wettingRectSite w m v then
        rectIncidentCouplings full β h (.inr (wettingRectLeafEquiv w m (.inr (a,x)))) else 0) =
      if ((if a then 0 else Fin.last m),x) = v then
        (if a then β*h else β*(if full then 1 else 0)) else 0 := by
    change (if wettingRectSite w m ((if a then 0 else Fin.last m),x) = wettingRectSite w m v then
        rectIncidentCouplings full β h (.inr (wettingRectLeaf w m (.inr (a,x)))) else 0) = _
    have same : wettingRectSite w m ((if a then 0 else Fin.last m),x) = wettingRectSite w m v ↔
        ((if a then 0 else Fin.last m),x) = v := (wettingRectSiteEquiv w m).injective.eq_iff
    simp only [same]
    cases a <;> cases full <;> simp [rectIncidentCouplings,rectBottomLeaf,wettingRectLeaf]
  rw [Fintype.sum_sum_type]
  simp only [side,Fintype.sum_prod_type,normal,Fintype.sum_bool,Bool.false_eq_true,ite_true,ite_false]
  ring

end
end PaperA.FK.LocalArmDensity
-/
-- P1 END PaperA.IsingWettingRectBoundary

-- P1 SOURCE PaperA.NativeBoundedProfileLifetime block
/-
module

public import PaperA.PauliSlabProfileForm
public import PaperA.NativeWarmSource
public import PaperA.NativeWarmSourceDefectDecay
public import PaperA.R1BFullCorrection
public import PaperA.PhysicalSlabReferenceEvent
public import PaperA.SlabPotentialRate
public import PaperA.NativeStrictHotFiberGap
public import PaperA.NativeThermalFrameInterface
public import PaperA.GibbsRegionalLifetime

section NativeProfileWarmDecay

/-! Sum the weighted slab comparison on the original labels and apply the
centered-source differential inequality for the complete KMS evolution. -/

@[expose] public section
namespace PaperA.CompletePauliLift
noncomputable section

open scoped Classical Matrix.Norms.Operator
open PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.PauliQuotient PaperA.LogicalFiber PaperA.LogicalSignDecomposition
open PaperA.LowTemperature
open PaperA.PauliSlabPotential PaperA.PauliSlabScan PaperA.FK PaperA.FK.Slab
open PaperA.ThermalFrameBridge PaperA.FiniteChainEvolution

variable {L k : ℕ} [NeZero L]

private theorem profile_slab_energy_sum_le (hL : 5 ≤ L) (k : ℕ)
    (wX wZ : Edge (Fin L) → ℝ) (r : Rates L) (nonneg : ∀ a ω, 0 ≤ r a ω)
    (f : PauliClass L → ℝ) :
    (∑ j : SlabDirection, ∑ B : SlabBlock L k,
      (1/2 : ℝ) * ∑ x, weight hL wX wZ x * slabProfileJumpEnergy hL j B wX wZ r f x) ≤
      6 * dirichletForm hL wX wZ r f := by
  let e (x : PauliClass L) (a : SingleFaceLabel L) :=
    weight hL wX wZ x * rate hL wX wZ r x a * (f (move hL a x) - f x)^2
  have he (x : PauliClass L) (a : SingleFaceLabel L) : 0 ≤ e x a := by
    exact mul_nonneg (mul_nonneg (weight_pos hL wX wZ x).le (nonneg _ _)) (sq_nonneg _)
  have byLabel (x : PauliClass L) :
      (∑ j : SlabDirection, ∑ B : SlabBlock L k, ∑ a ∈ slabLabels hL k j B, e x a) =
      ∑ a, (∑ j : SlabDirection, (((Finset.univ : Finset (SlabBlock L k)).filter
        fun B => a ∈ slabLabels hL k j B).card : ℝ)) * e x a := by
    have indicator (R : Finset (SingleFaceLabel L)) :
        (∑ a ∈ R, e x a) = ∑ a, if a ∈ R then e x a else 0 := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp only [indicator]
    calc
      _ = ∑ j : SlabDirection, ∑ a, ∑ B : SlabBlock L k,
          if a ∈ slabLabels hL k j B then e x a else 0 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a, ∑ j : SlabDirection, ∑ B : SlabBlock L k,
          if a ∈ slabLabels hL k j B then e x a else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        rw [← Finset.sum_filter]
        simp [nsmul_eq_mul]
  have entry (j) (B : SlabBlock L k) :
      (∑ x, weight hL wX wZ x * slabProfileJumpEnergy hL j B wX wZ r f x) =
        ∑ x, ∑ a ∈ slabLabels hL k j B, e x a := by
    simp only [slabProfileJumpEnergy, Finset.mul_sum, mul_assoc, e]
  simp only [entry, dirichletForm, ← Finset.mul_sum, ← mul_left_comm (1/2 : ℝ) 6]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ = ∑ j : SlabDirection, ∑ x, ∑ B : SlabBlock L k, ∑ a ∈ slabLabels hL k j B, e x a :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x, ∑ j : SlabDirection, ∑ B : SlabBlock L k, ∑ a ∈ slabLabels hL k j B, e x a :=
      Finset.sum_comm
    _ ≤ _ := by
      simp only [byLabel, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro x _
      apply Finset.sum_le_sum
      intro a _
      apply mul_le_mul_of_nonneg_right _ (he x a)
      exact_mod_cast slabLabelMultiplicity_le hL k a

set_option maxHeartbeats 800000 in
theorem native_profile_defective_form (hL : 5 ≤ L) (hk : 0 < k) (hsize : k < L)
    (s : ℕ) (hs : 0 < s) (hmesh : 6*s < L)
    {W a₀ : ℝ} (hW : 0 < W) (ha₀ : 0 < a₀)
    {wX wZ : Edge (Fin L) → ℝ} (profile : BoundedCheckProfile wX wZ W)
    (r : Rates L) (nonneg : ∀ a ω, 0 ≤ r a ω)
    (floor : ∀ a z, a₀ ≤ r a (bohrDrop hL wX wZ a z) * (1 + Real.exp (-bohrDrop hL wX wZ a z)))
    {δ : ℝ}
    (failure : ∀ (j : SlabDirection) (B : SlabBlock L k),
      4 * graphEvent (slabGraph j B) (parameter (fun _ => W))
        (fun ω => ¬ physicalSlabGraphGood hL j B hk hsize s hs hmesh ω) ≤ δ)
    (f : PauliClass L → ℝ) (hcenter : logicalAverage hL f = 0)
    (hbound : ∀ x, -1 ≤ f x ∧ f x ≤ 4095) :
    filmGamma L k s W a₀ * (weightedNormSq hL wX wZ f - 3 * 4096^2 * δ) ≤
      dirichletForm hL wX wZ r f := by
  let C := a₀ * filmKappa L k s W / 4
  let N := ((L / k : ℕ) : ℝ)^2
  let Γ := filmGamma L k s W a₀
  let Φ (j : SlabDirection) := ∑ x, weight hL wX wZ x * (f (x + (logicalMembraneBasis hL j).val) - f x)^2
  let E (j : SlabDirection) (B : SlabBlock L k) :=
    (1/2 : ℝ) * ∑ x, weight hL wX wZ x * slabProfileJumpEnergy hL j B wX wZ r f x
  have count : Fintype.card SlabDirection = 12 := by decide
  have hK := filmPathScale_pos s hs hmesh hk W
  have hΓ : 0 ≤ Γ := by
    dsimp [Γ, filmGamma, filmKappa]
    positivity
  have oscillation (j : SlabDirection) (x : PauliClass L) :
      (f (x + (logicalMembraneBasis hL j).val) - f x)^2 ≤ 4096^2 := by
    have h1 := hbound x
    have h2 := hbound (x + (logicalMembraneBasis hL j).val)
    have h : |f (x + (logicalMembraneBasis hL j).val) - f x| ≤ (4096 : ℝ) := abs_le.mpr
      ⟨by linarith only [h1.2, h2.1], by linarith only [h1.1, h2.2]⟩
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
  have local_bound (j : SlabDirection) (B : SlabBlock L k) :
      C * (Φ j - 4096^2*δ) ≤ E j B :=
    profileSlab_defective_form hL j B hk hsize s hs hmesh hW ha₀ profile r floor (failure j B) f (oscillation j)
  have aggregated : N*C * ((∑ j, Φ j) - 12 * 4096^2 * δ) ≤ ∑ j, ∑ B, E j B := by
    calc
      _ = ∑ j : SlabDirection, ∑ _B : SlabBlock L k, C * (Φ j - 4096^2*δ) := by
        simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, slabBlock_card, Nat.cast_pow]
        change _ = ∑ j : SlabDirection, N * (C * (Φ j - 4096^2*δ))
        simp only [← mul_assoc, ← Finset.mul_sum, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_univ, count, nsmul_eq_mul]
        ring
      _ ≤ _ := Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun B _ => local_bound j B
  have total := aggregated.trans (profile_slab_energy_sum_le hL k wX wZ r nonneg f)
  have cEq : N*C = 6 * (Γ/4) := by dsimp [N, C, Γ, filmGamma]; ring
  rw [cEq] at total
  have half_bound : Γ/4 * ((∑ j, Φ j) - 12 * 4096^2 * δ) ≤ dirichletForm hL wX wZ r f := by
    apply (mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 6)).mp
    linarith only [total]
  let b := logicalMembraneBasis hL
  have cube := logical_reference_gap_two hL wX wZ (b : SlabDirection → logicalKernel hL) b.span_eq f hcenter
  have reference : logicalReferenceForm hL wX wZ b f = (1/2 : ℝ) * ∑ j, Φ j := by
    unfold logicalReferenceForm
    rw [Finset.sum_comm]
  rw [reference] at cube
  have norm_le : 4 * (weightedNormSq hL wX wZ f - 3*4096^2*δ) ≤
      (∑ j, Φ j) - 12*4096^2*δ := by linarith only [cube]
  have combined := (mul_le_mul_of_nonneg_left norm_le (div_nonneg hΓ (by norm_num))).trans half_bound
  change Γ * (weightedNormSq hL wX wZ f - 3*4096^2*δ) ≤ _
  linarith only [combined]

theorem native_profile_warm_density_decay (hL : 5 ≤ L) (hk : 0 < k) (hsize : k < L)
    (s : ℕ) (hs : 0 < s) (hmesh : 6*s < L)
    {W a₀ : ℝ} (hW : 0 < W) (ha₀ : 0 < a₀)
    {wX wZ : Edge (Fin L) → ℝ} (profile : BoundedCheckProfile wX wZ W)
    (r : SingleFaceKMSRates (L := L))
    (floor : ∀ a z, a₀ ≤ r.rate a (bohrDrop hL wX wZ a z) * (1 + Real.exp (-bohrDrop hL wX wZ a z)))
    {δ : ℝ}
    (failure : ∀ (j : SlabDirection) (B : SlabBlock L k),
      4 * graphEvent (slabGraph j B) (parameter (fun _ => W))
        (fun ω => ¬ physicalSlabGraphGood hL j B hk hsize s hs hmesh ω) ≤ δ)
    (t : ℝ) (ht : 0 ≤ t) :
    let Γ := filmGamma L k s W a₀
    let origin := correctionOrigin hL (canonicalR1BFullData hL)
    weightedNormSq hL wX wZ (evolve (generator hL wX wZ r.rate) t (centeredWarmDensity hL origin)) ≤
      4095 * Real.exp (-(2*Γ*t)) + 3*4096^2*δ * (1 - Real.exp (-(2*Γ*t))) := by
  intro Γ origin
  have ho : ∀ z, syndrome hL (origin z) = z := syndrome_correctionOrigin hL (canonicalR1BFullData hL)
  apply centeredWarmDensity_evolve_le_of_defective_form hL wX wZ r.rate r.kms origin ho Γ δ _ t ht
  intro u hu
  have bound := centeredWarmDensity_evolve_bounds hL wX wZ r.rate r.kms r.rate_nonneg origin ho u hu
  exact native_profile_defective_form hL hk hsize s hs hmesh hW ha₀ profile r.rate r.rate_nonneg floor
    failure _ bound.1 bound.2

end
end PaperA.CompletePauliLift

end
end NativeProfileWarmDecay

section NativeBoundedProfileLifetime

/-! Polynomial thermal-frame loss for bounded strictly hot profiles (VI.2). -/

@[expose] public section
namespace PaperA.LowTemperature
noncomputable section

open scoped Classical ENNReal Matrix Topology
open Filter PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.ThermalFrameBridge
open PaperA.PauliSlabPotential
open PaperA.NativeDavies PaperA.PauliQuotient PaperA.LogicalFiber PaperA.CompletePauliLift
open PaperA.GibbsRegional PaperA.Targets PaperA.Ising.Xi PaperA.NativeCellGap
open PaperA.PauliSlabScan PaperA.FK PaperA.FK.Slab PaperA.FK.SlabEnlargement
open PaperA.AllDecoderConverse PaperA.DiamondNorm PaperA.FiniteChainEvolution

variable {L : ℕ} [NeZero L]

def nativeProfileLife (hL : 5 ≤ L) (F : NativeLowTemperatureData hL)
    (wX wZ : Edge (Fin L) → ℝ) (ε : ℝ) : ℝ≥0∞ :=
  lifetime (fun t => optimalDecoderError 64
    (encodedEvolution hL wX wZ F.rates.rate F.lambShift (canonicalR1BFullData hL) F.basis t)) ε

def NativeProfileAttemptFloor (hL : 5 ≤ L) (F : NativeLowTemperatureData hL)
    (wX wZ : Edge (Fin L) → ℝ) (a₀ : ℝ) : Prop :=
  ∀ a s, a₀ ≤ F.rates.rate a (bohrDrop hL wX wZ a s) *
    (1 + Real.exp (-bohrDrop hL wX wZ a s))

/-- The physical label cap supplies the lower bound for every penalty profile. -/
theorem native_profile_no_jump_lifetime_bound (hL : 5 ≤ L) (F : NativeLowTemperatureData hL)
    (wX wZ : Edge (Fin L) → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal (ε / (24 * F.rates.gamma0 * (L : ℝ)^4)) ≤ nativeProfileLife hL F wX wZ ε := by
  let scale := 24 * F.rates.gamma0 * (L : ℝ)^4
  let time := ε / scale
  have hSize : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hScale : 0 < scale := by dsimp [scale]; positivity [F.rates.gamma0_pos]
  have hTime : 0 ≤ time := (div_pos hε hScale).le
  have fullMass : syndromeEventMass wX wZ (fun s => s ∉ (∅ : Set (Syndrome (L := L)))) ≤ 1 := by
    have normalized := (syndromeGibbsLaw (L := L) wX wZ).normalized
    simpa [syndromeEventMass, syndromeGibbsLaw_weight] using normalized.le
  change ENNReal.ofReal time ≤ lifetime _ ε
  apply lifetime_lower_of_interval_bound _ _ _ hTime
  intro t ht
  have decoded := (native_thermal_frame_interface hL F wX wZ ∅ (by simp) fullMass t ht.1).2
  have best : optimalDecoderError 64
      (encodedEvolution hL wX wZ F.rates.rate F.lambShift (canonicalR1BFullData hL) F.basis t) ≤
      nativeOrderedDecodedError hL F wX wZ t := by
    unfold optimalDecoderError
    apply ciInf_le _ (nativeLowTemperatureRecovery hL F)
    refine ⟨0, ?_⟩
    rintro _ ⟨D, rfl⟩
    exact protectionDiamond_nonneg _
  calc
    _ ≤ nativeOrderedDecodedError hL F wX wZ t := best
    _ ≤ 24 * F.rates.gamma0 * t * (L : ℝ)^4 * 1 := decoded.trans (min_le_right _ _)
    _ = scale * t := by dsimp [scale]; ring
    _ ≤ scale * time := mul_le_mul_of_nonneg_left ht.2 hScale.le
    _ = ε := by dsimp only [time]; field_simp [hScale.ne']

private theorem profile_lifetime_le_of_density_at (hL : 5 ≤ L) (F : NativeLowTemperatureData hL)
    (wX wZ : Edge (Fin L) → ℝ) {ε : ℝ} (hε : ε < replacementThreshold)
    (t : ℝ) (ht : 0 ≤ t)
    (density : weightedNormSq hL wX wZ
      (evolve (generator hL wX wZ F.rates.rate) t
        (centeredWarmDensity hL (correctionOrigin hL (canonicalR1BFullData hL)))) ≤
      ((replacementThreshold - ε) / 2)^2) :
    nativeProfileLife hL F wX wZ ε ≤ ENNReal.ofReal t := by
  let R := canonicalR1BFullData hL
  let Φ := encodedEvolution hL wX wZ F.rates.rate F.lambShift R F.basis
  let ρ := physicalGibbsState hL wX wZ
  let ν := weight hL wX wZ
  let u := evolve (generator hL wX wZ F.rates.rate) t (centeredWarmDensity hL (correctionOrigin hL R))
  have hν (x : PauliClass L) : 0 ≤ ν x := (weight_pos hL wX wZ x).le
  have source (x : PauliClass L) :
      warmLaw hL wX wZ F.rates.rate (correctionOrigin hL R) t x - ν x = ν x * u x :=
    warmLaw_sub_weight_eq_evolve hL wX wZ F.rates.rate F.rates.kms
      (correctionOrigin hL R) (syndrome_correctionOrigin hL R) t x
  have term (x : PauliClass L) :
      Real.sqrt (ν x) * (Real.sqrt (ν x) * |u x|) = ν x * |u x| := by
    rw [← mul_assoc, Real.mul_self_sqrt (hν x)]
  have square (x : PauliClass L) : (Real.sqrt (ν x) * |u x|)^2 = ν x * (u x)^2 := by
    rw [mul_pow, Real.sq_sqrt (hν x), sq_abs]
  have cs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun x => Real.sqrt (ν x)) (fun x => Real.sqrt (ν x) * |u x|)
  simp only [term, Real.sq_sqrt (hν _), square, show (∑ x, ν x) = 1 from weight_sum hL _ _,
    Real.sqrt_one, one_mul] at cs
  have near : diamondNorm (Φ t - replacer ρ) ≤ (replacementThreshold - ε) / 2 := by
    rw [nativeDiamond_eq_warmLaw_l1 hL wX wZ F.rates.rate F.lambShift F.lambShift_allowed
      F.lambShift_selfAdjoint R F.basis F.basis_isometry F.basis_code]
    calc
      _ = ∑ x, ν x * |u x| := by
        apply Finset.sum_congr rfl
        intro x _
        change |warmLaw hL wX wZ F.rates.rate (correctionOrigin hL R) t x - ν x| = _
        rw [source, abs_mul, abs_of_nonneg (hν x)]
      _ ≤ _ := cs.trans ((Real.sqrt_le_sqrt density).trans_eq (Real.sqrt_sq (by linarith)))
  have channel := encodedEvolution_isChannel hL wX wZ F.rates.rate F.rates.rate_nonneg F.lambShift
    F.lambShift_allowed F.lambShift_selfAdjoint R F.basis F.basis_isometry F.basis_code t ht
  have bound := optimalDecoderError_ge_replacementThreshold (Φ t) channel ρ
    (physicalGibbsState_posSemidef hL wX wZ) (physicalGibbsState_trace hL wX wZ)
  have err : ε < optimalDecoderError 64 (Φ t) := by linarith
  unfold nativeProfileLife lifetime
  refine iSup_le fun T => iSup_le fun hT => iSup_le fun hgood => ENNReal.ofReal_le_ofReal ?_
  by_contra! h
  exact (not_le_of_gt err) (hgood t ⟨ht, h.le⟩)

omit [NeZero L] in
private theorem ceiling_network_failure {k rMin : ℕ} {W c : ℝ}
    (triple : AdmissibleTriple (2*Real.exp (-W)/(1+Real.exp (-W))) k c rMin)
    (hL : 5 ≤ L) (hs : 0 < ⌈(4/c)*Real.log (L : ℝ)⌉₊)
    (hmesh : 6*⌈(4/c)*Real.log (L : ℝ)⌉₊ < L)
    (hmin : rMin ≤ ⌈(4/c)*Real.log (L : ℝ)⌉₊) :
    4 * badNetworkMass (2*Real.exp (-W)/(1+Real.exp (-W))) L k
      ⌈(4/c)*Real.log (L : ℝ)⌉₊ hs hmesh ≤ 80 / (L : ℝ)^2 := by
  let s := ⌈(4/c)*Real.log (L : ℝ)⌉₊
  have hLpos : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hc := triple.2.1
  have lower : (4/c)*Real.log (L : ℝ) ≤ (s : ℝ) := Nat.le_ceil _
  have linear : 4 * Real.log (L : ℝ) ≤ c * s := by
    calc
      _ = ((4/c)*Real.log (L : ℝ))*c := by field_simp [hc.ne']
      _ ≤ (s : ℝ)*c := mul_le_mul_of_nonneg_right lower hc.le
      _ = _ := mul_comm _ _
  have exp_bound : Real.exp (-c * s) ≤ ((L : ℝ)^4)⁻¹ := by
    calc
      _ ≤ Real.exp (-(4 * Real.log (L : ℝ))) := Real.exp_le_exp.mpr (by linarith)
      _ = _ := by
        rw [Real.exp_neg, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
          Real.exp_nat_mul, Real.exp_log hLpos]
  have tail := triple.2.2.2 L s hs hmesh hmin
  calc
    _ ≤ 4 * (20 * (L : ℝ)^2 * Real.exp (-c * s)) :=
      mul_le_mul_of_nonneg_left tail (by norm_num)
    _ ≤ 4 * (20 * (L : ℝ)^2 * ((L : ℝ)^4)⁻¹) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left exp_bound (by positivity)) (by norm_num)
    _ = _ := by
      field_simp [hLpos.ne']
      norm_num

omit [NeZero L] in
private theorem deadline_approximation {a A p q Γ : ℝ} (ha : 0 < a) (hA : 0 < A)
    (hL : 0 < (L : ℝ)) (hq : 0 < q) (hq' : q < 4095)
    (gap : a / (A * (L : ℝ)^p) ≤ Γ) :
    let C := A * Real.log (4095 / q) / 2
    let t := (C / a) * (L : ℝ)^p
    0 < t ∧ 0 < Γ ∧ 4095 * Real.exp (-(2 * Γ * t)) ≤ q := by
  intro C t
  have hlog : 0 < Real.log (4095 / q) := Real.log_pos ((one_lt_div hq).mpr hq')
  have hP : 0 < (L : ℝ)^p := Real.rpow_pos_of_pos hL _
  have hC : 0 < C := by dsimp only [C]; positivity
  have ht : 0 < t := by dsimp only [t]; positivity
  have hΓ := (div_pos ha (mul_pos hA hP)).trans_le gap
  refine ⟨ht, hΓ, ?_⟩
  have product : 2 * (a / (A * (L : ℝ)^p)) * t = Real.log (4095 / q) := by
    dsimp only [t, C]
    field_simp [ha.ne', hA.ne', hP.ne']
  have hprod : Real.log (4095 / q) ≤ 2 * Γ * t :=
    product ▸ mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left gap (by norm_num)) ht.le
  calc
    _ ≤ 4095 * Real.exp (-Real.log (4095 / q)) := by gcongr
    _ = _ := by rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp

set_option maxHeartbeats 800000 in
private theorem native_profile_uniform_polynomial_bounds {k rMin : ℕ} {W c ε : ℝ}
    (hW : 0 < W) (triple : AdmissibleTriple (2*Real.exp (-W)/(1+Real.exp (-W))) k c rMin)
    (hε : admissible ε) :
    ∃ (C : ℝ) (L₀ : ℕ), 0 < C ∧ 5 ≤ L₀ ∧
      ∀ L ≥ L₀, ∀ [NeZero L] (hL : 5 ≤ L) (F : NativeLowTemperatureData hL)
        (wX wZ : Edge (Fin L) → ℝ) {a₀ : ℝ}, 0 < a₀ →
        BoundedCheckProfile wX wZ W → NativeProfileAttemptFloor hL F wX wZ a₀ →
        ENNReal.ofReal (ε / (24 * F.rates.gamma0 * (L : ℝ)^4)) ≤ nativeProfileLife hL F wX wZ ε ∧
          nativeProfileLife hL F wX wZ ε ≤
            ENNReal.ofReal ((C/a₀) * (L : ℝ)^filmGammaExponent k W c) := by
  have hk : 2 ≤ k := triple.1
  have hc : 0 < c := triple.2.1
  obtain ⟨M, mesh⟩ := exists_logarithmicMesh_sizes c hc rMin
  let d := replacementThreshold - ε
  let q := d^2 / 8
  let A := filmGammaConstant k W
  let p := filmGammaExponent k W c
  let C := A * Real.log (4095 / q) / 2
  have hd : 0 < d := sub_pos.mpr hε.2
  have hd' : d < 2 := by
    have := hε.1
    norm_num [d, replacementThreshold]
    linarith
  have hq : 0 < q := by dsimp only [q]; positivity
  have hq' : q < 4095 := by dsimp only [q]; nlinarith
  have hA : 0 < A := by dsimp [A, filmGammaConstant]; positivity
  have hlog : 0 < Real.log (4095 / q) := Real.log_pos ((one_lt_div hq).mpr hq')
  have hC : 0 < C := by dsimp only [C]; positivity
  let D : ℝ := 3 * 4096^2 * 80
  have large : ∀ᶠ L : ℕ in atTop, Real.sqrt (D / q) ≤ (L : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  obtain ⟨P, large⟩ := eventually_atTop.mp large
  let L₀ := max 5 (max P (max M (2*k)))
  refine ⟨C, L₀, hC, le_max_left _ _, ?_⟩
  intro L above inst hL F wX wZ a₀ ha₀ profile floor
  refine ⟨native_profile_no_jump_lifetime_bound hL F wX wZ hε.1, ?_⟩
  have hLpos : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have P_le : P ≤ L := (le_max_left P _).trans ((le_max_right 5 _).trans above)
  have M_le : M ≤ L := (le_max_left M _).trans
    ((le_max_right P _).trans ((le_max_right 5 _).trans above))
  have width : 2*k ≤ L := (le_max_right M _).trans
    ((le_max_right P _).trans ((le_max_right 5 _).trans above))
  have hsize : k < L := by omega
  let s := ⌈(4/c)*Real.log (L : ℝ)⌉₊
  obtain ⟨hMin, hmesh⟩ := mesh L M_le
  have s20 : 20 ≤ s := (le_max_left _ _).trans hMin
  have hs : 0 < s := by omega
  let δ : ℝ := 80 / (L : ℝ)^2
  let Γ := filmGamma L k s W a₀
  let t := (C/a₀) * (L : ℝ)^p
  have gap : a₀ / (A * (L : ℝ)^p) ≤ Γ :=
    (filmGamma_logarithmicMesh L k width hk W c a₀ hW.le hc ha₀.le hmesh s20).1
  obtain ⟨ht, hΓ, first⟩ := deadline_approximation ha₀ hA hLpos hq hq' gap
  change 0 < t at ht
  change 4095 * Real.exp (-(2 * Γ * t)) ≤ q at first
  have failure (j : SlabDirection) (B : SlabBlock L k) :
      4 * graphEvent (slabGraph j B) (parameter (fun _ => W))
        (fun ω => ¬ physicalSlabGraphGood hL j B (by omega : 0 < k) hsize s hs hmesh ω) ≤ δ := by
    change 4 * graphEvent (slabGraph j B) (fun _ => 2 * Real.exp (-W)/(1+Real.exp (-W)))
      (fun ω => ¬ physicalSlabGraphGood hL j B (by omega : 0 < k) hsize s hs hmesh ω) ≤ δ
    rw [physicalSlabBadMass_eq_intrinsic hL j B _ hsize s hs hmesh]
    exact ceiling_network_failure triple hL hs hmesh ((le_max_right _ _).trans hMin)
  have tail : 3 * 4096^2 * δ ≤ q := by
    have hdq : 0 ≤ D/q := by dsimp [D]; positivity
    have squared := pow_le_pow_left₀ (Real.sqrt_nonneg (D/q)) (large L P_le) 2
    rw [Real.sq_sqrt hdq] at squared
    have bound := (div_le_iff₀ hq).mp squared
    dsimp only [δ]
    rw [← mul_div_assoc]
    exact (div_le_iff₀ (pow_pos hLpos 2)).mpr (by simpa only [D, mul_comm q] using bound)
  have second : 3 * 4096^2 * δ * (1 - Real.exp (-(2*Γ*t))) ≤ q :=
    (mul_le_of_le_one_right (by dsimp only [δ]; positivity)
      (sub_le_self 1 (Real.exp_nonneg _))).trans tail
  apply profile_lifetime_le_of_density_at hL F wX wZ hε.2 t ht.le
  refine (native_profile_warm_density_decay hL (by omega) hsize s hs hmesh hW ha₀ profile
    F.rates floor failure t ht.le).trans ?_
  change 4095 * Real.exp (-(2*Γ*t)) + 3*4096^2*δ * (1 - Real.exp (-(2*Γ*t))) ≤ (d / 2)^2
  calc
    _ ≤ q + q := add_le_add first second
    _ = _ := by dsimp [q]; ring

private theorem polynomial_envelope_log_small {a b J p η : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hJ : 0 < J) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ T : ℝ≥0∞,
      ENNReal.ofReal (a / (n : ℝ)^4) ≤ T → T ≤ ENNReal.ofReal (b * (n : ℝ)^p) →
      |Real.log (J * T.toReal) / (n : ℝ)| < η := by
  have hJb : 0 < J*b := mul_pos hJ hb
  have low : Tendsto (fun n : ℕ => Real.log (J*a / (n : ℝ)^4) / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [zero_mul, Real.exp_zero, mul_one] using log_poly_exp_rate (J*a) 0 (mul_pos hJ ha) 4
  have castLimit : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have logLimit : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
  have constLimit : Tendsto (fun n : ℕ => Real.log (J*b) / (n : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp castLimit).const_mul (Real.log (J*b))
  have high : Tendsto (fun n : ℕ => Real.log (J*b * (n : ℝ)^p) / (n : ℝ)) atTop (𝓝 0) := by
    have lim : Tendsto (fun n : ℕ => Real.log (J*b) / (n : ℝ) + p * (Real.log (n : ℝ) / (n : ℝ)))
        atTop (𝓝 0) := by
      simpa using constLimit.add ((logLimit.comp castLimit).const_mul p)
    apply lim.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hSize : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    rw [Real.log_mul hJb.ne' (Real.rpow_pos_of_pos hSize p).ne', Real.log_rpow hSize]
    ring
  filter_upwards [eventually_ge_atTop (1 : ℕ), (tendsto_order.1 low).1 (-η) (by linarith),
      (tendsto_order.1 high).2 η hη] with n hn loLog hiLog T lo hi
  have hSize : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have loPos : 0 < a / (n : ℝ)^4 := div_pos ha (pow_pos hSize _)
  have hiPos : 0 < b * (n : ℝ)^p := mul_pos hb (Real.rpow_pos_of_pos hSize p)
  have finite : T < ⊤ := hi.trans_lt ENNReal.ofReal_lt_top
  have loReal := ENNReal.toReal_mono finite.ne lo
  have hiReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hi
  rw [ENNReal.toReal_ofReal loPos.le] at loReal
  rw [ENNReal.toReal_ofReal hiPos.le] at hiReal
  have logLo := Real.log_le_log (mul_pos hJ loPos) (mul_le_mul_of_nonneg_left loReal hJ.le)
  have logHi := Real.log_le_log (mul_pos hJ (loPos.trans_le loReal))
    (mul_le_mul_of_nonneg_left hiReal hJ.le)
  rw [← mul_div_assoc] at logLo
  rw [← mul_assoc] at logHi
  exact abs_lt.mpr ⟨loLog.trans_le (div_le_div_of_nonneg_right logLo hSize.le),
    (div_le_div_of_nonneg_right logHi hSize.le).trans_lt hiLog⟩

/-- Corollary VI.2. The deadline and exponent are independent of every
spatial profile, bath, coherent part, initial logical basis and decoder. -/
theorem native_paper_bounded_profile_lifetime {W : ℝ}
    (hW : 0 < W) (hot : W < plusCriticalPenalty) :
    ∃ p : ℝ, 0 ≤ p ∧ ∀ {ε : ℝ}, admissible ε →
      ∃ (C : ℝ) (L₀ : ℕ), 0 < C ∧ 5 ≤ L₀ ∧
        (∀ L ≥ L₀, ∀ [NeZero L] (hL : 5 ≤ L) (F : NativeLowTemperatureData hL)
          (wX wZ : Edge (Fin L) → ℝ) {γ₀ a₀ : ℝ}, F.rates.gamma0 ≤ γ₀ → 0 < a₀ →
          BoundedCheckProfile wX wZ W → NativeProfileAttemptFloor hL F wX wZ a₀ →
          ENNReal.ofReal (ε / (24 * γ₀ * (L : ℝ)^4)) ≤ nativeProfileLife hL F wX wZ ε ∧
            nativeProfileLife hL F wX wZ ε ≤ ENNReal.ofReal ((C/a₀) * (L : ℝ)^p)) ∧
        (∀ {γ₀ a₀ η : ℝ}, 0 < γ₀ → 0 < a₀ → 0 < η →
          ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] (hL : 5 ≤ L) (F : NativeLowTemperatureData hL)
            (wX wZ : Edge (Fin L) → ℝ), F.rates.gamma0 ≤ γ₀ →
            BoundedCheckProfile wX wZ W → NativeProfileAttemptFloor hL F wX wZ a₀ →
            |Real.log ((a₀ / (1 + Real.exp (4 * W))) *
              (nativeProfileLife hL F wX wZ ε).toReal) / (L : ℝ)| < η) := by
  obtain ⟨k, _, rMin, c, triple, _⟩ := native_strict_hot_heat_bath_fiber_gap hW hot
  let p := filmGammaExponent k W c
  have hc := triple.2.1
  have hp : 0 ≤ p := by dsimp [p, filmGammaExponent]; positivity
  refine ⟨p, hp, ?_⟩
  intro ε hε
  obtain ⟨C, L₀, hC, hL₀, bounds⟩ := native_profile_uniform_polynomial_bounds hW triple hε
  have capped (L : ℕ) (above : L₀ ≤ L) [NeZero L] (hL : 5 ≤ L)
      (F : NativeLowTemperatureData hL) (wX wZ : Edge (Fin L) → ℝ) {γ₀ a₀ : ℝ}
      (cap : F.rates.gamma0 ≤ γ₀) (ha₀ : 0 < a₀)
      (profile : BoundedCheckProfile wX wZ W) (floor : NativeProfileAttemptFloor hL F wX wZ a₀) :
      ENNReal.ofReal (ε / (24*γ₀*(L : ℝ)^4)) ≤ nativeProfileLife hL F wX wZ ε ∧
        nativeProfileLife hL F wX wZ ε ≤ ENNReal.ofReal ((C/a₀) * (L : ℝ)^p) := by
    obtain ⟨lower, upper⟩ := bounds L above hL F wX wZ ha₀ profile floor
    refine ⟨le_trans (ENNReal.ofReal_le_ofReal ?_) lower, upper⟩
    have hLpos : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
    exact div_le_div_of_nonneg_left hε.1.le (by positivity [F.rates.gamma0_pos])
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cap (by norm_num)) (by positivity))
  refine ⟨C, L₀, hC, hL₀, capped, ?_⟩
  intro γ₀ a₀ η hγ₀ ha₀ hη
  have estimate := polynomial_envelope_log_small (a := ε / (24*γ₀)) (b := C/a₀) (p := p)
    (J := a₀ / (1+Real.exp (4*W))) (div_pos hε.1 (by positivity)) (div_pos hC ha₀)
    (by positivity) hη
  filter_upwards [eventually_ge_atTop L₀, estimate] with L above small inst hL F wX wZ cap profile floor
  obtain ⟨lower, upper⟩ := capped L above hL F wX wZ cap ha₀ profile floor
  exact small _ (by simpa only [div_div] using lower) upper

end
end PaperA.LowTemperature

end
end NativeBoundedProfileLifetime
-/
-- P1 END PaperA.NativeBoundedProfileLifetime

-- P1 SOURCE PaperA.PauliSlabProfileForm block
/-
module

public import PaperA.PauliSlabAxisFrame
public import PaperA.FKWeightedAffineJoint
public import PaperA.CompletePauliGibbs
public import PaperA.PauliSlabProfilePaths
public import PaperA.PauliSlabSheet
public import PaperA.PauliSlabIntegratedPotential

section PauliSlabProfileGibbs

/-! The exact conditional Gibbs weight on a physical slab orbit with
nonconstant penalties, and the realized-rate comparison on that profile. -/

@[expose] public section
namespace PaperA.PauliSlabScan
noncomputable section

open scoped Classical symmDiff
open PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.LocalAgreement
open PaperA.FK PaperA.FK.Slab PaperA.CompletePauliLift PaperA.PauliQuotient
open PaperA.PauliSlabPotential PaperA.PauliSlabAuxiliary PaperA.PauliSlabGibbs
open PaperA.PauliSlabReindex PaperA.PauliSlabFKLaw

variable {L k : ℕ} [NeZero L]

def BoundedCheckProfile (wX wZ : Edge (Fin L) → ℝ) (W : ℝ) : Prop :=
  ∀ c : Check (L := L), 0 ≤ Sum.elim wX wZ c ∧ Sum.elim wX wZ c ≤ W

def slabEdgePenalty (j : SlabDirection) (B : SlabBlock L k) (wX wZ : Edge (Fin L) → ℝ)
    (e : SlabInternalEdge k j B) : ℝ :=
  Sum.elim wX wZ e.val

private theorem syndromeEnergy_eq_sum_checks (wX wZ : Edge (Fin L) → ℝ) (s : Syndrome (L := L)) :
    syndromeEnergy wX wZ s = ∑ e ∈ syndromeChecks s, Sum.elim wX wZ e := by
  simp [syndromeEnergy, syndromeChecks, Finset.sum_disjSum]

/-- Every realized energy increase changes at most four weighted checks. -/
theorem native_profile_neg_bohrDrop_le (hL : 5 ≤ L) {wX wZ : Edge (Fin L) → ℝ} {W : ℝ}
    (profile : BoundedCheckProfile wX wZ W) (a : SingleFaceLabel L) (s : Syndrome (L := L)) :
    -bohrDrop hL wX wZ a s ≤ 4 * W := by
  let C := syndromeChecks s
  let D := couplingChecks hL a
  let p := Sum.elim wX wZ
  have inside : syndromeChecks (updateSyndrome hL a s) ⊆ C ∪ D := by
    rw [syndromeChecks_update]
    exact Finset.symmDiff_subset_union
  have union_le : (∑ e ∈ C ∪ D, p e) ≤ (∑ e ∈ C, p e) + ∑ e ∈ D, p e := by
    have eq := Finset.sum_union_inter (s₁ := C) (s₂ := D) (f := p)
    have nonneg : 0 ≤ ∑ e ∈ C ∩ D, p e := Finset.sum_nonneg fun e _ => (profile e).1
    linarith only [eq, nonneg]
  have budget : (∑ e ∈ D, p e) ≤ 4 * W := by
    have h := Finset.sum_le_sum (s := D) (fun e _ => (profile e).2)
    simpa only [Finset.sum_const, nsmul_eq_mul, show D.card = 4 from couplingChecks_card hL a,
      Nat.cast_ofNat] using h
  have bound := (Finset.sum_le_sum_of_subset_of_nonneg inside
    (fun e _ _ => (profile e).1)).trans union_le
  rw [bohrDrop, syndromeEnergy_eq_sum_checks, syndromeEnergy_eq_sum_checks, neg_sub]
  dsimp only [C, p] at bound budget
  linarith only [bound, budget]

theorem native_profile_rate_ge (hL : 5 ≤ L) {wX wZ : Edge (Fin L) → ℝ} {W a₀ : ℝ}
    (profile : BoundedCheckProfile wX wZ W) (ha₀ : 0 < a₀) (r : Rates L)
    (floor : ∀ a s, a₀ ≤ r a (bohrDrop hL wX wZ a s) *
      (1 + Real.exp (-bohrDrop hL wX wZ a s))) (x : PauliClass L) (a : SingleFaceLabel L) :
    a₀ / (1 + Real.exp (4 * W)) ≤ rate hL wX wZ r x a := by
  let ω := bohrDrop hL wX wZ a (syndrome hL x)
  change _ ≤ r a ω
  calc
    _ ≤ a₀ / (1 + Real.exp (-ω)) :=
      div_le_div_of_nonneg_left ha₀.le (by positivity)
        (add_le_add_right (Real.exp_le_exp.mpr (native_profile_neg_bohrDrop_le hL profile a _)) _)
    _ ≤ _ := (div_le_iff₀ (by positivity)).mpr (floor a (syndrome hL x))

private theorem internalDefects_map_eq (j : SlabDirection) (B : SlabBlock L k) (s : Syndrome (L := L)) :
    (internalDefects k j B s).map ⟨Subtype.val, Subtype.val_injective⟩ =
      syndromeChecks s ∩ slabChecks k j B := by
  ext c
  constructor
  · intro hc
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hc
    exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha).2, a.property⟩
  · intro hc
    obtain ⟨hs, hB⟩ := Finset.mem_inter.mp hc
    exact Finset.mem_map.mpr ⟨⟨c, hB⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, rfl⟩

def slabProfileActivity (j : SlabDirection) (B : SlabBlock L k) (wX wZ : Edge (Fin L) → ℝ)
    (e : SlabInternalEdge k j B) : ℝ := Real.exp (-slabEdgePenalty j B wX wZ e)

private theorem stationary_weight_factor_on_slabOrbit (hL : 5 ≤ L)
    (j : SlabDirection) (B : SlabBlock L k) (wX wZ : Edge (Fin L) → ℝ) (base : PauliClass L) :
    ∃ C > (0 : ℝ), ∀ x ∈ slabOrbit hL k j B base,
      weight hL wX wZ x = C * ∏ e ∈ internalDefects k j B (syndrome hL x), slabProfileActivity j B wX wZ e := by
  let O := slabOrbit hL k j B base
  let Cex := syndromeChecks (syndrome hL base) \ slabChecks k j B
  let p := Sum.elim wX wZ
  let deduced := ∑ e ∈ Cex, p e
  let Z := partitionFunction (syndromeEnergy wX wZ)
  let C := Real.exp (-deduced) / Z / 4096
  have Cpos : 0 < C :=
    div_pos (div_pos (Real.exp_pos _) (syndromePartitionFunction_pos _ _)) (by norm_num)
  refine ⟨C, Cpos, fun x hx => ?_⟩
  let S := syndromeChecks (syndrome hL x)
  let inside := S ∩ slabChecks k j B
  have exterior : S \ inside = Cex := by
    have eq : S \ inside = S \ slabChecks k j B := by
      ext e
      simp only [inside, Finset.mem_sdiff, Finset.mem_inter]
      tauto
    exact eq.trans (slabOrbit_exteriorChecks_eq hL k j B base hx)
  have sum_eq : syndromeEnergy wX wZ (syndrome hL x) = (∑ e ∈ inside, p e) + deduced := by
    have h := Finset.sum_sdiff (Finset.inter_subset_left : inside ⊆ S) (f := p)
    rw [exterior] at h
    rw [syndromeEnergy_eq_sum_checks]
    change _ = (∑ e ∈ inside, p e) + ∑ e ∈ Cex, p e
    simpa only [add_comm] using h.symm
  have local_product :
      (∏ e ∈ internalDefects k j B (syndrome hL x), slabProfileActivity j B wX wZ e) =
        Real.exp (-(∑ e ∈ inside, p e)) := by
    change _ = Real.exp (-(∑ e ∈ syndromeChecks (syndrome hL x) ∩ slabChecks k j B, p e))
    rw [← internalDefects_map_eq j B (syndrome hL x)]
    simp only [Finset.sum_map, Function.Embedding.coeFn_mk]
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    rfl
  change Real.exp (-(syndromeEnergy wX wZ (syndrome hL x))) / Z / 4096 = _
  rw [sum_eq, neg_add, Real.exp_add, local_product]
  dsimp only [C]
  ring

theorem profileSlab_conditional_eq_affineGibbs (hL : 5 ≤ L)
    (j : SlabDirection) (B : SlabBlock L k) (hk : 0 < k) (hsize : k < L)
    (wX wZ : Edge (Fin L) → ℝ) (base : PauliClass L) (a : slabFaceQuotient j B hk hsize) :
    let Q := quotientOrbitEquiv hL j B hk hsize base
    weightedAffineGibbs (slabProfileActivity j B wX wZ)
      (affineSlabSupport j B hk hsize (internalBits hL j B base)) a =
      weight hL wX wZ (Q a).val / (∑ x ∈ slabOrbit hL k j B base, weight hL wX wZ x) := by
  intro Q
  obtain ⟨C, hC, factor⟩ := stationary_weight_factor_on_slabOrbit hL j B wX wZ base
  let S := affineSlabSupport j B hk hsize (internalBits hL j B base)
  let u := slabProfileActivity j B wX wZ
  have actual (z : slabFaceQuotient j B hk hsize) : weight hL wX wZ (Q z).val = C * ∏ e ∈ S z, u e := by
    have eq : S z = internalDefects k j B (syndrome hL (Q z).val) :=
      slabScanSupport_eq_internalDefects hL j B hk hsize base z
    rw [eq]
    exact factor _ (Q z).property
  have mass : (∑ x ∈ slabOrbit hL k j B base, weight hL wX wZ x) =
      C * weightedAffinePartition u S := by
    rw [Finset.sum_subtype (p := fun y => y ∈ slabOrbit hL k j B base)
      (F := inferInstanceAs (Fintype (SlabOrbitPoint hL k j B base))) _ (fun _ => Iff.rfl)]
    rw [← Equiv.sum_comp Q (fun x => weight hL wX wZ x.val)]
    simp only [actual, weightedAffinePartition, Finset.mul_sum]
  rw [mass, actual, mul_div_mul_left _ _ hC.ne']
  rfl

end
end PaperA.PauliSlabScan

end
end PauliSlabProfileGibbs

section PauliSlabProfileForm

/-! The defective form of one physical slab, using its actual profile
weights and actual single-face rates. -/

@[expose] public section
namespace PaperA.PauliSlabScan
noncomputable section

open scoped Classical
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.FK.Slab
open PaperA.PauliSlabAuxiliary PaperA.PauliSlabPotential PaperA.PauliSlabReindex
open PaperA.PauliSlabFKLaw PaperA.PauliSlabGibbs PaperA.PauliSlabOrbit PaperA.PauliQuotient
open PaperA.LogicalFiber PaperA.LogicalSignDecomposition
open PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.CompletePauliLift

variable {L k : ℕ} [NeZero L]

def slabProfileJumpEnergy (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (wX wZ : Edge (Fin L) → ℝ) (r : Rates L) (f : PauliClass L → ℝ) (x : PauliClass L) : ℝ :=
  ∑ a ∈ slabLabels hL k j B, rate hL wX wZ r x a * (f (move hL a x) - f x)^2

private theorem sum_over_slabOrbits_le (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (F H : PauliClass L → ℝ)
    (leOrbits : ∀ base : PauliClass L,
      (∑ x ∈ slabOrbit hL k j B base, F x) ≤ ∑ x ∈ slabOrbit hL k j B base, H x) :
    ∑ x, F x ≤ ∑ x, H x := by
  let S := slabTranslations hL k j B
  let Q := PauliClass L ⧸ S
  let q := S.mkQ
  let : Fintype Q := Fintype.ofSurjective q S.mkQ_surjective
  let base (a : Q) : PauliClass L := Classical.choose (S.mkQ_surjective a)
  have he (a : Q) : q (base a) = a := Classical.choose_spec (S.mkQ_surjective a)
  have fiber (a : Q) : Finset.univ.filter (fun x => q x = a) = slabOrbit hL k j B (base a) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [mem_slabOrbit_iff_sub_mem_translations hL k j B (base a) x]
    have eq : q x = a ↔ q (x - base a) = 0 := by rw [map_sub, he a, sub_eq_zero]
    rw [eq]
    change x - base a ∈ LinearMap.ker S.mkQ ↔ _
    rw [S.ker_mkQ]
  rw [← Finset.sum_fiberwise Finset.univ q F, ← Finset.sum_fiberwise Finset.univ q H]
  exact Finset.sum_le_sum fun a _ => by rw [fiber]; exact leOrbits (base a)

private abbrev wordFintype (L : ℕ) [NeZero L] : Fintype (Word L 4) :=
  Fintype.ofInjective (fun w : Word L 4 => (dirs w, baseOf w)) fun a b h => by
    have ha := native_word a
    have he := Prod.mk.inj h
    rw [he.1, he.2, native_word] at ha
    exact ha.symm

set_option maxHeartbeats 1000000 in
theorem profileSlab_defective_form (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) (s : ℕ) (hs : 0 < s) (hmesh : 6*s < L)
    {W a₀ : ℝ} (hW : 0 < W) (ha₀ : 0 < a₀)
    {wX wZ : Edge (Fin L) → ℝ} (profile : BoundedCheckProfile wX wZ W)
    (r : Rates L)
    (floor : ∀ a z, a₀ ≤ r a (bohrDrop hL wX wZ a z) * (1 + Real.exp (-bohrDrop hL wX wZ a z)))
    {δ : ℝ}
    (failure : 4 * graphEvent (slabGraph j B) (parameter (fun _ => W))
      (fun ω => ¬ physicalSlabGraphGood hL j B hk hsize s hs hmesh ω) ≤ δ)
    (f : PauliClass L → ℝ)
    (oscillation : ∀ x, (f (x + (logicalMembraneBasis hL j).val) - f x)^2 ≤ 4096^2) :
    (a₀ * filmKappa L k s W / 4) *
      ((∑ x, weight hL wX wZ x * (f (x + (logicalMembraneBasis hL j).val) - f x)^2) -
        4096^2 * δ) ≤ (1/2 : ℝ) * ∑ x, weight hL wX wZ x * slabProfileJumpEnergy hL j B wX wZ r f x := by
  let : Fintype (Word L 4) := wordFintype L
  let ν := weight hL wX wZ
  let bShift := (logicalMembraneBasis hL j).val
  let D (x : PauliClass L) := (f (x + bShift) - f x)^2
  let J := slabProfileJumpEnergy hL j B wX wZ r f
  let K := filmPathScale L k s W
  let g := a₀ / (1 + Real.exp (4*W))
  let C := g / (2*K)
  have hK : 0 < K := filmPathScale_pos s hs hmesh hk W
  have hg : 0 < g := by dsimp [g]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have c_eq : a₀ * filmKappa L k s W / 4 = C := by
    have exp_eq : (Real.exp (-W)^4)⁻¹ = Real.exp (4*W) := by
      rw [← Real.exp_nat_mul, ← Real.exp_neg]
      congr 1
      push_cast
      ring
    change a₀ * (2 / (K * (1 + (Real.exp (-W)^4)⁻¹))) / 4 = C
    rw [exp_eq]
    dsimp only [C, g]
    field_simp [hK.ne', show 1 + Real.exp (4*W) ≠ 0 by positivity]
    ring
  have orbit (base : PauliClass L) :
      ∑ x ∈ slabOrbit hL k j B base, ν x * (C * (D x - 4096^2*δ)) ≤
        ∑ x ∈ slabOrbit hL k j B base, ν x * ((1/2 : ℝ) * J x) := by
    let Q := quotientOrbitEquiv hL j B hk hsize base
    let M := quotientTranslationMap hL j B hk hsize
    let move := framedScanMove j B hk hsize
    let b := internalBits hL j B base
    let S := affineSlabSupport j B hk hsize b
    let w := slabEdgePenalty j B wX wZ
    let u := slabProfileActivity j B wX wZ
    let μ := weightedAffineGibbs u S
    let good := physicalSlabGood hL j B hk hsize s hs hmesh
    let qual := physicalSlabGraphGood hL j B hk hsize s hs hmesh
    let Z := ∑ x ∈ slabOrbit hL k j B base, ν x
    have localBound (e) : 0 ≤ w e ∧ w e ≤ W := profile e.val
    have uPos (e) : 0 < u e := Real.exp_pos _
    have uUpper (e) : u e ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (localBound e).1)
    have uLower (e) : Real.exp (-W) ≤ u e := Real.exp_le_exp.mpr (neg_le_neg (localBound e).2)
    have Qshift (a c) : (Q (a+c)).val = (Q a).val + M c := by
      change base + M (a+c) = (base + M a) + M c
      simp only [map_add, add_assoc]
    have shift (a) : ‖f (Q (a + affineSlabSheet j B hk hsize)).val - f (Q a).val‖^2 = D (Q a).val := by
      rw [Qshift, Real.norm_eq_abs, sq_abs]
      change (f ((Q a).val + framedSheetClass hL j B hk hsize) - f (Q a).val)^2 = _
      rw [framedSheetClass_eq_logicalMembraneBasis hL j B hk hsize]
    have path := affineProfileGoodNetwork_wordPaths_le hL j B hk hsize b s hs hmesh hW u uLower uUpper
      (fun a => f (Q a).val)
    have weights (a) : μ a = ν (Q a).val / Z :=
      profileSlab_conditional_eq_affineGibbs hL j B hk hsize wX wZ base a
    have mu_nonneg (a) : 0 ≤ μ a := by
      unfold μ weightedAffineGibbs
      exact div_nonneg (Finset.prod_nonneg fun e _ => (uPos e).le) (weightedAffinePartition_pos uPos _).le
    have bad : (∑ a, ∑ ω, if ¬ good ω then weightedAffineJoint u S a ω else 0) ≤ δ := by
      have fixed := affineProfileSlab_failure_le hL j B hk hsize b s hs hmesh w
        (fun e => (localBound e).1) (fun e => (localBound e).2)
      have same (ω) : good ω ↔ qual ω := physicalSlabGood_iff_graphGood hL j B hk hsize s hs hmesh ω
      have bounded := fixed.trans failure
      change (∑ a, ∑ ω, if ¬ qual ω then weightedAffineJoint u S a ω else 0) ≤ δ at bounded
      simpa only [same] using bounded
    let mass a ω := weightedAffineJoint u S a ω
    have badD : (∑ a, ∑ ω, if ¬ good ω then mass a ω * D (Q a).val else 0) ≤ 4096^2*δ := by
      calc
        _ ≤ ∑ a, ∑ ω, if ¬ good ω then mass a ω * (4096^2 : ℝ) else 0 := by
          apply Finset.sum_le_sum
          intro a _
          apply Finset.sum_le_sum
          intro ω _
          split
          · exact mul_le_mul_of_nonneg_left (oscillation (Q a).val) (weightedAffineJoint_nonneg uPos uUpper S a ω)
          · exact le_rfl
        _ = (∑ a, ∑ ω, if ¬ good ω then mass a ω else 0) * (4096^2 : ℝ) := by
          simp only [ite_mul, zero_mul, Finset.sum_mul]
        _ ≤ _ := (mul_le_mul_of_nonneg_right bad (by norm_num)).trans_eq (mul_comm _ _)
    have grouping : (∑ a, μ a * D (Q a).val) =
        (∑ a, ∑ ω, if good ω then mass a ω * D (Q a).val else 0) +
          ∑ a, ∑ ω, if ¬ good ω then mass a ω * D (Q a).val else 0 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      change weightedAffineGibbs u S a * D (Q a).val = _
      rw [← weightedAffineJoint_firstMarginal, Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro ω _
      by_cases goodHere : good ω <;> simp [goodHere, mass]
    have unfold_labels (a : slabFaceQuotient j B hk hsize) :
        (∑ z : Word L 4, μ a * ‖f (Q (a + move (atom z))).val - f (Q a).val‖^2) =
          ∑ a' ∈ slabLabels hL k j B, μ a * (f (PauliQuotient.move hL a' (Q a).val) - f (Q a).val)^2 := by
      simp only [Qshift, ← Finset.mul_sum]
      apply congrArg (μ a * ·)
      let energy z := ‖f ((Q a).val + M (slabScanMove j B hk hsize (atom z))) - f (Q a).val‖^2
      calc
        _ = ∑ z : Word L 4, energy (axisWordEquiv (slabAxisFrame j) z) := by
          simp only [energy, move, framedScanMove, LinearMap.comp_apply, recode_atom]
        _ = ∑ z : Word L 4, energy z := Equiv.sum_comp _ energy
        _ = _ := by
          rw [sum_cubicalMoves_eq_sum_slabLabels hL j B hk hsize f (Q a).val]
          simp only [Real.norm_eq_abs, sq_abs]
    have goodBound : (∑ a, ∑ ω, if good ω then mass a ω * D (Q a).val else 0) ≤
        K * ∑ a, ∑ a' ∈ slabLabels hL k j B,
          μ a * (f (PauliQuotient.move hL a' (Q a).val) - f (Q a).val)^2 := by
      change (∑ a, ∑ ω, if good ω then
          mass a ω * ‖f (Q (a + affineSlabSheet j B hk hsize)).val - f (Q a).val‖^2 else 0) ≤
        K * ∑ a, ∑ z : Word L 4, μ a * ‖f (Q (a + move (atom z))).val - f (Q a).val‖^2 at path
      simpa only [shift, unfold_labels] using path
    have jump : g * (∑ a, ∑ a' ∈ slabLabels hL k j B,
          μ a * (f (PauliQuotient.move hL a' (Q a).val) - f (Q a).val)^2) ≤ ∑ a, μ a * J (Q a).val := by
      simp only [Finset.mul_sum, J, slabProfileJumpEnergy]
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro a' _
      let E := (f (PauliQuotient.move hL a' (Q a).val) - f (Q a).val)^2
      have lower : g ≤ rate hL wX wZ r (Q a).val a' :=
        native_profile_rate_ge hL profile ha₀ r floor (Q a).val a'
      change g * (μ a * E) ≤ μ a * (rate hL wX wZ r (Q a).val a' * E)
      rw [← mul_left_comm (rate hL wX wZ r (Q a).val a') (μ a) E]
      exact mul_le_mul_of_nonneg_right lower (mul_nonneg (mu_nonneg a) (sq_nonneg _))
    have total : (∑ a, μ a * D (Q a).val) - 4096^2*δ ≤
        K * ∑ a, ∑ a' ∈ slabLabels hL k j B,
          μ a * (f (PauliQuotient.move hL a' (Q a).val) - f (Q a).val)^2 := by
      rw [grouping]
      linarith only [goodBound, badD]
    have hZ : 0 < Z := by
      have baseMem : base ∈ slabOrbit hL k j B base := by
        rw [mem_slabOrbit_iff_sub_mem_translations, sub_self]
        exact Submodule.zero_mem _
      exact Finset.sum_pos (fun x _ => weight_pos hL wX wZ x) ⟨base, baseMem⟩
    have join : ∀ F : PauliClass L → ℝ,
        (∑ x ∈ slabOrbit hL k j B base, ν x * F x) = Z * ∑ a, μ a * F (Q a).val := by
      intro F
      rw [Finset.sum_subtype (p := fun y => y ∈ slabOrbit hL k j B base)
        (F := inferInstanceAs (Fintype (SlabOrbitPoint hL k j B base))) _ (fun _ => Iff.rfl)]
      rw [← Equiv.sum_comp Q (fun x => ν x.val * F x.val), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [weights a]
      field_simp [hZ.ne']
    have μsum : (∑ a, μ a) = 1 := by
      change (∑ a, weightedAffineGibbs u S a) = 1
      simp_rw [← weightedAffineJoint_firstMarginal]
      exact weightedAffineJoint_sum uPos S
    have bound :
        C * ((∑ a, μ a * D (Q a).val) - 4096^2*δ) ≤ (1/2 : ℝ) * ∑ a, μ a * J (Q a).val := by
      have ratio : C*K = g/2 := by dsimp [C]; field_simp [hK.ne']
      have scaled := mul_le_mul_of_nonneg_left total hC.le
      rw [← mul_assoc, ratio] at scaled
      linarith only [scaled, jump]
    have rearrange : (∑ a, μ a * (C*(D (Q a).val - 4096^2*δ))) =
        C * ((∑ a, μ a * D (Q a).val) - 4096^2*δ) := by
      simp only [mul_left_comm (μ _), ← Finset.mul_sum, mul_sub, Finset.sum_sub_distrib,
        ← Finset.sum_mul, μsum, one_mul]
    rw [join, join, rearrange]
    apply mul_le_mul_of_nonneg_left _ hZ.le
    refine bound.trans_eq ?_
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring
  have summed := sum_over_slabOrbits_le hL j B _ _ orbit
  rw [c_eq]
  have lhs : (∑ x, ν x * (C * (D x - 4096^2*δ))) =
      C * ((∑ x, ν x * D x) - 4096^2*δ) := by
    simp only [mul_left_comm (ν _), ← Finset.mul_sum, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, show (∑ x, ν x) = 1 from weight_sum hL wX wZ, one_mul]
  have rhs : (∑ x, ν x * ((1/2 : ℝ) * J x)) = (1/2 : ℝ) * ∑ x, ν x * J x := by
    simp only [mul_left_comm (ν _), Finset.mul_sum]
  rw [lhs, rhs] at summed
  exact summed

end
end PaperA.PauliSlabScan

end
end PauliSlabProfileForm
-/
-- P1 END PaperA.PauliSlabProfileForm

-- P1 SOURCE PaperA.PauliSlabProfilePaths block
/-
module

public import PaperA.FKWeightedAffineJoint
public import PaperA.FKDecreasingTilt
public import PaperA.PauliSlabNetworkEvent

section FKWeightedAffineMarginal

/-! The inhomogeneous affine edge marginal is the ordinary inhomogeneous
FK law with the same admissibility and homology tilt. -/

@[expose] public section
namespace PaperA.FK
noncomputable section

open scoped Classical

variable {V E A H : Type*} [Fintype V] [Fintype E] [Fintype A]
variable [AddCommGroup A] [Module Bit A] [AddCommGroup H] [Module Bit H]

def weightedAffineEdgeMarginal (u : E → ℝ) (D : A →ₗ[Bit] Bits E)
    (b : Bits E) (ω : Finset E) : ℝ :=
  ∑ a, weightedAffineJoint u (fun x => affineSyndromeSupport (b + D x)) a ω

private theorem affineSupport_cover_iff (s : Bits E) (ω : Finset E) :
    affineSyndromeSupport s ⊆ ω ↔ s ∈ openSpace ω := by
  constructor
  · intro h e he
    by_contra hn
    exact he (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩))
  · intro h e he
    by_contra hn
    exact (Finset.mem_filter.mp he).2 (h e hn)

private theorem weightedAffineEdgeMarginal_eq_count (u : E → ℝ) (D : A →ₗ[Bit] Bits E)
    (b : Bits E) (ω : Finset E) :
    weightedAffineEdgeMarginal u D b ω =
      (Nat.card (CoveredAffinePoints D b ω) : ℝ) * weightedBernoulliMass u ω /
        weightedAffinePartition u (fun x => affineSyndromeSupport (b + D x)) := by
  unfold weightedAffineEdgeMarginal weightedAffineJoint weightedCoveringWeight
  rw [← Finset.sum_div]
  congr 1
  simp_rw [affineSupport_cover_iff]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card, Fintype.card_subtype]

private theorem weightedBernoulliMass_eq_fk_selected (w : E → ℝ) (ω : Finset E) :
    weightedBernoulliMass (fun e => Real.exp (-w e)) ω =
      (∏ e : E, (1 + Real.exp (-w e))) * selected ω (fun e => parameter w e / 2)
        (fun e => 1 - parameter w e) := by
  rw [weightedBernoulliMass, selected, selected, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro e _
  have h : 0 < 1 + Real.exp (-w e) := by positivity
  by_cases he : e ∈ ω <;> simp only [he, ite_true, ite_false, parameter] <;> field_simp
  ring

private theorem weightedAffineEdgeMarginal_eq_scaled (G : Graph V E)
    (h : cycles G Finset.univ →ₗ[Bit] H) (D : A →ₗ[Bit] Bits E)
    (hD : LinearMap.range D ≤ cycles G Finset.univ)
    (hker : ∀ s : cycles G Finset.univ, h s = 0 ↔ s.val ∈ LinearMap.range D)
    (b : Bits E) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    ∃ C : ℝ, ∀ ω : Finset E,
      weightedAffineEdgeMarginal (fun e => Real.exp (-w e)) D b ω =
        C * (graphLaw G (parameter w) ω * affineTilt G h D b ω) := by
  let u := fun e => Real.exp (-w e)
  let p := parameter w
  let Z := weightedAffinePartition u (fun x => affineSyndromeSupport (b + D x))
  let C₀ := ∏ e : E, (1 + u e)
  let K : ℝ := Nat.card (LinearMap.ker D)
  refine ⟨K * C₀ * partition G p / ((2 : ℝ)^Fintype.card V * Z), fun ω => ?_⟩
  rw [weightedAffineEdgeMarginal_eq_count]
  change ((Nat.card (CoveredAffinePoints D b ω) : ℝ) * weightedBernoulliMass u ω) / Z = _
  by_cases ha : affineAdmissible D b ω
  · rw [affineTilt, ite_eq_left ha, weightedBernoulliMass_eq_fk_selected w ω]
    let M : ℝ := Nat.card (cycles G ω)
    let r := affineWindRank G h ω
    have count : (Nat.card (CoveredAffinePoints D b ω) : ℝ) * (2 : ℝ)^r = K * M := by
      dsimp only [r, K, M]
      exact_mod_cast coveredAffinePoints_card_mul_pow_rank G D h hD hker b ω ha
    have card : (Nat.card (CoveredAffinePoints D b ω) : ℝ) = K * M / (2 : ℝ)^r :=
      (eq_div_iff (by positivity)).2 count
    have mass : selected ω (fun e => p e / 2) (fun e => 1 - p e) =
        (weight G p ω / M) / (2 : ℝ)^Fintype.card V := by
      apply (eq_div_iff (by positivity)).2
      rw [mul_comm]
      exact (mass_per_cycle G p ω).symm
    have mne : M ≠ 0 := by
      dsimp only [M]
      exact_mod_cast (Nat.card_pos : 0 < Nat.card (cycles G ω)).ne'
    have zne : Z ≠ 0 := (weightedAffinePartition_pos (fun _ => Real.exp_pos _) _).ne'
    have pne : partition G p ≠ 0 := (partition_pos G (parameter_mem hw)).ne'
    change ((Nat.card (CoveredAffinePoints D b ω) : ℝ) *
      (C₀ * selected ω (fun e => p e / 2) (fun e => 1 - p e))) / Z =
      _ * (graphLaw G p ω * ((2 : ℝ)^r)⁻¹)
    rw [card, mass, graphLaw]
    field_simp
  · let _ : IsEmpty (CoveredAffinePoints D b ω) := ⟨fun a => ha ⟨a.val, a.property⟩⟩
    simp [affineTilt, ha]

theorem weightedAffineEdgeMarginal_eq_normalized_fk_tilt (G : Graph V E)
    (h : cycles G Finset.univ →ₗ[Bit] H) (D : A →ₗ[Bit] Bits E)
    (hD : LinearMap.range D ≤ cycles G Finset.univ)
    (hker : ∀ s : cycles G Finset.univ, h s = 0 ↔ s.val ∈ LinearMap.range D)
    (b : Bits E) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (ω : Finset E) :
    weightedAffineEdgeMarginal (fun e => Real.exp (-w e)) D b ω =
      (graphLaw G (parameter w) ω * affineTilt G h D b ω) /
        (∑ η, graphLaw G (parameter w) η * affineTilt G h D b η) := by
  obtain ⟨C, eq⟩ := weightedAffineEdgeMarginal_eq_scaled G h D hD hker b w hw
  let U (η : Finset E) := graphLaw G (parameter w) η * affineTilt G h D b η
  let Z := ∑ η, U η
  have one : C * Z = 1 := by
    dsimp only [Z]
    rw [Finset.mul_sum]
    simp_rw [show ∀ η, C * U η = weightedAffineEdgeMarginal (fun e => Real.exp (-w e)) D b η
      from fun η => (eq η).symm]
    unfold weightedAffineEdgeMarginal
    rw [Finset.sum_comm]
    exact weightedAffineJoint_sum (fun _ => Real.exp_pos _) _
  have zne : Z ≠ 0 := by
    intro hz
    simp [hz] at one
  change _ = U ω / Z
  rw [eq ω]
  apply (eq_div_iff zne).2
  change (C * U ω) * Z = U ω
  rw [mul_right_comm, one, one_mul]

theorem weightedAffineEdgeMarginal_decreasing_le (G : Graph V E)
    (h : cycles G Finset.univ →ₗ[Bit] H) (D : A →ₗ[Bit] Bits E)
    (hD : LinearMap.range D ≤ cycles G Finset.univ)
    (hker : ∀ s : cycles G Finset.univ, h s = 0 ↔ s.val ∈ LinearMap.range D)
    (rank : ∀ ω, affineWindRank G h ω ≤ 2)
    (b : Bits E) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) {W : ℝ}
    (cap : ∀ e, w e ≤ W) (P : Finset E → Prop) (hP : ∀ a c, a ⊆ c → P c → P a) :
    (∑ ω, if P ω then weightedAffineEdgeMarginal (fun e => Real.exp (-w e)) D b ω else 0) ≤
      4 * graphEvent G (parameter (fun _ => W)) P := by
  let p := parameter w
  let q := parameter (fun _ : E => W)
  let admiss := affineAdmissible D b
  let tilt (ω : Finset E) : ℝ := ((2 : ℝ)^affineWindRank G h ω)⁻¹
  let Z := ∑ ω, if admiss ω then graphLaw G p ω * tilt ω else 0
  have hp : admissible p := parameter_mem hw
  have hq : admissible q := parameter_mem (fun e => (hw e).trans (cap e))
  have ppos (e) : 0 < p e := by dsimp [p, parameter]; positivity
  have carrier : admiss Finset.univ := ⟨0, fun e he => (he (Finset.mem_univ e)).elim⟩
  have hCarrier := graphEvent_pos_of_univ G hp ppos admiss carrier
  have tilt_range (ω) (_ : admiss ω) : (1 / 4 : ℝ) ≤ tilt ω ∧ tilt ω ≤ 1 := by
    have hPos : 0 < (2 : ℝ)^affineWindRank G h ω := by positivity
    have hPow : (2 : ℝ)^affineWindRank G h ω ≤ (2 : ℝ)^(2 : ℕ) :=
      pow_le_pow_right₀ (by norm_num) (rank ω)
    exact ⟨by simpa only [show ((2 : ℝ)^(2 : ℕ))⁻¹ = 1 / 4 by norm_num] using inv_anti₀ hPos hPow,
      (inv_le_one₀ hPos).2 (one_le_pow₀ (by norm_num))⟩
  obtain ⟨_, narrow, crude⟩ := graphTilt_decreasing_le G hp admiss P
    (fun _ _ inc ha => affineAdmissible_mono D b inc ha) hP hCarrier tilt tilt_range
  have sum_eq :
      (∑ ω, if P ω then weightedAffineEdgeMarginal (fun e => Real.exp (-w e)) D b ω else 0) =
        (∑ ω, if admiss ω ∧ P ω then graphLaw G p ω * tilt ω else 0) / Z := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro ω _
    have point (η : Finset E) : graphLaw G p η * affineTilt G h D b η =
        if admiss η then graphLaw G p η * tilt η else 0 := by
      change graphLaw G p η * (if admiss η then tilt η else 0) = _
      rw [mul_ite, mul_zero]
    rw [weightedAffineEdgeMarginal_eq_normalized_fk_tilt G h D hD hker b w hw]
    change (if P ω then graphLaw G p ω * affineTilt G h D b ω /
      (∑ η, graphLaw G p η * affineTilt G h D b η) else 0) = _
    simp_rw [point]
    by_cases hAd : admiss ω <;> by_cases hOcc : P ω <;> simp [hAd, hOcc, Z]
  have param (e) : q e ≤ p e := by
    dsimp [p, q, parameter]
    have he := Real.exp_le_exp.mpr (neg_le_neg (cap e))
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [he]
  have monotone := fk_monotone G hq hp param (fun ω => ¬ P ω)
    (fun a c inc no good => no (hP a c inc good))
  have anti : graphEvent G p P ≤ graphEvent G q P := by
    have comp (v : E → ℝ) (hv : admissible v) :
        graphEvent G v P + graphEvent G v (fun ω => ¬ P ω) = 1 := by
      unfold graphEvent
      rw [← Finset.sum_add_distrib, ← graphLaw_sum G hv]
      apply Finset.sum_congr rfl
      intro a _
      by_cases good : P a <;> simp [good]
    linarith only [monotone, comp p hp, comp q hq]
  rw [sum_eq]
  exact (narrow.trans crude).trans (mul_le_mul_of_nonneg_left anti (by norm_num))

end
end PaperA.FK

end
end FKWeightedAffineMarginal

section FKWeightedForcedMixture

/-! A bounded profile is a mixture of the lower constant activity law
with additional edges forced open. The affine conditioning reweights the
mixture by the corresponding partition sums. -/

@[expose] public section
namespace PaperA.FK
noncomputable section

open scoped Classical

variable {E A : Type*} [Fintype E] [Fintype A]

def forcedProfile (u₀ : ℝ) (u : E → ℝ) (e : E) : ℝ := (u e - u₀) / (1 - u₀)

private theorem bernoulli_forced_coefficient (u₀ : ℝ) (v : E → ℝ)
    (F ω : Finset E) :
    (if F ⊆ ω then weightedBernoulliMass v F * (u₀ ^ F.card)⁻¹ else 0) =
      selected F (fun e => if e ∈ ω then v e / u₀ else 0) (fun e => 1 - v e) := by
  by_cases cover : F ⊆ ω
  · rw [ite_eq_left cover, ← div_eq_mul_inv, weightedBernoulliMass, selected, selected,
      ← show (∏ e : E, (if e ∈ F then u₀ else 1)) = u₀ ^ F.card by simp, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro e _
    by_cases he : e ∈ F
    · simp [he, cover he]
    · simp [he]
  · have someMissing : ∃ e ∈ F, e ∉ ω := by
      by_contra! no
      exact cover (fun e he => no e he)
    obtain ⟨e, he, missing⟩ := someMissing
    rw [ite_eq_right cover, selected]
    exact (Finset.prod_eq_zero (Finset.mem_univ e) (by simp [he, missing])).symm

theorem weightedCoveringWeight_forced_mixture (u₀ : ℝ) (hu₀ : 0 < u₀) (hu₁ : u₀ < 1)
    (u : E → ℝ) (s ω : Finset E) :
    weightedCoveringWeight u s ω =
      ∑ F : Finset E, weightedBernoulliMass (forcedProfile u₀ u) F * (u₀^F.card)⁻¹ *
        coveringWeight u₀ (s ∪ F) ω := by
  let v := forcedProfile u₀ u
  by_cases hs : s ⊆ ω
  · have entry (F : Finset E) :
        weightedBernoulliMass v F * (u₀^F.card)⁻¹ * coveringWeight u₀ (s ∪ F) ω =
          (if F ⊆ ω then weightedBernoulliMass v F * (u₀^F.card)⁻¹ else 0) *
            bernoulliMass u₀ ω := by
      by_cases cover : F ⊆ ω
      · rw [coveringWeight, ite_eq_left (Finset.union_subset hs cover), ite_eq_left cover]
      · rw [coveringWeight, ite_eq_right (fun h => cover (Finset.subset_union_right.trans h)),
          ite_eq_right cover, mul_zero, zero_mul]
    rw [weightedCoveringWeight, ite_eq_left hs]
    change _ = ∑ F : Finset E, weightedBernoulliMass v F * (u₀^F.card)⁻¹ * coveringWeight u₀ (s ∪ F) ω
    simp_rw [entry, bernoulli_forced_coefficient u₀ v]
    rw [← Finset.sum_mul, sum_selected, weightedBernoulliMass, bernoulliMass, selected, selected,
      ← Finset.prod_mul_distrib]
    have w_eq (e : E) : u e = u₀ + (1 - u₀) * v e := by
      dsimp [v, forcedProfile]
      field_simp [sub_ne_zero.mpr hu₁.ne.symm]
      ring
    apply Finset.prod_congr rfl
    intro e _
    by_cases he : e ∈ ω
    · simp only [he, ite_true]
      calc
        u e = u₀ + (1 - u₀) * v e := w_eq e
        _ = (v e / u₀ + (1 - v e)) * u₀ := by field_simp [hu₀.ne']; ring
    · simp only [he, ite_false, zero_add]
      linarith only [w_eq e]
  · rw [weightedCoveringWeight, ite_eq_right hs]
    apply Eq.symm
    apply Finset.sum_eq_zero
    intro F _
    rw [coveringWeight, ite_eq_right (fun h => hs (Finset.subset_union_left.trans h)), mul_zero]

def weightedAffineMixtureWeight (u₀ : ℝ) (u : E → ℝ) (S : A → Finset E) (F : Finset E) : ℝ :=
  weightedBernoulliMass (forcedProfile u₀ u) F * (u₀^F.card)⁻¹ *
    affinePartition u₀ (fun x => S x ∪ F) / weightedAffinePartition u S

theorem weightedAffineMixtureWeight_nonneg [Nonempty A] {u₀ : ℝ} (hu₀ : 0 < u₀) (hu₁ : u₀ < 1)
    {u : E → ℝ} (hlo : ∀ e, u₀ ≤ u e) (hhi : ∀ e, u e ≤ 1) (S : A → Finset E) (F : Finset E) :
    0 ≤ weightedAffineMixtureWeight u₀ u S F := by
  have bernoulli : 0 ≤ weightedBernoulliMass (forcedProfile u₀ u) F := by
    unfold weightedBernoulliMass selected
    apply Finset.prod_nonneg
    intro e _
    have nonneg : 0 ≤ forcedProfile u₀ u e := div_nonneg (sub_nonneg.mpr (hlo e)) (by linarith)
    have one : forcedProfile u₀ u e ≤ 1 := by
      apply (div_le_iff₀ (sub_pos.mpr hu₁)).mpr
      linarith only [hhi e]
    split
    · exact nonneg
    · exact sub_nonneg.mpr one
  unfold weightedAffineMixtureWeight
  exact div_nonneg (mul_nonneg (mul_nonneg bernoulli (by positivity)) (affinePartition_pos _ hu₀ _).le)
    (weightedAffinePartition_pos (fun e => hu₀.trans_le (hlo e)) S).le

theorem weightedAffineJoint_forced_mixture [Nonempty A] {u₀ : ℝ} (hu₀ : 0 < u₀) (hu₁ : u₀ < 1)
    (u : E → ℝ) (S : A → Finset E) (a : A) (ω : Finset E) :
    weightedAffineJoint u S a ω =
      ∑ F : Finset E, weightedAffineMixtureWeight u₀ u S F *
        affineJoint u₀ (fun x => S x ∪ F) a ω := by
  rw [weightedAffineJoint, weightedCoveringWeight_forced_mixture u₀ hu₀ hu₁, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro F _
  unfold weightedAffineMixtureWeight affineJoint
  have part := (affinePartition_pos u₀ hu₀ (fun x => S x ∪ F)).ne'
  rw [div_mul_div_comm]
  rw [mul_right_comm _ (affinePartition u₀ (fun x => S x ∪ F)), mul_div_mul_right _ _ part]

theorem weightedAffineGibbs_forced_mixture [Nonempty A] {u₀ : ℝ} (hu₀ : 0 < u₀) (hu₁ : u₀ < 1)
    (u : E → ℝ) (S : A → Finset E) (a : A) :
    weightedAffineGibbs u S a =
      ∑ F : Finset E, weightedAffineMixtureWeight u₀ u S F *
        affineGibbs u₀ (fun x => S x ∪ F) a := by
  rw [← weightedAffineJoint_firstMarginal]
  simp_rw [weightedAffineJoint_forced_mixture hu₀ hu₁ u S a]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, affineJoint_firstMarginal]

/-- Any linear weighted path inequality uniform over the forced sets passes
to the profile. The constants are the same as for the fixed base activity. -/
theorem weightedAffine_path_bound_of_forced [Nonempty A] {u₀ : ℝ} (hu₀ : 0 < u₀) (hu₁ : u₀ < 1)
    {u : E → ℝ} (hlo : ∀ e, u₀ ≤ u e) (hhi : ∀ e, u e ≤ 1) (S : A → Finset E)
    (cost : A → Finset E → ℝ) (energy : A → ℝ) (K : ℝ)
    (each : ∀ F : Finset E,
      (∑ a, ∑ ω : Finset E, affineJoint u₀ (fun x => S x ∪ F) a ω * cost a ω) ≤
        K * ∑ a, affineGibbs u₀ (fun x => S x ∪ F) a * energy a) :
    (∑ a, ∑ ω : Finset E, weightedAffineJoint u S a ω * cost a ω) ≤
      K * ∑ a, weightedAffineGibbs u S a * energy a := by
  let μ := weightedAffineMixtureWeight u₀ u S
  let lhs (F : Finset E) := ∑ a, ∑ ω : Finset E, affineJoint u₀ (fun x => S x ∪ F) a ω * cost a ω
  let rhs (F : Finset E) := ∑ a, affineGibbs u₀ (fun x => S x ∪ F) a * energy a
  have left : (∑ a, ∑ ω : Finset E, weightedAffineJoint u S a ω * cost a ω) = ∑ F, μ F * lhs F := by
    simp_rw [weightedAffineJoint_forced_mixture hu₀ hu₁ u S, Finset.sum_mul, mul_assoc]
    change (∑ a, ∑ ω : Finset E, ∑ F : Finset E,
      μ F * (affineJoint u₀ (fun x => S x ∪ F) a ω * cost a ω)) = _
    calc
      _ = ∑ a, ∑ F : Finset E, ∑ ω : Finset E,
          μ F * (affineJoint u₀ (fun x => S x ∪ F) a ω * cost a ω) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ F : Finset E, ∑ a, ∑ ω : Finset E,
          μ F * (affineJoint u₀ (fun x => S x ∪ F) a ω * cost a ω) := Finset.sum_comm
      _ = _ := by simp only [← Finset.mul_sum, lhs]
  have right : (∑ a, weightedAffineGibbs u S a * energy a) = ∑ F, μ F * rhs F := by
    simp_rw [weightedAffineGibbs_forced_mixture hu₀ hu₁ u S, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, rhs, μ]
  rw [left, right, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro F _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (each F) (weightedAffineMixtureWeight_nonneg hu₀ hu₁ hlo hhi S F)

def forcedSupport (S : A → Finset E) (F : Finset E) : A → Finset E :=
  fun x => S x ∪ F

omit [Fintype E] [Fintype A] in
private theorem forcedSupport_eq (S : A → Finset E) (F : Finset E) :
    forcedSupport S F = fun x => S x ∪ F := rfl

omit [Fintype E] [Fintype A] in
theorem forcedSupport_subset_iff (S : A → Finset E) (F ω : Finset E) (x : A) :
    forcedSupport S F x ⊆ ω ↔ S x ⊆ ω ∧ F ⊆ ω :=
  Finset.union_subset_iff

theorem weightedAffine_ite_paths_le {I : Type*} [Fintype I] [Nonempty A] {u₀ : ℝ}
    (hu₀ : 0 < u₀) (hu₁ : u₀ < 1) {u : E → ℝ} (hlo : ∀ e, u₀ ≤ u e) (hhi : ∀ e, u e ≤ 1)
    (S : A → Finset E) (G : Finset E → Prop) (cost : A → ℝ) (energy : A → I → ℝ) (K : ℝ)
    (each : ∀ F : Finset E,
      (∑ a, ∑ ω : Finset E, if G ω then affineJoint u₀ (forcedSupport S F) a ω * cost a else 0) ≤
        K * ∑ a, ∑ i, affineGibbs u₀ (forcedSupport S F) a * energy a i) :
    (∑ a, ∑ ω : Finset E, if G ω then weightedAffineJoint u S a ω * cost a else 0) ≤
      K * ∑ a, ∑ i, weightedAffineGibbs u S a * energy a i := by
  have result := weightedAffine_path_bound_of_forced hu₀ hu₁ hlo hhi S
    (fun a ω => if G ω then cost a else 0) (fun a => ∑ i, energy a i) K (by
      intro F
      rw [← forcedSupport_eq S F]
      simpa only [mul_ite, mul_zero, Finset.mul_sum] using each F)
  simpa only [mul_ite, mul_zero, Finset.mul_sum] using result

end
end PaperA.FK

end
end FKWeightedForcedMixture

section PauliSlabProfilePaths

/-! The original slab scan and FK transfer work on profiles bounded by
the same strict-hot reference penalty, including sites of zero penalty. -/

@[expose] public section
namespace PaperA.PauliSlabScan
noncomputable section

open scoped Classical
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.FK.Slab
open PaperA.PauliSlabAuxiliary PaperA.PauliSlabPotential PaperA.PauliSlabReindex
open PaperA.PauliSlabFKLaw PaperA.ScanStep PaperA.SlabNetworkFilms PaperA.PauliQuotient

variable {L k : ℕ} [NeZero L]

set_option maxHeartbeats 800000 in
private theorem affineForcedGoodNetwork_wordPaths_le {Y : Type*}
    [SeminormedAddCommGroup Y] [Fintype (Word L 4)]
    (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) (b : Bits (SlabInternalEdge k j B))
    (r : ℕ) (hr : 0 < r) (hmesh : 6 * r < L) (W : ℝ) (hW : 0 ≤ W)
    (F : Finset (SlabInternalEdge k j B))
    (f : slabFaceQuotient j B hk hsize → Y) :
    let G := physicalSlabGood hL j B hk hsize r hr hmesh
    let S := forcedSupport (affineSlabSupport j B hk hsize b) F
    let move := framedScanMove j B hk hsize
    (∑ a, ∑ ω : Finset (SlabInternalEdge k j B), if G ω then
        affineJoint (Real.exp (-W)) S a ω * ‖f (a + affineSlabSheet j B hk hsize) - f a‖^2 else 0) ≤
      filmPathScale L k r W *
        ∑ y, ∑ i : Word L 4, affineGibbs (Real.exp (-W)) S y * ‖f (y + move (atom i)) - f y‖^2 := by
  let : NeZero (L / r) := ⟨(Nat.div_pos (by omega) hr).ne'⟩
  let m := ScanMesh.atSpacing L r hr hmesh
  let T := slabScanArcs B hk hsize
  let G := physicalSlabGood hL j B hk hsize r hr hmesh
  let S := affineSlabSupport j B hk hsize b
  let move := framedScanMove j B hk hsize
  let films (ω : Finset (SlabInternalEdge k j B)) := m.networkFilms T (framedEdgeWords hL j B ω)
  let root := atom (ScanMesh.transverseRoot T)
  let tie := (Fintype.equivFin (Word L 4)).toEmbedding.trans ⟨Fin.val, Fin.val_injective⟩
  have hfilm (ω : Finset (SlabInternalEdge k j B)) (c : CoarseVertex (L / r)) :
      films ω c ∈ localChains (m.patch T c) 2 := m.networkFilms_mem T _ c
  exact filmScan_weightedPaths_le r k hr hmesh T (slabScanArcs_width B hk hsize)
    (framedEdgeCode hL j B) tie films hfilm (Real.exp (-W)) (Real.exp_pos _)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hW)) (forcedSupport S F) G root
    (fun ω hg => (m.networkFilms_boundary_and_sum T (framedEdgeWords hL j B ω) hg).2)
    move.toAddMonoidHom (fun s hg hs => by
      obtain ⟨hSrc, hForce⟩ := (forcedSupport_subset_iff S F s.old s.start).mp hs
      have work := (framedAffineFilmStep_support_subset hL j B hk hsize b r hr hmesh tie films s
        (hfilm s.old) (m.networkFilms_boundary_and_sum T (framedEdgeWords hL j B s.old) hg).1 hSrc).1
      exact (forcedSupport_subset_iff S F _ _).mpr ⟨work, hForce.trans Finset.subset_union_left⟩) f

set_option maxHeartbeats 800000 in
theorem affineProfileGoodNetwork_wordPaths_le {Y : Type*} [SeminormedAddCommGroup Y] [Fintype (Word L 4)]
    (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) (b : Bits (SlabInternalEdge k j B))
    (r : ℕ) (hr : 0 < r) (hmesh : 6 * r < L) {W : ℝ} (hW : 0 < W)
    (u : SlabInternalEdge k j B → ℝ) (lower : ∀ e, Real.exp (-W) ≤ u e) (upper : ∀ e, u e ≤ 1)
    (f : slabFaceQuotient j B hk hsize → Y) :
    let G := physicalSlabGood hL j B hk hsize r hr hmesh
    let S := affineSlabSupport j B hk hsize b
    let move := framedScanMove j B hk hsize
    (∑ a, ∑ ω : Finset (SlabInternalEdge k j B), if G ω then
        weightedAffineJoint u S a ω * ‖f (a + affineSlabSheet j B hk hsize) - f a‖^2 else 0) ≤
      filmPathScale L k r W *
        ∑ y, ∑ i : Word L 4, weightedAffineGibbs u S y * ‖f (y + move (atom i)) - f y‖^2 := by
  intro G S move
  have hExp : Real.exp (-W) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hW)
  let A := slabFaceQuotient j B hk hsize
  let E := SlabInternalEdge k j B
  have forced (F : Finset E) := affineForcedGoodNetwork_wordPaths_le hL j B hk hsize b r hr hmesh W hW.le F f
  exact @weightedAffine_ite_paths_le E A (inferInstanceAs (Fintype (SlabInternalEdge k j B)))
    (inferInstanceAs (Fintype (slabFaceQuotient j B hk hsize))) (Word L 4) inferInstance
    ⟨(0 : slabFaceQuotient j B hk hsize)⟩ (Real.exp (-W))
    (Real.exp_pos (-W)) hExp u lower upper S G
    (fun a => ‖f (a + affineSlabSheet j B hk hsize) - f a‖^2)
    (fun a i => ‖f (a + move (atom (i : Word L 4))) - f a‖^2)
    (filmPathScale L k r W) forced

/-- The probability of failure averaged over each affine Gibbs orbit
is bounded by the constant-penalty FK failure probability. -/
theorem affineProfileSlab_failure_le (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) (b : Bits (SlabInternalEdge k j B))
    (r : ℕ) (hr : 0 < r) (hmesh : 6 * r < L)
    (w : SlabInternalEdge k j B → ℝ) (hw : ∀ e, 0 ≤ w e) {W : ℝ} (cap : ∀ e, w e ≤ W) :
    let G := physicalSlabGraphGood hL j B hk hsize r hr hmesh
    let S := affineSlabSupport j B hk hsize b
    (∑ a, ∑ ω, if ¬ G ω then weightedAffineJoint (fun e => Real.exp (-w e)) S a ω else 0) ≤
      4 * graphEvent (slabGraph j B) (parameter (fun _ => W)) (fun ω => ¬ G ω) := by
  intro G S
  let D := graphBoundary j B hk hsize
  let H := graphHomology hL j B hk hsize
  have transfer := weightedAffineEdgeMarginal_decreasing_le (slabGraph j B) H D
    (graphBoundary_range_le_cycles hL j B hk hsize) (graphHomology_eq_zero_iff hL j B hk hsize)
    (graphHomology_rank_le_two hL j B hk hsize) b w hw cap (fun ω => ¬ G ω)
    (fun a c inc bad good => bad (physicalSlabGraphGood_mono hL j B hk hsize r hr hmesh inc good))
  refine le_trans ?_ transfer
  rw [Finset.sum_comm]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : G ω <;> simp [h, weightedAffineEdgeMarginal, S, D]

end
end PaperA.PauliSlabScan

end
end PauliSlabProfilePaths
-/
-- P1 END PaperA.PauliSlabProfilePaths

-- P1 SOURCE PaperA.SlabPotentialRate block
/-
module

public import PaperA.PauliSlabIntegratedPotential

/-! Bound the coefficient of the physical potential at the logarithmic
mesh scale, with the constants in Appendix U. -/

@[expose] public section
namespace PaperA.PauliSlabScan

noncomputable section

/-- The constant in the polynomial lower bound for the potential coefficient. -/
def filmGammaConstant (k : ℕ) (w : ℝ) : ℝ :=
  16800 * (k : ℝ) ^ 4 * (1 + Real.exp (4 * w)) * Real.exp (32 * w * (k : ℝ) ^ 2)

def filmGammaExponent (k : ℕ) (w c : ℝ) : ℝ :=
  96 * w * (k : ℝ) ^ 2 / c

private theorem floor_half_le (L a : ℕ) (ha : 0 < a) (hLa : a ≤ L) :
    (L : ℝ) ≤ 2 * a * ((L / a : ℕ) : ℝ) := by
  have hq : 1 ≤ L / a := Nat.div_pos hLa ha
  have hm := Nat.mod_lt L ha
  have hd := Nat.mod_add_div L a
  have hnat : L ≤ 2 * a * (L / a) := by
    have hs := Nat.mul_le_mul_left a hq
    have hb : a ≤ a * (L / a) := by simpa only [mul_one] using hs
    rw [Nat.mul_assoc]
    omega
  exact_mod_cast hnat

private theorem filmKappa_rate_formula (L k r : ℕ) (w : ℝ) :
    filmKappa L k r w =
      2 / (150 * ((L / r : ℕ) : ℝ) ^ 2 * (k : ℝ) ^ 2 * (3 * (r : ℝ) + 1) ^ 2 *
        Real.exp (w * (8 * (k : ℝ) ^ 2 * (3 * (r : ℝ) + 1))) * (1 + Real.exp (4 * w))) := by
  have hinv (m : ℕ) : (Real.exp (-w) ^ m)⁻¹ = Real.exp (w * m) := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]
    congr 1
    ring
  unfold filmKappa filmPathScale
  rw [hinv, hinv]
  push_cast
  congr 1
  ring_nf

/-- The two inequalities in the polynomial bound for Γ, at every
allowed size and mesh with the prescribed logarithmic upper bound. -/
theorem filmGamma_polynomial (L k r : ℕ) (hsize : 2 * k ≤ L) (hmesh : 6 * r < L)
    (hk : 2 ≤ k) (hr : 20 ≤ r) (w c γ : ℝ) (hw : 0 ≤ w) (hγ : 0 ≤ γ)
    (hrlog : (r : ℝ) ≤ (4 / c) * Real.log (L : ℝ) + 1) :
    γ / (filmGammaConstant k w * (L : ℝ) ^ filmGammaExponent k w c) ≤ filmGamma L k r w γ ∧
      filmGamma L k r w γ ≤ γ / 3 := by
  let q := ((L / k : ℕ) : ℝ)
  let n := ((L / r : ℕ) : ℝ)
  let a := (k : ℝ)
  let b := (r : ℝ)
  let l := (L : ℝ)
  let W := 3 * b + 1
  let M := 8 * a ^ 2 * W
  let U := 1 + Real.exp (4 * w)
  let A := 150 * n ^ 2 * a ^ 2 * W ^ 2 * Real.exp (w * M) * U
  have hq : 0 < q := by dsimp [q]; exact_mod_cast Nat.div_pos (by omega : k ≤ L) (by omega : 0 < k)
  have hn : 0 < n := by dsimp [n]; exact_mod_cast Nat.div_pos (by omega : r ≤ L) (by omega : 0 < r)
  have ha : 1 ≤ a := by dsimp [a]; exact_mod_cast (by omega : 1 ≤ k)
  have hb : 20 ≤ b := by dsimp [b]; exact_mod_cast hr
  have hl : 0 < l := by dsimp [l]; exact_mod_cast (by omega : 0 < L)
  have hW : 0 ≤ W := by dsimp [W]; linarith
  have hA : 0 < A := by
    dsimp [A, U]
    have ha' : 0 < a := by linarith
    have hW' : 0 < W := by dsimp [W]; linarith
    positivity
  have hΓ : filmGamma L k r w γ = γ * q ^ 2 / (3 * A) := by
    unfold filmGamma
    rw [filmKappa_rate_formula]
    change γ * (2 / A) * q ^ 2 / 6 = _
    field_simp
    ring
  have hnL : n * b ≤ l := by dsimp [n, b, l]; exact_mod_cast Nat.div_mul_le_self L r
  have hLq : l ≤ 2 * a * q := floor_half_le L k (by omega) (by omega)
  have hLn : l ≤ 2 * b * n := floor_half_le L r (by omega) (by omega)
  have hqL : q ≤ l := by dsimp [q, l]; exact_mod_cast Nat.div_le_self L k
  have hpoly : Real.exp (w * M) ≤ Real.exp (32 * w * a ^ 2) * l ^ filmGammaExponent k w c := by
    have hle : w * M ≤ 32 * w * a ^ 2 + Real.log l * filmGammaExponent k w c := by
      calc
        _ = 24 * w * a ^ 2 * b + 8 * w * a ^ 2 := by dsimp [M, W]; ring
        _ ≤ 24 * w * a ^ 2 * (4 / c * Real.log l + 1) + 8 * w * a ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hrlog (show 0 ≤ 24 * w * a ^ 2 by positivity)) le_rfl
        _ = _ := by unfold filmGammaExponent; change _ = 32 * w * a ^ 2 + Real.log l * (96 * w * a ^ 2 / c)
                    ring
    rw [Real.rpow_def_of_pos hl, ← Real.exp_add]
    exact Real.exp_le_exp.mpr hle
  have hscale : n * W ≤ (61 / 20) * (2 * a * q) := by
    calc
      _ ≤ n * ((61 / 20 : ℝ) * b) := mul_le_mul_of_nonneg_left (by dsimp [W]; linarith) hn.le
      _ = (61 / 20 : ℝ) * (n * b) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hnL.trans hLq) (by norm_num)
  have hscale₂ : n ^ 2 * W ^ 2 ≤ (61 / 20 : ℝ) ^ 2 * (2 * a * q) ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (mul_nonneg hn.le hW) hscale 2
  have hbase : 450 * n ^ 2 * a ^ 2 * W ^ 2 ≤ 16800 * a ^ 4 * q ^ 2 := by
    calc
      _ = (450 * a ^ 2) * (n ^ 2 * W ^ 2) := by ring
      _ ≤ (450 * a ^ 2) * ((61 / 20 : ℝ) ^ 2 * (2 * a * q) ^ 2) :=
        mul_le_mul_of_nonneg_left hscale₂ (by positivity)
      _ ≤ _ := by nlinarith only [show 0 ≤ a ^ 4 * q ^ 2 by positivity]
  have hD : 0 < filmGammaConstant k w * l ^ filmGammaExponent k w c := by
    have ha' : 0 < a := by linarith
    change 0 < 16800 * a ^ 4 * U * Real.exp (32 * w * a ^ 2) * l ^ filmGammaExponent k w c
    have hU : 0 < U := by dsimp [U]; positivity
    positivity
  have hlow : 3 * A ≤ (filmGammaConstant k w * l ^ filmGammaExponent k w c) * q ^ 2 := by
    calc
      _ = (450 * n ^ 2 * a ^ 2 * W ^ 2) * Real.exp (w * M) * U := by dsimp [A]; ring
      _ ≤ (16800 * a ^ 4 * q ^ 2) * (Real.exp (32 * w * a ^ 2) * l ^ filmGammaExponent k w c) * U :=
        mul_le_mul_of_nonneg_right (mul_le_mul hbase hpoly (Real.exp_pos _).le (by positivity))
          (by dsimp [U]; positivity)
      _ = _ := by unfold filmGammaConstant; change _ = (16800 * a ^ 4 * U * Real.exp (32 * w * a ^ 2) *
                     l ^ filmGammaExponent k w c) * q ^ 2
                  ring
  have hu₁ : 1 ≤ U := le_add_of_nonneg_right (Real.exp_pos _).le
  have he₁ : 1 ≤ Real.exp (w * M) := Real.one_le_exp_iff.mpr (by dsimp [M]; positivity)
  have ha₁ : 1 ≤ a ^ 2 := one_le_pow₀ ha
  have hqn : q ≤ 2 * n * W := by
    calc
      _ ≤ 2 * b * n := hqL.trans hLn
      _ = 2 * n * b := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by dsimp [W]; linarith) (by positivity)
  have hqA : q ^ 2 ≤ A := by
    calc
      _ ≤ (2 * n * W) ^ 2 := pow_le_pow_left₀ hq.le hqn 2
      _ ≤ 150 * n ^ 2 * W ^ 2 := by nlinarith only [show 0 ≤ n ^ 2 * W ^ 2 by positivity]
      _ = (150 * n ^ 2 * W ^ 2) * 1 := (mul_one _).symm
      _ ≤ (150 * n ^ 2 * W ^ 2) * (a ^ 2 * Real.exp (w * M) * U) :=
        mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha₁ he₁) hu₁)
          (by positivity)
      _ = A := by dsimp [A]; ring
  rw [hΓ]
  constructor
  · apply (div_le_div_iff₀ hD (by positivity : 0 < 3 * A)).mpr
    calc
      γ * (3 * A) ≤ γ * ((filmGammaConstant k w * l ^ filmGammaExponent k w c) * q ^ 2) :=
        mul_le_mul_of_nonneg_left hlow hγ
      _ = _ := by ring
  · apply (div_le_div_iff₀ (by positivity : 0 < 3 * A) (by norm_num : (0 : ℝ) < 3)).mpr
    calc
      _ = (γ * 3) * q ^ 2 := by ring
      _ ≤ (γ * 3) * A := mul_le_mul_of_nonneg_left hqA (by positivity)
      _ = _ := by ring

/-- Specialize to the ceiling mesh used in the hot killed-form theorem. -/
theorem filmGamma_logarithmicMesh (L k : ℕ) (hsize : 2 * k ≤ L) (hk : 2 ≤ k)
    (w c γ : ℝ) (hw : 0 ≤ w) (hc : 0 < c) (hγ : 0 ≤ γ)
    (hmesh : 6 * ⌈(4 / c) * Real.log (L : ℝ)⌉₊ < L)
    (hr : 20 ≤ ⌈(4 / c) * Real.log (L : ℝ)⌉₊) :
    γ / (filmGammaConstant k w * (L : ℝ) ^ filmGammaExponent k w c) ≤
      filmGamma L k ⌈(4 / c) * Real.log (L : ℝ)⌉₊ w γ ∧
      filmGamma L k ⌈(4 / c) * Real.log (L : ℝ)⌉₊ w γ ≤ γ / 3 := by
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hlog : 0 ≤ (4 / c) * Real.log (L : ℝ) :=
    mul_nonneg (by positivity) (Real.log_nonneg hL)
  exact filmGamma_polynomial L k _ hsize hmesh hk hr w c γ hw hγ (Nat.ceil_lt_add_one hlog).le

end
end PaperA.PauliSlabScan
-/
-- P1 END PaperA.SlabPotentialRate

-- P1 SOURCE PaperA.SlabRectangleMarks block
/-
module

public import PaperA.RectangleJunctionCrossing
public import PaperA.SlabMacroTubePaths

/-! Lift the support of a verified crossing to a union of intersecting
physical marks. Each union uses the same slab edges as its constituent
marks. -/

@[expose] public section
namespace PaperA.FiniteBadEvents

noncomputable section
open scoped Classical

namespace SiteWalkTo

variable {S : Type*} {rel : S → S → Prop} {u v : S} {k : ℕ} {A : Finset S}

theorem rel_mono {rel' : S → S → Prop} (p : SiteWalkTo rel u v k A) (h : ∀ a b, rel a b → rel' a b) :
    SiteWalkTo rel' u v k A := by
  induction p with
  | nil a => exact .nil a
  | cons hstep _ ih => exact .cons (h _ _ hstep) ih

/-- Each visited index is connected to the initial index inside the
visited support. -/
theorem reaches_visited (p : SiteWalkTo rel u v k A) :
    ∀ z ∈ A, Relation.ReflTransGen (fun a b => a ∈ A ∧ b ∈ A ∧ rel a b) u z := by
  induction p with
  | nil a =>
    intro z hz
    obtain rfl : z = a := Finset.mem_singleton.mp hz
    exact .refl
  | @cons a b c n B hab p ih =>
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact .refl
    · have hp : Relation.ReflTransGen (fun u v => u ∈ insert a B ∧ v ∈ insert a B ∧ rel u v) b z :=
        Relation.ReflTransGen.mono (fun _ _ h =>
          ⟨Finset.mem_insert_of_mem h.1, Finset.mem_insert_of_mem h.2.1, h.2.2⟩) _ _ (ih z hz)
      exact hp.head ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem p.start_mem, hab⟩

end SiteWalkTo

/-- A concrete left-to-right walk extracted from the rectangle event. -/
structure LeftRightWalk {W H : ℕ} (good : RectangleSite W H → Prop) where
  start : RectangleSite W H
  finish : RectangleSite W H
  length : ℕ
  sites : Finset (RectangleSite W H)
  from_left : start.1.val = 0
  to_right : finish.1.val + 1 = W
  walk : SiteWalkTo rectangleNearest start finish length sites
  all_good : ∀ v ∈ sites, good v

theorem LeftRightWalk.of_crossing {W H : ℕ} {good : RectangleSite W H → Prop}
    (h : hasGoodLeftRight good) : Nonempty (LeftRightWalk good) := by
  obtain ⟨q, hq, p, hp, hg, path⟩ := h
  obtain ⟨n, A, ha⟩ := exists_siteWalkTo_of_reach path
  exact ⟨⟨p, q, n, A, hp, hq, ha.rel_mono (fun _ _ h => h.1),
    ha.allBad_of_links (fun u (_ : Unit) => good u) () hg (fun _ _ h => h.2)⟩⟩

end
end PaperA.FiniteBadEvents

@[expose] public section
namespace PaperA.NativeCellGap

noncomputable section
open scoped Classical
open PaperA.FK.Slab PaperA.Ising PaperA.FiniteBadEvents
open PaperA.PauliSlabPotential PaperA.PauliSlabAuxiliary PaperA.ThermalDynamics

variable {L k : ℕ} [NeZero L]
variable {j : SlabDirection} {B : SlabBlock L k}

/-- Keep the edges in the component of the chosen root. This lets a radius
bound on reached vertices control the support of every retained edge. -/
def rootedComponentMark (m : RootedSlabMark j B) : RootedSlabMark j B :=
  ⟨m.root, m.edges.filter fun e => markContains m ((slabGraph j B).src e)⟩

theorem rootedComponentMark_edges_subset (m : RootedSlabMark j B) :
    (rootedComponentMark m).edges ⊆ m.edges := Finset.filter_subset _ _

theorem rootedComponentMark_endpoints (m : RootedSlabMark j B) {e : SlabInternalEdge k j B}
    (he : e ∈ (rootedComponentMark m).edges) :
    markContains m ((slabGraph j B).src e) ∧ markContains m ((slabGraph j B).dst e) := by
  obtain ⟨h, hs⟩ := Finset.mem_filter.mp he
  exact ⟨hs, hs.tail ⟨e, h, Or.inl ⟨rfl, rfl⟩⟩⟩

theorem rootedComponentMark_contains (m : RootedSlabMark j B) (v : SlabVertex j B)
    (h : markContains m v) : markContains (rootedComponentMark m) v := by
  unfold markContains at h ⊢
  induction h with
  | refl => exact .refl
  | @tail a b hprev hs ih =>
    obtain ⟨e, he, ends⟩ := hs
    have hz : markContains m ((slabGraph j B).src e) := by
      rcases ends with ⟨h₁, _⟩ | ⟨h₁, h₂⟩
      · exact h₁.symm ▸ hprev
      · exact h₁.symm ▸ hprev.tail ⟨e, he, Or.inr ⟨h₁, h₂⟩⟩
    exact ih.tail ⟨e, Finset.mem_filter.mpr ⟨he, hz⟩, ends⟩

/-- The union along one walk keeps the root of its initial mark. -/
def walkMark {I : Type*} (M : I → RootedSlabMark j B) (S : Finset I) (start : I) : RootedSlabMark j B :=
  ⟨(M start).root, S.biUnion fun i => (M i).edges⟩

theorem walkMark_contains_mark {I : Type*} {rel : I → I → Prop} (M : I → RootedSlabMark j B)
    {A : Finset I} {p q : I} {n : ℕ} (path : SiteWalkTo rel p q n A)
    (h : ∀ a ∈ A, ∀ b ∈ A, rel a b → ∃ z, markContains (M a) z ∧ markContains (M b) z)
    (a : I) (ha : a ∈ A) (v : SlabVertex j B) (hv : markContains (M a) v) :
    markContains (walkMark M A p) v := by
  have hp : Relation.ReflTransGen (fun x y => x ∈ A ∧ y ∈ A ∧
      ∃ z, markContains (M x) z ∧ markContains (M y) z) p a :=
    Relation.ReflTransGen.mono (fun x y hxy =>
      ⟨hxy.1, hxy.2.1, h x hxy.1 y hxy.2.1 hxy.2.2⟩) _ _ (path.reaches_visited a ha)
  have he := reach_of_intersecting_marks M A hp
  have hsub : (M a).edges ⊆ (walkMark M A p).edges :=
    fun e he => Finset.mem_biUnion.mpr ⟨a, ha, he⟩
  exact he.trans (reach_mono _ hsub hv)

/-- Glue two crossing marks using their shared microscopic vertex. -/
def joinSlabMarks (a b : RootedSlabMark j B) : RootedSlabMark j B := ⟨a.root, a.edges ∪ b.edges⟩

theorem joinSlabMarks_contains_left (a b : RootedSlabMark j B) (v : SlabVertex j B) (h : markContains a v) :
    markContains (joinSlabMarks a b) v :=
  reach_mono _ Finset.subset_union_left h

theorem joinSlabMarks_contains_right (a b : RootedSlabMark j B) (z v : SlabVertex j B)
    (ha : markContains a z) (hb : markContains b z) (hv : markContains b v) :
    markContains (joinSlabMarks a b) v :=
  (reach_mono _ Finset.subset_union_left ha).trans
    (reach_mono _ Finset.subset_union_right (mark_connected b hb hv))

end
end PaperA.NativeCellGap
-/
-- P1 END PaperA.SlabRectangleMarks

-- P1 SOURCE PaperA.SlabSeamConnectorGeometry block
/-
module

public import PaperA.SlabSeamPortGeometry
public import PaperA.SlabCoordinateCheckPaths

/-! The length, placement, and support separation of the physical path between
a pair of aligned marks in the balanced-cell construction. -/

@[expose] public section
namespace PaperA.NativeCellGap

noncomputable section
open scoped BigOperators Classical Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK.Torus

variable {L ell : ℕ} [NeZero L]

/-- Rotate the two tangent coordinates to put the crossing axis first. -/
def connectorFrame (frame : Equiv.Perm Axis) (dir : Bool) : Equiv.Perm Axis :=
  if dir then (Equiv.swap (0 : Axis) 1).trans frame else frame

theorem connectorFrame_transverse (frame : Equiv.Perm Axis) (dir : Bool) (t : Fin 2) :
    connectorFrame frame dir (Fin.natAdd 2 t) = frame (Fin.natAdd 2 t) := by
  cases dir
  · rfl
  · have h₀ : Fin.natAdd 2 t ≠ (0 : Axis) := by fin_cases t <;> decide
    have h₁ : Fin.natAdd 2 t ≠ (1 : Axis) := by fin_cases t <;> decide
    change frame ((Equiv.swap (0 : Axis) 1) (Fin.natAdd 2 t)) = frame (Fin.natAdd 2 t)
    rw [Equiv.swap_apply_of_ne_of_ne h₀ h₁]

theorem mem_seamCorridor_iff (frame : Equiv.Perm Axis) (dir : Bool) (W : ℕ)
    (i j : Fin (L / ell)) (v : Vertex L) :
    v ∈ seamCorridor frame W (dir, i, j) ↔
      v (connectorFrame frame dir 0) ∈ seamBand W i ∧
        v (connectorFrame frame dir 1) ∈ trimmedCellInterior W j := by
  cases dir <;> simp [seamCorridor, connectorFrame]

/-- The measured width of a cell's tangent coordinate interval. -/
def balancedCellWidth (L ell : ℕ) (i : Fin (L / ell)) : ℕ :=
  balancedCut L ell (i.val + 1) - balancedCut L ell i.val

omit [NeZero L] in
theorem balancedCellWidth_bounds (i : Fin (L / ell)) :
    ell ≤ balancedCellWidth L ell i ∧ balancedCellWidth L ell i ≤ ell + 1 := by
  unfold balancedCellWidth
  rw [balancedCut_succ]
  split <;> omega

/-- Two chosen vertices of the facing marks, with the original mark-radius
bounds in tangent coordinates and a common transverse centre. Coordinates
are relative to the frame with the crossing axis first. -/
structure FacingPortMarks (cut width row s R h : ℕ) where
  left : LiftedVertex
  right : LiftedVertex
  transverseCenter : Fin 2 → ℕ
  leftCross : nearPort R (finePortCenter (cut - width) s h (finePortRowCount width s h - 1)) (left 0)
  rightCross : nearPort R (finePortCenter cut s h 0) (right 0)
  leftRow : nearPort R row (left 1)
  rightRow : nearPort R row (right 1)
  leftTransverse : ∀ t : Fin 2, nearPort R (transverseCenter t) (left (Fin.natAdd 2 t))
  rightTransverse : ∀ t : Fin 2, nearPort R (transverseCenter t) (right (Fin.natAdd 2 t))

theorem nearPort_of_between {R c x y z : ℕ} (hx : nearPort R c x) (hy : nearPort R c y)
    (hz : min x y ≤ z ∧ z ≤ max x y) : nearPort R c z := by
  exact ⟨hz.2.trans (max_le hx.1 hy.1),
    (le_min hx.2 hy.2).trans (by have h := hz.1; omega)⟩

private theorem nearPort_distance_le {R c x y : ℕ} (hx : nearPort R c x) (hy : nearPort R c y) :
    max x y - min x y ≤ 2 * R := by
  obtain ⟨h₁, h₂⟩ := hx
  obtain ⟨h₃, h₄⟩ := hy
  rcases le_total x y with h | h
  · rw [max_eq_right h, min_eq_left h]; omega
  · rw [max_eq_left h, min_eq_right h]; omega

/-- Bound the sum of the four coordinate displacements of the two marks. -/
theorem facingPortMarks_displacement_le {cut width row s R h : ℕ}
    (m : FacingPortMarks cut width row s R h)
    (hw : 2 * s + 3 ≤ width) (hwc : width ≤ cut) (hh : 0 < h) (hR : R ≤ s) :
    (∑ a : Axis, (max (m.left a) (m.right a) - min (m.left a) (m.right a))) ≤
      2 * s + 2 * h + 4 + 8 * R := by
  obtain ⟨hl, hr, _, _, hcross⟩ := facingFinePort_mark_bounds cut width s R h hw hwc hh hR m.leftCross m.rightCross
  have hd0 : max (m.left 0) (m.right 0) - min (m.left 0) (m.right 0) ≤ 2 * s + 2 * h + 4 + 2 * R := by
    simpa only [max_eq_right (hl.le.trans hr), min_eq_left (hl.le.trans hr)] using hcross
  have hd1 := nearPort_distance_le m.leftRow m.rightRow
  have hd2 : max (m.left 2) (m.right 2) - min (m.left 2) (m.right 2) ≤ 2 * R :=
    nearPort_distance_le (m.leftTransverse 0) (m.rightTransverse 0)
  have hd3 : max (m.left 3) (m.right 3) - min (m.left 3) (m.right 3) ≤ 2 * R :=
    nearPort_distance_le (m.leftTransverse 1) (m.rightTransverse 1)
  rw [Fin.sum_univ_four]
  omega

/-- The coordinate path fits the paper's `32 * (s + 1)` edge budget. -/
theorem facingPortMarks_length_le {cut width row s R h : ℕ}
    (m : FacingPortMarks cut width row s R h)
    (hw : 2 * s + 3 ≤ width) (hwc : width ≤ cut) (hh : 0 < h) (hR : R ≤ s) (hRh : 32 * h ≤ R) :
    (∑ a : Axis, (max (m.left a) (m.right a) - min (m.left a) (m.right a))) ≤ 32 * (s + 1) :=
  (facingPortMarks_displacement_le m hw hwc hh hR).trans (by omega)

/-- Every lifted vertex of the path box remains in its row neighbourhood,
and its projection lies in the prescribed seam corridor. -/
theorem facingPortMarks_box_in_corridor (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L)
    (frame : Equiv.Perm Axis) (dir : Bool) (i j : Fin (L / ell)) (s R h : ℕ)
    (hw : 2 * s + 3 ≤ ell) (hh : 0 < h) (hR : R ≤ s)
    (r : Fin (finePortRowCount (balancedCellWidth L ell j) s h))
    (hleft : finePortTrim s R h ≤ r.val)
    (hright : r.val + finePortTrim s R h < finePortRowCount (balancedCellWidth L ell j) s h)
    (m : FacingPortMarks (balancedCut L ell (i.val + 1)) (balancedCellWidth L ell i)
      (finePortCenter (balancedCut L ell j.val) s h r.val) s R h)
    {z : LiftedVertex} (hz : ∀ a, min (m.left a) (m.right a) ≤ z a ∧ z a ≤ max (m.left a) (m.right a)) :
    projectLiftedVertex (connectorFrame frame dir) z ∈ seamCorridor frame (connectorBandWidth s R h) (dir, i, j) ∧
      nearPort R (finePortCenter (balancedCut L ell j.val) s h r.val) (z 1) ∧ z 1 < L := by
  let c := balancedCut L ell (i.val + 1)
  let w := balancedCellWidth L ell i
  let W := connectorBandWidth s R h
  have hwc : w ≤ c := Nat.sub_le _ _
  obtain ⟨hxl, hxr, hlow, hhigh, _⟩ := facingFinePort_mark_bounds c w s R h
    (hw.trans (balancedCellWidth_bounds i).1) hwc hh hR m.leftCross m.rightCross
  have hrow := nearPort_of_between m.leftRow m.rightRow (hz 1)
  obtain ⟨ha, hb⟩ := trimmedFinePort_mark_bounds (balancedCut L ell j.val) (balancedCellWidth L ell j) s R h
    (hw.trans (balancedCellWidth_bounds j).1) hh hR r hleft hright hrow
  have he : balancedCut L ell j.val + balancedCellWidth L ell j = balancedCut L ell (j.val + 1) := by
    unfold balancedCellWidth
    have hj := (balancedCut_cell_bounds hℓ hsize j).1
    omega
  rw [he] at hb
  have hzL : z 1 < L := (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hb).trans_le
    (balancedCut_cell_bounds hℓ hsize j).2
  refine ⟨(mem_seamCorridor_iff frame dir W i j _).mpr ⟨?_, ?_⟩, hrow, hzL⟩
  · rw [projectLiftedVertex_frame]
    have hz0 := hz 0
    rw [min_eq_left (hxl.le.trans hxr), max_eq_right (hxl.le.trans hxr)] at hz0
    exact ⟨z 0, hlow.trans hz0.1, hz0.2.trans hhigh, rfl⟩
  · rw [projectLiftedVertex_frame]
    change _ < ((z 1 : ℕ) : Fin L).val ∧ ((z 1 : ℕ) : Fin L).val + _ < _
    rw [Fin.val_natCast, Nat.mod_eq_of_lt hzL]
    dsimp [W, connectorBandWidth]
    exact ⟨by omega, by omega⟩

/-- A common physical source vertex would give equal lifted row coordinates,
which contradicts separation by more than twice the mark radius. -/
theorem no_common_lifted_port_source (frame : Equiv.Perm Axis) {R a b : ℕ} {x y : LiftedVertex}
    (hx : nearPort R a (x 1)) (hy : nearPort R b (y 1)) (hxL : x 1 < L) (hyL : y 1 < L)
    (hsep : a + (2 * R + 2) ≤ b ∨ b + (2 * R + 2) ≤ a)
    (he : projectLiftedVertex (L := L) frame x = projectLiftedVertex frame y) : False := by
  have hz := congrArg (fun v => (v (frame 1)).val) he
  rw [projectLiftedVertex_frame, projectLiftedVertex_frame, Fin.val_natCast, Fin.val_natCast,
    Nat.mod_eq_of_lt hxL, Nat.mod_eq_of_lt hyL] at hz
  obtain ⟨h₁, h₂⟩ := hx
  obtain ⟨h₃, h₄⟩ := hy
  rcases hsep with h | h <;> omega

end
end PaperA.NativeCellGap
-/
-- P1 END PaperA.SlabSeamConnectorGeometry

-- P1 SOURCE PaperA.SlabSeamConnectorProbability block
/-
module

public import PaperA.SlabSeamConnectorFamily
public import PaperA.SlabCellReference
public import PaperA.BernoulliConnectorPaths
public import PaperA.SlabMacroBadEvents

/-! The full seam cost on the single reserved Bernoulli field. An interface
succeeds when one of its predetermined physical paths is fully open. -/

@[expose] public section
namespace PaperA.NativeCellGap

noncomputable section
open scoped BigOperators Classical
open PaperA.FK PaperA.FK.Slab PaperA.FiniteBadEvents PaperA.Ising
open PaperA.PauliSlabPotential PaperA.PauliSlabAuxiliary PaperA.PauliSlabGibbs
open PaperA.ThermalFrame PaperA.ThermalDynamics

variable {L ell k s R h : ℕ} [NeZero L]
variable {j : SlabDirection} {B : SlabBlock L k} {key : SeamKey L ell}

abbrev HasOpenSeamConnector (f : SeamConnectorFamily j B s R h key) (ω : Finset (SlabInternalEdge k j B)) : Prop :=
  ∃ u : ↥f.rows, f.path u ⊆ ω

/-- Failure probability with the paper's exact port and length constants. -/
def seamBridgeFailure (ell s R h : ℕ) (ζ : ℝ) : ℝ :=
  Real.exp (-((finePortRowCount ell s h / (4 * portSeparationBudget R h) : ℕ) : ℝ) * ζ ^ (32 * (s + 1)))

/-- The probability that the reserved field opens a selected connection. -/
def seamConnectorSuccessProb (f : SeamConnectorFamily j B s R h key) (ζ : ℝ) : ℝ :=
  1 - ∏ u : ↥f.rows, (1 - ζ ^ (f.path u).card)

theorem seamConnector_failure_eq (f : SeamConnectorFamily j B s R h key) (ζ : ℝ) :
    eventMass (bernoulliMass ζ) (fun ω => ¬ HasOpenSeamConnector f ω) = 1 - seamConnectorSuccessProb f ζ := by
  simpa only [HasOpenSeamConnector, not_exists, seamConnectorSuccessProb, sub_sub_cancel] using
    bernoulli_all_connectors_fail f.path f.disjoint ζ

theorem seamConnector_failure_le (f : SeamConnectorFamily j B s R h key) (ζ : ℝ)
    (hζ₀ : 0 ≤ ζ) (hζ₁ : ζ ≤ 1) :
    eventMass (bernoulliMass ζ) (fun ω => ¬ HasOpenSeamConnector f ω) ≤ seamBridgeFailure ell s R h ζ := by
  have he := bernoulli_connector_failure_le_exp f.path f.disjoint ζ hζ₀ hζ₁ _ f.budget
  simp only [← not_exists] at he
  refine he.trans (Real.exp_le_exp.mpr ?_)
  have hc : ((finePortRowCount ell s h / (4 * portSeparationBudget R h) : ℕ) : ℝ) ≤
      (Fintype.card ↥f.rows : ℝ) := by exact_mod_cast (by simpa using f.count)
  exact mul_le_mul_of_nonneg_right (neg_le_neg hc) (pow_nonneg hζ₀ _)

/-- Within the union of the first-stage and reserved fields, an open
connector joins the two selected first-stage components in the physical graph. -/
theorem seamConnector_firstStage_reach (f : SeamConnectorFamily j B s R h key)
    (A ω : Finset (SlabInternalEdge k j B)) (x y : SlabVertex j B)
    (hx : ∀ u, Reach (slabGraph j B) A x (f.leftEnd u))
    (hy : ∀ u, Reach (slabGraph j B) A (f.rightEnd u) y)
    (hopen : HasOpenSeamConnector f ω) : Reach (slabGraph j B) (A ∪ ω) x y := by
  obtain ⟨u, hu⟩ := hopen
  exact (reach_mono _ Finset.subset_union_left (hx u)).trans
    ((reach_mono _ (hu.trans Finset.subset_union_right) (f.reach u)).trans
      (reach_mono _ Finset.subset_union_left (hy u)))

/-- The bridge failure bound on the same full-check Bernoulli field used
by the reference experiment, with the entire first stage held fixed. -/
theorem seamConnector_firstStage_failure_le (f : SeamConnectorFamily j B s R h key)
    (A : Finset (Check (L := L))) (x y : SlabVertex j B)
    (hx : ∀ u, Reach (slabGraph j B) (restrictEdges (slabEdgeEmbedding j B) A) x (f.leftEnd u))
    (hy : ∀ u, Reach (slabGraph j B) (restrictEdges (slabEdgeEmbedding j B) A) (f.rightEnd u) y)
    (ζ : ℝ) (hζ₀ : 0 ≤ ζ) (hζ₁ : ζ ≤ 1) :
    eventMass (bernoulliMass ζ)
      (fun ω => ¬ Reach (slabGraph j B) (restrictEdges (slabEdgeEmbedding j B) (A ∪ ω)) x y) ≤
      seamBridgeFailure ell s R h ζ := by
  have hmargin := seamConnector_failure_le f ζ hζ₀ hζ₁
  rw [← bernoulli_eventMass_for_restriction (slabChecks k j B) ζ (fun ω => ¬ HasOpenSeamConnector f ω)] at hmargin
  refine (eventMass_mono (bernoulliMass_nonneg hζ₀ hζ₁) ?_).trans hmargin
  intro ω hfail hopen
  apply hfail
  have he : restrictEdges (slabEdgeEmbedding j B) (A ∪ ω) =
      restrictEdges (slabEdgeEmbedding j B) A ∪ restrictEdges (slabEdgeEmbedding j B) ω := by
    ext e
    simp only [mem_restrictEdges, Finset.mem_union]
  rw [he]
  exact seamConnector_firstStage_reach f _ _ x y hx hy hopen

private theorem seamConnector_pointMass (f : SeamConnectorFamily j B s R h key) (ζ : ℝ) (b : Bool) :
    eventMass (bernoulliMass ζ) (fun ω => decide (HasOpenSeamConnector f ω) = b) =
      primitiveSuccessMass (seamConnectorSuccessProb f ζ) b := by
  cases b
  · simpa only [decide_eq_false_iff_not, primitiveSuccessMass, Bool.false_eq_true, ite_false] using
      seamConnector_failure_eq f ζ
  · have hc := eventMass_compl (bernoulliMass ζ) (HasOpenSeamConnector f)
    rw [seamConnector_failure_eq f ζ, bernoulliMass_sum] at hc
    simp only [decide_eq_true_eq, primitiveSuccessMass, ite_true]
    linarith

/-- Conditional on the fixed first-stage mark choices, all interface
indicators have the product Bernoulli law, on the full reserved check field.
This is the actual indicator law needed before primitive thinning. -/
theorem seamConnector_indicators_product (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L)
    (hW : 2 * connectorBandWidth s R h < ell)
    (J : Finset (SeamKey L ell)) (f : ∀ i : ↥J, SeamConnectorFamily j B s R h i.val)
    (ζ : ℝ) (b : ↥J → Bool) :
    eventMass (bernoulliMass ζ) (fun ω =>
      (fun i : ↥J => decide (HasOpenSeamConnector (f i) (restrictEdges (slabEdgeEmbedding j B) ω))) = b) =
    ∏ i : ↥J, primitiveSuccessMass (seamConnectorSuccessProb (f i) ζ) (b i) := by
  unfold slabEdgeEmbedding
  rw [bernoulli_eventMass_for_restriction (slabChecks k j B) ζ
    (fun ω => (fun i : ↥J => decide (HasOpenSeamConnector (f i) ω)) = b)]
  let A (i : ↥J) : Finset (SlabInternalEdge k j B) := Finset.univ.biUnion (f i).path
  let P (i : ↥J) (ω : Finset (SlabInternalEdge k j B)) : Prop := decide (HasOpenSeamConnector (f i) ω) = b i
  have hdis : Pairwise fun i j => Disjoint (A i) (A j) := by
    intro i j' hij
    apply Finset.disjoint_left.mpr
    intro e he hf
    obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp he
    obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hf
    exact Finset.disjoint_left.mp (seamConnectorFamily_disjoint_across hℓ hsize j B s R h hW
      (fun eq => hij (Subtype.ext eq)) (f i) (f j') u v) hu hv
  have hP (i : ↥J) (ω : Finset (SlabInternalEdge k j B)) : P i ω ↔ P i (ω ∩ A i) := by
    have hh : HasOpenSeamConnector (f i) ω ↔ HasOpenSeamConnector (f i) (ω ∩ A i) := by
      constructor
      · rintro ⟨u, hu⟩
        exact ⟨u, fun e he => Finset.mem_inter.mpr ⟨hu he, Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, he⟩⟩⟩
      · rintro ⟨u, hu⟩
        exact ⟨u, hu.trans Finset.inter_subset_left⟩
    dsimp only [P]
    cases b i
    · simpa only [decide_eq_false_iff_not] using not_congr hh
    · simpa only [decide_eq_true_eq] using hh
  have ht : (fun ω => (fun i : ↥J => decide (HasOpenSeamConnector (f i) ω)) = b) =
      fun ω => ∀ i, P i ω := by
    funext ω
    exact propext ⟨fun h i => congrFun h i, funext⟩
  rw [ht, bernoulli_eventMass_forall_supported A hdis ζ P hP]
  exact Finset.prod_congr rfl (fun i _ => seamConnector_pointMass (f i) ζ (b i))

end
end PaperA.NativeCellGap
-/
-- P1 END PaperA.SlabSeamConnectorProbability

-- P1 SOURCE PaperA.SlabSeamPortGeometry block
/-
module

public import PaperA.SlabSeamPortRows
public import PaperA.SlabSeamCorridors

/-! The fine-centre layout used at the two facing sides of a balanced cell
interface. All positions are lifted natural coordinates up to the final torus
projection. -/

@[expose] public section
namespace PaperA.NativeCellGap

noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.Cubical.Grid

/-- Number of fine centres between `s + 1` and `width - s - 2`. -/
def finePortRowCount (width s h : ℕ) : ℕ := (width - 2 * s - 3) / h + 1

/-- Coordinate of fine centre `r` in an interval starting at `start`. -/
def finePortCenter (start s h r : ℕ) : ℕ := start + s + 1 + h * r

/-- Number of rows discarded at each end of a shared interval. -/
def finePortTrim (s R h : ℕ) : ℕ := ⌈((10 * (s + R + h + 2) : ℕ) : ℝ) / (h : ℝ)⌉₊

/-- Half-width of a physical seam band. -/
def connectorBandWidth (s R h : ℕ) : ℕ := 2 * (s + R + h + 2)

/-- The coordinate is at distance at most `R` from its mark centre. -/
def nearPort (R center x : ℕ) : Prop := x ≤ center + R ∧ center ≤ x + R

theorem finePortRowCount_mono (s h : ℕ) {w v : ℕ} (hwv : w ≤ v) :
    finePortRowCount w s h ≤ finePortRowCount v s h := by
  exact Nat.succ_le_succ (Nat.div_le_div_right (by omega))

theorem finePortRowCount_succ_le (w s h : ℕ) (hh : 0 < h) :
    finePortRowCount (w + 1) s h ≤ finePortRowCount w s h + 1 := by
  let a := w - 2 * s - 3
  let b := w + 1 - 2 * s - 3
  have hb : b ≤ a + 1 := by dsimp [a, b]; omega
  have hd : (a + 1) / h ≤ a / h + 1 := by
    have hm := Nat.mod_add_div a h
    have hmod := Nat.mod_lt a hh
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hh).mpr
    change a + 1 < (a / h + 1 + 1) * h
    rw [Nat.add_mul, Nat.add_mul, one_mul]
    rw [Nat.mul_comm (a / h) h]
    omega
  exact Nat.succ_le_succ ((Nat.div_le_div_right hb).trans hd)

theorem finePortTrim_mul_ge (s R h : ℕ) (hh : 0 < h) :
    10 * (s + R + h + 2) ≤ h * finePortTrim s R h := by
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have H := (div_le_iff₀ hh').mp (Nat.le_ceil (((10 * (s + R + h + 2) : ℕ) : ℝ) / (h : ℝ)))
  change ((10 * (s + R + h + 2) : ℕ) : ℝ) ≤ (finePortTrim s R h : ℝ) * (h : ℝ) at H
  have H' : ((10 * (s + R + h + 2) : ℕ) : ℝ) ≤ ((h * finePortTrim s R h : ℕ) : ℝ) := by
    simpa only [Nat.cast_mul, mul_comm] using H
  exact_mod_cast H'

theorem finePortCenter_bounds (start w s h : ℕ) (hw : 2 * s + 3 ≤ w)
    (r : Fin (finePortRowCount w s h)) :
    start + s + 1 ≤ finePortCenter start s h r.val ∧
      finePortCenter start s h r.val + s + 2 ≤ start + w := by
  have hidx : r.val ≤ (w - 2 * s - 3) / h := Nat.le_of_lt_succ r.isLt
  have hm := (Nat.mul_le_mul_right h hidx).trans (Nat.div_mul_le_self (w - 2 * s - 3) h)
  rw [Nat.mul_comm r.val h] at hm
  dsimp [finePortCenter]
  constructor <;> omega

theorem finePortLast_bounds (start w s h : ℕ) (hw : 2 * s + 3 ≤ w) (hh : 0 < h) :
    let last := finePortCenter start s h (finePortRowCount w s h - 1)
    start + w ≤ last + s + h + 1 ∧ last + s + 2 ≤ start + w := by
  let a := w - 2 * s - 3
  have hi := Nat.mod_add_div a h
  have hm := Nat.mod_lt a hh
  change start + w ≤ finePortCenter start s h (a / h) + s + h + 1 ∧
    finePortCenter start s h (a / h) + s + 2 ≤ start + w
  dsimp [finePortCenter, a] at *
  constructor <;> omega

/-- For a selected row, the full mark-radius interval remains strictly in the
trimmed interior. The stronger lower margin here is the one used in the paper. -/
theorem trimmedFinePort_mark_bounds (start w s R h : ℕ) (hw : 2 * s + 3 ≤ w)
    (hh : 0 < h) (hR : R ≤ s) (r : Fin (finePortRowCount w s h))
    (hleft : finePortTrim s R h ≤ r.val)
    (hright : r.val + finePortTrim s R h < finePortRowCount w s h)
    {z : ℕ} (hz : nearPort R (finePortCenter start s h r.val) z) :
    start + 10 * (s + R + h + 2) < z ∧ z + 10 * (s + R + h + 2) < start + w := by
  have htrim := finePortTrim_mul_ge s R h hh
  have hlo := htrim.trans (Nat.mul_le_mul_left h hleft)
  have hidx : r.val + finePortTrim s R h ≤ (w - 2 * s - 3) / h := Nat.le_of_lt_succ hright
  have hhi := (Nat.mul_le_mul_right h hidx).trans (Nat.div_mul_le_self (w - 2 * s - 3) h)
  rw [Nat.mul_comm (r.val + finePortTrim s R h) h, Nat.mul_add] at hhi
  obtain ⟨hz₁, hz₂⟩ := hz
  dsimp [finePortCenter] at hz₁ hz₂
  omega

/-- The projections of the two marks onto the crossing axis lie in the seam
band, and differ by at most the length budget in that coordinate. -/
theorem facingFinePort_mark_bounds (c w s R h : ℕ) (hw : 2 * s + 3 ≤ w) (hwc : w ≤ c)
    (hh : 0 < h) (hR : R ≤ s) {x y : ℕ}
    (hx : nearPort R (finePortCenter (c - w) s h (finePortRowCount w s h - 1)) x)
    (hy : nearPort R (finePortCenter c s h 0) y) :
    x < c ∧ c ≤ y ∧
      c - connectorBandWidth s R h ≤ x ∧ y ≤ c + connectorBandWidth s R h ∧
      y - x ≤ 2 * s + 2 * h + 4 + 2 * R := by
  have hlast := finePortLast_bounds (c - w) w s h hw hh
  dsimp only at hlast
  obtain ⟨hx₁, hx₂⟩ := hx
  obtain ⟨hy₁, hy₂⟩ := hy
  simp only [finePortCenter, Nat.mul_zero, add_zero] at hy₁ hy₂
  dsimp [connectorBandWidth]
  omega

end
end PaperA.NativeCellGap
-/
-- P1 END PaperA.SlabSeamPortGeometry
