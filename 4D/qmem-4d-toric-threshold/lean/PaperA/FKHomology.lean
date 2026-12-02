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
