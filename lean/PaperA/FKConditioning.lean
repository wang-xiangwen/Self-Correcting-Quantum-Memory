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
