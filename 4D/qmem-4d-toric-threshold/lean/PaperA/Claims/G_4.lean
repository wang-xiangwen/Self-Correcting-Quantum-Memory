module

public import PaperA.NativeDavies

/-!
# G.4 · Syndrome-block reduction

Paper label: ae:prop:reduction.

Checked Lean declarations:
- `PaperA.NativeDavies.daviesBlockReduction`
- `PaperA.NativeDavies.referenceDaviesGenerator_commutes_sector`

The following Lean source blocks belong to this result. The build restores each
block to its original module so that shared imports and private declarations
retain their original scope.
-/

-- P1 SOURCE PaperA.NativeCorrection block
/-
module
public import PaperA.NativeCheckAlgebra
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! The physical R1-B correction transports the zero-syndrome projector. -/

@[expose] public section
namespace PaperA.NativeCorrection

noncomputable section
open scoped BigOperators Classical
open PaperA.Cubical PaperA.Cubical.Grid
open PaperA.NativePauli PaperA.NativeChecks PaperA.NativeCheckAlgebra
open PaperA.ThermalDynamics PaperA.ThermalFrame

variable {L : ℕ} [NeZero L]

private def supportWord (kind : PauliKind) (c : FC L)
    (hc : ∀ p ∈ c.support, legalFace p) : List (SingleFaceLabel L) :=
  c.support.toList.attach.map fun p => ⟨kind, p.val, hc p.val (Finset.mem_toList.mp p.property)⟩

private theorem supportWord_map {B : Type*} (kind : PauliKind) (c : FC L)
    (hc : ∀ p ∈ c.support, legalFace p) (U : SingleFaceLabel L → B)
    (F : Face (Fin L) → B)
    (h : ∀ p (hp : p ∈ c.support), U ⟨kind, p, hc p hp⟩ = F p) :
    (supportWord kind c hc).map U = c.support.toList.map F := by
  rw [supportWord, List.map_map, ← List.attach_map_val (l := c.support.toList) (f := F)]
  exact List.map_congr_left fun p _ => h p.val (Finset.mem_toList.mp p.property)

private theorem shiftedSupport (hL : 5 ≤ L) (c : FC L) :
    (physicalDualCorrection hL c).support = c.support.image (dualFace hL) :=
  Finsupp.mapDomain_support_of_injective (dualFace_injective hL) c

private theorem shiftedSupport_legal (hL : 5 ≤ L) {c : FC L}
    (hc : ∀ p ∈ c.support, legalFace p) :
    ∀ p ∈ (physicalDualCorrection hL c).support, legalFace p := by
  rw [shiftedSupport]
  intro p hp
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
  exact (dualFace_spec hL (hc q hq)).1

private theorem pauliZChain_eq_supportWord (c : FC L) (hc : ∀ p ∈ c.support, legalFace p) :
    pauliZChain c = ((supportWord .z c hc).map nativeCouplingPauli).prod := by
  unfold pauliZChain
  rw [supportWord_map .z c hc nativeCouplingPauli
    (fun p => if hp : legalFace p then pauliZ ⟨p, hp⟩ else 1)
    (fun p hp => by simp [nativeCouplingPauli, hc p hp])]

private theorem pauliXChain_eq_supportWord (c : FC L) (hc : ∀ p ∈ c.support, legalFace p) :
    pauliXChain c = ((supportWord .x c hc).map nativeCouplingPauli).prod := by
  unfold pauliXChain
  rw [supportWord_map .x c hc nativeCouplingPauli
    (fun p => if hp : legalFace p then pauliX ⟨p, hp⟩ else 1)
    (fun p hp => by simp [nativeCouplingPauli, hc p hp])]

omit [NeZero L] in
private theorem sum_boundaryFace (c : FC L) :
    (∑ p ∈ c.support, boundaryFace p) = boundary₂ c := by
  rw [boundary₂, Finsupp.linearCombination_apply]
  apply Finset.sum_congr rfl
  intro p hp
  change boundaryFace p = c p • boundaryFace p
  rw [zmod_two_eq_one_of_ne_zero _ (Finsupp.mem_support_iff.mp hp), one_smul]

private theorem primalWord_delta (hL : 5 ≤ L) (c : FC L)
    (hc : ∀ p ∈ c.support, legalFace p) :
    ((supportWord .z c hc).map (singleFaceSyndromeDelta hL)).sum = (boundary₂ c, 0) := by
  rw [supportWord_map .z c hc (singleFaceSyndromeDelta hL)
      (fun p => (boundaryFace p, 0)) (fun _ _ => rfl), Finset.sum_map_toList]
  change (∑ p ∈ c.support, AddMonoidHom.inl (EC L) (EC L) (boundaryFace p)) = _
  rw [← map_sum, sum_boundaryFace]
  rfl

private theorem shiftedWord_delta (hL : 5 ≤ L) (c : FC L)
    (hc : ∀ p ∈ c.support, legalFace p) :
    ((supportWord .x (physicalDualCorrection hL c) (shiftedSupport_legal hL hc)).map
      (singleFaceSyndromeDelta hL)).sum = (0, boundary₂ c) := by
  let F (p : Face (Fin L)) : EC L × EC L :=
    (0, if hp : legalFace p then boundaryFace ((dualToPhysicalFace hL).symm ⟨p, hp⟩).val else 0)
  rw [supportWord_map .x _ _ (singleFaceSyndromeDelta hL) F (fun p hp => by
    simp [F, singleFaceSyndromeDelta, shiftedSupport_legal hL hc p hp]),
    Finset.sum_map_toList, shiftedSupport, Finset.sum_image (dualFace_injective hL).injOn]
  have hF (p : Face (Fin L)) (hp : p ∈ c.support) : F (dualFace hL p) = (0, boundaryFace p) := by
    have hq : legalFace (dualFace hL p) := (dualFace_spec hL (hc p hp)).1
    have he : (dualToPhysicalFace hL) ⟨p, hc p hp⟩ = ⟨dualFace hL p, hq⟩ := rfl
    simp only [F, dite_eq_left hq, ← he, Equiv.symm_apply_apply]
  rw [Finset.sum_congr rfl hF]
  change (∑ p ∈ c.support, AddMonoidHom.inr (EC L) (EC L) (boundaryFace p)) = _
  rw [← map_sum, sum_boundaryFace]
  rfl

private theorem foldl_update_val (hL : 5 ≤ L) (xs : List (SingleFaceLabel L))
    (t : Syndrome (L := L)) :
    (xs.foldl (fun s a => updateSyndrome hL a s) t).val =
      t.val + (xs.map (singleFaceSyndromeDelta hL)).sum := by
  induction xs generalizing t with
  | nil => simp
  | cons a xs ih =>
    simp only [List.foldl_cons, ih, List.map_cons, List.sum_cons]
    exact add_assoc _ _ _

/-- The two filling chains implement the same syndrome translation on every
input block. -/
theorem r1bNativeCorrection_intertwines_shift (R : R1BData (L := L)) (hL : 5 ≤ L)
    (δ s t : Syndrome (L := L)) (ht : t.val = s.val + δ.val) :
    nativeSyndromeProjector hL s * r1bNativeCorrection R hL δ =
      r1bNativeCorrection R hL δ * nativeSyndromeProjector hL t := by
  let cx := R.dualCorrection δ
  let cz := R.primalCorrection δ
  have hx := (R.dual_fills δ).1
  have hz := (R.primal_fills δ).1
  let xs := supportWord .x (physicalDualCorrection hL cx) (shiftedSupport_legal hL hx)
  let zs := supportWord .z cz hz
  have hD : r1bNativeCorrection R hL δ = ((xs ++ zs).map nativeCouplingPauli).prod := by
    unfold r1bNativeCorrection nativeCorrectionPauli r1bPhysicalFaces
    rw [List.map_append, List.prod_append]
    exact congrArg₂ (· * ·) (pauliXChain_eq_supportWord _ _) (pauliZChain_eq_supportWord _ _)
  have hu : ((xs ++ zs).foldl (fun t a => updateSyndrome hL a t) s) = t := by
    apply Subtype.ext
    rw [foldl_update_val, List.map_append, List.sum_append]
    have hdx : (xs.map (singleFaceSyndromeDelta hL)).sum = (0, δ.val.2) :=
      (shiftedWord_delta hL cx hx).trans (congrArg (0, ·) (R.dual_fills δ).2)
    have hdz : (zs.map (singleFaceSyndromeDelta hL)).sum = (δ.val.1, 0) :=
      (primalWord_delta hL cz hz).trans (congrArg (·, 0) (R.primal_fills δ).2)
    rw [hdx, hdz, show (0, δ.val.2) + (δ.val.1, 0) = δ.val by simp, ht]
  rw [hD, nativeSyndromeProjector_mul_couplingWord, hu]

/-- The matrix of the two R1-B filling chains intertwines the native
projector of a syndrome with the zero-syndrome projector. -/
theorem r1bNativeCorrection_intertwines (R : R1BData (L := L)) (hL : 5 ≤ L)
    (s : Syndrome (L := L)) :
    nativeSyndromeProjector hL s * r1bNativeCorrection R hL s =
      r1bNativeCorrection R hL s * nativeSyndromeProjector hL zeroSyndrome :=
  r1bNativeCorrection_intertwines_shift R hL s s zeroSyndrome (ZModModule.add_self _).symm

/-- Every syndrome block is transported by the same Pauli for the shift. -/
theorem r1bNativeCorrection_conjugates_projector (R : R1BData (L := L)) (hL : 5 ≤ L)
    (δ s t : Syndrome (L := L)) (ht : t.val = s.val + δ.val) :
    r1bNativeCorrection R hL δ * nativeSyndromeProjector hL s *
      (r1bNativeCorrection R hL δ).conjTranspose = nativeSyndromeProjector hL t := by
  have hs : s.val = t.val + δ.val := by rw [ht, add_assoc, ZModModule.add_self, add_zero]
  rw [← r1bNativeCorrection_intertwines_shift R hL δ t s hs, Matrix.mul_assoc,
    mul_eq_one_comm.mp (r1bNativeCorrection_unitary R hL δ), Matrix.mul_one]

/-- The actual R1-B correction sends the entire zero-syndrome projector
onto the projector of its input syndrome. -/
theorem r1bNativeCorrection_conjugates_zeroProjector (R : R1BData (L := L)) (hL : 5 ≤ L)
    (s : Syndrome (L := L)) :
    r1bNativeCorrection R hL s * nativeSyndromeProjector hL zeroSyndrome *
      (r1bNativeCorrection R hL s).conjTranspose = nativeSyndromeProjector hL s :=
  r1bNativeCorrection_conjugates_projector R hL s zeroSyndrome s (zero_add _).symm

/-- Every legal syndrome block has the same rank as the native code block. -/
theorem nativeSyndromeProjector_rank_eq_zero (R : R1BData (L := L)) (hL : 5 ≤ L)
    (s : Syndrome (L := L)) :
    (nativeSyndromeProjector hL s).rank = (nativeSyndromeProjector hL zeroSyndrome).rank := by
  let D := r1bNativeCorrection R hL s
  have hunit : D.conjTranspose * D = 1 := r1bNativeCorrection_unitary R hL s
  rw [← r1bNativeCorrection_conjugates_zeroProjector R hL s]
  change (D * nativeSyndromeProjector hL zeroSyndrome * D.conjTranspose).rank = _
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ (Matrix.isUnit_det_of_right_inverse hunit),
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ (Matrix.isUnit_det_of_left_inverse hunit)]

/-- With the fixed encoder onto the native code space, every corrected
encoding has the entire corresponding syndrome space as its image. -/
theorem r1bNativeCorrection_frame_range (R : R1BData (L := L)) (hL : 5 ≤ L)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hCode : V * V.conjTranspose = nativeSyndromeProjector hL zeroSyndrome)
    (s : Syndrome (L := L)) :
    r1bNativeCorrection R hL s * V * V.conjTranspose * (r1bNativeCorrection R hL s).conjTranspose =
      nativeSyndromeProjector hL s := by
  rw [Matrix.mul_assoc (r1bNativeCorrection R hL s) V V.conjTranspose, hCode]
  exact r1bNativeCorrection_conjugates_zeroProjector R hL s

/-- Once the fixed code encoder and completeness are supplied, the
remaining native frame geometry follows from the listed physical checks. -/
def nativeFrameGeometryOfCodeSpace (R : R1BData (L := L)) (hL : 5 ≤ L)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : V.conjTranspose * V = 1)
    (hCode : V * V.conjTranspose = nativeSyndromeProjector hL zeroSyndrome)
    (hComplete : ∑ s : Syndrome (L := L), nativeSyndromeProjector hL s = 1) :
    NativeBitstringFrameGeometry L :=
  nativeFrameGeometryOfRange R hL (nativeStabilizerCheck hL) syndromeBit V hV
    (r1bNativeCorrection_frame_range R hL V hCode)
    (nativeSyndromeProjector_orthogonal hL) hComplete

end
end PaperA.NativeCorrection
-/
-- P1 END PaperA.NativeCorrection

-- P1 SOURCE PaperA.NativeDavies block
/-
module

public import PaperA.SyndromeSectors
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-! The complete-frequency Davies generator of Eq. `eq:bath` and its action
on physical syndrome blocks, with an arbitrary finite reference. -/

@[expose] public section
namespace PaperA.NativeDavies
noncomputable section

open scoped BigOperators Classical Kronecker
open PaperA.Cubical PaperA.Cubical.Grid
open PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.NativePauli PaperA.NativeChecks PaperA.NativeCheckAlgebra
open PaperA.NativeSyndromeResolution PaperA.SyndromeSectors PaperA.LocalAgreement

variable {L : ℕ} [NeZero L]

abbrev NativeOperator (L : ℕ) [NeZero L] :=
  Matrix (PhysicalConfig (L := L)) (PhysicalConfig (L := L)) ℂ

/-- The algebra generated by the physical stabilizer checks. -/
def nativeStabilizerAlgebra (hL : 5 ≤ L) : Subalgebra ℂ (NativeOperator L) :=
  Algebra.adjoin ℂ (Set.range (nativeStabilizerCheck hL))

/-- The actual check penalty Hamiltonian, in the dimensionless convention of P1. -/
def nativeHamiltonian (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) : NativeOperator L :=
  ∑ c : Check (L := L),
    ((Sum.elim wX wZ c : ℝ) : ℂ) • stabilizerFactor (nativeStabilizerCheck hL c) true

private theorem check_mul_factor (hL : 5 ≤ L) (c : Check (L := L)) (b : Bool) :
    nativeStabilizerCheck hL c * stabilizerFactor (nativeStabilizerCheck hL c) b =
      pauliSign b • stabilizerFactor (nativeStabilizerCheck hL c) b := by
  cases b <;>
    simp [stabilizerFactor, pauliSign, Matrix.mul_add,
      nativeStabilizerCheck_mul_self, ← smul_neg, add_comm]

theorem check_mul_projector (hL : 5 ≤ L) (c : Check (L := L)) (s : Syndrome (L := L)) :
    nativeStabilizerCheck hL c * nativeSyndromeProjector hL s =
      pauliSign (syndromeBit s c) • nativeSyndromeProjector hL s := by
  rw [nativeSyndromeProjector_split hL s c, ← Matrix.mul_assoc, check_mul_factor, Matrix.smul_mul]

private theorem penalty_mul_projector (hL : 5 ≤ L) (c : Check (L := L)) (s : Syndrome (L := L)) :
    stabilizerFactor (nativeStabilizerCheck hL c) true * nativeSyndromeProjector hL s =
      if syndromeBit s c then nativeSyndromeProjector hL s else 0 := by
  simp only [stabilizerFactor, ite_true, neg_one_smul, Matrix.smul_mul, Matrix.add_mul,
    Matrix.one_mul, Matrix.neg_mul, check_mul_projector]
  cases syndromeBit s c
  · simp [pauliSign]
  · simp only [pauliSign, ite_true, neg_one_smul, neg_neg]
    rw [← two_smul ℂ, smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]

theorem nativeHamiltonian_mul_projector (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (s : Syndrome (L := L)) :
    nativeHamiltonian hL wX wZ * nativeSyndromeProjector hL s =
      (syndromeEnergy wX wZ s : ℂ) • nativeSyndromeProjector hL s := by
  let P := nativeSyndromeProjector hL s
  rw [nativeHamiltonian, Matrix.sum_mul]
  simp only [Matrix.smul_mul, penalty_mul_projector, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, syndromeBit, decide_coeff_one_iff_mem_support, decide_eq_true_eq]
  have restrict (u : EC L) (w : Edge (Fin L) → ℝ) :
      (∑ e : Edge (Fin L), (w e : ℂ) • (if e ∈ u.support then P else 0)) =
        ((∑ e ∈ u.support, w e : ℝ) : ℂ) • P := by
    have hu : (Finset.univ.filter fun e => e ∈ u.support) = u.support := by ext e; simp
    calc
      _ = ∑ e : Edge (Fin L), if e ∈ u.support then (w e : ℂ) • P else 0 := by
        apply Finset.sum_congr rfl
        intro e _
        by_cases h : e ∈ u.support <;> simp [h]
      _ = ∑ e ∈ u.support, (w e : ℂ) • P := by rw [← Finset.sum_filter, hu]
      _ = _ := by rw [← Finset.sum_smul, Complex.ofReal_sum]
  change ((∑ e, (wX e : ℂ) • (if e ∈ s.val.1.support then P else 0)) +
    (∑ e, (wZ e : ℂ) • (if e ∈ s.val.2.support then P else 0))) = _
  rw [restrict, restrict, ← add_smul, syndromeEnergy, Complex.ofReal_add]

private theorem nativeHamiltonian_selfAdjoint (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) :
    (nativeHamiltonian hL wX wZ).conjTranspose = nativeHamiltonian hL wX wZ := by
  unfold nativeHamiltonian
  simp [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, stabilizerFactor,
    Matrix.conjTranspose_add, Matrix.conjTranspose_neg, nativeStabilizerCheck_selfAdjoint]

private theorem right_scalar_of_left {H : NativeOperator L} (hH : H.conjTranspose = H)
    (hL : 5 ≤ L) (s : Syndrome (L := L)) (x : ℝ)
    (hx : H * nativeSyndromeProjector hL s = (x : ℂ) • nativeSyndromeProjector hL s) :
    nativeSyndromeProjector hL s * H = (x : ℂ) • nativeSyndromeProjector hL s := by
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul,
    nativeSyndromeProjector_selfAdjoint, hH, Complex.star_def, Complex.conj_ofReal] using
    congrArg Matrix.conjTranspose hx

private theorem stabilizerAlgebra_left_scalar (hL : 5 ≤ L) (s : Syndrome (L := L))
    (H : NativeOperator L) (hH : H ∈ nativeStabilizerAlgebra hL) :
    ∃ z : ℂ, H * nativeSyndromeProjector hL s = z • nativeSyndromeProjector hL s := by
  change H ∈ Algebra.adjoin ℂ (Set.range (nativeStabilizerCheck hL)) at hH
  induction hH using Algebra.adjoin_induction with
  | mem A hA =>
    obtain ⟨c, rfl⟩ := hA
    exact ⟨_, check_mul_projector hL c s⟩
  | algebraMap r =>
    exact ⟨r, by rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]⟩
  | add A B _ _ ha hb =>
    obtain ⟨z, hz⟩ := ha
    obtain ⟨t, ht⟩ := hb
    exact ⟨z + t, by rw [Matrix.add_mul, hz, ht, add_smul]⟩
  | mul A B _ _ ha hb =>
    obtain ⟨z, hz⟩ := ha
    obtain ⟨t, ht⟩ := hb
    exact ⟨t * z, by rw [Matrix.mul_assoc, ht, Matrix.mul_smul, hz, smul_smul]⟩

/-- Every allowed Hermitian Lamb shift is scalar on each physical syndrome block. -/
theorem nativeLambShift_scalar (hL : 5 ≤ L)
    (H : NativeOperator L) (hH : H ∈ nativeStabilizerAlgebra hL)
    (hs : H.conjTranspose = H) :
    ∃ h : Syndrome (L := L) → ℝ, ∀ s,
      H * nativeSyndromeProjector hL s = (h s : ℂ) • nativeSyndromeProjector hL s ∧
      nativeSyndromeProjector hL s * H = (h s : ℂ) • nativeSyndromeProjector hL s := by
  have realScalar (s : Syndrome (L := L)) : ∃ t : ℝ,
      H * nativeSyndromeProjector hL s = (t : ℂ) • nativeSyndromeProjector hL s := by
    let P := nativeSyndromeProjector hL s
    by_cases hp : P = 0
    · exact ⟨0, by change H * P = (↑(0 : ℝ) : ℂ) • P; simp [hp]⟩
    obtain ⟨z, hz⟩ := stabilizerAlgebra_left_scalar hL s H hH
    change H * P = z • P at hz
    have hr : P * H = star z • P := by
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul,
        nativeSyndromeProjector_selfAdjoint, hs, P] using congrArg Matrix.conjTranspose hz
    have hpp : P * P = P := nativeSyndromeProjector_mul_self hL s
    have he : z • P = star z • P := calc
      z • P = P * (H * P) := by rw [hz, Matrix.mul_smul, hpp]
      _ = (P * H) * P := (mul_assoc _ _ _).symm
      _ = star z • P := by rw [hr, Matrix.smul_mul, hpp]
    have hzstar : z = star z := smul_left_injective ℂ hp he
    have hzim := congrArg Complex.im hzstar
    have hz0 : z.im = 0 := by
      simp only [Complex.star_def, Complex.conj_im] at hzim
      linarith
    have hre : (z.re : ℂ) = z := by
      apply Complex.ext <;> simp [hz0]
    exact ⟨z.re, by rw [hre]; exact hz⟩
  choose h hh using realScalar
  exact ⟨h, fun s => ⟨hh s, right_scalar_of_left hs hL s (h s) (hh s)⟩⟩

/-- The full projector onto one actual Bohr frequency of one coupling. -/
def nativeFrequencyProjector (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (a : SingleFaceLabel L) (ω : ℝ) : NativeOperator L :=
  ∑ s ∈ Finset.univ.filter (fun s : Syndrome (L := L) => bohrDrop hL wX wZ a s = ω),
    nativeSyndromeProjector hL s

/-- Aggregate equal-frequency input patterns before multiplying by the physical Pauli. -/
def nativeDaviesJump (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (a : SingleFaceLabel L) (ω : ℝ) : NativeOperator L :=
  aggregatedJump (nativeCouplingPauli a) (nativeFrequencyProjector hL wX wZ a ω)

/-- A single matrix dissipator in the unscaled rate convention of Eq. `eq:bath`. -/
def daviesDissipator {n : Type*} [Fintype n] (A Y : Matrix n n ℂ) : Matrix n n ℂ :=
  A * Y * A.conjTranspose - (1 / 2 : ℂ) • (A.conjTranspose * A * Y + Y * (A.conjTranspose * A))

/-- The native matrix generator with both Pauli labels at every face. -/
def nativeDaviesGenerator (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (HLS : NativeOperator L) (rate : SingleFaceLabel L → ℝ → ℝ) (Y : NativeOperator L) :
    NativeOperator L :=
  let H := nativeHamiltonian hL wX wZ + HLS
  (-Complex.I) • (H * Y - Y * H) +
    ∑ a : SingleFaceLabel L, ∑ ω ∈ bohrFrequencies hL wX wZ a,
      (rate a ω : ℂ) • daviesDissipator (nativeDaviesJump hL wX wZ a ω) Y

variable {R : Type*} [Fintype R] [DecidableEq R]

/-- Lift a system matrix by the identity on the reference. -/
def withReference (R : Type*) [DecidableEq R] : NativeOperator L →ₗ[ℂ] RefOperator L R where
  toFun A := A ⊗ₖ (1 : Matrix R R ℂ)
  map_add' A B := Matrix.add_kronecker A B _
  map_smul' c A := Matrix.smul_kronecker c A _

private theorem withReference_mul (A B : NativeOperator L) :
    withReference R (A * B) = withReference R A * withReference R B := by
  change (A * B) ⊗ₖ (1 : Matrix R R ℂ) = (A ⊗ₖ (1 : Matrix R R ℂ)) * (B ⊗ₖ (1 : Matrix R R ℂ))
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]

omit [Fintype R] in
private theorem withReference_adjoint (A : NativeOperator L) :
    (withReference R A).conjTranspose = withReference R A.conjTranspose := by
  change (A ⊗ₖ (1 : Matrix R R ℂ)).conjTranspose = A.conjTranspose ⊗ₖ (1 : Matrix R R ℂ)
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

/-- The generator on system and reference; its Hamiltonian and each jump are
the physical operators tensored with the reference identity. -/
def referenceDaviesGenerator (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (HLS : NativeOperator L) (rate : SingleFaceLabel L → ℝ → ℝ) (Y : RefOperator L R) :
    RefOperator L R :=
  let H := withReference R (nativeHamiltonian hL wX wZ + HLS)
  (-Complex.I) • (H * Y - Y * H) +
    ∑ a : SingleFaceLabel L, ∑ ω ∈ bohrFrequencies hL wX wZ a,
      (rate a ω : ℂ) • daviesDissipator (withReference R (nativeDaviesJump hL wX wZ a ω)) Y

/-- Real rates and a self-adjoint Hamiltonian preserve Hermiticity. -/
theorem referenceDaviesGenerator_selfAdjoint (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (HLS : NativeOperator L) (hLS : HLS.conjTranspose = HLS)
    (rate : SingleFaceLabel L → ℝ → ℝ) (Y : RefOperator L R) (hY : Y.conjTranspose = Y) :
    (referenceDaviesGenerator hL wX wZ HLS rate Y).conjTranspose =
      referenceDaviesGenerator hL wX wZ HLS rate Y := by
  let H := withReference R (nativeHamiltonian hL wX wZ + HLS)
  have hH : H.conjTranspose = H := by
    simp only [H, withReference_adjoint, Matrix.conjTranspose_add,
      nativeHamiltonian_selfAdjoint, hLS]
  have hS (A : RefOperator L R) : (daviesDissipator A Y).conjTranspose = daviesDissipator A Y := by
    have hhalf : star (1 / 2 : ℂ) = 1 / 2 := by simp
    simp only [daviesDissipator, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      hY, hhalf, Matrix.mul_assoc]
    rw [add_comm (Y * (A.conjTranspose * A))]
  have hc : ((-Complex.I) • (H * Y - Y * H)).conjTranspose = (-Complex.I) • (H * Y - Y * H) := by
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      hH, hY, star_neg, Complex.star_def, Complex.conj_I, neg_neg]
    rw [← neg_sub, smul_neg, neg_smul]
  unfold referenceDaviesGenerator
  dsimp only
  rw [Matrix.conjTranspose_add, hc]
  simp only [H, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, hS,
    Complex.star_def, Complex.conj_ofReal]

theorem referenceDaviesGenerator_kronecker (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (HLS : NativeOperator L) (rate : SingleFaceLabel L → ℝ → ℝ)
    (A : NativeOperator L) (B : Matrix R R ℂ) :
    referenceDaviesGenerator hL wX wZ HLS rate (A ⊗ₖ B) =
      nativeDaviesGenerator hL wX wZ HLS rate A ⊗ₖ B := by
  let T : NativeOperator L →ₗ[ℂ] RefOperator L R :=
    { toFun := fun C => C ⊗ₖ B
      map_add' := fun C D => Matrix.add_kronecker C D B
      map_smul' := fun c C => Matrix.smul_kronecker c C B }
  have left (C D : NativeOperator L) : withReference R C * T D = T (C * D) := by
    change (C ⊗ₖ (1 : Matrix R R ℂ)) * (D ⊗ₖ B) = (C * D) ⊗ₖ B
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have right (C D : NativeOperator L) : T C * withReference R D = T (C * D) := by
    change (C ⊗ₖ B) * (D ⊗ₖ (1 : Matrix R R ℂ)) = (C * D) ⊗ₖ B
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  change referenceDaviesGenerator hL wX wZ HLS rate (T A) =
    T (nativeDaviesGenerator hL wX wZ HLS rate A)
  simp only [referenceDaviesGenerator, nativeDaviesGenerator, daviesDissipator,
    map_add, map_sub, map_smul, map_sum, withReference_adjoint, left, right, ← withReference_mul,
    Matrix.add_mul, Matrix.mul_add]

/-- The Bohr projector on the system with the reference left untouched. -/
def referenceFrequencyProjector (R : Type*) [DecidableEq R]
    (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) (a : SingleFaceLabel L) (ω : ℝ) :
    RefOperator L R := withReference R (nativeFrequencyProjector hL wX wZ a ω)

/-- The single-face coupling acting on the system only. -/
def referenceCoupling (R : Type*) [DecidableEq R] (a : SingleFaceLabel L) : RefOperator L R :=
  withReference R (nativeCouplingPauli a)

omit [Fintype R] in
private theorem referenceFrequencyProjector_sum (hL : 5 ≤ L)
    (wX wZ : Edge (Fin L) → ℝ) (a : SingleFaceLabel L) (ω : ℝ) :
    referenceFrequencyProjector R hL wX wZ a ω =
      ∑ s ∈ Finset.univ.filter (fun s : Syndrome (L := L) => bohrDrop hL wX wZ a s = ω),
        referenceProjector R hL s := by
  unfold referenceFrequencyProjector nativeFrequencyProjector
  rw [map_sum]
  rfl

private theorem projector_mul_frequency (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (a : SingleFaceLabel L) (ω : ℝ) (s : Syndrome (L := L)) :
    referenceProjector R hL s * referenceFrequencyProjector R hL wX wZ a ω =
      if bohrDrop hL wX wZ a s = ω then referenceProjector R hL s else 0 := by
  rw [referenceFrequencyProjector_sum, Matrix.mul_sum, Finset.sum_filter, Finset.sum_eq_single s]
  · by_cases hw : bohrDrop hL wX wZ a s = ω <;> simp [hw, referenceProjector_mul]
  · intro t _ h
    by_cases hw : bohrDrop hL wX wZ a t = ω <;> simp [hw, referenceProjector_mul, Ne.symm h]
  · simp

private theorem frequency_mul_projector (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (a : SingleFaceLabel L) (ω : ℝ) (s : Syndrome (L := L)) :
    referenceFrequencyProjector R hL wX wZ a ω * referenceProjector R hL s =
      if bohrDrop hL wX wZ a s = ω then referenceProjector R hL s else 0 := by
  rw [referenceFrequencyProjector_sum, Matrix.sum_mul, Finset.sum_filter, Finset.sum_eq_single s]
  · by_cases hw : bohrDrop hL wX wZ a s = ω <;> simp [hw, referenceProjector_mul]
  · intro t _ h
    by_cases hw : bohrDrop hL wX wZ a t = ω <;> simp [hw, referenceProjector_mul, h]
  · simp

omit [Fintype R] in
private theorem referenceFrequencyProjector_selfAdjoint (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (a : SingleFaceLabel L) (ω : ℝ) :
    (referenceFrequencyProjector R hL wX wZ a ω).conjTranspose =
      referenceFrequencyProjector R hL wX wZ a ω := by
  rw [referenceFrequencyProjector_sum, Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro s _
  simp [referenceProjector, Matrix.conjTranspose_kronecker, nativeSyndromeProjector_selfAdjoint]

private theorem referenceFrequencyProjector_idempotent (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (a : SingleFaceLabel L) (ω : ℝ) :
    referenceFrequencyProjector R hL wX wZ a ω * referenceFrequencyProjector R hL wX wZ a ω =
      referenceFrequencyProjector R hL wX wZ a ω := by
  nth_rw 2 [referenceFrequencyProjector_sum]
  rw [Matrix.mul_sum]
  simp_rw [frequency_mul_projector]
  rw [referenceFrequencyProjector_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [ite_eq_left (Finset.mem_filter.mp hs).2]

omit [Fintype R] in
theorem referenceCoupling_selfAdjoint (a : SingleFaceLabel L) :
    (referenceCoupling R a).conjTranspose = referenceCoupling R a := by
  simp [referenceCoupling, withReference_adjoint, nativeCouplingPauli_selfAdjoint]

theorem referenceCoupling_unitary (a : SingleFaceLabel L) :
    (referenceCoupling R a).conjTranspose * referenceCoupling R a = 1 := by
  rw [referenceCoupling_selfAdjoint, referenceCoupling, ← withReference_mul,
    nativeCouplingPauli_mul_self]
  exact Matrix.one_kronecker_one

theorem referenceProjector_mul_coupling (hL : 5 ≤ L) (a : SingleFaceLabel L)
    (s : Syndrome (L := L)) :
    referenceProjector R hL s * referenceCoupling R a =
      referenceCoupling R a * referenceProjector R hL (updateSyndrome hL a s) := by
  change withReference R (nativeSyndromeProjector hL s) * withReference R (nativeCouplingPauli a) =
    withReference R (nativeCouplingPauli a) * withReference R (nativeSyndromeProjector hL (updateSyndrome hL a s))
  rw [← withReference_mul, ← withReference_mul, nativeSyndromeProjector_mul_coupling]

private theorem withReference_jump (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (a : SingleFaceLabel L) (ω : ℝ) :
    withReference R (nativeDaviesJump hL wX wZ a ω) =
      aggregatedJump (referenceCoupling R a) (referenceFrequencyProjector R hL wX wZ a ω) := by
  unfold nativeDaviesJump referenceFrequencyProjector referenceCoupling aggregatedJump
  rw [withReference_mul]

private theorem dissipator_eq_frequency (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (a : SingleFaceLabel L) (ω : ℝ) (Y : RefOperator L R) :
    let S := referenceCoupling R a
    let Q := referenceFrequencyProjector R hL wX wZ a ω
    daviesDissipator (withReference R (nativeDaviesJump hL wX wZ a ω)) Y =
      S * (Q * Y * Q) * S.conjTranspose - (1 / 2 : ℂ) • (Q * Y + Y * Q) := by
  let S := referenceCoupling R a
  let Q := referenceFrequencyProjector R hL wX wZ a ω
  have hh : (aggregatedJump S Q).conjTranspose * aggregatedJump S Q = Q :=
    aggregatedJump_adjoint_mul S Q (referenceCoupling_unitary a)
      (referenceFrequencyProjector_selfAdjoint hL wX wZ a ω)
      (referenceFrequencyProjector_idempotent hL wX wZ a ω)
  change daviesDissipator (withReference R (nativeDaviesJump hL wX wZ a ω)) Y =
    S * (Q * Y * Q) * S.conjTranspose - (1 / 2 : ℂ) • (Q * Y + Y * Q)
  rw [withReference_jump, daviesDissipator, hh]
  simp only [aggregatedJump, Matrix.conjTranspose_mul,
    referenceFrequencyProjector_selfAdjoint, mul_assoc]
  rfl

private theorem referenceHamiltonian_scalar (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (HLS : NativeOperator L) (h : Syndrome (L := L) → ℝ)
    (hH : ∀ s, HLS * nativeSyndromeProjector hL s = (h s : ℂ) • nativeSyndromeProjector hL s ∧
      nativeSyndromeProjector hL s * HLS = (h s : ℂ) • nativeSyndromeProjector hL s)
    (s : Syndrome (L := L)) :
    let H := withReference R (nativeHamiltonian hL wX wZ + HLS)
    let e := (syndromeEnergy wX wZ s + h s : ℝ)
    H * referenceProjector R hL s = (e : ℂ) • referenceProjector R hL s ∧
      referenceProjector R hL s * H = (e : ℂ) • referenceProjector R hL s := by
  have hleft := nativeHamiltonian_mul_projector hL wX wZ s
  have hright := right_scalar_of_left (nativeHamiltonian_selfAdjoint hL wX wZ) hL s _ hleft
  dsimp only
  change (_ * withReference R (nativeSyndromeProjector hL s) = _) ∧
    (withReference R (nativeSyndromeProjector hL s) * _ = _)
  constructor
  · rw [← withReference_mul, Matrix.add_mul, hleft, (hH s).1, ← add_smul, map_smul,
      Complex.ofReal_add]
    rfl
  · rw [← withReference_mul, Matrix.mul_add, hright, (hH s).2, ← add_smul, map_smul,
      Complex.ofReal_add]
    rfl

private theorem dissipator_on_supportedBlock (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (a : SingleFaceLabel L) (ω : ℝ) (s t : Syndrome (L := L)) (Y : RefOperator L R)
    (hl : referenceProjector R hL s * Y = Y) (hr : Y * referenceProjector R hL t = Y) :
    daviesDissipator (withReference R (nativeDaviesJump hL wX wZ a ω)) Y =
      (if bohrDrop hL wX wZ a s = ω ∧ bohrDrop hL wX wZ a t = ω
        then referenceCoupling R a * Y * (referenceCoupling R a).conjTranspose else 0) -
      (1 / 2 : ℂ) • ((if bohrDrop hL wX wZ a s = ω then Y else 0) +
        (if bohrDrop hL wX wZ a t = ω then Y else 0)) := by
  let Q := referenceFrequencyProjector R hL wX wZ a ω
  let p := bohrDrop hL wX wZ a s = ω
  let q := bohrDrop hL wX wZ a t = ω
  have hql : Q * Y = if p then Y else 0 := calc
    Q * Y = (Q * referenceProjector R hL s) * Y := by rw [mul_assoc, hl]
    _ = _ := by
      rw [frequency_mul_projector]
      by_cases hp : p <;> simp [p] at hp <;> simp [p, hp, hl]
  have hqr : Y * Q = if q then Y else 0 := calc
    Y * Q = Y * (referenceProjector R hL t * Q) := by rw [← mul_assoc, hr]
    _ = _ := by
      rw [projector_mul_frequency]
      by_cases hq : q <;> simp [q] at hq <;> simp [q, hq, hr]
  have hq : Q * Y * Q = if p ∧ q then Y else 0 := by
    rw [hql]
    by_cases hp : p <;> simp [hp, hqr]
  change _ =
    (if p ∧ q then referenceCoupling R a * Y * (referenceCoupling R a).conjTranspose else 0) -
      (1 / 2 : ℂ) • ((if p then Y else 0) + (if q then Y else 0))
  rw [dissipator_eq_frequency]
  change referenceCoupling R a * (Q * Y * Q) * (referenceCoupling R a).conjTranspose -
    (1 / 2 : ℂ) • (Q * Y + Y * Q) = _
  rw [hq, hql, hqr]
  by_cases hpq : p ∧ q <;> simp [hpq]

private theorem weightedDissipator_on_supportedBlock (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (rate : SingleFaceLabel L → ℝ → ℝ) (a : SingleFaceLabel L)
    (s t : Syndrome (L := L)) (Y : RefOperator L R)
    (hl : referenceProjector R hL s * Y = Y) (hr : Y * referenceProjector R hL t = Y) :
    let ws := bohrDrop hL wX wZ a s
    let wt := bohrDrop hL wX wZ a t
    (∑ ω ∈ bohrFrequencies hL wX wZ a, (rate a ω : ℂ) •
      daviesDissipator (withReference R (nativeDaviesJump hL wX wZ a ω)) Y) =
      (if ws = wt then (rate a ws : ℂ) • (referenceCoupling R a * Y *
        (referenceCoupling R a).conjTranspose) else 0) -
      (((rate a ws + rate a wt) / 2 : ℝ) : ℂ) • Y := by
  let ws := bohrDrop hL wX wZ a s
  let wt := bohrDrop hL wX wZ a t
  let F := bohrFrequencies hL wX wZ a
  let V := referenceCoupling R a * Y * (referenceCoupling R a).conjTranspose
  have hit (u : Syndrome (L := L)) : bohrDrop hL wX wZ a u ∈ F :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have pick (z : ℝ) (hz : z ∈ F) (M : RefOperator L R) :
      ∑ ω ∈ F, (rate a ω : ℂ) • (if z = ω then M else 0) = (rate a z : ℂ) • M := by
    rw [Finset.sum_eq_single z]
    · simp
    · intro ω _ hω
      simp [Ne.symm hω]
    · exact fun hn => (hn hz).elim
  have jump : (∑ ω ∈ F, (rate a ω : ℂ) • (if ws = ω ∧ wt = ω then V else 0)) =
      if ws = wt then (rate a ws : ℂ) • V else 0 := by
    by_cases h : ws = wt
    · rw [ite_eq_left h]
      simpa only [h, and_self] using pick wt (hit t) V
    · rw [ite_eq_right h]
      apply Finset.sum_eq_zero
      intro ω _
      have hn : ¬ (ws = ω ∧ wt = ω) := fun hw => h (hw.1.trans hw.2.symm)
      simp [hn]
  have scale (r : ℝ) (A B : RefOperator L R) :
      (r : ℂ) • ((1 / 2 : ℂ) • (A + B)) =
        (1 / 2 : ℂ) • ((r : ℂ) • A + (r : ℂ) • B) := by
    rw [smul_comm (r : ℂ) (1 / 2 : ℂ), smul_add (r : ℂ)]
  dsimp only
  change _ = (if ws = wt then (rate a ws : ℂ) • V else 0) -
    (((rate a ws + rate a wt) / 2 : ℝ) : ℂ) • Y
  simp_rw [dissipator_on_supportedBlock hL wX wZ a _ s t Y hl hr, smul_sub, scale,
    Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_add_distrib]
  change ((∑ ω ∈ F, (rate a ω : ℂ) • (if ws = ω ∧ wt = ω then V else 0)) -
    (1 / 2 : ℂ) • ((∑ ω ∈ F, (rate a ω : ℂ) • (if ws = ω then Y else 0)) +
      (∑ ω ∈ F, (rate a ω : ℂ) • (if wt = ω then Y else 0)))) = _
  rw [jump, pick ws (hit s), pick wt (hit t), ← add_smul, smul_smul]
  push_cast
  ring_nf

/-- The right hand side of Eq. `ae:eq:block-action`, with block energies
and physical single-face couplings. -/
def syndromeBlockAction (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (h : Syndrome (L := L) → ℝ) (rate : SingleFaceLabel L → ℝ → ℝ)
    (s t : Syndrome (L := L)) (Y : RefOperator L R) : RefOperator L R :=
  let energy u := syndromeEnergy wX wZ u + h u
  (-Complex.I * ((energy s - energy t : ℝ) : ℂ)) • Y +
    ∑ a : SingleFaceLabel L,
      let ws := bohrDrop hL wX wZ a s
      let wt := bohrDrop hL wX wZ a t
      (if ws = wt then (rate a ws : ℂ) • (referenceCoupling R a * Y *
        (referenceCoupling R a).conjTranspose) else 0) -
        (((rate a ws + rate a wt) / 2 : ℝ) : ℂ) • Y

private theorem referenceDaviesGenerator_on_block (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (HLS : NativeOperator L) (h : Syndrome (L := L) → ℝ)
    (hH : ∀ s, HLS * nativeSyndromeProjector hL s = (h s : ℂ) • nativeSyndromeProjector hL s ∧
      nativeSyndromeProjector hL s * HLS = (h s : ℂ) • nativeSyndromeProjector hL s)
    (rate : SingleFaceLabel L → ℝ → ℝ) (s t : Syndrome (L := L)) (Y : RefOperator L R)
    (hl : referenceProjector R hL s * Y = Y) (hr : Y * referenceProjector R hL t = Y) :
    referenceDaviesGenerator hL wX wZ HLS rate Y =
      syndromeBlockAction hL wX wZ h rate s t Y := by
  let H := withReference R (nativeHamiltonian hL wX wZ + HLS)
  have hleft : H * Y = ((syndromeEnergy wX wZ s + h s : ℝ) : ℂ) • Y := calc
    H * Y = (H * referenceProjector R hL s) * Y := by rw [mul_assoc, hl]
    _ = _ := by rw [(referenceHamiltonian_scalar hL wX wZ HLS h hH s).1, Matrix.smul_mul, hl]
  have hright : Y * H = ((syndromeEnergy wX wZ t + h t : ℝ) : ℂ) • Y := calc
    Y * H = Y * (referenceProjector R hL t * H) := by rw [← mul_assoc, hr]
    _ = _ := by rw [(referenceHamiltonian_scalar hL wX wZ HLS h hH t).2, Matrix.mul_smul, hr]
  unfold referenceDaviesGenerator syndromeBlockAction
  dsimp only
  change (-Complex.I) • (H * Y - Y * H) + _ = _
  rw [hleft, hright, ← sub_smul, smul_smul, ← Complex.ofReal_sub]
  simp_rw [weightedDissipator_on_supportedBlock hL wX wZ rate _ s t Y hl hr]

private def sectorProjectionLinear (hL : 5 ≤ L) (δ : Syndrome (L := L)) :
    RefOperator L R →ₗ[ℂ] RefOperator L R where
  toFun := sectorProjection hL δ
  map_add' A B := by
    simp only [sectorProjection, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c A := by
    simp only [sectorProjection, RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

/-- Linear form of the generator, shared by the native and lifted operators. -/
def daviesLinear {n : Type*} [Fintype n] (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (H : Matrix n n ℂ) (jump : SingleFaceLabel L → ℝ → Matrix n n ℂ)
    (rate : SingleFaceLabel L → ℝ → ℝ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  (-Complex.I) • (LinearMap.mulLeft ℂ H - LinearMap.mulRight ℂ H) +
    ∑ a : SingleFaceLabel L, ∑ ω ∈ bohrFrequencies hL wX wZ a,
      let A := jump a ω
      let Q := A.conjTranspose * A
      (rate a ω : ℂ) • ((LinearMap.mulRight ℂ A.conjTranspose).comp (LinearMap.mulLeft ℂ A) -
        (1 / 2 : ℂ) • (LinearMap.mulLeft ℂ Q + LinearMap.mulRight ℂ Q))

def nativeDaviesLinear (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (HLS : NativeOperator L) (rate : SingleFaceLabel L → ℝ → ℝ) :
    NativeOperator L →ₗ[ℂ] NativeOperator L :=
  daviesLinear hL wX wZ (nativeHamiltonian hL wX wZ + HLS) (nativeDaviesJump hL wX wZ) rate

theorem nativeDaviesLinear_apply (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (HLS : NativeOperator L) (rate : SingleFaceLabel L → ℝ → ℝ) (Y : NativeOperator L) :
    nativeDaviesLinear hL wX wZ HLS rate Y = nativeDaviesGenerator hL wX wZ HLS rate Y := by
  simp [nativeDaviesLinear, daviesLinear, nativeDaviesGenerator, daviesDissipator,
    LinearMap.sum_apply, mul_assoc]

def referenceDaviesLinear (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (HLS : NativeOperator L) (rate : SingleFaceLabel L → ℝ → ℝ) :
    RefOperator L R →ₗ[ℂ] RefOperator L R :=
  daviesLinear hL wX wZ (withReference R (nativeHamiltonian hL wX wZ + HLS))
    (fun a ω => withReference R (nativeDaviesJump hL wX wZ a ω)) rate

theorem referenceDaviesLinear_apply (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (HLS : NativeOperator L) (rate : SingleFaceLabel L → ℝ → ℝ) (Y : RefOperator L R) :
    referenceDaviesLinear hL wX wZ HLS rate Y = referenceDaviesGenerator hL wX wZ HLS rate Y := by
  simp [referenceDaviesLinear, daviesLinear, referenceDaviesGenerator, daviesDissipator,
    LinearMap.sum_apply, mul_assoc]

theorem block_fixed (hL : 5 ≤ L) (s t : Syndrome (L := L)) (Y : RefOperator L R) :
    let A := referenceProjector R hL s
    let B := referenceProjector R hL t
    let Z := A * Y * B
    A * Z = Z ∧ Z * B = Z := by
  let A := referenceProjector R hL s
  let B := referenceProjector R hL t
  have ha : A * A = A := by
    change referenceProjector R hL s * referenceProjector R hL s = _
    rw [referenceProjector_mul, ite_eq_left rfl]
  have hb : B * B = B := by
    change referenceProjector R hL t * referenceProjector R hL t = _
    rw [referenceProjector_mul, ite_eq_left rfl]
  change A * (A * Y * B) = A * Y * B ∧ A * Y * B * B = A * Y * B
  exact ⟨calc
    A * (A * Y * B) = (A * A) * Y * B := by simp only [mul_assoc]
    _ = _ := by rw [ha],
    calc
      A * Y * B * B = (A * Y) * (B * B) := mul_assoc _ _ _
      _ = _ := by rw [hb]⟩

private theorem sectorProjection_supported (hL : 5 ≤ L) (δ s t : Syndrome (L := L))
    (Y : RefOperator L R)
    (hl : referenceProjector R hL s * Y = Y) (hr : Y * referenceProjector R hL t = Y) :
    sectorProjection hL δ Y = if t = addSyndromes s δ then Y else 0 := by
  have left (u : Syndrome (L := L)) :
      referenceProjector R hL u * Y = if u = s then Y else 0 := calc
    referenceProjector R hL u * Y = (referenceProjector R hL u * referenceProjector R hL s) * Y := by
      rw [mul_assoc, hl]
    _ = _ := by
      rw [referenceProjector_mul]
      by_cases h : u = s
      · subst u; simp [hl]
      · simp [h]
  have right (v : Syndrome (L := L)) :
      Y * referenceProjector R hL v = if t = v then Y else 0 := calc
    Y * referenceProjector R hL v = Y * (referenceProjector R hL t * referenceProjector R hL v) := by
      rw [← mul_assoc, hr]
    _ = _ := by
      rw [referenceProjector_mul]
      by_cases h : t = v
      · subst v; simp [hr]
      · simp [h]
  unfold sectorProjection
  rw [Finset.sum_eq_single s]
  · rw [hl, right]
  · intro u _ h
    rw [left, ite_eq_right h, zero_mul]
  · simp

theorem update_preserves_difference (hL : 5 ≤ L) (a : SingleFaceLabel L)
    (s δ : Syndrome (L := L)) :
    updateSyndrome hL a (addSyndromes s δ) =
      addSyndromes (updateSyndrome hL a s) δ := by
  apply Subtype.ext
  exact add_right_comm s.val δ.val (singleFaceSyndromeDelta hL a)

theorem coupling_block_supported (hL : 5 ≤ L) (a : SingleFaceLabel L)
    (s t : Syndrome (L := L)) (Y : RefOperator L R)
    (hl : referenceProjector R hL s * Y = Y) (hr : Y * referenceProjector R hL t = Y) :
    let S := referenceCoupling R a
    let Z := S * Y * S.conjTranspose
    referenceProjector R hL (updateSyndrome hL a s) * Z = Z ∧
      Z * referenceProjector R hL (updateSyndrome hL a t) = Z := by
  let S := referenceCoupling R a
  change referenceProjector R hL (updateSyndrome hL a s) * (S * Y * S.conjTranspose) =
    S * Y * S.conjTranspose ∧
    S * Y * S.conjTranspose * referenceProjector R hL (updateSyndrome hL a t) =
      S * Y * S.conjTranspose
  have hs : referenceProjector R hL (updateSyndrome hL a s) * S =
      S * referenceProjector R hL s := by
    simpa only [S, updateSyndrome_involutive] using
      (referenceProjector_mul_coupling (R := R) hL a (updateSyndrome hL a s))
  have ht : S.conjTranspose * referenceProjector R hL (updateSyndrome hL a t) =
      referenceProjector R hL t * S.conjTranspose := by
    simpa only [S, referenceCoupling_selfAdjoint] using (referenceProjector_mul_coupling (R := R) hL a t).symm
  constructor
  · rw [← mul_assoc _ (S * Y), ← mul_assoc _ S, hs, mul_assoc S, hl]
  · rw [mul_assoc (S * Y), ht, ← mul_assoc (S * Y), mul_assoc S Y, hr]

private theorem sectorProjection_blockAction (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (h : Syndrome (L := L) → ℝ) (rate : SingleFaceLabel L → ℝ → ℝ)
    (δ s t : Syndrome (L := L)) (Y : RefOperator L R)
    (hl : referenceProjector R hL s * Y = Y) (hr : Y * referenceProjector R hL t = Y) :
    sectorProjection hL δ (syndromeBlockAction hL wX wZ h rate s t Y) =
      if t = addSyndromes s δ then syndromeBlockAction hL wX wZ h rate s t Y else 0 := by
  let P := sectorProjectionLinear (R := R) hL δ
  have hy : P Y = if t = addSyndromes s δ then Y else 0 :=
    sectorProjection_supported hL δ s t Y hl hr
  have hj (a : SingleFaceLabel L) (c : ℂ) (b : Prop) [Decidable b] :
      P (if b then c • (referenceCoupling R a * Y * (referenceCoupling R a).conjTranspose) else 0) =
        if t = addSyndromes s δ then
          (if b then c • (referenceCoupling R a * Y * (referenceCoupling R a).conjTranspose) else 0) else 0 := by
    let Z := referenceCoupling R a * Y * (referenceCoupling R a).conjTranspose
    have hz := coupling_block_supported hL a s t Y hl hr
    have hp : P Z = if t = addSyndromes s δ then Z else 0 := by
      have hi : Function.Involutive (updateSyndrome hL a) := updateSyndrome_involutive hL a
      have he : updateSyndrome hL a t = addSyndromes (updateSyndrome hL a s) δ ↔
          t = addSyndromes s δ := by
        rw [← update_preserves_difference, hi.injective.eq_iff]
      change sectorProjection hL δ Z = _
      rw [sectorProjection_supported hL δ (updateSyndrome hL a s) (updateSyndrome hL a t) Z hz.1 hz.2]
      simp only [he]
    change P (if b then c • Z else 0) = if t = addSyndromes s δ then (if b then c • Z else 0) else 0
    by_cases hb : b <;> by_cases ht : t = addSyndromes s δ <;> simp [hb, ht, hp]
  change P (syndromeBlockAction hL wX wZ h rate s t Y) = _
  unfold syndromeBlockAction
  simp only [map_add, map_sub, map_sum, map_smul]
  simp_rw [hy, hj]
  by_cases ht : t = addSyndromes s δ <;> simp [ht]

/-- Fourth identity in G.6(a) for the actual complete-frequency generator. -/
theorem referenceDaviesGenerator_commutes_sector (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (HLS : NativeOperator L) (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLS.conjTranspose = HLS)
    (rate : SingleFaceLabel L → ℝ → ℝ) (δ : Syndrome (L := L)) (Y : RefOperator L R) :
    sectorProjection hL δ (referenceDaviesGenerator hL wX wZ HLS rate Y) =
      referenceDaviesGenerator hL wX wZ HLS rate (sectorProjection hL δ Y) := by
  obtain ⟨h, hh⟩ := nativeLambShift_scalar hL HLS ha hs
  let P := sectorProjectionLinear (R := R) hL δ
  let D := referenceDaviesLinear (R := R) hL wX wZ HLS rate
  have applyD (A : RefOperator L R) : D A = referenceDaviesGenerator hL wX wZ HLS rate A :=
    referenceDaviesLinear_apply hL wX wZ HLS rate A
  have localBlock (s t : Syndrome (L := L)) (Z : RefOperator L R)
      (hl : referenceProjector R hL s * Z = Z) (hr : Z * referenceProjector R hL t = Z) :
      P (D Z) = D (P Z) := by
    have hZ : P Z = if t = addSyndromes s δ then Z else 0 :=
      sectorProjection_supported hL δ s t Z hl hr
    have hD : D Z = syndromeBlockAction hL wX wZ h rate s t Z :=
      (applyD Z).trans (referenceDaviesGenerator_on_block hL wX wZ HLS h hh rate s t Z hl hr)
    have hP : P (syndromeBlockAction hL wX wZ h rate s t Z) =
        if t = addSyndromes s δ then syndromeBlockAction hL wX wZ h rate s t Z else 0 :=
      sectorProjection_blockAction hL wX wZ h rate δ s t Z hl hr
    rw [hZ, hD, hP]
    by_cases hm : t = addSyndromes s δ
    · simp [hm, hD]
    · simp [hm]
  have resolution : (∑ s : Syndrome (L := L), ∑ t : Syndrome (L := L),
      referenceProjector R hL s * Y * referenceProjector R hL t) = Y := by
    simp_rw [← Matrix.mul_sum, referenceProjectors_complete, Matrix.mul_one,
      ← Matrix.sum_mul, referenceProjectors_complete, Matrix.one_mul]
  rw [← applyD Y, ← applyD (sectorProjection hL δ Y)]
  change P (D Y) = D (P Y)
  rw [← resolution]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  exact localBlock s t _ (block_fixed hL s t Y).1 (block_fixed hL s t Y).2

/-- Proposition G.4, `ae:prop:reduction`. The physical pinching commutes with
the complete-frequency Davies generator, and the block formula uses the real
eigenvalues of the allowed Hermitian stabilizer-algebra shift. -/
theorem daviesBlockReduction (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (HLS : NativeOperator L) (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLS.conjTranspose = HLS)
    (rate : SingleFaceLabel L → ℝ → ℝ) :
    ∃ h : Syndrome (L := L) → ℝ,
      (∀ s, HLS * nativeSyndromeProjector hL s = (h s : ℂ) • nativeSyndromeProjector hL s) ∧
      (∀ s t (Y : RefOperator L R),
        referenceProjector R hL s * Y * referenceProjector R hL t = Y →
        referenceDaviesGenerator hL wX wZ HLS rate Y = syndromeBlockAction hL wX wZ h rate s t Y) ∧
      (∀ Y : RefOperator L R, syndromePinching hL (referenceDaviesGenerator hL wX wZ HLS rate Y) =
        referenceDaviesGenerator hL wX wZ HLS rate (syndromePinching hL Y)) := by
  obtain ⟨h, hh⟩ := nativeLambShift_scalar hL HLS ha hs
  refine ⟨h, fun s => (hh s).1, ?_, ?_⟩
  · intro s t Y hY
    have hp := block_fixed hL s t Y
    dsimp only at hp
    rw [hY] at hp
    exact referenceDaviesGenerator_on_block hL wX wZ HLS h hh rate s t Y hp.1 hp.2
  · intro Y
    simpa only [sectorProjection_zero] using
      referenceDaviesGenerator_commutes_sector hL wX wZ HLS ha hs rate zeroSyndrome Y

end
end PaperA.NativeDavies
-/
-- P1 END PaperA.NativeDavies
