module

public import PaperA.NativeSyndromeCount
public import PaperA.SyndromeCoherence

/-!
# G.10 · Syndrome-coherence decay

Paper label: ae:thm:coherence.

Checked Lean declarations:
- `PaperA.SyndromeCoherence.coherenceDecay`
- `PaperA.NativeSyndromeCount.nativeSyndrome_card`

The following Lean source blocks belong to this result. The build restores each
block to its original module so that shared imports and private declarations
retain their original scope.
-/

-- P1 SOURCE PaperA.NativeCSSChains block
/-
module
public import PaperA.NativeCheckActions
public import PaperA.TorusHomology

/-! In dual cubical coordinates, the native Z-check parities are the boundary
of a bit configuration and the native X-check translations are cube boundaries. -/

@[expose] public section
namespace PaperA.NativeCSSChains

noncomputable section
open scoped BigOperators Classical Matrix
open PaperA.Cubical PaperA.Cubical.Grid
open PaperA.NativePauli PaperA.NativePauliProducts PaperA.NativeChecks
open PaperA.NativeCheckActions PaperA.ThermalDynamics

variable {L : ℕ} [NeZero L]

/-- A physical bit label written as a two-cell in dual coordinates. -/
def dualFaceWord (hL : 5 ≤ L) (p : PhysicalFace (L := L)) : Word L 4 :=
  faceKey ((dualToPhysicalFace hL).symm p).val

private theorem dualFaceWord_degree (hL : 5 ≤ L) (p : PhysicalFace (L := L)) :
    degree (dualFaceWord hL p) = 2 := by
  let q := (dualToPhysicalFace hL).symm p
  have hs := word_shape hL {q.val.first, q.val.second} q.val.shape (by
    simpa [legal, legalFace] using q.property)
  change degree (faceKey q.val) = 2
  rw [degree_dirs, faceKey, hs.1]
  simp [q.val.ordered.ne]

private theorem dualFaceWord_injective (hL : 5 ≤ L) :
    Function.Injective (dualFaceWord (L := L) hL) := by
  intro p q h
  apply (dualToPhysicalFace hL).symm.injective
  exact Subtype.ext (faceKey_injective hL
    ((dualToPhysicalFace hL).symm p).property ((dualToPhysicalFace hL).symm q).property h)

private theorem exists_dualFaceWord (hL : 5 ≤ L) {w : Word L 4} (hw : degree w = 2) :
    ∃ p : PhysicalFace (L := L), dualFaceWord hL p = w := by
  obtain ⟨q, hq, he⟩ := every_face hL w hw
  refine ⟨(dualToPhysicalFace hL) ⟨q, hq⟩, ?_⟩
  simpa only [dualFaceWord, Equiv.symm_apply_apply] using he

private theorem twoChains_ext (hL : 5 ≤ L) {a b : Chain (Word L 4)}
    (ha : a ∈ grade 2) (hb : b ∈ grade 2)
    (h : ∀ p : PhysicalFace (L := L), a (dualFaceWord hL p) = b (dualFaceWord hL p)) : a = b := by
  apply Finsupp.ext
  intro w
  by_cases hw : degree w = 2
  · obtain ⟨p, rfl⟩ := exists_dualFaceWord hL hw
    exact h p
  · have hza : a w = 0 := Finsupp.notMem_support_iff.mp (fun hwa => hw (ha hwa))
    have hzb : b w = 0 := Finsupp.notMem_support_iff.mp (fun hwb => hw (hb hwb))
    exact hza.trans hzb.symm

private theorem faceWord_sum_grade (hL : 5 ≤ L) (S : Finset (PhysicalFace (L := L)))
    (a : PhysicalFace (L := L) → ZMod 2) :
    (∑ p ∈ S, a p • atom (dualFaceWord hL p)) ∈ grade 2 := by
  apply Submodule.sum_mem
  intro p _
  apply Submodule.smul_mem
  simpa only [dualFaceWord_degree hL p] using grade_atom (dualFaceWord hL p)

private theorem faceWord_sum_coeff (hL : 5 ≤ L) (S : Finset (PhysicalFace (L := L)))
    (a : PhysicalFace (L := L) → ZMod 2) (p : PhysicalFace (L := L)) :
    (∑ q ∈ S, a q • atom (dualFaceWord hL q)) (dualFaceWord hL p) =
      if p ∈ S then a p else 0 := by
  rw [Finset.sum_apply']
  simp only [Finsupp.smul_apply, smul_eq_mul]
  by_cases hp : p ∈ S
  · rw [ite_eq_left hp, Finset.sum_eq_single p]
    · simp [atom]
    · intro q _ hne
      simp [atom, (dualFaceWord_injective hL).ne hne]
    · exact fun h => (h hp).elim
  · rw [ite_eq_right hp]
    apply Finset.sum_eq_zero
    intro q hq
    have hne : q ≠ p := fun he => hp (he ▸ hq)
    simp [atom, (dualFaceWord_injective hL).ne hne]

/-- The occupied physical faces with their dual cubical labels. -/
def dualConfigChain (hL : 5 ≤ L) (b : PhysicalConfig (L := L)) : Chain (Word L 4) :=
  ∑ p, bitCoefficient (b p) • atom (dualFaceWord hL p)

theorem dualConfigChain_grade (hL : 5 ≤ L) (b : PhysicalConfig (L := L)) :
    dualConfigChain hL b ∈ grade 2 := faceWord_sum_grade hL Finset.univ _

@[simp] theorem dualConfigChain_coeff (hL : 5 ≤ L) (b : PhysicalConfig (L := L))
    (p : PhysicalFace (L := L)) : dualConfigChain hL b (dualFaceWord hL p) = bitCoefficient (b p) := by
  simpa only [dualConfigChain, Finset.mem_univ, ite_true] using
    faceWord_sum_coeff hL Finset.univ (fun q => bitCoefficient (b q)) p

theorem dualConfigChain_injective (hL : 5 ≤ L) :
    Function.Injective (dualConfigChain (L := L) hL) := by
  intro b b' h
  funext p
  have he := congrArg (fun c : Chain (Word L 4) => c (dualFaceWord hL p)) h
  rw [dualConfigChain_coeff, dualConfigChain_coeff] at he
  cases hp : b p <;> cases hp' : b' p <;> simp [hp, hp', bitCoefficient] at he ⊢

theorem dualConfigChain_surjective_on_grade (hL : 5 ≤ L) {c : Chain (Word L 4)} (hc : c ∈ grade 2) :
    ∃ b : PhysicalConfig (L := L), dualConfigChain hL b = c := by
  let b : PhysicalConfig (L := L) := fun p => decide (c (dualFaceWord hL p) = 1)
  refine ⟨b, twoChains_ext hL (dualConfigChain_grade hL b) hc ?_⟩
  intro p
  rw [dualConfigChain_coeff]
  exact bitCoefficient_decide _

private theorem dualConfigChain_toggle (hL : 5 ≤ L) (S : Finset (PhysicalFace (L := L)))
    (b : PhysicalConfig (L := L)) :
    dualConfigChain hL (toggleFaces S b) =
      dualConfigChain hL b + ∑ p ∈ S, (1 : ZMod 2) • atom (dualFaceWord hL p) := by
  apply twoChains_ext hL (dualConfigChain_grade hL _)
    (Submodule.add_mem _ (dualConfigChain_grade hL b) (faceWord_sum_grade hL S _))
  intro p
  rw [Finsupp.add_apply, dualConfigChain_coeff, dualConfigChain_coeff, faceWord_sum_coeff]
  rw [show toggleFaces S b p = Bool.xor (b p) (decide (p ∈ S)) by rfl, bitCoefficient_xor]
  by_cases h : p ∈ S <;> simp [bitCoefficient, h]

private theorem recode_boundaryFace_coeff (hL : 5 ≤ L) (e : Edge (Fin L)) (he : legalEdge e)
    (p : PhysicalFace (L := L)) :
    recode edgeKey (boundaryFace p.val) (edgeKey e) = boundaryFace p.val e :=
  Finsupp.mapDomain_apply' {a | legalEdge a} _ (fun _ h => boundary_legal p.property _ h)
    (fun _ ha _ hb hab => key_injective hL ha hb hab) he

private theorem boundaryFace_coeff (p : PhysicalFace (L := L)) (e : Edge (Fin L)) :
    boundaryFace p.val e = if e ∈ (boundaryFace p.val).support then 1 else 0 := by
  by_cases h : e ∈ (boundaryFace p.val).support
  · rw [ite_eq_left h]
    exact zmod_two_eq_one_of_ne_zero _ (Finsupp.mem_support_iff.mp h)
  · rw [ite_eq_right h]
    exact Finsupp.notMem_support_iff.mp h

private theorem zSupport_boundary_coeff (hL : 5 ≤ L) (e : Edge (Fin L)) (he : legalEdge e)
    (p : PhysicalFace (L := L)) :
    d 4 (atom (dualFaceWord hL p)) (edgeKey e) = if p ∈ dualEdgeZSupport e then 1 else 0 := by
  let q := (dualToPhysicalFace hL).symm p
  have hq : p ∈ dualEdgeZSupport e ↔ e ∈ (boundaryFace q.val).support :=
    mem_dualEdgeZSupport_iff hL e he p
  change d 4 (atom (faceKey q.val)) (edgeKey e) = _
  rw [d_faceKey q.property, recode_boundaryFace_coeff hL e he q, boundaryFace_coeff]
  simp [hq]

/-- The phase parity of a native Z check is the edge coefficient in the
boundary of the dual configuration chain. -/
theorem zSupport_parity_eq_boundary (hL : 5 ≤ L) (e : Edge (Fin L)) (he : legalEdge e)
    (b : PhysicalConfig (L := L)) :
    (∑ p ∈ dualEdgeZSupport e, bitCoefficient (b p)) =
      d 4 (dualConfigChain hL b) (edgeKey e) := by
  simp only [dualConfigChain, map_sum, map_smul, Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul,
    zSupport_boundary_coeff hL e he]
  have hs : Finset.univ.filter (fun p => p ∈ dualEdgeZSupport e) = dualEdgeZSupport e := by
    ext p
    simp
  rw [← hs, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : p ∈ dualEdgeZSupport e <;> simp [h]

theorem exists_legal_edgeKey (hL : 5 ≤ L) (w : Word L 4) (hw : degree w = 1) :
    ∃ e : Edge (Fin L), legalEdge e ∧ edgeKey e = w := by
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp ((degree_dirs w).symm.trans hw)
  let e : Edge (Fin L) := ⟨i, cellShape (· ∈ ({i} : Finset Axis)) (baseOf w)⟩
  refine ⟨e, ?_, ?_⟩
  · simpa [e, legalEdge, legal] using (legal_realize hL (· ∈ ({i} : Finset Axis)) (baseOf w))
  · change word {i} _ = w
    rw [word_realize hL, ← hi, native_word]

theorem dualConfigChain_cycle_iff (hL : 5 ≤ L) (b : PhysicalConfig (L := L)) :
    d 4 (dualConfigChain hL b) = 0 ↔ ∀ e : Edge (Fin L), legalEdge e →
      (∑ p ∈ dualEdgeZSupport e, bitCoefficient (b p)) = 0 := by
  constructor
  · intro h e he
    rw [zSupport_parity_eq_boundary hL e he, h, Finsupp.zero_apply]
  · intro h
    apply Finsupp.ext
    intro w
    by_cases hw : w ∈ (d 4 (dualConfigChain hL b)).support
    · have hg := d_grade (q := 1) (dualConfigChain_grade hL b)
      obtain ⟨e, he, rfl⟩ := exists_legal_edgeKey hL w (hg hw)
      rw [← zSupport_parity_eq_boundary hL e he, h e he, Finsupp.zero_apply]
    · simpa only [Finsupp.zero_apply] using Finsupp.notMem_support_iff.mp hw

/-- The dual cube corresponding to a primal X-edge. -/
def xCheckDualCubeWord (e : Edge (Fin L)) : Word L 4 :=
  tileMap undoTile (edgeKey e)

theorem xCheckDualCubeWord_degree (hL : 5 ≤ L) (e : Edge (Fin L)) (he : legalEdge e) :
    degree (xCheckDualCubeWord e) = 3 := by
  have h := dual_degree (xCheckDualCubeWord e)
  rw [show tileMap dualTile (xCheckDualCubeWord e) = edgeKey e from dual_undo_word _,
    edgeKey_degree_one hL e he] at h
  omega

theorem exists_xCheckDualCubeWord (hL : 5 ≤ L) (w : Word L 4) (hw : degree w = 3) :
    ∃ e : Edge (Fin L), legalEdge e ∧ xCheckDualCubeWord e = w := by
  have hg := dual_degree w
  obtain ⟨e, he, heq⟩ := exists_legal_edgeKey hL (tileMap dualTile w) (by omega)
  exact ⟨e, he, by rw [xCheckDualCubeWord, heq, undo_word]⟩

theorem xSupport_coeff (hL : 5 ≤ L) (e : Edge (Fin L)) (he : legalEdge e)
    (p : PhysicalFace (L := L)) :
    d 4 (atom (xCheckDualCubeWord e)) (dualFaceWord hL p) =
      if p ∈ primalEdgeXSupport e then 1 else 0 := by
  have hinj : Function.Injective (tileMap (L := L) dualTile (n := 4)) :=
    Function.LeftInverse.injective (fun w => undo_word w)
  let q := (dualToPhysicalFace hL).symm p
  have hp : dualFace hL q.val = p.val :=
    congrArg Subtype.val ((dualToPhysicalFace hL).apply_symm_apply p)
  have hkey : tileMap dualTile (dualFaceWord hL p) = faceKey p.val := by
    change tileMap dualTile (faceKey q.val) = faceKey p.val
    rw [← (dualFace_spec hL q.property).2, hp]
  have ha : dualChain 4 (atom (xCheckDualCubeWord e)) = atom (edgeKey e) := by
    simp [dualChain, xCheckDualCubeWord, dual_undo_word]
  calc
    d 4 (atom (xCheckDualCubeWord e)) (dualFaceWord hL p) =
        dualChain 4 (d 4 (atom (xCheckDualCubeWord e))) (tileMap dualTile (dualFaceWord hL p)) :=
      (Finsupp.mapDomain_apply_of_injective hinj _ _).symm
    _ = (coboundary 4 (atom (edgeKey e))) (faceKey p.val) := by rw [hkey, dual_boundary, ha]
    _ = if p ∈ primalEdgeXSupport e then 1 else 0 := by
      rw [coboundary_edge_face_coefficient e p.val p.property, recode_boundaryFace_coeff hL e he p,
        boundaryFace_coeff]
      simp [primalEdgeXSupport]

/-- Toggling the support of an X check adds precisely the boundary of its
dual cube to the physical configuration written in dual coordinates. -/
theorem dualConfigChain_toggle_xCheck (hL : 5 ≤ L) (e : Edge (Fin L)) (he : legalEdge e)
    (b : PhysicalConfig (L := L)) :
    dualConfigChain hL (toggleFaces (primalEdgeXSupport e) b) =
      dualConfigChain hL b + d 4 (atom (xCheckDualCubeWord e)) := by
  rw [dualConfigChain_toggle]
  congr 1
  have hgrade : atom (xCheckDualCubeWord e) ∈ grade 3 := by
    simpa only [xCheckDualCubeWord_degree hL e he] using grade_atom (xCheckDualCubeWord e)
  apply twoChains_ext hL (faceWord_sum_grade hL _ _) (d_grade hgrade)
  intro p
  rw [faceWord_sum_coeff, xSupport_coeff hL e he]

/-- The phase-free label of a native X check is the boundary of its
dual-coordinate cube. -/
theorem xCheck_support_eq_boundary (hL : 5 ≤ L) (e : Edge (Fin L)) (he : legalEdge e) :
    (∑ p ∈ primalEdgeXSupport e, atom (dualFaceWord hL p)) =
      d 4 (atom (xCheckDualCubeWord e)) := by
  have hg : atom (xCheckDualCubeWord e) ∈ grade 3 := by
    simpa only [xCheckDualCubeWord_degree hL e he] using grade_atom (xCheckDualCubeWord e)
  have h := faceWord_sum_grade hL (primalEdgeXSupport e) (fun _ => 1)
  apply twoChains_ext hL (by simpa only [one_smul] using h) (d_grade hg)
  intro p
  simpa only [one_smul] using
    (faceWord_sum_coeff hL (primalEdgeXSupport e) (fun _ => 1) p).trans
      (xSupport_coeff hL e he p).symm

end
end PaperA.NativeCSSChains
-/
-- P1 END PaperA.NativeCSSChains

-- P1 SOURCE PaperA.NativeCheckActions block
/-
module
public import PaperA.NativeCheckAlgebra

/-! The action of the actual native check matrices on computational-basis
amplitudes. -/

@[expose] public section
namespace PaperA.NativeCheckActions

noncomputable section
open scoped BigOperators Classical Matrix
open PaperA.NativePauli PaperA.NativePauliProducts PaperA.NativeChecks PaperA.NativeCheckAlgebra

variable {L : ℕ} [NeZero L]

/-- Read an occupied-face bit as a binary chain coefficient. -/
def bitCoefficient (b : Bool) : ZMod 2 := if b then 1 else 0

theorem bitCoefficient_decide (a : ZMod 2) : bitCoefficient (decide (a = 1)) = a := by
  by_cases h : a = 0
  · simp [h, bitCoefficient]
  · simp [zmod_two_eq_one_of_ne_zero a h, bitCoefficient]

theorem bitCoefficient_xor (a b : Bool) :
    bitCoefficient (Bool.xor a b) = bitCoefficient a + bitCoefficient b := by
  cases a <;> cases b <;> decide

/-- The Pauli sign associated with a parity coefficient. -/
def coefficientSign (a : ZMod 2) : ℂ := pauliSign (decide (a = 1))

theorem coefficientSign_add (a b : ZMod 2) :
    coefficientSign (a + b) = coefficientSign a * coefficientSign b := by
  unfold coefficientSign
  rw [zmod2_decide_add_eq_one]
  cases decide (a = 1) <;> cases decide (b = 1) <;> simp [pauliSign]

@[simp] theorem coefficientSign_zero : coefficientSign 0 = 1 := by
  simp [coefficientSign, pauliSign]

@[simp] theorem coefficientSign_one : coefficientSign 1 = -1 := by
  simp [coefficientSign, pauliSign]

theorem coefficientSign_bit (b : Bool) : coefficientSign (bitCoefficient b) = pauliSign b := by
  cases b <;> simp [bitCoefficient, pauliSign]

/-- Toggle exactly the faces in a finite support. -/
def toggleFaces (S : Finset (PhysicalFace (L := L))) (b : PhysicalConfig (L := L)) :
    PhysicalConfig (L := L) := fun p => Bool.xor (b p) (decide (p ∈ S))

private theorem toggleFaces_insert (p : PhysicalFace (L := L))
    (S : Finset (PhysicalFace (L := L))) (hp : p ∉ S) (b : PhysicalConfig (L := L)) :
    toggleFaces (insert p S) b = toggleFaces S (flipAt p b) := by
  funext q
  by_cases h : q = p
  · subst q
    cases hb : b p <;> simp [toggleFaces, hp, flipAt_apply_same, hb]
  · simp [toggleFaces, h, flipAt_apply_ne p q h]

private theorem pauliX_mulVec_apply (p : PhysicalFace (L := L))
    (v : PhysicalConfig (L := L) → ℂ) (b : PhysicalConfig (L := L)) :
    (pauliX p *ᵥ v) b = v (flipAt p b) := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (flipAt p b)]
  · simp [pauliX, flipAt_involutive]
  · intro q _ h
    have he : b ≠ flipAt p q := by
      intro he
      exact h (by simpa only [flipAt_involutive] using (congrArg (flipAt p) he).symm)
    simp [pauliX, he]
  · simp

private theorem pauliZ_mulVec_apply (p : PhysicalFace (L := L))
    (v : PhysicalConfig (L := L) → ℂ) (b : PhysicalConfig (L := L)) :
    (pauliZ p *ᵥ v) b = pauliSign (b p) * v b := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single b]
  · simp [pauliZ]
  · intro q _ h
    simp [pauliZ, Ne.symm h]
  · simp

/-- Each X-product pulls an amplitude back along the matching bit toggle. -/
theorem xProduct_mulVec_apply (S : Finset (PhysicalFace (L := L)))
    (v : PhysicalConfig (L := L) → ℂ) (b : PhysicalConfig (L := L)) :
    (xProduct S *ᵥ v) b = v (toggleFaces S b) := by
  induction S using Finset.induction_on generalizing b with
  | empty =>
    rw [xProduct_empty, Matrix.one_mulVec, show toggleFaces ∅ b = b by
      funext p
      simp [toggleFaces]]
  | @insert p S hp ih =>
    rw [xProduct_insert p S hp, ← Matrix.mulVec_mulVec, pauliX_mulVec_apply,
      ih, toggleFaces_insert p S hp b]

/-- Each Z-product multiplies an amplitude by the parity of the occupied
faces in its support. -/
theorem zProduct_mulVec_apply (S : Finset (PhysicalFace (L := L)))
    (v : PhysicalConfig (L := L) → ℂ) (b : PhysicalConfig (L := L)) :
    (zProduct S *ᵥ v) b = coefficientSign (∑ p ∈ S, bitCoefficient (b p)) * v b := by
  induction S using Finset.induction_on with
  | empty => simp [Matrix.one_mulVec]
  | @insert p S hp ih =>
    rw [zProduct_insert p S hp, ← Matrix.mulVec_mulVec, pauliZ_mulVec_apply, ih,
      Finset.sum_insert hp, coefficientSign_add, coefficientSign_bit, mul_assoc]

end
end PaperA.NativeCheckActions
-/
-- P1 END PaperA.NativeCheckActions

-- P1 SOURCE PaperA.NativeSyndromeCount block
/-
module

public import PaperA.NativeCodeSpace
public import PaperA.NativeSyndromeResolution
public import Mathlib.LinearAlgebra.Trace

/-! The exact number of legal syndromes from the complete rank-64 resolution. -/

@[expose] public section
namespace PaperA.NativeSyndromeCount
noncomputable section

open scoped BigOperators Classical Matrix
open PaperA.NativePauli PaperA.NativeCheckAlgebra PaperA.NativeCodeSpace
open PaperA.NativeSyndromeResolution PaperA.ThermalFrame

variable {L : ℕ} [NeZero L]

theorem nativeSyndromeProjector_trace (hL : 5 ≤ L) (s : Syndrome (L := L)) :
    Matrix.trace (nativeSyndromeProjector hL s) = 64 := by
  let P := nativeSyndromeProjector hL s
  have hP : IsIdempotentElem P.mulVecLin := by
    change P.mulVecLin.comp P.mulVecLin = P.mulVecLin
    rw [← Matrix.mulVecLin_mul, nativeSyndromeProjector_mul_self hL s]
  have htrace := LinearMap.IsProj.trace ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr hP)
  have hrank : Module.finrank ℂ (LinearMap.range P.mulVecLin) = 64 :=
    nativeSyndromeProjector_rank64 hL s
  rw [hrank] at htrace
  change LinearMap.trace ℂ _ P.toLin' = _ at htrace
  simpa only [Matrix.trace_toLin'_eq, Nat.cast_ofNat] using htrace

/-- Every syndrome block has dimension $2^6$, and the blocks exhaust the
$2^{6L^4}$-dimensional physical space. -/
theorem nativeSyndrome_card (hL : 5 ≤ L) :
    Fintype.card (Syndrome (L := L)) = 2 ^ (6 * L ^ 4 - 6) := by
  have he := congrArg Matrix.trace (nativeSyndromeProjectors_complete hL)
  simp only [Matrix.trace_sum, nativeSyndromeProjector_trace hL, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, Matrix.trace_one, physicalConfig_card hL] at he
  have hdim : Fintype.card (Syndrome (L := L)) * 64 = 2 ^ (6 * L ^ 4) := by
    exact_mod_cast he
  have hp : 6 ≤ 6 * L ^ 4 := by
    have hpos : 1 ≤ L ^ 4 := Nat.one_le_pow _ _ (by omega)
    omega
  have hfactor : (2 : ℕ) ^ (6 * L ^ 4 - 6) * 64 = 2 ^ (6 * L ^ 4) := by
    change 2 ^ (6 * L ^ 4 - 6) * 2 ^ 6 = _
    rw [← pow_add, Nat.sub_add_cancel hp]
  exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 64) (hdim.trans hfactor.symm)

end
end PaperA.NativeSyndromeCount
-/
-- P1 END PaperA.NativeSyndromeCount

-- P1 SOURCE PaperA.PairChainSurvival block
/-
module

public import PaperA.PairChain
public import PaperA.PairSurvivalModel
public import PaperA.SurvivalGeometry

/-! Constants and propagation of a one-step bound for the survival in G.9. -/

@[expose] public section
namespace PaperA.PairChainSurvival
noncomputable section

open scoped BigOperators Classical Matrix Matrix.Norms.Operator Nat
open PaperA.FiniteChainEvolution PaperA.LocalAgreement PaperA.PairChain PaperA.ThermalFrame
open PaperA.FiniteChainExit PaperA.SurvivalGeometry PaperA.ThermalDynamics
open PaperA.FiniteChainEntrance

variable {L : ℕ} [NeZero L]

theorem survival_eq_evolve (hL : 5 ≤ L) (w γ : ℝ) (δ : Syndrome (L := L))
    (t : ℝ) (s : Syndrome (L := L)) :
    survival hL w γ δ t s = evolve (killedGenerator hL w γ δ) t (fun _ => 1) s := by
  simp [survival, evolve, Matrix.mulVec, dotProduct]

theorem survival_nonneg_and_le_one (hL : 5 ≤ L) (w γ : ℝ) (hγ : 0 ≤ γ)
    (δ : Syndrome (L := L)) (t : ℝ) (ht : 0 ≤ t) (s : Syndrome (L := L)) :
    0 ≤ survival hL w γ δ t s ∧ survival hL w γ δ t s ≤ 1 := by
  rw [survival_eq_evolve]
  have hA := killedGenerator_offDiagonal_nonneg hL w γ hγ δ
  refine ⟨evolve_nonneg _ hA t ht _ (fun _ => zero_le_one) s,
    evolve_one_le_one _ hA (fun r => ?_) t ht s⟩
  rw [killedGenerator_row_sum]
  exact neg_nonpos.mpr (killing_nonneg hL w γ hγ δ r)

private theorem killing_ge_of_disagree (hL : 5 ≤ L) (w γ : ℝ) (hw : 0 < w) (hγ : 0 < γ)
    (δ s : Syndrome (L := L)) (b : SingleFaceLabel L) (hb : ¬ agrees hL w b s δ) :
    kw w γ * γ ≤ killing hL w γ δ s := by
  apply ((localAgreementCriterion hL w γ hw hγ b s δ).2.2.1 hb).trans
  change _ ≤ ∑ a, killingRate hL w γ δ s a
  have he : killingRate hL w γ δ s b =
      (heatBathRate w γ (localCount hL b s) +
        heatBathRate w γ (localCount hL b (addSyndromes s δ))) / 2 := by
    simp [killingRate, hb]
  rw [← he]
  apply Finset.single_le_sum _ (Finset.mem_univ b)
  intro a _
  unfold killingRate
  split
  · exact le_rfl
  · unfold heatBathRate
    positivity

private def nativeModel (hL : 5 ≤ L) (w γ : ℝ) (hw : 0 < w) (hγ : 0 < γ)
    (δ : Syndrome (L := L)) :
    PaperA.PairSurvivalModel.LocalModel (Syndrome (L := L)) (SingleFaceLabel L)
      (Finset (Check (L := L))) w γ where
  observe b s := syndromeChecks s ∩ couplingChecks hL b
  move := updateSyndrome hL
  neighbors := nativeNeighbors hL
  agrees b s := agrees hL w b s δ
  jump := jumpRate hL w γ δ
  killing := killing hL w γ δ
  agreement_local b s r h := agrees_congr hL w hw b s δ r δ h rfl
  move_local a b s r h := native_restrict_update_congr hL a b s r h
  move_outside a b s h := native_restrict_update_of_not_mem_neighbors hL a b s h
  neighbors_card := nativeNeighbors_card_le hL
  jump_nonneg := jumpRate_nonneg hL w γ hγ.le δ
  jump_le s a := by
    unfold jumpRate
    split
    · exact (heatBathRate_lt w γ hγ _).le
    · exact hγ.le
  jump_ge s a h := by
    rw [jumpRate, ite_eq_left h]
    exact heatBathRate_ge w γ hw.le hγ.le _
  killing_nonneg := killing_nonneg hL w γ hγ.le δ
  killing_ge s b h := killing_ge_of_disagree hL w γ hw hγ δ s b h

private theorem nativeModel_survive (hL : 5 ≤ L) (w γ : ℝ) (hw : 0 < w) (hγ : 0 < γ)
    (δ : Syndrome (L := L)) (t : ℝ) (s : Syndrome (L := L)) :
    PaperA.PairSurvivalModel.survive (nativeModel hL w γ hw hγ δ) t s = survival hL w γ δ t s := by
  rw [survival_eq_evolve]
  rfl

/-- First case of G.9 for the native pair chain. -/
theorem survival_le_of_disagree (hL : 5 ≤ L) (w γ : ℝ) (hw : 0 < w) (hγ : 0 < γ)
    (δ s : Syndrome (L := L)) (b : SingleFaceLabel L) (hb : ¬ agrees hL w b s δ) :
    survival hL w γ δ (τ γ) s ≤ 1 - qw w γ := by
  rw [← nativeModel_survive hL w γ hw hγ δ]
  exact PaperA.PairSurvivalModel.survive_le_of_disagree _ hγ s b hb

/-- Second case of G.9 for the native pair chain. -/
theorem survival_le_of_all_agree (hL : 5 ≤ L) (w γ : ℝ) (hw : 0 < w) (hγ : 0 < γ)
    (δ s : Syndrome (L := L)) (hδ : δ ≠ zeroSyndrome)
    (hagree : ∀ a, agrees hL w a s δ) :
    survival hL w γ δ (τ γ) s ≤ 1 - qw w γ := by
  obtain ⟨a, b, _, hdisagree, hcard⟩ :=
    native_exists_update_creating_disagreement hL w hw s δ hδ hagree
  rw [← nativeModel_survive hL w γ hw hγ δ]
  exact PaperA.PairSurvivalModel.survive_le_of_all_agree _ hγ s hagree a b hdisagree hcard

/-- The iteration clause of G.9, with its one-step estimate supplied. -/
theorem survival_le_pow_of_one_step (hL : 5 ≤ L) (w γ : ℝ) (hγ : 0 < γ)
    (δ : Syndrome (L := L)) (hone : ∀ s, survival hL w γ δ (τ γ) s ≤ 1 - qw w γ)
    (t : ℝ) (ht : 0 ≤ t) (s : Syndrome (L := L)) :
    survival hL w γ δ t s ≤ (1 - qw w γ) ^ Nat.floor (20 * γ * t) := by
  have hr : (∀ r, ∑ j, killedGenerator hL w γ δ r j ≤ 0) := by
    intro r
    rw [killedGenerator_row_sum]
    exact neg_nonpos.mpr (killing_nonneg hL w γ hγ.le δ r)
  simp_rw [survival_eq_evolve] at hone ⊢
  have h := evolve_one_le_pow_floor _ (killedGenerator_offDiagonal_nonneg hL w γ hγ.le δ) hr
    (τ γ) (1 - qw w γ) (by unfold τ; positivity) (sub_nonneg.mpr (qw_bounds w γ hγ).2.le)
    hone t ht s
  rwa [show t / τ γ = 20 * γ * t by rw [τ, div_div_eq_mul_div, div_one, mul_comm t]] at h

/-- Both cases and the iteration in G.9, on the native size range. -/
theorem uniformSurvival_native (hL : 5 ≤ L) (w γ : ℝ) (hw : 0 < w) (hγ : 0 < γ)
    (δ : Syndrome (L := L)) (hδ : δ ≠ zeroSyndrome) :
    (∀ s, survival hL w γ δ (τ γ) s ≤ 1 - qw w γ) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ s, survival hL w γ δ t s ≤ (1 - qw w γ) ^ Nat.floor (20 * γ * t)) := by
  have hstep (s : Syndrome (L := L)) : survival hL w γ δ (τ γ) s ≤ 1 - qw w γ := by
    by_cases h : ∀ a, agrees hL w a s δ
    · exact survival_le_of_all_agree hL w γ hw hγ δ s hδ h
    · obtain ⟨b, hb⟩ := not_forall.mp h
      exact survival_le_of_disagree hL w γ hw hγ δ s b hb
  exact ⟨hstep, survival_le_pow_of_one_step hL w γ hγ δ hstep⟩

end
end PaperA.PairChainSurvival
-/
-- P1 END PaperA.PairChainSurvival

-- P1 SOURCE PaperA.SyndromeCoherence block
/-
module

public import PaperA.DiamondNorm
public import PaperA.NativeSyndromeCount
public import PaperA.PairChainSurvival
public import PaperA.SectorMajorant

/-! Theorem G.10. Sum the nonzero difference sectors and take the
completely bounded trace norm of Davies evolution after off-diagonal projection. -/

@[expose] public section
namespace PaperA.SyndromeCoherence
noncomputable section

open scoped BigOperators Classical Kronecker Matrix Matrix.Norms.Operator Nat
open PaperA.NativePauli PaperA.NativeCheckAlgebra PaperA.NativeDavies PaperA.ThermalFrame
open PaperA.SyndromeSectors PaperA.SectorMajorant PaperA.PairChainSurvival
open PaperA.NativeSyndromeCount PaperA.TraceNorm PaperA.DiamondNorm

set_option backward.isDefEq.respectTransparency false

variable {L : ℕ} [NeZero L]

/-- Linear pinching by a finite indexed family of projectors. -/
def pinchingMap {n ι : Type*} [Fintype n] [Fintype ι] (P : ι → Matrix n n ℂ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  ∑ s, (LinearMap.mulRight ℂ (P s)).comp (LinearMap.mulLeft ℂ (P s))

theorem pinchingMap_apply {n ι : Type*} [Fintype n] [Fintype ι] (P : ι → Matrix n n ℂ)
    (Y : Matrix n n ℂ) : pinchingMap P Y = ∑ s, P s * Y * P s := by
  simp [pinchingMap, LinearMap.sum_apply]

/-- The native map exp(t L) ∘ (id − P) of G.10. -/
def coherenceMap (hL : 5 ≤ L) (w γ : ℝ) (HLS : NativeOperator L) (t : ℝ) :
    NativeOperator L →ₗ[ℂ] NativeOperator L :=
  let E : NativeOperator L →ₗ[ℂ] NativeOperator L :=
    (NormedSpace.exp ((t : ℂ) • nativeHeatBathGenerator hL w γ HLS)).toLinearMap
  E.comp (LinearMap.id - pinchingMap (nativeSyndromeProjector hL))

theorem coherenceMap_apply (hL : 5 ≤ L) (w γ : ℝ) (HLS : NativeOperator L) (t : ℝ)
    (A : NativeOperator L) :
    coherenceMap hL w γ HLS t A = Matrix.of
      ((NormedSpace.exp ((t : ℂ) • nativeHeatBathGenerator hL w γ HLS))
        (A - ∑ s, nativeSyndromeProjector hL s * A * nativeSyndromeProjector hL s)) := by
  simp only [coherenceMap, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    pinchingMap_apply]
  rfl

variable {R : Type*} [Fintype R] [DecidableEq R]

/-- The same evolution and off-diagonal projection with a finite reference. -/
def referenceCoherenceMap (hL : 5 ≤ L) (w γ : ℝ) (HLS : NativeOperator L) (t : ℝ) :
    RefOperator L R →ₗ[ℂ] RefOperator L R :=
  let E : RefOperator L R →ₗ[ℂ] RefOperator L R :=
    (referenceHeatBathEvolution hL w γ HLS t).toLinearMap
  E.comp (LinearMap.id - pinchingMap (referenceProjector R hL))

theorem referenceCoherenceMap_apply (hL : 5 ≤ L) (w γ : ℝ) (HLS : NativeOperator L) (t : ℝ)
    (Y : RefOperator L R) :
    referenceCoherenceMap hL w γ HLS t Y =
      Matrix.of (referenceHeatBathEvolution hL w γ HLS t (Y - syndromePinching hL Y)) := by
  simp only [referenceCoherenceMap, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    pinchingMap_apply, syndromePinching]
  rfl

theorem referenceCoherenceMap_eq_amplify (hL : 5 ≤ L) (w γ : ℝ)
    (HLS : NativeOperator L) (t : ℝ) :
    referenceCoherenceMap (R := R) hL w γ HLS t = amplify R (coherenceMap hL w γ HLS t) := by
  symm
  apply amplify_eq_of_kronecker
  intro A B
  rw [referenceCoherenceMap_apply, coherenceMap_apply, syndromePinching_kronecker]
  have hs : A ⊗ₖ B -
      ((∑ s, nativeSyndromeProjector hL s * A * nativeSyndromeProjector hL s) ⊗ₖ B) =
      (A - ∑ s, nativeSyndromeProjector hL s * A * nativeSyndromeProjector hL s) ⊗ₖ B := by
    ext i j
    simp [sub_mul]
  rw [hs, referenceHeatBathEvolution_kronecker]
  rfl

private theorem offDiagonal_eq_sum (hL : 5 ≤ L) (Y : RefOperator L R) :
    Y - syndromePinching hL Y =
      ∑ δ ∈ Finset.univ.erase zeroSyndrome, sectorProjection hL δ Y := by
  have h := Finset.sum_erase_add (Finset.univ : Finset (Syndrome (L := L)))
    (fun δ => sectorProjection hL δ Y) (Finset.mem_univ zeroSyndrome)
  rw [sectorProjection_sum, sectorProjection_zero] at h
  exact sub_eq_of_eq_add h.symm

/-- G.10 before taking the supremum, for every matrix on every finite reference. -/
theorem referenceCoherence_le (hL : 5 ≤ L) (w γ : ℝ) (hw : 0 < w) (hγ : 0 < γ)
    (HLS : NativeOperator L) (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS)
    (t : ℝ) (ht : 0 ≤ t) (Y : RefOperator L R) :
    traceNorm (referenceCoherenceMap hL w γ HLS t Y) ≤
      ((2 ^ (6 * L ^ 4 - 6) - 1 : ℕ) : ℝ) * (1 - qw w γ) ^ Nat.floor (20 * γ * t) *
        traceNorm Y := by
  let E : RefOperator L R →ₗ[ℂ] RefOperator L R :=
    (referenceHeatBathEvolution hL w γ HLS t).toLinearMap
  let D := (Finset.univ : Finset (Syndrome (L := L))).erase zeroSyndrome
  let c := (1 - qw w γ) ^ Nat.floor (20 * γ * t)
  have hE : referenceCoherenceMap hL w γ HLS t Y = ∑ δ ∈ D, E (sectorProjection hL δ Y) := by
    rw [referenceCoherenceMap_apply, offDiagonal_eq_sum]
    change E (∑ δ ∈ D, sectorProjection hL δ Y) = _
    rw [map_sum]
  rw [hE]
  calc
    traceNorm (∑ δ ∈ D, E (sectorProjection hL δ Y)) ≤
        ∑ δ ∈ D, traceNorm (E (sectorProjection hL δ Y)) := traceNorm_sum_le _ _
    _ ≤ ∑ δ ∈ D, c * traceNorm Y := by
      apply Finset.sum_le_sum
      intro δ hδ
      have hδ' : δ ≠ zeroSyndrome := (Finset.mem_erase.mp hδ).1
      have hu := (uniformSurvival_native hL w γ hw hγ δ hδ').2 t ht
      have hmax : maxSurvival hL w γ δ t ≤ c := Finset.sup'_le _ _ fun s _ => hu s
      exact (sectorMajorant hL w γ hγ.le HLS ha hs δ t ht Y).trans
        (mul_le_mul_of_nonneg_right hmax (traceNorm_nonneg Y))
    _ = _ := by
      have hcard : D.card = 2 ^ (6 * L ^ 4 - 6) - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ zeroSyndrome), Finset.card_univ,
          nativeSyndrome_card hL]
      rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_assoc]

/-- The syndrome-coherence decay bound of P1 Theorem G.10. -/
theorem coherenceDecay (hL : 5 ≤ L) (w γ : ℝ) (hw : 0 < w) (hγ : 0 < γ)
    (HLS : NativeOperator L) (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS)
    (t : ℝ) (ht : 0 ≤ t) :
    diamondNorm (coherenceMap hL w γ HLS t) ≤
      ((2 ^ (6 * L ^ 4 - 6) - 1 : ℕ) : ℝ) * (1 - qw w γ) ^ Nat.floor (20 * γ * t) := by
  apply diamondNorm_le
  intro d Y hY
  rw [← referenceCoherenceMap_eq_amplify]
  refine (referenceCoherence_le hL w γ hw hγ HLS ha hs t ht Y).trans ?_
  have hq : 0 ≤ 1 - qw w γ := sub_nonneg.mpr (qw_bounds w γ hγ).2.le
  calc
    _ ≤ ((2 ^ (6 * L ^ 4 - 6) - 1 : ℕ) : ℝ) *
          (1 - qw w γ) ^ Nat.floor (20 * γ * t) * 1 := by
      apply mul_le_mul_of_nonneg_left hY
      positivity
    _ = _ := mul_one _

end
end PaperA.SyndromeCoherence
-/
-- P1 END PaperA.SyndromeCoherence

-- P1 SOURCE PaperA.TorusMembraneBasis block
/-
module
public import PaperA.TorusHomology
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Isomorphisms

/-! Coordinate membranes give the six independent degree-two classes of the
periodic cubical complex. -/

@[expose] public section
namespace PaperA.Cubical.Grid

noncomputable section
open scoped BigOperators Classical Fin.NatCast
open PaperA.Cubical
open Tile

variable {L : ℕ} [NeZero L]

/-- Coordinate of the positive edge that closes one periodic circle. -/
def closingCoordinate : Fin L :=
  ⟨L - 1, by have h := Nat.pos_of_ne_zero (NeZero.ne L); omega⟩

private theorem closingCoordinate_spec : (closingCoordinate (L := L)).val + 1 = L := by
  have h := Nat.pos_of_ne_zero (NeZero.ne L)
  change L - 1 + 1 = L
  omega

private def normalizeTile : Tile L → Tile L
  | vertex _ => vertex 0
  | edge _ => edge closingCoordinate

private def normalizeWord : {n : ℕ} → Word L n → Word L n
  | 0, w => w
  | _ + 1, (a, w) => (normalizeTile a, normalizeWord w)

/-- Every periodic edge in the word is the closing edge of its axis. -/
def usesClosingEdges : {n : ℕ} → Word L n → Prop
  | 0, _ => True
  | _ + 1, (vertex _, w) => usesClosingEdges w
  | _ + 1, (edge x, w) => x.val + 1 = L ∧ usesClosingEdges w

private theorem torusP_atom_eq_normalized {n : ℕ} (w : Word L n) :
    torusP n (atom w) =
      if usesClosingEdges w then torusP n (atom (normalizeWord w)) else 0 := by
  induction n with
  | zero => simp [usesClosingEdges, normalizeWord]
  | succ n ih =>
    obtain ⟨a, w⟩ := w
    rw [← cons_atom (n := n) a w, p_cons, normalizeWord,
      ← cons_atom (n := n) (normalizeTile a) (normalizeWord w), p_cons, ih w]
    cases a with
    | vertex x =>
      by_cases hw : usesClosingEdges w <;> simp [circleP, normalizeTile, usesClosingEdges, hw]
    | edge x =>
      by_cases hx : x.val + 1 = L <;> by_cases hw : usesClosingEdges w <;>
        simp [circleP, normalizeTile, usesClosingEdges, hx, hw, closingCoordinate_spec]

private theorem sweep_full_coefficient {n : ℕ} (c : Chain (Word L n)) (a : Tile L)
    (w : Word L n) :
    sweep 0 L c (a, w) = match a with
      | vertex _ => 0
      | edge _ => c w := by
  rw [sweep, LinearMap.sum_apply, Finset.sum_apply']
  cases a with
  | vertex x => simp [cons_coefficient (n := n)]
  | edge x =>
    simp only [zero_add, cons_coefficient (n := n), Tile.edge.injEq]
    rw [Finset.sum_eq_single x.val]
    · simp
    · intro j hj hne
      have hcast : (j : Fin L) ≠ x := by
        intro eqn
        have hv := congrArg Fin.val eqn
        exact hne (by simpa [Fin.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hj)] using hv)
      simp [hcast]
    · exact fun h => (h (Finset.mem_range.mpr x.isLt)).elim

/-- A full periodic sweep survives projection, with its trailing chain projected. -/
theorem torusP_full_sweep {n : ℕ} (c : Chain (Word L n)) :
    torusP (n + 1) (sweep 0 L c) = sweep 0 L (torusP n c) := by
  calc
    torusP (n + 1) (sweep 0 L c) =
        ∑ j ∈ Finset.range L, circleP (edge (j : Fin L)) (torusP n c) := by
      simp only [sweep, LinearMap.sum_apply, map_sum, zero_add, p_cons (n := n)]
    _ = sweep 0 L (torusP n c) := by
      rw [Finset.sum_eq_single (L - 1)]
      · have hcast : ((L - 1 : ℕ) : Fin L) = closingCoordinate :=
          Fin.cast_val_eq_self (closingCoordinate (L := L))
        simp [hcast, circleP, closingCoordinate_spec]
      · intro j hj hne
        have he : ((j : Fin L)).val + 1 ≠ L := by
          intro h
          rw [Fin.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hj)] at h
          exact hne (by omega)
        simp only [circleP, ite_eq_right he, LinearMap.zero_apply]
      · intro h
        exact (h (Finset.mem_range.mpr (closingCoordinate (L := L)).isLt)).elim

/-- The periodic chain projection fixes every projected chain. -/
theorem torusP_idempotent (n : ℕ) (c : Chain (Word L n)) :
    torusP n (torusP n c) = torusP n c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply on_support ((torusP (n + 1)).comp (torusP (n + 1))) (torusP (n + 1)) c
    rintro ⟨a, w⟩ _
    simp only [LinearMap.comp_apply, ← cons_atom (n := n) a w, p_cons (n := n)]
    cases a with
    | vertex _ => simp only [circleP, p_cons (n := n), ih]
    | edge x =>
      by_cases hx : x.val + 1 = L
      · simp only [circleP, hx, ite_true, torusP_full_sweep (n := n), ih]
      · simp [circleP, hx]

private theorem torusP_normalized_coefficient {n : ℕ} (w v : Word L n) :
    torusP n (atom (normalizeWord w)) (normalizeWord v) =
      if normalizeWord w = normalizeWord v then 1 else 0 := by
  induction n with
  | zero =>
    cases w
    cases v
    simp [torusP, normalizeWord, atom]
  | succ n ih =>
    obtain ⟨a, w⟩ := w
    obtain ⟨b, v⟩ := v
    simp only [normalizeWord]
    rw [← cons_atom (n := n) (normalizeTile a) (normalizeWord w), p_cons]
    cases a <;> cases b <;>
      simp [normalizeTile, circleP, closingCoordinate_spec, cons_coefficient (n := n),
        sweep_full_coefficient (n := n), ih]

/-- Choose the elementary closing cell of each coordinate orientation. -/
def membraneRepresentative (I : Finset Axis) : Word L 4 :=
  native I fun i => if i ∈ I then closingCoordinate else 0

private theorem normalizeWord_eq_representative (w : Word L 4) :
    normalizeWord w = membraneRepresentative (L := L) (dirs w) := by
  have hfour (t : Axis → Tile L) :
      normalizeWord (four t) = four (fun i => normalizeTile (t i)) := rfl
  conv_lhs => rw [← four_tiles w, hfour]
  unfold membraneRepresentative native
  congr 1
  funext i
  simp only [dirs, Finset.mem_filter, Finset.mem_univ, true_and]
  cases tiles w i <;> rfl

private theorem normalizeWord_membraneRepresentative (I : Finset Axis) :
    normalizeWord (membraneRepresentative (L := L) I) = membraneRepresentative (L := L) I := by
  rw [normalizeWord_eq_representative]
  simp [membraneRepresentative]

/-- On the four-dimensional grid a projected word depends only on its
orientation, provided all its edge axes are closing. -/
theorem torusP_atom_eq_representative (w : Word L 4) :
    torusP 4 (atom w) =
      if usesClosingEdges w then torusP 4 (atom (membraneRepresentative (dirs w))) else 0 := by
  rw [torusP_atom_eq_normalized, normalizeWord_eq_representative]

private def closingTile : Tile L → Prop
  | vertex _ => True
  | edge x => x.val + 1 = L

omit [NeZero L] in
private theorem usesClosingEdges_cons {n : ℕ} (a : Tile L) (w : Word L n) :
    usesClosingEdges (n := n + 1) (a, w) ↔ closingTile a ∧ usesClosingEdges (n := n) w := by
  cases a <;> simp [usesClosingEdges, closingTile]

omit [NeZero L] in
theorem edge_closes_of_usesClosingEdges {w : Word L 4} (hw : usesClosingEdges w)
    {i : Axis} {x : Fin L} (hi : tiles w i = edge x) : x.val + 1 = L := by
  obtain ⟨a, b, c, e, z⟩ := w
  have ha := (usesClosingEdges_cons (n := 3) a (b, c, e, z)).1 hw
  have hb := (usesClosingEdges_cons (n := 2) b (c, e, z)).1 ha.2
  have hc := (usesClosingEdges_cons (n := 1) c (e, z)).1 hb.2
  have he := (usesClosingEdges_cons (n := 0) e z).1 hc.2
  have ht : closingTile (tiles (a, b, c, e, z) i) := by
    fin_cases i
    · exact ha.1
    · exact hb.1
    · exact hc.1
    · exact he.1
  simpa only [hi, closingTile] using ht

/-- The orientations of the coordinate membranes are the two-element subsets
of the four torus directions. -/
abbrev MembraneDirection := {I : Finset Axis // I.card = 2}

theorem membraneDirection_card : Fintype.card MembraneDirection = 6 := by
  change Fintype.card {I : Finset Axis // I.card = 2} = 6
  rw [Fintype.card_finset_len]
  decide

/-- Project the closing cell of a coordinate plane onto the entire periodic
coordinate membrane. -/
def coordinateMembraneClass (I : MembraneDirection) : Chain (Word L 4) :=
  torusP 4 (atom (membraneRepresentative I.val))

private theorem membraneRepresentative_injective :
    Function.Injective (membraneRepresentative (L := L)) := by
  intro I J h
  simpa [membraneRepresentative] using congrArg dirs h

/-- Projected coordinate sheets are dual to their distinguished closing cells. -/
theorem coordinateProjection_coefficient (I J : Finset Axis) :
    (torusP 4 (atom (membraneRepresentative (L := L) I))) (membraneRepresentative J) =
      if I = J then 1 else 0 := by
  have h := torusP_normalized_coefficient
    (membraneRepresentative (L := L) I) (membraneRepresentative (L := L) J)
  simp only [normalizeWord_membraneRepresentative] at h
  rw [h]
  by_cases he : I = J
  · simp [he]
  · simp [he, membraneRepresentative_injective.ne he]

/-- Read the coefficient at the distinguished closing cell of one plane. -/
theorem coordinateMembraneClass_coefficient (I J : MembraneDirection) :
    coordinateMembraneClass (L := L) I (membraneRepresentative J.val) =
      if I = J then 1 else 0 := by
  simpa only [coordinateMembraneClass, Subtype.val_inj] using
    coordinateProjection_coefficient (L := L) I.val J.val

/-- The closing-cell coefficients of a membrane combination recover its
coefficients individually. -/
theorem coordinateMembrane_sum_coefficient (a : MembraneDirection → ZMod 2)
    (J : MembraneDirection) :
    (∑ I, a I • coordinateMembraneClass (L := L) I) (membraneRepresentative J.val) = a J := by
  rw [Finset.sum_apply']
  simp only [Finsupp.smul_apply, coordinateMembraneClass_coefficient (L := L), smul_eq_mul]
  rw [Finset.sum_eq_single J]
  · simp
  · intro I _ hne
    simp [hne]
  · simp

/-- The six tensor-coordinate membranes span the projection of every
homogeneous two-chain. -/
theorem torusP_twoChain_expansion (c : Chain (Word L 4)) (hc : c ∈ grade 2) :
    torusP 4 c =
      ∑ I : MembraneDirection,
        (torusP 4 c) (membraneRepresentative I.val) • coordinateMembraneClass I := by
  let reconstruct : Map (Word L 4) (Word L 4) :=
    ∑ I : MembraneDirection,
      ((Finsupp.lapply (membraneRepresentative I.val)).comp (torusP 4)).smulRight
        (coordinateMembraneClass I)
  change torusP 4 c = _
  suffices h : torusP 4 c = reconstruct c by
    simpa only [reconstruct, LinearMap.sum_apply, LinearMap.smulRight_apply,
      LinearMap.comp_apply, Finsupp.lapply_apply] using h
  apply on_support (torusP 4) reconstruct c
  intro w hw
  have hdeg : degree w = 2 := hc hw
  let J : MembraneDirection := ⟨dirs w, (degree_dirs w).symm.trans hdeg⟩
  simp only [reconstruct, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.comp_apply, Finsupp.lapply_apply]
  have hproj : torusP 4 (atom w) =
      if usesClosingEdges w then coordinateMembraneClass J else 0 := by
    rw [torusP_atom_eq_normalized, normalizeWord_eq_representative]
    rfl
  rw [hproj]
  by_cases h : usesClosingEdges w
  · simp only [ite_eq_left h, coordinateMembraneClass_coefficient (L := L)]
    rw [Finset.sum_eq_single J]
    · simp
    · intro I _ hne
      simp [Ne.symm hne]
    · simp
  · simp [h]

/-- Degree-two cycles of the periodic cubical word complex. -/
def torusTwoCycles (L : ℕ) [NeZero L] : Submodule (ZMod 2) (Word L 4 →₀ ZMod 2) :=
  grade 2 ⊓ LinearMap.ker (d 4)

instance (L : ℕ) [NeZero L] : AddCommGroup (torusTwoCycles L) :=
  (torusTwoCycles L).addCommGroup

/-- Degree-three boundaries viewed inside the space of degree-two cycles. -/
def torusTwoBoundaries (L : ℕ) [NeZero L] : Submodule (ZMod 2) (torusTwoCycles L) :=
  (LinearMap.range ((d 4).domRestrict (grade 3))).comap (torusTwoCycles L).subtype

abbrev torusSecondHomology (L : ℕ) [NeZero L] :=
  ((torusTwoCycles L : Type) ⧸ (torusTwoBoundaries L))

/-- Read the six closing-cell coefficients after projecting a two-cycle. -/
def membraneCoordinates (L : ℕ) [NeZero L] :
    torusTwoCycles L →ₗ[ZMod 2] (MembraneDirection → ZMod 2) :=
  LinearMap.pi fun I => (Finsupp.lapply (membraneRepresentative I.val)).comp
    ((torusP 4).comp (torusTwoCycles L).subtype)

private theorem coordinateMembraneClass_is_cycle (I : MembraneDirection) :
    coordinateMembraneClass (L := L) I ∈ torusTwoCycles L := by
  have hdegree : degree (membraneRepresentative (L := L) I.val) = 2 := by
    simpa [degree_dirs, membraneRepresentative] using I.property
  have hgrade : atom (membraneRepresentative (L := L) I.val) ∈ grade 2 := by
    simpa only [hdegree] using grade_atom (membraneRepresentative (L := L) I.val)
  exact ⟨torusP_grade hgrade, torusP_cycle _ _⟩

/-- Every assignment of membrane coefficients is attained by a cycle. -/
theorem membraneCoordinates_surjective (L : ℕ) [NeZero L] :
    Function.Surjective (membraneCoordinates L) := by
  intro a
  let c : Chain (Word L 4) := ∑ I, a I • coordinateMembraneClass I
  have hc : c ∈ torusTwoCycles L :=
    Submodule.sum_mem _ fun I _ => Submodule.smul_mem _ _ (coordinateMembraneClass_is_cycle I)
  have hp : torusP 4 c = c := by
    simp only [c, map_sum, map_smul, coordinateMembraneClass, torusP_idempotent (L := L) 4]
  refine ⟨⟨c, hc⟩, ?_⟩
  funext J
  change (torusP 4 c) (membraneRepresentative J.val) = a J
  rw [hp]
  exact coordinateMembrane_sum_coefficient a J

/-- Exactly the boundaries have all membrane coefficients equal to zero. -/
theorem membraneCoordinates_ker (L : ℕ) [NeZero L] :
    (membraneCoordinates L).ker = torusTwoBoundaries L := by
  ext c
  change membraneCoordinates L c = 0 ↔ ∃ g : grade (L := L) (n := 4) 3, d 4 g.val = c.val
  constructor
  · intro h
    have hp : torusP 4 c.val = 0 := by
      rw [torusP_twoChain_expansion c.val c.property.1]
      apply Finset.sum_eq_zero
      intro I _
      have hi : (torusP 4 c.val) (membraneRepresentative I.val) = 0 := congrFun h I
      rw [hi, zero_smul]
    have hiff := torusP_eq_iff_boundary_of_cycles (c := c.val) (c' := 0)
      c.property.1 (Submodule.zero_mem (grade 2)) c.property.2 (map_zero _)
    obtain ⟨g, hg, he⟩ := hiff.mp (by simpa only [map_zero] using hp)
    exact ⟨⟨g, hg⟩, by simpa only [add_zero] using he⟩
  · rintro ⟨g, hg⟩
    funext I
    change (torusP 4 c.val) (membraneRepresentative I.val) = 0
    rw [← hg, torusP_boundary_zero]
    rfl

/-- The coordinate membrane coefficients identify the actual cycle quotient
with one independent binary coefficient per coordinate plane. -/
def torusSecondHomologyCoordinates (L : ℕ) [NeZero L] :
    torusSecondHomology L ≃ₗ[ZMod 2] (MembraneDirection → ZMod 2) := by
  unfold torusSecondHomology
  rw [← membraneCoordinates_ker L]
  exact (membraneCoordinates L).quotKerEquivOfSurjective (membraneCoordinates_surjective L)

theorem torusSecondHomology_finrank (L : ℕ) [NeZero L] :
    Module.finrank (ZMod 2) (torusSecondHomology L) = 6 := by
  rw [(torusSecondHomologyCoordinates L).finrank_eq,
    Module.finrank_fintype_fun_eq_card, membraneDirection_card]

/-- Two physical face cycles have the same six coordinates exactly when
they represent the same class modulo physical cube boundaries. -/
theorem physical_faceCycles_same_membraneCoefficients_iff (hL : 5 ≤ L) (c c' : FC L)
    (hc : ∀ p ∈ c.support, legalFace p) (hc' : ∀ p ∈ c'.support, legalFace p)
    (hz : boundary₂ c = 0) (hz' : boundary₂ c' = 0) :
    (∀ I : MembraneDirection, (torusP 4 (recode faceKey c)) (membraneRepresentative I.val) =
      (torusP 4 (recode faceKey c')) (membraneRepresentative I.val)) ↔
      ∃ g : Chain (Word L 4), g ∈ grade 3 ∧ physicalBoundary₃ g = c + c' := by
  rw [← physical_faceCycles_same_projection_iff hL c c' hc hc' hz hz']
  constructor
  · intro h
    calc
      torusP 4 (recode faceKey c) =
          ∑ I : MembraneDirection, (torusP 4 (recode faceKey c)) (membraneRepresentative I.val) •
            coordinateMembraneClass I := torusP_twoChain_expansion _ (recode_faces_grade hL c hc)
      _ = ∑ I : MembraneDirection, (torusP 4 (recode faceKey c')) (membraneRepresentative I.val) •
            coordinateMembraneClass I := Finset.sum_congr rfl fun I _ => by rw [h I]
      _ = torusP 4 (recode faceKey c') :=
        (torusP_twoChain_expansion _ (recode_faces_grade hL c' hc')).symm
  · intro h I
    exact congrArg (fun z : Chain (Word L 4) => z (membraneRepresentative I.val)) h

/-- Every vector of six membrane coefficients is realized by a legal
physical cycle. -/
theorem physical_faceCycles_realize_membraneCoefficients (hL : 5 ≤ L)
    (a : MembraneDirection → ZMod 2) :
    ∃ c : FC L, (∀ p ∈ c.support, legalFace p) ∧ boundary₂ c = 0 ∧
      ∀ I : MembraneDirection, (torusP 4 (recode faceKey c)) (membraneRepresentative I.val) = a I := by
  obtain ⟨u, hu⟩ := membraneCoordinates_surjective L a
  let c := faceCoordinates u.val
  have hc : ∀ p ∈ c.support, legalFace p := faceCoordinates_legal u.val
  have hrecode : recode faceKey c = u.val := face_roundtrip hL u.val u.property.1
  have hmap : recode edgeKey (boundary₂ c) = recode edgeKey 0 := by
    rw [map_zero, ← d_faces c hc, hrecode]
    exact u.property.2
  have hz : boundary₂ c = 0 :=
    Finsupp.mapDomain_injOn {e | legalEdge e} (fun _ he _ hf h => key_injective hL he hf h)
      (boundary₂_valid_of_faces hc) (by simp) hmap
  refine ⟨c, hc, hz, ?_⟩
  intro I
  rw [hrecode]
  exact congrFun hu I

end
end PaperA.Cubical.Grid
-/
-- P1 END PaperA.TorusMembraneBasis
