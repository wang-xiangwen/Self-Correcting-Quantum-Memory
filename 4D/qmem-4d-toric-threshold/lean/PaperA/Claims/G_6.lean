module

public import PaperA.SyndromeTraceNorm

/-!
# G.6 · Sectors and the loss-free block sum

Paper label: ae:lem:sector.

Checked Lean declarations:
- `PaperA.SyndromeTraceNorm.syndromeDifferenceSectors`
- `PaperA.SyndromeTraceNorm.referenceSyndromeBlockTraceNorm_le`

The following Lean source blocks belong to this result. The build restores each
block to its original module so that shared imports and private declarations
retain their original scope.
-/

-- P1 SOURCE PaperA.NativeSyndromeResolution block
/-
module

public import PaperA.NativeCheckActions

/-! Resolution of the identity by the actual legal CSS syndrome projectors.
The Z checks are diagonal in the computational basis. A product of single-face
basis changes gives the analogous diagonal description for the X checks. -/

@[expose] public section
namespace PaperA.NativeSyndromeResolution
noncomputable section

open scoped BigOperators Classical Matrix
open PaperA.Cubical PaperA.Cubical.Grid
open PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.NativePauli PaperA.NativePauliProducts PaperA.NativeChecks
open PaperA.NativeCheckAlgebra PaperA.NativeCheckActions

variable {L : ℕ} [NeZero L]

private abbrev Operator (L : ℕ) [NeZero L] :=
  Matrix (PhysicalConfig (L := L)) (PhysicalConfig (L := L)) ℂ

private abbrev Sector (L : ℕ) [NeZero L] := {s : EC L // FillableSector s}

private noncomputable instance : Fintype (Sector L) := Fintype.ofFinite _

private def sectorBit (s : Sector L) (e : Edge (Fin L)) : Bool := decide (s.val e = 1)

private theorem sectorBit_injective : Function.Injective (sectorBit (L := L)) := by
  intro s t h
  apply Subtype.ext
  ext e
  have he := congrArg bitCoefficient (congrFun h e)
  simpa only [sectorBit, bitCoefficient_decide] using he

private def syndromeEquiv : Syndrome (L := L) ≃ Sector L × Sector L where
  toFun s := (⟨s.val.1, s.property.1⟩, ⟨s.val.2, s.property.2⟩)
  invFun t := ⟨(t.1.val, t.2.val), t.1.property, t.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem move_across_list {α M : Type*} [Monoid M] (xs : List α)
    (H : M) (X Z : α → M) (hx : ∀ a ∈ xs, H * X a = Z a * H) :
    H * (xs.map X).prod = (xs.map Z).prod * H := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [← mul_assoc, hx a (by simp), mul_assoc,
      ih (fun t ht => hx t (List.mem_cons_of_mem _ ht)), ← mul_assoc]

private def basisAt (p : PhysicalFace (L := L)) : Operator L := pauliX p + pauliZ p

private theorem basisAt_sq (p : PhysicalFace (L := L)) :
    basisAt p * basisAt p = (2 : ℂ) • (1 : Operator L) := by
  simp only [basisAt, Matrix.add_mul, Matrix.mul_add, pauliX_mul_self, pauliZ_mul_self,
    pauliX_pauliZ_anticommute]
  rw [two_smul]
  abel

private theorem basisAt_isUnit (p : PhysicalFace (L := L)) : IsUnit (basisAt p) := by
  have h : (1 / 2 : ℂ) • ((2 : ℂ) • (1 : Operator L)) = 1 := by
    rw [smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]
  exact ⟨⟨basisAt p, (1 / 2 : ℂ) • basisAt p,
    by rw [Matrix.mul_smul, basisAt_sq, h],
    by rw [Matrix.smul_mul, basisAt_sq, h]⟩, rfl⟩

private theorem basisAt_commute (p q : PhysicalFace (L := L)) :
    Commute (basisAt p) (basisAt q) := by
  by_cases h : p = q
  · subst q; exact Commute.refl _
  · unfold basisAt
    exact (Commute.add_left (pauliX_commute p q)
      (show Commute (pauliZ p) (pauliX q) from (pauliX_pauliZ_commute_of_ne q p (Ne.symm h)).symm)).add_right
      (Commute.add_left (show Commute (pauliX p) (pauliZ q) from pauliX_pauliZ_commute_of_ne p q h)
        (pauliZ_commute p q))

private def basisChange : Operator L :=
  ((Finset.univ : Finset (PhysicalFace (L := L))).toList.map basisAt).prod

private theorem basisChange_isUnit : IsUnit (basisChange : Operator L) := by
  have h (xs : List (PhysicalFace (L := L))) : IsUnit (xs.map basisAt).prod := by
    induction xs with
    | nil => simp
    | cons p xs ih =>
      simpa only [List.map_cons, List.prod_cons] using (basisAt_isUnit p).mul ih
  exact h _

private theorem basisChange_pauliX (p : PhysicalFace (L := L)) :
    basisChange * pauliX p = pauliZ p * basisChange := by
  let R : Operator L := ((Finset.univ.erase p).toList.map basisAt).prod
  have hsplit : basisChange = basisAt p * R := by
    have h := finsetListProduct_insert basisAt p (Finset.univ.erase p) (Finset.notMem_erase _ _)
      (fun a _ b _ => basisAt_commute a b)
    rw [Finset.insert_erase (Finset.mem_univ p)] at h
    exact h
  have hcomm : Commute R (pauliX p) := by
    apply Commute.list_prod_left
    intro w hw
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hw
    have hn := Finset.ne_of_mem_erase (Finset.mem_toList.mp hq)
    exact Commute.add_left (pauliX_commute q p)
      (show Commute (pauliZ q) (pauliX p) from (pauliX_pauliZ_commute_of_ne p q hn.symm).symm)
  have hsite : basisAt p * pauliX p = pauliZ p * basisAt p := by
    simp [basisAt, Matrix.add_mul, Matrix.mul_add, pauliX_mul_self, pauliZ_mul_self, add_comm]
  rw [hsplit, mul_assoc, hcomm.eq, ← mul_assoc, hsite, mul_assoc]

private def diagonalCheck (S : Edge (Fin L) → Finset (PhysicalFace (L := L))) (e : Edge (Fin L)) :
    Operator L := if legalEdge e then zProduct (S e) else 1

private theorem basisChange_xCheck (hL : 5 ≤ L) (e : Edge (Fin L)) :
    basisChange * nativeStabilizerCheck hL (Sum.inl e) =
      diagonalCheck primalEdgeXSupport e * basisChange := by
  by_cases he : legalEdge e
  · simp only [nativeStabilizerCheck, diagonalCheck, ite_eq_left he]
    exact move_across_list _ basisChange pauliX pauliZ (fun p _ => basisChange_pauliX p)
  · simp [nativeStabilizerCheck, diagonalCheck, he]

private def configFaces (f : PhysicalFace (L := L) → PhysicalFace (L := L))
    (b : PhysicalConfig (L := L)) : FC L :=
  ∑ p, bitCoefficient (b p) • atom (f p).val

private def configSector (f : PhysicalFace (L := L) → PhysicalFace (L := L))
    (b : PhysicalConfig (L := L)) : Sector L := by
  refine ⟨boundary₂ (configFaces f b), ⟨configFaces f b, ?_, rfl⟩⟩
  intro p hp
  by_contra hn
  apply (Finsupp.mem_support_iff.mp hp)
  rw [configFaces, Finset.sum_apply']
  apply Finset.sum_eq_zero
  intro q _
  have hne : (f q).val ≠ p := fun h => hn (h ▸ (f q).property)
  simp [atom, hne]

private theorem boundaryFace_coeff (p : PhysicalFace (L := L)) (e : Edge (Fin L)) :
    boundaryFace p.val e = if e ∈ (boundaryFace p.val).support then 1 else 0 := by
  by_cases he : e ∈ (boundaryFace p.val).support
  · rw [ite_eq_left he]
    exact zmod_two_eq_one_of_ne_zero _ (Finsupp.mem_support_iff.mp he)
  · rw [ite_eq_right he]
    exact Finsupp.notMem_support_iff.mp he

private theorem configSector_parity (S : Edge (Fin L) → Finset (PhysicalFace (L := L)))
    (f : PhysicalFace (L := L) → PhysicalFace (L := L))
    (hs : ∀ e, legalEdge e → ∀ p, p ∈ S e ↔ e ∈ (boundaryFace (f p).val).support)
    (e : Edge (Fin L)) (he : legalEdge e) (b : PhysicalConfig (L := L)) :
    (configSector f b).val e = ∑ p ∈ S e, bitCoefficient (b p) := by
  change boundary₂ (configFaces f b) e = _
  have ha (p : PhysicalFace (L := L)) : boundary₂ (atom (f p).val) = boundaryFace (f p).val := by
    simp [boundary₂, atom]
  simp only [configFaces, map_sum, map_smul, Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul,
    ha, boundaryFace_coeff, ← hs e he]
  have hfilter : Finset.univ.filter (fun p => p ∈ S e) = S e := by ext p; simp
  rw [← hfilter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : p ∈ S e <;> simp [h]

private theorem diagonalCheck_apply (S : Edge (Fin L) → Finset (PhysicalFace (L := L)))
    (f : PhysicalFace (L := L) → PhysicalFace (L := L))
    (hs : ∀ e, legalEdge e → ∀ p, p ∈ S e ↔ e ∈ (boundaryFace (f p).val).support)
    (e : Edge (Fin L)) (v : PhysicalConfig (L := L) → ℂ) (b : PhysicalConfig (L := L)) :
    (diagonalCheck S e *ᵥ v) b = pauliSign (sectorBit (configSector f b) e) * v b := by
  by_cases he : legalEdge e
  · rw [diagonalCheck, ite_eq_left he, zProduct_mulVec_apply, ← configSector_parity S f hs e he b]
    rfl
  · have hh : (configSector f b).val e = 0 := by
      apply Finsupp.notMem_support_iff.mp
      intro h
      obtain ⟨c, hc, heq⟩ := (configSector f b).property
      have h' : e ∈ (boundary₂ c).support := by rwa [heq]
      exact he (boundary₂_valid_of_faces hc e h')
    simp [diagonalCheck, he, Matrix.one_mulVec, sectorBit, hh, pauliSign]

private theorem factor_apply {G : Operator L} {e t : Bool}
    (v : PhysicalConfig (L := L) → ℂ) (b : PhysicalConfig (L := L))
    (h : (G *ᵥ v) b = pauliSign t * v b) :
    (stabilizerFactor G e *ᵥ v) b = if e = t then v b else 0 := by
  have hh : ((pauliSign e • G) *ᵥ v) b = pauliSign e * (pauliSign t * v b) := by
    rw [Matrix.smul_mulVec]
    simp only [Pi.smul_apply, smul_eq_mul, h]
  change (((1 / 2 : ℂ) • (1 + pauliSign e • G)) *ᵥ v) b = _
  rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.add_mulVec,
    Pi.add_apply, Matrix.one_mulVec, hh]
  cases e <;> cases t <;> simp [pauliSign] <;> ring

private theorem diagonalSector_sum (S : Edge (Fin L) → Finset (PhysicalFace (L := L)))
    (f : PhysicalFace (L := L) → PhysicalFace (L := L))
    (hs : ∀ e, legalEdge e → ∀ p, p ∈ S e ↔ e ∈ (boundaryFace (f p).val).support) :
    ∑ t : Sector L, stabilizerProjector (diagonalCheck S) sectorBit t = 1 := by
  have step (t : Sector L) (xs : List (Edge (Fin L)))
      (v : PhysicalConfig (L := L) → ℂ) (b : PhysicalConfig (L := L)) :
      (((xs.map fun e => stabilizerFactor (diagonalCheck S e) (sectorBit t e)).prod) *ᵥ v) b =
        if ∀ e ∈ xs, sectorBit t e = sectorBit (configSector f b) e then v b else 0 := by
    induction xs with
    | nil => simp [Matrix.one_mulVec]
    | cons e xs ih =>
      simp only [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec]
      rw [factor_apply _ _ (diagonalCheck_apply S f hs e _ _)]
      have hc : (∀ c ∈ e :: xs, sectorBit t c = sectorBit (configSector f b) c) ↔
          sectorBit t e = sectorBit (configSector f b) e ∧
            ∀ c ∈ xs, sectorBit t c = sectorBit (configSector f b) c := by simp
      simp only [hc, ih]
      by_cases he : sectorBit t e = sectorBit (configSector f b) e <;> simp [he]
  have eval (t : Sector L) (v : PhysicalConfig (L := L) → ℂ) (b : PhysicalConfig (L := L)) :
      (stabilizerProjector (diagonalCheck S) sectorBit t *ᵥ v) b =
        if t = configSector f b then v b else 0 := by
    rw [stabilizerProjector, step]
    have he : (∀ e ∈ (Finset.univ : Finset (Edge (Fin L))).toList,
        sectorBit t e = sectorBit (configSector f b) e) ↔ t = configSector f b := by
      simp only [Finset.mem_toList, Finset.mem_univ, true_implies]
      exact ⟨fun h => sectorBit_injective (funext h), fun h => by rw [h]; simp⟩
    simp only [he]
  ext i j
  let v : PhysicalConfig (L := L) → ℂ := Pi.single j 1
  have hv : ((∑ t : Sector L, stabilizerProjector (diagonalCheck S) sectorBit t) *ᵥ v) i =
      ((1 : Operator L) *ᵥ v) i := by
    rw [Matrix.sum_mulVec, Finset.sum_apply, Matrix.one_mulVec]
    simp only [eval]
    simp
  simpa only [v, Matrix.mulVec_single_one, Matrix.col, Matrix.transpose_apply] using hv

private theorem basisChange_factor (hL : 5 ≤ L) (e : Edge (Fin L)) (t : Sector L) :
    basisChange * stabilizerFactor (nativeStabilizerCheck hL (Sum.inl e)) (sectorBit t e) =
      stabilizerFactor (diagonalCheck primalEdgeXSupport e) (sectorBit t e) * basisChange := by
  let s := pauliSign (sectorBit t e)
  change basisChange * ((1 / 2 : ℂ) • (1 + s • nativeStabilizerCheck hL (Sum.inl e))) =
    ((1 / 2 : ℂ) • (1 + s • diagonalCheck primalEdgeXSupport e)) * basisChange
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
    Matrix.one_mul, basisChange_xCheck]

private theorem xSector_sum (hL : 5 ≤ L) :
    ∑ t : Sector L, stabilizerProjector (fun e => nativeStabilizerCheck hL (Sum.inl e)) sectorBit t = 1 := by
  have hx := diagonalSector_sum (L := L) primalEdgeXSupport id (by
    intro e _ p
    simp [primalEdgeXSupport])
  have hm (t : Sector L) : basisChange *
        stabilizerProjector (fun e => nativeStabilizerCheck hL (Sum.inl e)) sectorBit t =
      stabilizerProjector (diagonalCheck primalEdgeXSupport) sectorBit t * basisChange := by
    unfold stabilizerProjector
    exact move_across_list _ _ _ _ (fun e _ => basisChange_factor hL e t)
  have h := calc
    basisChange * (∑ t : Sector L,
        stabilizerProjector (fun e => nativeStabilizerCheck hL (Sum.inl e)) sectorBit t)
        = (∑ t : Sector L, stabilizerProjector (diagonalCheck primalEdgeXSupport) sectorBit t) *
          basisChange := by rw [Matrix.mul_sum, Matrix.sum_mul]; exact Finset.sum_congr rfl fun t _ => hm t
    _ = basisChange * 1 := by rw [hx, Matrix.one_mul, Matrix.mul_one]
  exact basisChange_isUnit.mul_left_cancel h

private theorem zSector_sum (hL : 5 ≤ L) :
    ∑ t : Sector L, stabilizerProjector (fun e => nativeStabilizerCheck hL (Sum.inr e)) sectorBit t = 1 := by
  have hz := diagonalSector_sum (L := L) dualEdgeZSupport (dualToPhysicalFace hL).symm
    (fun e he p => mem_dualEdgeZSupport_iff hL e he p)
  have hg (e : Edge (Fin L)) : nativeStabilizerCheck hL (Sum.inr e) =
      diagonalCheck dualEdgeZSupport e := rfl
  exact (Finset.sum_congr rfl (fun _ _ => congrArg (fun G => stabilizerProjector G sectorBit _) (funext hg))).trans hz

omit [NeZero L] in
private theorem checkList_perm :
    List.Perm (Finset.univ : Finset (Check (L := L))).toList
      (((Finset.univ : Finset (Edge (Fin L))).toList.map Sum.inl) ++
        ((Finset.univ : Finset (Edge (Fin L))).toList.map Sum.inr)) := by
  have ha : ((Finset.univ : Finset (Edge (Fin L))).toList.map
      (Sum.inl : Edge (Fin L) → Check (L := L))).Nodup :=
    (Finset.nodup_toList _).map Sum.inl_injective
  have hb : ((Finset.univ : Finset (Edge (Fin L))).toList.map
      (Sum.inr : Edge (Fin L) → Check (L := L))).Nodup :=
    (Finset.nodup_toList _).map Sum.inr_injective
  have hd : (((Finset.univ : Finset (Edge (Fin L))).toList.map
      (Sum.inl : Edge (Fin L) → Check (L := L))) ++
      ((Finset.univ : Finset (Edge (Fin L))).toList.map Sum.inr)).Nodup := by
    rw [List.nodup_append]
    refine ⟨ha, hb, ?_⟩
    rintro c hc d hd
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hc
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hd
    intro he
    cases he
  exact (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hd).mpr
    (fun c => by cases c <;> simp)

private theorem jointProjector_eq (hL : 5 ≤ L) (t : Sector L × Sector L) :
    nativeSyndromeProjector hL (syndromeEquiv.symm t) =
      stabilizerProjector (fun e => nativeStabilizerCheck hL (Sum.inl e)) sectorBit t.1 *
        stabilizerProjector (fun e => nativeStabilizerCheck hL (Sum.inr e)) sectorBit t.2 := by
  let F := fun c => stabilizerFactor (nativeStabilizerCheck hL c) (syndromeBit (syndromeEquiv.symm t) c)
  have hpair : (((Finset.univ : Finset (Check (L := L))).toList).map F).Pairwise Commute := by
    apply List.pairwise_of_forall_mem_list
    intro A hA B hB
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hA
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hB
    exact nativeFactors_commute hL a b _ _
  have h := ((checkList_perm (L := L)).map F).prod_eq' hpair
  have hl : F ∘ Sum.inl = fun e => stabilizerFactor (nativeStabilizerCheck hL (Sum.inl e)) (sectorBit t.1 e) := by
    funext e
    simp only [Function.comp_apply, F, syndromeBit, sectorBit]
    rfl
  have hr : F ∘ Sum.inr = fun e => stabilizerFactor (nativeStabilizerCheck hL (Sum.inr e)) (sectorBit t.2 e) := by
    funext e
    simp only [Function.comp_apply, F, syndromeBit, sectorBit]
    rfl
  rw [List.map_append, List.prod_append, List.map_map, List.map_map, hl, hr] at h
  exact h

/-- The projectors indexed by physically fillable pairs of syndromes resolve
the identity on the native Hilbert space. -/
theorem nativeSyndromeProjectors_complete (hL : 5 ≤ L) :
    ∑ s : Syndrome (L := L), nativeSyndromeProjector hL s = 1 := by
  rw [← (syndromeEquiv (L := L)).symm.sum_comp (nativeSyndromeProjector hL)]
  simp only [jointProjector_eq, Fintype.sum_prod_type, ← Matrix.mul_sum,
    zSector_sum hL, Matrix.mul_one, xSector_sum hL]

end
end PaperA.NativeSyndromeResolution
-/
-- P1 END PaperA.NativeSyndromeResolution

-- P1 SOURCE PaperA.SyndromeSectors block
/-
module

public import PaperA.NativeSyndromeResolution
public import PaperA.LocalAgreement
public import PaperA.NativeCorrection
public import PaperA.R1BAlgorithm
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! The block algebra in Lemma G.6, for native physical projectors and
any finite reference. -/

@[expose] public section
namespace PaperA.SyndromeSectors
noncomputable section

open scoped BigOperators Classical Kronecker
open PaperA.NativePauli PaperA.NativeCheckAlgebra PaperA.NativeSyndromeResolution
open PaperA.ThermalFrame PaperA.LocalAgreement PaperA.NativeCorrection PaperA.ThermalFrameBridge

variable {L : ℕ} [NeZero L]

theorem addSyndromes_zero (s : Syndrome (L := L)) :
    addSyndromes s zeroSyndrome = s := by
  apply Subtype.ext
  change s.val + 0 = s.val
  exact add_zero _

private theorem addSyndromes_involutive (s : Syndrome (L := L)) :
    Function.Involutive (addSyndromes s) := by
  intro t
  apply Subtype.ext
  change s.val + (s.val + t.val) = t.val
  rw [← add_assoc, ZModModule.add_self, zero_add]

variable {R : Type*} [Fintype R] [DecidableEq R]

/-- Matrices of the native physical system and a finite reference. -/
abbrev RefOperator (L : ℕ) [NeZero L] (R : Type*) :=
  Matrix (PhysicalConfig (L := L) × R) (PhysicalConfig (L := L) × R) ℂ

/-- The native syndrome projector tensored with the reference identity. -/
def referenceProjector (R : Type*) [DecidableEq R]
    (hL : 5 ≤ L) (s : Syndrome (L := L)) : RefOperator L R :=
  nativeSyndromeProjector hL s ⊗ₖ (1 : Matrix R R ℂ)

theorem referenceProjector_mul (hL : 5 ≤ L) (s t : Syndrome (L := L)) :
    referenceProjector R hL s * referenceProjector R hL t =
      if s = t then referenceProjector R hL s else 0 := by
  unfold referenceProjector
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  by_cases h : s = t
  · subst t
    rw [nativeSyndromeProjector_mul_self, ite_eq_left rfl]
  · rw [nativeSyndromeProjector_orthogonal hL _ _ h, ite_eq_right h, Matrix.zero_kronecker]

omit [Fintype R] in
theorem referenceProjectors_complete (hL : 5 ≤ L) :
    ∑ s : Syndrome (L := L), referenceProjector R hL s = 1 := by
  ext i j
  simp only [Matrix.sum_apply, referenceProjector, Matrix.kroneckerMap_apply]
  rw [← Finset.sum_mul, ← Matrix.sum_apply, nativeSyndromeProjectors_complete hL]
  exact congrArg (fun A : RefOperator L R => A i j) Matrix.one_kronecker_one

/-- Eq. `ae:eq:sector`: retain the blocks with the given difference of syndromes. -/
def sectorProjection (hL : 5 ≤ L) (δ : Syndrome (L := L)) (Y : RefOperator L R) :
    RefOperator L R :=
  ∑ s : Syndrome (L := L),
    referenceProjector R hL s * Y * referenceProjector R hL (addSyndromes s δ)

/-- The pinching by the physical syndrome blocks, with reference untouched. -/
def syndromePinching (hL : 5 ≤ L) (Y : RefOperator L R) : RefOperator L R :=
  ∑ s : Syndrome (L := L), referenceProjector R hL s * Y * referenceProjector R hL s

theorem syndromePinching_kronecker (hL : 5 ≤ L)
    (A : Matrix (PhysicalConfig (L := L)) (PhysicalConfig (L := L)) ℂ) (B : Matrix R R ℂ) :
    syndromePinching hL (A ⊗ₖ B) =
      (∑ s : Syndrome (L := L), nativeSyndromeProjector hL s * A *
        nativeSyndromeProjector hL s) ⊗ₖ B := by
  simp_rw [syndromePinching, referenceProjector, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one]
  ext i j
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]

theorem sectorProjection_zero (hL : 5 ≤ L) (Y : RefOperator L R) :
    sectorProjection hL zeroSyndrome Y = syndromePinching hL Y := by
  simp only [sectorProjection, syndromePinching, addSyndromes_zero]

theorem sectorProjection_sum (hL : 5 ≤ L) (Y : RefOperator L R) :
    ∑ δ : Syndrome (L := L), sectorProjection hL δ Y = Y := by
  unfold sectorProjection
  rw [Finset.sum_comm]
  have hs (s : Syndrome (L := L)) :
      (∑ δ : Syndrome (L := L), referenceProjector R hL s * Y *
        referenceProjector R hL (addSyndromes s δ)) =
      ∑ t : Syndrome (L := L), referenceProjector R hL s * Y * referenceProjector R hL t :=
    Equiv.sum_comp ((addSyndromes_involutive s).toPerm (addSyndromes s))
      (fun t => referenceProjector R hL s * Y * referenceProjector R hL t)
  simp_rw [hs, ← Matrix.mul_sum, referenceProjectors_complete, Matrix.mul_one,
    ← Matrix.sum_mul, referenceProjectors_complete, Matrix.one_mul]

theorem sectorProjection_block (hL : 5 ≤ L) (s t δ : Syndrome (L := L))
    (Y : RefOperator L R) :
    referenceProjector R hL s * sectorProjection hL δ Y * referenceProjector R hL t =
      if t = addSyndromes s δ then referenceProjector R hL s * Y * referenceProjector R hL t
        else 0 := by
  unfold sectorProjection
  rw [Matrix.mul_sum, Matrix.sum_mul, Finset.sum_eq_single s]
  · rw [← mul_assoc (referenceProjector R hL s), ← mul_assoc (referenceProjector R hL s),
      referenceProjector_mul, ite_eq_left rfl, mul_assoc (referenceProjector R hL s * Y),
      referenceProjector_mul]
    by_cases h : t = addSyndromes s δ
    · subst t; simp
    · simp [h, Ne.symm h]
  · intro u _ hu
    rw [← mul_assoc (referenceProjector R hL s), ← mul_assoc (referenceProjector R hL s),
      referenceProjector_mul, ite_eq_right (Ne.symm hu)]
    simp
  · simp

theorem sectorProjection_comp (hL : 5 ≤ L) (δ δ' : Syndrome (L := L))
    (Y : RefOperator L R) :
    sectorProjection hL δ (sectorProjection hL δ' Y) =
      if δ = δ' then sectorProjection hL δ Y else 0 := by
  change (∑ s : Syndrome (L := L), referenceProjector R hL s * sectorProjection hL δ' Y *
    referenceProjector R hL (addSyndromes s δ)) = _
  simp_rw [sectorProjection_block]
  have h (s : Syndrome (L := L)) :
      addSyndromes s δ = addSyndromes s δ' ↔ δ = δ' :=
    (addSyndromes_involutive s).injective.eq_iff
  simp_rw [h]
  by_cases he : δ = δ' <;> simp [he, sectorProjection]

/-- A physical Pauli with syndrome δ, tensored with the reference identity. -/
def referenceSyndromeShift (R : Type*) [DecidableEq R]
    (hL : 5 ≤ L) (δ : Syndrome (L := L)) : RefOperator L R :=
  r1bNativeCorrection (canonicalR1BShortBranchDataExtension hL) hL δ ⊗ₖ (1 : Matrix R R ℂ)

theorem referenceSyndromeShift_unitary (hL : 5 ≤ L) (δ : Syndrome (L := L)) :
    (referenceSyndromeShift R hL δ).conjTranspose * referenceSyndromeShift R hL δ = 1 := by
  unfold referenceSyndromeShift
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    r1bNativeCorrection_unitary, Matrix.mul_one, Matrix.one_kronecker_one]

theorem referenceSyndromeShift_conjugates (hL : 5 ≤ L) (s δ : Syndrome (L := L)) :
    referenceSyndromeShift R hL δ * referenceProjector R hL s *
      (referenceSyndromeShift R hL δ).conjTranspose =
      referenceProjector R hL (addSyndromes s δ) := by
  unfold referenceSyndromeShift referenceProjector
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    r1bNativeCorrection_conjugates_projector _ hL δ s (addSyndromes s δ) rfl]

/-- Convert a difference-δ block into a diagonal block by right translation. -/
theorem shifted_block_eq_diagonal (hL : 5 ≤ L) (s δ : Syndrome (L := L))
    (Y : RefOperator L R) :
    referenceProjector R hL s * Y * referenceProjector R hL (addSyndromes s δ) =
      referenceProjector R hL s * (Y * referenceSyndromeShift R hL δ) *
        referenceProjector R hL s * (referenceSyndromeShift R hL δ).conjTranspose := by
  rw [← referenceSyndromeShift_conjugates]
  simp only [mul_assoc]

end
end PaperA.SyndromeSectors
-/
-- P1 END PaperA.SyndromeSectors

-- P1 SOURCE PaperA.SyndromeTraceNorm block
/-
module

public import PaperA.NativeDavies
public import PaperA.TraceNorm

/-! Lemma G.6 of P1 (`ae:lem:sector`), including the loss-free trace-norm
estimate for a physical syndrome difference and any finite reference. -/

@[expose] public section
namespace PaperA.SyndromeTraceNorm
noncomputable section

open scoped BigOperators Classical Kronecker Matrix
open PaperA.Cubical PaperA.ThermalFrame PaperA.LocalAgreement
open PaperA.NativeCheckAlgebra PaperA.NativeDavies PaperA.SyndromeSectors PaperA.TraceNorm

variable {L : ℕ} [NeZero L] {R : Type*} [Fintype R] [DecidableEq R]

/-- G.6(b) for the actual native projectors tensored with a reference identity. -/
theorem referenceSyndromeBlockTraceNorm_le (hL : 5 ≤ L) (δ : Syndrome (L := L))
    (Y : RefOperator L R) :
    (∑ s : Syndrome (L := L), traceNorm
      (referenceProjector R hL s * Y * referenceProjector R hL (addSyndromes s δ))) ≤
      traceNorm Y := by
  let P := referenceProjector R hL
  let Q := fun s => P (addSyndromes s δ)
  have hPstar (s : Syndrome (L := L)) : (P s)ᴴ = P s := by
    simp [P, referenceProjector, Matrix.conjTranspose_kronecker, nativeSyndromeProjector_selfAdjoint]
  have hQstar (s : Syndrome (L := L)) : (Q s)ᴴ = Q s := hPstar _
  have hinv : Function.Involutive (fun s => addSyndromes s δ) := by
    intro s
    apply Subtype.ext
    change (s.val + δ.val) + δ.val = s.val
    rw [add_assoc, ZModModule.add_self, add_zero]
  have hQmul (s t : Syndrome (L := L)) : Q s * Q t = if s = t then Q s else 0 := by
    change referenceProjector R hL (addSyndromes s δ) *
      referenceProjector R hL (addSyndromes t δ) = _
    rw [referenceProjector_mul]
    by_cases he : s = t
    · subst t
      simp [Q, P]
    · have hne := hinv.injective.ne he
      simp [he, hne]
  have hQsum : ∑ s, Q s = 1 :=
    (Equiv.sum_comp (hinv.toPerm (fun s => addSyndromes s δ)) P).trans
      (referenceProjectors_complete (R := R) hL)
  exact sum_traceNorm_blocks_le P Q hPstar hQstar (referenceProjector_mul hL) hQmul hQsum Y

/-- All statements of P1 Lemma G.6, for the complete Davies generator and
an arbitrary finite reference. -/
theorem syndromeDifferenceSectors (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (HLS : NativeOperator L) (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS)
    (rate : ThermalDynamics.SingleFaceLabel L → ℝ → ℝ) (Y : RefOperator L R) :
    (∑ δ : Syndrome (L := L), sectorProjection hL δ Y) = Y ∧
    sectorProjection hL zeroSyndrome Y = syndromePinching hL Y ∧
    (∀ δ δ' : Syndrome (L := L),
      sectorProjection hL δ (sectorProjection hL δ' Y) =
        if δ = δ' then sectorProjection hL δ Y else 0) ∧
    (∀ δ : Syndrome (L := L),
      sectorProjection hL δ (referenceDaviesGenerator hL wX wZ HLS rate Y) =
        referenceDaviesGenerator hL wX wZ HLS rate (sectorProjection hL δ Y)) ∧
    (∀ δ : Syndrome (L := L),
      (∑ s : Syndrome (L := L), traceNorm (referenceProjector R hL s * Y *
        referenceProjector R hL (addSyndromes s δ))) ≤ traceNorm Y) :=
  ⟨sectorProjection_sum hL Y, sectorProjection_zero hL Y,
    fun δ δ' => sectorProjection_comp hL δ δ' Y,
    fun δ => referenceDaviesGenerator_commutes_sector hL wX wZ HLS ha hs rate δ Y,
    fun δ => referenceSyndromeBlockTraceNorm_le hL δ Y⟩

end
end PaperA.SyndromeTraceNorm
-/
-- P1 END PaperA.SyndromeTraceNorm

-- P1 SOURCE PaperA.TraceNorm block
/-
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! The finite-dimensional trace norm and its real trace-pairing dual
characterization, with a contraction attaining the bound. -/

@[expose] public section
namespace PaperA.TraceNorm
noncomputable section

open scoped BigOperators Classical ComplexOrder Matrix
open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The sum of the singular values of a complex matrix. -/
def traceNorm (A : Matrix n n ℂ) : ℝ :=
  ∑ i, Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues i)

/-- A contraction in the Euclidean operator norm. -/
def IsContraction (V : Matrix n n ℂ) : Prop :=
  (1 - Vᴴ * V).PosSemidef

/-- The real trace pairing, used for the dual characterization. -/
def tracePairing (V A : Matrix n n ℂ) : ℝ :=
  (Matrix.trace (Vᴴ * A)).re

private theorem re_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  simpa only [Complex.reCLM_apply] using map_sum Complex.reCLM f s

private theorem unitary_adjoint_mul (U : Matrix.unitaryGroup n ℂ) :
    (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 :=
  Unitary.coe_star_mul_self U

private theorem unitary_mul_adjoint (U : Matrix.unitaryGroup n ℂ) :
    (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 :=
  Unitary.coe_mul_star_self U

omit [DecidableEq n] in
private theorem gram_mul (A B : Matrix n n ℂ) :
    (A * B)ᴴ * (A * B) = Bᴴ * (Aᴴ * A) * B := by
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

private theorem gram_diagonal (A : Matrix n n ℂ) :
    let h := Matrix.isHermitian_conjTranspose_mul_self A
    let U : Matrix n n ℂ := h.eigenvectorUnitary
    (A * U)ᴴ * (A * U) = Matrix.diagonal (fun i => (h.eigenvalues i : ℂ)) := by
  dsimp only
  rw [gram_mul]
  simpa only [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
    Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using
    (Matrix.isHermitian_conjTranspose_mul_self A).conjStarAlgAut_star_eigenvectorUnitary

private theorem trace_pairing_right_unitary (V A : Matrix n n ℂ) (U : Matrix.unitaryGroup n ℂ) :
    tracePairing (V * (U : Matrix n n ℂ)) (A * (U : Matrix n n ℂ)) = tracePairing V A := by
  unfold tracePairing
  congr 1
  let W : Matrix n n ℂ := U
  have hw : (V * W)ᴴ * (A * W) = Wᴴ * (Vᴴ * A) * W := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hw, Matrix.trace_mul_comm (Wᴴ * (Vᴴ * A)) W, ← Matrix.mul_assoc, unitary_mul_adjoint U,
    Matrix.one_mul]

omit [DecidableEq n] in
private theorem real_gram_diag (A : Matrix n n ℂ) (i : n) :
    ((Aᴴ * A) i i).re = ∑ j, ‖A j i‖ ^ 2 := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, re_sum, Complex.star_def,
    Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Each contraction's pairing is bounded by the trace norm. -/
theorem tracePairing_le_traceNorm (V A : Matrix n n ℂ) (hV : IsContraction V) :
    tracePairing V A ≤ traceNorm A := by
  let h := Matrix.isHermitian_conjTranspose_mul_self A
  let U := h.eigenvectorUnitary
  let W : Matrix n n ℂ := U
  let X := V * W
  let Y := A * W
  have hY : Yᴴ * Y = Matrix.diagonal (fun i => (h.eigenvalues i : ℂ)) := gram_diagonal A
  have hX : (1 - Xᴴ * X).PosSemidef := by
    have hc := hV.conjTranspose_mul_mul_same W
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, unitary_adjoint_mul U, ← gram_mul] at hc
    exact hc
  have hx (i : n) : (∑ j, ‖X j i‖ ^ 2) ≤ 1 := by
    have hc := (RCLike.nonneg_iff.mp (hX.diag_nonneg (i := i))).1
    change 0 ≤ ((1 - Xᴴ * X) i i).re at hc
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re,
      real_gram_diag] at hc
    linarith
  have hy (i : n) : (∑ j, ‖Y j i‖ ^ 2) = h.eigenvalues i := by
    rw [← real_gram_diag, hY, Matrix.diagonal_apply_eq, Complex.ofReal_re]
  have entry (i : n) : ((Xᴴ * Y) i i).re ≤ Real.sqrt (h.eigenvalues i) := calc
    _ = ∑ j, (star (X j i) * Y j i).re := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, re_sum]
    _ ≤ ∑ j, ‖X j i‖ * ‖Y j i‖ := by
      apply Finset.sum_le_sum
      intro j _
      simpa only [norm_mul, Complex.star_def, Complex.norm_conj] using
        Complex.re_le_norm (star (X j i) * Y j i)
    _ ≤ √(∑ j, ‖X j i‖ ^ 2) * √(∑ j, ‖Y j i‖ ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
    _ ≤ _ := by
      rw [hy i]
      have hsqrt : √(∑ j, ‖X j i‖ ^ 2) ≤ 1 := by
        simpa using Real.sqrt_le_sqrt (hx i)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg (h.eigenvalues i))
  rw [← trace_pairing_right_unitary V A U]
  simp only [tracePairing, Matrix.trace, Matrix.diag, re_sum, traceNorm]
  exact Finset.sum_le_sum fun i _ => entry i

private theorem inv_sqrt_mul (x : ℝ) (hx : 0 ≤ x) : (√x)⁻¹ * x = √x := by
  by_cases h : √x = 0
  · simp [h]
  · field_simp [h]
    nlinarith [Real.sq_sqrt hx]

/-- A contraction attains the trace norm in the trace pairing. This
construction uses the inverse square roots on the nonzero singular values. -/
theorem exists_contraction_tracePairing (A : Matrix n n ℂ) :
    ∃ V : Matrix n n ℂ, IsContraction V ∧ tracePairing V A = traceNorm A := by
  let h := Matrix.isHermitian_conjTranspose_mul_self A
  let U := h.eigenvectorUnitary
  let W : Matrix n n ℂ := U
  let d (i : n) : ℝ := (√(h.eigenvalues i))⁻¹
  let D : Matrix n n ℂ := Matrix.diagonal (fun i => (d i : ℂ))
  let B := A * W
  let V := B * D * Wᴴ
  have hD : Dᴴ = D := by
    change (Matrix.diagonal (fun i => (d i : ℂ)))ᴴ = Matrix.diagonal _
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    simp
  have hB : Bᴴ * B = Matrix.diagonal (fun i => (h.eigenvalues i : ℂ)) := gram_diagonal A
  have hinv (i : n) : d i * h.eigenvalues i = √(h.eigenvalues i) :=
    inv_sqrt_mul _ (Matrix.eigenvalues_conjTranspose_mul_self_nonneg A i)
  let θ (i : n) : ℝ := d i * h.eigenvalues i * d i
  have hθ (i : n) : θ i ≤ 1 := by
    change d i * h.eigenvalues i * d i ≤ 1
    rw [hinv]
    by_cases hz : √(h.eigenvalues i) = 0 <;> simp [d, hz]
  have hV : Vᴴ * V = W * Matrix.diagonal (fun i => (θ i : ℂ)) * Wᴴ := calc
    _ = W * (D * (Bᴴ * B) * D) * Wᴴ := by
      simp only [V, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hD, Matrix.mul_assoc]
    _ = _ := by
      rw [hB]
      simp only [D, Matrix.diagonal_mul_diagonal, θ, Complex.ofReal_mul]
  have htrace : Matrix.trace (Vᴴ * A) = Matrix.trace (D * (Bᴴ * B)) := by
    have hv : Vᴴ * A = W * (D * (Bᴴ * A)) := by
      simp only [V, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hD, Matrix.mul_assoc]
    rw [hv, Matrix.trace_mul_comm W (D * (Bᴴ * A))]
    simp only [B, Matrix.mul_assoc]
  refine ⟨V, ?_, ?_⟩
  · have hpos : (Matrix.diagonal (fun i => ((1 - θ i : ℝ) : ℂ))).PosSemidef :=
      Matrix.PosSemidef.diagonal (fun i => by
        change (0 : ℂ) ≤ (↑(1 - θ i : ℝ) : ℂ)
        exact RCLike.ofReal_nonneg.mpr (sub_nonneg.mpr (hθ i)))
    have hsub : (1 : Matrix n n ℂ) - Matrix.diagonal (fun i => (θ i : ℂ)) =
        Matrix.diagonal (fun i => ((1 - θ i : ℝ) : ℂ)) := by
      rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
      congr 1
      funext i
      simp
    have hW : W * (1 : Matrix n n ℂ) * Wᴴ = 1 := by
      rw [Matrix.mul_one, unitary_mul_adjoint U]
    change (1 - Vᴴ * V).PosSemidef
    have he : 1 - Vᴴ * V = W * Matrix.diagonal (fun i => ((1 - θ i : ℝ) : ℂ)) * Wᴴ := by
      rw [hV, ← hsub, Matrix.mul_sub, Matrix.sub_mul, hW]
    rw [he]
    exact hpos.mul_mul_conjTranspose_same W
  · unfold tracePairing traceNorm
    rw [htrace, hB]
    simp only [D, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, re_sum,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    exact Finset.sum_congr rfl fun i _ => hinv i

theorem traceNorm_nonneg (A : Matrix n n ℂ) : 0 ≤ traceNorm A :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

@[simp] theorem traceNorm_zero : traceNorm (0 : Matrix n n ℂ) = 0 := by
  obtain ⟨V, _, hV⟩ := exists_contraction_tracePairing (0 : Matrix n n ℂ)
  simpa [tracePairing] using hV.symm

theorem traceNorm_add_le (A B : Matrix n n ℂ) :
    traceNorm (A + B) ≤ traceNorm A + traceNorm B := by
  obtain ⟨V, hV, h⟩ := exists_contraction_tracePairing (A + B)
  rw [← h]
  simpa [tracePairing, Matrix.mul_add] using
    add_le_add (tracePairing_le_traceNorm V A hV) (tracePairing_le_traceNorm V B hV)

theorem traceNorm_sum_le {ι : Type*} (s : Finset ι) (A : ι → Matrix n n ℂ) :
    traceNorm (∑ i ∈ s, A i) ≤ ∑ i ∈ s, traceNorm (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (traceNorm_add_le _ _).trans (add_le_add (le_refl _) ih)

private theorem traceNorm_smul_le (c : ℂ) (A : Matrix n n ℂ) :
    traceNorm (c • A) ≤ ‖c‖ * traceNorm A := by
  by_cases hc : c = 0
  · simp [hc]
  obtain ⟨V, hV, he⟩ := exists_contraction_tracePairing (c • A)
  let z : ℂ := c / (‖c‖ : ℂ)
  let W := (star z) • V
  have hn : ‖z‖ = 1 := by
    change ‖c / (‖c‖ : ℂ)‖ = 1
    rw [Complex.norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg c),
      div_self (norm_ne_zero_iff.mpr hc)]
  have hz : star z * z = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hn]
    norm_num
  have hW : IsContraction W := by
    unfold IsContraction W
    unfold IsContraction at hV
    simpa only [Matrix.conjTranspose_smul, star_star, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hz, one_smul] using hV
  have hscale : z * (‖c‖ : ℂ) = c :=
    div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc))
  have hpair : tracePairing V (c • A) = ‖c‖ * tracePairing W A := by
    unfold tracePairing W
    simp only [Matrix.mul_smul, Matrix.conjTranspose_smul, star_star, Matrix.smul_mul,
      Matrix.trace_smul, smul_eq_mul, ← Complex.re_ofReal_mul]
    rw [← mul_assoc, mul_comm (‖c‖ : ℂ) z, hscale]
  rw [← he, hpair]
  exact mul_le_mul_of_nonneg_left (tracePairing_le_traceNorm W A hW) (norm_nonneg c)

theorem traceNorm_smul (c : ℂ) (A : Matrix n n ℂ) :
    traceNorm (c • A) = ‖c‖ * traceNorm A := by
  apply le_antisymm (traceNorm_smul_le c A)
  by_cases hc : c = 0
  · simp [hc]
  have h := traceNorm_smul_le c⁻¹ (c • A)
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul, norm_inv, ← div_eq_inv_mul] at h
  rw [mul_comm]
  exact (le_div_iff₀ (norm_pos_iff.mpr hc)).mp h

private theorem traceNorm_unitary_conj_le (U : Matrix.unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    traceNorm ((U : Matrix n n ℂ) * A * (U : Matrix n n ℂ)ᴴ) ≤ traceNorm A := by
  let W : Matrix n n ℂ := U
  obtain ⟨V, hV, he⟩ := exists_contraction_tracePairing (W * A * Wᴴ)
  let T := Wᴴ * V * W
  have hg : Tᴴ * T = Wᴴ * (Vᴴ * V) * W := by
    have hW : W * Wᴴ = 1 := unitary_mul_adjoint U
    simp only [T, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, mul_assoc]
    rw [← mul_assoc W Wᴴ, hW, one_mul]
  have hT : IsContraction T := by
    have hW : Wᴴ * W = 1 := unitary_adjoint_mul U
    have hc : 1 - Tᴴ * T = Wᴴ * (1 - Vᴴ * V) * W := by
      rw [hg, Matrix.mul_sub, Matrix.sub_mul, mul_one, hW]
    unfold IsContraction at hV ⊢
    rw [hc]
    simpa only [Matrix.conjTranspose_conjTranspose] using hV.mul_mul_conjTranspose_same Wᴴ
  change traceNorm (W * A * Wᴴ) ≤ _
  rw [← he]
  have hp : tracePairing V (W * A * Wᴴ) = tracePairing T A := by
    unfold tracePairing
    congr 1
    rw [← mul_assoc (Vᴴ) (W * A) (Wᴴ), Matrix.trace_mul_comm]
    simp [T, Matrix.conjTranspose_mul, mul_assoc]
  rw [hp]
  exact tracePairing_le_traceNorm T A hT

theorem traceNorm_unitary_conj (U : Matrix.unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    traceNorm ((U : Matrix n n ℂ) * A * (U : Matrix n n ℂ)ᴴ) = traceNorm A := by
  apply le_antisymm (traceNorm_unitary_conj_le U A)
  have h := traceNorm_unitary_conj_le (star U) ((U : Matrix n n ℂ) * A * (U : Matrix n n ℂ)ᴴ)
  let W : Matrix n n ℂ := U
  change traceNorm (Wᴴ * (W * A * Wᴴ) * Wᴴᴴ) ≤ traceNorm (W * A * Wᴴ) at h
  have hl : Wᴴ * W = 1 := unitary_adjoint_mul U
  rw [Matrix.conjTranspose_conjTranspose, ← mul_assoc Wᴴ (W * A) Wᴴ,
    ← mul_assoc Wᴴ W A, hl, one_mul, mul_assoc A Wᴴ W, hl, mul_one] at h
  exact h

private theorem complement_posSemidef (P : Matrix n n ℂ)
    (hP : Pᴴ = P) (hidem : P * P = P) : (1 - P).PosSemidef := by
  have he : (1 - P)ᴴ * (1 - P) = 1 - P := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hidem]
    abel
  rw [← he]
  exact Matrix.posSemidef_conjTranspose_mul_self (1 - P)

/-- Sandwiching by a rectangular isometry is trace-norm contractive. -/
theorem traceNorm_isometry_conj_le {m : Type*} [Fintype m] [DecidableEq m]
    (U : Matrix m n ℂ) (hU : Uᴴ * U = 1) (A : Matrix n n ℂ) :
    traceNorm (U * A * Uᴴ) ≤ traceNorm A := by
  obtain ⟨W, hW, hpair⟩ := exists_contraction_tracePairing (U * A * Uᴴ)
  let P := U * Uᴴ
  let T := Uᴴ * W * U
  have hPstar : Pᴴ = P := by simp [P, Matrix.conjTranspose_mul]
  have hPmul : P * P = P := by
    change (U * Uᴴ) * (U * Uᴴ) = U * Uᴴ
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]
  have hdefect : 1 - Tᴴ * T =
      Uᴴ * ((1 - Wᴴ * W) + Wᴴ * (1 - P) * W) * U := by
    simp only [T, P, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, Matrix.mul_assoc, ← hU]
    abel
  have hT : IsContraction T := by
    unfold IsContraction at hW ⊢
    have hcomp := (complement_posSemidef P hPstar hPmul).conjTranspose_mul_mul_same W
    rw [hdefect]
    exact (hW.add hcomp).conjTranspose_mul_mul_same U
  rw [← hpair]
  have htrace : tracePairing W (U * A * Uᴴ) = tracePairing T A := by
    unfold tracePairing
    congr 1
    rw [← Matrix.mul_assoc Wᴴ (U * A) Uᴴ, Matrix.trace_mul_comm]
    simp only [T, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [htrace]
  exact tracePairing_le_traceNorm T A hT

/-- Orthogonal output projectors distinguish all signs in a real linear
combination. They need only span a subspace of the output space. -/
theorem sum_abs_le_traceNorm_of_orthogonal_projections {ι : Type*} [Fintype ι]
    (P : ι → Matrix n n ℂ) (b : ι → ℝ)
    (hstar : ∀ i, (P i)ᴴ = P i) (htrace : ∀ i, Matrix.trace (P i) = 1)
    (hmul : ∀ i j, P i * P j = if i = j then P i else 0) :
    (∑ i, |b i|) ≤ traceNorm (∑ i, (b i : ℂ) • P i) := by
  let e (i : ι) : ℝ := if 0 ≤ b i then 1 else -1
  let W := ∑ i, (e i : ℂ) • P i
  have comb_mul (a c : ι → ℂ) :
      (∑ i, a i • P i) * (∑ i, c i • P i) = ∑ i, (a i * c i) • P i := by
    rw [Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.mul_sum, Finset.sum_eq_single i]
    · rw [Matrix.smul_mul, Matrix.mul_smul, hmul, ite_eq_left rfl, smul_smul]
    · intro j _ hj
      rw [Matrix.smul_mul, Matrix.mul_smul, hmul, ite_eq_right (Ne.symm hj), smul_zero, smul_zero]
    · simp
  have hWstar : Wᴴ = W := by
    simp only [W, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, hstar, Complex.star_def,
      Complex.conj_ofReal]
  have hGram : Wᴴ * W = ∑ i, P i := by
    rw [hWstar, show W = ∑ i, (e i : ℂ) • P i from rfl, comb_mul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : 0 ≤ b i <;> simp [e, h]
  have hPstar : (∑ i, P i)ᴴ = ∑ i, P i := by
    simp only [Matrix.conjTranspose_sum, hstar]
  have hPmul : (∑ i, P i) * (∑ i, P i) = ∑ i, P i := by
    simpa only [one_smul, mul_one] using comb_mul (fun _ => 1) (fun _ => 1)
  have hW : IsContraction W := by
    rw [IsContraction, hGram]
    exact complement_posSemidef _ hPstar hPmul
  have hpair : tracePairing W (∑ i, (b i : ℂ) • P i) = ∑ i, |b i| := by
    rw [tracePairing, hWstar, show W = ∑ i, (e i : ℂ) • P i from rfl, comb_mul]
    simp only [Matrix.trace_sum, re_sum, Matrix.trace_smul, htrace, smul_eq_mul, mul_one,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : 0 ≤ b i
    · simp [e, h, abs_of_nonneg h]
    · simp [e, h, abs_of_neg (lt_of_not_ge h)]
  rw [← hpair]
  exact tracePairing_le_traceNorm _ _ hW

/-- The sum of trace norms of blocks selected by two indexed orthogonal
families is bounded by the trace norm of the original matrix. -/
theorem sum_traceNorm_blocks_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Q : ι → Matrix n n ℂ)
    (hPstar : ∀ i, (P i)ᴴ = P i) (hQstar : ∀ i, (Q i)ᴴ = Q i)
    (hPmul : ∀ i j, P i * P j = if i = j then P i else 0)
    (hQmul : ∀ i j, Q i * Q j = if i = j then Q i else 0)
    (hQsum : ∑ i, Q i = 1) (A : Matrix n n ℂ) :
    (∑ i, traceNorm (P i * A * Q i)) ≤ traceNorm A := by
  choose V hV using fun i => exists_contraction_tracePairing (P i * A * Q i)
  let W (i : ι) := P i * V i * Q i
  let S := ∑ i, W i
  have gramTerm (i j : ι) : (W i)ᴴ * W j =
      if i = j then Q i * (V i)ᴴ * P i * V i * Q i else 0 := by
    have he : (W i)ᴴ * W j = (Q i * (V i)ᴴ) * (P i * P j) * (V j * Q j) := by
      simp only [W, Matrix.conjTranspose_mul, hPstar, hQstar, mul_assoc]
    rw [he, hPmul i j]
    by_cases h : i = j
    · subst j
      simp [mul_assoc]
    · simp [h]
  have hGram : Sᴴ * S = ∑ i, Q i * (V i)ᴴ * P i * V i * Q i := by
    change (∑ i, W i)ᴴ * (∑ i, W i) = _
    rw [Matrix.conjTranspose_sum, Matrix.sum_mul]
    simp_rw [Matrix.mul_sum, gramTerm]
    simp
  have hComp (i : ι) : (1 - (V i)ᴴ * P i * V i).PosSemidef := by
    have hp : (P i * P i) = P i := by rw [hPmul i i, ite_eq_left rfl]
    have hc := (complement_posSemidef (P i) (hPstar i) hp).conjTranspose_mul_mul_same (V i)
    have hsum : (1 - (V i)ᴴ * V i) + (V i)ᴴ * (1 - P i) * V i =
        1 - (V i)ᴴ * P i * V i := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      abel
    exact hsum ▸ (hV i).1.add hc
  have hS : IsContraction S := by
    have term (i : ι) :
        Q i * (1 - (V i)ᴴ * P i * V i) * Q i =
          Q i - Q i * (V i)ᴴ * P i * V i * Q i := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hQmul i i, ite_eq_left rfl]
      simp only [mul_assoc]
    have he : 1 - Sᴴ * S = ∑ i, Q i * (1 - (V i)ᴴ * P i * V i) * Q i := by
      simp_rw [hGram, term, Finset.sum_sub_distrib, hQsum]
    change (1 - Sᴴ * S).PosSemidef
    rw [he]
    apply Matrix.posSemidef_sum
    intro i _
    simpa only [hQstar i] using (hComp i).conjTranspose_mul_mul_same (Q i)
  have traceTerm (i : ι) : Matrix.trace ((W i)ᴴ * A) =
      Matrix.trace ((V i)ᴴ * (P i * A * Q i)) := by
    have he : (W i)ᴴ * A = Q i * ((V i)ᴴ * (P i * A)) := by
      simp only [W, Matrix.conjTranspose_mul, hQstar, hPstar, mul_assoc]
    rw [he, Matrix.trace_mul_comm (Q i)]
    simp only [mul_assoc]
  calc
    (∑ i, traceNorm (P i * A * Q i)) = ∑ i, tracePairing (V i) (P i * A * Q i) := by
      exact Finset.sum_congr rfl fun i _ => (hV i).2.symm
    _ = tracePairing S A := by
      simp only [tracePairing, S, Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.trace_sum,
        re_sum, traceTerm]
    _ ≤ traceNorm A := tracePairing_le_traceNorm S A hS

end
end PaperA.TraceNorm
-/
-- P1 END PaperA.TraceNorm
