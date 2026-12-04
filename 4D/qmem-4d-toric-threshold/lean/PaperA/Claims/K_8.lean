module

public import PaperA.RelaySourceResolvent
public import PaperA.RelaySpectatorScan

/-!
# K.8 · Tuple reconstruction and marginal density

Paper label: relay:lem:density.

Checked Lean declarations:
- `PaperA.Relay.Tube.relay_scan_active_partner_mass_le`
- `PaperA.Relay.Scan.relay_actual_global_slot_density_with_raw_cap_of_strict_cold`

The following Lean source blocks belong to this result. The build restores each
block to its original module so that shared imports and private declarations
retain their original scope.
-/

-- P1 SOURCE PaperA.FKSlabFineRectangle block
/-
module

public import PaperA.FKSlabFineJointBad
public import PaperA.RectangleSiteSeparation

/-! Appendix I's planar crossing bound on injectively lifted fine rectangles. -/

@[expose] public section
namespace PaperA.FK.SlabEnlargement

noncomputable section
open scoped Classical
open PaperA.FiniteBadEvents

variable {L h s W H : ℕ} [NeZero L]

/-- Consecutive cyclic columns and rows, starting at an arbitrary fine site.
The lift may cross either periodic cut. -/
def slabFineRectangle [NeZero (L/h)] (start : SlabFineSite L h)
    (width : W ≤ L/h) (height : H ≤ L/h) : RectangleSite W H ↪ SlabFineSite L h where
  toFun x := (start.1+Fin.castLE width x.1, start.2+Fin.castLE height x.2)
  inj' := by
    intro x y he
    have xeq := add_left_cancel (congrArg Prod.fst he)
    have yeq := add_left_cancel (congrArg Prod.snd he)
    exact Prod.ext (Fin.castLE_injective width xeq) (Fin.castLE_injective height yeq)

set_option maxHeartbeats 1200000 in
/-- Transport the joint bad-site estimate through an injective rectangle
lift, and apply the proved planar bad-star alternative. -/
theorem slabFine_rectangle_failure_le (fit : 2*s+1 ≤ L) {R : ℕ}
    (rect : RectangleSite W H ↪ SlabFineSite L h) (hW : 0 < W) (hH : 0 < H)
    {p σ : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (hσ : 0 ≤ σ ∧ σ ≤ 1)
    (joint : ∀ A : Finset (SlabFineSite L h),
      eventMass (slabPairMass L (2*s+3) p σ)
        (allBad (fun u x => ¬ slabFineSiteGood fit R u x) A) ≤ (1/32 : ℝ)^A.card) :
    eventMass (slabPairMass L (2*s+3) p σ)
      (fun x => ¬ hasGoodLeftRight (fun v => slabFineSiteGood fit R (rect v) x)) ≤
      (W : ℝ) * (1/4 : ℝ)^H := by
  let bad (v : RectangleSite W H) (x : Finset (Edge L (2*s+3)) × Finset (Edge L (2*s+3))) :=
    ¬ slabFineSiteGood fit R (rect v) x
  have localJoint (A : Finset (RectangleSite W H)) :
      eventMass (slabPairMass L (2*s+3) p σ) (allBad bad A) ≤ (1/32 : ℝ)^A.card := by
    have same : allBad bad A = allBad (fun u x => ¬ slabFineSiteGood fit R u x) (A.map rect) := by
      funext x
      apply propext
      constructor
      · intro h u hu
        obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hu
        exact h v hv
      · intro h u hu
        exact h (rect u) (Finset.mem_map_of_mem rect hu)
    rw [same, ← Finset.card_map (f := rect)]
    exact joint (A.map rect)
  simpa only [bad, not_not] using rectangle_good_crossing_failure_le
    (slabPairMass L (2*s+3) p σ) (slabPairMass_nonneg L (2*s+3) hp hσ)
    W H hW hH bad localJoint

/-- Eq. `sharp:eq:rectangle-crossing` in both orientations of a periodic
fine-grid rectangle. Bottom-to-top is left-to-right in the transposed lift. -/
theorem slabFine_periodic_rectangle_failure_le [NeZero (L/h)] (fit : 2*s+1 ≤ L) {R : ℕ}
    (start : SlabFineSite L h) (width : W ≤ L/h) (height : H ≤ L/h) (hW : 0 < W) (hH : 0 < H)
    {p σ : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (hσ : 0 ≤ σ ∧ σ ≤ 1)
    (joint : ∀ A : Finset (SlabFineSite L h),
      eventMass (slabPairMass L (2*s+3) p σ)
        (allBad (fun u x => ¬ slabFineSiteGood fit R u x) A) ≤ (1/32 : ℝ)^A.card) :
    let rect := slabFineRectangle start width height
    (eventMass (slabPairMass L (2*s+3) p σ)
      (fun x => ¬ hasGoodLeftRight (fun v => slabFineSiteGood fit R (rect v) x)) ≤
      (W : ℝ) * (1/4 : ℝ)^H) ∧
    (eventMass (slabPairMass L (2*s+3) p σ)
      (fun x => ¬ hasGoodLeftRight (fun v : RectangleSite H W => slabFineSiteGood fit R (rect (v.2,v.1)) x)) ≤
      (H : ℝ) * (1/4 : ℝ)^W) := by
  let rect := slabFineRectangle start width height
  let transpose : RectangleSite H W ↪ RectangleSite W H := (Equiv.prodComm _ _).toEmbedding
  exact ⟨slabFine_rectangle_failure_le fit rect hW hH hp hσ joint,
    slabFine_rectangle_failure_le fit (transpose.trans rect) hH hW hp hσ joint⟩

end
end PaperA.FK.SlabEnlargement
-/
-- P1 END PaperA.FKSlabFineRectangle

-- P1 SOURCE PaperA.IsingStaticAxialFourier block
/-
module

public import PaperA.IsingStaticAxialSymmetry
public import PaperA.IsingStaticProtectionFiniteEnvelope

/-! Fourier inversion gives axial dominance once the odd slice has
nonnegative Fourier coefficients. The native cyclic transfer identity
and its positivity are kept in the stated input proposition. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators Topology
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising
open Filter

private theorem sum_binary_characters {I : Type*} [Fintype I] (q : Bits I) :
    (∑ s : Bits I, spinSign (dotProduct q s)) = if q = 0 then 2 ^ Fintype.card I else 0 := by
  let G : Graph I Empty := ⟨Empty.elim,Empty.elim⟩
  have h := highTemp_spin_expansion G (fun _ => 0) q
  have hs : sourceSum G (fun _ => 0) q = if q = 0 then 1 else 0 := by
    unfold sourceSum
    have onlyEmpty (S : Finset Empty) : S = ∅ := by
      ext e
      exact Empty.elim e
    rw [Finset.sum_eq_single (∅ : Finset Empty)]
    · have hzero : (incident G).mulVecLin (edgeBits (∅ : Finset Empty)) = 0 := by
        funext i
        simp [Matrix.mulVec,dotProduct]
      simp [hzero,sourceWeight,eq_comm]
    · intro S _ hne
      exact False.elim (hne (onlyEmpty S))
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
  have hw (s : Bits I) : highTempSpinWeight G (fun _ => 0) s = 1 := by simp [highTempSpinWeight]
  simp only [hw,mul_one,hs] at h
  by_cases hq : q = 0 <;> simpa only [hq,ite_true,ite_false,mul_one,mul_zero] using h

def binaryFourier {I : Type*} [Fintype I] (z : Bits I → ℝ) (χ : Bits I) : ℝ :=
  ∑ k, spinSign (dotProduct χ k) * z k

theorem binary_fourier_inversion {I : Type*} [Fintype I] (z : Bits I → ℝ) (b : Bits I) :
    (∑ χ, spinSign (dotProduct χ b) * binaryFourier z χ) =
      (2 : ℝ)^Fintype.card I * z b := by
  unfold binaryFourier
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have term (k : Bits I) :
      (∑ χ : Bits I, spinSign (dotProduct χ b) * (spinSign (dotProduct χ k) * z k)) =
        (if k = b then (2 : ℝ)^Fintype.card I else 0) * z k := by
    have hsum : (∑ χ : Bits I, spinSign (dotProduct χ b) * (spinSign (dotProduct χ k) * z k)) =
        (∑ χ : Bits I, spinSign (dotProduct (b+k) χ)) * z k := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro χ _
      rw [← mul_assoc,← spinSign_add,← dotProduct_add,dotProduct_comm χ]
    have hzero : b+k = 0 ↔ k = b := by
      constructor
      · intro h
        exact add_left_cancel (h.trans (ZModModule.add_self b).symm)
      · rintro rfl
        exact ZModModule.add_self _
    rw [hsum,sum_binary_characters,if_congr hzero rfl rfl]
  simp_rw [term]
  rw [Finset.sum_eq_single b]
  · simp
  · intro k _ hne
    simp [hne]
  · simp

theorem binary_fourier_nonneg_implies_zero_max {I : Type*} [Fintype I] (z : Bits I → ℝ)
    (hz : ∀ χ, 0 ≤ binaryFourier z χ) (b : Bits I) : z b ≤ z 0 := by
  have h : (∑ χ, spinSign (dotProduct χ b) * binaryFourier z χ) ≤
      ∑ χ, spinSign (dotProduct χ 0) * binaryFourier z χ := by
    apply Finset.sum_le_sum
    intro χ _
    apply mul_le_mul_of_nonneg_right _ (hz χ)
    have hzero : dotProduct χ (0 : Bits I) = 0 := by simp [dotProduct]
    simp only [hzero,spinSign_zero]
    unfold spinSign
    split <;> norm_num
  rw [binary_fourier_inversion,binary_fourier_inversion] at h
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < (2 : ℝ)^Fintype.card I)).mp h

abbrev TransverseBits (i : Axis) := Bits {j : Axis // j ≠ i}

def oddSliceClass (i : Axis) (k : TransverseBits i) : Bits Axis :=
  fun j => if hj : j = i then 1 else k ⟨j,hj⟩

variable {L : ℕ} [NeZero L]

def PositiveAxialSliceFourier (L : ℕ) [NeZero L] (w : ℝ) : Prop :=
  ∀ (i : Axis) (χ : TransverseBits i),
    0 ≤ binaryFourier (fun k => classPartition (graph L) (fun _ => w) h (oddSliceClass i k)) χ

theorem axial_class_dominance_of_slice_fourier (hL : 5 ≤ L) (w : ℝ)
    (hTrace : PositiveAxialSliceFourier L w) : AxialClassDominance L w := by
  intro b hb
  obtain ⟨i,hi⟩ : ∃ i : Axis, b i = 1 := by
    by_contra! h
    apply hb
    funext j
    exact (bit_eq_zero_or_one (b j)).resolve_right (h j)
  let k : TransverseBits i := fun j => b j.val
  have hk : oddSliceClass i k = b := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [oddSliceClass,hi]
    · simp [oddSliceClass,k,hj]
  have h0 : oddSliceClass i 0 = Pi.single i 1 := by
    funext j
    by_cases hj : j = i <;> simp [oddSliceClass,hj]
  have hn := binary_fourier_nonneg_implies_zero_max
    (fun k => classPartition (graph L) (fun _ => w) h (oddSliceClass i k)) (hTrace i) k
  rw [hk,h0] at hn
  have hden : 0 ≤ classPartition (graph L) (fun _ => w) h 0 := by
    rw [classPartition_eq_evenHomologyClass_sum]
    exact Finset.sum_nonneg fun _ _ => pow_nonneg (Real.exp_nonneg _) _
  apply (div_le_div_of_nonneg_right hn hden).trans
  exact (native_winding_ratio_axis_invariant hL w i 0).le

theorem native_axial_residual_eventually_of_slice_fourier_and_plus {w C c : ℝ}
    (hw : 0 < w) (hC : 0 ≤ C)
    (hTrace : ∀ (L : ℕ) (hL : 5 ≤ L),
      letI : NeZero L := ⟨by omega⟩
      PositiveAxialSliceFourier L w)
    (hPlus : ProtectionMatchedPlus w C c) :
    ∀ᶠ (L : ℕ) in atTop, nativeProtectionResidual w L ≤ nativeProtectionAxialEnvelope w C c L := by
  have hLocal := protectionBondLocality_of_matched_plus hw hPlus
  filter_upwards [eventually_ge_atTop (5 : ℕ),protectionRadius_eventually] with L hL hRad
  have hp : 0 < L := by omega
  letI : NeZero L := ⟨hp.ne'⟩
  letI : NeZero (2*L) := ⟨by omega⟩
  obtain ⟨hLarge,hSmall⟩ := hRad
  have hr : 1 ≤ protectionRadius L := by omega
  have hR : protectionRadius L/4+2 ≤ protectionRadius L := by omega
  have hFit : 2*(protectionRadius L/4+1) < L := by omega
  rw [nativeProtectionResidual,dite_eq_left hp]
  exact native_protection_residual_le_axial_of_dominance hL hr hw hC
    (axial_class_dominance_of_slice_fourier hL w (hTrace L hL))
    (farCavityLocality_of_matched_neighborhoods hL hR hFit (hLocal L hL hLarge hSmall))

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticAxialFourier

-- P1 SOURCE PaperA.IsingStaticAxialSymmetry block
/-
module

public import PaperA.IsingTorusAxes
public import PaperA.IsingStaticMarkedPairSwitch
public import PaperA.RelayFluxTranslation

/-! Coordinate symmetry acts on the static partition sums by permuting
their homology coordinates. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.FK.Torus.IsingGeometry
open PaperA.Ising PaperA.Ising.Torus PaperA.Relay.Current PaperA.Relay.Tube

variable {L : ℕ} [NeZero L]

theorem homology_permute_axis (hL : 5 ≤ L) (p : Equiv.Perm Axis) (A : Finset (Bond L))
    (i : Axis) :
    h (edgeBits (A.map (permuteBond hL p).toEmbedding)) i = h (edgeBits A) (p.symm i) := by
  rw [winding_eq_layerFlux hL,winding_eq_layerFlux hL]
  unfold layerFlux
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro e _
  obtain ⟨⟨d,x⟩,rfl⟩ := (bondAnchorEquiv hL).symm.surjective e
  change (if crossesLayer i (-1) (permuteBond hL p (bondOfAnchor hL d x)) then 1 else 0) =
    (if crossesLayer (p.symm i) (-1) (bondOfAnchor hL d x) then 1 else 0)
  rw [permuteBond_ofAnchor]
  have hEq : p d = i ↔ d = p.symm i := p.eq_symm_apply.symm
  simp only [crossesLayer,bondAnchor_bondOfAnchor,permuteVertex_apply,hEq]

theorem homogeneous_classPartition_eq_sourceEventSum {V E : Type*} [Fintype V] [Fintype E]
    (G : Graph V E) (w : ℝ) (H : Bits E →ₗ[Bit] Bits Axis) (b : Bits Axis) :
    classPartition G (fun _ => w) H b =
      sourceEventSum G (fun _ => Real.exp (-w)) 0 (fun A => H (edgeBits A) = b) := by
  unfold classPartition sourceEventSum
  rw [← Equiv.sum_comp edgeBitsEquiv]
  apply Finset.sum_congr rfl
  intro A _
  have hw : gibbsWeight (fun _ => w) (edgeBits A) = Real.exp (-w)^A.card := by
    rw [gibbsWeight_const_pow]
    change Real.exp (-w) ^ (edgeSupport (edgeBits A)).card = _
    rw [edgeSupport_edgeBits]
  rw [show edgeBitsEquiv A = edgeBits A from rfl,
    hw,show sourceWeight (fun _ : E => Real.exp (-w)) A =
    Real.exp (-w)^A.card by simp [sourceWeight]]
  by_cases he : (incident G).mulVecLin (edgeBits A) = 0 <;> by_cases hh : H (edgeBits A) = b <;>
    simp only [even,he,hh,true_and,false_and,ite_true,ite_false]

theorem classPartition_permute_axis (hL : 5 ≤ L) (p : Equiv.Perm Axis) (w : ℝ) (b : Bits Axis) :
    classPartition (graph L) (fun _ => w) h (b ∘ p.symm) =
      classPartition (graph L) (fun _ => w) h b := by
  rw [homogeneous_classPartition_eq_sourceEventSum,homogeneous_classPartition_eq_sourceEventSum,
    (axisRelabel hL p).sourceEventSum_map]
  have shape (A : Finset (Bond L)) :
      h (edgeBits (A.map (permuteBond hL p).toEmbedding)) = b ∘ p.symm ↔ h (edgeBits A) = b := by
    constructor
    · intro he
      funext i
      have hh := congrFun he (p i)
      rwa [homology_permute_axis hL,Function.comp_apply,p.symm_apply_apply] at hh
    · intro he
      funext i
      rw [homology_permute_axis hL,he]
      rfl
  rw [show (fun A : Finset (Bond L) =>
    h (edgeBits (A.map (axisRelabel hL p).edge.toEmbedding)) = b ∘ p.symm) =
      (fun A => h (edgeBits A) = b) from funext fun A => propext (shape A)]
  rfl

theorem native_winding_ratio_axis_invariant (hL : 5 ≤ L) (w : ℝ) (i j : Axis) :
    nativeWindingRatio (L := L) w i = nativeWindingRatio (L := L) w j := by
  let p := Equiv.swap i j
  have hcomp : (Pi.single i (1 : Bit)) ∘ p.symm = Pi.single j (1 : Bit) := by
    funext d
    have he : p.symm d = i ↔ d = j := by
      rw [p.symm_apply_eq,show p i = j by simp [p]]
    simp only [Function.comp_apply,Pi.single_apply,he]
  have hp := classPartition_permute_axis hL p w (Pi.single i 1)
  rw [hcomp] at hp
  unfold nativeWindingRatio
  rw [hp]

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticAxialSymmetry

-- P1 SOURCE PaperA.IsingStaticCavityCutTrace block
/-
module

public import PaperA.IsingStaticCavityTelescope

/-! A bijective projection of deleted bonds supplies a paired insertion
list for the two cavities. The correlation bound is needed only for a
pair of bonds still deleted in the current prefix. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical
open PaperA.FK

variable {V W E F : Type*} [Fintype V] [Fintype W]
  [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]

private theorem insert_complement (a : E) (D : Finset E) (ha : a ∉ D) :
    (let missing := Finset.univ \ insert a D
     letI : DecidableEq E := Classical.decEq E
     insert a missing) = Finset.univ \ D := by
  dsimp only
  ext e
  by_cases h : e = a
  · subst e
    simp [ha]
  · simp [h]

private theorem paired_trace_of_cut_list (G : Graph V E) (J : Graph W F) (p : F → E)
    {x δ : ℝ} (D : Finset F) (hi : Set.InjOn p (↑D : Set F))
    (hLocal : ∀ T ⊆ D, ∀ e ∈ T,
      |cavityBondCorrelation G (Finset.univ \ T.image p) x (p e) -
        cavityBondCorrelation J (Finset.univ \ T) x e| ≤ δ)
    (l : List F) (hn : l.Nodup) (hs : l.toFinset ⊆ D) :
    PairedCavityTrace G J x δ (Finset.univ \ l.toFinset.image p) (Finset.univ \ l.toFinset)
      (l.map (fun e => (p e,e))) := by
  induction l with
  | nil => exact .nil _ _
  | cons e l ih =>
    have hnd := List.nodup_cons.mp hn
    have had : e ∈ D := hs (by simp)
    have hsub : l.toFinset ⊆ D := fun f hf => hs (by simp [hf])
    have he : e ∉ l.toFinset := by simpa using hnd.1
    have hp : p e ∉ l.toFinset.image p := by
      rintro hm
      obtain ⟨f,hf,h⟩ := Finset.mem_image.mp hm
      exact he ((hi (hsub hf) had h) ▸ hf)
    have hk := hLocal (e :: l).toFinset hs e (by simp)
    rw [List.toFinset_cons,Finset.image_insert] at hk ⊢
    change PairedCavityTrace G J x δ
      (Finset.univ \ insert (p e) (l.toFinset.image p)) (Finset.univ \ insert e l.toFinset)
      ((p e,e) :: l.map (fun e => (p e,e)))
    refine .cons (by simp) (by simp) hk ?_
    rw [insert_complement _ _ hp,insert_complement _ _ he]
    exact ih hnd.2 hsub

private theorem fillCavity_complement (l : List E) (hn : l.Nodup) :
    fillCavity (Finset.univ \ l.toFinset) l = Finset.univ := by
  induction l with
  | nil => simp [fillCavity]
  | cons e l ih =>
    simp only [fillCavity,List.toFinset_cons,List.foldl_cons]
    have he : e ∉ l.toFinset := by simpa using (List.nodup_cons.mp hn).1
    rw [insert_complement _ _ he]
    exact ih (List.nodup_cons.mp hn).2

theorem paired_cavity_ratio_of_bijective_cut (G : Graph V E) (J : Graph W F)
    (p : F → E) {x δ κ : ℝ} (hx : 0 ≤ x) (D : Finset E) (B : Finset F)
    (hp : Set.BijOn p (↑B : Set F) (↑D : Set E))
    (hLocal : ∀ T ⊆ B, ∀ e ∈ T,
      |cavityBondCorrelation G (Finset.univ \ T.image p) x (p e) -
        cavityBondCorrelation J (Finset.univ \ T) x e| ≤ δ)
    (hκ : x*δ*(D.card : ℝ) ≤ κ) :
    cavityEvenPartition G (Finset.univ \ D) x / cavityEvenPartition G Finset.univ x ≤
      Real.exp κ * (cavityEvenPartition J (Finset.univ \ B) x / cavityEvenPartition J Finset.univ x) := by
  have hi : B.image p = D := by
    ext e
    constructor
    · rintro hm
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hm
      exact hp.mapsTo hf
    · intro he
      obtain ⟨f,hf,h⟩ := hp.surjOn he
      exact Finset.mem_image.mpr ⟨f,hf,h⟩
  have hcard : B.card = D.card := by
    rw [← hi,Finset.card_image_of_injOn hp.injOn]
  let l := B.toList
  have hl : l.toFinset = B := Finset.toList_toFinset B
  have hn : l.Nodup := Finset.nodup_toList B
  have ht := paired_trace_of_cut_list G J p B hp.injOn hLocal l hn (by rw [hl])
  have hxp : (l.map p).Nodup := (List.nodup_map_iff_inj_on hn).mpr (by
    intro a ha b hb hab
    exact hp.injOn (by simpa [l] using ha) (by simpa [l] using hb) hab)
  have hlp : (l.map p).toFinset = D := by
    rw [← hi,← hl]
    ext e
    simp only [List.mem_toFinset,List.mem_map,Finset.mem_image]
  have hr := paired_cavity_ratio_le G J hx ht (by simpa [l,hcard] using hκ)
  have hmap : List.map (fun v : F => v) l = l := List.map_id l
  simp only [List.map_map,Function.comp_def,hmap,hl,hi] at hr
  have hfinG : fillCavity (Finset.univ \ D) (l.map p) = Finset.univ := by
    simpa only [hlp] using fillCavity_complement (l.map p) hxp
  have hfinJ : fillCavity (Finset.univ \ B) l = Finset.univ := by
    simpa only [hl] using fillCavity_complement l hn
  rwa [hfinG,hfinJ] at hr

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticCavityCutTrace

-- P1 SOURCE PaperA.IsingStaticCavityTelescope block
/-
module

public import PaperA.IsingStaticCavityInsertion

/-! Telescope paired bond insertions. The only analytic input is the
correlation difference on each pair of sites in the current prefix. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical
open PaperA.FK

private theorem log_one_add_sub_le {x a b : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.log (1+x*b) - Real.log (1+x*a) ≤ x*(b-a) := by
  let A := 1+x*a
  let B := 1+x*b
  have ha₁ : 1 ≤ A := le_add_of_nonneg_right (mul_nonneg hx ha)
  have hA : 0 < A := (by norm_num : (0 : ℝ) < 1).trans_le ha₁
  have hb : 0 ≤ b := ha.trans hab
  have hB : 0 < B := by unfold B; positivity
  change Real.log B - Real.log A ≤ _
  calc
    _ = Real.log (B/A) := (Real.log_div hB.ne' hA.ne').symm
    _ ≤ B/A-1 := Real.log_le_sub_one_of_pos (div_pos hB hA)
    _ = x*(b-a)/A := by unfold A B; field_simp; ring
    _ ≤ _ := div_le_self (mul_nonneg hx (sub_nonneg.mpr hab)) ha₁

theorem abs_log_bondFactor_sub_le {x a b : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.log (1+x*a) - Real.log (1+x*b)| ≤ x*|a-b| := by
  rcases le_total b a with h | h
  · have hh : Real.log (1+x*b) ≤ Real.log (1+x*a) :=
      Real.log_le_log (by positivity) (add_le_add_right (mul_le_mul_of_nonneg_left h hx) 1)
    rw [abs_of_nonneg (sub_nonneg.mpr hh),abs_of_nonneg (sub_nonneg.mpr h)]
    exact log_one_add_sub_le hx hb h
  · have hh : Real.log (1+x*a) ≤ Real.log (1+x*b) :=
      Real.log_le_log (by positivity) (add_le_add_right (mul_le_mul_of_nonneg_left h hx) 1)
    rw [abs_sub_comm (Real.log _) (Real.log _),abs_sub_comm a b,
      abs_of_nonneg (sub_nonneg.mpr hh),abs_of_nonneg (sub_nonneg.mpr h)]
    exact log_one_add_sub_le hx ha h

variable {V W E F : Type*} [Fintype V] [Fintype W] [Fintype E] [Fintype F]

def fillCavity (A : Finset E) (l : List E) : Finset E :=
  l.foldl (fun S e => insert e S) A

inductive PairedCavityTrace (G : Graph V E) (J : Graph W F) (x δ : ℝ) :
    Finset E → Finset F → List (E × F) → Prop
  | nil (A : Finset E) (B : Finset F) : PairedCavityTrace G J x δ A B []
  | cons {A : Finset E} {B : Finset F} {e : E} {f : F} {l : List (E × F)}
      (he : e ∉ A) (hf : f ∉ B)
      (hδ : |cavityBondCorrelation G A x e - cavityBondCorrelation J B x f| ≤ δ)
      (tail : PairedCavityTrace G J x δ (insert e A) (insert f B) l) :
      PairedCavityTrace G J x δ A B ((e,f) :: l)

theorem paired_cavity_log_ratio_abs (G : Graph V E) (J : Graph W F)
    {x δ : ℝ} (hx : 0 ≤ x) {A : Finset E} {B : Finset F} {l : List (E × F)}
    (tr : PairedCavityTrace G J x δ A B l) :
    |(Real.log (cavityEvenPartition G A x) -
        Real.log (cavityEvenPartition G (fillCavity A (l.map Prod.fst)) x)) -
      (Real.log (cavityEvenPartition J B x) -
        Real.log (cavityEvenPartition J (fillCavity B (l.map Prod.snd)) x))| ≤
      x*δ*(l.length : ℝ) := by
  induction tr with
  | nil A B => simp [fillCavity]
  | @cons A B e f l he hf hδ tr ih =>
    let ZG := cavityEvenPartition G A x
    let ZJ := cavityEvenPartition J B x
    let ZiG := cavityEvenPartition G (insert e A) x
    let ZiJ := cavityEvenPartition J (insert f B) x
    let ZfG := cavityEvenPartition G (fillCavity (insert e A) (l.map Prod.fst)) x
    let ZfJ := cavityEvenPartition J (fillCavity (insert f B) (l.map Prod.snd)) x
    let a := cavityBondCorrelation G A x e
    let b := cavityBondCorrelation J B x f
    have ha := cavityBondCorrelation_nonneg G A hx e
    have hb := cavityBondCorrelation_nonneg J B hx f
    have hG : Real.log ZiG = Real.log ZG + Real.log (1+x*a) := by
      change Real.log (cavityEvenPartition G (insert e A) x) = _
      rw [cavityEvenPartition_insert G A hx _ he,
        Real.log_mul (cavityEvenPartition_pos G A hx).ne' (by positivity)]
    have hJ : Real.log ZiJ = Real.log ZJ + Real.log (1+x*b) := by
      change Real.log (cavityEvenPartition J (insert f B) x) = _
      rw [cavityEvenPartition_insert J B hx _ hf,
        Real.log_mul (cavityEvenPartition_pos J B hx).ne' (by positivity)]
    have hdiff : Real.log ZG-Real.log ZfG - (Real.log ZJ-Real.log ZfJ) =
      (Real.log ZiG-Real.log ZfG - (Real.log ZiJ-Real.log ZfJ)) -
        (Real.log (1+x*a)-Real.log (1+x*b)) := by rw [hG,hJ]; ring
    have hOne := (abs_log_bondFactor_sub_le hx ha hb).trans (mul_le_mul_of_nonneg_left hδ hx)
    change |Real.log ZG-Real.log ZfG - (Real.log ZJ-Real.log ZfJ)| ≤
      x*δ*((l.length+1 : ℕ) : ℝ)
    rw [hdiff]
    calc
      _ ≤ |Real.log ZiG-Real.log ZfG - (Real.log ZiJ-Real.log ZfJ)| +
          |Real.log (1+x*a)-Real.log (1+x*b)| := by
        simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le
          (Real.log ZiG-Real.log ZfG - (Real.log ZiJ-Real.log ZfJ))
          0 (Real.log (1+x*a)-Real.log (1+x*b))
      _ ≤ x*δ*(l.length : ℝ) + x*δ := add_le_add ih hOne
      _ = _ := by push_cast; ring

theorem paired_cavity_ratio_le (G : Graph V E) (J : Graph W F)
    {x δ κ : ℝ} (hx : 0 ≤ x) {A : Finset E} {B : Finset F} {l : List (E × F)}
    (tr : PairedCavityTrace G J x δ A B l) (hκ : x*δ*(l.length : ℝ) ≤ κ) :
    cavityEvenPartition G A x / cavityEvenPartition G (fillCavity A (l.map Prod.fst)) x ≤
      Real.exp κ * (cavityEvenPartition J B x / cavityEvenPartition J (fillCavity B (l.map Prod.snd)) x) := by
  let p := cavityEvenPartition G A x / cavityEvenPartition G (fillCavity A (l.map Prod.fst)) x
  let q := cavityEvenPartition J B x / cavityEvenPartition J (fillCavity B (l.map Prod.snd)) x
  have hP : 0 < p := div_pos (cavityEvenPartition_pos _ _ hx) (cavityEvenPartition_pos _ _ hx)
  have hQ : 0 < q := div_pos (cavityEvenPartition_pos _ _ hx) (cavityEvenPartition_pos _ _ hx)
  have h := (le_abs_self _).trans ((paired_cavity_log_ratio_abs G J hx tr).trans hκ)
  have hlog : Real.log p - Real.log q ≤ κ := by
    unfold p q
    rw [Real.log_div (cavityEvenPartition_pos _ _ hx).ne' (cavityEvenPartition_pos _ _ hx).ne',
      Real.log_div (cavityEvenPartition_pos _ _ hx).ne' (cavityEvenPartition_pos _ _ hx).ne']
    exact h
  change p ≤ Real.exp κ*q
  have hadd : Real.log p ≤ κ + Real.log q := by linarith
  simpa only [Real.exp_add,Real.exp_log hP,Real.exp_log hQ] using Real.exp_le_exp.mpr hadd

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticCavityTelescope

-- P1 SOURCE PaperA.RelayCavityFactorization block
/-
module

public import PaperA.RelayMarkSizes

/-! Conditioning on specified whole components is exactly deletion of
their vertices. This gives a finite configuration-space bijection for the
conditional cavity law. -/

@[expose] public section
namespace PaperA.Relay.Marked
noncomputable section
open scoped Classical BigOperators symmDiff
open PaperA.FK PaperA.Ising PaperA.FiniteBadEvents
open PaperA.Relay.Exchange PaperA.Relay.Current

variable {V E : Type*}

def HasMarks (G : Graph V E) (marks : Finset (Finset E)) (A : Finset E) : Prop :=
  ∀ C ∈ marks, Whole G A C

def markUnion (marks : Finset (Finset E)) : Finset E := marks.biUnion id

theorem mem_markUnion {marks : Finset (Finset E)} {e : E} :
    e ∈ markUnion marks ↔ ∃ C ∈ marks, e ∈ C := by simp [markUnion]

theorem mark_sub_union {marks : Finset (Finset E)} {C : Finset E} (hc : C ∈ marks) :
    C ⊆ markUnion marks :=
  fun _ he => mem_markUnion.mpr ⟨C,hc,he⟩

theorem markUnion_subset {G : Graph V E} {marks : Finset (Finset E)} {A : Finset E}
    (hm : HasMarks G marks A) : markUnion marks ⊆ A := by
  intro e he
  obtain ⟨C,hC,he⟩ := mem_markUnion.mp he
  exact (hm C hC).subset he

theorem hasMarks_in_union {G : Graph V E} {marks : Finset (Finset E)} {A : Finset E}
    (hm : HasMarks G marks A) : HasMarks G marks (markUnion marks) :=
  fun _ hC => whole_restrict (hm _ hC) (mark_sub_union hC) (markUnion_subset hm)

theorem mem_cavity [Fintype E] {G : Graph V E} {M : Finset E} {e : E} :
    e ∈ cavity G M ↔ ¬ Hits G (markedVertices G M) e := by
  simp only [cavity,Finset.mem_filter,Finset.mem_univ,true_and]

theorem cavity_disjoint_mark [Fintype E] (G : Graph V E) {M B : Finset E}
    (sub : B ⊆ cavity G M) : Disjoint M B := by
  apply Finset.disjoint_left.mpr
  intro e hm hB
  exact (mem_cavity.mp (sub hB)) (.inl ⟨e,hm,.inl rfl⟩)

theorem delete_whole_in_cavity [Fintype E] {G : Graph V E} {marks : Finset (Finset E)}
    {A : Finset E} (hm : HasMarks G marks A) : removeMark A (markUnion marks) ⊆ cavity G (markUnion marks) := by
  intro e he
  obtain ⟨heA,heM⟩ := mem_removeMark.mp he
  apply mem_cavity.mpr
  intro h
  have hit {v : V} (hv : v ∈ markedVertices G (markUnion marks)) (he : Hits G {v} e) : False := by
    obtain ⟨f,hf,hit⟩ := hv
    obtain ⟨C,hC,hfC⟩ := mem_markUnion.mp hf
    exact heM (mem_markUnion.mpr ⟨C,hC,(hm C hC).closed f hfC e heA ⟨v,hit,he⟩⟩)
  rcases h with hs | hd
  · exact hit hs (.inl rfl)
  · exact hit hd (.inr rfl)

theorem add_background_keeps_marks [Fintype E] {G : Graph V E} {marks : Finset (Finset E)}
    {B : Finset E} (hm : HasMarks G marks (markUnion marks)) (hB : B ⊆ cavity G (markUnion marks)) :
    HasMarks G marks (unionEdges (markUnion marks,B)) := by
  intro C hc
  let m := hm C hc
  refine ⟨m.nonempty,fun _ he => left_subset_unionEdges (markUnion marks,B) (m.subset he),m.connected,?_⟩
  intro e he f hf adj
  rcases (mem_unionEdges_iff _ _).mp hf with h | h
  · exact m.closed e he f h adj
  · obtain ⟨v,ev,fv⟩ := adj
    have hv : v ∈ markedVertices G (markUnion marks) := ⟨e,m.subset he,ev⟩
    rcases fv with fv | fv
    · exact (mem_cavity.mp (hB h) (.inl ((Set.mem_singleton_iff.mp fv).symm ▸ hv))).elim
    · exact (mem_cavity.mp (hB h) (.inr ((Set.mem_singleton_iff.mp fv).symm ▸ hv))).elim

theorem union_delete_mark {A M : Finset E} (hm : M ⊆ A) :
    unionEdges (M,removeMark A M) = A := by
  ext e
  rw [mem_unionEdges_iff,mem_removeMark]
  have h : e ∈ M → e ∈ A := fun he => hm he
  tauto

theorem delete_mark_union {M B : Finset E} (disj : Disjoint M B) :
    removeMark (unionEdges (M,B)) M = B := by
  ext e
  rw [mem_removeMark,mem_unionEdges_iff]
  have hd : e ∈ M → e ∉ B := fun he => Finset.disjoint_left.mp disj he
  tauto

theorem edgeBits_disjoint_union {M B : Finset E} (disj : Disjoint M B) :
    edgeBits (unionEdges (M,B)) = edgeBits M + edgeBits B := by
  rw [← edgeBits_xor]
  congr 1
  ext e
  rw [mem_unionEdges_iff,Finset.mem_symmDiff]
  have hd : e ∈ M → e ∉ B := fun he => Finset.disjoint_left.mp disj he
  tauto

variable [Fintype E]

def NullSubgraph (G : Graph V E) (W : Bits E →ₗ[Bit] Bits (Fin 4)) (A : Finset E) : Prop :=
  (incident G).mulVecLin (edgeBits A) = 0 ∧ W (edgeBits A) = 0

theorem null_delete_mark {G : Graph V E} {W : Bits E →ₗ[Bit] Bits (Fin 4)}
    {A M : Finset E} (sub : M ⊆ A) (a : NullSubgraph G W A) (m : NullSubgraph G W M) :
    NullSubgraph G W (removeMark A M) := by
  obtain ⟨ba,wa⟩ := a
  obtain ⟨bm,wm⟩ := m
  rw [edgeBits_split_mark sub,map_add,bm,zero_add] at ba
  rw [edgeBits_split_mark sub,map_add,wm,zero_add] at wa
  exact ⟨ba,wa⟩

theorem null_union_mark {G : Graph V E} {W : Bits E →ₗ[Bit] Bits (Fin 4)}
    {M B : Finset E} (disj : Disjoint M B) (m : NullSubgraph G W M) (b : NullSubgraph G W B) :
    NullSubgraph G W (unionEdges (M,B)) := by
  obtain ⟨bm,wm⟩ := m
  obtain ⟨bb,wb⟩ := b
  unfold NullSubgraph
  simp only [edgeBits_disjoint_union disj,map_add,bm,wm,bb,wb,add_zero,and_self]

abbrev MarkedSample (G : Graph V E) (W : Bits E →ₗ[Bit] Bits (Fin 4)) (marks : Finset (Finset E)) :=
  {A : Finset E // NullSubgraph G W A ∧ HasMarks G marks A}

abbrev CavitySample (G : Graph V E) (W : Bits E →ₗ[Bit] Bits (Fin 4)) (M : Finset E) :=
  {B : Finset E // NullSubgraph G W B ∧ B ⊆ cavity G M}

/-- Stripping the marks is inverse to adjoining them to a cavity sample.
The map uses only incidence and the additivity of winding. -/
def cavityFactorEquiv (G : Graph V E) (W : Bits E →ₗ[Bit] Bits (Fin 4))
    (marks : Finset (Finset E)) (m : NullSubgraph G W (markUnion marks))
    (whole : HasMarks G marks (markUnion marks)) :
    MarkedSample G W marks ≃ CavitySample G W (markUnion marks) where
  toFun A := ⟨removeMark A.val (markUnion marks),
    null_delete_mark (markUnion_subset A.property.2) A.property.1 m,
    delete_whole_in_cavity A.property.2⟩
  invFun B := ⟨unionEdges (markUnion marks,B.val),
    null_union_mark (cavity_disjoint_mark G B.property.2) m B.property.1,
    add_background_keeps_marks whole B.property.2⟩
  left_inv A := Subtype.ext (union_delete_mark (markUnion_subset A.property.2))
  right_inv B := Subtype.ext (delete_mark_union (cavity_disjoint_mark G B.property.2))

theorem sourceWeight_adjoin_mark (G : Graph V E) (x : E → ℝ) {M B : Finset E}
    (inside : B ⊆ cavity G M) :
    sourceWeight x (unionEdges (M,B)) = sourceWeight x M * sourceWeight x B := by
  unfold sourceWeight unionEdges
  exact Finset.prod_union (cavity_disjoint_mark G inside)

def cavityActivity (H : Finset E) (x : E → ℝ) (e : E) : ℝ :=
  if e ∈ H then x e else 0

omit [Fintype E] in
theorem cavityActivity_nonneg (H : Finset E) {x : E → ℝ} (hx : ∀ e, 0 ≤ x e) (e : E) :
    0 ≤ cavityActivity H x e := by
  unfold cavityActivity
  split
  · exact hx e
  · exact le_rfl

omit [Fintype E] in
theorem sourceWeight_cavityActivity (H : Finset E) (x : E → ℝ) (A : Finset E) :
    sourceWeight (cavityActivity H x) A = if A ⊆ H then sourceWeight x A else 0 := by
  by_cases sub : A ⊆ H
  · rw [ite_eq_left sub]
    exact Finset.prod_congr rfl fun e he => ite_eq_left (sub he)
  · obtain ⟨e,he,hn⟩ := Finset.not_subset.mp sub
    rw [ite_eq_right sub]
    exact Finset.prod_eq_zero he (ite_eq_right hn)

theorem nullPoint_eq_weight_ite (G : Graph V E) (x : E → ℝ)
    (W : Bits E →ₗ[Bit] Bits (Fin 4)) (A : Finset E) :
    nullPoint G x W A = if NullSubgraph G W A then sourceWeight x A else 0 := by
  unfold NullSubgraph nullPoint sourcePoint
  by_cases hh : W (edgeBits A) = 0 <;>
    by_cases hb : (incident G).mulVecLin (edgeBits A) = 0 <;>
    simp only [hh,hb,ite_true,ite_false,and_true,and_false]

theorem nullPoint_cavity_eq_weight_ite (G : Graph V E) (x : E → ℝ)
    (W : Bits E →ₗ[Bit] Bits (Fin 4)) (H A : Finset E) :
    nullPoint G (cavityActivity H x) W A =
      if NullSubgraph G W A ∧ A ⊆ H then sourceWeight x A else 0 := by
  rw [nullPoint_eq_weight_ite,sourceWeight_cavityActivity]
  by_cases h : NullSubgraph G W A <;>
    by_cases b : A ⊆ H <;> simp only [h,b,ite_true,ite_false,and_true,and_false]

theorem eventMass_eq_sum_on {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) (A : Ω → Prop) :
    eventMass f A = ∑ a : {x // A x}, f a.val := by
  unfold eventMass
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (fun x => by simp) f

theorem eventMass_ite_and {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) (A B : Ω → Prop) :
    eventMass f (fun x => A x ∧ B x) =
      eventMass (fun x => if B x then f x else 0) A := by
  unfold eventMass
  apply Finset.sum_congr rfl
  intro x _
  by_cases hA : A x <;> by_cases hB : B x <;>
    simp only [hA,hB,ite_true,ite_false,and_true,and_false]

theorem eventMass_div {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) (A : Ω → Prop) (Z : ℝ) :
    eventMass (fun x => f x / Z) A = eventMass f A / Z := by
  unfold eventMass
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  split <;> simp

theorem marked_raw_mass_factor (G : Graph V E) (W : Bits E →ₗ[Bit] Bits (Fin 4))
    (marks : Finset (Finset E)) (m : NullSubgraph G W (markUnion marks))
    (whole : HasMarks G marks (markUnion marks)) (x : E → ℝ) (A : Finset E → Prop) :
    eventMass (nullPoint G x W) (fun X => HasMarks G marks X ∧ A (removeMark X (markUnion marks))) =
      sourceWeight x (markUnion marks) *
        eventMass (nullPoint G (cavityActivity (cavity G (markUnion marks)) x) W) A := by
  let M := markUnion marks
  let F (X : Finset E) := if A (removeMark X M) then sourceWeight x X else 0
  let Q (B : Finset E) := if A B then sourceWeight x B else 0
  have left : eventMass (nullPoint G x W) (fun X => HasMarks G marks X ∧ A (removeMark X M)) =
      eventMass F (fun X => NullSubgraph G W X ∧ HasMarks G marks X) := by
    unfold eventMass F
    apply Finset.sum_congr rfl
    intro X _
    rw [nullPoint_eq_weight_ite]
    by_cases nX : NullSubgraph G W X <;> by_cases hm : HasMarks G marks X <;>
      by_cases hA : A (removeMark X M) <;>
      simp only [nX,hm,hA,ite_true,ite_false,and_true,and_false,ite_self]
  have right : eventMass (nullPoint G (cavityActivity (cavity G M) x) W) A =
      eventMass Q (fun B => NullSubgraph G W B ∧ B ⊆ cavity G M) := by
    unfold eventMass Q
    apply Finset.sum_congr rfl
    intro B _
    rw [nullPoint_cavity_eq_weight_ite]
    by_cases hB : NullSubgraph G W B ∧ B ⊆ cavity G M <;> by_cases hA : A B <;>
      simp only [hB,hA,ite_true,ite_false,ite_self]
  rw [left,right,eventMass_eq_sum_on,eventMass_eq_sum_on,Finset.mul_sum]
  let : DecidablePred (fun X => NullSubgraph G W X ∧ HasMarks G marks X) :=
    fun _ => Classical.propDecidable _
  let : DecidablePred (fun B => NullSubgraph G W B ∧ B ⊆ cavity G M) :=
    fun _ => Classical.propDecidable _
  change (∑ X : MarkedSample G W marks, F X.val) =
    ∑ B : CavitySample G W M, sourceWeight x M * Q B.val
  rw [← Equiv.sum_comp (cavityFactorEquiv G W marks m whole).symm
    (fun X : MarkedSample G W marks => F X.val)]
  apply Finset.sum_congr rfl
  intro B _
  change F (unionEdges (M,B.val)) = sourceWeight x M * Q B.val
  unfold F Q
  rw [delete_mark_union (cavity_disjoint_mark G B.property.2),
    sourceWeight_adjoin_mark G x B.property.2]
  by_cases hA : A B.val
  · simp only [hA,ite_true,M]
  · simp only [hA,ite_false,mul_zero]

theorem marked_background_event_eq (G : Graph V E) (W : Bits E →ₗ[Bit] Bits (Fin 4))
    (marks : Finset (Finset E)) (m : NullSubgraph G W (markUnion marks))
    (whole : HasMarks G marks (markUnion marks)) {x : E → ℝ} (hx : ∀ e, 0 ≤ x e)
    (A : Finset E → Prop) :
    eventMass (nullSubgraphLaw G x W) (fun X => HasMarks G marks X ∧ A (removeMark X (markUnion marks))) =
      eventMass (nullSubgraphLaw G x W) (HasMarks G marks) *
        eventMass (nullSubgraphLaw G (cavityActivity (cavity G (markUnion marks)) x) W) A := by
  let y := cavityActivity (cavity G (markUnion marks)) x
  let Z := nullPartition G x W
  let Zc := nullPartition G y W
  have zc : 0 < Zc := nullPartition_pos G (cavityActivity_nonneg _ hx) W
  have all := marked_raw_mass_factor G W marks m whole x (fun _ => True)
  have massAll : eventMass (nullPoint G x W) (HasMarks G marks) = sourceWeight x (markUnion marks) * Zc := by
    simp only [and_true,eventMass,ite_true] at all
    exact all
  unfold nullSubgraphLaw
  rw [eventMass_div,eventMass_div,eventMass_div,marked_raw_mass_factor G W marks m whole x A,massAll]
  change sourceWeight x (markUnion marks) * eventMass (nullPoint G y W) A / Z =
    sourceWeight x (markUnion marks) * Zc / Z * (eventMass (nullPoint G y W) A / Zc)
  have zn : Z ≠ 0 := (nullPartition_pos G hx W).ne'
  field_simp [zc.ne']

end
end PaperA.Relay.Marked
-/
-- P1 END PaperA.RelayCavityFactorization

-- P1 SOURCE PaperA.RelayChamberBinaryFourier block
/-
module

public import PaperA.IsingStaticAxialFourier

/-! The finite real Fourier identities used to sum the signed chamber
bounds over all logical characters. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.Ising

variable {I : Type*} [Fintype I]

theorem binaryFourier_shift (f : Bits I → ℝ) (δ χ : Bits I) :
    binaryFourier (fun b => f (b+δ)) χ = spinSign (dotProduct χ δ) * binaryFourier f χ := by
  unfold binaryFourier
  let G (b : Bits I) := spinSign (dotProduct χ b) * f (b+δ)
  change (∑ b, G b) = _
  rw [← Equiv.sum_comp (Equiv.addRight δ) G,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  change spinSign (dotProduct χ (b+δ)) * f ((b+δ)+δ) =
    spinSign (dotProduct χ δ) * (spinSign (dotProduct χ b)*f b)
  rw [add_assoc,ZModModule.add_self,add_zero,dotProduct_add,spinSign_add]
  ring

theorem binaryFourier_sub_shift (f g : Bits I → ℝ) (δ χ : Bits I) :
    binaryFourier (fun b => f b - g (b+δ)) χ =
      binaryFourier f χ - spinSign (dotProduct χ δ) * binaryFourier g χ := by
  rw [← binaryFourier_shift]
  unfold binaryFourier
  simp only [mul_sub,Finset.sum_sub_distrib]

theorem binaryFourier_sum_sq (f : Bits I → ℝ) :
    (∑ χ, (binaryFourier f χ)^2) = (2 : ℝ)^Fintype.card I * ∑ b, (f b)^2 := by
  let F := binaryFourier f
  calc
    _ = ∑ χ : Bits I, ∑ b : Bits I, (spinSign (dotProduct χ b)*F χ)*f b := by
      apply Finset.sum_congr rfl
      intro χ _
      change (F χ)^2 = _
      rw [pow_two]
      conv_lhs =>
        congr
        · skip
        · change ∑ b, spinSign (dotProduct χ b) * f b
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    _ = ∑ b : Bits I, (∑ χ : Bits I, spinSign (dotProduct χ b)*F χ)*f b := by
      simp only [Finset.sum_mul]
      exact Finset.sum_comm
    _ = _ := by
      simp only [F,binary_fourier_inversion,Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.RelayChamberBinaryFourier

-- P1 SOURCE PaperA.RelayChamberNativeRingSigns block
/-
module

public import PaperA.RelayChamberReferenceStrips
public import PaperA.RelayFillingCompatibility
public import PaperA.RelayChamberSignedRing

/-! The sign of chamber words and of the complete reference ring in
the native two-sector quotient. The path construction supplies the
local support and the endpoint identities. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.Cubical.Grid PaperA.Relay.Scan PaperA.PauliQuotient
open PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.LogicalFiber PaperA.Ising

variable {L : ℕ} [NeZero L]

private theorem chamberRing_gauge_telescope {A : Type*} [AddCommGroup A] [Module (ZMod 2) A]
    (F : ℕ → A) (M : ℕ) :
    (∑ k ∈ Finset.range M, (F k + F (k+1))) = F 0 + F M := by
  induction M with
  | zero => simp [ZModModule.add_self]
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]
    calc
      _ = F 0 + F (M+1) + (F M + F M) := by abel
      _ = _ := by rw [ZModModule.add_self, add_zero]

private theorem chamberRing_sign_of_sum {I : Type*} (S : Finset I) (f : I → ZMod 2) :
    (∏ k ∈ S, spinSign (f k)) = spinSign (∑ k ∈ S, f k) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, spinSign_add, ih]

def chamberRingLogicalSheet (hL : 5 ≤ L) (kind : PauliKind)
    (frame : Equiv.Perm Axis) (s : Vertex L) : logicalKernel hL := by
  let C := physicalTravelMembrane frame s
  have zero : sectorBoundary hL (sectorClass C) = 0 :=
    (boundaryOnTwoChains_zero_iff hL C).2 (physicalTravelMembrane_closed frame s)
  refine ⟨relaySector kind (sectorClass C),?_⟩
  cases kind with
  | z => exact ⟨zero,map_zero _⟩
  | x => exact ⟨map_zero _,zero⟩

theorem chamberRing_bridge_class_sum (frame : Equiv.Perm Axis) (s : Vertex L) (o : Fin L)
    (span : ℕ → ℕ) (M : ℕ) (once : chamberStationOffset span M = L)
    (bridge gauge : ℕ → TwoChain L) (gaugeClose : gauge M = gauge 0)
    (B : ℕ → Axis → Option (Arc L)) (axis : Axis)
    (periodic : ∀ k < M, ∀ i, B k i = none → i = axis)
    (boundary : ∀ k < M, d 4 (gauge k + bridge k + gauge (k+1) : TwoChain L).val =
      d 4 (chamberRingStrip frame s o span k).val)
    (localFace : ∀ k < M, (gauge k + bridge k + gauge (k+1) + chamberRingStrip frame s o span k :
      TwoChain L).val ∈ productChains (B k) 2) :
    (∑ k ∈ Finset.range M, sectorClass (bridge k)) = sectorClass (physicalTravelMembrane frame s) := by
  have each (k : ℕ) (hk : k ∈ Finset.range M) :
      sectorClass (bridge k) + (sectorClass (gauge k) + sectorClass (gauge (k+1))) =
        sectorClass (chamberRingStrip frame s o span k) := by
    have h := Finset.mem_range.mp hk
    have eq := chamberProduct_gauged_class_eq_reference (B k) axis (periodic k h)
      (gauge k + bridge k + gauge (k+1)) (chamberRingStrip frame s o span k)
      (boundary k h) (localFace k h)
    change (cubeBoundaries L).mkQ (gauge k + bridge k + gauge (k+1)) = _ at eq
    simp only [map_add] at eq
    rw [← eq]
    change _ = sectorClass (gauge k) + sectorClass (bridge k) + sectorClass (gauge (k+1))
    abel
  calc
    _ = ∑ k ∈ Finset.range M,
        (sectorClass (bridge k) + (sectorClass (gauge k) + sectorClass (gauge (k+1)))) := by
      rw [Finset.sum_add_distrib, chamberRing_gauge_telescope (fun k => sectorClass (gauge k)) M,
        gaugeClose, ZModModule.add_self, add_zero]
    _ = ∑ k ∈ Finset.range M, sectorClass (chamberRingStrip frame s o span k) :=
      Finset.sum_congr rfl each
    _ = _ := by
      change (∑ k ∈ Finset.range M, (cubeBoundaries L).mkQ (chamberRingStrip frame s o span k)) = _
      rw [← map_sum, chamberRingStrip_sum_full_membrane frame s o span M once]
      rfl

private theorem chamberNative_applied_sector (hL : 5 ≤ L) (kind : PauliKind) (w : FaceWord L) :
    appliedClass hL (nativeFaceWord hL kind w) = relaySector kind (sectorClass (faceWordTwoChain hL w)) := by
  rw [nativeFaceWord_applied_class]
  cases kind <;> rfl

/-- In the gauge whose endpoint sections use the displayed chamber
fillings, an update word closed inside one chamber has positive sign. -/
theorem chamberNative_local_word_positive (hL : 5 ≤ L) (base : SyndromeSection hL)
    (χ : logicalKernel hL →ₗ[ZMod 2] ZMod 2) (kind : PauliKind)
    (s : Syndrome (L := L)) (w : FaceWord L) (G H : TwoChain L) (background : PauliClass L)
    (first : (base s).val = background + relaySector kind (sectorClass G))
    (last : (base (endState hL s (nativeFaceWord hL kind w))).val =
      background + relaySector kind (sectorClass H))
    (B : Axis → Option (Arc L)) (axis : Axis) (periodic : ∀ i, B i = none → i = axis)
    (localFace : (G + faceWordTwoChain hL w + H : TwoChain L).val ∈ productChains B 2)
    (closed : d 4 (G + faceWordTwoChain hL w + H : TwoChain L).val = 0) :
    signProduct hL base χ s (nativeFaceWord hL kind w) = 1 := by
  have z := chamberProduct_sectorClass_eq_zero B axis periodic (G+faceWordTwoChain hL w+H) localFace closed
  have inc : totalIncrement hL base s (nativeFaceWord hL kind w) = 0 := by
    apply Subtype.ext
    rw [totalIncrement_val, first, last, chamberNative_applied_sector, sub_eq_add_neg, ZModModule.neg_eq_self]
    change _ = (0 : PauliClass L)
    have z' := congrArg (relaySector kind) z
    change relaySector kind ((cubeBoundaries L).mkQ (G+faceWordTwoChain hL w+H)) = _ at z'
    simp only [map_add,map_zero] at z'
    rw [← z']
    change _ = relaySector kind (sectorClass G) + relaySector kind (sectorClass (faceWordTwoChain hL w)) +
      relaySector kind (sectorClass H)
    calc
      _ = (relaySector kind (sectorClass G) + relaySector kind (sectorClass (faceWordTwoChain hL w)) +
        relaySector kind (sectorClass H)) + (background+background) := by abel
      _ = _ := by rw [ZModModule.add_self,add_zero]
  rw [signProduct_eq_character, inc, map_zero]
  exact spinSign_zero

/-- The native signs along a closed sequence of bridge words multiply
to minus one. The local cylinder comparison is stated on the physical
words and endpoint fillings of that sequence. -/
theorem chamberNative_ring_sign_negative (hL : 5 ≤ L) (base : SyndromeSection hL)
    (χ : logicalKernel hL →ₗ[ZMod 2] ZMod 2) (kind : PauliKind)
    (frame : Equiv.Perm Axis) (s : Vertex L) (o : Fin L) (span : ℕ → ℕ) (M : ℕ)
    (once : chamberStationOffset span M = L) (detected : χ (chamberRingLogicalSheet hL kind frame s) = 1)
    (state : ℕ → Syndrome (L := L)) (closedState : state M = state 0)
    (words : ℕ → FaceWord L) (ends : ∀ k < M,
      endState hL (state k) (nativeFaceWord hL kind (words k)) = state (k+1))
    (gauge : ℕ → TwoChain L) (closedGauge : gauge M = gauge 0)
    (B : ℕ → Axis → Option (Arc L)) (axis : Axis)
    (periodic : ∀ k < M, ∀ i, B k i = none → i = axis)
    (boundary : ∀ k < M, d 4 (gauge k + faceWordTwoChain hL (words k) + gauge (k+1) : TwoChain L).val =
      d 4 (chamberRingStrip frame s o span k).val)
    (localFace : ∀ k < M, (gauge k + faceWordTwoChain hL (words k) + gauge (k+1) +
      chamberRingStrip frame s o span k : TwoChain L).val ∈ productChains (B k) 2) :
    (∏ k ∈ Finset.range M, signProduct hL base χ (state k) (nativeFaceWord hL kind (words k))) = -1 := by
  let W (k : ℕ) := nativeFaceWord hL kind (words k)
  let F (k : ℕ) := (base (state k)).val
  have closedF : F M = F 0 := congrArg (fun z => (base z).val) closedState
  have classes := chamberRing_bridge_class_sum frame s o span M once
    (fun k => faceWordTwoChain hL (words k)) gauge closedGauge B axis periodic boundary localFace
  have sumInc :
      (∑ k ∈ Finset.range M, totalIncrement hL base (state k) (W k)) =
        chamberRingLogicalSheet hL kind frame s := by
    apply Subtype.ext
    change (logicalKernel hL).subtype (∑ k ∈ Finset.range M, totalIncrement hL base (state k) (W k)) = _
    rw [map_sum]
    calc
      _ = ∑ k ∈ Finset.range M, (appliedClass hL (W k) + (F k + F (k+1))) := by
        apply Finset.sum_congr rfl
        intro k hk
        change (totalIncrement hL base (state k) (W k)).val = _
        rw [totalIncrement_val, ends k (Finset.mem_range.mp hk), sub_eq_add_neg, ZModModule.neg_eq_self]
        change F k + appliedClass hL (W k) + F (k+1) = _
        abel
      _ = ∑ k ∈ Finset.range M, relaySector kind (sectorClass (faceWordTwoChain hL (words k))) := by
        rw [Finset.sum_add_distrib, chamberRing_gauge_telescope F, closedF, ZModModule.add_self, add_zero]
        apply Finset.sum_congr rfl
        intro k _
        exact chamberNative_applied_sector hL kind (words k)
      _ = _ := by rw [← map_sum, classes]; rfl
  simp only [signProduct_eq_character]
  rw [chamberRing_sign_of_sum, ← map_sum, sumInc, detected]
  exact spinSign_one

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberNativeRingSigns

-- P1 SOURCE PaperA.RelayChamberPauliFourierReadout block
/-
module

public import PaperA.RelayChamberBinaryFourier
public import PaperA.PauliSlabSpectralReduction
public import PaperA.RelayNativeSystem

/-! Transform the existing real Pauli quotient form into the signed forms
on the genuine syndrome space. Logical centering removes character zero. -/

@[expose] public section
namespace PaperA.Relay
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.Ising PaperA.Ising.StaticWinding
open PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.PauliQuotient PaperA.PauliGibbs
open PaperA.PauliFiberDecay PaperA.LogicalFiber PaperA.LogicalSignDecomposition PaperA.PauliSlabPotential
open PaperA.PauliSlabScan

variable {L : ℕ} [NeZero L]

variable {I : Type*} [Fintype I]

private def logicalFourierCharacter {hL : 5 ≤ L} (basis : logicalKernel hL ≃ₗ[Bit] Bits I) (χ : Bits I) :
    logicalKernel hL →ₗ[Bit] Bit where
  toFun k := dotProduct χ (basis k)
  map_add' u v := by rw [map_add,dotProduct_add]
  map_smul' c k := by simp only [map_smul,dotProduct_smul,RingHom.id_apply]

private theorem logicalFourierCharacter_ne_zero {hL : 5 ≤ L} (basis : logicalKernel hL ≃ₗ[Bit] Bits I) {χ : Bits I} (hne : χ ≠ 0) :
    logicalFourierCharacter basis χ ≠ 0 := by
  intro zero
  apply hne
  funext j
  have eval := DFunLike.congr_fun zero (basis.symm (Pi.single j 1))
  change dotProduct χ (basis (basis.symm (Pi.single j 1))) = 0 at eval
  rw [LinearEquiv.apply_symm_apply,dotProduct_comm,single_dotProduct,one_mul] at eval
  exact eval

private def logicalPoint (hL : 5 ≤ L) (basis : logicalKernel hL ≃ₗ[Bit] Bits I) (base : SyndromeSection hL) (s : Syndrome (L := L))
    (k : Bits I) : PauliClass L :=
  ((fiberEquivKernel hL s (base s)).symm (basis.symm k)).val

omit [Fintype I] in
private theorem logicalPoint_val (hL : 5 ≤ L) (basis : logicalKernel hL ≃ₗ[Bit] Bits I) (base : SyndromeSection hL)
    (s : Syndrome (L := L)) (k : Bits I) :
    logicalPoint hL basis base s k = (basis.symm k).val+(base s).val := rfl

omit [Fintype I] in
private theorem logicalPoint_syndrome (hL : 5 ≤ L) (basis : logicalKernel hL ≃ₗ[Bit] Bits I) (base : SyndromeSection hL)
    (s : Syndrome (L := L)) (k : Bits I) :
    syndrome hL (logicalPoint hL basis base s k) = s :=
  ((fiberEquivKernel hL s (base s)).symm (basis.symm k)).property

private theorem sum_logicalPoints (hL : 5 ≤ L) (basis : logicalKernel hL ≃ₗ[Bit] Bits I) (base : SyndromeSection hL) (F : PauliClass L → ℝ) :
    (∑ x, F x) = ∑ s : Syndrome (L := L), ∑ k : Bits I, F (logicalPoint hL basis base s k) := by
  let e : (Σ _ : Syndrome (L := L), Bits I) ≃ PauliClass L :=
    (Equiv.sigmaCongrRight fun s => basis.symm.toEquiv.trans
      (fiberEquivKernel hL s (base s)).symm).trans (Equiv.sigmaFiberEquiv (syndrome hL))
  rw [← Equiv.sum_comp e F]
  exact Fintype.sum_sigma (fun p : Σ _ : Syndrome (L := L), Bits I =>
    F (logicalPoint hL basis base p.1 p.2))

omit [Fintype I] in
private theorem logicalPoint_move (hL : 5 ≤ L) (basis : logicalKernel hL ≃ₗ[Bit] Bits I) (base : SyndromeSection hL)
    (s : Syndrome (L := L)) (a : SingleFaceLabel L) (k : Bits I) :
    move hL a (logicalPoint hL basis base s k) =
      logicalPoint hL basis base (updateSyndrome hL a s) (k+basis (sectionIncrement hL base s a)) := by
  rw [logicalPoint_val,logicalPoint_val,map_add,LinearEquiv.symm_apply_apply]
  change (basis.symm k).val+(base s).val+labelClass hL a =
    (basis.symm k).val+(((base s).val+labelClass hL a)-(base (updateSyndrome hL a s)).val) +
      (base (updateSyndrome hL a s)).val
  abel

private theorem sum_logicalFourier_sq {A : Type*} [Fintype A] (card : Fintype.card I = 12) (weight : A → ℝ)
    (f : A → Bits I → ℝ) :
    (∑ χ, ∑ a, weight a * (binaryFourier (f a) χ)^2) =
      4096 * ∑ a, weight a * ∑ k, (f a k)^2 := by
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.mul_sum]
  have parse : (∑ χ : Bits I, (binaryFourier (f a) χ)^2) =
      (2 : ℝ)^Fintype.card I * ∑ k : Bits I, (f a k)^2 :=
    binaryFourier_sum_sq (I := I) (f a)
  rw [parse,card,show (2 : ℝ)^12=4096 by norm_num]
  ring

private theorem centered_logicalFourier_zero (hL : 5 ≤ L) (basis : logicalKernel hL ≃ₗ[Bit] Bits I) (base : SyndromeSection hL)
    (f : PauliClass L → ℝ) (centered : logicalAverage hL f = 0) (s : Syndrome (L := L)) :
    binaryFourier (fun b => f (logicalPoint hL basis base s b)) 0 = 0 := by
  have average := congrFun centered (base s).val
  change logicalAverage hL f (base s).val = 0 at average
  have read : logicalAverage hL f (base s).val =
      (4096 : ℝ)⁻¹ * ∑ k : Bits I, f (logicalPoint hL basis base s k) := by
    simp only [logicalAverage,LinearMap.smul_apply,LinearMap.sum_apply,Pi.smul_apply,
      smul_eq_mul,Finset.sum_apply,translate,LinearMap.funLeft_apply]
    apply congrArg ((4096 : ℝ)⁻¹ * ·)
    rw [← Equiv.sum_comp basis.symm.toEquiv
      (fun u : logicalKernel hL => f ((base s).val+u.val))]
    exact Finset.sum_congr rfl fun k _ => congrArg f (add_comm _ _)
  rw [read] at average
  have zero : (∑ k : Bits I, f (logicalPoint hL basis base s k)) = 0 :=
    (mul_eq_zero.mp average).resolve_left (by norm_num)
  calc
    _ = ∑ k : Bits I, f (logicalPoint hL basis base s k) := by
      unfold binaryFourier
      exact Finset.sum_congr rfl fun k _ => by rw [zero_dotProduct,spinSign_zero,one_mul]
    _ = 0 := zero

private theorem pauli_normSq_eq_logicalFourier (hL : 5 ≤ L) (basis : logicalKernel hL ≃ₗ[Bit] Bits I) (base : SyndromeSection hL)
    (card : Fintype.card I = 12) (w : ℝ) (f : PauliClass L → ℝ) :
    let π := syndromeGibbsWeight (L := L) (fun _ => w) (fun _ => w)
    (∑ χ, ∑ s, π s * (binaryFourier (fun b => f (logicalPoint hL basis base s b)) χ)^2) =
      (4096 : ℝ)^2 * pauliWeightedNormSq hL w f := by
  intro π
  let F (s : Syndrome (L := L)) (k : Bits I) := f (logicalPoint hL basis base s k)
  have grouped : pauliWeightedNormSq hL w f =
      ∑ s, (π s / 4096) * ∑ k, (F s k)^2 := by
    unfold pauliWeightedNormSq
    rw [sum_logicalPoints hL basis base]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    unfold pauliGibbsWeight
    rw [logicalPoint_syndrome]
  calc
    _ = 4096 * ∑ s, π s * ∑ k, (F s k)^2 := sum_logicalFourier_sq card π F
    _ = _ := by
      rw [grouped,Finset.mul_sum,Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by ring

private theorem pauli_energy_eq_logicalFourier (hL : 5 ≤ L) (basis : logicalKernel hL ≃ₗ[Bit] Bits I) (base : SyndromeSection hL)
    (card : Fintype.card I = 12) (w : ℝ) {γ : ℝ} (hγ : 0 < γ) (f : PauliClass L → ℝ) :
    let M (χ : Bits I) :=
      nativeKMSSignedSystem hL (fun _ => w) (fun _ => w) base (logicalFourierCharacter basis χ) (referenceRelayRates γ hγ)
    let coeff (χ : Bits I) (s : Syndrome (L := L)) :=
      binaryFourier (fun b => f (logicalPoint hL basis base s b)) χ
    (∑ χ, (M χ).energy (coeff χ)) = (4096 : ℝ)^2 * pauliDirichletForm hL w γ f := by
  intro M coeff
  let π := syndromeGibbsWeight (L := L) (fun _ => w) (fun _ => w)
  let A := Syndrome (L := L) × SingleFaceLabel L
  let F (s : Syndrome (L := L)) (k : Bits I) := f (logicalPoint hL basis base s k)
  let ρ (s : Syndrome (L := L)) (a : SingleFaceLabel L) :=
    γ/(1+Real.exp (-(bohrDrop hL (fun _ => w) (fun _ => w) a s)))
  let weight (p : A) := π p.1*ρ p.1 p.2
  let δ (s : Syndrome (L := L)) (a : SingleFaceLabel L) := basis (sectionIncrement hL base s a)
  let G (p : A) (k : Bits I) :=
    F p.1 k - F (updateSyndrome hL p.2 p.1) (k+δ p.1 p.2)
  have regrouped : pauliDirichletForm hL w γ f =
      (1/2 : ℝ) * ((∑ p : A, weight p * ∑ k, (G p k)^2) /4096) := by
    unfold pauliDirichletForm
    apply congrArg ((1/2 : ℝ)* ·)
    rw [sum_logicalPoints hL basis base,Fintype.sum_prod_type,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.sum_comm,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    unfold pauliGibbsWeight PauliQuotient.rate G F weight
    rw [logicalPoint_syndrome,logicalPoint_move]
    change (π s / 4096) * ρ s a *
        (F (updateSyndrome hL a s) (k+δ s a)-F s k)^2 =
      (π s * ρ s a * (F s k-F (updateSyndrome hL a s) (k+δ s a))^2) / 4096
    ring
  have mode (χ : Bits I) :
      (M χ).energy (coeff χ) = (1/2 : ℝ) * ∑ p : A, weight p * (binaryFourier (G p) χ)^2 := by
    unfold SignedSystem.energy
    apply congrArg ((1/2 : ℝ)* ·)
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro a _
    have signed : (M χ).diff (coeff χ) s a = binaryFourier (G (s,a)) χ := by
      change binaryFourier (F s) χ - spinSign (dotProduct χ (δ s a)) *
        binaryFourier (F (updateSyndrome hL a s)) χ = _
      exact (binaryFourier_sub_shift (F s) (F (updateSyndrome hL a s)) (δ s a) χ).symm
    have rate : (M χ).rate s a = ρ s a := rfl
    have mass : (M χ).π s = π s := rfl
    rw [signed,rate,mass]
  calc
    _ = (1/2 : ℝ) * (∑ χ, ∑ p : A, weight p * (binaryFourier (G p) χ)^2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun χ _ => mode χ
    _ = (1/2 : ℝ) * (4096 * ∑ p : A, weight p * ∑ k, (G p k)^2) :=
      congrArg ((1/2 : ℝ)* ·) (sum_logicalFourier_sq card weight G)
    _ = _ := by rw [regrouped]; ring

private theorem nativePauliForm_ge_of_coordinates (hL : 5 ≤ L)
    (basis : logicalKernel hL ≃ₗ[Bit] Bits I) (base : SyndromeSection hL)
    (card : Fintype.card I = 12) (w lower : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (forms : ∀ (χ : logicalKernel hL →ₗ[Bit] Bit), χ ≠ 0 → ∀ g : Syndrome (L := L) → ℝ,
      let sys := nativeKMSSignedSystem hL (fun _ => w) (fun _ => w) base χ (referenceRelayRates γ hγ)
      lower * (∑ s, sys.π s * (g s)^2) ≤ sys.energy g)
    (f : PauliClass L → ℝ) (centered : logicalAverage hL f = 0) :
    lower * pauliWeightedNormSq hL w f ≤ pauliDirichletForm hL w γ f := by
  let π := syndromeGibbsWeight (L := L) (fun _ => w) (fun _ => w)
  let M (χ : Bits I) :=
    nativeKMSSignedSystem hL (fun _ => w) (fun _ => w) base (logicalFourierCharacter basis χ) (referenceRelayRates γ hγ)
  let g (χ : Bits I) (s : Syndrome (L := L)) :=
    binaryFourier (fun b => f (logicalPoint hL basis base s b)) χ
  have zero : g 0 = 0 := funext (centered_logicalFourier_zero hL basis base f centered)
  have bound (χ : Bits I) : lower * (∑ s, π s * (g χ s)^2) ≤ (M χ).energy (g χ) := by
    by_cases h : χ = 0
    · subst χ
      simp [zero,SignedSystem.energy,SignedSystem.diff]
    · exact forms _ (logicalFourierCharacter_ne_zero basis h) (g χ)
  have summed := Finset.sum_le_sum (s := (Finset.univ : Finset (Bits I))) (fun χ _ => bound χ)
  have norm : (∑ χ,∑ s, π s * (g χ s)^2) = (4096 : ℝ)^2 * pauliWeightedNormSq hL w f :=
    pauli_normSq_eq_logicalFourier hL basis base card w f
  have energy : (∑ χ, (M χ).energy (g χ)) = (4096 : ℝ)^2 * pauliDirichletForm hL w γ f :=
    pauli_energy_eq_logicalFourier hL basis base card w hγ f
  rw [← Finset.mul_sum,norm,energy,mul_left_comm lower] at summed
  exact (mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 4096^2)).mp summed

private theorem slabDirection_card : Fintype.card SlabDirection = 12 := by
  change Fintype.card (MembraneDirection ⊕ MembraneDirection) = 12
  rw [Fintype.card_sum,membraneDirection_card]

/-- Every nonzero linear logical character is counted once. -/
theorem nativeNontrivialLogicalCharacter_card (hL : 5 ≤ L) :
    Nat.card {χ : logicalKernel hL →ₗ[Bit] Bit // χ ≠ 0} = 4095 := by
  let e : Bits SlabDirection ≃ (logicalKernel hL →ₗ[Bit] Bit) :=
    ((logicalMembraneBasis hL).constr Bit).toEquiv
  letI : Fintype (logicalKernel hL →ₗ[Bit] Bit) := Fintype.ofEquiv _ e
  have full : Fintype.card (logicalKernel hL →ₗ[Bit] Bit) = 4096 := by
    rw [← Fintype.card_congr e,Fintype.card_fun,slabDirection_card,ZMod.card]
    norm_num
  have single : Fintype.card {χ : logicalKernel hL →ₗ[Bit] Bit // χ = 0} = 1 :=
    Fintype.card_ofSubsingleton ⟨0,rfl⟩
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl,full,single]

/-- A common signed lower bound passes to the real form on the whole
logical-centered space, including arbitrary superpositions of characters. -/
theorem nativePauliForm_ge_of_signedCharacters (hL : 5 ≤ L) (base : SyndromeSection hL)
    (w lower : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (forms : ∀ (χ : logicalKernel hL →ₗ[Bit] Bit), χ ≠ 0 → ∀ g : Syndrome (L := L) → ℝ,
      let sys := nativeKMSSignedSystem hL (fun _ => w) (fun _ => w) base χ (referenceRelayRates γ hγ)
      lower * (∑ s, sys.π s * (g s)^2) ≤ sys.energy g)
    (f : PauliClass L → ℝ) (centered : logicalAverage hL f = 0) :
    lower * pauliWeightedNormSq hL w f ≤ pauliDirichletForm hL w γ f := by
  exact nativePauliForm_ge_of_coordinates hL (logicalMembraneBasis hL).equivFun base
    slabDirection_card w lower hγ forms f centered

theorem nativeLogicalFiberGap_ge_of_signedCharacters (hL : 5 ≤ L) (base : SyndromeSection hL)
    (w lower : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (forms : ∀ (χ : logicalKernel hL →ₗ[Bit] Bit), χ ≠ 0 → ∀ g : Syndrome (L := L) → ℝ,
      let sys := nativeKMSSignedSystem hL (fun _ => w) (fun _ => w) base χ (referenceRelayRates γ hγ)
      lower * (∑ s, sys.π s * (g s)^2) ≤ sys.energy g) :
    lower ≤ nativeLogicalFiberGap hL w γ :=
  nativeLogicalFiberGap_ge_of_realForm hL w γ lower
    (nativePauliForm_ge_of_signedCharacters hL base w lower hγ forms)

end
end PaperA.Relay
-/
-- P1 END PaperA.RelayChamberPauliFourierReadout

-- P1 SOURCE PaperA.RelayChamberReferenceStrips block
/-
module

public import PaperA.RelayTravelMembraneCoordinates
public import PaperA.RelayChamberCylinderExact

/-! Straight strips joining consecutive reference circles. Unequal
station gaps are allowed as long as they sum to one transverse period. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid Tile PaperA.Relay.Scan PaperA.PauliQuotient

variable {L : ℕ} [NeZero L]

private theorem chamberSweep_split {n : ℕ} (a : Fin L) (j k : ℕ) (C : Chain (Grid.Word L n)) :
    sweep a (j+k) C = sweep a j C + sweep (a+(j : Fin L)) k C := by
  induction k with
  | zero => simp [sweep]
  | succ k ih =>
    rw [show j+(k+1) = j+k+1 by omega, sweep_succ, ih, sweep_succ, Nat.cast_add, add_assoc, add_assoc]

private theorem chamberSweep_fin_sum {n : ℕ} (a : Fin L) (C : Chain (Grid.Word L n)) :
    sweep a L C = ∑ t : Fin L, cons (edge (a+t)) C := by
  rw [sweep, LinearMap.sum_apply, ← Fin.sum_univ_eq_sum_range]
  simp only [Fin.cast_val_eq_self]

private theorem chamberSweep_full {n : ℕ} (a : Fin L) (C : Chain (Grid.Word L n)) :
    sweep a L C = sweep 0 L C := by
  rw [chamberSweep_fin_sum, chamberSweep_fin_sum]
  have h := Equiv.sum_comp (Equiv.addLeft a) (fun t => cons (edge t) C)
  change (∑ t : Fin L, cons (edge (a+t)) C) = ∑ t : Fin L, cons (edge t) C at h
  simpa only [zero_add] using h

def chamberAxisCircle (a : Fin L) : Chain (Grid.Word L 4) :=
  sweep 0 L (cons (vertex 0) (cons (vertex 0) (cons (vertex a) (atom ()))))

def chamberReferenceStrip (a : Fin L) (len : ℕ) : Chain (Grid.Word L 4) :=
  sweep 0 L (cons (vertex 0) (cons (vertex 0) (sweep a len (atom ()))))

theorem chamberReferenceStrip_boundary (a : Fin L) (len : ℕ) :
    d 4 (chamberReferenceStrip a len) = chamberAxisCircle a + chamberAxisCircle (a+(len : Fin L)) := by
  unfold chamberReferenceStrip chamberAxisCircle
  rw [d_sweep]
  have period : (0 : Fin L) + (L : Fin L) = 0 := by simp
  rw [period, add_assoc, ZModModule.add_self, add_zero, d_vertex, d_vertex, d_sweep]
  simp only [show d 0 (atom () : Chain (Grid.Word L 0)) = 0 from rfl, map_zero, zero_add, map_add]

theorem chamberReferenceStrip_face_sum (a : Fin L) (len : ℕ) :
    chamberReferenceStrip a len =
      ∑ x : Fin L, ∑ k ∈ Finset.range len, atom (longitudinalTravelFace x (a+(k : Fin L))) := by
  unfold chamberReferenceStrip longitudinalTravelFace
  rw [chamberSweep_fin_sum, sweep, LinearMap.sum_apply]
  simp only [zero_add, map_sum, cons_atom (n := 0), cons_atom (n := 1), cons_atom (n := 2), cons_atom (n := 3)]

theorem chamberReferenceStrip_grade (a : Fin L) (len : ℕ) : chamberReferenceStrip a len ∈ grade 2 := by
  rw [chamberReferenceStrip_face_sum]
  exact Submodule.sum_mem _ (fun x _ => Submodule.sum_mem _ fun k _ => grade_atom _)

theorem chamberReferenceStrip_concat (a : Fin L) (j k : ℕ) :
    chamberReferenceStrip a (j+k) = chamberReferenceStrip a j + chamberReferenceStrip (a+(j : Fin L)) k := by
  unfold chamberReferenceStrip
  rw [chamberSweep_split]
  simp only [map_add]

theorem chamberReferenceStrip_full (a : Fin L) :
    chamberReferenceStrip a L = coordinateMembraneClass longitudinalTravelAxes := by
  have independent : chamberReferenceStrip a L = chamberReferenceStrip 0 L := by
    unfold chamberReferenceStrip
    rw [chamberSweep_full a]
  rw [independent, chamberReferenceStrip_face_sum, coordinateMembraneClass_travel_sum]
  simp only [zero_add]
  apply Finset.sum_congr rfl
  intro x _
  simpa only [Fin.cast_val_eq_self] using (Fin.sum_univ_eq_sum_range
    (fun k : ℕ => atom (longitudinalTravelFace x (k : Fin L))) L).symm

def chamberPhysicalCircle (frame : Equiv.Perm Axis) (s : Vertex L) (a : Fin L) :
    Chain (Grid.Word L 4) :=
  recode (axisWordEquiv frame) (recode (shiftWordEquiv s).symm (chamberAxisCircle a))

def chamberPhysicalStrip (frame : Equiv.Perm Axis) (s : Vertex L) (a : Fin L) (len : ℕ) :
    TwoChain L :=
  ⟨recode (axisWordEquiv frame) (recode (shiftWordEquiv s).symm (chamberReferenceStrip a len)),
    by exact recode_axis_grade frame (recode_inverse_shift_grade s (chamberReferenceStrip_grade a len))⟩

theorem chamberPhysicalStrip_boundary (frame : Equiv.Perm Axis) (s : Vertex L) (a : Fin L) (len : ℕ) :
    d 4 (chamberPhysicalStrip frame s a len).val =
      chamberPhysicalCircle frame s a + chamberPhysicalCircle frame s (a+(len : Fin L)) := by
  change d 4 (recode (axisWordEquiv frame) (recode (shiftWordEquiv s).symm (chamberReferenceStrip a len))) = _
  rw [← axisWordEquiv_d, ← shiftWordEquiv_inverse_d, chamberReferenceStrip_boundary, map_add, map_add]
  rfl

def chamberStationOffset (span : ℕ → ℕ) (j : ℕ) : ℕ := ∑ k ∈ Finset.range j, span k

def chamberRingStrip (frame : Equiv.Perm Axis) (s : Vertex L) (o : Fin L) (span : ℕ → ℕ) (j : ℕ) :
    TwoChain L :=
  chamberPhysicalStrip frame s (o + (chamberStationOffset span j : Fin L)) (span j)

theorem chamberRingStrip_boundary (frame : Equiv.Perm Axis) (s : Vertex L) (o : Fin L)
    (span : ℕ → ℕ) (j : ℕ) :
    d 4 (chamberRingStrip frame s o span j).val =
      chamberPhysicalCircle frame s (o+(chamberStationOffset span j : Fin L)) +
      chamberPhysicalCircle frame s (o+(chamberStationOffset span (j+1) : Fin L)) := by
  rw [chamberRingStrip, chamberPhysicalStrip_boundary]
  unfold chamberStationOffset
  rw [Finset.sum_range_succ, Nat.cast_add, add_assoc]

theorem chamberRingStrip_sum (frame : Equiv.Perm Axis) (s : Vertex L) (o : Fin L)
    (span : ℕ → ℕ) (M : ℕ) :
    (∑ j ∈ Finset.range M, chamberRingStrip frame s o span j) =
      chamberPhysicalStrip frame s o (chamberStationOffset span M) := by
  induction M with
  | zero =>
    apply Subtype.ext
    simp [chamberStationOffset, chamberPhysicalStrip, chamberReferenceStrip, sweep]
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]
    apply Subtype.ext
    change recode (axisWordEquiv frame) (recode (shiftWordEquiv s).symm
      (chamberReferenceStrip o (chamberStationOffset span M))) +
      recode (axisWordEquiv frame) (recode (shiftWordEquiv s).symm
        (chamberReferenceStrip (o + (chamberStationOffset span M : Fin L)) (span M))) =
      recode (axisWordEquiv frame) (recode (shiftWordEquiv s).symm
        (chamberReferenceStrip o (chamberStationOffset span (M+1))))
    rw [← map_add, ← map_add, ← chamberReferenceStrip_concat o (chamberStationOffset span M) (span M)]
    simp only [chamberStationOffset, Finset.sum_range_succ]

/-- The native straight strips around the stations add exactly to the
physical coordinate membrane, independently of the station spacings. -/
theorem chamberRingStrip_sum_full_membrane (frame : Equiv.Perm Axis) (s : Vertex L) (o : Fin L)
    (span : ℕ → ℕ) (M : ℕ) (once : chamberStationOffset span M = L) :
    (∑ j ∈ Finset.range M, chamberRingStrip frame s o span j) = physicalTravelMembrane frame s := by
  rw [chamberRingStrip_sum, once]
  apply Subtype.ext
  change recode (axisWordEquiv frame) (recode (shiftWordEquiv s).symm (chamberReferenceStrip o L)) = _
  rw [chamberReferenceStrip_full]
  rfl

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberReferenceStrips

-- P1 SOURCE PaperA.RelayChamberSignedRing block
/-
module

public import PaperA.WeightedPaths
public import Mathlib.Tactic

/-! The finite signed comparison in Appendix O. Each prefix transports the
law at a bounded density, and the complete ring has negative sign. -/

@[expose] public section
namespace PaperA.Relay
noncomputable section
open scoped Classical BigOperators

variable {T : Type*}

def signedRingPrefix (move : ℕ → Equiv.Perm T) : ℕ → Equiv.Perm T
  | 0 => Equiv.refl T
  | k+1 => (signedRingPrefix move k).trans (move k)

def signedRingSign (move : ℕ → Equiv.Perm T) (sign : ℕ → T → ℝ)
    (t : T) : ℕ → ℝ
  | 0 => 1
  | k+1 => signedRingSign move sign t k * sign k (signedRingPrefix move k t)

private theorem signedRingSign_sq (move : ℕ → Equiv.Perm T) (sign : ℕ → T → ℝ)
    (signSq : ∀ k t, sign k t ^ 2 = 1) (t : T) (k : ℕ) :
    signedRingSign move sign t k ^ 2 = 1 := by
  induction k with
  | zero => norm_num [signedRingSign]
  | succ k ih => simp [signedRingSign, mul_pow, ih, signSq]

private theorem signedRing_pointwise (move : ℕ → Equiv.Perm T)
    (sign : ℕ → T → ℝ) (signSq : ∀ k t, sign k t ^ 2 = 1)
    (N : ℕ) (t : T) (f : T → ℝ)
    (close : signedRingPrefix move N t = t) (negative : signedRingSign move sign t N = -1) :
    4 * f t ^ 2 ≤ N * ∑ k ∈ Finset.range N,
      (f (signedRingPrefix move k t) -
        sign k (signedRingPrefix move k t) * f (move k (signedRingPrefix move k t))) ^ 2 := by
  let F (k : ℕ) := signedRingSign move sign t k * f (signedRingPrefix move k t)
  have compare := PaperA.telescoping_norm_sq F N N le_rfl
  have endSq : ‖F N - F 0‖ ^ 2 = 4 * f t ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs]
    simp only [F, close, negative, signedRingSign, signedRingPrefix, Equiv.refl_apply]
    ring
  have stepSq (k : ℕ) :
      ‖F (k+1) - F k‖ ^ 2 = (f (signedRingPrefix move k t) -
        sign k (signedRingPrefix move k t) * f (move k (signedRingPrefix move k t))) ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs]
    let c := signedRingSign move sign t k
    let z := signedRingPrefix move k t
    change (c * sign k z * f (move k z) - c * f z)^2 = _
    rw [show c * sign k z * f (move k z) - c * f z =
      -(c * (f z - sign k z * f (move k z))) by ring, neg_sq, mul_pow,
      signedRingSign_sq move sign signSq, one_mul]
  simpa only [endSq, stepSq] using compare

/-- The conditional signed ring inequality, with the original factor
`M B^2` when `D = B^2` and `N = M`. -/
theorem signedRing_comparison [Fintype T] (μ : T → ℝ) (nonneg : ∀ t, 0 ≤ μ t)
    (move : ℕ → Equiv.Perm T) (sign : ℕ → T → ℝ) (signSq : ∀ k t, sign k t ^ 2 = 1)
    (N : ℕ) (D : ℝ)
    (close : ∀ t, signedRingPrefix move N t = t)
    (negative : ∀ t, signedRingSign move sign t N = -1)
    (density : ∀ k < N, ∀ t, μ t ≤ D * μ (signedRingPrefix move k t))
    (f : T → ℝ) :
    4 * ∑ t, μ t * f t ^ 2 ≤ (N * D) * ∑ k ∈ Finset.range N,
      ∑ t, μ t * (f t - sign k t * f (move k t)) ^ 2 := by
  let Δ (k : ℕ) (t : T) := (f t - sign k t * f (move k t)) ^ 2
  have marginal (k : ℕ) (hk : k ∈ Finset.range N) :
      (∑ t, μ t * Δ k (signedRingPrefix move k t)) ≤ D * ∑ t, μ t * Δ k t := by
    calc
      _ ≤ ∑ t, D * μ (signedRingPrefix move k t) * Δ k (signedRingPrefix move k t) :=
        Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right
          (density k (Finset.mem_range.mp hk) t) (sq_nonneg _)
      _ = _ := by
        simp only [mul_assoc, ← Finset.mul_sum]
        rw [Equiv.sum_comp (signedRingPrefix move k) (fun t => μ t * Δ k t)]
  calc
    _ = ∑ t, μ t * (4 * f t ^ 2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ ≤ ∑ t, μ t * (N * ∑ k ∈ Finset.range N, Δ k (signedRingPrefix move k t)) :=
      Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left
        (signedRing_pointwise move sign signSq N t f (close t) (negative t)) (nonneg t)
    _ = N * ∑ k ∈ Finset.range N, ∑ t, μ t * Δ k (signedRingPrefix move k t) := by
      calc
        _ = N * ∑ t, μ t * ∑ k ∈ Finset.range N, Δ k (signedRingPrefix move k t) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by
          congr 1
          simp_rw [Finset.mul_sum]
          exact Finset.sum_comm
    _ ≤ N * ∑ k ∈ Finset.range N, D * ∑ t, μ t * Δ k t :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum marginal) (Nat.cast_nonneg N)
    _ = _ := by
      change _ = (N * D) * ∑ k ∈ Finset.range N, ∑ t, μ t * Δ k t
      rw [mul_assoc, ← Finset.mul_sum]

end
end PaperA.Relay
-/
-- P1 END PaperA.RelayChamberSignedRing

-- P1 SOURCE PaperA.RelayDensityGibbs block
/-
module

public import PaperA.RelayDensity
public import PaperA.RelayCavityTails

/-! The fixed-slot weight comparison for the actual, normalized null
syndrome Gibbs law of the selected CSS sector. -/

@[expose] public section
namespace PaperA.Relay.Density
noncomputable section
open scoped Classical symmDiff
open PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Cubical
open PaperA.Relay.Current PaperA.Relay.Exchange

variable {L : ℕ} [NeZero L]

def physicalPairLaw (w : ℝ) (P : Finset (Bond L) × Finset (Bond L)) : ℝ :=
  nullPairLaw (graph L) Finset.univ Finset.univ (fun _ => currentCoupling w) h P

def physicalPartition (L : ℕ) [NeZero L] (w : ℝ) : ℝ :=
  nullPartition (graph L) (maskedTanh Finset.univ (fun _ => currentCoupling w)) h

theorem physicalPartition_pos (L : ℕ) [NeZero L] (w : ℝ) :
    0 < physicalPartition L w :=
  nullPartition_pos (graph L) (maskedTanh_nonneg _ _) h

theorem physicalPairLaw_eq_weight (hL : 5 ≤ L) (w : ℝ) (hw : 0 < w)
    (P : Finset (Bond L) × Finset (Bond L))
    (phys₁ : physical (edgeBits P.1)) (phys₂ : physical (edgeBits P.2)) :
    physicalPairLaw w P = pairWeight w P / (physicalPartition L w) ^ 2 := by
  have point (A : Finset (Bond L)) (p : physical (edgeBits A)) :
      nullPoint (graph L) (maskedTanh Finset.univ (fun _ => currentCoupling w)) h A =
        Real.exp (-w * A.card) := by
    obtain ⟨hb,hz⟩ := (physical_iff hL _).mp p
    have b : (incident (graph L)).mulVecLin (edgeBits A) = 0 := hb
    rw [nullPoint,ite_eq_left hz,sourcePoint,ite_eq_left b,deleted_sourceWeight Finset.univ A hw,
      ite_eq_left (Finset.subset_univ A)]
  unfold physicalPairLaw nullPairLaw nullSubgraphLaw
  rw [point P.1 phys₁,point P.2 phys₂,div_mul_div_comm]
  change Real.exp (-w * P.1.card) * Real.exp (-w * P.2.card) / _ = _
  rw [← Real.exp_add,pairWeight,pow_two,physicalPartition,← mul_add]

def scanDifference {E : Type*} (A D : Finset E) : Finset E := A ∆ D

def unexchanged {E : Type*} (D A : Finset E) : Finset E := D \ A

theorem edgeBits_scanDifference {E : Type*} (A D : Finset E) :
    edgeBits (scanDifference A D) = edgeBits A + edgeBits D := edgeBits_xor _ _

theorem xor_preserves_physical (hL : 5 ≤ L) (A D : Finset (Bond L))
    (phys : physical (edgeBits A)) (fill : physical (edgeBits D)) :
    physical (edgeBits (scanDifference A D)) := by
  obtain ⟨b₁,z₁⟩ := (physical_iff hL _).mp phys
  obtain ⟨b₂,z₂⟩ := (physical_iff hL _).mp fill
  apply (physical_iff hL _).mpr
  change (incident (graph L)).mulVecLin (edgeBits (scanDifference A D)) = 0 ∧
    h (edgeBits (scanDifference A D)) = 0
  rw [edgeBits_scanDifference,map_add,map_add]
  rw [show (incident (graph L)).mulVecLin (edgeBits A) = 0 from b₁,
    show (incident (graph L)).mulVecLin (edgeBits D) = 0 from b₂,z₁,z₂,add_zero,add_zero]
  exact ⟨rfl,rfl⟩

/-- In the physical pair, every boundary prefix remains admissible and
the volume correction depends only on its edges outside the selected XOR. -/
theorem physical_pair_scan_lower (hL : 5 ≤ L) (w : ℝ) (hw : 0 < w)
    (X Y D selected : Finset (Bond L))
    (physX : physical (edgeBits X)) (physY : physical (edgeBits Y))
    (boundary : physical (edgeBits D)) (sub : selected ⊆ scanDifference X Y) :
    Real.exp (-2 * w * (unexchanged D selected).card) * physicalPairLaw w (X,Y) ≤
      physicalPairLaw w (scanDifference X D,scanDifference Y D) := by
  let k := Real.exp (-2 * w * (unexchanged D selected).card)
  let Z := (physicalPartition L w) ^ 2
  let Q := (scanDifference X D,scanDifference Y D)
  have hX := xor_preserves_physical hL X D physX boundary
  have hY := xor_preserves_physical hL Y D physY boundary
  have hbefore := physicalPairLaw_eq_weight hL w hw (X,Y) physX physY
  have hafter := physicalPairLaw_eq_weight hL w hw Q hX hY
  have hp : k * pairWeight w (X,Y) ≤ pairWeight w Q := pair_weight_lower hw.le X Y D selected sub
  change k * physicalPairLaw w (X,Y) ≤ physicalPairLaw w Q
  calc
    _ = k * (pairWeight w (X,Y) / Z) := congrArg (fun t => k * t) hbefore
    _ = (k * pairWeight w (X,Y)) / Z := (mul_div_assoc _ _ _).symm
    _ ≤ pairWeight w Q / Z := div_le_div_of_nonneg_right hp (by dsimp [Z]; positivity)
    _ = _ := hafter.symm

end
end PaperA.Relay.Density
-/
-- P1 END PaperA.RelayDensityGibbs

-- P1 SOURCE PaperA.RelayDoubleCutCoordinates block
/-
module

public import PaperA.RelayWordMembranePhase
public import PaperA.CubicalTranslation

/-! Count the faces crossing both closing cuts. An arbitrary cut origin
is allowed by translating both closed chains before comparing them. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.Cubical.Grid
open PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.PauliQuotient PaperA.LogicalFiber

variable {L : ℕ} [NeZero L]

def doubleCutFaces (I : MembraneDirection) (C : Chain (Grid.Word L 4)) : Finset (Grid.Word L 4) :=
  C.support.filter (fun w => dirs w = I.val ∧ usesClosingEdges w)

theorem membrane_coefficient_eq_doubleCut (C : Chain (Grid.Word L 4)) (I : MembraneDirection) :
    (torusP 4 C) (membraneRepresentative I.val) = ((doubleCutFaces I C).card : ZMod 2) := by
  have atomValue (w : Grid.Word L 4) :
      (torusP 4 (atom w)) (membraneRepresentative I.val) =
        if dirs w = I.val ∧ usesClosingEdges w then 1 else 0 := by
    rw [torusP_atom_eq_representative]
    by_cases closed : usesClosingEdges w
    · rw [ite_eq_left closed,coordinateProjection_coefficient]
      simp [closed]
    · rw [ite_eq_right closed]
      simp [closed]
  have bits : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  conv_lhs => rw [← expand_atoms C,map_sum,Finsupp.finsetSum_apply]
  have count : (∑ w ∈ doubleCutFaces I C, (1 : ZMod 2)) =
      ((doubleCutFaces I C).card : ZMod 2) := by simp
  rw [← count, doubleCutFaces, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro w hw
  rw [map_smul,Finsupp.smul_apply,atomValue,bits _ (Finsupp.mem_support_iff.mp hw),one_smul]

theorem recode_shift_inverse (s : Vertex L) (C : Chain (Grid.Word L 4)) :
    recode (shiftWordEquiv s).symm (recode (shiftWordEquiv s) C) = C := by
  change (C.mapDomain (shiftWordEquiv s)).mapDomain (shiftWordEquiv s).symm = _
  rw [← Finsupp.mapDomain_comp]
  have eq : ((shiftWordEquiv s).symm : Grid.Word L 4 → Grid.Word L 4) ∘ shiftWordEquiv s = id :=
    funext ((shiftWordEquiv s).symm_apply_apply)
  rw [eq,Finsupp.mapDomain_id]

theorem shiftWordEquiv_inverse_d (s : Vertex L) (C : Chain (Grid.Word L 4)) :
    recode (shiftWordEquiv s).symm (d 4 C) = d 4 (recode (shiftWordEquiv s).symm C) := by
  have eq : (shiftWordEquiv s).symm = shiftWordEquiv (-s) := by
    apply Equiv.ext
    intro w
    rfl
  rw [eq,shiftWordEquiv_d]

theorem shift_native_grade (s : Vertex L) {q : ℕ} {C : Chain (Grid.Word L 4)} (hg : C ∈ grade q) :
    recode (shiftWordEquiv s) C ∈ grade q := by
  intro w hw
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
  exact (shiftWordEquiv_degree s v).trans (hg hv)

theorem sectorClass_of_shifted_doubleCut (s : Vertex L) (C D : TwoChain L)
    (closedC : d 4 C.val = 0) (closedD : d 4 D.val = 0)
    (coeff : ∀ I : MembraneDirection,
      ((doubleCutFaces I (recode (shiftWordEquiv s) C.val)).card : ZMod 2) =
        ((doubleCutFaces I (recode (shiftWordEquiv s) D.val)).card : ZMod 2)) :
    sectorClass C = sectorClass D := by
  let CS := recode (shiftWordEquiv s) C.val
  let DS := recode (shiftWordEquiv s) D.val
  have hc : CS ∈ grade 2 := shift_native_grade s C.property
  have hd : DS ∈ grade 2 := shift_native_grade s D.property
  have cc : d 4 CS = 0 := by rw [← shiftWordEquiv_d,closedC,map_zero]
  have cd : d 4 DS = 0 := by rw [← shiftWordEquiv_d,closedD,map_zero]
  have proj : torusP 4 CS = torusP 4 DS := by
    rw [torusP_twoChain_expansion CS hc,torusP_twoChain_expansion DS hd]
    apply Finset.sum_congr rfl
    intro I _
    rw [membrane_coefficient_eq_doubleCut,membrane_coefficient_eq_doubleCut,coeff I]
  obtain ⟨g,hg,edge⟩ := (torusP_eq_iff_boundary_of_cycles hc hd cc cd).mp proj
  let Gi := recode (shiftWordEquiv s).symm g
  have gi : Gi ∈ grade 3 := by
    have eq : (shiftWordEquiv s).symm = shiftWordEquiv (-s) := by
      apply Equiv.ext
      intro w
      rfl
    change recode (shiftWordEquiv s).symm g ∈ grade 3
    rw [eq]
    exact shift_native_grade _ hg
  have eq : d 4 Gi = C.val + D.val := by
    change d 4 (recode (shiftWordEquiv s).symm g) = _
    rw [← shiftWordEquiv_inverse_d,edge,map_add]
    change recode (shiftWordEquiv s).symm (recode (shiftWordEquiv s) C.val) +
      recode (shiftWordEquiv s).symm (recode (shiftWordEquiv s) D.val) = _
    rw [recode_shift_inverse,recode_shift_inverse]
  have relate : C + D = (⟨d 4 Gi,d_grade gi⟩ : TwoChain L) := Subtype.ext eq.symm
  have zero : sectorClass C + sectorClass D = 0 := by
    change (cubeBoundaries L).mkQ C + (cubeBoundaries L).mkQ D = 0
    rw [← map_add,relate]
    exact sectorClass_cube_boundary ⟨Gi,gi⟩
  exact (add_eq_zero_iff_eq_neg.mp zero).trans (ZModModule.neg_eq_self _)

theorem nativeFaceWord_sign_of_shifted_doubleCut (hL : 5 ≤ L) (base : SyndromeSection hL)
    (χ : logicalKernel hL →ₗ[ZMod 2] ZMod 2) (kind : PauliKind) (s : Syndrome (L := L)) (w : FaceWord L)
    (F₀ F₁ plane : TwoChain L) (untouched : SectorClass L) (sheet : logicalKernel hL)
    (first : (base s).val = placeSector kind (sectorClass F₀) untouched)
    (last : (base (endState hL s (nativeFaceWord hL kind w))).val =
      placeSector kind (sectorClass F₁) untouched)
    (reference : sheet.val = placeSector kind (sectorClass plane) 0)
    (detected : χ sheet = 1)
    (closed : d 4 (F₀ + faceWordTwoChain hL w + F₁ : TwoChain L).val = 0)
    (planeClosed : d 4 plane.val = 0) (origin : Vertex L)
    (coeff : ∀ I : MembraneDirection,
      ((doubleCutFaces I (recode (shiftWordEquiv origin) (F₀ + faceWordTwoChain hL w + F₁ : TwoChain L).val)).card :
        ZMod 2) = ((doubleCutFaces I (recode (shiftWordEquiv origin) plane.val)).card : ZMod 2)) :
    signProduct hL base χ s (nativeFaceWord hL kind w) = -1 := by
  have classEq := sectorClass_of_shifted_doubleCut origin _ plane closed planeClosed coeff
  apply signProduct_eq_neg_one_of_closed_class hL base χ s _ sheet detected
  rw [first,last,nativeFaceWord_applied_class,placeSector_add,placeSector_add,add_zero,ZModModule.add_self,reference]
  congr 1

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayDoubleCutCoordinates

-- P1 SOURCE PaperA.RelayLaneScanGeometry block
/-
module

public import PaperA.RelayLaneProtocol

/-! Place the sweep cylinder of each stage at the actual parked or
moving tube in the deterministic relay itinerary. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising
open PaperA.Relay.Tube PaperA.Relay.Exchange PaperA.Relay.Marked

variable {L : ℕ} [NeZero L]

def stageCylinderCentre (lane : Lane L) (i : Fin (lane.M + 2)) : Vertex L :=
  if i.val = 0 ∨ i.val = lane.M + 1 then lane.a
  else station lane.f lane.a lane.rho lane.b lane.M (i.val - 1)

def stageCylinderDirection (lane : Lane L) (i : Fin (lane.M + 2)) : Axis :=
  if i.val = 0 ∨ i.val = lane.M + 1 then lane.f.park else lane.f.travel

def stageCylinderGap (lane : Lane L) (i : Fin (lane.M + 2)) : ℕ :=
  if i.val = 0 ∨ i.val = lane.M + 1 then 2 * lane.rho + 3 * lane.b + 1
  else L / lane.M + if i.val - 1 < L % lane.M then 1 else 0

def stageCylinderFrame (f : Directions) : Equiv.Perm Axis :=
  ((Equiv.swap (1 : Axis) 2).trans (Equiv.swap (1 : Axis) 3)).trans f.axes

theorem stageCylinderFrame_long (f : Directions) : stageCylinderFrame f 0 = f.long := by
  change f.axes (Equiv.swap (1 : Axis) 3 (Equiv.swap (1 : Axis) 2 0)) = f.axes 0
  congr 1

theorem stageCylinderFrame_transverse (f : Directions) :
    stageCylinderFrame f 1 = f.park ∧ stageCylinderFrame f 2 = f.spectator ∧
      stageCylinderFrame f 3 = f.travel := by
  constructor
  · change f.axes (Equiv.swap (1 : Axis) 3 (Equiv.swap (1 : Axis) 2 1)) = f.axes 2
    congr 1
  constructor
  · change f.axes (Equiv.swap (1 : Axis) 3 (Equiv.swap (1 : Axis) 2 2)) = f.axes 3
    congr 1
  · change f.axes (Equiv.swap (1 : Axis) 3 (Equiv.swap (1 : Axis) 2 3)) = f.axes 1
    congr 1

theorem stageCylinderDirection_ne_long (lane : Lane L) (i : Fin (lane.M + 2)) :
    stageCylinderDirection lane i ≠ lane.f.long := by
  unfold stageCylinderDirection
  split
  · exact lane.f.park_ne_long
  · exact lane.f.travel_ne_long

theorem stageCylinder_transverse_pair (lane : Lane L) (hL : 5 ≤ L) {τ : ℕ}
    (cut : 4 * τ + 2 < L) (gap : τ + 2 < 3 * lane.b)
    (i : Fin (lane.M + 2)) {P : Finset (Bond L) × Finset (Bond L)}
    (preL : physical (edgeBits P.1)) (preR : physical (edgeBits P.2))
    (good : lane.goodPairAt τ i.val P) :
    let c := stageCylinderCentre lane i
    let d := stageCylinderDirection lane i
    let g := stageCylinderGap lane i
    let U := tube lane.f.long lane.rho c
    let W := tube lane.f.long lane.rho (shift d g c)
    lane.activeTubes i.val = U ∪ W ∧ ∃ A B, TubeExchange P U W A B τ lane.class := by
  by_cases start : i.val = 0
  · simp only [Lane.goodPairAt,start,ite_true] at good
    obtain ⟨a,b,cav⟩ := good
    have result := (nucleation_on_lane lane hL cut gap a b cav preL preR).1
    simp only [stageCylinderCentre,stageCylinderDirection,stageCylinderGap,start,true_or,ite_true,
      Lane.activeTubes,Lane.parked,Lane.moving,station,stationOffset_at_start,shift_zero]
    refine ⟨True.intro,lane.moving 0,lane.parked,?_⟩
    simpa only [Lane.parked,Lane.moving,station,stationOffset_at_start,shift_zero] using result
  · by_cases finish : i.val = lane.M + 1
    · simp only [Lane.goodPairAt,finish,Nat.succ_ne_zero,ite_false,ite_true] at good
      obtain ⟨a,b,cav⟩ := good
      have result := (closure_on_lane lane hL cut gap a b cav preL preR).1
      rw [lane.moving_closed] at result
      simp only [stageCylinderCentre,stageCylinderDirection,stageCylinderGap,finish,or_true,ite_true,
        Lane.activeTubes,Nat.succ_ne_zero,ite_false,Lane.parked,Lane.moving,station,stationOffset_at_end L lane.M lane.stages_pos,
        stationOffset_at_start,shift_zero]
      rw [shift_period]
      refine ⟨rfl,lane.moving 0,lane.parked,?_⟩
      simpa only [Lane.parked,Lane.moving,station,stationOffset_at_start,shift_zero] using result
    · simp only [Lane.goodPairAt,start,finish,ite_false] at good
      obtain ⟨t,a,b,c,s,cav⟩ := good
      have next : (i.val - 1) + 1 = i.val := by omega
      let nc : TubeComponent P.2 (lane.moving (i.val - 1 + 1)) lane.class :=
        ⟨c.edges,c.whole,fun e he => by rw [next]; exact c.contained e he,c.winding⟩
      have cov : GoodCavities P (unionEdges (b.edges,a.edges),unionEdges (nc.edges,s.edges)) τ := cav
      have result := (relay_on_lane lane hL (i.val - 1) t cut gap a b nc s cov preL preR).1
      have move : lane.moving (i.val - 1 + 1) = tube lane.f.long lane.rho
          (shift lane.f.travel (L / lane.M + if i.val - 1 < L % lane.M then 1 else 0)
            (station lane.f lane.a lane.rho lane.b lane.M (i.val - 1))) := by
        unfold Lane.moving
        rw [station_next]
      rw [move] at result
      simp only [stageCylinderCentre,stageCylinderDirection,stageCylinderGap,start,finish,or_self,ite_false,
        Lane.activeTubes]
      rw [← next,move]
      exact ⟨rfl,_,_,result⟩

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayLaneScanGeometry

-- P1 SOURCE PaperA.RelayMarkSizes block
/-
module

public import PaperA.RelayStageTypes
public import PaperA.RelayFluxTranslation

/-! A good background has only small components, while a nonzero winding
forces at least one bond on every parallel cut. -/

@[expose] public section
namespace PaperA.Relay.Marked
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.FK.Torus.IsingGeometry
open PaperA.Ising PaperA.Ising.Torus PaperA.Components
open PaperA.Relay.Current PaperA.Relay.Exchange PaperA.Relay.Tube

section FiniteGraph
variable {V E : Type*} {G : Graph V E} {S A B : Finset E}

theorem whole_subset_of_shared_edge (m : Whole G S A) (n : Whole G S B)
    {a : E} (hA : a ∈ A) (hB : a ∈ B) : A ⊆ B := by
  have along {u v : E} (p : Connected (Adjacent G) A u v) : u ∈ B ↔ v ∈ B := by
    induction p with
    | rel x y h => exact
        ⟨fun hx => n.closed x hx y (m.subset h.2.1) h.2.2,
          fun hy => n.closed y hy x (m.subset h.1) (adjacent_symm h.2.2)⟩
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  intro e he
  exact (along (m.connected a hA e he)).mp hB

theorem whole_eq_of_shared_edge (m : Whole G S A) (n : Whole G S B)
    {a : E} (hA : a ∈ A) (hB : a ∈ B) : A = B :=
  Finset.Subset.antisymm (whole_subset_of_shared_edge m n hA hB) (whole_subset_of_shared_edge n m hB hA)

theorem whole_restrict (m : Whole G S A) {T : Finset E} (hA : A ⊆ T) (hT : T ⊆ S) :
    Whole G T A :=
  ⟨m.nonempty,hA,m.connected,fun a ha b hb h => m.closed a ha b (hT hb) h⟩

theorem mem_removeMark {A M : Finset E} {e : E} : e ∈ removeMark A M ↔ e ∈ A ∧ e ∉ M :=
  Finset.mem_sdiff

theorem removeMark_subset (A M : Finset E) : removeMark A M ⊆ A :=
  fun _ he => (mem_removeMark.mp he).1

end FiniteGraph

variable {L : ℕ} [NeZero L]

theorem bondAnchor_is_endpoint (hL : 5 ≤ L) (e : Bond L) :
    Hits (graph L) {(bondAnchor e).2} e := by
  obtain ⟨⟨d,x⟩,rfl⟩ := (bondAnchorEquiv hL).symm.surjective e
  change Hits (graph L) {(bondAnchor (bondOfAnchor hL d x)).2} (bondOfAnchor hL d x)
  rw [bondAnchor_bondOfAnchor]
  have endpoints := graph_endpoints_bondOfAnchor hL d x
  have order := ordered_or_swapped_of_pair_eq endpoints
  rcases order with ⟨hs,_⟩ | ⟨_,hd⟩
  · exact .inl (Set.mem_singleton_iff.mpr hs)
  · exact .inr (Set.mem_singleton_iff.mpr hd)

theorem component_edges_le_of_small (hL : 5 ≤ L) {τ : ℕ} (size : 2 * τ < L)
    {S C : Finset (Bond L)} (m : Whole (graph L) S C)
    (small : ¬Large (graph L) supDistance (τ + 1) S) :
    C.card ≤ 4 * (2 * τ + 1) ^ 4 := by
  obtain ⟨start,hs⟩ := m.nonempty
  let u := (graph L).src start
  have reachFrom {e : Bond L} (he : e ∈ C) : e ∈ touching (graph L) S {u} :=
    touching_mono m.subset (Finset.mem_filter.mpr
      ⟨he,start,hs,Or.inl rfl,m.connected start hs e he⟩)
  have avoid : ∀ a ∈ ({u} : Set (Vertex L)), ∀ v, Reach (graph L) S a v →
      v ∉ {v | τ < supDistance u v} := by
    intro a ha v p hv
    have eq := Set.mem_singleton_iff.mp ha
    exact small ⟨u,v,by exact hv,eq ▸ p⟩
  have bounded (e : Bond L) (he : e ∈ C) : (bondAnchor e).2 ∈ supBall u τ := by
    have no := touching_endpoints avoid (reachFrom he)
    have hdist : supDistance u (bondAnchor e).2 ≤ τ := by
      by_contra nf
      apply no
      rcases bondAnchor_is_endpoint hL e with hs | hd
      · exact .inl (Set.mem_singleton_iff.mp hs ▸ (lt_of_not_ge nf))
      · exact .inr (Set.mem_singleton_iff.mp hd ▸ (lt_of_not_ge nf))
    exact mem_supBall.mpr fun i => (Finset.le_sup
      (f := fun j : Axis => coordDistance (u j) ((bondAnchor e).2 j)) (Finset.mem_univ i)).trans hdist
  have hs : C.map (bondAnchorEquiv hL).toEmbedding ⊆ Finset.univ.product (supBall u τ) := by
    intro p hp
    obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp hp
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _,bounded e he⟩
  rw [← Finset.card_map (bondAnchorEquiv hL).toEmbedding]
  refine (Finset.card_le_card hs).trans (le_of_eq ?_)
  calc
    _ = (Finset.univ : Finset Axis).card * (supBall u τ).card := Finset.card_product _ _
    _ = _ := by simp [supBall_card u size,Axis]

theorem winding_support_ge_period (hL : 5 ≤ L) (i : Axis) {C : Finset (Bond L)}
    (cycle : (incident (graph L)).mulVecLin (edgeBits C) = 0)
    (wind : h (edgeBits C) i ≠ 0) : L ≤ C.card := by
  have flux (k : Fin L) : layerFlux i k C ≠ 0 := by
    rw [layerFlux_constant hL i C cycle k (-1),← winding_eq_layerFlux hL]
    exact wind
  have cross (k : Fin L) : ∃ e ∈ C, crossesLayer i k e := by
    by_contra none
    push Not at none
    exact flux k (Finset.sum_eq_zero fun e he => ite_eq_right (none e he))
  choose bond on crosses using cross
  let embedding : Fin L → ↥C := fun k => ⟨bond k,on k⟩
  have inj : Function.Injective embedding := by
    intro a b eq
    have eq' : bond a = bond b := congrArg Subtype.val eq
    have w₁ := (crosses a).2
    have w₂ := (crosses b).2
    rw [eq'] at w₁
    exact w₁.symm.trans w₂
  simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective embedding inj

theorem non_mark_component_edges_le (hL : 5 ≤ L) {τ : ℕ} (size : 2 * τ < L)
    {S C M N : Finset (Bond L)}
    (c : Whole (graph L) S C) (m : Whole (graph L) S M) (n : Whole (graph L) S N)
    (hm : C ≠ M) (hn : C ≠ N)
    (small : ¬Large (graph L) supDistance (τ + 1) (removeMark S (unionEdges (M,N)))) :
    C.card ≤ 4 * (2 * τ + 1) ^ 4 := by
  apply component_edges_le_of_small hL size _ small
  have sub : C ⊆ removeMark S (unionEdges (M,N)) := by
    intro e he
    apply mem_removeMark.mpr
    refine ⟨c.subset he,?_⟩
    intro hu
    exact ((mem_unionEdges_iff (M,N) e).mp hu).elim
      (fun he' => hm (whole_eq_of_shared_edge c m he he'))
      (fun he' => hn (whole_eq_of_shared_edge c n he he'))
  exact whole_restrict c sub (removeMark_subset _ _)

end
end PaperA.Relay.Marked
-/
-- P1 END PaperA.RelayMarkSizes

-- P1 SOURCE PaperA.RelayNativeThomsonPaths block
/-
module

public import PaperA.RelayNativeSlotNormalization
public import PaperA.RelayPaperFieldScanPhase

/-! The conditioned scan is a finite family of paths for the native
signed Thomson bound. Its time marginal is the literal global-slot law. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus
open PaperA.FiniteBadEvents PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.PauliQuotient PaperA.LogicalFiber
open PaperA.Relay.Tube PaperA.Relay.Current PaperA.Relay.Marked

variable {L : ℕ} [NeZero L]

private theorem endState_append_word (hL : 5 ≤ L) (s : Syndrome (L := L)) (w v : Word L) :
    endState hL s (w ++ v) = endState hL (endState hL s w) v := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => cases a with
    | none => exact ih s
    | some a => exact ih (updateSyndrome hL a s)

theorem endState_take_successor (hL : 5 ≤ L) (s : Syndrome (L := L)) (word : Word L) (i : ℕ) :
    endState hL s (word.take (i+1)) =
      match word[i]?.getD none with
      | none => endState hL s (word.take i)
      | some a => updateSyndrome hL a (endState hL s (word.take i)) := by
  by_cases inside : i < word.length
  · rw [List.take_succ_eq_append_getElem inside,endState_append_word,
      getElem?_pos word i inside]
    cases word[i] <;> rfl
  · rw [List.take_of_length_le (by omega : word.length ≤ i+1),
      List.take_of_length_le (by omega : word.length ≤ i),getElem?_neg word i inside]
    rfl

def nativePathOfWord (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (base : SyndromeSection hL) (χ : logicalKernel hL →ₗ[ZMod 2] ZMod 2)
    (R : SingleFaceKMSRates (L := L)) (N : ℕ) (s : Syndrome (L := L)) (word : Word L) :
    NativePath (nativeKMSSignedSystem hL wX wZ base χ R) N where
  state i := endState hL s (word.take i)
  action i := word[i]?.getD none
  valid i _ := by
    rw [endState_take_successor]
    cases word[i]?.getD none <;> rfl

theorem nativePathOfWord_transportSign (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (base : SyndromeSection hL) (χ : logicalKernel hL →ₗ[ZMod 2] ZMod 2)
    (R : SingleFaceKMSRates (L := L)) (N : ℕ) (s : Syndrome (L := L)) (word : Word L) (i : ℕ) :
    (nativePathOfWord hL wX wZ base χ R N s word).transportSign i =
      signProduct hL base χ s (word.take i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [NativePath.transportSign,ih,NativePath.stepSign]
    by_cases inside : i < word.length
    · rw [List.take_succ_eq_append_getElem inside,signProduct_append]
      simp only [nativePathOfWord,getElem?_pos word i inside,Option.getD_some]
      cases word[i] <;> simp [signProduct,nativeKMSSignedSystem]
    · rw [List.take_of_length_le (by omega : word.length ≤ i+1),
        List.take_of_length_le (by omega : word.length ≤ i)]
      simp [nativePathOfWord,getElem?_neg word i inside]

abbrev LanePathSample (lane : Lane L) := LaneTuple lane × Finset (Bond L)

def nativeRelayPathFamily (lane : Lane L) (hL : 5 ≤ L) {τ B : ℕ}
    (fits : LaneSweepFits lane τ B) (wX wZ : Edge (Fin L) → ℝ)
    (χ : logicalKernel hL →ₗ[ZMod 2] ZMod 2) (R : SingleFaceKMSRates (L := L))
    (kind : PauliKind) (p : LanePathSample lane) :
    NativePath (nativeKMSSignedSystem hL wX wZ (integerLiftFillingSection hL) χ R) ((lane.M+2)*L^2) :=
  if hp : lane.densityDomain τ p.1 ∧ physical (edgeBits p.2) then
    nativePathOfWord hL wX wZ (integerLiftFillingSection hL) χ R _
      (syndromeWithActiveMask kind ⟨edgeBits p.1.1,hp.1.1.1⟩ ⟨edgeBits p.2,hp.2⟩)
      (laneNativeWord lane hL fits p.1 kind)
  else
    nativePathOfWord hL wX wZ (integerLiftFillingSection hL) χ R _ (syndrome hL 0) []

def nativeRelayPathWeight (lane : Lane L) (τ : ℕ) (x : ℝ) (p : LanePathSample lane) : ℝ :=
  (if lane.densityDomain τ p.1 ∧ physical (edgeBits p.2)
    then tupleLaw x p.1 * sectorLaw L x p.2 else 0) /
    eventMass (tupleLaw x) (lane.densityDomain τ)

theorem nativeRelayPathWeight_nonneg (lane : Lane L) (τ : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (p : LanePathSample lane) : 0 ≤ nativeRelayPathWeight lane τ x p := by
  unfold nativeRelayPathWeight
  apply div_nonneg
  · split
    · exact mul_nonneg (tupleLaw_nonneg hx p.1) (sectorLaw_nonneg L hx p.2)
    · exact le_rfl
  · unfold eventMass
    exact Finset.sum_nonneg fun q _ => by split <;> first | exact tupleLaw_nonneg hx q | exact le_rfl

set_option maxHeartbeats 1000000 in
theorem nativeRelayPath_timeMarginal (lane : Lane L) (hL : 5 ≤ L) {τ B : ℕ}
    (fits : LaneSweepFits lane τ B) (wX wZ : Edge (Fin L) → ℝ) {x : ℝ} (hx : 0 ≤ x)
    (χ : logicalKernel hL →ₗ[ZMod 2] ZMod 2) (R : SingleFaceKMSRates (L := L)) (kind : PauliKind)
    (k : ℕ) (s : Syndrome (L := L)) :
    timeMarginal (nativeRelayPathWeight lane τ x) (nativeRelayPathFamily lane hL fits wX wZ χ R kind) k s =
      nativeGlobalSlotMass lane hL fits x kind k s := by
  classical
  let Z := eventMass (tupleLaw x) (lane.densityDomain τ)
  let μ := fun p : LanePathSample lane => tupleLaw x p.1 * sectorLaw L x p.2
  let E (p : LanePathSample lane) :=
    ∃ good : lane.densityDomain τ p.1, ∃ legal : physical (edgeBits p.2),
      endState hL (syndromeWithActiveMask kind ⟨edgeBits p.1.1,good.1.1⟩ ⟨edgeBits p.2,legal⟩)
        ((laneNativeWord lane hL fits p.1 kind).take k) = s
  have den : eventMass μ (fun p => lane.densityDomain τ p.1 ∧ True) = Z := by
    exact (eventMass_product (tupleLaw x) (sectorLaw L x) (lane.densityDomain τ) (fun _ => True)).trans
      (by rw [eventMass_sector_unrestricted (L := L) x hx,mul_one])
  unfold timeMarginal
  have per (p : LanePathSample lane) :
      @ite ℝ ((nativeRelayPathFamily lane hL fits wX wZ χ R kind p).state k = s)
        (Classical.propDecidable _) (nativeRelayPathWeight lane τ x p) 0 =
      (if E p then μ p else 0)/Z := by
    by_cases hp : lane.densityDomain τ p.1 ∧ physical (edgeBits p.2)
    · have he : E p ↔ (nativeRelayPathFamily lane hL fits wX wZ χ R kind p).state k = s := by
        simp only [nativeRelayPathFamily,dite_eq_left hp,nativePathOfWord]
        exact ⟨fun h => h.choose_spec.choose_spec,fun h => ⟨hp.1,hp.2,h⟩⟩
      simp only [he,nativeRelayPathWeight,ite_eq_left hp,μ,Z]
      split <;> simp
    · have he : ¬ E p := fun h => hp ⟨h.choose,h.choose_spec.choose⟩
      simp [nativeRelayPathWeight,hp,he]
  calc
    _ = ∑ p : LanePathSample lane, (if E p then μ p else 0)/Z := Finset.sum_congr rfl (fun p _ => per p)
    _ = nativeGlobalSlotMass lane hL fits x kind k s := by
      rw [← Finset.sum_div]
      have hnum : (∑ p : LanePathSample lane, if E p then μ p else 0) = eventMass μ E := by
        unfold eventMass
        apply Finset.sum_congr rfl
        intro p _
        by_cases hp : E p <;> simp only [hp,ite_true,ite_false]
      rw [hnum,← den]
      rfl

theorem nativeRelayPathWeight_sum_one (lane : Lane L) (hL : 5 ≤ L) {τ B : ℕ}
    (fits : LaneSweepFits lane τ B) {x : ℝ} (hx : 0 ≤ x)
    (goodMass : 0 < eventMass (tupleLaw x) (lane.densityDomain τ)) :
    ∑ p : LanePathSample lane, nativeRelayPathWeight lane τ x p = 1 := by
  let R : SingleFaceKMSRates (L := L) := referenceRelayRates 1 zero_lt_one
  let paths := nativeRelayPathFamily lane hL fits (fun _ => 0) (fun _ => 0) 0 R .z
  rw [← marginal_sum (nativeRelayPathWeight lane τ x) paths 0]
  simp only [paths,nativeRelayPath_timeMarginal lane hL fits _ _ hx 0 R .z]
  exact nativeGlobalSlotMass_sum_one lane hL fits hx goodMass .z 0

theorem nativeRelayPath_sign_of_good (lane : Lane L) (hL : 5 ≤ L) {τ B : ℕ}
    (cut : 4*τ+2 < L) (gap : τ+2 < 3*lane.b) (fits : LaneSweepFits lane τ B)
    (travel : 2*laneCutRadius lane τ+1 < firstTravelGap lane)
    (park : parkOffset lane + laneCutRadius lane τ < L/2)
    (wX wZ : Edge (Fin L) → ℝ) (χ : logicalKernel hL →ₗ[ZMod 2] ZMod 2)
    (R : SingleFaceKMSRates (L := L)) (kind : PauliKind)
    (detect : χ (laneLogicalMembrane lane τ hL kind) = 1)
    (p : LanePathSample lane) (good : lane.densityDomain τ p.1 ∧ physical (edgeBits p.2)) :
    (nativeRelayPathFamily lane hL fits wX wZ χ R kind p).transportSign ((lane.M+2)*L^2) = -1 := by
  rw [nativeRelayPathFamily,dite_eq_left good,nativePathOfWord_transportSign,
    List.take_of_length_le (le_of_eq (laneNativeWord_length lane hL cut gap fits good.1 kind))]
  exact laneNativeWord_sign_integerLiftFillingSection lane hL cut gap fits good.1 travel park
    kind ⟨edgeBits p.2,good.2⟩ χ detect

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayNativeThomsonPaths

-- P1 SOURCE PaperA.RelayPrefixTransport block
/-
module

public import PaperA.RelayTypeTranslation
public import PaperA.RelayDensity
public import PaperA.RelayCavityFactorization

/-! The prefix transport in relay:lem:good comes from composing the actual
two-coordinate exchanges. Only the two active coordinates have to be checked
for physical admissibility at a successful stage. -/

@[expose] public section
namespace PaperA.Relay
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Cubical PaperA.FiniteBadEvents
open PaperA.Relay.Current PaperA.Relay.Exchange PaperA.Relay.Marked PaperA.Relay.Density

variable {L : ℕ} [NeZero L] {I : Type*}

def tubeSlot (j : I) (U : Set (Vertex L)) : Tuple (Bond L) I → Tuple (Bond L) I :=
  slot j (fun S => touching (graph L) S U)

theorem tubeSlot_involutive (j : I) (U : Set (Vertex L)) : Function.Involutive (tubeSlot j U) :=
  slot_involutive _ _

theorem tubeSlot_active (j : I) (U : Set (Vertex L)) (t : Tuple (Bond L) I) :
    ((tubeSlot j U t).1,(tubeSlot j U t).2 j) = exchange (graph L) U (t.1,t.2 j) := by
  simp [tubeSlot,slot,exchange]

theorem tubeSlot_other {i j : I} (ne : i ≠ j) (U : Set (Vertex L)) (t : Tuple (Bond L) I) :
    (tubeSlot j U t).2 i = t.2 i := by
  simp [tubeSlot,slot,Function.update_of_ne ne]

def physicalTuple (t : Tuple (Bond L) I) : Prop :=
  physical (edgeBits t.1) ∧ ∀ j, physical (edgeBits (t.2 j))

theorem tubeSlot_physical (j : I) (U : Set (Vertex L)) (t : Tuple (Bond L) I)
    (input : physicalTuple t)
    (output : physical (edgeBits (exchange (graph L) U (t.1,t.2 j)).1) ∧
      physical (edgeBits (exchange (graph L) U (t.1,t.2 j)).2)) :
    physicalTuple (tubeSlot j U t) := by
  have pair := tubeSlot_active j U t
  have p := congrArg Prod.fst pair
  have q : (tubeSlot j U t).2 j = (exchange (graph L) U (t.1,t.2 j)).2 := congrArg Prod.snd pair
  refine ⟨p.symm ▸ output.1,?_⟩
  intro i
  by_cases h : i = j
  · subst i
    rw [q]
    exact output.2
  · rw [tubeSlot_other h]
    exact input.2 i

def sectorLaw (L : ℕ) [NeZero L] (x : ℝ) : Finset (Bond L) → ℝ :=
  nullSubgraphLaw (graph L) (fun _ => x) h

theorem sectorLaw_nonneg (L : ℕ) [NeZero L] {x : ℝ} (hx : 0 ≤ x) (A : Finset (Bond L)) :
    0 ≤ sectorLaw L x A := nullSubgraphLaw_nonneg _ _ (fun _ => hx) _ _

theorem sectorLaw_physical_weight (hL : 5 ≤ L) (x : ℝ) (A : Finset (Bond L))
    (phys : physical (edgeBits A)) :
    sectorLaw L x A = sourceWeight (fun _ => x) A / nullPartition (graph L) (fun _ => x) h := by
  have nv : NullSubgraph (graph L) h A := (physical_iff hL _).mp phys
  unfold sectorLaw nullSubgraphLaw
  rw [nullPoint_eq_weight_ite,ite_eq_left nv]

theorem sectorPair_exchange_weight (hL : 5 ≤ L) (x : ℝ) (U : Set (Vertex L))
    (P : Finset (Bond L) × Finset (Bond L))
    (preL : physical (edgeBits P.1)) (preR : physical (edgeBits P.2))
    (postL : physical (edgeBits (exchange (graph L) U P).1))
    (postR : physical (edgeBits (exchange (graph L) U P).2)) :
    sectorLaw L x (exchange (graph L) U P).1 * sectorLaw L x (exchange (graph L) U P).2 =
      sectorLaw L x P.1 * sectorLaw L x P.2 := by
  rw [sectorLaw_physical_weight hL x _ preL,sectorLaw_physical_weight hL x _ preR,
    sectorLaw_physical_weight hL x _ postL,sectorLaw_physical_weight hL x _ postR,
    div_mul_div_comm,div_mul_div_comm,exchange_product_weight]

variable [Fintype I]

def tupleLaw (x : ℝ) (t : Tuple (Bond L) I) : ℝ :=
  sectorLaw L x t.1 * ∏ j, sectorLaw L x (t.2 j)

theorem tupleLaw_nonneg {x : ℝ} (hx : 0 ≤ x) (t : Tuple (Bond L) I) : 0 ≤ tupleLaw x t :=
  mul_nonneg (sectorLaw_nonneg _ hx _) (Finset.prod_nonneg fun _ _ => sectorLaw_nonneg _ hx _)

theorem tupleLaw_active (x : ℝ) (t : Tuple (Bond L) I) (j : I) :
    tupleLaw x t = (sectorLaw L x t.1 * sectorLaw L x (t.2 j)) *
      ∏ k ∈ Finset.univ.erase j, sectorLaw L x (t.2 k) := by
  unfold tupleLaw
  rw [mul_assoc]
  exact congrArg (sectorLaw L x t.1 * ·)
    (Finset.mul_prod_erase Finset.univ (fun k : I => sectorLaw L x (t.2 k)) (Finset.mem_univ j)).symm

theorem tubeSlot_weight (hL : 5 ≤ L) (x : ℝ) (j : I) (U : Set (Vertex L)) (t : Tuple (Bond L) I)
    (pre : physicalTuple t) (post : physicalTuple (tubeSlot j U t)) :
    tupleLaw x (tubeSlot j U t) = tupleLaw x t := by
  have pair := tubeSlot_active j U t
  have postL := congrArg Prod.fst pair ▸ post.1
  have q : (tubeSlot j U t).2 j = (exchange (graph L) U (t.1,t.2 j)).2 := congrArg Prod.snd pair
  have postR : physical (edgeBits (exchange (graph L) U (t.1,t.2 j)).2) := by
    rw [← q]
    exact post.2 j
  have eqW := sectorPair_exchange_weight hL x U (t.1,t.2 j) pre.1 (pre.2 j) postL postR
  have pairWeight :=
    congrArg (fun P : Finset (Bond L) × Finset (Bond L) => sectorLaw L x P.1 * sectorLaw L x P.2) pair
  rw [tupleLaw_active x _ j,tupleLaw_active x t j,pairWeight,eqW]
  congr 1
  apply Finset.prod_congr rfl
  intro k hk
  rw [tubeSlot_other (Finset.mem_erase.mp hk).1]

def runExchanges (partner : ℕ → I) (tubes : ℕ → Set (Vertex L)) :
    ℕ → Tuple (Bond L) I → Tuple (Bond L) I
  | 0, t => t
  | n+1, t => tubeSlot (partner n) (tubes n) (runExchanges partner tubes n t)

omit [Fintype I] in
theorem runExchanges_injective (partner : ℕ → I) (tubes : ℕ → Set (Vertex L)) (n : ℕ) :
    Function.Injective (runExchanges partner tubes n) := by
  induction n with
  | zero => exact fun _ _ he => he
  | succ n ih => exact (tubeSlot_involutive (partner n) (tubes n)).injective.comp ih

theorem runExchanges_physical_weight (hL : 5 ≤ L) (x : ℝ) {N : ℕ}
    (partner : ℕ → I) (tubes : ℕ → Set (Vertex L)) (good : Fin N → Tuple (Bond L) I → Prop)
    (admissible : ∀ i t, physicalTuple t → good i t →
      physicalTuple (tubeSlot (partner i.val) (tubes i.val) t))
    (t : Tuple (Bond L) I) (start : physicalTuple t) (n : ℕ) (bound : n ≤ N)
    (earlier : ∀ i : Fin N, i.val < n → good i (runExchanges partner tubes i.val t)) :
    physicalTuple (runExchanges partner tubes n t) ∧
      tupleLaw x (runExchanges partner tubes n t) = tupleLaw x t := by
  induction n with
  | zero => exact ⟨start,rfl⟩
  | succ n ih =>
    obtain ⟨safe,mass⟩ := ih (by omega) (fun i hi => earlier i (by omega))
    let i : Fin N := ⟨n,by omega⟩
    have next := admissible i _ safe (earlier i (by change n < n + 1; omega))
    exact ⟨next,(tubeSlot_weight hL x (partner n) (tubes n) _ safe next).trans mass⟩

/-- In the first-failure estimate the transports are the actual exchange
prefixes. Local admissibility follows from each good-stage exchange. -/
theorem good_schedule_of_actual_prefix [DecidableEq I] (hL : 5 ≤ L) (x : ℝ) (hx : 0 ≤ x) (M : ℕ)
    (η ratio T₀ : ℝ) (partner : ℕ → I) (tubes : ℕ → Set (Vertex L))
    (initial : Tuple (Bond L) I → Prop) (final : Tuple (Bond L) I → Prop)
    (good : Fin (M + 2) → Tuple (Bond L) I → Prop)
    (badClass : Fin (M + 2) → Tuple (Bond L) I → Prop) (badOutput : Tuple (Bond L) I → Prop)
    (start : ∀ t, initial t → physicalTuple t)
    (admissible : ∀ i t, physicalTuple t → good i t →
      physicalTuple (tubeSlot (partner i.val) (tubes i.val) t))
    (prefix_maps : ∀ i t, firstFailure initial (fun j u => good j (runExchanges partner tubes j.val u)) i t →
      badClass i (runExchanges partner tubes i.val t))
    (stage_mass : ∀ i, eventMass (tupleLaw x) (badClass i) ≤
      scheduleStageError M L η ratio i * eventMass (tupleLaw x) initial)
    (terminal_maps : ∀ t, initial t ∧ (∀ i, good i (runExchanges partner tubes i.val t)) ∧
      ¬ final (runExchanges partner tubes (M + 2) t) → badOutput (runExchanges partner tubes (M + 2) t))
    (terminal_mass : eventMass (tupleLaw x) badOutput ≤ T₀ * eventMass (tupleLaw x) initial) :
    (1 - (T₀ + η * (2 * ratio + M * L * ratio ^ 2))) * eventMass (tupleLaw x) initial ≤
      eventMass (tupleLaw x) (fun t => initial t ∧ (∀ i, good i (runExchanges partner tubes i.val t)) ∧
        final (runExchanges partner tubes (M + 2) t)) := by
  refine good_schedule_of_prefix_transports (tupleLaw x) (tupleLaw_nonneg hx) M L η ratio T₀
    initial (fun t => final (runExchanges partner tubes (M + 2) t))
    (fun i t => good i (runExchanges partner tubes i.val t))
    (fun i => runExchanges partner tubes i.val) (runExchanges partner tubes (M + 2))
    badClass badOutput (fun i => (runExchanges_injective partner tubes i.val).injOn) ?_ prefix_maps stage_mass
    (runExchanges_injective partner tubes (M + 2)).injOn ?_ terminal_maps terminal_mass
  · intro i t hf
    exact (runExchanges_physical_weight hL x partner tubes good admissible t (start t hf.1)
      i.val i.isLt.le (fun j hj => hf.2.1 j hj)).2
  · intro t hf
    exact (runExchanges_physical_weight hL x partner tubes good admissible t (start t hf.1)
      (M + 2) le_rfl (fun j _ => hf.2.1 j)).2

end
end PaperA.Relay
-/
-- P1 END PaperA.RelayPrefixTransport

-- P1 SOURCE PaperA.RelayPrismTravelCut block
/-
module

public import PaperA.RelayLayerCutParity

/-! In the scan frame, longitudinal/travel double cuts are in bijection
with the transverse edges crossing the chosen travel cut. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical Fin.NatCast BigOperators
open PaperA.Cubical PaperA.Cubical.Grid Tile

variable {L : ℕ} [NeZero L]

def longitudinalTravelAxes : MembraneDirection := ⟨{0,3},by decide⟩

theorem closingCoordinate_val_add_one : (closingCoordinate (L := L)).val + 1 = L := by
  have pos := Nat.pos_of_ne_zero (NeZero.ne L)
  change L-1+1=L
  omega

theorem shiftedPrism_mem_longitudinalTravelCut (s : Vertex L) (A : Arc L) (m : ℕ)
    (small : m < L) (travelShift : s 3 = closingCoordinate - (A.start + (m : Fin L)))
    (c : Fin L) (longShift : c + s 0 = closingCoordinate)
    (u : Grid.Word L 3) (deg : degree u = 1) :
    let w := shiftWordEquiv s (edge c,u)
    (dirs w = longitudinalTravelAxes.val ∧ usesClosingEdges w) ↔ lastArcCrossing A m u := by
  intro w
  have tile3 : tiles w 3 = shiftTile (s 3) u.2.2.1 := by
    change tiles (shiftWordEquiv s (edge c,u)) 3 = _
    rw [shiftWordEquiv_tiles]
    rfl
  have cut_iff (y : Fin L) : y + s 3 = closingCoordinate ↔ (y-A.start).val = m := by
    have eq₀ : y + s 3 = closingCoordinate ↔ y = A.start + (m : Fin L) := by
      rw [travelShift]
      constructor <;> intro h
      · have step := congrArg (· + (A.start + (m : Fin L))) h
        have eq : y + closingCoordinate = closingCoordinate + (A.start + (m : Fin L)) := by
          simpa only [add_assoc,sub_add_cancel] using step
        exact add_right_cancel (eq.trans (add_comm _ _))
      · rw [h,add_sub_cancel]
    rw [eq₀]
    constructor
    · rintro rfl
      rw [add_sub_cancel_left,Fin.val_natCast,Nat.mod_eq_of_lt small]
    · intro h
      have cast : (y-A.start) = ((m : ℕ) : Fin L) := Fin.ext (by rw [h,Fin.val_natCast,Nat.mod_eq_of_lt small])
      rw [← cast,add_sub_cancel]
  constructor
  · intro test
    have hasAxis : (3 : Axis) ∈ dirs w := test.1.symm ▸ (by decide : (3 : Axis) ∈ longitudinalTravelAxes.val)
    have active := (Finset.mem_filter.mp hasAxis).2
    rw [tile3] at active
    unfold lastArcCrossing
    cases h : u.2.2.1 with
    | vertex y =>
      have none : activeTile (shiftTile (s 3) (vertex y)) = true := by simpa only [h] using active
      exact Bool.noConfusion (show false = true from none)
    | edge y =>
      have tile : tiles w 3 = edge (y+s 3) := by rw [tile3,h,shiftTile]
      have close := edge_closes_of_usesClosingEdges test.2 tile
      exact (cut_iff y).mp (Fin.ext (by have hc := closingCoordinate_val_add_one (L := L); omega))
  · intro crosses
    obtain ⟨a,b,t,⟨⟩⟩ := u
    cases t with
    | vertex y => exact False.elim crosses
    | edge y =>
      have atCut : y+s 3 = closingCoordinate := (cut_iff y).mpr crosses
      cases a <;> cases b <;> simp only [degree] at deg <;> try omega
      constructor
      · ext i
        change i ∈ dirs (shiftWordEquiv s _) ↔ i ∈ ({0,3} : Finset Axis)
        simp only [dirs,Finset.mem_filter,Finset.mem_univ,true_and]
        fin_cases i
        · change true = true ↔ (0 : Axis) ∈ ({0,3} : Finset Axis)
          decide
        · change false = true ↔ (1 : Axis) ∈ ({0,3} : Finset Axis)
          decide
        · change false = true ↔ (2 : Axis) ∈ ({0,3} : Finset Axis)
          decide
        · change true = true ↔ (3 : Axis) ∈ ({0,3} : Finset Axis)
          decide
      · change (c+s 0).val+1 = L ∧ ((y+s 3).val+1 = L ∧ True)
        rw [longShift,atCut,closingCoordinate_val_add_one]
        exact ⟨rfl,rfl,trivial⟩

theorem prism_doubleCut_eq_travel_crossers (s : Vertex L) (B : Fin 3 → Arc L)
    (m : ℕ) (small : m < L)
    (travelShift : s 3 = closingCoordinate - ((B 2).start + (m : Fin L)))
    (c : Fin L) (longShift : c + s 0 = closingCoordinate)
    (P : Chain (Grid.Word L 3)) (localP : P ∈ localChains B 1) :
    (doubleCutFaces longitudinalTravelAxes (recode (shiftWordEquiv s) (cons (edge c) P))).card =
      (lastArcCrossers (B 2) m P).card := by
  let e : Grid.Word L 3 ↪ Grid.Word L 4 :=
    ⟨fun u => shiftWordEquiv s (edge c,u),fun u v h => congrArg Prod.snd ((shiftWordEquiv s).injective h)⟩
  have support_eq : (recode (shiftWordEquiv s) (cons (edge c) P)).support = P.support.map e := by
    ext w
    constructor
    · intro hw
      obtain ⟨⟨t,u⟩,inChain,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
      obtain ⟨rfl,hu⟩ := (cons_support_parts (n := 3) (edge c) P (t,u)).mp inChain
      exact Finset.mem_map.mpr ⟨u,hu,rfl⟩
    · intro hw
      obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hw
      apply Finsupp.mem_support_iff.mpr
      change ((cons (edge c) P).mapDomain (shiftWordEquiv s)) (shiftWordEquiv s (edge c,u)) ≠ 0
      rw [Finsupp.mapDomain_apply_of_injective (shiftWordEquiv s).injective]
      exact Finsupp.mem_support_iff.mp ((cons_support_parts (n := 3) (edge c) P (edge c,u)).mpr ⟨rfl,hu⟩)
  have faces : doubleCutFaces longitudinalTravelAxes (recode (shiftWordEquiv s) (cons (edge c) P)) =
      (lastArcCrossers (B 2) m P).map e := by
    ext w
    simp only [doubleCutFaces,Finset.mem_filter,support_eq,Finset.mem_map,lastArcCrossers]
    constructor
    · rintro ⟨⟨u,hu,rfl⟩,test⟩
      exact ⟨u,⟨hu,(shiftedPrism_mem_longitudinalTravelCut s (B 2) m small travelShift c longShift u
        (localP hu).2).mp test⟩,rfl⟩
    · rintro ⟨u,⟨hu,cross⟩,rfl⟩
      exact ⟨⟨u,hu,rfl⟩,(shiftedPrism_mem_longitudinalTravelCut s (B 2) m small travelShift c longShift u
        (localP hu).2).mpr cross⟩
  rw [faces,Finset.card_map]

theorem prism_doubleCut_eq_side_charge (s : Vertex L) (B : Fin 3 → Arc L) (m : ℕ)
    (small : m < L) (travelShift : s 3 = closingCoordinate - ((B 2).start + (m : Fin L)))
    (c : Fin L) (longShift : c+s 0 = closingCoordinate)
    (P : Chain (Grid.Word L 3)) (localP : P ∈ localChains B 1) :
    ((doubleCutFaces longitudinalTravelAxes (recode (shiftWordEquiv s) (cons (edge c) P))).card : ZMod 2) =
      lastArcSideCharge (B 2) m (d 3 P) := by
  rw [prism_doubleCut_eq_travel_crossers s B m small travelShift c longShift P localP,
    lastArcCrossers_parity B m P localP]

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayPrismTravelCut

-- P1 SOURCE PaperA.RelaySourceResolvent block
/-
module

public import PaperA.RelayNativeThomsonPaths
public import PaperA.RelayPaperStrictCold
public import PaperA.RelayChamberGaugeDetect
public import PaperA.RelayChamberPauliFourierReadout
public import PaperA.NativeOrderedPaper

section RelayNativeThomsonApplication

/-! Apply the signed Thomson inequality to the good conditioned samples
and the actual filling field. The finite density caps enter at their native
global slots, without an extra path-law hypothesis. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus
open PaperA.FiniteBadEvents PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.LogicalFiber
open PaperA.Relay.Tube

variable {L : ℕ} [NeZero L]

abbrev GoodLanePathSample (lane : Lane L) (τ : ℕ) :=
  {p : LanePathSample lane // lane.densityDomain τ p.1 ∧ physical (edgeBits p.2)}

private theorem lane_path_good_sum {lane : Lane L} {τ : ℕ} (f : LanePathSample lane → ℝ)
    (zero : ∀ p : LanePathSample lane, ¬(lane.densityDomain τ p.1 ∧ physical (edgeBits p.2)) → f p = 0) :
    (∑ p : GoodLanePathSample lane τ, f p.val) = ∑ p : LanePathSample lane, f p := by
  let valid (p : LanePathSample lane) := lane.densityDomain τ p.1 ∧ physical (edgeBits p.2)
  rw [← Finset.sum_subtype (p := valid) (Finset.univ.filter valid) (by simp) f,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  split
  · rfl
  · exact (zero p ‹_›).symm

set_option maxHeartbeats 1500000 in
theorem native_good_relay_signed_thomson (lane : Lane L) (hL : 5 ≤ L) {τ B : ℕ}
    (cut : 4*τ+2 < L) (gap : τ+2 < 3*lane.b) (fits : LaneSweepFits lane τ B)
    (travel : 2*laneCutRadius lane τ+1 < firstTravelGap lane)
    (park : parkOffset lane + laneCutRadius lane τ < L/2)
    (kind : PauliKind) (χ : logicalKernel hL →ₗ[ZMod 2] ZMod 2)
    (R : SingleFaceKMSRates (L := L)) (detect : χ (laneLogicalMembrane lane τ hL kind) = 1)
    (w D C : ℝ) {rmin ζ : ℝ} (hmin : 0 < rmin) (hζ : 0 < ζ)
    (floor : ∀ s a, rmin ≤ R.rate a (bohrDrop hL (fun _ => w) (fun _ => w) a s))
    (goodMass : 0 < eventMass (tupleLaw (Real.exp (-w))) (lane.densityDomain τ))
    (hD : ∀ k ≤ (lane.M+2)*L^2, ∀ s,
      nativeGlobalSlotMass lane hL fits (Real.exp (-w)) kind k s ≤
        D * syndromeGibbsWeight (fun _ => w) (fun _ => w) s)
    (hC : ∀ j, (j = 0 ∨ j = lane.M+2) → ∀ s,
      nativeGlobalSlotMass lane hL fits (Real.exp (-w)) kind (j*L^2) s ≤
        C * syndromeGibbsWeight (fun _ => w) (fun _ => w) s) :
    let N : ℕ := (lane.M+2)*L^2
    let M := nativeKMSSignedSystem hL (fun _ => w) (fun _ => w) (integerLiftFillingSection hL) χ R
    4 ≤ (2 * ζ * (N : ℝ)^2 * D / rmin + 4*C) * (1-(M.resolventMean ζ hζ)) := by
  classical
  intro N M
  let x := Real.exp (-w)
  have hx : 0 ≤ x := (Real.exp_pos _).le
  let weight := nativeRelayPathWeight lane τ x
  let allPaths := nativeRelayPathFamily lane hL fits (fun _ => w) (fun _ => w) χ R kind
  let q (p : GoodLanePathSample lane τ) := weight p.val
  let paths (p : GoodLanePathSample lane τ) : NativePath M N := allPaths p.val
  have outside (p : LanePathSample lane) (hp : ¬(lane.densityDomain τ p.1 ∧ physical (edgeBits p.2))) :
      weight p = 0 := by simp [weight,nativeRelayPathWeight,hp]
  have mass : ∑ p, q p = 1 := (lane_path_good_sum weight outside).trans
    (nativeRelayPathWeight_sum_one lane hL fits hx goodMass)
  have law (k : ℕ) (s : Syndrome (L := L)) :
      timeMarginal q paths k s = nativeGlobalSlotMass lane hL fits x kind k s := by
    let f (p : LanePathSample lane) := @ite ℝ ((allPaths p).state k = s) (Classical.propDecidable _) (weight p) 0
    have z (p : LanePathSample lane) (h : ¬(lane.densityDomain τ p.1 ∧ physical (edgeBits p.2))) :
        f p = 0 := by simp [f,outside p h]
    exact (lane_path_good_sum f z).trans (nativeRelayPath_timeMarginal lane hL fits _ _ hx χ R kind k s)
  apply signed_thomson q (fun p => nativeRelayPathWeight_nonneg lane τ hx p.val) mass paths
    (fun p => nativeRelayPath_sign_of_good lane hL cut gap fits travel park _ _ χ R kind detect p.val p.property)
    hmin hζ floor
  · intro j hj s
    rw [law]
    exact hD j hj s
  · intro s
    rw [law]
    have bound := hC 0 (.inl rfl) s
    rw [zero_mul] at bound
    exact bound
  · intro s
    rw [law]
    exact hC (lane.M+2) (.inr rfl) s

end
end PaperA.Relay.Scan

end
end RelayNativeThomsonApplication

section RelayPaperExactDensity

/-! The exact K.8 density cap on the physical padded clock, with a
fixed-scale subexponential comparison. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical Topology
open Filter PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus
open PaperA.Ising.Xi PaperA.Ising.StaticWinding PaperA.Ising.FreeLatticeBox
open PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.Relay.Tube PaperA.Relay.Density PaperA.Relay.Current
open PaperA.FiniteBadEvents

/-- K.8 for the original temperature comparison. The same chosen scales
give the finite cap and its eventual exponential comparison for every slack. -/
theorem relay_actual_global_slot_density_and_mass_of_strict_cold {w α : ℝ}
    (hw : 0 < w) (cold : Real.artanh (Real.exp (-w)) < plusCriticalCoupling)
    (hα : 0 < α) (f : Directions) :
    let x := Real.exp (-w)
    let μ := nativeAxialMass (Real.exp_pos (-w)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le))
    ∃ (m : ℕ), 0 < m ∧ ∃ A > (0 : ℝ), ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∃ k > (0 : ℝ),
      40 < c*A ∧
      let upper (L : ℕ) := ((30 * (16 * 3^8)^2) / ((1 / 512 : ℝ)^2 * k^4)) * (L : ℝ)^72 *
        Real.exp (2*w*(nativeScanBudget L : ℝ)+(2*μ+4*α)*L)
      (∀ δ > (0 : ℝ), ∀ᶠ L : ℕ in atTop, upper L ≤ Real.exp ((2*μ+4*α+δ)*L)) ∧
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L],
        ∃ scale : ColdScale L m w C c A, ∀ a : Vertex L,
          let lane := laneOfSizes f a scale.sizes
          let r := logRadius A L
          let τ := r-1
          let C₀ := (1-scheduleLoss L lane.M r C c)⁻¹
          let W := windingWeight x (tube f.long (m+r) a) (Pi.single f.long 1)
          let D := slotDensityCap C₀ (Real.exp (2*w*(nativeScanBudget L : ℝ)))
            (1/512) W (windingPartnerMass L x)
          let π := (syndromeGibbsLaw (fun _ => w) (fun _ => w)).weight
          ∃ fits : LaneSweepFits lane τ (nativeScanBudget L),
            0 < eventMass (tupleLaw x) (lane.densityDomain τ) ∧
            C₀-1 ≤ 6*scheduleLossConstant C/(L : ℝ)^28 ∧ D ≤ upper L ∧
            (∀ kind j, (j = 0 ∨ j = lane.M+2) → ∀ s,
              nativeGlobalSlotMass lane scale.sizes.torus fits x kind (j*L^2) s ≤ C₀*π s) ∧
            (∀ kind t, t ≤ (lane.M+2)*L^2 → ∀ s,
              nativeGlobalSlotMass lane scale.sizes.torus fits x kind t s ≤ D*π s) ∧
            (∀ (i : Fin (lane.M+2)) n,
              let mask := fun X => faceWordMask ((stageFaceWord lane scale.sizes.torus i τ (fits.room i) X).take n)
              Function.Injective (lane.scanAt i mask)) := by
  intro x μ
  have sharpness := latticeSharpnessInput_of_strict_cold_coupling hw cold
  have free := freeLimitSubcriticalDecay_of_paper_sharpness hw sharpness
  obtain ⟨_,_,m,hm,A,hA,C,hC,c,hc,k,hk,fast,tower⟩ :=
    relay_tube_weight_at_homological_rate_of_strict_cold_coupling hw cold f.long hα
  let K := (30 * (16 * 3^8)^2) / ((1 / 512 : ℝ)^2 * k^4)
  have fixedK : 0 < K := by dsimp [K]; positivity
  have enough : ∀ᶠ L : ℕ in atTop, 6 * scheduleLossConstant C ≤ (L : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  refine ⟨m,hm,A,hA,C,hC,c,hc,k,hk,fast,?_,?_⟩
  · intro δ hδ
    exact eventually_density_poly_absorbed (R := 2*μ+4*α) fixedK hw hδ
      (by norm_num : (0 : ℝ) ≤ 120) nativeScanBudget_eventually
  · filter_upwards [tower,enough,eventually_lane_sweep_fits m hA] with L built large numeric
    intro inst
    obtain ⟨scale,H⟩ := built
    refine ⟨scale,fun a => ?_⟩
    let lane := laneOfSizes f a scale.sizes
    let r := logRadius A L
    let τ := r-1
    let W := windingWeight x (tube f.long (m+r) a) (Pi.single f.long 1)
    let C₀ := (1-scheduleLoss L lane.M r C c)⁻¹
    let D := slotDensityCap C₀ (Real.exp (2*w*(nativeScanBudget L : ℝ))) (1/512) W (windingPartnerMass L x)
    let fits : LaneSweepFits lane τ (nativeScanBudget L) := numeric f a scale.sizes
    have hL := scale.sizes.torus
    have cut := scale.sizes.room_box
    have gap := scale.sizes.separation_margin
    have hx : 0 ≤ x := (Real.exp_pos _).le
    have Wpos : 0 < W := (mul_pos hk (Real.exp_pos _)).trans_le (H a)
    have pairs := scale.density_pairs hw hC.le hc.le f a
    obtain ⟨norm,conditioning,positive,cap,near⟩ :=
      scale.density_conditioning hw hC.le hc.le fast.le f a Wpos large
    have hC₀ : 0 < C₀ := positive
    have pairConst : (0 : ℝ) < 1 / 512 := by norm_num
    have pn := (show 0 < (1/512 : ℝ)*W^2 by positivity).trans_le pairs.lowerNucleation
    have raw := lane.all_slot_density hL cut gap hw hC₀.le pairConst Wpos (nativeScanBudget L) pairs norm conditioning
    have endpoint (j : ℕ) (ends : j = 0 ∨ j = lane.M+2) (S : Finset (Bond L)) :
        lane.conditionedFirstMass x τ (lane.run j) S ≤ C₀ * sectorLaw L x S := by
      have hj : j ≤ lane.M+2 := by rcases ends with rfl | rfl <;> omega
      have row := lane.boundary_density hL cut gap hx j hj S norm conditioning pn
      simpa only [ends,ite_true] using row
    have native := native_global_slot_bounds_of_sector_slots lane hL cut gap fits w C₀ D endpoint raw.2
    have one : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
    have Vnonneg : 0 ≤ windingPrefactor L := by unfold windingPrefactor; positivity
    have polynomial := slot_density_cap_le_exp_poly (w := w*(nativeScanBudget L : ℝ)) one Vnonneg
      (windingPrefactor_le_poly one) hC₀.le cap pairConst hk
      (winding_partner_event_le_squared_static_bound hL hw free) (H a)
    rw [show 2*(w*(nativeScanBudget L : ℝ)) = 2*w*(nativeScanBudget L : ℝ) by ring] at polynomial
    exact ⟨fits,norm,near,polynomial,native.1,native.2,fun i n => lane.scanAt_injective i _⟩

/-- K.8 with its original density-only statement. -/
theorem relay_actual_global_slot_density_with_raw_cap_of_strict_cold {w α : ℝ}
    (hw : 0 < w) (cold : Real.artanh (Real.exp (-w)) < plusCriticalCoupling)
    (hα : 0 < α) (f : Directions) :
    let x := Real.exp (-w)
    let μ := nativeAxialMass (Real.exp_pos (-w)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le))
    ∃ (m : ℕ), 0 < m ∧ ∃ A > (0 : ℝ), ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∃ k > (0 : ℝ),
      40 < c*A ∧
      let upper (L : ℕ) := ((30 * (16 * 3^8)^2) / ((1 / 512 : ℝ)^2 * k^4)) * (L : ℝ)^72 *
        Real.exp (2*w*(nativeScanBudget L : ℝ)+(2*μ+4*α)*L)
      (∀ δ > (0 : ℝ), ∀ᶠ L : ℕ in atTop, upper L ≤ Real.exp ((2*μ+4*α+δ)*L)) ∧
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L],
        ∃ scale : ColdScale L m w C c A, ∀ a : Vertex L,
          let lane := laneOfSizes f a scale.sizes
          let r := logRadius A L
          let τ := r-1
          let C₀ := (1-scheduleLoss L lane.M r C c)⁻¹
          let W := windingWeight x (tube f.long (m+r) a) (Pi.single f.long 1)
          let D := slotDensityCap C₀ (Real.exp (2*w*(nativeScanBudget L : ℝ)))
            (1/512) W (windingPartnerMass L x)
          let π := (syndromeGibbsLaw (fun _ => w) (fun _ => w)).weight
          ∃ fits : LaneSweepFits lane τ (nativeScanBudget L),
            C₀-1 ≤ 6*scheduleLossConstant C/(L : ℝ)^28 ∧ D ≤ upper L ∧
            (∀ kind j, (j = 0 ∨ j = lane.M+2) → ∀ s,
              nativeGlobalSlotMass lane scale.sizes.torus fits x kind (j*L^2) s ≤ C₀*π s) ∧
            (∀ kind t, t ≤ (lane.M+2)*L^2 → ∀ s,
              nativeGlobalSlotMass lane scale.sizes.torus fits x kind t s ≤ D*π s) ∧
            (∀ (i : Fin (lane.M+2)) n,
              let mask := fun X => faceWordMask ((stageFaceWord lane scale.sizes.torus i τ (fits.room i) X).take n)
              Function.Injective (lane.scanAt i mask)) := by
  obtain ⟨m, hm, A, hA, C, hC, c, hc, k, hk, fast, asymptotic, density⟩ :=
    relay_actual_global_slot_density_and_mass_of_strict_cold hw cold hα f
  refine ⟨m, hm, A, hA, C, hC, c, hc, k, hk, fast, asymptotic, ?_⟩
  filter_upwards [density] with L available
  intro inst
  obtain ⟨scale, bounds⟩ := available
  refine ⟨scale, fun a => ?_⟩
  obtain ⟨fits, _, caps⟩ := bounds a
  exact ⟨fits, caps⟩

end
end PaperA.Relay.Scan

end
end RelayPaperExactDensity

section RelaySourceResolvent

/-! The cold relay source bound, using the original signed KMS operator,
scan, and slot law. The eventual estimate is uniform over the nonzero
logical characters and over bath tables satisfying the physical floor. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical Topology
open Filter PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus
open PaperA.Ising.Xi PaperA.Ising.FreeLatticeBox PaperA.Ising.StaticWinding
open PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.LogicalFiber
open PaperA.Relay.Tube PaperA.Relay.Density PaperA.LogicalSignDecomposition
open PaperA.LowTemperature

private theorem resolventMean_bounds {S A : Type*} [Fintype S] [Fintype A]
    (M : SignedSystem S A) {ζ : ℝ} (hζ : 0 < ζ) :
    0 ≤ M.resolventMean ζ hζ ∧ M.resolventMean ζ hζ ≤ 1 := by
  let u := M.resolventVector ζ hζ
  have normLe : M.normSq u ≤ M.resolventMean ζ hζ := by
    rw [← sub_nonneg]
    exact nonneg_of_mul_nonneg_right
      ((M.resolvent_energy ζ hζ) ▸ M.energy_nonneg u) hζ
  have complement := M.normSq_nonneg (fun s => 1 - u s)
  rw [M.complement_normSq] at complement
  exact ⟨(M.normSq_nonneg u).trans normLe, by
    change 0 ≤ 1 - 2 * M.resolventMean ζ hζ + M.normSq u at complement
    linarith⟩

private theorem laneLogicalMembrane_eq_ring {L : ℕ} [NeZero L] (lane : Lane L) (τ : ℕ)
    (hL : 5 ≤ L) (kind : PauliKind) :
    laneLogicalMembrane lane τ hL kind =
      chamberRingLogicalSheet hL kind (stageCylinderFrame lane.f) (lanePhaseTranslation lane τ) := by
  apply Subtype.ext
  cases kind <;> rfl

private theorem stageCylinderFrame_surjective : Function.Surjective stageCylinderFrame := by
  intro frame
  let rot := (Equiv.swap (1 : Axis) 2).trans (Equiv.swap (1 : Axis) 3)
  refine ⟨⟨rot.symm.trans frame⟩, ?_⟩
  change rot.trans (rot.symm.trans frame) = frame
  simp [← Equiv.trans_assoc]

private theorem stationCount_le_period {L : ℕ} (hL : 1 ≤ L) : stationCount L ≤ L := by
  unfold stationCount
  have one : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have nonneg : 0 ≤ (L : ℝ) := zero_le_one.trans one
  have square : (L : ℝ) ≤ (L : ℝ)^2 := by
    rw [pow_two]
    exact le_mul_of_one_le_right nonneg one
  exact Nat.ceil_le.mpr (Real.sqrt_le_iff.mpr ⟨nonneg, square⟩)

private theorem eventually_relay_excess_small {μ C δ γ g ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop,
      2 * (γ * Real.exp (-(2*μ+δ)*(L : ℝ))) * (3*(L : ℝ)^3)^2 *
        Real.exp ((2*μ+δ/2)*(L : ℝ)) / g + 4*(6*scheduleLossConstant C/(L : ℝ)^28) ≤ 4*ε := by
  have castLimit : Tendsto (fun L : ℕ => (L : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have decay : Tendsto (fun L : ℕ => (L : ℝ)^6 * Real.exp (-(δ/2)*(L : ℝ))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (6 : ℝ) (δ/2)
      (by positivity)).comp castLimit
    change Tendsto (fun L : ℕ => (L : ℝ)^((6 : ℕ) : ℝ) * Real.exp (-(δ/2)*(L : ℝ))) atTop (𝓝 0) at h
    simpa only [Real.rpow_natCast] using h
  have powerLimit : Tendsto (fun L : ℕ => (L : ℝ)^28) atTop atTop :=
    (tendsto_pow_atTop (by decide : (28 : ℕ) ≠ 0)).comp castLimit
  have endpoint : Tendsto (fun L : ℕ => (4*(6*scheduleLossConstant C))*((L : ℝ)^28)⁻¹)
      atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using (tendsto_inv_atTop_zero.comp powerLimit).const_mul
      (4*(6*scheduleLossConstant C))
  have energy : Tendsto (fun L : ℕ => (18*γ/g)*((L : ℝ)^6 * Real.exp (-(δ/2)*(L : ℝ))))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using decay.const_mul (18*γ/g)
  have small := (tendsto_order.mp (by simpa only [add_zero] using energy.add endpoint :
      Tendsto (fun L : ℕ => (18*γ/g)*((L : ℝ)^6 * Real.exp (-(δ/2)*(L : ℝ))) +
        (4*(6*scheduleLossConstant C))*((L : ℝ)^28)⁻¹) atTop (𝓝 0))).2 (4*ε) (by positivity)
  filter_upwards [small] with L h
  refine (le_of_eq ?_).trans h.le
  have expCancel :
      Real.exp (-(2*μ+δ)*(L : ℝ)) * Real.exp ((2*μ+δ/2)*(L : ℝ)) =
        Real.exp (-(δ/2)*(L : ℝ)) := by
    rw [← Real.exp_add, show -(2*μ+δ)*(L : ℝ)+(2*μ+δ/2)*(L : ℝ) = -(δ/2)*(L : ℝ) by ring]
  rw [← expCancel]
  ring

private theorem native_relay_resolvent_eventually_le_at_direction {w δ γ g ε : ℝ}
    (hw : 0 < w) (cold : Real.artanh (Real.exp (-w)) < plusCriticalCoupling)
    (hδ : 0 < δ) (hγ : 0 < γ) (hg : 0 < g) (hε : 0 < ε) (f : Directions) :
    let μ := nativeAxialMass (Real.exp_pos (-w)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le))
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ (hL : 5 ≤ L)
      (R : SingleFaceKMSRates (L := L)) (kind : PauliKind) (χ : logicalKernel hL →ₗ[Bit] Bit),
      (∀ s a, g ≤ R.rate a (bohrDrop hL (fun _ => w) (fun _ => w) a s)) →
      (∀ s : Vertex L, χ (chamberRingLogicalSheet hL kind (stageCylinderFrame f) s) = 1) →
      let ζ := γ * Real.exp (-(2*μ+δ)*(L : ℝ))
      let M := nativeKMSSignedSystem hL (fun _ => w) (fun _ => w) (integerLiftFillingSection hL) χ R
      M.resolventMean ζ (mul_pos hγ (Real.exp_pos _)) ≤ ε := by
  intro μ
  let α := δ/16
  have hα : 0 < α := by dsimp [α]; positivity
  have slack : 0 < δ/4 := by positivity
  obtain ⟨m, _, A, hA, C, _, c, _, k, _, _, asymptotic, density⟩ :=
    relay_actual_global_slot_density_and_mass_of_strict_cold hw cold hα f
  filter_upwards [density, asymptotic (δ/4) slack, eventually_lane_phase_cut_room m hA,
    eventually_relay_excess_small (μ := μ) (C := C) (γ := γ) (g := g) hδ hε] with L available large room small
  intro inst hL R kind χ floor detects ζ M
  obtain ⟨scale, bounds⟩ := available
  let a : Vertex L := 0
  let lane := laneOfSizes f a scale.sizes
  let r := logRadius A L
  let τ := r-1
  let C₀ := (1-scheduleLoss L lane.M r C c)⁻¹
  let W := windingWeight (Real.exp (-w)) (tube f.long (m+r) a) (Pi.single f.long 1)
  let D := slotDensityCap C₀ (Real.exp (2*w*(nativeScanBudget L : ℝ))) (1/512) W
    (windingPartnerMass L (Real.exp (-w)))
  let N := (lane.M+2)*L^2
  obtain ⟨fits, goodMass, near, cap, endpoint, slots, _⟩ := bounds a
  obtain ⟨travel, park⟩ := room f a scale.sizes
  have detectsLane : χ (laneLogicalMembrane lane τ hL kind) = 1 := by
    rw [laneLogicalMembrane_eq_ring]
    exact detects _
  have hζ : 0 < ζ := mul_pos hγ (Real.exp_pos _)
  have thomson : 4 ≤ (2*ζ*(N : ℝ)^2*D/g+4*C₀) * (1-M.resolventMean ζ hζ) :=
    native_good_relay_signed_thomson lane hL scale.sizes.room_box scale.sizes.separation_margin fits
      travel park kind χ R detectsLane w D C₀ hg hζ (fun s a => floor s a) goodMass
      (slots kind) (endpoint kind)
  have capExp : D ≤ Real.exp ((2*μ+δ/2)*(L : ℝ)) := by
    have bound := cap.trans large
    change D ≤ Real.exp ((2*μ+4*α+δ/4)*(L : ℝ)) at bound
    rw [show 2*μ+4*α+δ/4 = 2*μ+δ/2 by dsimp [α]; ring] at bound
    exact bound
  have hClock : N ≤ 3*L^3 := by
    have le := stationCount_le_period (show 1 ≤ L by omega)
    change (stationCount L+2)*L^2 ≤ 3*L^3
    calc
      _ ≤ (3*L)*L^2 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have clockReal : (N : ℝ) ≤ 3*(L : ℝ)^3 := by exact_mod_cast hClock
  have energy : 2*ζ*(N : ℝ)^2*D/g ≤
      2*ζ*(3*(L : ℝ)^3)^2*Real.exp ((2*μ+δ/2)*(L : ℝ))/g := by
    apply div_le_div_of_nonneg_right _ hg.le
    calc
      _ ≤ 2*ζ*(N : ℝ)^2*Real.exp ((2*μ+δ/2)*(L : ℝ)) :=
        mul_le_mul_of_nonneg_left capExp (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) clockReal 2) (by positivity))
        (Real.exp_nonneg _)
  change C₀-1 ≤ 6*scheduleLossConstant C/(L : ℝ)^28 at near
  have coeff : 2*ζ*(N : ℝ)^2*D/g+4*C₀ ≤ 4+4*ε := by
    change 2*ζ*(3*(L : ℝ)^3)^2*Real.exp ((2*μ+δ/2)*(L : ℝ))/g +
      4*(6*scheduleLossConstant C/(L : ℝ)^28) ≤ 4*ε at small
    linarith only [energy, near, small]
  have Mbound := resolventMean_bounds M hζ
  have lower := thomson.trans (mul_le_mul_of_nonneg_right coeff (sub_nonneg.mpr Mbound.2))
  nlinarith only [lower, mul_nonneg hε.le Mbound.1]

/-- Uniform source-resolvent estimate at the inverse time
`γ exp (-(2 μ + δ) L)`, for the actual integer-lift filling section. -/
theorem native_relay_source_resolvent_tends_zero {w δ γ g : ℝ}
    (cold : plusCriticalPenalty < w) (hδ : 0 < δ) (hγ : 0 < γ) (hg : 0 < g) :
    let hw := (paper_ordered_coupling cold).1
    let μ := nativeAxialMass (Real.exp_pos (-w)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le))
    ∀ ε > (0 : ℝ), ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ (hL : 5 ≤ L)
      (R : SingleFaceKMSRates (L := L)) (χ : logicalKernel hL →ₗ[Bit] Bit), χ ≠ 0 →
      (∀ s a, g ≤ R.rate a (bohrDrop hL (fun _ => w) (fun _ => w) a s)) →
      let ζ := γ * Real.exp (-(2*μ+δ)*(L : ℝ))
      let M := nativeKMSSignedSystem hL (fun _ => w) (fun _ => w) (integerLiftFillingSection hL) χ R
      0 ≤ M.resolventMean ζ (mul_pos hγ (Real.exp_pos _)) ∧
        M.resolventMean ζ (mul_pos hγ (Real.exp_pos _)) ≤ ε := by
  intro hw μ ε hε
  let : Finite Directions := Finite.of_injective Directions.axes (by
    intro f q eq
    cases f
    cases q
    cases eq
    rfl)
  have allDirections := Filter.eventually_all.mpr (fun f =>
    native_relay_resolvent_eventually_le_at_direction hw (paper_ordered_coupling cold).2
      hδ hγ hg hε f)
  filter_upwards [allDirections] with L all
  intro inst hL R χ nonzero floor ζ M
  obtain ⟨kind, frame, detect⟩ := exists_chamberRing_detected hL χ nonzero
  obtain ⟨f, frameEq⟩ := stageCylinderFrame_surjective frame
  refine ⟨(resolventMean_bounds M (mul_pos hγ (Real.exp_pos _))).1, ?_⟩
  exact all f hL R kind χ floor (by simpa only [frameEq] using detect)

/-- Equation (source-bound) averages the actual signed systems over
the 4095 nonzero characters of the twelve-dimensional logical space. -/
def nativeRelaySourceResolventAverage {L : ℕ} [NeZero L] (hL : 5 ≤ L)
    (w ζ : ℝ) (hζ : 0 < ζ) (R : SingleFaceKMSRates (L := L)) : ℝ :=
  let : Fintype (logicalKernel hL →ₗ[Bit] Bit) :=
    Fintype.ofEquiv _ ((logicalMembraneBasis hL).constr Bit).toEquiv
  (1/4095 : ℝ) * ∑ χ : {χ : logicalKernel hL →ₗ[Bit] Bit // χ ≠ 0},
    (nativeKMSSignedSystem hL (fun _ => w) (fun _ => w) (integerLiftFillingSection hL) χ.val R).resolventMean ζ hζ

/-- The source-resolvent limit of Appendix K at the original rate floor.
The value at tiny periods is irrelevant to the limit over integer sizes. -/
theorem native_relay_source_resolvent_average_tendsto_zero (F : NativeLowTemperatureFamily)
    {w δ γ g : ℝ} (cold : plusCriticalPenalty < w) (hδ : 0 < δ) (hγ : 0 < γ) (hg : 0 < g)
    (floor : ∀ L [NeZero L] (hL : 5 ≤ L), NativeHomogeneousBathFloor hL (F w L hL) w g) :
    let hw := (paper_ordered_coupling cold).1
    let μ := nativeAxialMass (Real.exp_pos (-w)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le))
    let ζ (L : ℕ) := γ * Real.exp (-(2*μ+δ)*(L : ℝ))
    Tendsto (fun L : ℕ => if hL : 5 ≤ L then
      let : NeZero L := ⟨by omega⟩
      nativeRelaySourceResolventAverage hL w (ζ L) (mul_pos hγ (Real.exp_pos _)) (F w L hL).rates
    else 0) atTop (𝓝 0) := by
  intro hw μ ζ
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have half : 0 < ε/2 := by positivity
  filter_upwards [native_relay_source_resolvent_tends_zero cold hδ hγ hg (ε/2) half,
    eventually_ge_atTop (5 : ℕ)] with L small hL
  let : NeZero L := ⟨by omega⟩
  let : Fintype (logicalKernel hL →ₗ[Bit] Bit) :=
    Fintype.ofEquiv _ ((logicalMembraneBasis hL).constr Bit).toEquiv
  let Ξ := {χ : logicalKernel hL →ₗ[Bit] Bit // χ ≠ 0}
  let R := (F w L hL).rates
  have hζ : 0 < ζ L := mul_pos hγ (Real.exp_pos _)
  let value (χ : Ξ) :=
    (nativeKMSSignedSystem hL (fun _ => w) (fun _ => w) (integerLiftFillingSection hL) χ.val R).resolventMean (ζ L) hζ
  have pointwise (χ : Ξ) : 0 ≤ value χ ∧ value χ ≤ ε/2 :=
    small hL R χ.val χ.property (fun s a => floor L hL a s)
  have card : Fintype.card Ξ = 4095 := by
    rw [← Nat.card_eq_fintype_card]
    exact nativeNontrivialLogicalCharacter_card hL
  rw [dite_eq_left hL, Real.dist_0_eq_abs]
  change |(1/4095 : ℝ) * ∑ χ : Ξ, value χ| < ε
  rw [abs_of_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun χ _ => (pointwise χ).1))]
  calc
    _ ≤ (1/4095 : ℝ) * ∑ _χ : Ξ, ε/2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun χ _ => (pointwise χ).2) (by norm_num)
    _ = ε/2 := by simp only [Finset.sum_const, Finset.card_univ, card, nsmul_eq_mul]; ring
    _ < ε := by linarith

end
end PaperA.Relay.Scan

end
end RelaySourceResolvent
-/
-- P1 END PaperA.RelaySourceResolvent

-- P1 SOURCE PaperA.RelaySpectatorScan block
/-
module

public import PaperA.RelayPrefixTransport
public import PaperA.RelayDensityGibbs

/-! The boundary prefix of a relay scan cannot disturb a spectator
component when its transverse support lies in the prescribed band. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical Fin.NatCast
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus
open PaperA.FiniteBadEvents PaperA.Relay.Marked PaperA.Relay.Exchange PaperA.Relay.Density

variable {L : ℕ} [NeZero L]

def Lane.scanBand (lane : Lane L) : Set (Vertex L) :=
  {v | coordDistance (lane.a lane.f.spectator) (v lane.f.spectator) ≤ lane.rho + lane.b}

theorem Lane.scanBand_disjoint_spectator (lane : Lane L) (hb : 0 < lane.b) (t : Fin L) :
    Disjoint lane.scanBand (lane.spectator t) := by
  apply Set.disjoint_left.mpr
  intro v band inTube
  have centre : (spectatorAxis lane.f lane.a t) lane.f.spectator =
      lane.a lane.f.spectator + ((L / 2 : ℕ) : Fin L) := by
    simp only [spectatorAxis,shift_off lane.f.spectator_ne_travel,shift_at]
  have near : coordDistance ((spectatorAxis lane.f lane.a t) lane.f.spectator)
      (v lane.f.spectator) ≤ lane.rho := inTube _ lane.f.spectator_ne_long
  have far : coordDistance (lane.a lane.f.spectator)
      ((spectatorAxis lane.f lane.a t) lane.f.spectator) = L / 2 := by
    rw [centre,coordDistance_forward _ (by omega : 2 * (L / 2) ≤ L)]
  have dist := coordDistance_triangle (lane.a lane.f.spectator) (v lane.f.spectator)
    ((spectatorAxis lane.f lane.a t) lane.f.spectator)
  rw [far,coordDistance_symm (v lane.f.spectator)] at dist
  have hband : coordDistance (lane.a lane.f.spectator) (v lane.f.spectator) ≤ lane.rho + lane.b := band
  have large := lane.spectator_room
  omega

theorem whole_after_scan_of_disjoint_band {V E : Type*} {G : Graph V E} {C S D : Finset E}
    {band stationary : Set V} (whole : Whole G S C)
    (disj : Disjoint band stationary)
    (mark : ∀ e ∈ C, Inside G stationary e)
    (support : ∀ e ∈ D, Inside G band e) :
    Whole G (scanDifference S D) C := by
  apply whole.congr_occupancy
  intro e he
  have outside : e ∉ D := by
    intro hd
    have b := support e hd
    rcases he with he | ⟨f,hf,v,hmark,hscan⟩
    · exact Set.disjoint_left.mp disj b.1 (mark e he).1
    · have hstation : v ∈ stationary := by
        rcases hmark with h | h
        · exact Set.mem_singleton_iff.mp h ▸ (mark f hf).1
        · exact Set.mem_singleton_iff.mp h ▸ (mark f hf).2
      have hband : v ∈ band := by
        rcases hscan with h | h
        · exact Set.mem_singleton_iff.mp h ▸ b.1
        · exact Set.mem_singleton_iff.mp h ▸ b.2
      exact Set.disjoint_left.mp disj hband hstation
  exact (toggle_mem_fixed (P := (S,S)) (mask := fun _ => D) outside).1

def spectator_stays_whole (lane : Lane L) (hb : 0 < lane.b) (t : Fin L)
    {S D : Finset (Bond L)}
    (mark : TubeComponent S (lane.spectator t) lane.class)
    (support : ∀ e ∈ D, Inside (graph L) lane.scanBand e) :
    TubeComponent (scanDifference S D) (lane.spectator t) lane.class where
  edges := mark.edges
  whole := whole_after_scan_of_disjoint_band mark.whole (lane.scanBand_disjoint_spectator hb t)
    mark.contained support
  contained := mark.contained
  winding := mark.winding

def hasNonzeroWindingComponent (X : Finset (Bond L)) : Prop :=
  ∃ M, Whole (graph L) X M ∧ h (edgeBits M) ≠ 0

theorem Lane.class_ne_zero (lane : Lane L) : lane.class ≠ 0 := by
  intro eq
  have zero := congrFun eq lane.f.long
  simp [Lane.class] at zero

theorem relay_scan_image_has_winding (lane : Lane L) (hb : 0 < lane.b) (t : Fin L)
    {S D : Finset (Bond L)} (mark : TubeComponent S (lane.spectator t) lane.class)
    (support : ∀ e ∈ D, Inside (graph L) lane.scanBand e) :
    hasNonzeroWindingComponent (scanDifference S D) :=
  ⟨mark.edges,(spectator_stays_whole lane hb t mark support).whole,
    fun h => lane.class_ne_zero (mark.winding.symm.trans h)⟩

/-- This is the `N_L` entry for the active relay partner in the density
table, for every image constrained by a band-supported prefix. -/
theorem relay_scan_active_partner_mass_le (lane : Lane L) (hb : 0 < lane.b) {x : ℝ} (hx : 0 ≤ x)
    (Image : Finset (Bond L) → Prop)
    (witness : ∀ Q, Image Q → ∃ t S D, ∃ _mark : TubeComponent S (lane.spectator t) lane.class,
      (∀ e ∈ D, Inside (graph L) lane.scanBand e) ∧ Q = scanDifference S D) :
    eventMass (sectorLaw L x) Image ≤ eventMass (sectorLaw L x) hasNonzeroWindingComponent := by
  apply eventMass_mono (sectorLaw_nonneg L hx)
  intro Q hQ
  obtain ⟨t,S,D,mark,support,rfl⟩ := witness Q hQ
  exact relay_scan_image_has_winding lane hb t mark support

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelaySpectatorScan
