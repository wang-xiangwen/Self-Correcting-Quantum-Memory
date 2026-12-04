module

public import PaperA.IsingXiNativeMemory
public import PaperA.NativeXiPaperCertificate

/-!
# M.3 · Correlation-length-controlled cold lower certificate

Paper label: cor:xi-cold-certificate.

Checked Lean declarations:
- `PaperA.Ising.Xi.native_xi_prescribed_lifetime`
- `PaperA.Ising.Xi.native_xi_paper_cold_lower_certificate`
- `PaperA.Ising.Xi.native_xi_paper_certificate_errors`

The following Lean source blocks belong to this result. The build restores each
block to its original module so that shared imports and private declarations
retain their original scope.
-/

-- P1 SOURCE PaperA.GibbsRegionalChannelKraus block
/-
module

public import PaperA.GibbsRegionalKrausContraction
public import Mathlib.Analysis.InnerProductSpace.Positive

/-! A finite CPTP map gives a complete Kraus family through its positive
Choi matrix, hence the norm bound applies on arbitrary test matrices. -/

@[expose] public section
namespace PaperA.GibbsRegional
noncomputable section

open scoped BigOperators Classical ComplexOrder Matrix
open Matrix PaperA.TraceNorm PaperA.DiamondNorm PaperA.PauliBlockChannel
open PaperA.QuantumChannels

variable {I J R : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

private def choiVector (e : I ≃ Fin (Fintype.card I)) : I × Fin (Fintype.card I) → ℂ :=
  fun i => if e i.1 = i.2 then 1 else 0

private theorem choiInput_block (e : I ≃ Fin (Fintype.card I)) (i j : I) :
    referenceBlock (dyad (choiVector e) (choiVector e)) (e i) (e j) = Matrix.single i j 1 := by
  ext a b
  simp only [referenceBlock,Matrix.of_apply,dyad,Matrix.vecMulVec_apply,Pi.star_apply,
    choiVector,Equiv.apply_eq_iff_eq,Matrix.single_apply]
  by_cases ha : i = a <;> by_cases hb : j = b <;> simp [ha,hb,eq_comm]

private theorem sandwich_matrixUnit_entry (K : Matrix J I ℂ) (i j : I) (a b : J) :
    sandwich K (Matrix.single i j 1) a b = K a i * star (K b j) := by
  change ((K * Matrix.single i j (1 : ℂ)) * Kᴴ) a b = _
  rw [Matrix.mul_apply,Finset.sum_eq_single j]
  · simp [Matrix.mul_single_apply_same,Matrix.conjTranspose_apply]
  · intro l _ hl
    rw [Matrix.mul_single_apply_of_ne (1 : ℂ) i j a l hl K,zero_mul]
  · simp

private theorem matrix_units_determine (F G : Matrix I I ℂ →ₗ[ℂ] Matrix J J ℂ)
    (h : ∀ i j, F (Matrix.single i j 1) = G (Matrix.single i j 1)) : F = G := by
  apply LinearMap.ext
  intro X
  have split : X = ∑ p : I × I, X p.1 p.2 • Matrix.single p.1 p.2 1 := by
    simpa only [Fintype.sum_prod_type,Matrix.smul_single,smul_eq_mul,mul_one] using Matrix.matrix_eq_sum_single X
  rw [split,map_sum,map_sum]
  exact Finset.sum_congr rfl fun p _ => by rw [map_smul,map_smul,h]

theorem exists_complete_kraus_of_isChannel (F : Matrix I I ℂ →ₗ[ℂ] Matrix J J ℂ)
    (channel : IsChannel F) :
    ∃ (m : ℕ) (K : Fin m → Matrix J I ℂ),
      F = (∑ k, sandwich (K k)) ∧ (∑ k, (K k)ᴴ * K k) = 1 := by
  let e := Fintype.equivFin I
  let b := choiVector e
  let M := amplify (Fin (Fintype.card I)) F (dyad b b)
  have psd : M.PosSemidef := channel.2 _ _ (Matrix.posSemidef_vecMulVec_self_star b)
  obtain ⟨m,v,hM⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp psd
  let K (k : Fin m) : Matrix J I ℂ := Matrix.of fun a i => v k (a,e i)
  have action : F = ∑ k, sandwich (K k) := by
    apply matrix_units_determine
    intro i j
    ext a b
    have entry (k : Fin m) : Matrix.vecMulVec (v k) (star (v k)) (a,e i) (b,e j) =
        sandwich (K k) (Matrix.single i j 1) a b := by
      rw [sandwich_matrixUnit_entry]
      rfl
    have h := congrArg (fun X => X (a,e i) (b,e j)) hM
    change F (referenceBlock (dyad (choiVector e) (choiVector e)) (e i) (e j)) a b =
      (∑ k, Matrix.vecMulVec (v k) (star (v k))) (a,e i) (b,e j) at h
    rw [choiInput_block,Matrix.sum_apply] at h
    simpa only [entry,LinearMap.sum_apply,Matrix.sum_apply] using h
  refine ⟨m,K,action,?_⟩
  ext i j
  let E : Matrix I I ℂ := Matrix.single j i 1
  have tr (A : Matrix I I ℂ) : Matrix.trace (A * E) = A i j := by
    simp [E,Matrix.trace_mul_single]
  rw [← tr (∑ k, (K k)ᴴ * K k),← tr (1 : Matrix I I ℂ),Matrix.sum_mul,Matrix.trace_sum,Matrix.one_mul]
  have equal (k : Fin m) :
      Matrix.trace (((K k)ᴴ * K k) * E) = Matrix.trace (sandwich (K k) E) := by
    change Matrix.trace (((K k)ᴴ * K k) * E) = Matrix.trace (K k * E * (K k)ᴴ)
    rw [Matrix.trace_mul_comm (K k * E),Matrix.mul_assoc]
  simp_rw [equal]
  have htrace := congrArg Matrix.trace (LinearMap.congr_fun action E)
  rw [LinearMap.sum_apply, Matrix.trace_sum] at htrace
  exact htrace.symm.trans (channel.1 E)

theorem traceNorm_amplify_of_isChannel [Fintype R] [DecidableEq R]
    (F : Matrix I I ℂ →ₗ[ℂ] Matrix J J ℂ) (channel : IsChannel F)
    (Y : Matrix (I × R) (I × R) ℂ) :
    traceNorm (amplify R F Y) ≤ traceNorm Y := by
  obtain ⟨m,K,hF,complete⟩ := exists_complete_kraus_of_isChannel F channel
  rw [hF]
  exact traceNorm_amplified_kraus_le K complete Y

end
end PaperA.GibbsRegional
-/
-- P1 END PaperA.GibbsRegionalChannelKraus

-- P1 SOURCE PaperA.IsingStaticBondCoupling block
/-
module

public import PaperA.IsingStaticCoverLocalDeletion
public import PaperA.IsingBoltzmann

/-! The two-endpoint comparison used after conditioning on exterior
spins. A common upper marginal and its one-site means suffice to
control the difference of the two zero-field correlations. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.Ising

abbrev BondSpins := Bit × Bit

def spinPairExpectation (μ : BondSpins → ℝ) (f : BondSpins → ℝ) : ℝ :=
  ∑ p, f p * μ p

def pairSpinProduct (p : BondSpins) : ℝ := spinSign p.1 * spinSign p.2

structure UpperBondCoupling (μ ν : BondSpins → ℝ) (joint : BondSpins → BondSpins → ℝ) : Prop where
  nonneg : ∀ a b, 0 ≤ joint a b
  lowerMarginal : ∀ a, ∑ b, joint a b = μ a
  upperMarginal : ∀ b, ∑ a, joint a b = ν b
  ordered : ∀ a b, 0 < joint a b → spinSign a.1 ≤ spinSign b.1 ∧ spinSign a.2 ≤ spinSign b.2

private theorem pairSpinProduct_abs_sub_le {a b : BondSpins}
    (h₁ : spinSign a.1 ≤ spinSign b.1) (h₂ : spinSign a.2 ≤ spinSign b.2) :
    |pairSpinProduct b-pairSpinProduct a| ≤
      (spinSign b.1-spinSign a.1)+(spinSign b.2-spinSign a.2) := by
  have hs (c : Bit) : |spinSign c| = 1 := by unfold spinSign; split <;> norm_num
  unfold pairSpinProduct
  calc
    _ ≤ |spinSign b.1 * spinSign b.2 - spinSign a.1 * spinSign b.2| +
        |spinSign a.1 * spinSign b.2 - spinSign a.1 * spinSign a.2| :=
      abs_sub_le _ _ _
    _ = _ := by
      rw [← sub_mul,← mul_sub,abs_mul,abs_mul,hs,hs,mul_one,one_mul,
        abs_of_nonneg (sub_nonneg.mpr h₁),abs_of_nonneg (sub_nonneg.mpr h₂)]

private theorem coupling_expect_diff {μ ν : BondSpins → ℝ} {joint : BondSpins → BondSpins → ℝ}
    (h : UpperBondCoupling μ ν joint) (f : BondSpins → ℝ) :
    (∑ a, ∑ b, (f b - f a)*joint a b) = spinPairExpectation ν f - spinPairExpectation μ f := by
  unfold spinPairExpectation
  simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,h.lowerMarginal]
  congr 1
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,h.upperMarginal]

theorem bondSpinProduct_abs_sub_le_of_upper_coupling {μ ν : BondSpins → ℝ}
    {joint : BondSpins → BondSpins → ℝ} (h : UpperBondCoupling μ ν joint) :
    |spinPairExpectation ν pairSpinProduct-spinPairExpectation μ pairSpinProduct| ≤
      (spinPairExpectation ν (fun p => spinSign p.1)-spinPairExpectation μ (fun p => spinSign p.1)) +
      (spinPairExpectation ν (fun p => spinSign p.2)-spinPairExpectation μ (fun p => spinSign p.2)) := by
  rw [← coupling_expect_diff h,← coupling_expect_diff h,← coupling_expect_diff h,
    ← Finset.sum_add_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro a _
  rw [← Finset.sum_add_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro b _
  by_cases hpos : 0 < joint a b
  · rw [abs_mul,abs_of_nonneg (h.nonneg a b),← add_mul]
    exact mul_le_mul_of_nonneg_right
      (pairSpinProduct_abs_sub_le (h.ordered a b hpos).1 (h.ordered a b hpos).2) (h.nonneg a b)
  · have hz : joint a b = 0 := le_antisymm (le_of_not_gt hpos) (h.nonneg a b)
    simp [hz]

section Finite
variable {V E : Type*} [Fintype V] [Fintype E]

def isingSpinMass (G : Graph V E) (K : E → ℝ) (s : Bits V) : ℝ :=
  isingWeight G K s / ∑ t : Bits V, isingWeight G K t

def isingBondMarginal (G : Graph V E) (K : E → ℝ) (u v : V) (b : BondSpins) : ℝ :=
  ∑ s : Bits V, if (s u,s v) = b then isingSpinMass G K s else 0

theorem spinPairExpectation_isingBondMarginal (G : Graph V E) (K : E → ℝ) (u v : V)
    (f : BondSpins → ℝ) :
    spinPairExpectation (isingBondMarginal G K u v) f =
      ∑ s : Bits V, f (s u,s v) * isingSpinMass G K s := by
  unfold spinPairExpectation isingBondMarginal
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  have h (b : BondSpins) : f b * (if (s u,s v) = b then isingSpinMass G K s else 0) =
      if b = (s u,s v) then f (s u,s v)*isingSpinMass G K s else 0 := by
    by_cases h : b = (s u,s v)
    · subst b
      simp
    · simp [h,Ne.symm h]
  simp_rw [h]
  simp

theorem isingBondMarginal_product (G : Graph V E) (K : E → ℝ) (u v : V) :
    spinPairExpectation (isingBondMarginal G K u v) pairSpinProduct = isingCorrelation G K u v := by
  rw [spinPairExpectation_isingBondMarginal]
  unfold pairSpinProduct isingSpinMass isingCorrelation
  simp_rw [← mul_div_assoc,← spinSign_add,Finset.sum_div]

theorem isingSpinMean_zero (G : Graph V E) (K : E → ℝ) (u : V) :
    (∑ s : Bits V, spinSign (s u)*isingSpinMass G K s) = 0 := by
  have hflip (s : Bits V) : isingWeight G K (s+1) = isingWeight G K s := by
    unfold isingWeight
    congr 1
    apply Finset.sum_congr rfl
    intro e _
    have h : (s+1) (G.src e)+(s+1) (G.dst e) = s (G.src e)+s (G.dst e) := by
      change (s (G.src e)+1)+(s (G.dst e)+1) = _
      rw [show (s (G.src e)+1)+(s (G.dst e)+1) =
        s (G.src e)+s (G.dst e)+(1+1) by abel,
        show (1 : Bit)+1=0 by decide,add_zero]
    rw [h]
  have hterm (s : Bits V) : spinSign ((s+1) u)*isingSpinMass G K (s+1) =
      -(spinSign (s u)*isingSpinMass G K s) := by
    change spinSign (s u+1)*(isingWeight G K (s+1) / _) = _
    rw [hflip,spinSign_add,spinSign_one]
    unfold isingSpinMass
    ring
  have hsum := Equiv.sum_comp (Equiv.addRight (1 : Bits V))
    (fun s => spinSign (s u)*isingSpinMass G K s)
  change (∑ s : Bits V, spinSign ((s+1) u)*isingSpinMass G K (s+1)) = _ at hsum
  simp only [hterm,Finset.sum_neg_distrib] at hsum
  linarith

def cavityIsingCoupling (A : Finset E) (w : ℝ) (e : E) : ℝ :=
  if e ∈ A then Real.artanh (Real.exp (-w)) else 0

theorem cavityBondCorrelation_as_spin_pair (G : Graph V E) (A : Finset E) {w : ℝ}
    (hw : 0 < w) (e : E) {u v : V} (he : PaperA.Ising.StaticWinding.OrientedEnds G e u v) :
    cavityBondCorrelation G A (Real.exp (-w)) e =
      spinPairExpectation (isingBondMarginal G (cavityIsingCoupling A w) u v) pairSpinProduct := by
  rw [isingBondMarginal_product]
  have hK (e : E) : 0 ≤ cavityIsingCoupling A w e := by
    unfold cavityIsingCoupling
    split
    · exact Real.artanh_nonneg (Real.exp_nonneg _)
    · exact le_rfl
  rw [isingCorrelation_eq_source G (cavityIsingCoupling A w) hK]
  have hT : (fun e => Real.tanh (cavityIsingCoupling A w e)) =
      PaperA.Relay.Marked.cavityActivity A (fun _ => Real.exp (-w)) := by
    funext f
    by_cases hf : f ∈ A
    · rw [cavityIsingCoupling,ite_eq_left hf,Real.tanh_artanh
        ⟨by linarith [Real.exp_pos (-w)],Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hw)⟩]
      simp [PaperA.Relay.Marked.cavityActivity,hf]
    · simp [cavityIsingCoupling,PaperA.Relay.Marked.cavityActivity,hf]
  rw [hT]
  unfold cavityBondCorrelation
  rcases he with h | h
  · rw [h.1,h.2]
  · rw [h.1,h.2]
    unfold sourceCorrelation twoSource
    rw [add_comm]

end Finite

section Cover
open PaperA.Cubical PaperA.FK.Torus
variable {L : ℕ} [NeZero L] [NeZero (2*L)]

/-- The two projected endpoint marginals admit ordered couplings to
one common plus-boundary marginal with small one-site means. -/
def MatchedBondPlusInput (hL : 5 ≤ L) (R : ℕ) (w δ : ℝ) : Prop :=
  ∀ (T : Finset (Bond (2*L))) (e : Bond (2*L)), e ∈ T → PairedBondNeighborhood hL R T e →
    let u := (graph (2*L)).src e
    let v := (graph (2*L)).dst e
    let α := isingBondMarginal (graph L)
      (cavityIsingCoupling (Finset.univ \ T.image (coverBondBase hL)) w) (coverBase u) (coverBase v)
    let β := isingBondMarginal (graph (2*L)) (cavityIsingCoupling (Finset.univ \ T) w) u v
    ∃ (ν : BondSpins → ℝ) (left right : BondSpins → BondSpins → ℝ),
      UpperBondCoupling α ν left ∧ UpperBondCoupling β ν right ∧
        2*(spinPairExpectation ν (fun p => spinSign p.1) +
            spinPairExpectation ν (fun p => spinSign p.2)) ≤ δ

theorem finiteBondLocality_of_matched_plus (hL : 5 ≤ L) {R : ℕ} {w δ : ℝ} (hw : 0 < w)
    (hPlus : MatchedBondPlusInput hL R w δ) :
    FiniteBondLocalityInput hL R (Real.exp (-w)) δ := by
  intro T e he hMatch
  let u := (graph (2*L)).src e
  let v := (graph (2*L)).dst e
  let A := Finset.univ \ T.image (coverBondBase hL)
  let B := Finset.univ \ T
  let α := isingBondMarginal (graph L) (cavityIsingCoupling A w) (coverBase u) (coverBase v)
  let β := isingBondMarginal (graph (2*L)) (cavityIsingCoupling B w) u v
  have ho : OrientedEnds (graph (2*L)) e u v := .inl ⟨rfl,rfl⟩
  have hp := coverBond_oriented_projection hL e u v ho
  have hα : cavityBondCorrelation (graph L) A (Real.exp (-w)) (coverBondBase hL e) =
      spinPairExpectation α pairSpinProduct := cavityBondCorrelation_as_spin_pair _ _ hw _ hp
  have hβ : cavityBondCorrelation (graph (2*L)) B (Real.exp (-w)) e =
      spinPairExpectation β pairSpinProduct := cavityBondCorrelation_as_spin_pair _ _ hw _ ho
  obtain ⟨ν,left,right,hleft,hright,hδ⟩ := hPlus T e he hMatch
  have meanFirst {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (K : E → ℝ) (a b : V) :
      spinPairExpectation (isingBondMarginal G K a b) (fun p => spinSign p.1) = 0 := by
    rw [spinPairExpectation_isingBondMarginal]
    exact isingSpinMean_zero G K a
  have meanSecond {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (K : E → ℝ) (a b : V) :
      spinPairExpectation (isingBondMarginal G K a b) (fun p => spinSign p.2) = 0 := by
    rw [spinPairExpectation_isingBondMarginal]
    exact isingSpinMean_zero G K b
  have hα₁ : spinPairExpectation α (fun p => spinSign p.1) = 0 := meanFirst _ _ _ _
  have hα₂ : spinPairExpectation α (fun p => spinSign p.2) = 0 := meanSecond _ _ _ _
  have hβ₁ : spinPairExpectation β (fun p => spinSign p.1) = 0 := meanFirst _ _ _ _
  have hβ₂ : spinPairExpectation β (fun p => spinSign p.2) = 0 := meanSecond _ _ _ _
  have hl := bondSpinProduct_abs_sub_le_of_upper_coupling
    (show UpperBondCoupling α ν left from hleft)
  have hr := bondSpinProduct_abs_sub_le_of_upper_coupling
    (show UpperBondCoupling β ν right from hright)
  rw [hα₁,hα₂,sub_zero,sub_zero] at hl
  rw [hβ₁,hβ₂,sub_zero,sub_zero] at hr
  change |cavityBondCorrelation (graph L) A (Real.exp (-w)) (coverBondBase hL e) -
    cavityBondCorrelation (graph (2*L)) B (Real.exp (-w)) e| ≤ δ
  rw [hα,hβ]
  calc
    _ ≤ |spinPairExpectation α pairSpinProduct-spinPairExpectation ν pairSpinProduct| +
        |spinPairExpectation ν pairSpinProduct-spinPairExpectation β pairSpinProduct| := abs_sub_le _ _ _
    _ ≤ δ := by
      rw [abs_sub_comm (spinPairExpectation α _) (spinPairExpectation ν _)]
      linarith

end Cover
end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticBondCoupling

-- P1 SOURCE PaperA.IsingXiFreeBoxSymmetries block
/-
module

public import PaperA.IsingXiFreeVolume

/-! Coordinate permutations and reflections of the finite free cubes.
Reflection reverses the endpoints of a bond in the reflected direction. -/

@[expose] public section
namespace PaperA.Ising.FreeLatticeBox
noncomputable section
open scoped Classical
open PaperA.Cubical

variable {r : ℕ}

def flipVertex (b : Axis → Bool) (v : BoxVertex r) : BoxVertex r :=
  fun j => ⟨if b j then 2*r - (v j).val else (v j).val, by
    have := (v j).isLt
    split <;> omega⟩

@[simp] theorem flipVertex_val (b : Axis → Bool) (v : BoxVertex r) (j : Axis) :
    (flipVertex b v j).val = if b j then 2*r - (v j).val else (v j).val := rfl

theorem flipVertex_involutive (b : Axis → Bool) : Function.Involutive (flipVertex (r := r) b) := by
  intro v
  funext j
  apply Fin.ext
  have := (v j).isLt
  by_cases h : b j = true
  · simp only [flipVertex_val, h, ite_true]
    omega
  · simp [flipVertex_val, h]

def flipEdge (b : Axis → Bool) (e : BoxBond r) : BoxBond r :=
  ⟨(e.val.1, if b e.val.1 then flipVertex b ((boxGraph r).dst e)
    else flipVertex b ((boxGraph r).src e)), by
    dsimp only
    have he := e.property
    by_cases h : b e.val.1 = true
    · simp [h, boxGraph_dst_val]
      omega
    · simp [h, boxGraph_src_val]
      exact he⟩

theorem flipEdge_src (b : Axis → Bool) (e : BoxBond r) :
    (boxGraph r).src (flipEdge b e) = if b e.val.1 then
      flipVertex b ((boxGraph r).dst e) else flipVertex b ((boxGraph r).src e) := rfl

theorem flipEdge_dst (b : Axis → Bool) (e : BoxBond r) :
    (boxGraph r).dst (flipEdge b e) = if b e.val.1 then
      flipVertex b ((boxGraph r).src e) else flipVertex b ((boxGraph r).dst e) := by
  funext j
  apply Fin.ext
  rw [boxGraph_dst_val]
  change (((boxGraph r).src (flipEdge b e)) j).val + (if j = e.val.1 then 1 else 0) = _
  rw [flipEdge_src]
  by_cases hd : b e.val.1 = true <;> by_cases hj : j = e.val.1
  · subst j
    have h := e.property
    simp [hd, boxGraph_dst_val]
    omega
  · simp [hd, boxGraph_dst_val, hj]
  · subst j
    simp [hd, boxGraph_dst_val]
  · simp [hd, boxGraph_dst_val, hj]

theorem flipEdge_involutive (b : Axis → Bool) : Function.Involutive (flipEdge (r := r) b) := by
  intro e
  refine Subtype.ext (Prod.ext rfl ?_)
  change (boxGraph r).src (flipEdge b (flipEdge b e)) = (boxGraph r).src e
  rw [flipEdge_src, show (flipEdge b e).val.1 = e.val.1 from rfl, flipEdge_dst, flipEdge_src]
  by_cases h : b e.val.1 = true <;> simpa [h] using
    flipVertex_involutive b ((boxGraph r).src e)

def flipBox (r : ℕ) (b : Axis → Bool) :
    GraphRelabel (boxGraph r) (boxGraph r) where
  vertex := (flipVertex_involutive b).toPerm (flipVertex b)
  edge := (flipEdge_involutive b).toPerm (flipEdge b)
  ends e := by
    by_cases h : b e.val.1 = true
    · exact Or.inr ⟨(flipEdge_src b e).trans (ite_eq_left h),
        (flipEdge_dst b e).trans (ite_eq_left h)⟩
    · exact Or.inl ⟨(flipEdge_src b e).trans (ite_eq_right h),
        (flipEdge_dst b e).trans (ite_eq_right h)⟩

def permBoxVertex (r : ℕ) (p : Equiv.Perm Axis) : Equiv.Perm (BoxVertex r) where
  toFun v := v ∘ p.symm
  invFun v := v ∘ p
  left_inv v := by ext j; simp
  right_inv v := by ext j; simp

@[simp] theorem permBoxVertex_apply (p : Equiv.Perm Axis) (v : BoxVertex r) (j : Axis) :
    permBoxVertex r p v j = v (p.symm j) := rfl

def permBoxEdge (r : ℕ) (p : Equiv.Perm Axis) : Equiv.Perm (BoxBond r) where
  toFun e := ⟨(p e.val.1, permBoxVertex r p e.val.2), by simpa using e.property⟩
  invFun e := ⟨(p.symm e.val.1, permBoxVertex r p.symm e.val.2), by simpa using e.property⟩
  left_inv e := by
    apply Subtype.ext
    exact Prod.ext (p.symm_apply_apply _) (by ext j; simp)
  right_inv e := by
    apply Subtype.ext
    exact Prod.ext (p.apply_symm_apply _) (by ext j; simp)

def permBox (r : ℕ) (p : Equiv.Perm Axis) : GraphRelabel (boxGraph r) (boxGraph r) where
  vertex := permBoxVertex r p
  edge := permBoxEdge r p
  ends e := Or.inl ⟨rfl, by
    funext j
    apply Fin.ext
    rw [boxGraph_dst_val]
    change (e.val.2 (p.symm j)).val + (if j = p e.val.1 then 1 else 0) =
      ((boxGraph r).dst e (p.symm j)).val
    rw [boxGraph_dst_val]
    have h : p.symm j = e.val.1 ↔ j = p e.val.1 := by
      constructor
      · intro he
        simpa using congrArg p he
      · rintro rfl
        simp
    simp only [h]⟩

theorem cubeCorrelation_relabel (x : ℝ) (r : ℕ) (f : GraphRelabel (boxGraph r) (boxGraph r))
    (u v : BoxVertex r) :
    Xi.cubeCorrelation x r (f.vertex u) (f.vertex v) = Xi.cubeCorrelation x r u v := by
  have h := f.sourceCorrelationOn_map (fun _ => x) Finset.univ u v
  rw [Finset.map_univ_equiv, sourceCorrelationOn_univ, sourceCorrelationOn_univ] at h
  exact h

end
end PaperA.Ising.FreeLatticeBox
-/
-- P1 END PaperA.IsingXiFreeBoxSymmetries

-- P1 SOURCE PaperA.IsingXiNativeMemory block
/-
module

public import PaperA.IsingXiExplicitDecay

/-! Choose the actual first-crossing cube uniformly in the torus size,
and instantiate the ordered-phase and correlation-length memory bounds. -/

@[expose] public section
namespace PaperA.Ising.Xi
noncomputable section
open scoped Classical ENNReal
open PaperA.Cubical PaperA.FK PaperA.FK.Torus

def nativeCorrelationLength {w : ℝ} (hw : 0 < w)
    (hDecay : FreeLimitSubcriticalDecay (Real.exp (-w))) : ℝ :=
  (canonicalFreeIsingLimit (Real.exp_pos (-w)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le))
    hDecay).correlationLength

def nativeFirstCrossing {w x0 : ℝ} (hw : 0 < w) (hx0 : 0 < x0) (hx : x0 ≤ Real.exp (-w))
    (hDecay : FreeLimitSubcriticalDecay (Real.exp (-w))) :
    FirstCrossing (nativeCorrelationLength hw hDecay) x0 (cubeCoefficient (Real.exp (-w))) :=
  Classical.choice (canonical_cube_first_crossing hx0 hx
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le)) hDecay)

theorem native_first_crossing_size_bound {w x0 : ℝ} (hw : 0 < w) (hx0 : 0 < x0)
    (hx : x0 ≤ Real.exp (-w)) (hDecay : FreeLimitSubcriticalDecay (Real.exp (-w))) :
    (startingSize (nativeFirstCrossing hw hx0 hx hDecay).radius : ℝ) ≤
      550 * scale (nativeCorrelationLength hw hDecay) :=
  (nativeFirstCrossing hw hx0 hx hDecay).L_bound

theorem native_xi_prescribed_lifetime {L : ℕ} [NeZero L] {w x0 γ ε : ℝ}
    (hw : 0 < w) (hx0 : 0 < x0) (hx : x0 ≤ Real.exp (-w))
    (hDecay : FreeLimitSubcriticalDecay (Real.exp (-w))) (hγ : 0 < γ) (hε : 0 < ε)
    (hL : startingSize (nativeFirstCrossing hw hx0 hx hDecay).radius ≤ L)
    (wX wZ : Edge (Fin L) → ℝ)
    (hX : ∀ e : Bond L, w ≤ Torus.sectorPenalties wX e)
    (hZ : ∀ e : Bond L, w ≤ Torus.sectorPenalties wZ e)
    (physical decoded : ℝ → ℝ)
    (hInterface : ∀ t ≥ 0, max (physical t) (decoded t) ≤
      min 2 (24 * γ * t * (L : ℝ)^4 * Torus.nativeBadMass wX wZ (Torus.orderedCutoff L))) :
    let ξ := nativeCorrelationLength hw hDecay
    ENNReal.ofReal (ε / (constant x0 * γ * scale ξ ^ 3 * (L : ℝ) ^ 8) *
      Real.exp (memoryRate ξ * (L : ℝ))) ≤ PaperA.Targets.lifetime decoded ε := by
  have hξ : 0 < nativeCorrelationLength hw hDecay :=
    (canonicalFreeIsingLimit (Real.exp_pos (-w)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le))
      hDecay).correlationLength_pos
  exact actual_cube_prescribed_lifetime hξ hx0 hw.le hγ hε (nativeFirstCrossing hw hx0 hx hDecay)
    hL wX wZ hX hZ physical decoded hInterface

/-- Uniform ordered-phase constants for the actual Gibbs syndrome mass,
given the infinite-volume axial decay and the named error interface. -/
theorem ordered_phase_uniform_of_free_decay {w : ℝ} (hw : 0 < w)
    (hDecay : FreeLimitSubcriticalDecay (Real.exp (-w))) :
    ∃ (L₀ : ℕ) (A c : ℝ), 32 ≤ L₀ ∧ 0 < A ∧ 0 < c ∧
      ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
        ∀ (wX wZ : Edge (Fin L) → ℝ),
          (∀ e : Bond L, w ≤ Torus.sectorPenalties wX e) →
          (∀ e : Bond L, w ≤ Torus.sectorPenalties wZ e) →
          ∀ (error : ℝ → ℝ) (γ : ℝ), 0 ≤ γ →
            (∀ t ≥ 0, error t ≤ min 2 (24 * γ * t * (L : ℝ)^4 *
              Torus.nativeBadMass wX wZ (Torus.orderedCutoff L))) →
            ∀ t ≥ 0, error t ≤ min 2 (A * γ * t * (L : ℝ)^8 * Real.exp (-(c * L))) := by
  let C := nativeFirstCrossing hw (Real.exp_pos (-w)) (le_refl _) hDecay
  let R := radiusParameter C.radius
  let α := cubeCoefficient (Real.exp (-w)) C.radius
  let lam := GibbsRegional.isingDecay α R
  let A := Torus.orderedConstant α lam
  have hα : 0 < α := (by positivity : 0 < Real.exp (-w) / 2).trans_le C.alpha_low
  have hα1 : α < 1 := C.alpha_high.trans_lt (by norm_num)
  have hR : 0 < R := by dsimp [R,radiusParameter]; omega
  have hLam : 0 < lam := GibbsRegional.isingDecay_pos hα hα1 hR
  have hA : 0 < A := by dsimp [A, Torus.orderedConstant]; positivity
  refine ⟨startingSize C.radius, A, lam/8, le_max_left _ _, hA, by positivity, ?_⟩
  intro L hNe hL wX wZ hX hZ error γ hγ hInterface t ht
  have hL32 := (le_max_left 32 (4*R+4)).trans hL
  have h := (Torus.ordered_phase_thermal_memory hL32 hw.le hα hα1 hR
    (cubeTorusCertificate C hL) wX wZ hX hZ error hγ hInterface t ht).2
  have he : -(lam * (L : ℝ) / 8) = -(lam/8 * (L : ℝ)) := by ring
  change error t ≤ min 2 (A * γ * t * (L : ℝ)^8 * Real.exp (-(lam * (L : ℝ) / 8))) at h
  rw [he] at h
  exact h

end
end PaperA.Ising.Xi
-/
-- P1 END PaperA.IsingXiNativeMemory

-- P1 SOURCE PaperA.NativeLowTemperatureNullAreaReduction block
/-
module

public import PaperA.NativeLowTemperatureAreaCases
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! The decoder bound follows from fillings of individual small null
components. The area budget survives summing the independent fills. -/

@[expose] public section
namespace PaperA.LowTemperature
noncomputable section

open scoped BigOperators Classical Matrix
open PaperA.Cubical PaperA.Cubical.Grid PaperA.Components PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.ThermalFrameBridge PaperA.CompletePauliLift PaperA.NativePauli PaperA.PauliQuotient
open PaperA.Relay PaperA.LogicalFiber PaperA.NativeDavies PaperA.NativeCheckAlgebra PaperA.DiamondNorm

variable {L : ℕ} [NeZero L]

def SmallNullComponentFill (L : ℕ) [NeZero L] : Prop :=
  ∀ (s : EC L), FillableSector s →
    ∀ C ∈ allParts meet s.support, C.card ≤ 2*L → componentZeroWinding C →
      ∃ F : FC L, fills (edgeChain C) F ∧ 32*F.support.card ≤ 3*C.card^2

theorem card_support_finset_sum_le {A I R : Type*} [AddCommMonoid R]
    (T : Finset I) (f : I → A →₀ R) :
    (∑ i ∈ T, f i).support.card ≤ ∑ i ∈ T, (f i).support.card := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi IH =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact ((Finset.card_le_card Finsupp.support_add).trans (Finset.card_union_le _ _)).trans
      (Nat.add_le_add_left IH _)

theorem small_null_r1b_area_of_component_fill (hL : 5 ≤ L)
    (componentFill : SmallNullComponentFill L) : SmallNullR1BArea L := by
  intro ord b hb short neutral
  let T := allParts meet b.support
  let f := r1bSingletonFill ord
  have total : (∑ C ∈ T, C.card) = b.support.card := sum_raw_component_cards b
  have one (C) (hC : C ∈ T) : 32 * (f C).support.card ≤ 3 * C.card^2 := by
    have cap : C.card ≤ 2*L := by
      calc
        _ ≤ ∑ D ∈ T, D.card := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hC
        _ = b.support.card := total
        _ ≤ _ := short
    obtain ⟨F,hF,area⟩ := componentFill b hb C hC cap (neutral C hC)
    exact (Nat.mul_le_mul_left 32 (r1b_singleton_card_le_unrestricted hL ord hb hC F hF)).trans area
  rw [r1b_full_correction_eq_null_sum _ _ _ _ neutral]
  change 32 * (∑ C ∈ T, f C).support.card ≤ 3*b.support.card^2
  calc
    _ ≤ 32 * ∑ C ∈ T, (f C).support.card :=
      Nat.mul_le_mul_left 32 (card_support_finset_sum_le T f)
    _ = ∑ C ∈ T, 32*(f C).support.card := Finset.mul_sum _ _ _
    _ ≤ ∑ C ∈ T, 3*C.card^2 := Finset.sum_le_sum one
    _ = 3 * ∑ C ∈ T, C.card^2 := (Finset.mul_sum _ _ _).symm
    _ ≤ 3 * (∑ C ∈ T, C.card)^2 :=
      Nat.mul_le_mul_left 3 (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => Nat.zero_le _)
    _ = _ := by rw [total]

/-- The arithmetic of the four coordinate sweeps with balanced step counts. -/
theorem four_direction_sweep_budget (a b c d k : ℕ) (len : k = 2*(a+b+c+d)) :
    32*(a*b+a*c+a*d+b*c+b*d+c*d) ≤ 3*k^2 := by
  subst k
  zify
  nlinarith only [sq_nonneg ((a : ℤ)-b),sq_nonneg ((a : ℤ)-c),sq_nonneg ((a : ℤ)-d),
    sq_nonneg ((b : ℤ)-c),sq_nonneg ((b : ℤ)-d),sq_nonneg ((c : ℤ)-d)]

theorem native_explicit_low_temperature_tail_of_component_fill (hL : 5 ≤ L)
    (wX wZ : Edge (Fin L) → ℝ) {w : ℝ} (hw : Real.log 7 < w)
    (hX : ∀ e, w ≤ wX e) (hZ : ∀ e, w ≤ wZ e)
    (rates : SingleFaceKMSRates (L := L))
    (HLS : NativeOperator L) (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : nativeSyndromeProjector hL zeroSyndrome * V = V)
    (componentFill : SmallNullComponentFill L) (t : ℝ) (ht : 0 ≤ t) :
    let R := canonicalR1BFullData hL
    diamondNorm ((nativePrescribedRecovery hL R V hV hCode).val.comp
        (encodedEvolution hL wX wZ rates.rate HLS R V t) - LinearMap.id) ≤
      min 2 (explicitLowTemperatureConstant w * rates.gamma0 * t * (L : ℝ)^28 *
        Real.exp (-2*(w - Real.log 7)*(L : ℝ))) :=
  native_explicit_low_temperature_tail_of_small_null_fill hL wX wZ hw hX hZ rates HLS ha hs
    V hV hCode (small_null_r1b_area_of_component_fill hL componentFill) t ht

end
end PaperA.LowTemperature
-/
-- P1 END PaperA.NativeLowTemperatureNullAreaReduction

-- P1 SOURCE PaperA.NativeLowTemperaturePairMinimum block
/-
module

public import PaperA.NativeLowTemperatureWindingPair

/-! If the full R1B selection has just two nonzero-winding components,
its only possible nonzero group is their pair. The canonical correction
then minimizes area over all fillings of their union. -/

@[expose] public section
namespace PaperA.LowTemperature
noncomputable section

open scoped BigOperators Classical
open PaperA.Cubical PaperA.Cubical.Grid PaperA.Components PaperA.ThermalFrame
open PaperA.ThermalFrameBridge

variable {L : ℕ} [NeZero L]

theorem r1b_nonzero_groups_of_pair (edgeOrd : LinearOrder (Edge (Fin L)))
    {s : EC L} (hs : FillableSector s) {C D : Finset (Edge (Fin L))}
    (pair : allParts meet s.support = {C,D})
    (windC : ¬ componentZeroWinding C) (windD : ¬ componentZeroWinding D) :
    r1bNonzeroGroups edgeOrd s hs = [{C,D}] := by
  letI : LinearOrder (Finset (Edge (Fin L))) := componentOrder edgeOrd
  letI : Fintype (Finset (Edge (Fin L))) := Fintype.ofFinite _
  let T := r1bRemainingComponents s
  have eqT : T = {C,D} := by
    dsimp [T,r1bRemainingComponents]
    rw [pair]
    simp [windC,windD]
  have present : T.Nonempty := by rw [eqT]; exact ⟨C,Finset.mem_insert_self _ _⟩
  let w := componentWindingVector (L := L)
  have zero : groupWinding w T = 0 := remainingComponentWinding_zero s hs
  change minimumZeroGroups w T zero = _
  let G := bestZeroGroup w T present zero
  have spec : zeroSumCandidate w T G := (bestZeroGroup_spec w T present zero).1
  have eqGT : G = T := by
    apply Finset.eq_of_subset_of_card_le spec.1
    have pos := Finset.card_pos.mpr spec.2.1
    have cardT : T.card ≤ 2 := by rw [eqT]; exact Finset.card_insert_le _ _
    have nonsingle : G.card ≠ 1 := by
      intro one
      obtain ⟨P,hP⟩ := Finset.card_eq_one.mp one
      have mem : P ∈ T := spec.1 (hP.symm ▸ Finset.mem_singleton_self P)
      have norm : componentZeroWinding P := by
        apply (componentWindingVector_eq_zero_iff P).mp
        have h := spec.2.2
        rwa [hP,groupWinding,Finset.sum_singleton] at h
      rw [eqT,Finset.mem_insert,Finset.mem_singleton] at mem
      exact mem.elim (fun h => windC (h ▸ norm)) (fun h => windD (h ▸ norm))
    omega
  let rem := @SDiff.sdiff _ (@Finset.instSDiff (Finset (Edge (Fin L)))
    (fun a b => LinearOrder.toDecidableEq a b)) T G
  have none : ¬ rem.Nonempty := by
    dsimp [rem]
    rw [eqGT,@Finset.sdiff_self _ (fun a b => LinearOrder.toDecidableEq a b) T]
    simp
  have nil : minimumZeroGroups w rem (remainder_zero w T G zero spec) = [] := by
    rw [minimumZeroGroups,dite_eq_right none]
  rw [minimumZeroGroups_step w T zero present]
  change G :: minimumZeroGroups w rem _ = _
  rw [nil,eqGT,eqT]

theorem r1b_full_correction_pair_card_le (edgeOrd : LinearOrder (Edge (Fin L)))
    (ord : LinearOrder (Face (Fin L))) {s : EC L} (hs : FillableSector s)
    {C D : Finset (Edge (Fin L))} (pair : allParts meet s.support = {C,D})
    (windC : ¬ componentZeroWinding C) (windD : ¬ componentZeroWinding D)
    (F : FC L) (fillsF : fills s F) :
    (r1bFullSectorCorrection edgeOrd ord s hs).support.card ≤ F.support.card := by
  have noNull : (allParts meet s.support).filter componentZeroWinding = ∅ := by
    rw [pair]
    simp [windC,windD]
  have sum : componentGroupChain (allParts meet s.support) = s :=
    (sum_parts meet s.support atom).trans (support_edgeChain s)
  rw [pair] at sum
  rw [r1bFullSectorCorrection,noNull,Finset.sum_empty,
    r1b_nonzero_groups_of_pair edgeOrd hs pair windC windD]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,zero_add,add_zero,sum]
  exact whole_torus_fill_card_le ord hs F fillsF

private theorem insert_eq_of_decidableEq {A : Type*} (d d' : DecidableEq A) (a : A) (U : Finset A) :
    @insert _ _ (@Finset.instInsert A d) a U = @insert _ _ (@Finset.instInsert A d') a U := by
  cases Subsingleton.elim d d'
  rfl

theorem r1b_full_correction_short_winding_card_le (hL : 5 ≤ L)
    (edgeOrd : LinearOrder (Edge (Fin L))) (ord : LinearOrder (Face (Fin L)))
    (s : EC L) (hs : FillableSector s) (short : s.support.card ≤ 2*L)
    (wind : ∃ C ∈ allParts meet s.support, ¬ componentZeroWinding C)
    (F : FC L) (fillsF : fills s F) :
    (r1bFullSectorCorrection edgeOrd ord s hs).support.card ≤ F.support.card := by
  obtain ⟨C,D,_,parts,windC,windD,_,_,_⟩ :=
    winding_components_within_twice_period hL s hs short wind
  apply r1b_full_correction_pair_card_le edgeOrd ord hs (C := C) (D := D) ?_ windC windD F fillsF
  exact parts.trans (insert_eq_of_decidableEq _ _ C {D})

end
end PaperA.LowTemperature
-/
-- P1 END PaperA.NativeLowTemperaturePairMinimum

-- P1 SOURCE PaperA.NativeOrderedPhaseMemory block
/-
module

public import PaperA.NativeOrderedThermalInterface
public import PaperA.RelayPaperStrictCold

/-! The finite-certificate and exact exponential envelopes of
thm:ising-memory for the actual inhomogeneous thermal-frame channels. -/

@[expose] public section
namespace PaperA.Ising.Xi
noncomputable section

open PaperA.Cubical PaperA.FK.Torus PaperA.LowTemperature
open PaperA.GibbsRegional

variable {L : ℕ} [NeZero L]

theorem native_ordered_cube_error (hL : 5 ≤ L) (F : NativeLowTemperatureData hL)
    {ξ x₀ w : ℝ} (hx₀ : 0 < x₀) (hw : 0 ≤ w)
    (C : FirstCrossing ξ x₀ (cubeCoefficient (Real.exp (-w))))
    (size : startingSize C.radius ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (hx : ∀ e : Bond L, w ≤ Torus.sectorPenalties wX e)
    (hz : ∀ e : Bond L, w ≤ Torus.sectorPenalties wZ e) (t : ℝ) (ht : 0 ≤ t) :
    let α := cubeCoefficient (Real.exp (-w)) C.radius
    let R := radiusParameter C.radius
    let k := Torus.orderedCutoff L + 1
    let lam := isingDecay α R
    let err := max (nativeOrderedPhysicalError hL F wX wZ t)
      (nativeOrderedDecodedError hL F wX wZ t)
    err ≤ min 2 (768 * F.rates.gamma0 * t * (L : ℝ)^8 * shell k * α^(k/R)) ∧
    err ≤ min 2 (Torus.orderedConstant α lam * F.rates.gamma0 * t *
      (L : ℝ)^8 * Real.exp (-(lam * (L : ℝ) / 8))) :=
  actual_cube_exact_memory_bounds hx₀ hw F.rates.gamma0_pos.le C size wX wZ hx hz
    (nativeOrderedPhysicalError hL F wX wZ) (nativeOrderedDecodedError hL F wX wZ)
    (native_ordered_thermal_interface hL F wX wZ) t ht

/-- Uniform in the edge penalties and in the native rate table at a given
cap. The same bound also holds for the physical output before decoding. -/
theorem native_ordered_phase_memory_of_ordered_coupling {w : ℝ}
    (hw : 0 < w) (cold : Real.artanh (Real.exp (-w)) < plusCriticalCoupling) :
    ∃ (L₀ : ℕ) (A c : ℝ), 32 ≤ L₀ ∧ 0 < A ∧ 0 < c ∧
      ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
        ∀ (hL : 5 ≤ L) (F : NativeLowTemperatureData hL) (wX wZ : Edge (Fin L) → ℝ),
          (∀ e : Bond L, w ≤ Torus.sectorPenalties wX e) →
          (∀ e : Bond L, w ≤ Torus.sectorPenalties wZ e) →
          ∀ t ≥ 0, max (nativeOrderedPhysicalError hL F wX wZ t)
            (nativeOrderedDecodedError hL F wX wZ t) ≤
              min 2 (A * F.rates.gamma0 * t * (L : ℝ)^8 * Real.exp (-(c * L))) := by
  obtain ⟨L₀, A, c, hL₀, hA, hc, bound⟩ :=
    ordered_phase_uniform_of_free_decay hw (regional_ordered_decay hw cold)
  refine ⟨L₀, A, c, hL₀, hA, hc, ?_⟩
  intro L hNe size hL F wX wZ hx hz
  exact bound L size wX wZ hx hz
    (fun t => max (nativeOrderedPhysicalError hL F wX wZ t)
      (nativeOrderedDecodedError hL F wX wZ t))
    F.rates.gamma0 F.rates.gamma0_pos.le (native_ordered_thermal_interface hL F wX wZ)

theorem ordered_coupling_of_strict_cold_penalty {w : ℝ}
    (criticalPos : 0 < plusCriticalCoupling) (cold : plusCriticalPenalty < w) :
    0 < w ∧ Real.artanh (Real.exp (-w)) < plusCriticalCoupling := by
  let x := Real.tanh plusCriticalCoupling
  have xPos : 0 < x := by
    change 0 < Real.tanh plusCriticalCoupling
    rw [Real.tanh_eq]
    exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith)))
      (add_pos (Real.exp_pos _) (Real.exp_pos _))
  have xLt : x < 1 := Real.tanh_lt_one _
  change -Real.log x < w at cold
  have xExpLt : Real.exp (-w) < x :=
    (Real.exp_lt_exp.mpr (show -w < Real.log x by linarith)).trans_eq (Real.exp_log xPos)
  have interval : Real.exp (-w) ∈ Set.Ioo (-1 : ℝ) 1 :=
    ⟨by linarith [Real.exp_pos (-w)], xExpLt.trans xLt⟩
  have xInterval : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, xLt⟩
  exact ⟨(neg_pos.mpr (Real.log_neg xPos xLt)).trans cold,
    by simpa only [x, Real.artanh_tanh] using
      (Real.artanh_lt_artanh_iff interval xInterval).mpr xExpLt⟩

end
end PaperA.Ising.Xi
-/
-- P1 END PaperA.NativeOrderedPhaseMemory

-- P1 SOURCE PaperA.NativeOrderedSingleFaceSafety block
/-
module

public import PaperA.RegionSafety
public import PaperA.R1BFullAgreement
public import PaperA.NativeProtectionIntegerIncrement
public import PaperA.IsingOrderedMemory

/-! A primal or shifted-dual single face satisfies the one-sided R1-B
safety criterion at the ordered-phase cutoff. -/

@[expose] public section
namespace PaperA.Ising.Xi
noncomputable section

open scoped Classical
open PaperA.Cubical PaperA.Cubical.Grid PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.ThermalFrameBridge PaperA.CompletePauliLift PaperA.NativePauli PaperA.PauliQuotient
open PaperA.Relay PaperA.LogicalFiber PaperA.RegionUpdate

variable {L : ℕ} [NeZero L]

private theorem face_atom_legal (f : PhysicalFace (L := L)) :
    ∀ p ∈ (atom f.val : FC L).support, legalFace p := by
  intro p hp
  have he := Finset.mem_singleton.mp (Finsupp.support_single_subset hp)
  exact he.symm ▸ f.property

private theorem face_atom_box (hL : 5 ≤ L) (f : PhysicalFace (L := L)) :
    ∃ B : ShortBox L, (atom f.val : FC L) ∈ faceSpace B ∧ ∀ i, B.width i ≤ 1 := by
  obtain ⟨base, shape, _⟩ :=
    (legal_iff_unique_anchor hL (fun i => i = f.val.first ∨ i = f.val.second)
      f.val.shape).mp f.property
  let B := updateBox f.val base 0 (by omega)
  refine ⟨B, ?_, ?_⟩
  · intro p hp
    have he := Finset.mem_singleton.mp (Finsupp.support_single_subset hp)
    subst p
    apply (localized_iff_corners B f.val.shape).mpr
    intro v hv i
    have h := corner_offset shape.symm hv i
    simpa [B, updateBox, ShortBox.inside] using h
  · intro i
    change 2 * 0 + faceStep f.val i ≤ 1
    unfold faceStep
    split <;> omega

private theorem atom_twoChain (hL : 5 ≤ L) (f : PhysicalFace (L := L)) :
    faceTwoChain hL (atom f.val) (face_atom_legal f) = faceChain hL f := by
  apply Subtype.ext
  exact recode_atom faceKey f.val

private theorem zero_twoChain (hL : 5 ≤ L) (h : ∀ p ∈ (0 : FC L).support, legalFace p) :
    faceTwoChain hL 0 h = 0 := by
  apply Subtype.ext
  exact map_zero (recode faceKey)

set_option maxHeartbeats 1300000 in
/-- Each actual face label has zero logical section increment whenever both
old sector syndromes have their components in boxes of the ordered width. -/
theorem native_ordered_single_face_safe (hL : 5 ≤ L) (s : Syndrome (L := L))
    (a : SingleFaceLabel L) (hs : good s.val.1 (Torus.orderedCutoff L) ∧
      good s.val.2 (Torus.orderedCutoff L)) :
    sectionIncrement hL (correctionRepresentative hL (canonicalR1BFullData hL)) s a = 0 := by
  let R := canonicalR1BFullData hL
  let τ := Torus.orderedCutoff L
  let f := selectedPhysicalFace hL a
  obtain ⟨B, hB, hWidth⟩ := face_atom_box hL f
  have zeroLegal : ∀ p ∈ (0 : FC L).support, legalFace p := by simp
  have cut : 2 * (2 * τ + 1) < L := by
    dsimp [τ, Torus.orderedCutoff]
    omega
  have unchanged (E : RegionPauli L 1)
      (classes :
        (sectorClass (faceTwoChain hL E.primal E.primalLegal),
          sectorClass (faceTwoChain hL E.dual E.dualLegal)) = labelClass hL a)
      (successor : E.successor s = updateSyndrome hL a s) :
      sectionIncrement hL (correctionRepresentative hL R) s a = 0 := by
    obtain ⟨primal, dual⟩ := region_correction_classes hL E physicalFaceOrder R
      (canonicalR1BFullData_singletonLaw hL) s τ cut hs
    have h :
        (sectorClass (faceTwoChain hL E.primal E.primalLegal),
          sectorClass (faceTwoChain hL E.dual E.dualLegal)) +
          (correctionRepresentative hL R s).val =
        (correctionRepresentative hL R (E.successor s)).val := by
      apply Prod.ext
      · simpa only [Prod.fst_add, correctionRepresentative, sectorClass, faceTwoChain, map_add] using primal
      · simpa only [Prod.snd_add, correctionRepresentative, sectorClass, faceTwoChain, map_add] using dual
    rw [classes, successor, add_comm] at h
    apply Subtype.ext
    change (correctionRepresentative hL R s).val + labelClass hL a -
      (correctionRepresentative hL R (updateSyndrome hL a s)).val = 0
    exact sub_eq_zero.mpr h
  cases hk : a.kind with
  | z =>
    let E : RegionPauli L 1 :=
      ⟨atom f.val, 0, face_atom_legal f, zeroLegal, B, B, hB, Submodule.zero_mem _, hWidth, hWidth⟩
    apply unchanged E
    · rw [selectedPhysicalFace_labelClass]
      simp [E, f, hk, relaySector, atom_twoChain, zero_twoChain, sectorClass]
    · apply Subtype.ext
      change (s.val.1 + boundary₂ (atom f.val), s.val.2 + boundary₂ 0) = _
      apply Prod.ext <;>
        simp [f, selectedPhysicalFace, updateSyndrome, singleFaceSyndromeDelta, hk, boundary₂, atom]
  | x =>
    let E : RegionPauli L 1 :=
      ⟨0, atom f.val, zeroLegal, face_atom_legal f, B, B, Submodule.zero_mem _, hB, hWidth, hWidth⟩
    apply unchanged E
    · rw [selectedPhysicalFace_labelClass]
      simp [E, f, hk, relaySector, atom_twoChain, zero_twoChain, sectorClass]
    · apply Subtype.ext
      change (s.val.1 + boundary₂ 0, s.val.2 + boundary₂ (atom f.val)) = _
      apply Prod.ext <;>
        simp [f, selectedPhysicalFace, updateSyndrome, singleFaceSyndromeDelta, hk, boundary₂, atom]

end
end PaperA.Ising.Xi
-/
-- P1 END PaperA.NativeOrderedSingleFaceSafety

-- P1 SOURCE PaperA.NativeProtectionActivity block
/-
module

public import PaperA.NativeProtectionFlux
public import PaperA.RelayFillingCompatibility

/-! Labelwise detailed balance bounds the stationary gauge activity.
The bad event is allowed to depend on the physical label, so that a
single-sector mass is charged for each original X or Z label. -/

@[expose] public section
namespace PaperA.CompletePauliLift
noncomputable section
open scoped BigOperators Classical
open PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.NativePauli PaperA.Relay

variable {L : ℕ} [NeZero L]

theorem native_singleFaceLabel_card (hL : 5 ≤ L) :
    Fintype.card (SingleFaceLabel L) = 12 * L^4 := by
  let e : SingleFaceLabel L ≃ PauliKind × PhysicalFace (L := L) :=
    ⟨fun a => (a.kind,⟨a.face,a.legal⟩),fun p => ⟨p.1,p.2.val,p.2.property⟩,
      by rintro ⟨k,f,h⟩; rfl,by rintro ⟨k,f,h⟩; rfl⟩
  rw [Fintype.card_congr e,Fintype.card_prod,physicalFace_card hL,
    show Fintype.card PauliKind = 2 by decide]
  ring

def syndromeEventMass (wX wZ : Edge (Fin L) → ℝ) (bad : Syndrome (L := L) → Prop) : ℝ :=
  ∑ s, syndromeGibbsWeight wX wZ s * (if bad s then 1 else 0)

theorem syndromeEventMass_nonneg (wX wZ : Edge (Fin L) → ℝ) (bad : Syndrome (L := L) → Prop) :
    0 ≤ syndromeEventMass wX wZ bad :=
  Finset.sum_nonneg fun s _ => mul_nonneg ((syndromeGibbsLaw wX wZ).weight_nonneg s)
    (by split <;> norm_num)

theorem syndromeEventMass_mono (wX wZ : Edge (Fin L) → ℝ)
    {A B : Syndrome (L := L) → Prop} (h : ∀ s, A s → B s) :
    syndromeEventMass wX wZ A ≤ syndromeEventMass wX wZ B := by
  apply Finset.sum_le_sum
  intro s _
  apply mul_le_mul_of_nonneg_left _ ((syndromeGibbsLaw wX wZ).weight_nonneg s)
  by_cases hs : A s
  · rw [ite_eq_left hs,ite_eq_left (h s hs)]
  · rw [ite_eq_right hs]
    split <;> norm_num

private theorem gauge_label_activity_le (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (rates : SingleFaceKMSRates (L := L)) (K : SyndromeSection hL) (a : SingleFaceLabel L)
    (bad : Syndrome (L := L) → Prop)
    (support : ∀ s, ¬ bad s → ¬ bad (updateSyndrome hL a s) → sectionIncrement hL K s a = 0) :
    (∑ s, syndromeGibbsWeight wX wZ s *
      (if sectionIncrement hL K s a = 0 then 0 else rates.rate a (bohrDrop hL wX wZ a s))) ≤
      2*rates.gamma0*syndromeEventMass wX wZ bad := by
  let i (s : Syndrome (L := L)) : ℝ := if bad s then 1 else 0
  let π := syndromeGibbsWeight wX wZ
  let T (s : Syndrome (L := L)) := updateSyndrome hL a s
  let c (s : Syndrome (L := L)) := π s * rates.rate a (bohrDrop hL wX wZ a s)
  have hc (s : Syndrome (L := L)) : 0 ≤ c s :=
    mul_nonneg ((syndromeGibbsLaw wX wZ).weight_nonneg s) (rates.rate_nonneg _ _)
  have hrev (s : Syndrome (L := L)) : c s = c (T s) :=
    syndromeGibbs_KMS_balance_of_profile hL wX wZ rates a s
  have inv : Function.Involutive T := updateSyndrome_involutive hL a
  calc
    _ ≤ ∑ s, c s * (i s + i (T s)) := by
      apply Finset.sum_le_sum
      intro s _
      have hIn (k : Syndrome (L := L)) : 0 ≤ i k := by unfold i; split <;> norm_num
      by_cases hstep : sectionIncrement hL K s a = 0
      · rw [ite_eq_left hstep,mul_zero]
        exact mul_nonneg (hc s) (add_nonneg (hIn s) (hIn (T s)))
      · rw [ite_eq_right hstep]
        change c s ≤ _
        have hI : 1 ≤ i s + i (T s) := by
          by_cases hs : bad s
          · rw [show i s=1 by simp [i,hs]]
            linarith only [hIn (T s)]
          · have ht : bad (T s) := by
              by_contra ht
              exact hstep (support s hs ht)
            rw [show i (T s)=1 by simp [i,ht]]
            linarith only [hIn s]
        exact le_mul_of_one_le_right (hc s) hI
    _ = 2 * ∑ s, c s * i s := by
      rw [Finset.sum_congr rfl (fun s _ => mul_add (c s) _ _),Finset.sum_add_distrib,two_mul]
      congr 1
      calc
        (∑ s, c s * i (T s)) = ∑ s, c (T s) * i (T s) :=
          Finset.sum_congr rfl fun s _ => congrArg (· * i (T s)) (hrev s)
        _ = _ := Equiv.sum_comp (⟨T,T,inv,inv⟩ : Syndrome ≃ Syndrome) (fun s => c s*i s)
    _ ≤ _ := by
      rw [syndromeEventMass,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro s _
      change c s*i s ≤ rates.gamma0*(π s*i s)
      calc
        _ ≤ (π s*rates.gamma0)*i s :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (rates.rate_cap _ _) ((syndromeGibbsLaw wX wZ).weight_nonneg s))
            (by unfold i; split <;> norm_num)
        _ = _ := by ring

theorem native_gaugeActivity_le_uniform_bad_mass (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (rates : SingleFaceKMSRates (L := L)) (K : SyndromeSection hL)
    (bad : SingleFaceLabel L → Syndrome (L := L) → Prop) (q : ℝ)
    (support : ∀ s a, ¬ bad a s → ¬ bad a (updateSyndrome hL a s) → sectionIncrement hL K s a = 0)
    (mass : ∀ a, syndromeEventMass wX wZ (bad a) ≤ q) :
    gaugeActivity hL wX wZ rates.rate K ≤ 24*rates.gamma0*(L : ℝ)^4*q := by
  unfold gaugeActivity gaugeActivityRate
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _a : SingleFaceLabel L, 2*rates.gamma0*q := by
      apply Finset.sum_le_sum
      intro a _
      exact (gauge_label_activity_le hL wX wZ rates K a (bad a) (fun s => support s a)).trans
        (mul_le_mul_of_nonneg_left (mass a) (by positivity [rates.gamma0_pos]))
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,native_singleFaceLabel_card hL]
      push_cast
      ring

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.NativeProtectionActivity

-- P1 SOURCE PaperA.NativeProtectionFlux block
/-
module

public import PaperA.NativeProtectionStationary
public import PaperA.RelayNativeSystem
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-! A generator estimate for the gauge-coordinate change probability.
It uses the exact warm semigroup and retains the original labels. -/

@[expose] public section
namespace PaperA.CompletePauliLift
noncomputable section
open scoped BigOperators Classical Matrix Matrix.Norms.Operator
open Matrix PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.PauliQuotient PaperA.LogicalFiber PaperA.FiniteChainEvolution PaperA.Relay

variable {L : ℕ} [NeZero L]

def gaugeCoordinate (hL : 5 ≤ L) (K : SyndromeSection hL) (x : PauliClass L) : PauliClass L :=
  x - (K (syndrome hL x)).val

def gaugeChangeIndicator (hL : 5 ≤ L) (D K : SyndromeSection hL)
    (s : Syndrome (L := L)) (x : PauliClass L) : ℝ :=
  if gaugeCoordinate hL K x = gaugeCoordinate hL K (D s).val then 0 else 1

def gaugeActivityRate (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) (r : Rates L)
    (K : SyndromeSection hL) (s : Syndrome (L := L)) : ℝ :=
  ∑ a : SingleFaceLabel L, if sectionIncrement hL K s a = 0 then 0 else r a (bohrDrop hL wX wZ a s)

def gaugeActivity (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) (r : Rates L) (K : SyndromeSection hL) : ℝ :=
  ∑ s, syndromeGibbsWeight wX wZ s * gaugeActivityRate hL wX wZ r K s

theorem gaugeCoordinate_move_of_zero_increment (hL : 5 ≤ L) (K : SyndromeSection hL)
    (x : PauliClass L) (a : SingleFaceLabel L)
    (ha : sectionIncrement hL K (syndrome hL x) a = 0) :
    gaugeCoordinate hL K (move hL a x) = gaugeCoordinate hL K x := by
  have he : move hL a (K (syndrome hL x)).val = (K (updateSyndrome hL a (syndrome hL x))).val :=
    sub_eq_zero.mp (congrArg Subtype.val ha)
  unfold gaugeCoordinate
  rw [syndrome_move,← he]
  unfold move
  abel

theorem gaugeChangeIndicator_generator_le (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) (r : Rates L)
    (hr : ∀ a ω, 0 ≤ r a ω) (D K : SyndromeSection hL)
    (s : Syndrome (L := L)) (x : PauliClass L) :
    (generator hL wX wZ r *ᵥ gaugeChangeIndicator hL D K s) x ≤
      gaugeActivityRate hL wX wZ r K (syndrome hL x) := by
  rw [generator_mulVec,gaugeActivityRate]
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : sectionIncrement hL K (syndrome hL x) a = 0
  · rw [ite_eq_left ha, gaugeChangeIndicator, gaugeCoordinate_move_of_zero_increment hL K x a ha]
    simp [gaugeChangeIndicator]
  · rw [ite_eq_right ha]
    unfold rate
    refine (mul_le_mul_of_nonneg_left ?_ (hr a _)).trans_eq (mul_one _)
    unfold gaugeChangeIndicator
    split <;> split <;> norm_num

private theorem hasDerivAt_evolve_postgenerator {I : Type*} [Fintype I] [DecidableEq I]
    (Q : Matrix I I ℝ) (f : I → ℝ) (x : I) (t : ℝ) :
    HasDerivAt (fun s => evolve Q s f x) (evolve Q t (Q *ᵥ f) x) t := by
  let A : Matrix I I ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => (M *ᵥ f) x
        map_add' := by intro M N; simp [Matrix.add_mulVec]
        map_smul' := by intro c M; simp [Matrix.smul_mulVec] }
  have h := A.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' Q t)
  change HasDerivAt (fun s => evolve Q s f x) (((Q * NormedSpace.exp (t • Q)) *ᵥ f) x) t at h
  have hcomm : Commute Q (NormedSpace.exp (t • Q)) := ((Commute.refl Q).smul_right t).exp_right
  rwa [hcomm.eq,← Matrix.mulVec_mulVec] at h

theorem hasDerivAt_warmPairExpectation (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) (r : Rates L)
    (origin : Syndrome (L := L) → PauliClass L) (t : ℝ)
    (f : Syndrome (L := L) → PauliClass L → ℝ) :
    HasDerivAt (fun t => warmPairExpectation hL wX wZ r origin t f)
      (warmPairExpectation hL wX wZ r origin t (fun s => generator hL wX wZ r *ᵥ f s)) t := by
  unfold warmPairExpectation
  exact HasDerivAt.fun_sum fun s _ =>
    (hasDerivAt_evolve_postgenerator (generator hL wX wZ r) (f s) (origin s) t).const_mul
      (syndromeGibbsWeight wX wZ s)

theorem warm_gauge_change_le_time_activity (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) (r : Rates L)
    (hr : ∀ a ω, 0 ≤ r a ω) (hkms : ∀ a ω, r a (-ω) = Real.exp (-ω) * r a ω)
    (D K : SyndromeSection hL) (t : ℝ) (ht : 0 ≤ t) :
    warmPairExpectation hL wX wZ r (fun s => (D s).val) t (gaugeChangeIndicator hL D K) ≤
      t * gaugeActivity hL wX wZ r K := by
  let origin (s : Syndrome (L := L)) := (D s).val
  let F (t : ℝ) := warmPairExpectation hL wX wZ r origin t (gaugeChangeIndicator hL D K)
  let F' (u : ℝ) := warmPairExpectation hL wX wZ r origin u
    (fun s => generator hL wX wZ r *ᵥ gaugeChangeIndicator hL D K s)
  let J := gaugeActivity hL wX wZ r K
  let G := (fun u : ℝ => u*J) - F
  have hF (u : ℝ) : HasDerivAt F (F' u) u :=
    hasDerivAt_warmPairExpectation hL wX wZ r origin u (gaugeChangeIndicator hL D K)
  have hG (u : ℝ) : HasDerivAt G (J-F' u) u := by
    simpa only [G,id_eq,one_mul] using ((hasDerivAt_id u).mul_const J).sub (hF u)
  have derivative_le (u : ℝ) (hu : 0 ≤ u) : F' u ≤ J := by
    refine (warmPairExpectation_mono hL wX wZ r hr origin u hu
      (gaugeChangeIndicator_generator_le hL wX wZ r hr D K)).trans_eq ?_
    exact warmPairExpectation_final_syndrome hL wX wZ r hkms origin (fun s => (D s).property)
      u (gaugeActivityRate hL wX wZ r K)
  have hmon : MonotoneOn G (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun u _ => (hG u).continuousAt.continuousWithinAt
    · exact fun u _ => (hG u).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [(hG u).deriv]
      exact sub_nonneg.mpr (derivative_le u (interior_subset hu).1)
  have h0 : F 0 = 0 := by
    simp [F, warmPairExpectation, evolve_zero, gaugeChangeIndicator, origin]
  have h := hmon (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
  change 0*J - F 0 ≤ t*J - F t at h
  rw [h0,zero_mul,sub_zero] at h
  exact sub_nonneg.mp h

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.NativeProtectionFlux

-- P1 SOURCE PaperA.NativeProtectionIntegerComponent block
/-
module

public import PaperA.RelayIntegerFillingInTorusBox
public import PaperA.RelayBoxedEndpointGauge
public import PaperA.NativeProtectionR1BComponentBridge
public import PaperA.R1BFullAgreement

/-! The integer filling class of a raw decoder component has its original
syndrome. On a short component it equals the actual R1-B singleton
class, for either sector's choice of face order. -/

@[expose] public section
namespace PaperA.CompletePauliLift
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.Cubical.Grid PaperA.Components
open PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.StaticWinding
open PaperA.PauliQuotient PaperA.ThermalFrame PaperA.ThermalFrameBridge
open PaperA.Relay PaperA.Relay.Scan

variable {L : ℕ} [NeZero L]

def rootedIntegerFillingRepresentative (hL : 5 ≤ L) (A : Finset (Bond L))
    (hEven : even (graph L) (edgeBits A))
    (liftable : ∃ sheets, ConsistentBondLift A sheets) : TwoChain L := by
  let sheets := liftable.choose
  let ch := integerLiftChart_exists hL sheets
  let P := ch.choose
  have hP : 5 ≤ P := ch.choose_spec.1
  let : NeZero P := ⟨by omega⟩
  let chart : IntegerLiftChart sheets P := ch.choose_spec.2.2.some
  exact reduceTwoChain (integerLiftFilling hL hP chart liftable.choose_spec hEven)

theorem rootedIntegerFillingRepresentative_boundary (hL : 5 ≤ L) (A : Finset (Bond L))
    (hEven : even (graph L) (edgeBits A)) (liftable : ∃ sheets, ConsistentBondLift A sheets) :
    d 4 (rootedIntegerFillingRepresentative hL A hEven liftable).val = bondMaskChain A := by
  let : NeZero (integerLiftChart_exists hL liftable.choose).choose :=
    ⟨by have hp := (integerLiftChart_exists hL liftable.choose).choose_spec.1; omega⟩
  unfold rootedIntegerFillingRepresentative
  exact integerLiftFilling_projects_boundary _ _ (integerLiftChart_exists hL liftable.choose).choose_spec.2.1
    _ liftable.choose_spec hEven

theorem rootedIntegerFillingRepresentative_agrees_with_local (hL : 5 ≤ L) (A : Finset (Bond L))
    (hEven : even (graph L) (edgeBits A)) (liftable : ∃ sheets, ConsistentBondLift A sheets)
    (r : Vertex L) (reach : ∀ e ∈ A, Reach (graph L) A r ((graph L).src e))
    (B : Axis → Arc L) (inA : bondMaskChain A ∈ localChains B 1)
    (F : TwoChain L) (inF : F.val ∈ localChains B 2) (dF : d 4 F.val = bondMaskChain A) :
    sectorClass (rootedIntegerFillingRepresentative hL A hEven liftable) = sectorClass F := by
  let : NeZero (integerLiftChart_exists hL liftable.choose).choose :=
    ⟨by have hp := (integerLiftChart_exists hL liftable.choose).choose_spec.1; omega⟩
  unfold rootedIntegerFillingRepresentative
  exact integerLiftFilling_class_eq_of_torus_box _ _
    (integerLiftChart_exists hL liftable.choose).choose_spec.2.1
    _ liftable.choose_spec r reach hEven B inA F inF dF

theorem rawComponent_legal {s : EC L} (hs : FillableSector s) {C : Finset (Edge (Fin L))}
    (hC : C ∈ allParts meet s.support) : ∀ e ∈ C, legalEdge e := by
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hC
  exact fun e he => (fillable_sector_geometry hs).1 e (Finset.mem_filter.mp he).1

theorem rawComponent_bondEven {s : EC L} (hs : FillableSector s) {C : Finset (Edge (Fin L))}
    (hC : C ∈ allParts meet s.support) : even (graph L) (edgeBits (readBondSupport C)) :=
  (even_iff _).mpr (by
    rw [readBondSupport_eq_encoding C (rawComponent_legal hs hC)]
    exact component_closed s (fillable_sector_geometry hs).2 C hC)

abbrev RawComponentLiftable (C : Finset (Edge (Fin L))) : Prop :=
  ∃ sheets, ConsistentBondLift (readBondSupport C) sheets

def rawIntegerComponentClass (hL : 5 ≤ L) {s : EC L} (hs : FillableSector s)
    {C : Finset (Edge (Fin L))} (hC : C ∈ allParts meet s.support)
    (liftable : RawComponentLiftable C) : SectorClass L :=
  sectorClass (rootedIntegerFillingRepresentative hL (readBondSupport C)
    (rawComponent_bondEven hs hC) liftable)

theorem rawIntegerComponentClass_boundary (hL : 5 ≤ L) {s : EC L} (hs : FillableSector s)
    {C : Finset (Edge (Fin L))} (hC : C ∈ allParts meet s.support)
    (liftable : RawComponentLiftable C) :
    sectorBoundary hL (rawIntegerComponentClass hL hs hC liftable) = edgeChain C := by
  unfold rawIntegerComponentClass
  rw [sectorBoundary_of_bondMask_boundary hL _ (readBondSupport C)
    (rootedIntegerFillingRepresentative_boundary hL _ _ _),
    readBondSupport_eq_encoding C (rawComponent_legal hs hC)]

def legalFaceClass (hL : 5 ≤ L) (c : FC L)
    (legal : ∀ p ∈ c.support, legalFace p) : SectorClass L :=
  sectorClass (⟨recode faceKey c,recode_faces_grade hL c legal⟩ : TwoChain L)

theorem legalFaceClass_boundary (hL : 5 ≤ L) (c : FC L)
    (legal : ∀ p ∈ c.support, legalFace p) :
    sectorBoundary hL (legalFaceClass hL c legal) = boundary₂ c := by
  rw [legalFaceClass,sectorBoundary_class]
  change boundary₂ (faceCoordinates (recode faceKey c)) = _
  rw [physical_roundtrip hL legal]

theorem rawIntegerComponentClass_eq_localFill (hL : 5 ≤ L) {s : EC L} (hs : FillableSector s)
    {C : Finset (Edge (Fin L))} (hC : C ∈ allParts meet s.support)
    (liftable : RawComponentLiftable C)
    (B : ShortBox L) (cover : covers B C) (c : FC L)
    (hc : fillsInside B (edgeChain C) c) :
    rawIntegerComponentClass hL hs hC liftable = legalFaceClass hL c hc.1.1 := by
  obtain ⟨r,reach⟩ := raw_component_has_bond_root s hs C hC
  let A := readBondSupport C
  have enc : edgeEncoding (edgeBits A) = edgeChain C :=
    readBondSupport_eq_encoding C (rawComponent_legal hs hC)
  have inA : bondMaskChain A ∈ localChains B.arc 1 := by
    intro w hw
    change w ∈ ((edgeEncoding (edgeBits A)).mapDomain edgeKey).support at hw
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
    have hMem : e ∈ C := by
      rwa [edgeEncoding_support_map,readBondSupport_projects C (rawComponent_legal hs hC)] at he
    simpa [edgeKey] using word_local hL B {e.axis} e.shape
      (by simpa [legal,legalEdge] using rawComponent_legal hs hC e hMem) (cover e hMem)
  let F : TwoChain L := ⟨recode faceKey c,recode_faces_grade hL c hc.1.1⟩
  have inF : F.val ∈ localChains B.arc 2 := by
    intro w hw
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
    simpa [faceKey,p.ordered.ne] using word_local hL B {p.first,p.second} p.shape
      (by simpa [legal,legalFace] using hc.1.1 p hp) (hc.2 p hp)
  have dF : d 4 F.val = bondMaskChain A := by
    change d 4 (recode faceKey c) = recode edgeKey (edgeEncoding (edgeBits A))
    rw [d_faces c hc.1.1,hc.1.2,enc]
  exact rootedIntegerFillingRepresentative_agrees_with_local hL A _ liftable r reach B.arc inA F inF dF

theorem rawIntegerComponentClass_eq_short_singleton (hL : 5 ≤ L)
    (ord : LinearOrder (Face (Fin L))) {s : EC L} (hs : FillableSector s)
    {C : Finset (Edge (Fin L))} (hC : C ∈ allParts meet s.support)
    (liftable : RawComponentLiftable C) (short : C.card < L) :
    let hZero := (raw_component_liftable_null_and_small_box hL s hs C hC
      liftable.choose liftable.choose_spec).1
    let fill := r1bSingletonFill ord C
    let hFill := r1bSingletonFill_fills hL ord s hs hC hZero
    rawIntegerComponentClass hL hs hC liftable = legalFaceClass hL fill hFill.1 := by
  have hShort := (raw_component_liftable_null_and_small_box hL s hs C hC
    liftable.choose liftable.choose_spec).2 short
  obtain ⟨B,hB,_,hExact⟩ := r1bSingletonFill_exact_intrinsic hL ord hs hC hShort
  have hFill := ((hExact _).mp rfl).1
  exact rawIntegerComponentClass_eq_localFill hL hs hC liftable B hB _ hFill

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.NativeProtectionIntegerComponent

-- P1 SOURCE PaperA.NativeProtectionIntegerIncident block
/-
module

public import PaperA.NativeProtectionIntegerGaugeFormula

/-! Whole components away from the flipped face keep their edge lists.
Cancel their projected classes and identify the common nonliftable
residual, including components that meet the face at a vertex only. -/

@[expose] public section
namespace PaperA.CompletePauliLift
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.Cubical.Grid PaperA.Components
open PaperA.PauliQuotient PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.ThermalFrameBridge

variable {L : ℕ} [NeZero L]

def meetsFace (f : Face (Fin L)) (C : Finset (Edge (Fin L))) : Prop :=
  ∃ e ∈ C, contact f.shape e.shape

def faceIncidentRawComponents (s : EC L) (f : Face (Fin L)) : Finset (Finset (Edge (Fin L))) :=
  (allParts meet s.support).filter (meetsFace f)

def faceExteriorRawComponents (s : EC L) (f : Face (Fin L)) : Finset (Finset (Edge (Fin L))) :=
  (allParts meet s.support).filter (fun C => ¬ meetsFace f C)

private theorem boundary_contact (f : Face (Fin L)) {e : Edge (Fin L)}
    (he : e ∈ (boundaryFace f).support) : contact f.shape e.shape := by
  let v : Vertex L := fun i => (e.shape i).1
  have hv : corner e.shape v := fun _ => Or.inl rfl
  exact ⟨v,boundary_corners f he v hv,hv⟩

private theorem adjacent_boundary_contact (f : Face (Fin L)) {e x : Edge (Fin L)}
    (he : e ∈ (boundaryFace f).support) (adj : meet e x) : contact f.shape x.shape := by
  obtain ⟨v,ve,vx⟩ := adj
  exact ⟨v,boundary_corners f he v ve,vx⟩

private theorem rawConnected_mono {S T : Finset (Edge (Fin L))} (sub : S ⊆ T)
    {a b : Edge (Fin L)} (p : Connected meet S a b) : Connected meet T a b := by
  induction p with
  | rel a b h => exact .rel a b ⟨sub h.1,sub h.2.1,h.2.2⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

private theorem exterior_part_survives (f : Face (Fin L))
    (S T : Finset (Edge (Fin L)))
    (flip : ∀ e ∉ (boundaryFace f).support, e ∈ S ↔ e ∈ T)
    {C : Finset (Edge (Fin L))} (hC : C ∈ allParts meet S) (outside : ¬ meetsFace f C) :
    C ∈ allParts meet T := by
  have memT (e : Edge (Fin L)) (he : e ∈ C) : e ∈ T := by
    have hS : e ∈ S := by
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hC
      exact (Finset.mem_filter.mp he).1
    exact (flip e (fun hd => outside ⟨e,he,boundary_contact f hd⟩)).mp hS
  have step (x y : Edge (Fin L)) (hx : x ∈ C) (hy : y ∈ T) (adj : meet x y) : y ∈ C := by
    have hD : y ∉ (boundaryFace f).support := by
      intro hd
      have symm : meet y x := by obtain ⟨v,a,b⟩ := adj; exact ⟨v,b,a⟩
      exact outside ⟨x,hx,adjacent_boundary_contact f hd symm⟩
    have hyS := (flip y hD).mpr hy
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨hxS,p⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hyS,.trans _ _ _ p (.rel _ _ ⟨hxS,hyS,adj⟩)⟩
  have keep {a b : Edge (Fin L)} (p : Connected meet T a b) : a ∈ C ↔ b ∈ C := by
    induction p with
    | rel a b h =>
      have symm : meet b a := by obtain ⟨v,va,vb⟩ := h.2.2; exact ⟨v,vb,va⟩
      exact ⟨fun ha => step a b ha h.2.1 h.2.2,fun hb => step b a hb h.1 symm⟩
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  obtain ⟨a,ha,haC⟩ := Finset.mem_image.mp hC
  have amem : a ∈ C := haC ▸ Finset.mem_filter.mpr ⟨ha,.refl _⟩
  refine Finset.mem_image.mpr ⟨a,memT a amem,?_⟩
  apply Finset.ext
  intro b
  constructor
  · intro hb
    exact (keep (Finset.mem_filter.mp hb).2).mp amem
  · intro hb
    have hpath := (Finset.mem_filter.mp (haC.symm ▸ hb)).2
    exact Finset.mem_filter.mpr ⟨memT b hb,
      rawConnected_mono memT ((connected_restrict_to_part hC hpath).2 amem)⟩

theorem faceExteriorRawComponents_invariant (s : EC L) (f : Face (Fin L)) :
    faceExteriorRawComponents s f = faceExteriorRawComponents (s + boundaryFace f) f := by
  let t := s + boundaryFace f
  have flip (e : Edge (Fin L)) (h : e ∉ (boundaryFace f).support) : e ∈ s.support ↔ e ∈ t.support := by
    have hz := Finsupp.notMem_support_iff.mp h
    simp [t,Finsupp.mem_support_iff,hz]
  ext C
  simp only [faceExteriorRawComponents,Finset.mem_filter]
  exact ⟨fun hc => ⟨exterior_part_survives f _ _ flip hc.1 hc.2,hc.2⟩,
    fun hc => ⟨exterior_part_survives f _ _ (fun e he => (flip e he).symm) hc.1 hc.2,hc.2⟩⟩

theorem nonliftableRawResidual_eq_of_incident_liftable (s : EC L) (f : Face (Fin L))
    (old : ∀ C ∈ faceIncidentRawComponents s f, RawComponentLiftable C)
    (new : ∀ C ∈ faceIncidentRawComponents (s + boundaryFace f) f, RawComponentLiftable C) :
    nonliftableRawResidual s = nonliftableRawResidual (s + boundaryFace f) := by
  have expr (u : EC L) (valid : ∀ C ∈ faceIncidentRawComponents u f, RawComponentLiftable C) :
      nonliftableRawResidual u =
        componentGroupChain ((faceExteriorRawComponents u f).filter (fun C => ¬ RawComponentLiftable C)) := by
    unfold nonliftableRawResidual
    apply congrArg componentGroupChain
    ext C
    simp only [Finset.mem_sdiff,liftableRawComponents,faceExteriorRawComponents,Finset.mem_filter]
    constructor
    · rintro ⟨hC,h⟩
      refine ⟨⟨hC,?_⟩,fun hLift => h ⟨hC,hLift⟩⟩
      intro touch
      exact h ⟨hC,valid C (Finset.mem_filter.mpr ⟨hC,touch⟩)⟩
    · rintro ⟨⟨hC,_⟩,hn⟩
      exact ⟨hC,fun h => hn h.2⟩
  rw [expr s old,expr (s+boundaryFace f) new,faceExteriorRawComponents_invariant]

private theorem liftableRaw_sum_split (hL : 5 ≤ L) (s : EC L) (f : Face (Fin L))
    (valid : ∀ C ∈ faceIncidentRawComponents s f, RawComponentLiftable C) :
    (∑ C ∈ liftableRawComponents s, r1bIntegerComponentClass hL C) =
      (∑ C ∈ faceIncidentRawComponents s f, r1bIntegerComponentClass hL C) +
        ∑ C ∈ (faceExteriorRawComponents s f).filter RawComponentLiftable,
          r1bIntegerComponentClass hL C := by
  classical
  conv_lhs =>
    rw [← Finset.sum_filter_add_sum_filter_not (liftableRawComponents s) (meetsFace f)
      (r1bIntegerComponentClass hL)]
  congr 1
  · congr 1
    ext C
    simp only [liftableRawComponents,faceIncidentRawComponents,Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,
      fun h => ⟨⟨h.1,valid C (Finset.mem_filter.mpr h)⟩,h.2⟩⟩
  · congr 1
    ext C
    simp only [liftableRawComponents,faceExteriorRawComponents,Finset.mem_filter]
    tauto

theorem r1bIntegerClass_cancel_exterior (hL : 5 ≤ L) (s : EC L) (f : Face (Fin L))
    (old : ∀ C ∈ faceIncidentRawComponents s f, RawComponentLiftable C)
    (new : ∀ C ∈ faceIncidentRawComponents (s+boundaryFace f) f, RawComponentLiftable C) :
    (∑ C ∈ liftableRawComponents s, r1bIntegerComponentClass hL C) +
        (∑ C ∈ liftableRawComponents (s+boundaryFace f), r1bIntegerComponentClass hL C) =
      (∑ C ∈ faceIncidentRawComponents s f, r1bIntegerComponentClass hL C) +
        (∑ C ∈ faceIncidentRawComponents (s+boundaryFace f) f, r1bIntegerComponentClass hL C) := by
  rw [liftableRaw_sum_split hL s f old,liftableRaw_sum_split hL _ f new,
    faceExteriorRawComponents_invariant,add_add_add_comm,ZModModule.add_self,add_zero]

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.NativeProtectionIntegerIncident

-- P1 SOURCE PaperA.NativeXiPaperCertificate block
/-
module

public import PaperA.NativeOrderedPhaseMemory

/-! The two Appendix B correlation-length claims for the actual
homogeneous Davies channel, with the original coupling parameters. -/

@[expose] public section
namespace PaperA.Ising.Xi
noncomputable section

open scoped ENNReal Topology
open Filter PaperA.Cubical PaperA.FK.Torus PaperA.LowTemperature PaperA.Targets
open PaperA.GibbsRegional

theorem native_xi_positive_tanh {K : ℝ} (hK : 0 < K) : 0 < Real.tanh K := by
  rw [Real.tanh_eq]
  exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith)))
    (add_pos (Real.exp_pos _) (Real.exp_pos _))

def nativeXiPaperPenalty (K : ℝ) : ℝ := -Real.log (Real.tanh K)

theorem nativeXiPaperPenalty_pos {K : ℝ} (hK : 0 < K) : 0 < nativeXiPaperPenalty K :=
  neg_pos.mpr (Real.log_neg (native_xi_positive_tanh hK) (Real.tanh_lt_one K))

theorem nativeXiPaperPenalty_activity {K : ℝ} (hK : 0 < K) :
    Real.exp (-nativeXiPaperPenalty K) = Real.tanh K := by
  rw [nativeXiPaperPenalty, neg_neg, Real.exp_log (native_xi_positive_tanh hK)]

theorem native_xi_paper_activity_lower {K₀ K : ℝ} (hK₀ : 0 < K₀) (hKK : K₀ ≤ K) :
    Real.tanh K₀ ≤ Real.exp (-nativeXiPaperPenalty K) := by
  have hK := hK₀.trans_le hKK
  rw [nativeXiPaperPenalty_activity hK]
  have low : Real.tanh K₀ ∈ Set.Ioo (-1 : ℝ) 1 :=
    ⟨by linarith [native_xi_positive_tanh hK₀], Real.tanh_lt_one _⟩
  have high : Real.tanh K ∈ Set.Ioo (-1 : ℝ) 1 :=
    ⟨by linarith [native_xi_positive_tanh hK], Real.tanh_lt_one _⟩
  apply (Real.artanh_le_artanh_iff low high).mp
  simpa only [Real.artanh_tanh] using hKK

theorem native_xi_paper_subcritical_penalty {K : ℝ} (hK : 0 < K) (cold : K < plusCriticalCoupling) :
    Real.artanh (Real.exp (-nativeXiPaperPenalty K)) < plusCriticalCoupling := by
  rw [nativeXiPaperPenalty_activity hK, Real.artanh_tanh]
  exact cold

def nativeXiPaperLength {K : ℝ} (hK : 0 < K) (cold : K < plusCriticalCoupling) : ℝ :=
  nativeCorrelationLength (nativeXiPaperPenalty_pos hK)
    (regional_ordered_decay (nativeXiPaperPenalty_pos hK) (native_xi_paper_subcritical_penalty hK cold))

/-- The selected length is the reciprocal of the limiting axial logarithmic
decay rate of the infinite-volume free Ising correlation. -/
theorem native_xi_paper_axial_limit {K : ℝ} (hK : 0 < K) (cold : K < plusCriticalCoupling) :
    0 < nativeXiPaperLength hK cold ∧
      Tendsto (fun n : ℕ =>
        -Real.log (freeLimitCorrelation (Real.tanh K) (latticeAxisPoint (0 : Axis) (n : ℤ))) /
          (n : ℝ)) atTop (𝓝 (nativeXiPaperLength hK cold)⁻¹) := by
  let w := nativeXiPaperPenalty K
  let D := canonicalFreeIsingLimit (Real.exp_pos (-w))
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (nativeXiPaperPenalty_pos hK).le))
    (regional_ordered_decay (nativeXiPaperPenalty_pos hK) (native_xi_paper_subcritical_penalty hK cold))
  refine ⟨D.correlationLength_pos, ?_⟩
  have limit := D.axisCost_div_tendsto
  change Tendsto (fun n : ℕ =>
    -Real.log (freeLimitCorrelation (Real.exp (-w)) (latticeAxisPoint (0 : Axis) (n : ℤ))) /
      (n : ℝ)) atTop (𝓝 (nativeXiPaperLength hK cold)⁻¹) at limit
  simpa only [w, nativeXiPaperPenalty_activity hK] using limit

def nativeXiPaperCrossing {K₀ K : ℝ} (hK₀ : 0 < K₀) (hKK : K₀ ≤ K)
    (cold : K < plusCriticalCoupling) :
    FirstCrossing (nativeXiPaperLength (hK₀.trans_le hKK) cold) (Real.tanh K₀)
      (cubeCoefficient (Real.exp (-nativeXiPaperPenalty K))) :=
  nativeFirstCrossing (nativeXiPaperPenalty_pos (hK₀.trans_le hKK))
    (native_xi_positive_tanh hK₀) (native_xi_paper_activity_lower hK₀ hKK)
    (regional_ordered_decay (nativeXiPaperPenalty_pos (hK₀.trans_le hKK))
      (native_xi_paper_subcritical_penalty (hK₀.trans_le hKK) cold))

/-- The selected radius is minimal in the manuscript's range. The cost
parameters use the actual free-cube coefficient at that radius. -/
theorem native_xi_paper_certificate_costs {K₀ K : ℝ} (hK₀ : 0 < K₀) (hKK : K₀ ≤ K)
    (cold : K < plusCriticalCoupling) :
    let ξ := nativeXiPaperLength (hK₀.trans_le hKK) cold
    let C := nativeXiPaperCrossing hK₀ hKK cold
    let r := C.radius
    let R := radiusParameter r
    let α := cubeCoefficient (Real.tanh K) r
    let lam := isingDecay α R
    r ≤ radiusLimit ξ ∧
    (∀ m < r, 1 / 2 < cubeCoefficient (Real.tanh K) m) ∧
    Real.tanh K₀ / 2 ≤ α ∧ α ≤ 1 / 2 ∧
    (∀ z : LatticeVertex, InFreeCube r z → ∑ i : Axis, (z i).natAbs ≤ R - 1) ∧
    (R : ℝ) ≤ 136 * scale ξ ∧ (startingSize r : ℝ) ≤ 550 * scale ξ ∧
    Real.log 2 / (136 * scale ξ) ≤ lam ∧ lam ≤ Real.log (2 / Real.tanh K₀) / (R : ℝ) ∧
    memoryRate ξ ≤ lam / 8 ∧ Torus.orderedConstant α lam ≤ constant (Real.tanh K₀) * scale ξ^3 := by
  intro ξ C r R α lam
  have hK := hK₀.trans_le hKK
  have hξ : 0 < ξ := (native_xi_paper_axial_limit hK cold).1
  have hα : cubeCoefficient (Real.exp (-nativeXiPaperPenalty K)) C.radius = α :=
    congrArg (fun x => cubeCoefficient x C.radius) (nativeXiPaperPenalty_activity hK)
  have hlam : isingDecay (cubeCoefficient (Real.exp (-nativeXiPaperPenalty K)) C.radius)
      (radiusParameter C.radius) = lam := congrArg (fun x => isingDecay x R) hα
  obtain ⟨low, high⟩ := first_crossing_decay_bounds hξ (native_xi_positive_tanh hK₀) C
  have prefactor := first_crossing_prefactor_bound hξ (native_xi_positive_tanh hK₀) C
  rw [hlam] at low high prefactor
  rw [hα] at prefactor
  have cLower : memoryRate ξ ≤ lam / 8 := by
    unfold memoryRate
    have eq : Real.log 2 / (136 * scale ξ) / 8 = Real.log 2 / (1088 * scale ξ) := by ring
    rw [← eq]
    exact div_le_div_of_nonneg_right low (by norm_num)
  refine ⟨C.radius_le, ?_, hα ▸ C.alpha_low, hα ▸ C.alpha_high, ?_, C.R_bound, C.L_bound,
    low, high, cLower, prefactor⟩
  · intro m hm
    simpa only [nativeXiPaperPenalty_activity hK] using C.first m hm
  · intro z hz
    have bounded : (∑ i : Axis, (z i).natAbs) ≤ ∑ _i : Axis, r := by
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨hl,hh⟩ := hz i
      omega
    simpa [R, radiusParameter, Axis] using bounded

variable {L : ℕ} [NeZero L]

theorem native_xi_paper_certificate_errors (hL : 5 ≤ L) (F : NativeLowTemperatureData hL)
    {K₀ K : ℝ} (hK₀ : 0 < K₀) (hKK : K₀ ≤ K) (cold : K < plusCriticalCoupling)
    (size : startingSize (nativeXiPaperCrossing hK₀ hKK cold).radius ≤ L) (t : ℝ) (ht : 0 ≤ t) :
    let w := nativeXiPaperPenalty K
    let C := nativeXiPaperCrossing hK₀ hKK cold
    let α := cubeCoefficient (Real.tanh K) C.radius
    let lam := isingDecay α (radiusParameter C.radius)
    max (nativeXiPhysicalError hL F w t) (nativeLowTemperatureError hL F w .prescribed t) ≤
      min 2 (Torus.orderedConstant α lam * F.rates.gamma0 * t * (L : ℝ)^8 *
        Real.exp (-(lam * (L : ℝ) / 8))) := by
  intro w C α lam
  have B := (native_ordered_cube_error hL F (native_xi_positive_tanh hK₀)
    (nativeXiPaperPenalty_pos (hK₀.trans_le hKK)).le C size (fun _ => w) (fun _ => w)
    (fun _ => le_rfl) (fun _ => le_rfl) t ht).2
  change max (nativeXiPhysicalError hL F w t) (nativeLowTemperatureError hL F w .prescribed t) ≤
    min 2 (Torus.orderedConstant (cubeCoefficient (Real.exp (-w)) C.radius)
      (isingDecay (cubeCoefficient (Real.exp (-w)) C.radius) (radiusParameter C.radius)) *
      F.rates.gamma0 * t * (L : ℝ)^8 *
      Real.exp (-(isingDecay (cubeCoefficient (Real.exp (-w)) C.radius) (radiusParameter C.radius) *
        (L : ℝ) / 8))) at B
  simpa only [w, nativeXiPaperPenalty_activity (hK₀.trans_le hKK)] using B

theorem native_xi_paper_cold_lower_certificate (hL : 5 ≤ L) (F : NativeLowTemperatureData hL)
    {K₀ K ε : ℝ} (hK₀ : 0 < K₀) (hKK : K₀ ≤ K) (cold : K < plusCriticalCoupling) (hε : 0 < ε)
    (size : startingSize (nativeXiPaperCrossing hK₀ hKK cold).radius ≤ L) :
    let ξ := nativeXiPaperLength (hK₀.trans_le hKK) cold
    let w := nativeXiPaperPenalty K
    ENNReal.ofReal (ε / (constant (Real.tanh K₀) * F.rates.gamma0 * scale ξ^3 * (L : ℝ)^8) *
      Real.exp (memoryRate ξ * (L : ℝ))) ≤
        lifetime (nativeLowTemperatureError hL F w .prescribed) ε := by
  exact native_xi_prescribed_lifetime_of_ordered_coupling_and_bad_mass hL F
    (nativeXiPaperPenalty_pos (hK₀.trans_le hKK)) (native_xi_paper_subcritical_penalty (hK₀.trans_le hKK) cold)
    (native_xi_positive_tanh hK₀) (native_xi_paper_activity_lower hK₀ hKK) hε size
    (native_ordered_thermal_interface hL F (fun _ => nativeXiPaperPenalty K)
      (fun _ => nativeXiPaperPenalty K))

end
end PaperA.Ising.Xi
-/
-- P1 END PaperA.NativeXiPaperCertificate

-- P1 SOURCE PaperA.R1BComponentRemoval block
/-
module

public import PaperA.R1BFullCorrection

/-! Removing any collection of whole zero-winding components preserves
the nonzero-winding queue and all of its deterministic filling choices. -/

@[expose] public section
namespace PaperA.ThermalFrameBridge
noncomputable section
open scoped BigOperators Classical
open PaperA.Cubical PaperA.Cubical.Grid PaperA.Components PaperA.ThermalFrame

variable {L : ℕ} [NeZero L]

private theorem part_subset {S : Finset (Edge (Fin L))} {C : Finset (Edge (Fin L))}
    (hC : C ∈ allParts meet S) : C ⊆ S := by
  obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hC
  exact Finset.filter_subset _ _

private theorem part_nonempty {S C : Finset (Edge (Fin L))}
    (hC : C ∈ allParts meet S) : C.Nonempty := by
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hC
  exact ⟨e,Finset.mem_filter.mpr ⟨he,.refl _⟩⟩

private theorem mem_part_of_connected {S C : Finset (Edge (Fin L))}
    (hC : C ∈ allParts meet S) {a b : Edge (Fin L)} (ha : a ∈ C) (hb : b ∈ S)
    (path : Connected meet S a b) : b ∈ C := by
  obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hC
  exact Finset.mem_filter.mpr ⟨hb,.trans _ _ _ (Finset.mem_filter.mp ha).2 path⟩

private theorem connected_mono {S T : Finset (Edge (Fin L))} (sub : S ⊆ T)
    {a b : Edge (Fin L)} (path : Connected meet S a b) : Connected meet T a b := by
  induction path with
  | rel x y h => exact .rel _ _ ⟨sub h.1,sub h.2.1,h.2.2⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

theorem connected_restrict_to_part {S C : Finset (Edge (Fin L))}
    (hC : C ∈ allParts meet S) {a b : Edge (Fin L)} (path : Connected meet S a b) :
    (a ∈ C ↔ b ∈ C) ∧ (a ∈ C → Connected meet C a b) := by
  induction path with
  | rel x y h =>
    let step : Connected meet S x y := .rel _ _ h
    have rhs (hx : x ∈ C) := mem_part_of_connected hC hx h.2.1 step
    have lhs (hy : y ∈ C) := mem_part_of_connected hC hy h.1 (.symm _ _ step)
    exact ⟨⟨rhs,lhs⟩,fun hx => .rel _ _ ⟨hx,rhs hx,h.2.2⟩⟩
  | refl => exact ⟨Iff.rfl,fun _ => .refl _⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm,fun h => .symm _ _ (ih.2 (ih.1.mpr h))⟩
  | trans _ _ _ _ _ ih₁ ih₂ =>
    exact ⟨ih₁.1.trans ih₂.1,fun h => .trans _ _ _ (ih₁.2 h) (ih₂.2 (ih₁.1.mp h))⟩

private theorem old_parts_disjoint {S : Finset (Edge (Fin L))}
    {C D : Finset (Edge (Fin L))} (hC : C ∈ allParts meet S) (hD : D ∈ allParts meet S)
    (hne : C ≠ D) : Disjoint C D := by
  apply Finset.disjoint_left.mpr
  intro e heC heD
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hC
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hD
  exact hne ((same_part meet (Finset.mem_filter.mp heC).2).trans
    (same_part meet (Finset.mem_filter.mp heD).2).symm)

theorem componentGroupChain_eq_union {S : Finset (Edge (Fin L))}
    {G : Finset (Finset (Edge (Fin L)))} (sub : G ⊆ allParts meet S) :
    componentGroupChain G = edgeChain (G.biUnion id) := by
  unfold componentGroupChain edgeChain
  symm
  apply Finset.sum_biUnion
  intro C hC D hD hne
  exact old_parts_disjoint (sub hC) (sub hD) hne

private theorem edgeChain_support_eq (S : Finset (Edge (Fin L))) : (edgeChain S).support = S := by
  ext e
  rw [Finsupp.mem_support_iff]
  have he : edgeChain S e = if e ∈ S then 1 else 0 := by
    rw [edgeChain,Finsupp.finsetSum_apply]
    simp only [atom,Finsupp.single_apply,Finset.sum_ite_eq']
  rw [he]
  split <;> simp_all

theorem componentGroupChain_parts {S : Finset (Edge (Fin L))}
    {G : Finset (Finset (Edge (Fin L)))} (sub : G ⊆ allParts meet S) :
    allParts meet (componentGroupChain G).support = G := by
  rw [componentGroupChain_eq_union sub,edgeChain_support_eq]
  let U := G.biUnion id
  have hU : U ⊆ S := by
    intro e he
    obtain ⟨C,hC,heC⟩ := Finset.mem_biUnion.mp he
    exact part_subset (sub hC) heC
  have part_eq (C : Finset (Edge (Fin L))) (hC : C ∈ G)
      (e : Edge (Fin L)) (he : e ∈ C) : part meet U e = C := by
    have hcU : C ⊆ U := fun f hf => Finset.mem_biUnion.mpr ⟨C,hC,hf⟩
    ext f
    constructor
    · intro hf
      obtain ⟨hfU,path⟩ := Finset.mem_filter.mp hf
      exact mem_part_of_connected (sub hC) he (hU hfU) (connected_mono hU path)
    · intro hf
      obtain ⟨a,_,hA⟩ := Finset.mem_image.mp (sub hC)
      have he' : e ∈ part meet S a := hA.symm ▸ he
      have hf' : f ∈ part meet S a := hA.symm ▸ hf
      have path : Connected meet S e f := .trans _ _ _
        (.symm _ _ (Finset.mem_filter.mp he').2) (Finset.mem_filter.mp hf').2
      have hpath := (connected_restrict_to_part (sub hC) path).2 he
      exact Finset.mem_filter.mpr ⟨hcU hf,connected_mono hcU hpath⟩
  ext C
  constructor
  · intro hC
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨D,hD,heD⟩ := Finset.mem_biUnion.mp he
    rw [part_eq D hD e heD]
    exact hD
  · intro hC
    obtain ⟨e,he⟩ := part_nonempty (sub hC)
    exact Finset.mem_image.mpr ⟨e,Finset.mem_biUnion.mpr ⟨C,hC,he⟩,part_eq C hC e he⟩

private theorem group_choice_eq_of_remaining_eq (edgeOrd : LinearOrder (Edge (Fin L)))
    (s t : EC L) (hs : FillableSector s) (ht : FillableSector t)
    (eq : r1bRemainingComponents s = r1bRemainingComponents t) :
    r1bNonzeroGroups edgeOrd s hs = r1bNonzeroGroups edgeOrd t ht := by
  letI : LinearOrder (Finset (Edge (Fin L))) := componentOrder edgeOrd
  letI : Fintype (Finset (Edge (Fin L))) := Fintype.ofFinite _
  unfold r1bNonzeroGroups
  have congrGroups {A B : Finset (Finset (Edge (Fin L)))} (h : A = B)
      (ha : groupWinding componentWindingVector A=0) (hb : groupWinding componentWindingVector B=0) :
      minimumZeroGroups componentWindingVector A ha = minimumZeroGroups componentWindingVector B hb := by
    subst B
    rfl
  exact congrGroups eq _ _

/-- Removing zero-winding singletons leaves a fillable residual and
the original correction splits across the removed singleton fillings. -/
theorem r1bFullCorrection_remove_zero_components (hL : 5 ≤ L)
    (edgeOrd : LinearOrder (Edge (Fin L))) (ord : LinearOrder (Face (Fin L)))
    (s : EC L) (hs : FillableSector s) (U : Finset (Finset (Edge (Fin L))))
    (sub : U ⊆ (allParts meet s.support).filter componentZeroWinding) :
    ∃ ht : FillableSector (componentGroupChain ((allParts meet s.support) \ U)),
      r1bFullSectorCorrection edgeOrd ord s hs =
        r1bFullSectorCorrection edgeOrd ord (componentGroupChain ((allParts meet s.support) \ U)) ht +
          ∑ C ∈ U, r1bSingletonFill ord C := by
  let T := allParts meet s.support
  let Z := T.filter componentZeroWinding
  let V := T \ U
  let t := componentGroupChain V
  have hUT : U ⊆ T := sub.trans (Finset.filter_subset _ _)
  have hz : groupWinding componentWindingVector U = 0 :=
    Finset.sum_eq_zero fun C hC => (componentWindingVector_eq_zero_iff C).mpr (Finset.mem_filter.mp (sub hC)).2
  have hTotal : groupWinding componentWindingVector T = 0 := by
    have hChain : componentGroupChain T = s := (sum_parts meet s.support atom).trans (support_edgeChain s)
    rw [← winding_componentGroupChain,hChain]
    obtain ⟨c,_,rfl⟩ := hs
    funext j
    exact winding_boundary j c
  have hv : groupWinding componentWindingVector V = 0 := by
    have h := Finset.sum_sdiff (f := componentWindingVector) hUT
    change groupWinding componentWindingVector V + groupWinding componentWindingVector U =
      groupWinding componentWindingVector T at h
    rwa [hz,hTotal,add_zero] at h
  have ht : FillableSector t := componentGroup_fillable hL s hs V Finset.sdiff_subset hv
  have hParts : allParts meet t.support = V := componentGroupChain_parts Finset.sdiff_subset
  have hRemain : r1bRemainingComponents s = r1bRemainingComponents t := by
    unfold r1bRemainingComponents
    rw [hParts]
    ext C
    simp only [V,T,Finset.mem_filter,Finset.mem_sdiff]
    exact ⟨fun h => ⟨⟨h.1,fun hU => h.2 (Finset.mem_filter.mp (sub hU)).2⟩,h.2⟩,
      fun h => ⟨h.1.1,h.2⟩⟩
  have hGroups := group_choice_eq_of_remaining_eq edgeOrd s t hs ht hRemain
  have hSingletons : V.filter componentZeroWinding = Z \ U := by
    ext C
    simp only [V,Z,Finset.mem_filter,Finset.mem_sdiff]
    tauto
  refine ⟨ht,?_⟩
  change r1bFullSectorCorrection edgeOrd ord s hs =
    r1bFullSectorCorrection edgeOrd ord t ht + ∑ C ∈ U, r1bSingletonFill ord C
  unfold r1bFullSectorCorrection
  rw [hParts,hGroups,hSingletons,← Finset.sum_sdiff (f := r1bSingletonFill ord) sub]
  ac_rfl

end
end PaperA.ThermalFrameBridge
-/
-- P1 END PaperA.R1BComponentRemoval

-- P1 SOURCE PaperA.RelayFixedSlotDensity block
/-
module

public import PaperA.RelaySlotPartnerMass

/-! Conditional densities for the actual exchange itinerary, including
both endpoints, interior boundaries and all three scan stages. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Cubical PaperA.FiniteBadEvents
open PaperA.Relay.Current PaperA.Relay.Marked PaperA.Relay.Exchange PaperA.Relay.Density

variable {L : ℕ} [NeZero L]

def Lane.conditionedFirstMass (lane : Lane L) (x : ℝ) (τ : ℕ)
    (T : LaneTuple lane → LaneTuple lane) (s : Finset (Bond L)) : ℝ :=
  eventMass (tupleLaw x) (fun t => lane.densityDomain τ t ∧ (T t).1 = s) /
    eventMass (tupleLaw x) (lane.densityDomain τ)

theorem Lane.conditioned_first_bound (lane : Lane L) (x : ℝ) (hx : 0 ≤ x) (τ : ℕ)
    (T : LaneTuple lane → LaneTuple lane) (inj : Function.Injective T) {κ : ℝ} (hκ : 0 ≤ κ)
    (weight : ∀ t, lane.densityDomain τ t → tupleLaw x t ≤ κ * tupleLaw x (T t))
    (allowed : Fin (lane.M + 2) → Finset (Bond L) → Prop)
    (types : ∀ t, lane.densityDomain τ t → ∀ j, allowed j ((T t).2 j))
    (norm : 0 < eventMass (tupleLaw x) (lane.densityDomain τ)) (s : Finset (Bond L)) :
    lane.conditionedFirstMass x τ T s ≤
      (κ * (∏ j, eventMass (sectorLaw L x) (allowed j)) /
        eventMass (tupleLaw x) (lane.densityDomain τ)) * sectorLaw L x s := by
  let μ := sectorLaw L x
  exact conditioned_marginal_le (tupleLaw x) (lane.densityDomain τ) T s μ (fun _ => μ)
    (sectorLaw_nonneg L hx) (fun _ => sectorLaw_nonneg L hx) allowed κ hκ norm inj weight
    (fun t d _ j => types t d j)

set_option maxHeartbeats 850000 in
theorem Lane.scan_density (lane : Lane L) (hL : 5 ≤ L) {τ : ℕ}
    (cut : 4 * τ + 2 < L) (gap : τ + 2 < 3 * lane.b) {w C : ℝ} (hw : 0 < w)
    (i : Fin (lane.M + 2)) {budget : ℕ} {mask : Finset (Bond L) → Finset (Bond L)}
    (scan : ScanPrefix lane τ i budget mask) (s : Finset (Bond L))
    (norm : 0 < eventMass (tupleLaw (Real.exp (-w))) (lane.densityDomain τ))
    (conditioning : eventMass (tupleLaw (Real.exp (-w))) (lane.typeAt 0) ≤
      C * eventMass (tupleLaw (Real.exp (-w))) (lane.densityDomain τ))
    (pos : 0 < lane.stageDenominator (Real.exp (-w)) i) :
    let x := Real.exp (-w)
    lane.conditionedFirstMass x τ (lane.scanAt i mask) s ≤
      (C * Real.exp (2 * w * budget) * lane.scanActiveMass x i / lane.stageDenominator x i) *
        sectorLaw L x s := by
  intro x
  let κ := Real.exp (2 * w * budget)
  let active := lane.scanActiveMass x i
  let denom := lane.stageDenominator x i
  let Z := eventMass (tupleLaw x) (lane.densityDomain τ)
  let P := eventMass (tupleLaw x) (lane.typeAt 0)
  have hx : 0 ≤ x := (Real.exp_pos _).le
  have cap := lane.conditioned_first_bound x hx τ (lane.scanAt i mask) (lane.scanAt_injective i mask)
    (hκ := (Real.exp_pos _).le) (fun _ d => lane.scanAt_weight hL cut gap hw i scan d)
    (lane.scanPartnerType i) (fun _ d j => lane.scanAt_partner_type hL cut gap i j scan d) norm s
  rw [lane.scan_partner_product x hx i] at cap
  have denom_pos : 0 < denom := pos
  have paid : κ * (active * lane.inactiveMass x i) = (κ * active / denom) * P := by
    rw [show P = denom * lane.inactiveMass x i from lane_initial_mass_eq_stage_denominator lane hL x hx i]
    calc
      _ = ((κ * active / denom) * denom) * lane.inactiveMass x i := by
        rw [div_mul_cancel₀ _ denom_pos.ne', mul_assoc]
      _ = _ := mul_assoc _ _ _
  have ratio := cancel_partner_mass (Z := Z) norm
    (factor := κ * active / denom)
    (div_nonneg (mul_nonneg (Real.exp_pos _).le (lane.scanActiveMass_nonneg hx i)) pos.le)
    conditioning paid.le
  apply cap.trans
  apply mul_le_mul_of_nonneg_right _ (sectorLaw_nonneg L hx s)
  calc
    _ ≤ C * (κ * active / denom) := ratio
    _ = _ := by ring

theorem Lane.boundary_density (lane : Lane L) (hL : 5 ≤ L) {τ : ℕ}
    (cut : 4 * τ + 2 < L) (gap : τ + 2 < 3 * lane.b) {x C : ℝ} (hx : 0 ≤ x)
    (n : ℕ) (bound : n ≤ lane.M + 2) (s : Finset (Bond L))
    (norm : 0 < eventMass (tupleLaw x) (lane.densityDomain τ))
    (conditioning : eventMass (tupleLaw x) (lane.typeAt 0) ≤
      C * eventMass (tupleLaw x) (lane.densityDomain τ))
    (pn : 0 < lane.nucleationMass x) :
    lane.conditionedFirstMass x τ (lane.run n) s ≤
      (if n = 0 ∨ n = lane.M + 2 then C else C / lane.nucleationMass x) * sectorLaw L x s := by
  have cap := lane.conditioned_first_bound x hx τ (lane.run n)
    (runExchanges_injective lane.partner lane.activeTubes n) (κ := 1) (by norm_num)
    (fun _ d => by rw [(lane.density_prefix hL cut gap x d n bound).2.2,one_mul])
    (lane.partnerTypeAt n) (fun _ d j => (lane.density_prefix hL cut gap x d n bound).2.1.2 j)
    norm s
  change _ ≤ (1 * lane.boundaryPartnerMass x n / _) * sectorLaw L x s at cap
  rw [one_mul] at cap
  apply cap.trans
  apply mul_le_mul_of_nonneg_right _ (sectorLaw_nonneg L hx s)
  by_cases ends : n = 0 ∨ n = lane.M + 2
  · rw [ite_eq_left ends,lane.boundary_partner_mass_at_endpoints hL x hx ends]
    exact (div_le_iff₀ norm).mpr conditioning
  · rw [ite_eq_right ends]
    have bounds := not_or.mp ends
    have factors := lane.boundary_partner_mass_interior hL x hx (by omega : 0 < n) (by omega)
    have paid : lane.boundaryPartnerMass x n =
        (1 / lane.nucleationMass x) * eventMass (tupleLaw x) (lane.typeAt 0) := by
      rw [← factors]
      field_simp [pn.ne']
    have ratio := cancel_partner_mass norm (div_nonneg (by norm_num) pn.le) conditioning paid.le
    exact ratio.trans_eq (by ring)

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayFixedSlotDensity

-- P1 SOURCE PaperA.RelayGoodEndpoints block
/-
module

public import PaperA.RelayLaneProtocol
public import PaperA.RelayLaneScale

/-! The nucleation cavity and the terminal diameter test both place the
physical endpoint components below the same edge bound. -/

@[expose] public section
namespace PaperA.Relay.Tube
open scoped Classical
open PaperA.FK PaperA.FK.Torus PaperA.Relay.Current PaperA.Relay.Marked PaperA.Relay.Exchange

variable {L : ℕ} [NeZero L]

theorem lane_good_endpoint_components_le (lane : Lane L) (hL : 5 ≤ L) {τ : ℕ}
    (room : 2 * τ < L) (budget : boxEdgeBound τ ≤ lane.b) (t : LaneTuple lane)
    (good : ∀ i, lane.goodAt τ i (lane.run i.val t))
    (terminal : ¬Large (graph L) supDistance (τ + 1) (lane.run (lane.M + 2) t).1) :
    (∀ C, Whole (graph L) t.1 C → C.card ≤ lane.b) ∧
      ∀ C, Whole (graph L) (lane.run (lane.M + 2) t).1 C → C.card ≤ lane.b := by
  let first : Fin (lane.M + 2) := ⟨0,by omega⟩
  have atZero : lane.goodPairAt τ 0 (t.1,t.2 first) := good first
  simp only [Lane.goodPairAt,ite_true] at atZero
  obtain ⟨_,_,test⟩ := atZero
  have left := test.left
  change ¬Large (graph L) supDistance (τ + 1) (t.1 \ ∅) at left
  have initial : ¬Large (graph L) supDistance (τ + 1) t.1 := by
    simpa only [Finset.sdiff_empty] using left
  exact ⟨fun C h => (component_edges_le_of_small hL room h initial).trans budget,
    fun C h => (component_edges_le_of_small hL room h terminal).trans budget⟩

end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayGoodEndpoints

-- P1 SOURCE PaperA.RelayLaneProtocol block
/-
module

public import PaperA.RelayPrefixTransport

/-! The concrete nucleation–relay–closure sequence supplies the pre-exchange
type classes in the first-failure estimate. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical
open PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Cubical PaperA.FiniteBadEvents
open PaperA.Relay.Marked PaperA.Relay.Exchange PaperA.Relay.Density

variable {L : ℕ} [NeZero L]

def Lane.nucleationType (lane : Lane L) : Finset (Bond L) → Prop :=
  PairType lane.parked (lane.moving 0) lane.class

def Lane.relayType (lane : Lane L) (m : ℕ) : Finset (Bond L) → Prop :=
  SpectatorType lane.f lane.a lane.rho (lane.moving m) lane.class

def Lane.activeTubes (lane : Lane L) (k : ℕ) : Set (Vertex L) :=
  if k = 0 then lane.parked ∪ lane.moving 0
  else if k = lane.M + 1 then lane.parked ∪ lane.moving lane.M
  else lane.moving (k - 1) ∪ lane.moving k

abbrev LaneTuple (lane : Lane L) := Tuple (Bond L) (Fin (lane.M + 2))

def Lane.partner (lane : Lane L) (k : ℕ) : Fin (lane.M + 2) :=
  ⟨k % (lane.M + 2),Nat.mod_lt _ (by omega)⟩

theorem Lane.partner_at (lane : Lane L) (i : Fin (lane.M + 2)) : lane.partner i.val = i := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt i.isLt

def Lane.goodPairAt (lane : Lane L) (τ k : ℕ) (P : Finset (Bond L) × Finset (Bond L)) : Prop :=
  if k = 0 then
    ∃ (a : TubeComponent P.2 lane.parked lane.class) (b : TubeComponent P.2 (lane.moving 0) lane.class),
      GoodCavities P (∅,unionEdges (a.edges,b.edges)) τ
  else if k = lane.M + 1 then
    ∃ (a : TubeComponent P.1 lane.parked lane.class)
      (b : TubeComponent P.1 (lane.moving lane.M) lane.class),
      GoodCavities P (unionEdges (a.edges,b.edges),∅) τ
  else
    ∃ (t : Fin L) (a : TubeComponent P.1 lane.parked lane.class)
      (b : TubeComponent P.1 (lane.moving (k - 1)) lane.class)
      (c : TubeComponent P.2 (lane.moving k) lane.class)
      (s : TubeComponent P.2 (lane.spectator t) lane.class),
      GoodCavities P (unionEdges (b.edges,a.edges),unionEdges (c.edges,s.edges)) τ

def Lane.goodAt (lane : Lane L) (τ : ℕ) (i : Fin (lane.M + 2)) (t : LaneTuple lane) : Prop :=
  lane.goodPairAt τ i.val (t.1,t.2 i)

def Lane.physicalTypeAt (lane : Lane L) (k : ℕ) (P : Finset (Bond L)) : Prop :=
  if k = 0 ∨ k = lane.M + 2 then True
  else PairType lane.parked (lane.moving (k - 1)) lane.class P

def Lane.partnerTypeAt (lane : Lane L) (k : ℕ) (j : Fin (lane.M + 2)) (P : Finset (Bond L)) : Prop :=
  if j.val = 0 then
    if k = 0 then lane.nucleationType P else True
  else if j.val = lane.M + 1 then
    if j.val < k then lane.nucleationType P else True
  else if j.val < k then lane.relayType (j.val - 1) P else lane.relayType j.val P

def Lane.typeAt (lane : Lane L) (k : ℕ) (t : LaneTuple lane) : Prop :=
  lane.physicalTypeAt k t.1 ∧ ∀ j, lane.partnerTypeAt k j (t.2 j)

theorem Lane.partnerType_inactive (lane : Lane L) (i j : Fin (lane.M + 2)) (hne : j ≠ i)
    (P : Finset (Bond L)) : lane.partnerTypeAt (i.val + 1) j P ↔ lane.partnerTypeAt i.val j P := by
  have different : j.val ≠ i.val := fun e => hne (Fin.ext e)
  have order : j.val < i.val + 1 ↔ j.val < i.val := by omega
  by_cases hj : j.val = 0
  · have hin : i.val ≠ 0 := by omega
    simp [Lane.partnerTypeAt,hj,hin]
  · simp [Lane.partnerTypeAt,hj,order]

theorem lane_pair_step (lane : Lane L) (hL : 5 ≤ L) {τ : ℕ}
    (cut : 4 * τ + 2 < L) (gap : τ + 2 < 3 * lane.b)
    (i : Fin (lane.M + 2)) {P : Finset (Bond L) × Finset (Bond L)}
    (preL : physical (edgeBits P.1)) (preR : physical (edgeBits P.2))
    (good : lane.goodPairAt τ i.val P) :
    let Q := exchange (graph L) (lane.activeTubes i.val) P
    (physical (edgeBits Q.1) ∧ physical (edgeBits Q.2)) ∧
      lane.physicalTypeAt (i.val + 1) Q.1 ∧ lane.partnerTypeAt (i.val + 1) i Q.2 := by
  by_cases atStart : i.val = 0
  · simp only [Lane.goodPairAt,atStart,ite_true] at good
    obtain ⟨a,b,cav⟩ := good
    obtain ⟨result,new⟩ := nucleation_on_lane lane hL cut gap a b cav preL preR
    have notFinal : (1 : ℕ) ≠ lane.M + 2 := by omega
    simpa [Lane.activeTubes,Lane.physicalTypeAt,Lane.partnerTypeAt,atStart,notFinal] using
      And.intro (And.intro result.physicalLeft result.physicalRight) (And.intro new True.intro)
  · by_cases atEnd : i.val = lane.M + 1
    · simp only [Lane.goodPairAt,atEnd,ite_true] at good
      obtain ⟨a,b,cav⟩ := good
      obtain ⟨result,new⟩ := closure_on_lane lane hL cut gap a b cav preL preR
      have nxt : i.val + 1 = lane.M + 2 := by omega
      simpa [Lane.activeTubes,Lane.physicalTypeAt,Lane.partnerTypeAt,Lane.nucleationType,
        atStart,atEnd,nxt] using
        And.intro (And.intro result.physicalLeft result.physicalRight) (And.intro True.intro new)
    · simp only [Lane.goodPairAt,atStart,atEnd,ite_false] at good
      obtain ⟨s,a,b,c,d,cav⟩ := good
      have next : (i.val - 1) + 1 = i.val := by omega
      have notFinal : i.val + 1 ≠ lane.M + 2 := by omega
      let tc : TubeComponent P.2 (lane.moving (i.val - 1 + 1)) lane.class :=
        ⟨c.edges,c.whole,fun e he => by rw [next]; exact c.contained e he,c.winding⟩
      have cov : GoodCavities P (unionEdges (b.edges,a.edges),unionEdges (tc.edges,d.edges)) τ := cav
      obtain ⟨result,nextL,nextR⟩ := relay_on_lane lane hL (i.val - 1) s cut gap a b tc d cov preL preR
      simpa [Lane.activeTubes,Lane.physicalTypeAt,Lane.partnerTypeAt,Lane.relayType,
        atStart,atEnd,next,notFinal] using
        And.intro (And.intro result.physicalLeft result.physicalRight) (And.intro nextL nextR)

set_option maxHeartbeats 600000 in
theorem lane_stage_step (lane : Lane L) (hL : 5 ≤ L) {τ : ℕ}
    (cut : 4 * τ + 2 < L) (gap : τ + 2 < 3 * lane.b) (i : Fin (lane.M + 2)) (t : LaneTuple lane)
    (pre : physicalTuple t) (types : lane.typeAt i.val t) (good : lane.goodAt τ i t) :
    let out := tubeSlot i (lane.activeTubes i.val) t
    physicalTuple out ∧ lane.typeAt (i.val + 1) out := by
  let U := lane.activeTubes i.val
  let out := tubeSlot i U t
  obtain ⟨safe,tL,tR⟩ := lane_pair_step lane hL cut gap i (P := (t.1,t.2 i)) pre.1 (pre.2 i) good
  have active := tubeSlot_active i U t
  have left : out.1 = (exchange (graph L) U (t.1,t.2 i)).1 := congrArg Prod.fst active
  have right : out.2 i = (exchange (graph L) U (t.1,t.2 i)).2 := congrArg Prod.snd active
  refine ⟨tubeSlot_physical i U t pre safe,?_⟩
  change lane.physicalTypeAt (i.val + 1) out.1 ∧ ∀ j, lane.partnerTypeAt (i.val + 1) j (out.2 j)
  refine ⟨left.symm ▸ tL,?_⟩
  intro j
  by_cases he : j = i
  · subst j
    rw [right]
    exact tR
  · rw [show out.2 j = t.2 j from tubeSlot_other he U t]
    exact (lane.partnerType_inactive i j he _).mpr (types.2 j)

def Lane.run (lane : Lane L) : ℕ → LaneTuple lane → LaneTuple lane :=
  runExchanges lane.partner lane.activeTubes

theorem lane_run_has_types (lane : Lane L) (hL : 5 ≤ L) {τ : ℕ}
    (cut : 4 * τ + 2 < L) (gap : τ + 2 < 3 * lane.b) (t : LaneTuple lane)
    (pre : physicalTuple t ∧ lane.typeAt 0 t) (n : ℕ) (bound : n ≤ lane.M + 2)
    (earlier : ∀ i : Fin (lane.M + 2), i.val < n → lane.goodAt τ i (lane.run i.val t)) :
    physicalTuple (lane.run n t) ∧ lane.typeAt n (lane.run n t) := by
  induction n with
  | zero => exact pre
  | succ n ih =>
    obtain ⟨safe,types⟩ := ih (by omega) (fun i hi => earlier i (by omega))
    let i : Fin (lane.M + 2) := ⟨n,by omega⟩
    have good := earlier i (by change n < n + 1; omega)
    have out := lane_stage_step lane hL cut gap i _ safe types good
    change physicalTuple (tubeSlot (lane.partner n) (lane.activeTubes n) (lane.run n t)) ∧
      lane.typeAt (n+1) (tubeSlot (lane.partner n) (lane.activeTubes n) (lane.run n t))
    have hi : lane.partner n = i := lane.partner_at i
    rw [hi]
    exact out

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayLaneProtocol

-- P1 SOURCE PaperA.RelayLayerRate block
/-
module

public import PaperA.RelayLaneScale

/-! Absorb the logarithmic transverse factors at the paper's actual
station count and logarithmic radii. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical Topology
open Filter PaperA.Relay.Tube PaperA.Cubical

theorem station_step_le_sqrt_add_one (L m : ℕ) :
    ((stationOffset L (stationCount L) (m + 1) - stationOffset L (stationCount L) m : ℕ) : ℝ) ≤
      Real.sqrt (L : ℝ) + 1 := by
  have root := Real.sqrt_nonneg (L : ℝ)
  have sq := Real.sq_sqrt (show (0 : ℝ) ≤ L by positivity)
  have lower : Real.sqrt (L : ℝ) ≤ stationCount L := Nat.le_ceil _
  have castDiv : ((L / stationCount L : ℕ) : ℝ) ≤ Real.sqrt (L : ℝ) := by
    by_cases zero : stationCount L = 0
    · simpa only [zero,Nat.div_zero,Nat.cast_zero] using root
    · have hp : (0 : ℝ) < stationCount L := Nat.cast_pos.mpr (Nat.pos_of_ne_zero zero)
      have prod : ((L / stationCount L : ℕ) : ℝ) * (stationCount L : ℝ) ≤ L := by
        exact_mod_cast Nat.div_mul_le_self L (stationCount L)
      have ls := mul_le_mul_of_nonneg_left lower root
      have cost : ((L / stationCount L : ℕ) : ℝ) * (stationCount L : ℝ) ≤
          Real.sqrt (L : ℝ) * (stationCount L : ℝ) := by nlinarith only [prod,ls,sq]
      exact le_of_mul_le_mul_right cost hp
  rw [stationOffset_step,Nat.add_sub_cancel_left,Nat.cast_add]
  split <;> norm_num <;> linarith

theorem eventually_lane_transverse_power_le_rpow (m p : ℕ) {A q δ : ℝ}
    (hA : 0 < A) (hq : 0 < q) (hδ : 0 < δ) :
    ∀ᶠ L : ℕ in atTop,
      (m + logRadius A L + boxEdgeBound (logRadius A L) + 1 : ℝ)^p ≤ δ * (L : ℝ)^q := by
  let C : ℝ := ((m : ℝ) + A + 2) + 4 * (2 * A + 3)^4
  have cp : 0 < C := by dsimp [C]; positivity
  have cpow : 0 < C^p := pow_pos cp _
  have small := (isLittleO_log_rpow_rpow_atTop (4 * p) hq).def (div_pos hδ cpow)
  have bigLog : ∀ᶠ x : ℝ in atTop, 1 ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually_ge_atTop 1
  have goodReal : ∀ᶠ x : ℝ in atTop, 1 ≤ Real.log x ∧ 0 < x ∧
      Real.log x ^ (4 * p : ℕ) ≤ (δ / C^p) * x^q := by
    filter_upwards [small,bigLog,eventually_gt_atTop (0 : ℝ)] with x hs hl hx
    refine ⟨hl,hx,?_⟩
    have powEq : 4 * (p : ℝ) = ((4 * p : ℕ) : ℝ) := by push_cast; rfl
    rw [powEq, Real.rpow_natCast] at hs
    rw [Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans hl) _),
      Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)] at hs
    exact hs
  have good : ∀ᶠ L : ℕ in atTop, 1 ≤ Real.log (L : ℝ) ∧ 0 < (L : ℝ) ∧
      Real.log (L : ℝ) ^ (4 * p : ℕ) ≤ (δ / C^p) * (L : ℝ)^q :=
    tendsto_natCast_atTop_atTop.eventually goodReal
  filter_upwards [good] with L data
  obtain ⟨hl,_,hsmall⟩ := data
  let s := Real.log (L : ℝ)
  let g : ℝ := logRadius A L
  have sn : 0 ≤ s := zero_le_one.trans hl
  have hceil : g ≤ A * s + 1 := (Nat.ceil_lt_add_one (mul_nonneg hA.le sn)).le
  have gh : g ≤ (A + 1) * s := by nlinarith
  have log4 : s ≤ s^4 := by
    simpa only [pow_one] using (pow_le_pow_right₀ hl (by decide : 1 ≤ (4 : ℕ)))
  have hr : (m : ℝ) + g + 1 ≤ ((m : ℝ) + A + 2) * s^4 := by
    have t := mul_le_mul_of_nonneg_right hl (show 0 ≤ (m : ℝ) + 1 by positivity)
    calc
      _ ≤ ((m : ℝ) + A + 2) * s := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left log4 (by positivity)
  have hb : (2 * g + 1)^4 ≤ (2 * A + 3)^4 * s^4 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) 4
  have width : (m + logRadius A L + boxEdgeBound (logRadius A L) + 1 : ℝ) ≤ C * s^4 := by
    simp only [boxEdgeBound,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
    change (m : ℝ) + g + 4 * (2 * g + 1)^4 + 1 ≤ C * s^4
    dsimp only [C]
    nlinarith only [hr,hb]
  calc
    _ ≤ (C * s^4)^p := pow_le_pow_left₀ (by positivity) width _
    _ = C^p * s^(4*p) := by rw [mul_pow,pow_mul]
    _ ≤ C^p * ((δ / C^p) * (L : ℝ)^q) := mul_le_mul_of_nonneg_left hsmall cpow.le
    _ = _ := by field_simp [cpow.ne']

theorem eventually_prism_face_budget (m : ℕ) {A K : ℝ} (hA : 0 < A) (hK : 0 < K) :
    ∀ᶠ L : ℕ in atTop,
      K * Real.sqrt L * (m + logRadius A L + boxEdgeBound (logRadius A L) + 1 : ℝ) ≤ L := by
  have bound := eventually_lane_transverse_power_le_rpow m 1 hA (by norm_num : (0 : ℝ) < 1 / 2)
    (show 0 < 1 / K by positivity)
  filter_upwards [bound] with L cap
  rw [pow_one,← Real.sqrt_eq_rpow] at cap
  calc
    _ ≤ K * Real.sqrt L * ((1 / K) * Real.sqrt L) :=
      mul_le_mul_of_nonneg_left cap (by positivity)
    _ = (Real.sqrt (L : ℝ))^2 := by field_simp
    _ = _ := Real.sq_sqrt (by positivity)

theorem eventually_cylinder_cut_bound_le_three_sqrt (m : ℕ) {A : ℝ} (hA : 0 < A) :
    ∀ᶠ L : ℕ in atTop, ∀ r g : ℕ,
      r ≤ m + logRadius A L + boxEdgeBound (logRadius A L) + 1 →
      (g : ℝ) ≤ Real.sqrt L + 1 →
      ((g + 8 * r + 2 * ((2 * r + 1)^3 * (8 * r)) : ℕ) : ℝ) ≤ 3 * Real.sqrt L := by
  have shrink := eventually_lane_transverse_power_le_rpow m 4 hA (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 440)
  filter_upwards [shrink,eventually_ge_atTop (1 : ℕ)] with L poly large
  intro r g hr hg
  let H : ℝ := m + logRadius A L + boxEdgeBound (logRadius A L) + 1
  have Hone : 1 ≤ H := by
    change 1 ≤ (m : ℝ) + logRadius A L + boxEdgeBound (logRadius A L) + 1
    linarith only [show (0 : ℝ) ≤ (m : ℝ) + logRadius A L + boxEdgeBound (logRadius A L) by positivity]
  have Hpow : H ≤ H^4 := by
    simpa only [pow_one] using (pow_le_pow_right₀ Hone (by decide : 1 ≤ (4 : ℕ)))
  have hr' : (r : ℝ) ≤ H := by
    dsimp only [H]
    exact_mod_cast hr
  have first : (2 * (r : ℝ) + 1)^3 ≤ (3 * H)^3 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hr',Hone]) _
  have second : 8 * (r : ℝ) ≤ 8 * H := by linarith only [hr']
  have product := mul_le_mul first second (show 0 ≤ 8 * (r : ℝ) by positivity)
    (show 0 ≤ (3 * H)^3 by positivity)
  have prefactor : 8 * (r : ℝ) + 2 * ((2 * (r : ℝ) + 1)^3 * (8 * (r : ℝ))) ≤ 440 * H^4 := by
    nlinarith only [Hpow,second,product]
  have small : H^4 ≤ (1 / 440) * Real.sqrt (L : ℝ) := by
    rw [← Real.sqrt_eq_rpow] at poly
    exact poly
  have Lreal : (1 : ℝ) ≤ L := by exact_mod_cast large
  have root : 1 ≤ Real.sqrt (L : ℝ) := (Real.le_sqrt (by norm_num) (by positivity)).mpr
    (by simpa only [one_pow] using Lreal)
  push_cast
  linarith only [hg,prefactor,small,root]

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayLayerRate

-- P1 SOURCE PaperA.RelayPhysicalWarmDrift block
/-
module

public import PaperA.NativeProtectionFiniteError
public import PaperA.GibbsRegionalChannelKraus

/-! The physical encoder error also follows from the mass of incorrect
logical blocks. The evolved syndrome marginal is exactly the original
Gibbs law, so each output block can be compared with its original
correction block in the same syndrome. -/

@[expose] public section
namespace PaperA.CompletePauliLift
noncomputable section
open scoped Classical BigOperators Matrix
open Matrix PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.NativePauli PaperA.NativeCheckAlgebra PaperA.NativeDavies
open PaperA.PauliQuotient PaperA.PauliBlockChannel PaperA.LogicalFiber
open PaperA.DiamondNorm PaperA.TraceNorm PaperA.GibbsRegional PaperA.Relay

variable {L : ℕ} [NeZero L]

theorem warmLaw_syndrome_mass_eq_gibbs (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (rates : SingleFaceKMSRates (L := L)) (R : R1BData (L := L)) (t : ℝ) (s : Syndrome (L := L)) :
    (∑ x : PauliClass L, if syndrome hL x = s then
      warmLaw hL wX wZ rates.rate (correctionOrigin hL R) t x else 0) = syndromeGibbsWeight wX wZ s := by
  let g (u : Syndrome (L := L)) : ℝ := if u = s then 1 else 0
  have rep (u : Syndrome (L := L)) : syndrome hL (correctionOrigin hL R u) = u :=
    (correctionRepresentative hL R u).property
  have eq := warmPairExpectation_final_syndrome hL wX wZ rates.rate rates.kms _ rep t g
  rw [warmPairExpectation_final] at eq
  simpa only [g,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] using eq

private theorem thermalEncoder_eq_evolved_syndrome_blocks (hL : 5 ≤ L)
    (wX wZ : Edge (Fin L) → ℝ) (rates : SingleFaceKMSRates (L := L)) (R : R1BData (L := L))
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ) (t : ℝ) :
    thermalEncoder hL R wX wZ V =
      ∑ x : PauliClass L, (warmLaw hL wX wZ rates.rate (correctionOrigin hL R) t x : ℂ) •
        blockChannel hL V (correctionOrigin hL R (syndrome hL x)) := by
  let μ := warmLaw hL wX wZ rates.rate (correctionOrigin hL R) t
  let B (s : Syndrome (L := L)) := blockChannel hL V (correctionOrigin hL R s)
  change (∑ s, (syndromeGibbsWeight wX wZ s : ℂ) • B s) = ∑ x, (μ x : ℂ) • B (syndrome hL x)
  calc
    _ = ∑ s, ((∑ x, if syndrome hL x = s then μ x else 0 : ℝ) : ℂ) • B s := by
      apply Finset.sum_congr rfl
      intro s _
      rw [warmLaw_syndrome_mass_eq_gibbs hL wX wZ rates R t]
    _ = ∑ s, ∑ x, ((if syndrome hL x = s then μ x else 0 : ℝ) : ℂ) • B s := by
      simp only [Complex.ofReal_sum,Finset.sum_smul]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      have point (s : Syndrome (L := L)) :
          ((if syndrome hL x = s then μ x else 0 : ℝ) : ℂ) • B s =
            if s = syndrome hL x then (μ x : ℂ) • B (syndrome hL x) else 0 := by
        by_cases e : s = syndrome hL x
        · subst s; simp
        · simp [e,Ne.symm e]
      simp_rw [point]
      simp

set_option maxHeartbeats 1500000 in
/-- The unhalved diamond norm on the physical output, for every
nonnegative time and with arbitrary finite reference. -/
theorem native_physical_error_le_twice_logical_mass (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (rates : SingleFaceKMSRates (L := L))
    (HLS : NativeOperator L) (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS)
    (R : R1BData (L := L)) (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : nativeSyndromeProjector hL zeroSyndrome * V = V)
    (t : ℝ) (ht : 0 ≤ t) :
    diamondNorm (encodedEvolution hL wX wZ rates.rate HLS R V t - thermalEncoder hL R wX wZ V) ≤
      min 2 (2*warmLogicalErrorMass hL wX wZ rates.rate R t) := by
  let μ := warmLaw hL wX wZ rates.rate (correctionOrigin hL R) t
  let T (x : PauliClass L) := blockChannel hL V x - blockChannel hL V (correctionOrigin hL R (syndrome hL x))
  have μpos := (warmLaw_probability hL wX wZ rates.rate rates.rate_nonneg (correctionOrigin hL R) t ht).1
  have expand : encodedEvolution hL wX wZ rates.rate HLS R V t - thermalEncoder hL R wX wZ V =
      ∑ x, (μ x : ℂ) • T x := by
    rw [encodedEvolution_eq_warmLaw hL wX wZ rates.rate HLS ha hs R V hCode,
      thermalEncoder_eq_evolved_syndrome_blocks hL wX wZ rates R V t]
    simp only [T, smul_sub,Finset.sum_sub_distrib,μ]
  have massBound : diamondNorm (encodedEvolution hL wX wZ rates.rate HLS R V t -
      thermalEncoder hL R wX wZ V) ≤ 2*warmLogicalErrorMass hL wX wZ rates.rate R t := by
    rw [expand]
    apply diamondNorm_le
    intro d Y hY
    rw [amplify_sum_apply]
    simp_rw [amplify_smul_apply]
    unfold warmLogicalErrorMass
    rw [Finset.mul_sum]
    refine (traceNorm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    by_cases bad : originalLogicalError hL R x
    · rw [traceNorm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (μpos x),ite_eq_left bad]
      change μ x * traceNorm (amplify (Fin d) (T x) Y) ≤ 2*μ x
      have separate : traceNorm (amplify (Fin d) (T x) Y) ≤ 2*traceNorm Y := by
        unfold T
        rw [amplify_sub,LinearMap.sub_apply,sub_eq_add_neg]
        apply (traceNorm_add_le _ _).trans
        rw [show -(amplify (Fin d) (blockChannel hL V (correctionOrigin hL R (syndrome hL x)))) Y =
          (-1 : ℂ) • amplify (Fin d) (blockChannel hL V (correctionOrigin hL R (syndrome hL x))) Y by simp,
          traceNorm_smul,norm_neg,norm_one,one_mul,two_mul]
        exact add_le_add
          (traceNorm_amplify_of_isChannel _ (blockChannel_isChannel hL V hV x) Y)
          (traceNorm_amplify_of_isChannel _ (blockChannel_isChannel hL V hV
            (correctionOrigin hL R (syndrome hL x))) Y)
      have step : traceNorm (amplify (Fin d) (T x) Y) ≤ 2 := separate.trans (by linarith)
      calc
        _ ≤ μ x * 2 := mul_le_mul_of_nonneg_left step (μpos x)
        _ = _ := mul_comm _ _
    · have good : T x = 0 := sub_eq_zero.mpr
        (congrArg (blockChannel hL V) (not_ne_iff.mp bad : x = correctionOrigin hL R (syndrome hL x)))
      have zero : amplify (Fin d) (T x) Y = 0 := by rw [good]; ext i j; rfl
      simp [zero,bad]
  have one := warmLogicalErrorMass_le_one hL wX wZ rates.rate rates.rate_nonneg R t ht
  exact le_min (massBound.trans (by linarith)) massBound

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.RelayPhysicalWarmDrift

-- P1 SOURCE PaperA.RelayTubeChannelWinding block
/-
module

public import PaperA.RelayTubeChannelEmbedding

/-! A connected channel together with the closing bond supplies the
inner-tube winding event. The exact free-channel lower bound transfers
by subgraph monotonicity and the closing-bond identity. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical
open PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Cubical
open PaperA.Ising.StaticWinding PaperA.Ising.FreeLatticeBox PaperA.Relay.Current

section Finite
variable {V E W F : Type*} [Fintype V] [Fintype E] [Fintype W] [Fintype F]
variable {G : Graph V E} {H : Graph W F}

theorem closing_event_ge_embedded_reach (incl : G.Embedding H) {p : F → ℝ} (hp : admissible p)
    {u v : V} (b : F) (outside : b ∉ Set.range incl.edge)
    (src : H.src b = incl.vertex u) (dst : H.dst b = incl.vertex v) :
    p b * graphEvent G (p ∘ incl.edge) (fun P => Reach G P u v) ≤
      graphEvent H p (fun P => Reach G (incl.restrict P) u v ∧ b ∈ P) := by
  let B (P : Finset F) := Reach G (incl.restrict P) u v
  have erase (P : Finset F) : incl.restrict (P.erase b) = incl.restrict P := by
    ext e
    have ne : incl.edge e ≠ b := fun eq => outside ⟨e,eq⟩
    simp [Finset.mem_erase,ne]
  have joint := closing_bond_probability_eq H p b B (fun P _ h => by
    rw [src,dst]
    exact reach_restrict_image incl P h)
  simp only [B,erase] at joint
  rw [joint]
  exact mul_le_mul_of_nonneg_left (graphEvent_restrict_ge incl hp (fun P => Reach G P u v)
    (fun P Q sub path => reach_mono G sub path)) (hp b).1

end Finite

variable {L : ℕ} [NeZero L]

set_option maxHeartbeats 850000 in
theorem innerTube_winding_mass_ge_channel (hL : 5 ≤ L) {x : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1)
    (i : Axis) (m : ℕ) (width : 2 * m + 1 < L) :
    let a := (cylinderRoot (L := L) i).val
    let p : ℝ := 2 * x / (1 + x)
    x * rectCorrelation (tubeChannelTop L m i) x
        (tubeChannelLane L m i 0 (Nat.zero_le _)) (tubeChannelLane L m i (L - 1) le_rfl) ≤
      graphEvent (innerTubeGraph i m a) (fun _ => p) (innerTubeWinding i m a) := by
  intro a p
  let tubeEmb := innerTubeEmbedding i m a
  let R := rectGraph (tubeChannelTop L m i)
  let I := innerTubeGraph i m a
  let v0 := tubeChannelLane L m i 0 (Nat.zero_le _)
  let v1 := tubeChannelLane L m i (L - 1) le_rfl
  let cyl := tubeChannelToCylinder hL i m width
  let f := tubeChannelToInner hL i m width
  let b := tubeChannelClosing hL i m width
  have src : I.src b = f.vertex v0 := by
    apply Subtype.ext
    change (graph L).src (cylinderClosingBond hL i) = (cyl.vertex v0).val
    rw [cylinderClosingBond_src,tubeChannel_start_eq]
  have dst : I.dst b = f.vertex v1 := by
    apply Subtype.ext
    change (graph L).dst (cylinderClosingBond hL i) = (cyl.vertex v1).val
    rw [cylinderClosingBond_dst,tubeChannel_finish_eq]
  have hp : admissible (fun _ : TubeBond i m a => p) :=
    bondFromActivity_mem (fun _ => x) (fun _ => ⟨hx,hx₁⟩)
  have px : x ≤ p := by
    apply (le_div_iff₀ (show 0 < 1 + x by positivity)).mpr
    nlinarith only [mul_nonneg hx (sub_nonneg.mpr hx₁)]
  have cpos : 0 ≤ rectCorrelation (tubeChannelTop L m i) x v0 v1 :=
    sourceCorrelation_nonneg R _ (fun _ => hx) _ _
  have hfree : rectCorrelation (tubeChannelTop L m i) x v0 v1 =
      graphEvent R (fun _ => p) (fun P => Reach R P v0 v1) :=
    sourceCorrelation_eq_fk_connected R (fun _ => x) (fun _ => ⟨hx,hx₁⟩) v0 v1
  have cover (P : Finset (TubeBond i m a)) (path : Reach R (f.restrict P) v0 v1) (close : b ∈ P) :
      innerTubeWinding i m a P := by
    let S := P.map tubeEmb.edge
    let ω := (cylinderEmbedding i).restrict S
    have sub : f.restrict P ⊆ cyl.restrict ω := by
      intro e he
      apply (cyl.mem_restrict ω e).mpr
      apply ((cylinderEmbedding i).mem_restrict S (cyl.edge e)).mpr
      exact Finset.mem_map_of_mem tubeEmb.edge ((f.mem_restrict P e).mp he)
    have route := reach_restrict_image cyl ω (reach_mono R sub path)
    dsimp only [cyl,v0,v1] at route
    rw [tubeChannel_start_eq,tubeChannel_finish_eq] at route
    have close' : cylinderClosingBond hL i ∈ S := Finset.mem_map_of_mem tubeEmb.edge close
    obtain ⟨u,hu⟩ := cylinder_connection_supplies_winding hL i S route close'
    have sub' : edgeSupport u.val ⊆ S := by
      intro e he
      by_contra absent
      exact mem_edgeSupport.mp he (u.property.2 e absent)
    refine ⟨edgeSupport u.val,sub',?_,?_⟩
    · rw [edgeBits_edgeSupport]
      exact u.property.1
    · rw [edgeBits_edgeSupport,hu,Pi.single_eq_same]
  calc
    _ ≤ p * rectCorrelation (tubeChannelTop L m i) x v0 v1 := mul_le_mul_of_nonneg_right px cpos
    _ = _ := congrArg (p * ·) hfree
    _ ≤ graphEvent I (fun _ => p) (fun P => Reach R (f.restrict P) v0 v1 ∧ b ∈ P) :=
      closing_event_ge_embedded_reach f hp b (tubeChannelClosing_outside hL i m width) src dst
    _ ≤ _ := graphEvent_mono_event I hp (fun P h => cover P h.1 h.2)

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayTubeChannelWinding

-- P1 SOURCE PaperA.RelayTubeWindingEvent block
/-
module

public import PaperA.RelayTubeWindingWitness

/-! The free FK law of the actual induced inner tube gives a lower
bound on the outer whole-component weight, after paying the exterior
escape probability. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Cubical PaperA.FiniteBadEvents
open PaperA.Relay.Current PaperA.Relay.Marked PaperA.Relay.Exchange

section Finite
variable {V E : Type*} [Fintype V] [Fintype E]

theorem marginal_activity_event_eq_even_law (G : Graph V E) (x : E → ℝ)
    (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1) (B : Finset E → Prop) :
    (∑ s, if B (edgeSupport s) then marginal G (bondFromActivity x) s else 0) =
      eventMass (nullSubgraphLaw G x (0 : Bits E →ₗ[Bit] Bits (Fin 4))) B := by
  rw [← joint_event G (bondFromActivity x) (fun s : Bits E => B (edgeSupport s)),
    joint_activity_event G x hx B]
  let d := ∏ e : E, (1 - bondFromActivity x e / 2)
  let z := sourceSum G x 0
  have dpos : 0 < d := Finset.prod_pos fun e _ => by linarith [(bondFromActivity_mem x hx e).2]
  have zpos : 0 < z := sourceSum_zero_pos G x (fun e => (hx e).1)
  have pref : prefactor G (bondFromActivity x) = 1 / z := by
    rw [prefactor,fk_partition_activity G x hx]
    change (2 : ℝ) ^ Fintype.card V / ((2 ^ Fintype.card V * d) * z) * d = 1 / z
    field_simp [dpos.ne',zpos.ne']
  rw [pref]
  change _ = eventMass (fun X => nullPoint G x (0 : Bits E →ₗ[Bit] Bits (Fin 4)) X /
    nullPartition G x (0 : Bits E →ₗ[Bit] Bits (Fin 4))) B
  rw [eventMass_div,nullPartition_zero_windingMap]
  change 1 / z * eventMass (sourcePoint G x 0) B = eventMass (sourcePoint G x 0) B / z
  ring

omit [Fintype V] in
theorem exteriorObservation_image_eq_filter {W F : Type*} [Fintype F]
    {G : Graph V E} {H : Graph W F} (incl : G.Embedding H) (P : Finset F) :
    (exteriorObservation incl P).map ⟨Subtype.val,Subtype.val_injective⟩ =
      P.filter fun e => e ∉ Set.range incl.edge := by
  ext e
  constructor
  · intro mem
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp mem
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2,j.property⟩
  · intro mem
    obtain ⟨inP,out⟩ := Finset.mem_filter.mp mem
    let j : Exterior incl := ⟨e,out⟩
    exact Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,inP⟩,rfl⟩

end Finite

variable {L : ℕ} [NeZero L]

abbrev TubeVertex (i : Axis) (m : ℕ) (a : Vertex L) := {u : Vertex L // u ∈ tube i m a}

abbrev TubeBond (i : Axis) (m : ℕ) (a : Vertex L) := {e : Bond L // Inside (graph L) (tube i m a) e}

def innerTubeGraph (i : Axis) (m : ℕ) (a : Vertex L) : Graph (TubeVertex i m a) (TubeBond i m a) :=
  ⟨fun e => ⟨(graph L).src e.val,e.property.1⟩,fun e => ⟨(graph L).dst e.val,e.property.2⟩⟩

def innerTubeEmbedding (i : Axis) (m : ℕ) (a : Vertex L) : (innerTubeGraph i m a).Embedding (graph L) where
  vertex := ⟨Subtype.val,Subtype.val_injective⟩
  edge := ⟨Subtype.val,Subtype.val_injective⟩
  src_eq _ := rfl
  dst_eq _ := rfl

theorem innerTube_edge_range (i : Axis) (m : ℕ) (a : Vertex L) (e : Bond L) :
    e ∈ Set.range (innerTubeEmbedding i m a).edge ↔ Inside (graph L) (tube i m a) e := by
  constructor
  · rintro ⟨b,rfl⟩
    exact b.property
  · intro inside
    exact ⟨⟨e,inside⟩,rfl⟩

theorem exteriorObservation_eq_tube_exterior (i : Axis) (m : ℕ) (a : Vertex L) (P : Finset (Bond L)) :
    (exteriorObservation (innerTubeEmbedding i m a) P).map ⟨Subtype.val,Subtype.val_injective⟩ =
      exteriorSupport (graph L) (tube i m a) P := by
  rw [exteriorObservation_image_eq_filter]
  ext e
  simp only [exteriorSupport,Finset.mem_filter,innerTube_edge_range]

def innerTubeWinding (i : Axis) (m : ℕ) (a : Vertex L) (P : Finset (TubeBond i m a)) : Prop :=
  ∃ D : Finset (Bond L), D ⊆ P.map (innerTubeEmbedding i m a).edge ∧
    (incident (graph L)).mulVecLin (edgeBits D) = 0 ∧ h (edgeBits D) i = 1

theorem innerTubeWinding_mono (i : Axis) (m : ℕ) (a : Vertex L) {P Q : Finset (TubeBond i m a)}
    (sub : P ⊆ Q) (winding : innerTubeWinding i m a P) : innerTubeWinding i m a Q := by
  obtain ⟨D,support,even,winds⟩ := winding
  exact ⟨D,support.trans (Finset.map_subset_map.mpr sub),even,winds⟩

theorem innerTubeWinding_cycle {i : Axis} {m : ℕ} {a : Vertex L} {P : Finset (Bond L)}
    (winding : innerTubeWinding i m a ((innerTubeEmbedding i m a).restrict P)) :
    ∃ u : cycles (graph L) P, (∀ e ∈ edgeSupport u.val, Inside (graph L) (tube i m a) e) ∧ h u.val i = 1 := by
  let incl := innerTubeEmbedding i m a
  obtain ⟨D,sub,even,winds⟩ := winding
  have inside (e : Bond L) (he : e ∈ D) : e ∈ P ∧ Inside (graph L) (tube i m a) e := by
    obtain ⟨b,mem,rfl⟩ := Finset.mem_map.mp (sub he)
    exact ⟨(incl.mem_restrict _ _).mp mem,b.property⟩
  let u : cycles (graph L) P := ⟨edgeBits D,even,fun e he =>
    by rw [edgeBits,ite_eq_right (fun hd => he (inside e hd).1)]⟩
  refine ⟨u,?_,winds⟩
  intro e he
  change e ∈ edgeSupport (edgeBits D) at he
  rw [edgeSupport_edgeBits] at he
  exact (inside e he).2

set_option maxHeartbeats 850000 in
theorem windingWeight_ge_innerTube_event (hL : 5 ≤ L) {x C c : ℝ}
    (hx : 0 < x) (hx₁ : x < 1) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (i : Axis) (m r : ℕ) (a : Vertex L) (width : 2 * (m + r) + 1 < L)
    (decay : ∀ u v : Vertex L, sourceCorrelation (graph L) (fun _ => x) u v ≤
      C * Real.exp (-c * supDistance u v)) :
    let p : ℝ := 2 * x / (1 + x)
    let δ := C * (L : ℝ) ^ 8 * Real.exp (-c * r)
    (1 - δ) * graphEvent (innerTubeGraph i m a) (fun _ => p) (innerTubeWinding i m a) / 32 ≤
      windingWeight x (tube i (m + r) a) (Pi.single i 1) := by
  intro p δ
  let incl := innerTubeEmbedding i m a
  let A := innerTubeWinding i m a
  let E (P : Finset (Exterior incl)) :=
    ∃ u ∈ tube i m a, ∃ v ∉ tube i (m + r) a,
      Reach (graph L) (P.map ⟨Subtype.val,Subtype.val_injective⟩) u v
  let good (P : Finset (Bond L)) := A (incl.restrict P) ∧ ¬tubeExteriorEscape i m r a P
  have exterior (P : Finset (Bond L)) : E (exteriorObservation incl P) = tubeExteriorEscape i m r a P := by
    dsimp only [E,incl,tubeExteriorEscape]
    rw [exteriorObservation_eq_tube_exterior]
  have pp : 0 < p := by dsimp [p]; positivity
  have punit : p < 1 := by
    apply (div_lt_one (show 0 < 1 + x by positivity)).mpr
    linarith
  have hp : admissible (fun _ : Bond L => p) := fun _ => ⟨pp.le,punit.le⟩
  have hu (e : Bond L) : 0 ≤ x ∧ x ≤ 1 := ⟨hx.le,hx₁.le⟩
  have mass := graphEvent_inter_exterior_ge incl pp punit A (fun _ _ sub => innerTubeWinding_mono i m a sub)
    (fun P => ¬ E P)
  simp only [exterior] at mass
  have escape := tubeExteriorEscape_mass_le x hx.le hx₁.le hC hc i m r a decay
  have noEscape : 1 - δ ≤ graphEvent (graph L) (fun _ => p) (fun P => ¬tubeExteriorEscape i m r a P) := by
    rw [graphEvent_compl (graph L) hp]
    exact sub_le_sub_left escape 1
  have innerNN : 0 ≤ graphEvent (innerTubeGraph i m a) (fun _ => p) A := by
    unfold graphEvent
    exact Finset.sum_nonneg fun P _ => by split <;> first | exact graphLaw_nonneg _ (fun _ => ⟨pp.le,punit.le⟩) _ | rfl
  have joint : (1 - δ) * graphEvent (innerTubeGraph i m a) (fun _ => p) A ≤
      graphEvent (graph L) (fun _ => p) good := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left noEscape innerNN).trans mass
  have half := evenEvent_ge_half_graphEvent (graph L) hp good
    (fun s => tubeHasWinding i (m + r) a (edgeSupport s)) (fun P ⟨inner,safe⟩ => by
      obtain ⟨u,inside,winds⟩ := innerTubeWinding_cycle inner
      obtain ⟨H₀,nonzero,h⟩ := tube_winding_half_fibre hL width safe u inside winds
      exact ⟨H₀,u,nonzero,h⟩)
  have compare := marginal_activity_event_eq_even_law (graph L) (fun _ => x) hu
    (tubeHasWinding i (m + r) a)
  have unconditioned := even_tube_winding_mass_le x hx.le hx₁.le i (m + r) a
  have result := (div_le_div_of_nonneg_right joint (by norm_num : (0 : ℝ) ≤ 2)).trans
    (half.trans (compare.trans_le unconditioned))
  linarith only [result]

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayTubeWindingEvent
