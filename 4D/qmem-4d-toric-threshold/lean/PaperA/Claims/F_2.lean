module

public import PaperA.SlabFineBoundarySeparator

/-!
# F.2 · Boundary shadow

Paper label: ae:lem:shadow.

Checked Lean declarations:
- `PaperA.FiniteBadEvents.fineRectangle_boundaryShadow`
- `PaperA.FiniteBadEvents.fineBoundarySeparator_rect`

The following Lean source blocks belong to this result. The build restores each
block to its original module so that shared imports and private declarations
retain their original scope.
-/

-- P1 SOURCE PaperA.BoundaryAnimalFamilies block
/-
module

public import PaperA.RootedStarAnimals
public import PaperA.BoundaryShadow
public import Mathlib.Data.Finset.Sort

/-! Encoding disjoint boundary-touching star animals without assuming a
family count. A separator symbol marks the end of each closed traversal. -/

@[expose] public section
namespace PaperA.FiniteBadEvents

noncomputable section
open scoped Classical BigOperators

variable {S : Type*}

private def takeSegment : List (Option (Fin 8)) → List (Fin 8) × List (Option (Fin 8))
  | [] => ([], [])
  | none :: s => ([], s)
  | some a :: s => let d := takeSegment s; (a :: d.1, d.2)

private theorem takeSegment_pack (a : List (Fin 8)) (b : List (Option (Fin 8))) :
    takeSegment (a.map some ++ none :: b) = (a, b) := by
  induction a with
  | nil => rfl
  | cons x a ih => simp [takeSegment, ih]

private def unpackAnimals {R : Type*} (step : S → Fin 8 → S) (root : R → S) :
    List R → List (Option (Fin 8)) → Finset (Finset S)
  | [], _ => ∅
  | r :: rs, code => let d := takeSegment code
                     insert (listWalkSupport step (root r) d.1) (unpackAnimals step root rs d.2)

private def packAnimals {R : Type*} (word : R → List (Fin 8)) (rs : List R) : List (Option (Fin 8)) :=
  rs.flatMap fun r => (word r).map some ++ [none]

private theorem unpackAnimals_pack {R : Type*} (step : S → Fin 8 → S) (root : R → S)
    (word : R → List (Fin 8)) (rs : List R) (padding : List (Option (Fin 8))) :
    unpackAnimals step root rs (packAnimals word rs ++ padding) =
      (rs.map (fun r => listWalkSupport step (root r) (word r))).toFinset := by
  induction rs with
  | nil => simp [unpackAnimals]
  | cons r rs ih =>
    simp only [packAnimals, List.flatMap_cons, List.append_assoc, List.cons_append,
      List.nil_append] at ih ⊢
    rw [unpackAnimals, takeSegment_pack]
    rw [ih, List.map_cons, List.toFinset_cons]

private theorem packAnimals_length {R : Type*} (word : R → List (Fin 8)) (rs : List R) :
    (packAnimals word rs).length = (rs.map fun r => (word r).length + 1).sum := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [show packAnimals word (r :: rs) = ((word r).map some ++ [none]) ++ packAnimals word rs from rfl,
      List.length_append, ih]
    simp

abbrev PackedAnimalCode (boundary : Finset S) (t : ℕ) :=
  Finset (↥boundary) × (Fin (2 * t) → Option (Fin 8))

private def readAnimalCode [LinearOrder S] (step : S → Fin 8 → S)
    (boundary : Finset S) (t : ℕ) (c : PackedAnimalCode boundary t) : Finset (Finset S) :=
  unpackAnimals step (fun r : ↥c.1 => r.val.val) c.1.attach.sort (List.ofFn c.2)

private theorem exists_packedAnimalCode [LinearOrder S] (star : S → S → Prop)
    (symm : ∀ a b, star a b → star b a) (step : S → Fin 8 → S)
    (hstep : ∀ u v, star u v → ∃ d, step u d = v)
    (boundary : Finset S) (family : Finset (Finset S))
    (disj : (↑family : Set (Finset S)).PairwiseDisjoint id)
    (hroot : ∀ C ∈ family, ∃ root ∈ boundary, root ∈ C ∧
      ∀ v ∈ C, Relation.ReflTransGen (fun a b => a ∈ C ∧ b ∈ C ∧ star a b) root v) :
    ∃ c : PackedAnimalCode boundary (clusterUnion family).card,
      readAnimalCode step boundary _ c = family := by
  let : DecidableEq S := Classical.decEq S
  have hr (C : ↥family) : ∃ r : ↥boundary, r.val ∈ C.val ∧ ∀ v ∈ C.val,
      Relation.ReflTransGen (fun a b => a ∈ C.val ∧ b ∈ C.val ∧ star a b) r.val v := by
    obtain ⟨r, hr, hC, hc⟩ := hroot C.val C.property
    exact ⟨⟨r, hr⟩, hC, hc⟩
  choose root hrC hconn using hr
  have hinj : Function.Injective root := by
    intro C D he
    by_contra hn
    have hne : (C : Finset S) ≠ D.val := fun h => hn (Subtype.ext h)
    have hd := disj C.property D.property hne
    exact Finset.disjoint_left.mp hd (hrC C) (he.symm ▸ hrC D)
  let roots := Finset.univ.image root
  let toRoot (C : ↥family) : ↥roots := ⟨root C, Finset.mem_image.mpr ⟨C, Finset.mem_univ _, rfl⟩⟩
  have hb : ∀ r : ↥roots, ∃ C : ↥family, toRoot C = r := by
    intro r
    obtain ⟨C, _, hC⟩ := Finset.mem_image.mp r.property
    exact ⟨C, Subtype.ext hC⟩
  let e : ↥roots ≃ ↥family :=
    (Equiv.ofBijective toRoot ⟨fun _ _ h => hinj (congrArg Subtype.val h), hb⟩).symm
  have he (r : ↥roots) : root (e r) = r.val :=
    congrArg Subtype.val (e.symm_apply_apply r)
  have hw (r : ↥roots) : ∃ cs : List (Fin 8), cs.length = 2 * ((e r).val.card - 1) ∧
      listWalkSupport step r.val.val cs = (e r).val := by
    obtain ⟨cs, hl, hs, _⟩ := exists_rooted_animal_traversal star symm step hstep
      (e r).val (root (e r)).val (hrC _) (hconn _)
    rw [he r] at hs
    exact ⟨cs, hl, hs⟩
  choose word hlen hsupport using hw
  let rs := roots.attach.sort
  let packed := packAnimals word rs
  let total := (clusterUnion family).card
  have hlenBound : packed.length ≤ 2 * total := by
    have hroots : roots.attach = (Finset.univ : Finset ↥roots) := by ext; simp
    have hsort : ((rs : List ↥roots) : Multiset ↥roots) = (Finset.univ : Finset ↥roots).val := by
      exact (Finset.sort_eq roots.attach (· ≤ ·)).trans
        (congrArg (fun s : Finset ↥roots => s.val) hroots)
    have hsum : packed.length = ∑ r : ↥roots, ((word r).length + 1) := by
      rw [packAnimals_length]
      change (Multiset.map (fun r => (word r).length + 1) (rs : Multiset ↥roots)).sum = _
      rw [hsort]
      rfl
    have htotal : ∑ r : ↥roots, (e r).val.card = total := by
      calc
        _ = ∑ C : ↥family, C.val.card := Fintype.sum_equiv e _ _ (fun _ => rfl)
        _ = ∑ C ∈ family, C.card := family.sum_coe_sort _
        _ = _ := (Finset.card_biUnion disj).symm
    rw [hsum, ← htotal, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r _
    have hpos : 0 < (e r).val.card := Finset.card_pos.mpr ⟨_, hrC _⟩
    rw [hlen r]
    omega
  let padding := List.replicate (2 * total - packed.length) (none : Option (Fin 8))
  let s := packed ++ padding
  have hslen : s.length = 2 * total := by simp [s, padding]; omega
  refine ⟨(roots, s.get ∘ Fin.cast hslen.symm), ?_⟩
  change unpackAnimals step (fun r : ↥roots => r.val.val) rs
    (List.ofFn (s.get ∘ Fin.cast hslen.symm)) = family
  rw [list_ofFn_cast_get s hslen]
  change unpackAnimals step (fun r : ↥roots => r.val.val) rs (packAnimals word rs ++ padding) = family
  rw [unpackAnimals_pack]
  simp_rw [hsupport]
  ext C
  simp only [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨r, _, rfl⟩
    exact (e r).property
  · intro hC
    exact ⟨e.symm ⟨C, hC⟩, by simp [rs], congrArg Subtype.val (e.apply_symm_apply ⟨C, hC⟩)⟩

private def packed_to_family_code (boundary : Finset S) (t : ℕ) :
    PackedAnimalCode boundary t ↪ FamilyCode boundary t := by
  have h : Fintype.card (PackedAnimalCode boundary t) ≤ Fintype.card (FamilyCode boundary t) := by
    simp only [PackedAnimalCode, FamilyCode, Fintype.card_prod, Fintype.card_finset, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_option]
    have h' : (9 : ℕ) ^ (2 * t) ≤ 2 ^ t * 8 ^ (2 * t) := by
      rw [pow_mul, pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (by decide : (0 : ℕ) ≤ 9 ^ 2) (by decide : (9 : ℕ) ^ 2 ≤ 2 * 8 ^ 2) t
    exact Nat.mul_le_mul_left _ h'
  exact (Fintype.equivFin _).toEmbedding.trans
    ((Fin.castLEEmb h).trans (Fintype.equivFin _).symm.toEmbedding)

variable {Ω : Type*} [Fintype Ω] [LinearOrder S]

/-- Boundary cluster families satisfy the required count once they are
disjoint and each of their members has a boundary-rooted connected walk. -/
theorem boundaryFamilyEncoding (star : S → S → Prop)
    (symm : ∀ a b, star a b → star b a) (step : S → Fin 8 → S)
    (hstep : ∀ u v, star u v → ∃ d, step u d = v) (boundary : Finset S)
    (clusters : Ω → Finset (Finset S))
    (disj : ∀ ω, (↑(clusters ω) : Set (Finset S)).PairwiseDisjoint id)
    (roots : ∀ ω C, C ∈ clusters ω → ∃ root ∈ boundary, root ∈ C ∧
      ∀ v ∈ C, Relation.ReflTransGen (fun a b => a ∈ C ∧ b ∈ C ∧ star a b) root v)
    (t : ℕ) : Nonempty (↥(familiesOfSize clusters t) ↪ FamilyCode boundary t) := by
  let : DecidableEq S := Classical.decEq S
  have h (F : ↥(familiesOfSize clusters t)) :
      ∃ c : PackedAnimalCode boundary t, readAnimalCode step boundary t c = F.val := by
    obtain ⟨he, ht⟩ := Finset.mem_filter.mp F.property
    obtain ⟨ω, _, hω⟩ := Finset.mem_image.mp he
    have hdisj : (↑F.val : Set (Finset S)).PairwiseDisjoint id := hω ▸ disj ω
    have hr : ∀ C ∈ F.val, ∃ root ∈ boundary, root ∈ C ∧
        ∀ v ∈ C, Relation.ReflTransGen (fun a b => a ∈ C ∧ b ∈ C ∧ star a b) root v :=
      hω ▸ roots ω
    change (clusterUnion F.val).card = t at ht
    have heq := congrArg (fun m => ∃ c : PackedAnimalCode boundary m,
      readAnimalCode step boundary m c = F.val) ht
    exact heq.mp (exists_packedAnimalCode star symm step hstep boundary F.val hdisj hr)
  let enc : ↥(familiesOfSize clusters t) ↪ PackedAnimalCode boundary t :=
    ⟨fun F => (h F).choose, fun F G he => by
      change (h F).choose = (h G).choose at he
      apply Subtype.ext
      exact (h F).choose_spec.symm.trans
        ((congrArg (readAnimalCode step boundary t) he).trans (h G).choose_spec)⟩
  exact ⟨enc.trans (packed_to_family_code boundary t)⟩

/-- Boundary shadow with disjoint rooted clusters and the planar separator.
The rooted-animal family count is derived from the traversal encoding. -/
theorem boundary_shadow_of_rooted_clusters [Fintype S] (μ : Ω → ℝ)
    (hμ : ∀ ω, 0 ≤ μ ω) (hm : ∑ ω, μ ω = 1)
    (adj star : S → S → Prop) (symm : ∀ a b, star a b → star b a) (step : S → Fin 8 → S)
    (hstep : ∀ u v, star u v → ∃ d, step u d = v)
    (bad : S → Ω → Prop) (side : Fin 4 → Finset S)
    (shadow : Finset S → Fin 4 → Finset S) (clusters : Ω → Finset (Finset S))
    (N : ℕ) (hN : 0 < N) (hsides : ∀ i, N ≤ (side i).card)
    (hshadow : ∀ ω C, C ∈ clusters ω → ∀ i, (shadow C i).card ≤ 3 * C.card)
    (disj : ∀ ω, (↑(clusters ω) : Set (Finset S)).PairwiseDisjoint id)
    (hbad : ∀ ω, allBad bad (clusterUnion (clusters ω)) ω)
    (hboundary_bad : ∀ ω i x, x ∈ side i → bad x ω → x ∈ sideShadow shadow (clusters ω) i)
    (separator : ∀ ω i j x y, x ∈ side i → y ∈ side j → ¬ bad x ω → ¬ bad y ω →
      ¬ goodReach adj bad ω x y → ∃ C ∈ clusters ω,
        N ≤ C.card ∨ x ∈ shadow C i ∨ y ∈ shadow C j)
    (hjoint : ∀ A, eventMass μ (allBad bad A) ≤ (1 / (2 : ℝ) ^ 512) ^ A.card)
    (boundary : Finset S) (hboundary : boundary.card ≤ 5 * N)
    (roots : ∀ ω C, C ∈ clusters ω → ∃ root ∈ boundary, root ∈ C ∧
      ∀ v ∈ C, Relation.ReflTransGen (fun a b => a ∈ C ∧ b ∈ C ∧ star a b) root v) :
    1 - 2 * (1 / 2 : ℝ) ^ (10 * N) ≤ eventMass μ (goodBoundary adj bad side N) :=
  boundary_shadow_of_separator_and_codes μ hμ hm adj bad side shadow clusters N hN hsides
    hshadow disj hbad hboundary_bad separator hjoint boundary hboundary
    (fun t => Classical.choice (boundaryFamilyEncoding star symm step hstep boundary clusters disj roots t))

end
end PaperA.FiniteBadEvents
-/
-- P1 END PaperA.BoundaryAnimalFamilies

-- P1 SOURCE PaperA.BoundaryShadow block
/-
module

public import PaperA.FiniteBadEvents

/-! Appendix U's boundary-shadow argument, with the planar separator and
the rooted-animal encoding stated as explicit inputs. -/

@[expose] public section
namespace PaperA.FiniteBadEvents

noncomputable section
open scoped BigOperators Classical

variable {Ω S : Type*} [Fintype Ω] [Fintype S]

def goodReach (adj : S → S → Prop) (bad : S → Ω → Prop) (ω : Ω) : S → S → Prop :=
  Relation.ReflTransGen (fun u v => adj u v ∧ ¬ bad u ω ∧ ¬ bad v ω)

/-- One good nearest-neighbor component contains all but at most
3N/32 sites of each side. -/
def goodBoundary (adj : S → S → Prop) (bad : S → Ω → Prop) (side : Fin 4 → Finset S)
    (N : ℕ) (ω : Ω) : Prop :=
  ∃ x, ¬ bad x ω ∧ ∀ i, 32 * ((side i).filter (fun y => ¬ goodReach adj bad ω x y)).card ≤ 3 * N

def clusterUnion (family : Finset (Finset S)) : Finset S := family.biUnion id

def sideShadow (shadow : Finset S → Fin 4 → Finset S) (family : Finset (Finset S))
    (i : Fin 4) : Finset S := family.biUnion (fun C => shadow C i)

omit [Fintype Ω] [Fintype S] in
theorem goodBoundary_of_small_shadow (adj : S → S → Prop) (bad : S → Ω → Prop)
    (side : Fin 4 → Finset S) (shadow : Finset S → Fin 4 → Finset S) (N : ℕ) (hN : 0 < N)
    (hsides : ∀ i, N ≤ (side i).card) (ω : Ω) (family : Finset (Finset S))
    (hsize : 32 * (clusterUnion family).card ≤ N)
    (hshadow : ∀ C ∈ family, ∀ i, (shadow C i).card ≤ 3 * C.card)
    (hdisj : (↑family : Set (Finset S)).PairwiseDisjoint id)
    (hbad : ∀ i x, x ∈ side i → bad x ω → x ∈ sideShadow shadow family i)
    (hseparator : ∀ i j x y, x ∈ side i → y ∈ side j → ¬ bad x ω → ¬ bad y ω →
      ¬ goodReach adj bad ω x y → ∃ C ∈ family,
        N ≤ C.card ∨ x ∈ shadow C i ∨ y ∈ shadow C j) :
    goodBoundary adj bad side N ω := by
  have hcount (i : Fin 4) : (sideShadow shadow family i).card ≤ 3 * (clusterUnion family).card := by
    calc
      _ ≤ ∑ C ∈ family, (shadow C i).card := Finset.card_biUnion_le
      _ ≤ ∑ C ∈ family, 3 * C.card := Finset.sum_le_sum (fun C hC => hshadow C hC i)
      _ = _ := by rw [← Finset.mul_sum, clusterUnion, Finset.card_biUnion hdisj]; rfl
  have hlt : (sideShadow shadow family 0).card < (side 0).card := by
    have h := hcount 0
    have h' := hsides 0
    omega
  have hx : ((side 0) \ sideShadow shadow family 0).Nonempty := by
    apply Finset.sdiff_nonempty.mpr
    exact fun h => (not_le_of_gt hlt) (Finset.card_le_card h)
  obtain ⟨x, hx⟩ := hx
  obtain ⟨hx0, hxs⟩ := Finset.mem_sdiff.mp hx
  have hgood : ¬ bad x ω := fun h => hxs (hbad 0 x hx0 h)
  refine ⟨x, hgood, fun i => ?_⟩
  have hsub : (side i).filter (fun y => ¬ goodReach adj bad ω x y) ⊆
      sideShadow shadow family i := by
    intro y hy
    obtain ⟨hyI, hsep⟩ := Finset.mem_filter.mp hy
    by_contra hyS
    have hyG : ¬ bad y ω := fun h => hyS (hbad i y hyI h)
    obtain ⟨C, hC, hcases⟩ := hseparator 0 i x y hx0 hyI hgood hyG hsep
    rcases hcases with hlarge | hxC | hyC
    · have hCsub : C ⊆ clusterUnion family :=
        fun u hu => Finset.mem_biUnion.mpr ⟨C, hC, hu⟩
      have h := Finset.card_le_card hCsub
      omega
    · exact hxs (Finset.mem_biUnion.mpr ⟨C, hC, hxC⟩)
    · exact hyS (Finset.mem_biUnion.mpr ⟨C, hC, hyC⟩)
  have h := Finset.card_le_card hsub
  have hi := hcount i
  omega

def familiesOfSize (clusters : Ω → Finset (Finset S)) (t : ℕ) : Finset (Finset (Finset S)) :=
  (Finset.univ.image clusters).filter (fun F => (clusterUnion F).card = t)

/-- The boundary root set, the cuts between positive cluster sizes, and the
direction word of the rooted traversals used to encode a cluster family. -/
abbrev FamilyCode (boundary : Finset S) (t : ℕ) :=
  Finset (↥boundary) × Finset (Fin t) × (Fin (2 * t) → Fin 8)

/-- The union bound for actual distinct-site supports, using a rooted-animal
code for every realizable family. No bound is charged to a code with
intersecting or otherwise unrealizable cluster descriptions. -/
theorem boundaryCluster_tail_of_codes (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    (bad : S → Ω → Prop) (clusters : Ω → Finset (Finset S))
    (hbad : ∀ ω, allBad bad (clusterUnion (clusters ω)) ω)
    (hjoint : ∀ A, eventMass μ (allBad bad A) ≤ (1 / (2 : ℝ) ^ 512) ^ A.card)
    (N : ℕ) (boundary : Finset S) (hboundary : boundary.card ≤ 5 * N)
    (code : ∀ t, ↥(familiesOfSize clusters t) ↪ FamilyCode boundary t) :
    eventMass μ (fun ω => N < 32 * (clusterUnion (clusters ω)).card) ≤
      2 * (1 / 2 : ℝ) ^ (10 * N) := by
  let H := N / 32 + 1
  let M := Fintype.card S + 1
  let sets j := (familiesOfSize clusters (H + j)).image clusterUnion
  have size (j : ℕ) (A : Finset S) (hA : A ∈ sets j) : A.card = H + j := by
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hA
    exact (Finset.mem_filter.mp hF).2
  have cover (ω : Ω) (hw : N < 32 * (clusterUnion (clusters ω)).card) :
      ∃ j ∈ Finset.range M, ∃ A ∈ sets j, allBad bad A ω := by
    let t := (clusterUnion (clusters ω)).card
    have ht : H ≤ t := by unfold H t; omega
    have hcard : t ≤ Fintype.card S := Finset.card_le_univ _
    have he : H + (t - H) = t := Nat.add_sub_of_le ht
    refine ⟨t - H, Finset.mem_range.mpr (by unfold M; omega), clusterUnion (clusters ω), ?_, hbad ω⟩
    apply Finset.mem_image.mpr
    refine ⟨clusters ω, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨ω, Finset.mem_univ _, rfl⟩, ?_⟩, rfl⟩
    exact he.symm
  have hcode (t : ℕ) : (familiesOfSize clusters t).card ≤ 2 ^ (5 * N) * 128 ^ t := by
    have h := Fintype.card_le_of_injective (code t) (code t).injective
    rw [Fintype.card_coe] at h
    apply h.trans
    simp only [FamilyCode, Fintype.card_prod, Fintype.card_finset, Fintype.card_coe,
      Fintype.card_fin, Fintype.card_fun]
    rw [pow_mul, ← pow_mul, pow_mul]
    have hroot : 2 ^ boundary.card ≤ (2 : ℕ) ^ (5 * N) := pow_le_pow_right₀ (by decide) hboundary
    calc
      _ = 2 ^ boundary.card * (2 ^ t * (8 ^ 2) ^ t) := by ac_rfl
      _ = 2 ^ boundary.card * 128 ^ t := by rw [← mul_pow]; norm_num
      _ ≤ _ := Nat.mul_le_mul_right _ hroot
  have hcount (j : ℕ) : ((sets j).card : ℝ) ≤ (2 : ℝ) ^ (5 * N) * 128 ^ (H + j) := by
    exact_mod_cast Finset.card_image_le.trans (hcode (H + j))
  let q : ℝ := (1 / 2 : ℝ) ^ 505
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq' : q ≤ 1 / 2 := by
    simpa [q] using (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num) (by decide : 1 ≤ 505))
  have hratio : (128 : ℝ) * (1 / (2 : ℝ) ^ 512) = q := by
    change (128 : ℝ) * (1 / 2 ^ 512) = (1 / 2) ^ 505
    rw [show (128 : ℝ) = 2 ^ 7 by norm_num, show 512 = 7 + 505 by decide, pow_add, div_pow]
    field_simp
  have hfactor : (2 : ℝ) ^ (5 * N) * q ^ H ≤ (1 / 2 : ℝ) ^ (10 * N) := by
    have he : 15 * N ≤ 505 * H := by unfold H; omega
    change (2 : ℝ) ^ (5 * N) * ((1 / 2 : ℝ) ^ 505) ^ H ≤ _
    rw [← pow_mul]
    calc
      _ ≤ (2 : ℝ) ^ (5 * N) * (1 / 2 : ℝ) ^ (15 * N) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) he) (by positivity)
      _ = _ := by
        rw [show 15 * N = 5 * N + 10 * N by omega, pow_add, ← mul_assoc, ← mul_pow]
        norm_num
  calc
    _ ≤ ∑ j ∈ Finset.range M, ((sets j).card : ℝ) * (1 / (2 : ℝ) ^ 512) ^ (H + j) :=
      eventMass_le_counted_bad_sets hμ bad _ hjoint H M sets size cover
    _ ≤ ∑ j ∈ Finset.range M, ((2 : ℝ) ^ (5 * N) * q ^ H) * q ^ j := by
      apply Finset.sum_le_sum
      intro j _
      calc
        _ ≤ ((2 : ℝ) ^ (5 * N) * 128 ^ (H + j)) * (1 / (2 : ℝ) ^ 512) ^ (H + j) :=
          mul_le_mul_of_nonneg_right (hcount j) (by positivity)
        _ = _ := by rw [mul_assoc, ← mul_pow, hratio, pow_add, mul_assoc]
    _ = ((2 : ℝ) ^ (5 * N) * q ^ H) * ∑ j ∈ Finset.range M, q ^ j := (Finset.mul_sum ..).symm
    _ ≤ (1 / 2 : ℝ) ^ (10 * N) * 2 :=
      mul_le_mul hfactor (finite_geometric_le_two hq hq' M)
        (Finset.sum_nonneg fun _ _ => pow_nonneg hq _) (by positivity)
    _ = _ := mul_comm _ _

/-- Ae:lem:shadow conditional on the planar matching-pair separation and
the finite family encoding. The same component is used for all four sides. -/
theorem boundary_shadow_of_separator_and_codes (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (hm : ∑ ω, μ ω = 1)
    (adj : S → S → Prop) (bad : S → Ω → Prop) (side : Fin 4 → Finset S)
    (shadow : Finset S → Fin 4 → Finset S) (clusters : Ω → Finset (Finset S))
    (N : ℕ) (hN : 0 < N) (hsides : ∀ i, N ≤ (side i).card)
    (hshadow : ∀ ω C, C ∈ clusters ω → ∀ i, (shadow C i).card ≤ 3 * C.card)
    (hdisj : ∀ ω, (↑(clusters ω) : Set (Finset S)).PairwiseDisjoint id)
    (hbad : ∀ ω, allBad bad (clusterUnion (clusters ω)) ω)
    (hboundary_bad : ∀ ω i x, x ∈ side i → bad x ω → x ∈ sideShadow shadow (clusters ω) i)
    (hseparator : ∀ ω i j x y, x ∈ side i → y ∈ side j → ¬ bad x ω → ¬ bad y ω →
      ¬ goodReach adj bad ω x y → ∃ C ∈ clusters ω,
        N ≤ C.card ∨ x ∈ shadow C i ∨ y ∈ shadow C j)
    (hjoint : ∀ A, eventMass μ (allBad bad A) ≤ (1 / (2 : ℝ) ^ 512) ^ A.card)
    (boundary : Finset S) (hboundary : boundary.card ≤ 5 * N)
    (code : ∀ t, ↥(familiesOfSize clusters t) ↪ FamilyCode boundary t) :
    1 - 2 * (1 / 2 : ℝ) ^ (10 * N) ≤ eventMass μ (goodBoundary adj bad side N) := by
  have hfail : eventMass μ (fun ω => ¬ goodBoundary adj bad side N ω) ≤
      eventMass μ (fun ω => N < 32 * (clusterUnion (clusters ω)).card) := by
    apply eventMass_mono hμ
    intro ω hω
    by_contra! hsmall
    exact hω (goodBoundary_of_small_shadow adj bad side shadow N hN hsides ω (clusters ω) hsmall
      (hshadow ω) (hdisj ω) (hboundary_bad ω) (hseparator ω))
  have htail := hfail.trans (boundaryCluster_tail_of_codes μ hμ bad clusters hbad hjoint N boundary hboundary code)
  have htotal := eventMass_compl μ (goodBoundary adj bad side N)
  linarith

end
end PaperA.FiniteBadEvents
-/
-- P1 END PaperA.BoundaryShadow

-- P1 SOURCE PaperA.BoundaryShadowGeometry block
/-
module

public import PaperA.BoundaryAnimalFamilies
public import Mathlib.Order.Interval.Finset.Nat

/-! Projection and one-site widening of the boundary shadow. The remaining
deterministic input is the planar separator for two good boundary sites. -/

@[expose] public section
namespace PaperA.FiniteBadEvents

noncomputable section
open scoped Classical BigOperators

variable {S : Type*}

/-- Side points within one coordinate unit of the cluster's projection. -/
def projectedShadow (side : Finset S) (axis : S → ℕ) (C : Finset S) : Finset S :=
  side.filter fun x => ∃ c ∈ C, axis c ≤ axis x + 1 ∧ axis x ≤ axis c + 1

private theorem reverse_reach {r : S → S → Prop} (symm : ∀ a b, r a b → r b a)
    {x y : S} (p : Relation.ReflTransGen r x y) : Relation.ReflTransGen r y x := by
  induction p with
  | refl => exact .refl
  | tail _ link ih => exact (Relation.ReflTransGen.single (symm _ _ link)).trans ih

/-- The projection of a star-connected set is an integer interval. -/
theorem projection_eq_Icc_of_connected (star : S → S → Prop) (symm : ∀ a b, star a b → star b a)
    (axis : S → ℕ) (unit : ∀ a b, star a b → axis b ≤ axis a + 1)
    (C : Finset S) (root : S) (hroot : root ∈ C)
    (connected : ∀ v ∈ C, Relation.ReflTransGen (fun a b => a ∈ C ∧ b ∈ C ∧ star a b) root v) :
    ∃ lo hi : ℕ, C.image axis = Finset.Icc lo hi ∧ lo ≤ hi := by
  let proj := C.image axis
  have hn : proj.Nonempty := ⟨axis root, Finset.mem_image_of_mem axis hroot⟩
  let lo := proj.min' hn
  let hi := proj.max' hn
  have hlo : lo ∈ proj := Finset.min'_mem _ _
  have hhi : hi ∈ proj := Finset.max'_mem _ _
  have hlohi : lo ≤ hi := Finset.min'_le _ _ hhi
  refine ⟨lo, hi, ?_, hlohi⟩
  ext j
  constructor
  · intro hj
    change j ∈ proj at hj
    exact Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hj, Finset.le_max' _ _ hj⟩
  · intro hj
    obtain ⟨hj₀, hj₁⟩ := Finset.mem_Icc.mp hj
    obtain ⟨a, ha, hea⟩ := Finset.mem_image.mp hlo
    obtain ⟨b, hb, heb⟩ := Finset.mem_image.mp hhi
    have rev := reverse_reach (fun u v huv => ⟨huv.2.1, huv.1, symm u v huv.2.2⟩) (connected a ha)
    obtain ⟨_, _, p⟩ := exists_siteWalkTo_of_reach (rev.trans (connected b hb))
    obtain ⟨v, hmem, hv⟩ := p.visits_level axis (fun u v h => unit u v h.2.2) j
      (hea.symm ▸ hj₀) (heb.symm ▸ hj₁)
    have hC := p.allBad_of_links (fun x (_ : Unit) => x ∈ C) () ha (fun _ _ h => h.2.1)
    exact Finset.mem_image.mpr ⟨v, hC v hmem, hv⟩

/-- On the side, the shadow is exactly the projected interval widened
by one at each endpoint and clipped to the side. -/
theorem mem_projectedShadow_iff {side C : Finset S} {axis : S → ℕ} {lo hi : ℕ}
    (he : C.image axis = Finset.Icc lo hi) (hlohi : lo ≤ hi) (x : S) :
    x ∈ projectedShadow side axis C ↔ x ∈ side ∧ lo - 1 ≤ axis x ∧ axis x ≤ hi + 1 := by
  constructor
  · intro hx
    obtain ⟨hx, c, hc, hcv, hvc⟩ := Finset.mem_filter.mp hx
    have hmem : axis c ∈ C.image axis := Finset.mem_image_of_mem axis hc
    rw [he] at hmem
    obtain ⟨hclo, hchi⟩ := Finset.mem_Icc.mp hmem
    exact ⟨hx, by omega, by omega⟩
  · rintro ⟨hx, hxlo, hxhi⟩
    apply Finset.mem_filter.mpr
    refine ⟨hx, ?_⟩
    have cover (j : ℕ) (hjlo : lo ≤ j) (hjhi : j ≤ hi)
        (hjx : j ≤ axis x + 1) (hxj : axis x ≤ j + 1) :
        ∃ c ∈ C, axis c ≤ axis x + 1 ∧ axis x ≤ axis c + 1 := by
      have hmem : j ∈ C.image axis := he.symm ▸ Finset.mem_Icc.mpr ⟨hjlo, hjhi⟩
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hmem
      exact ⟨c, hc, hjx, hxj⟩
    by_cases h : axis x < lo
    · exact cover lo le_rfl hlohi (by omega) (by omega)
    · by_cases h' : hi < axis x
      · exact cover hi hlohi le_rfl (by omega) hxhi
      · exact cover (axis x) (by omega) (by omega) (by omega) (by omega)

/-- Projection onto a side and widening by one at either end removes at
most three times the number of sites in the star cluster. -/
theorem projectedShadow_card_le (star : S → S → Prop) (symm : ∀ a b, star a b → star b a)
    (axis : S → ℕ) (unit : ∀ a b, star a b → axis b ≤ axis a + 1)
    (side : Finset S) (inj : Set.InjOn axis (↑side : Set S))
    (C : Finset S) (root : S) (hroot : root ∈ C)
    (connected : ∀ v ∈ C, Relation.ReflTransGen (fun a b => a ∈ C ∧ b ∈ C ∧ star a b) root v) :
    (projectedShadow side axis C).card ≤ 3 * C.card := by
  obtain ⟨lo, hi, he, hlohi⟩ := projection_eq_Icc_of_connected star symm axis unit C root hroot connected
  let shadow := projectedShadow side axis C
  have hinj : Set.InjOn axis (↑shadow : Set S) := fun _ hx _ hy h =>
    inj ((Finset.mem_filter.mp hx).1) ((Finset.mem_filter.mp hy).1) h
  have hsub : shadow.image axis ⊆ Finset.Icc (lo - 1) (hi + 1) := by
    intro j hj
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_Icc.mpr ((mem_projectedShadow_iff he hlohi v).mp hv).2
  have hc : 0 < C.card := Finset.card_pos.mpr ⟨root, hroot⟩
  calc
    _ = (shadow.image axis).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Icc (lo - 1) (hi + 1)).card := Finset.card_le_card hsub
    _ ≤ (C.image axis).card + 2 := by rw [he, Nat.card_Icc, Nat.card_Icc]; omega
    _ ≤ _ := by have h := Finset.card_image_le (s := C) (f := axis); omega

variable {Ω : Type*} [Fintype Ω] [Fintype S] [LinearOrder S]

/-- Boundary-shadow inequality with the actual enlarged projections.
The planar separator and the description of the boundary star clusters
are the remaining deterministic inputs. -/
theorem boundary_shadow_of_projected_clusters (μ : Ω → ℝ)
    (hμ : ∀ ω, 0 ≤ μ ω) (hm : ∑ ω, μ ω = 1)
    (adj star : S → S → Prop) (symm : ∀ a b, star a b → star b a) (step : S → Fin 8 → S)
    (hstep : ∀ u v, star u v → ∃ d, step u d = v)
    (bad : S → Ω → Prop) (side : Fin 4 → Finset S) (axis : Fin 4 → S → ℕ)
    (unit : ∀ i u v, star u v → axis i v ≤ axis i u + 1)
    (inj : ∀ i, Set.InjOn (axis i) (↑(side i) : Set S))
    (clusters : Ω → Finset (Finset S))
    (N : ℕ) (hN : 0 < N) (hsides : ∀ i, N ≤ (side i).card)
    (disj : ∀ ω, (↑(clusters ω) : Set (Finset S)).PairwiseDisjoint id)
    (hbad : ∀ ω, allBad bad (clusterUnion (clusters ω)) ω)
    (boundary_cover : ∀ ω i x, x ∈ side i → bad x ω → ∃ C ∈ clusters ω, x ∈ C)
    (separator : ∀ ω i j x y, x ∈ side i → y ∈ side j → ¬ bad x ω → ¬ bad y ω →
      ¬ goodReach adj bad ω x y → ∃ C ∈ clusters ω, N ≤ C.card ∨
        x ∈ projectedShadow (side i) (axis i) C ∨ y ∈ projectedShadow (side j) (axis j) C)
    (hjoint : ∀ A, eventMass μ (allBad bad A) ≤ (1 / (2 : ℝ) ^ 512) ^ A.card)
    (boundary : Finset S) (hboundary : boundary.card ≤ 5 * N)
    (roots : ∀ ω C, C ∈ clusters ω → ∃ root ∈ boundary, root ∈ C ∧
      ∀ v ∈ C, Relation.ReflTransGen (fun a b => a ∈ C ∧ b ∈ C ∧ star a b) root v) :
    1 - 2 * (1 / 2 : ℝ) ^ (10 * N) ≤ eventMass μ (goodBoundary adj bad side N) := by
  let : DecidableEq S := Classical.decEq S
  let shadow (C : Finset S) (i : Fin 4) := projectedShadow (side i) (axis i) C
  apply boundary_shadow_of_rooted_clusters μ hμ hm adj star symm step hstep bad side shadow clusters
    N hN hsides _ disj hbad _ separator hjoint boundary hboundary roots
  · intro ω C hC i
    obtain ⟨root, _, hroot, conn⟩ := roots ω C hC
    exact projectedShadow_card_le star symm (axis i) (unit i) (side i) (inj i) C root hroot conn
  · intro ω i x hx hxb
    obtain ⟨C, hC, h⟩ := boundary_cover ω i x hx hxb
    exact Finset.mem_biUnion.mpr ⟨C, hC, Finset.mem_filter.mpr ⟨hx, x, h, by omega, by omega⟩⟩

end
end PaperA.FiniteBadEvents
-/
-- P1 END PaperA.BoundaryShadowGeometry

-- P1 SOURCE PaperA.RectangleBadArc block
/-
module

public import PaperA.RectanglePerimeterBox
public import PaperA.SlabFineBoundarySites

/-! A nearest-neighbor separation between two good boundary sites forces
one bad star component to touch both intervening perimeter arcs. -/

@[expose] public section
namespace PaperA.FiniteBadEvents.RectangleContour

noncomputable section
open scoped Classical

abbrev rectanglePoint {W H : ℕ} (p : RectangleSite W H) : GridPoint :=
  (p.1.val, p.2.val)

private def siteAt (W H : ℕ) (p : GridPoint) : RectangleSite (W + 1) (H + 1) :=
  (⟨p.1 % (W + 1), Nat.mod_lt _ (by omega)⟩, ⟨p.2 % (H + 1), Nat.mod_lt _ (by omega)⟩)

private theorem siteAt_point {W H : ℕ} {p : GridPoint} (hx : p.1 ≤ W) (hy : p.2 ≤ H) :
    rectanglePoint (siteAt W H p) = p := by
  exact Prod.ext (Nat.mod_eq_of_lt (by omega)) (Nat.mod_eq_of_lt (by omega))

private theorem siteAt_rectanglePoint {W H : ℕ} (p : RectangleSite (W + 1) (H + 1)) :
    siteAt W H (rectanglePoint p) = p := by
  exact Prod.ext (Fin.ext (Nat.mod_eq_of_lt p.1.isLt)) (Fin.ext (Nat.mod_eq_of_lt p.2.isLt))

private theorem gridNearest_symm' {p q : GridPoint} (h : gridNearest p q) : gridNearest q p := by
  rcases h with ⟨h, p⟩ | ⟨h, p⟩
  · exact Or.inl ⟨h.symm, p.symm⟩
  · exact Or.inr ⟨h.symm, p.symm⟩

private theorem edge_nearest' (e : Edge) : gridNearest e.2 (upper e) := by
  obtain ⟨d,x,y⟩ := e
  cases d
  · exact Or.inr ⟨rfl, Or.inl rfl⟩
  · exact Or.inl ⟨rfl, Or.inl rfl⟩

private theorem jump_ends (c : Color) (e : Edge) :
    jump c e = c e.2.1 e.2.2 + c (upper e).1 (upper e).2 := by
  obtain ⟨d,_,_⟩ := e
  cases d <;> rfl

variable {W H : ℕ}

private abbrev reached (bad : RectangleSite (W + 1) (H + 1) → Prop)
    (a : RectangleSite (W + 1) (H + 1)) (p : GridPoint) :=
  goodReach rectangleNearest (fun v (_ : Unit) => bad v) () a (siteAt W H p)

private def color (bad : RectangleSite (W + 1) (H + 1) → Prop)
    (a : RectangleSite (W + 1) (H + 1)) : Color :=
  fun x y => if reached bad a (x,y) then 1 else 0

private def badEnd (bad : RectangleSite (W + 1) (H + 1) → Prop)
    (a : RectangleSite (W + 1) (H + 1)) (e : Edge) : GridPoint :=
  if reached bad a e.2 then upper e else e.2

private theorem reached_good {bad : RectangleSite (W + 1) (H + 1) → Prop}
    {a : RectangleSite (W + 1) (H + 1)} (ha : ¬bad a) {p : GridPoint}
    (reach : reached bad a p) : ¬bad (siteAt W H p) := by
  have hr : Relation.ReflTransGen (fun u v => rectangleNearest u v ∧ ¬bad u ∧ ¬bad v)
      a (siteAt W H p) := reach
  cases hr with
  | refl => exact ha
  | tail _ step => exact step.2.2

private theorem badEnd_bad {bad : RectangleSite (W + 1) (H + 1) → Prop}
    {a : RectangleSite (W + 1) (H + 1)} (ha : ¬bad a) (e : Edge)
    (hlx : e.2.1 ≤ W) (hly : e.2.2 ≤ H) (hux : (upper e).1 ≤ W) (huy : (upper e).2 ≤ H)
    (hj : jump (color bad a) e ≠ 0) : bad (siteAt W H (badEnd bad a e)) := by
  have hn : rectangleNearest (siteAt W H e.2) (siteAt W H (upper e)) := by
    change gridNearest (rectanglePoint (siteAt W H e.2)) (rectanglePoint (siteAt W H (upper e)))
    rw [siteAt_point hlx hly, siteAt_point hux huy]
    exact edge_nearest' e
  rw [jump_ends] at hj
  change (if reached bad a e.2 then (1 : ZMod 2) else 0) +
    (if reached bad a (upper e) then (1 : ZMod 2) else 0) ≠ 0 at hj
  unfold badEnd
  split
  · rename_i h
    by_contra hb
    have hr : reached bad a (upper e) := h.tail ⟨hn, reached_good ha h, hb⟩
    exact hj (by simp [h, hr, bit_add_self])
  · rename_i h
    have hr : reached bad a (upper e) := by
      by_contra h'
      exact hj (by simp [h, h'])
    by_contra hb
    have h' : reached bad a e.2 := hr.tail ⟨gridNearest_symm' hn, reached_good ha hr, hb⟩
    exact h h'

private def inSquare (x y : ℕ) (p : GridPoint) : Prop :=
  x ≤ p.1 ∧ p.1 ≤ x + 1 ∧ y ≤ p.2 ∧ p.2 ≤ y + 1

private theorem squareEnds {x y : ℕ} {e : Edge} (he : onSquare x y e) :
    inSquare x y e.2 ∧ inSquare x y (upper e) := by
  rcases he with rfl | rfl | rfl | rfl <;> simp [inSquare, horizontal, vertical, upper]

private theorem badEnd_star_step {bad : RectangleSite (W + 1) (H + 1) → Prop}
    {a : RectangleSite (W + 1) (H + 1)} (ha : ¬bad a) {e f : Edge}
    (he : cutStep (color bad a) W H e f) :
    Relation.ReflTransGen (rectangleBadStarLink bad)
      (siteAt W H (badEnd bad a e)) (siteAt W H (badEnd bad a f)) := by
  obtain ⟨hje, hjf, x, hx, y, hy, he, hf⟩ := he
  have hdata (g : Edge) (hj : jump (color bad a) g ≠ 0) (hg : onSquare x y g) :
      inSquare x y (rectanglePoint (siteAt W H (badEnd bad a g))) ∧ bad (siteAt W H (badEnd bad a g)) := by
    obtain ⟨hl, hh⟩ := squareEnds hg
    have hu : inSquare x y (badEnd bad a g) := by
      unfold badEnd
      split
      · exact hh
      · exact hl
    unfold inSquare at hl hh hu
    rw [siteAt_point (by omega : (badEnd bad a g).1 ≤ W) (by omega : (badEnd bad a g).2 ≤ H)]
    exact ⟨hu, badEnd_bad ha g (by omega) (by omega) (by omega) (by omega) hj⟩
  obtain ⟨heS, heB⟩ := hdata e hje he
  obtain ⟨hfS, hfB⟩ := hdata f hjf hf
  by_cases eq : siteAt W H (badEnd bad a e) = siteAt W H (badEnd bad a f)
  · rw [eq]
  · unfold inSquare at heS hfS
    dsimp only [rectanglePoint] at heS hfS
    exact .single ⟨⟨eq, by omega, by omega, by omega, by omega⟩, heB, hfB⟩

private theorem badEnd_perimeter {bad : RectangleSite (W + 1) (H + 1) → Prop}
    {a : RectangleSite (W + 1) (H + 1)} (ha : ¬bad a) (hW : 0 < W) (hH : 0 < H)
    {t : ℕ} (ht : t < perimeterLength W H) (hj : jump (color bad a) (perimeterEdge W H t) ≠ 0) :
    let b := siteAt W H (badEnd bad a (perimeterEdge W H t))
    bad b ∧ ∃ i < perimeterLength W H, perimeterVertex W H i = rectanglePoint b ∧
      (i = t ∨ i = t + 1 ∨ (t + 1 = perimeterLength W H ∧ i = 0)) := by
  let e := perimeterEdge W H t
  have hnext : t + 1 ≤ perimeterLength W H := by omega
  have hp := boundaryVertex_perimeterVertex ht.le
  have hq := boundaryVertex_perimeterVertex hnext
  have ends := perimeterEdge_endpoints hW hH ht
  change (e.2 = _ ∧ upper e = _) ∨ (e.2 = _ ∧ upper e = _) at ends
  have hl : boundaryVertex W H e.2 := ends.elim (fun h => h.1.symm ▸ hp) (fun h => h.1.symm ▸ hq)
  have hu : boundaryVertex W H (upper e) := ends.elim (fun h => h.2.symm ▸ hq) (fun h => h.2.symm ▸ hp)
  refine ⟨badEnd_bad ha e hl.1 hl.2.1 hu.1 hu.2.1 hj, ?_⟩
  have loc : badEnd bad a e = perimeterVertex W H t ∨ badEnd bad a e = perimeterVertex W H (t + 1) := by
    unfold badEnd
    split
    · exact ends.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)
    · exact ends.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  change ∃ i < perimeterLength W H, perimeterVertex W H i = rectanglePoint (siteAt W H (badEnd bad a e)) ∧ _
  rcases loc with h | h <;> rw [h]
  · rw [siteAt_point hp.1 hp.2.1]
    exact ⟨t, ht, rfl, Or.inl rfl⟩
  · rw [siteAt_point hq.1 hq.2.1]
    by_cases hlt : t + 1 < perimeterLength W H
    · exact ⟨t + 1, hlt, rfl, Or.inr (Or.inl rfl)⟩
    · have heq : t + 1 = perimeterLength W H := by omega
      refine ⟨0, by omega, ?_, Or.inr (Or.inr ⟨heq,rfl⟩)⟩
      rw [heq, perimeterVertex_zero hW, perimeterVertex_length]

private theorem box_of_alternating {W H a b u v : ℕ} (hb : b < perimeterLength W H)
    (hv : v < perimeterLength W H) (hu : a < u ∧ u < b) (hs : v < a ∨ b < v) :
    let p := perimeterVertex W H u
    let q := perimeterVertex W H v
    spansRectangle W H p q ∨ betweenCoords p q (perimeterVertex W H a) ∨
      betweenCoords p q (perimeterVertex W H b) := by
  dsimp only
  by_cases hspan : spansRectangle W H (perimeterVertex W H u) (perimeterVertex W H v)
  · exact Or.inl hspan
  right
  rcases hs with hs | hs
  · have hn : ¬spansRectangle W H (perimeterVertex W H v) (perimeterVertex W H u) :=
      fun h => hspan (spansRectangle_symm h)
    rcases perimeter_arc_in_box (by omega : v ≤ u) (by omega) hn with hi | ho
    · exact Or.inl (betweenCoords_symm (hi a (by omega) (by omega)))
    · exact Or.inr (betweenCoords_symm (ho b hb (Or.inr hu.2.le)))
  · rcases perimeter_arc_in_box (by omega : u ≤ v) hv hspan with hi | ho
    · exact Or.inr (hi b (by omega) (by omega))
    · exact Or.inl (ho a (by omega) (Or.inl hu.1.le))

private theorem no_reach_symm {bad : RectangleSite (W + 1) (H + 1) → Prop}
    {a b : RectangleSite (W + 1) (H + 1)}
    (hn : ¬goodReach rectangleNearest (fun v (_ : Unit) => bad v) () a b) :
    ¬goodReach rectangleNearest (fun v (_ : Unit) => bad v) () b a := by
  intro reach
  apply hn
  clear hn
  induction reach with
  | refl => exact .refl
  | tail _ step ih => exact ih.head ⟨gridNearest_symm' step.1, step.2.2, step.2.1⟩

set_option maxHeartbeats 1500000 in
/-- The bad star component either spans opposite sides or has the
coordinate box of two of its boundary points containing a separated site. -/
theorem exists_badStar_box_of_disconnected (hW : 0 < W) (hH : 0 < H)
    (bad : RectangleSite (W + 1) (H + 1) → Prop) (x y : RectangleSite (W + 1) (H + 1))
    (hxb : boundaryVertex W H (rectanglePoint x)) (hyb : boundaryVertex W H (rectanglePoint y))
    (hx : ¬bad x) (hy : ¬bad y)
    (hn : ¬goodReach rectangleNearest (fun v (_ : Unit) => bad v) () x y) :
    ∃ u v, boundaryVertex W H (rectanglePoint u) ∧ bad u ∧ bad v ∧
      Relation.ReflTransGen (rectangleBadStarLink bad) u v ∧
      (spansRectangle W H (rectanglePoint u) (rectanglePoint v) ∨
        betweenCoords (rectanglePoint u) (rectanglePoint v) (rectanglePoint x) ∨
        betweenCoords (rectanglePoint u) (rectanglePoint v) (rectanglePoint y)) := by
  let a := perimeterIndex W H (rectanglePoint x)
  let b := perimeterIndex W H (rectanglePoint y)
  obtain ⟨ha, hp⟩ := perimeterVertex_perimeterIndex hW hH hxb
  obtain ⟨hb, hq⟩ := perimeterVertex_perimeterIndex hW hH hyb
  change a < perimeterLength W H at ha
  change b < perimeterLength W H at hb
  change perimeterVertex W H a = rectanglePoint x at hp
  change perimeterVertex W H b = rectanglePoint y at hq
  have ordered (z z' : RectangleSite (W + 1) (H + 1)) (az bz : ℕ) (hab : az < bz)
      (hb : bz < perimeterLength W H)
      (hp : perimeterVertex W H az = rectanglePoint z) (hq : perimeterVertex W H bz = rectanglePoint z')
      (hz : ¬bad z) (hz' : ¬bad z')
      (hn : ¬goodReach rectangleNearest (fun v (_ : Unit) => bad v) () z z') :
      ∃ u v, boundaryVertex W H (rectanglePoint u) ∧ bad u ∧ bad v ∧
        Relation.ReflTransGen (rectangleBadStarLink bad) u v ∧
        (spansRectangle W H (rectanglePoint u) (rectanglePoint v) ∨
          betweenCoords (rectanglePoint u) (rectanglePoint v) (rectanglePoint z) ∨
          betweenCoords (rectanglePoint u) (rectanglePoint v) (rectanglePoint z')) := by
    have colors : color bad z (perimeterVertex W H az).1 (perimeterVertex W H az).2 ≠
        color bad z (perimeterVertex W H bz).1 (perimeterVertex W H bz).2 := by
      rw [hp,hq]
      have hyes : reached bad z (rectanglePoint z) := by rw [reached, siteAt_rectanglePoint]; exact .refl
      have hno : ¬reached bad z (rectanglePoint z') := by simpa only [reached, siteAt_rectanglePoint] using hn
      simp [color, hyes, hno]
    obtain ⟨t, s, ht, hs, hs', hjt, hjs, path⟩ := exists_cut_contour_between_perimeter_arcs (color bad z) hW hH hab hb colors
    let u := siteAt W H (badEnd bad z (perimeterEdge W H t))
    let v := siteAt W H (badEnd bad z (perimeterEdge W H s))
    obtain ⟨hu, i, hi, hpi, hti⟩ := badEnd_perimeter hz hW hH (ht.2.trans hb) hjt
    obtain ⟨hv, j, hj, hpj, hsj⟩ := badEnd_perimeter hz hW hH hs hjs
    change perimeterVertex W H i = rectanglePoint u at hpi
    change perimeterVertex W H j = rectanglePoint v at hpj
    have different {l : ℕ} {w : RectangleSite (W + 1) (H + 1)} (hw : bad w)
        (he : perimeterVertex W H l = rectanglePoint w) : l ≠ az ∧ l ≠ bz := by
      constructor
      · rintro rfl
        have h := congrArg (siteAt W H) (he.symm.trans hp)
        simp only [siteAt_rectanglePoint] at h
        exact hz (h ▸ hw)
      · rintro rfl
        have h := congrArg (siteAt W H) (he.symm.trans hq)
        simp only [siteAt_rectanglePoint] at h
        exact hz' (h ▸ hw)
    have hid := different hu hpi
    have hjd := different hv hpj
    have hmi : az < i ∧ i < bz := by omega
    have hmj : j < az ∨ bz < j := by omega
    have connected (e f : Edge) (path : Relation.ReflTransGen (cutStep (color bad z) W H) e f) :
        Relation.ReflTransGen (rectangleBadStarLink bad)
          (siteAt W H (badEnd bad z e)) (siteAt W H (badEnd bad z f)) := by
      induction path with
      | refl => exact .refl
      | tail _ step ih => exact ih.trans (badEnd_star_step hz step)
    have hbox := box_of_alternating hb hj hmi hmj
    dsimp only at hbox
    rw [hpi, hpj, hp, hq] at hbox
    exact ⟨u, v, hpi ▸ boundaryVertex_perimeterVertex hi.le, hu, hv, connected _ _ path, hbox⟩
  rcases lt_trichotomy a b with hab | hab | hab
  · exact ordered x y a b hab hb hp hq hx hy hn
  · have he := congrArg (siteAt W H) (hp.symm.trans (hab ▸ hq))
    simp only [siteAt_rectanglePoint] at he
    exact (hn (he ▸ Relation.ReflTransGen.refl)).elim
  · obtain ⟨u,v,hu,hu',hv,path,hbox⟩ := ordered y x b a hab ha hq hp hy hx (no_reach_symm hn)
    exact ⟨u,v,hu,hu',hv,path,hbox.elim Or.inl (fun h => Or.inr h.symm)⟩

end
end PaperA.FiniteBadEvents.RectangleContour
-/
-- P1 END PaperA.RectangleBadArc

-- P1 SOURCE PaperA.RectangleBoundaryContour block
/-
module

public import PaperA.RectangleCutContour

/-! A selected portion of the boundary with odd cut parity is connected
to its complement by a contour of cut edges. -/

@[expose] public section
namespace PaperA.FiniteBadEvents.RectangleContour

noncomputable section
open scoped BigOperators Classical

def onBoundary (W H : ℕ) (e : Edge) : Prop :=
  if e.1 then e.2.2 < H ∧ (e.2.1 = 0 ∨ e.2.1 = W)
  else e.2.1 < W ∧ (e.2.2 = 0 ∨ e.2.2 = H)

def boundaryFlux (W H : ℕ) (J : Edge → ZMod 2) : ZMod 2 :=
  (∑ x ∈ Finset.range W, (J (horizontal x 0) + J (horizontal x H))) +
    (∑ y ∈ Finset.range H, (J (vertical 0 y) + J (vertical W y)))

theorem boundaryFlux_congr {W H : ℕ} {J K : Edge → ZMod 2}
    (agree : ∀ e, onBoundary W H e → J e = K e) :
    boundaryFlux W H J = boundaryFlux W H K := by
  unfold boundaryFlux
  congr 1
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [agree (horizontal x 0) (by exact ⟨Finset.mem_range.mp hx, Or.inl rfl⟩),
      agree (horizontal x H) (by exact ⟨Finset.mem_range.mp hx, Or.inr rfl⟩)]
  · refine Finset.sum_congr rfl fun y hy => ?_
    rw [agree (vertical 0 y) (by exact ⟨Finset.mem_range.mp hy, Or.inl rfl⟩),
      agree (vertical W y) (by exact ⟨Finset.mem_range.mp hy, Or.inr rfl⟩)]

private theorem sum_range_jump (f : ℕ → ZMod 2) (n : ℕ) :
    (∑ i ∈ Finset.range n, (f i + f (i + 1))) = f 0 + f n := by
  induction n with
  | zero => simp [bit_add_self]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, add_assoc, ← add_assoc (f n), bit_add_self, zero_add]

private theorem jump_square (c : Color) (x y : ℕ) :
    (jump c (horizontal x y) + jump c (horizontal x (y + 1))) +
      (jump c (vertical x y) + jump c (vertical (x + 1) y)) = 0 := by
  simp only [jump, horizontal, vertical, Bool.false_eq_true, ite_false, ite_true]
  calc
    _ = (c x y + c x y) + (c (x + 1) y + c (x + 1) y) +
          ((c x (y + 1) + c x (y + 1)) + (c (x + 1) (y + 1) + c (x + 1) (y + 1))) := by
      ac_rfl
    _ = _ := by simp only [bit_add_self, add_zero]

theorem boundaryFlux_eq_zero_of_squares (J : Edge → ZMod 2) (W H : ℕ)
    (square : ∀ x < W, ∀ y < H,
      (J (horizontal x y) + J (horizontal x (y + 1))) +
        (J (vertical x y) + J (vertical (x + 1) y)) = 0) :
    boundaryFlux W H J = 0 := by
  have hh :
      (∑ x ∈ Finset.range W, ∑ y ∈ Finset.range H, (J (horizontal x y) + J (horizontal x (y + 1)))) =
        ∑ x ∈ Finset.range W, (J (horizontal x 0) + J (horizontal x H)) := by
    simp_rw [sum_range_jump]
  have hv :
      (∑ x ∈ Finset.range W, ∑ y ∈ Finset.range H, (J (vertical x y) + J (vertical (x + 1) y))) =
        ∑ y ∈ Finset.range H, (J (vertical 0 y) + J (vertical W y)) := by
    rw [Finset.sum_comm]
    simp_rw [sum_range_jump]
  unfold boundaryFlux
  rw [← hh, ← hv, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro x hx
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun y hy => square x (Finset.mem_range.mp hx) y (Finset.mem_range.mp hy)

private def boundaryReach (c : Color) (W H : ℕ) (A : Edge → Prop) (f : Edge) : Prop :=
  ∃ e, onBoundary W H e ∧ A e ∧ jump c e ≠ 0 ∧ Relation.ReflTransGen (cutStep c W H) e f

private def componentJump (c : Color) (W H : ℕ) (A : Edge → Prop) (e : Edge) : ZMod 2 :=
  if boundaryReach c W H A e then jump c e else 0

private theorem componentJump_square (c : Color) (W H : ℕ) (A : Edge → Prop)
    (x y : ℕ) (hx : x < W) (hy : y < H) :
    (componentJump c W H A (horizontal x y) + componentJump c W H A (horizontal x (y + 1))) +
      (componentJump c W H A (vertical x y) + componentJump c W H A (vertical (x + 1) y)) = 0 := by
  by_cases hs : ∃ e, onSquare x y e ∧ jump c e ≠ 0 ∧ boundaryReach c W H A e
  · obtain ⟨e, he, hj, z, hz, hA, hjz, hr⟩ := hs
    have same (f : Edge) (hf : onSquare x y f) : componentJump c W H A f = jump c f := by
      by_cases hj' : jump c f = 0
      · simp [componentJump, hj']
      · have reach : boundaryReach c W H A f :=
          ⟨z, hz, hA, hjz, hr.tail ⟨hj, hj', x, hx, y, hy, he, hf⟩⟩
        simp [componentJump, reach]
    rw [same _ (Or.inl rfl), same _ (Or.inr (Or.inl rfl)), same _ (Or.inr (Or.inr (Or.inl rfl))),
      same _ (Or.inr (Or.inr (Or.inr rfl)))]
    exact jump_square c x y
  · have zero (f : Edge) (hf : onSquare x y f) : componentJump c W H A f = 0 := by
      by_cases hj' : jump c f = 0
      · simp [componentJump, hj']
      · have notReach : ¬boundaryReach c W H A f := fun reach => hs ⟨f, hf, hj', reach⟩
        simp [componentJump, notReach]
    rw [zero _ (Or.inl rfl), zero _ (Or.inr (Or.inl rfl)), zero _ (Or.inr (Or.inr (Or.inl rfl))),
      zero _ (Or.inr (Or.inr (Or.inr rfl)))]
    simp

/-- Odd cut parity on one part of the boundary forces a contour of
nonzero cut edges to the complementary part. -/
theorem exists_cut_contour_of_boundaryFlux (c : Color) (W H : ℕ) (A : Edge → Prop)
    (odd : boundaryFlux W H (fun e => if A e then jump c e else 0) ≠ 0) :
    ∃ e f, onBoundary W H e ∧ A e ∧ onBoundary W H f ∧ ¬A f ∧
      jump c e ≠ 0 ∧ jump c f ≠ 0 ∧ Relation.ReflTransGen (cutStep c W H) e f := by
  by_contra absent
  apply odd
  have agree (e : Edge) (he : onBoundary W H e) :
      (if A e then jump c e else 0) = componentJump c W H A e := by
    by_cases hj : jump c e = 0
    · simp [componentJump, hj]
    · by_cases hA : A e
      · have reach : boundaryReach c W H A e := ⟨e, he, hA, hj, .refl⟩
        simp [componentJump, hA, reach]
      · have notReach : ¬boundaryReach c W H A e := by
          rintro ⟨f, hf, hAf, hjf, hr⟩
          exact absent ⟨f, e, hf, hAf, he, hA, hjf, hj, hr⟩
        simp [componentJump, hA, notReach]
  rw [boundaryFlux_congr agree]
  exact boundaryFlux_eq_zero_of_squares _ W H fun x hx y hy => componentJump_square c W H A x y hx hy

end
end PaperA.FiniteBadEvents.RectangleContour
-/
-- P1 END PaperA.RectangleBoundaryContour

-- P1 SOURCE PaperA.RectanglePerimeter block
/-
module

public import PaperA.RectangleBoundaryContour
public import Mathlib.Algebra.BigOperators.Intervals

/-! Counterclockwise coordinates on the perimeter of a positive rectangle,
starting at the lower-left corner. -/

@[expose] public section
namespace PaperA.FiniteBadEvents.RectangleContour

noncomputable section
open scoped BigOperators Classical

def perimeterLength (W H : ℕ) : ℕ := W + H + W + H

def perimeterVertex (W H t : ℕ) : ℕ × ℕ :=
  if t < W then (t, 0)
  else if t < W + H then (W, t - W)
  else if t < W + H + W then (W + H + W - t, H)
  else (0, perimeterLength W H - t)

def perimeterEdge (W H t : ℕ) : Edge :=
  if t < W then horizontal t 0
  else if t < W + H then vertical W (t - W)
  else if t < W + H + W then horizontal (W + H + W - (t + 1)) H
  else vertical 0 (perimeterLength W H - (t + 1))

def boundaryVertex (W H : ℕ) (p : ℕ × ℕ) : Prop :=
  p.1 ≤ W ∧ p.2 ≤ H ∧ (p.1 = 0 ∨ p.1 = W ∨ p.2 = 0 ∨ p.2 = H)

def perimeterIndex (W H : ℕ) (p : ℕ × ℕ) : ℕ :=
  if p.2 = 0 then p.1
  else if p.1 = W then W + p.2
  else if p.2 = H then W + H + (W - p.1)
  else perimeterLength W H - p.2

theorem perimeterVertex_zero {W H : ℕ} (hW : 0 < W) :
    perimeterVertex W H 0 = (0, 0) := by simp [perimeterVertex, hW]

theorem perimeterVertex_length (W H : ℕ) : perimeterVertex W H (perimeterLength W H) = (0, 0) := by
  unfold perimeterVertex
  split_ifs <;> simp_all [perimeterLength] <;> omega

theorem boundaryVertex_perimeterVertex {W H t : ℕ} (ht : t ≤ perimeterLength W H) :
    boundaryVertex W H (perimeterVertex W H t) := by
  unfold perimeterVertex
  split_ifs <;> simp_all [boundaryVertex, perimeterLength] <;> omega

theorem perimeterVertex_perimeterIndex {W H : ℕ} (hW : 0 < W) (hH : 0 < H)
    {p : ℕ × ℕ} (hp : boundaryVertex W H p) :
    perimeterIndex W H p < perimeterLength W H ∧ perimeterVertex W H (perimeterIndex W H p) = p := by
  obtain ⟨x, y⟩ := p
  simp only [boundaryVertex] at hp
  obtain ⟨hx, hy, hv⟩ := hp
  simp only [perimeterIndex, perimeterVertex, perimeterLength]
  split_ifs <;> simp_all <;> omega

theorem perimeterIndex_perimeterVertex {W H t : ℕ} (hW : 0 < W) (hH : 0 < H)
    (ht : t < perimeterLength W H) : perimeterIndex W H (perimeterVertex W H t) = t := by
  simp only [perimeterIndex, perimeterVertex, perimeterLength] at *
  split_ifs <;> simp_all <;> omega

theorem perimeterEdge_endpoints {W H t : ℕ} (hW : 0 < W) (hH : 0 < H)
    (ht : t < perimeterLength W H) :
    let e := perimeterEdge W H t
    let a := perimeterVertex W H t
    let b := perimeterVertex W H (t + 1)
    (e.2 = a ∧ upper e = b) ∨ (e.2 = b ∧ upper e = a) := by
  simp only [perimeterVertex, perimeterEdge, perimeterLength] at *
  split_ifs <;> simp_all [horizontal, vertical, upper] <;> omega

theorem perimeterEdge_index (W H : ℕ) :
    ∀ e, onBoundary W H e → ∃ t < perimeterLength W H, perimeterEdge W H t = e := by
  rintro ⟨d,x,y⟩ he
  cases d
  · have hb : x < W ∧ (y = 0 ∨ y = H) := he
    obtain ⟨hx, hbot | htop⟩ := hb
    · exact ⟨x, by unfold perimeterLength; omega, by simp [perimeterEdge, horizontal, hx, hbot]⟩
    · rw [htop]
      refine ⟨W + H + (W - (x + 1)), by unfold perimeterLength; omega, ?_⟩
      unfold perimeterEdge perimeterLength
      split_ifs <;> simp_all [horizontal, vertical] <;> omega
  · have hb : y < H ∧ (x = 0 ∨ x = W) := he
    obtain ⟨hy, hleft | hright⟩ := hb
    · rw [hleft]
      refine ⟨W + H + W + (H - (y + 1)), by unfold perimeterLength; omega, ?_⟩
      unfold perimeterEdge perimeterLength
      split_ifs <;> simp_all [horizontal, vertical] <;> omega
    · rw [hright]
      refine ⟨W + y, by unfold perimeterLength; omega, ?_⟩
      unfold perimeterEdge
      split_ifs <;> simp_all [horizontal, vertical] <;> omega

theorem perimeterEdge_inj {W H a b : ℕ} (hW : 0 < W) (hH : 0 < H)
    (ha : a < perimeterLength W H) (hb : b < perimeterLength W H)
    (eq : perimeterEdge W H a = perimeterEdge W H b) : a = b := by
  unfold perimeterEdge at eq
  split_ifs at eq <;> simp_all [horizontal, vertical, perimeterLength] <;> omega

theorem boundaryFlux_eq_perimeter_sum (W H : ℕ) (J : Edge → ZMod 2) :
    boundaryFlux W H J = ∑ t ∈ Finset.range (perimeterLength W H), J (perimeterEdge W H t) := by
  have bottom : ∑ t ∈ Finset.range W, J (perimeterEdge W H t) =
      ∑ x ∈ Finset.range W, J (horizontal x 0) := by
    exact Finset.sum_congr rfl fun t ht => by simp [perimeterEdge, Finset.mem_range.mp ht]
  have right : ∑ t ∈ Finset.range H, J (perimeterEdge W H (W + t)) =
      ∑ y ∈ Finset.range H, J (vertical W y) := by
    refine Finset.sum_congr rfl fun t ht => ?_
    have h := Finset.mem_range.mp ht
    unfold perimeterEdge
    split_ifs <;> simp_all [vertical, horizontal] <;> omega
  have top : ∑ t ∈ Finset.range W, J (perimeterEdge W H (W + H + t)) =
      ∑ x ∈ Finset.range W, J (horizontal x H) := by
    rw [← Finset.sum_range_reflect (fun x => J (horizontal x H)) W]
    refine Finset.sum_congr rfl fun t ht => ?_
    have h := Finset.mem_range.mp ht
    unfold perimeterEdge
    split_ifs <;> try omega
    congr 2
    omega
  have left : ∑ t ∈ Finset.range H, J (perimeterEdge W H (W + H + W + t)) =
      ∑ y ∈ Finset.range H, J (vertical 0 y) := by
    rw [← Finset.sum_range_reflect (fun y => J (vertical 0 y)) H]
    refine Finset.sum_congr rfl fun t ht => ?_
    have h := Finset.mem_range.mp ht
    unfold perimeterEdge
    split_ifs <;> try omega
    unfold perimeterLength
    congr 2
    omega
  unfold boundaryFlux perimeterLength
  rw [Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add, bottom, right, top, left,
    Finset.sum_add_distrib, Finset.sum_add_distrib]
  ac_rfl

theorem jump_perimeterEdge (c : Color) {W H t : ℕ} (hW : 0 < W) (hH : 0 < H)
    (ht : t < perimeterLength W H) :
    jump c (perimeterEdge W H t) =
      c (perimeterVertex W H t).1 (perimeterVertex W H t).2 +
        c (perimeterVertex W H (t + 1)).1 (perimeterVertex W H (t + 1)).2 := by
  have jumpEnds (e : Edge) : jump c e = c e.2.1 e.2.2 + c (upper e).1 (upper e).2 := by
    obtain ⟨d, _, _⟩ := e
    cases d <;> rfl
  rw [jumpEnds]
  rcases perimeterEdge_endpoints hW hH ht with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> rw [ha,hb]
  exact add_comm _ _

private theorem interval_parity (C : ℕ → ZMod 2) (a n : ℕ) :
    (∑ i ∈ Finset.range n, (C (a + i) + C (a + i + 1))) = C a + C (a + n) := by
  induction n with
  | zero => simp [bit_add_self]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, add_assoc, ← add_assoc (C (a + n)), bit_add_self, zero_add]
    rw [Nat.add_assoc]

/-- Boundary vertices of distinct colors admit a cut contour between the
two complementary perimeter arcs. -/
theorem exists_cut_contour_between_perimeter_arcs (c : Color) {W H a b : ℕ}
    (hW : 0 < W) (hH : 0 < H) (hab : a < b) (hb : b < perimeterLength W H)
    (different : c (perimeterVertex W H a).1 (perimeterVertex W H a).2 ≠
      c (perimeterVertex W H b).1 (perimeterVertex W H b).2) :
    ∃ t u, (a ≤ t ∧ t < b) ∧ u < perimeterLength W H ∧ (u < a ∨ b ≤ u) ∧
      jump c (perimeterEdge W H t) ≠ 0 ∧ jump c (perimeterEdge W H u) ≠ 0 ∧
      Relation.ReflTransGen (cutStep c W H) (perimeterEdge W H t) (perimeterEdge W H u) := by
  let A (e : Edge) := ∃ i, a ≤ i ∧ i < b ∧ perimeterEdge W H i = e
  have mask (i : ℕ) (hi : i < perimeterLength W H) : A (perimeterEdge W H i) ↔ a ≤ i ∧ i < b := by
    constructor
    · rintro ⟨k, hak, hkb, hki⟩
      have he := perimeterEdge_inj hW hH (hkb.trans hb) hi hki
      exact he ▸ ⟨hak, hkb⟩
    · intro hi
      exact ⟨i, hi.1, hi.2, rfl⟩
  have odd : boundaryFlux W H (fun e => if A e then jump c e else 0) ≠ 0 := by
    rw [boundaryFlux_eq_perimeter_sum]
    let C (i : ℕ) := c (perimeterVertex W H i).1 (perimeterVertex W H i).2
    have boundaries : perimeterLength W H = (a + (b - a)) + (perimeterLength W H - b) := by omega
    let F (i : ℕ) := if A (perimeterEdge W H i) then jump c (perimeterEdge W H i) else 0
    change (∑ i ∈ Finset.range (perimeterLength W H), F i) ≠ 0
    rw [boundaries, Finset.sum_range_add, Finset.sum_range_add]
    have first : (∑ i ∈ Finset.range a, F i) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have h := Finset.mem_range.mp hi
      simp [F, mask i (by omega), Nat.not_le_of_lt h]
    have last : (∑ i ∈ Finset.range (perimeterLength W H - b), F (a + (b - a) + i)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have h := Finset.mem_range.mp hi
      have hmask := mask (a + (b - a) + i) (by omega)
      simp [F, hmask, show ¬(a + (b - a) + i < b) by omega]
    have middle : (∑ i ∈ Finset.range (b - a), F (a + i)) = C a + C b := by
      calc
        _ = ∑ i ∈ Finset.range (b - a), (C (a + i) + C (a + i + 1)) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have h := Finset.mem_range.mp hi
          have hlt : a + i < perimeterLength W H := by omega
          have hA := (mask (a + i) hlt).2 ⟨by omega, by omega⟩
          simpa only [F, if_pos hA] using jump_perimeterEdge c hW hH hlt
        _ = _ := by rw [interval_parity, show a + (b - a) = b by omega]
    rw [first, middle, last, zero_add, add_zero]
    change C a ≠ C b at different
    have hc : C a + C a = 0 := bit_add_self _
    exact fun he => different (add_left_cancel (hc.trans he.symm))
  obtain ⟨e, f, he, heA, hf, hfA, je, jf, path⟩ := exists_cut_contour_of_boundaryFlux c W H A odd
  obtain ⟨t, hat, htb, rfl⟩ := heA
  obtain ⟨u, hu, rfl⟩ := perimeterEdge_index W H f hf
  have hu' : ¬(a ≤ u ∧ u < b) := fun h => hfA ((mask u hu).2 h)
  exact ⟨t, u, ⟨hat,htb⟩, hu, by omega, je, jf, path⟩

end
end PaperA.FiniteBadEvents.RectangleContour
-/
-- P1 END PaperA.RectanglePerimeter

-- P1 SOURCE PaperA.RectanglePerimeterBox block
/-
module

public import PaperA.RectanglePerimeter

/-! Boundary points on the same side or adjacent sides can be joined along
the perimeter inside their coordinate bounding box. -/

@[expose] public section
namespace PaperA.FiniteBadEvents.RectangleContour

def betweenCoords (u v p : ℕ × ℕ) : Prop :=
  (u.1 ≤ p.1 ∧ p.1 ≤ v.1 ∨ v.1 ≤ p.1 ∧ p.1 ≤ u.1) ∧
    (u.2 ≤ p.2 ∧ p.2 ≤ v.2 ∨ v.2 ≤ p.2 ∧ p.2 ≤ u.2)

theorem betweenCoords_symm {u v p : ℕ × ℕ} (h : betweenCoords u v p) : betweenCoords v u p :=
  ⟨h.1.symm, h.2.symm⟩

def spansRectangle (W H : ℕ) (u v : ℕ × ℕ) : Prop :=
  (u.1 = 0 ∧ v.1 = W) ∨ (v.1 = 0 ∧ u.1 = W) ∨
    (u.2 = 0 ∧ v.2 = H) ∨ (v.2 = 0 ∧ u.2 = H)

theorem spansRectangle_symm {W H : ℕ} {u v : ℕ × ℕ}
    (h : spansRectangle W H u v) : spansRectangle W H v u := by
  unfold spansRectangle at *
  tauto

set_option maxHeartbeats 1500000 in
/-- Two perimeter sites either span opposite sides or bound a perimeter arc
inside their coordinate box, with the arc allowed to cross the origin. -/
theorem perimeter_arc_in_box {W H u v : ℕ} (huv : u ≤ v) (hv : v < perimeterLength W H)
    (nospan : ¬ spansRectangle W H (perimeterVertex W H u) (perimeterVertex W H v)) :
    (∀ z, u ≤ z → z ≤ v → betweenCoords (perimeterVertex W H u) (perimeterVertex W H v)
      (perimeterVertex W H z)) ∨
    (∀ z < perimeterLength W H, (z ≤ u ∨ v ≤ z) →
      betweenCoords (perimeterVertex W H u) (perimeterVertex W H v) (perimeterVertex W H z)) := by
  by_cases wrap : u < W ∧ W + H + W ≤ v
  · right
    intro z hz hside
    obtain ⟨hu, hv'⟩ := wrap
    have w₁ : ¬v < W := by omega
    have w₂ : ¬v < W + H := by omega
    have w₃ : ¬v < W + H + W := by omega
    simp only [perimeterVertex, if_pos hu, if_neg w₁, if_neg w₂, if_neg w₃]
    split_ifs <;> unfold betweenCoords <;> simp only [Prod.fst, Prod.snd] <;> try omega
    all_goals unfold perimeterLength at *; omega
  · left
    intro z hz₁ hz₂
    unfold perimeterVertex at nospan ⊢
    split_ifs at nospan ⊢ <;> simp_all [betweenCoords, spansRectangle, perimeterLength] <;> try omega

end PaperA.FiniteBadEvents.RectangleContour
-/
-- P1 END PaperA.RectanglePerimeterBox

-- P1 SOURCE PaperA.RectangleSiteSeparation block
/-
module

public import PaperA.RectangleCutContour
public import PaperA.RectangularBadCrossing

/-! The finite matching alternative for ordinary nearest-neighbor and star
connectivity. Padding a rectangle by a reached column on the left turns
the boundary of the reached cluster into a cut contour. -/

@[expose] public section
namespace PaperA.FiniteBadEvents

noncomputable section
open scoped Classical

abbrev GridPoint := ℕ × ℕ

/-- Nearest-neighbor adjacency in a nonperiodic integer grid. -/
def gridNearest (p q : GridPoint) : Prop :=
  (p.1 = q.1 ∧ (p.2 + 1 = q.2 ∨ q.2 + 1 = p.2)) ∨
    (p.2 = q.2 ∧ (p.1 + 1 = q.1 ∨ q.1 + 1 = p.1))

def rectangleNearest {W H : ℕ} (a b : RectangleSite W H) : Prop :=
  gridNearest (a.1.val, a.2.val) (b.1.val, b.2.val)

/-- A site reached from the left by nearest-neighbor good steps. -/
def reachedFromLeft {W H : ℕ} (good : RectangleSite W H → Prop) (q : RectangleSite W H) : Prop :=
  ∃ p, p.1.val = 0 ∧ good p ∧
    Relation.ReflTransGen (fun a b => rectangleNearest a b ∧ good b) p q

def hasGoodLeftRight {W H : ℕ} (good : RectangleSite W H → Prop) : Prop :=
  ∃ q, q.1.val + 1 = W ∧ reachedFromLeft good q

namespace RectangleContour

variable {W H : ℕ}

private def reached (good : RectangleSite W H → Prop) (p : GridPoint) : Prop :=
  p.1 = 0 ∨ ∃ q, q.1.val + 1 = p.1 ∧ q.2.val = p.2 ∧ reachedFromLeft good q

private def colorOf (good : RectangleSite W H → Prop) : Color :=
  fun x y => if reached good (x, y) then 1 else 0

private theorem jump_eq_end_sum (c : Color) (e : Edge) :
    jump c e = c e.2.1 e.2.2 + c (upper e).1 (upper e).2 := by
  obtain ⟨d, x, y⟩ := e
  cases d <;> rfl

private theorem gridNearest_symm {p q : GridPoint} (h : gridNearest p q) : gridNearest q p := by
  rcases h with ⟨h, p⟩ | ⟨h, p⟩
  · exact Or.inl ⟨h.symm, p.symm⟩
  · exact Or.inr ⟨h.symm, p.symm⟩

private theorem edge_nearest (e : Edge) : gridNearest e.2 (upper e) := by
  obtain ⟨d, x, y⟩ := e
  cases d
  · exact Or.inr ⟨rfl, Or.inl rfl⟩
  · exact Or.inl ⟨rfl, Or.inl rfl⟩

private def unreachedEnd (good : RectangleSite W H → Prop) (e : Edge) : GridPoint :=
  if reached good e.2 then upper e else e.2

private theorem reached_lt_of_no_crossing {good : RectangleSite W H → Prop}
    (hW : 0 < W) (hno : ¬hasGoodLeftRight good) {p : GridPoint}
    (hp : reached good p) : p.1 < W := by
  rcases hp with h | ⟨q, hq, _, hpath⟩
  · omega
  · have hlt := q.1.isLt
    by_contra! h
    exact hno ⟨q, by omega, hpath⟩

private theorem bad_from_cut_neighbour {good : RectangleSite W H → Prop}
    (hW : 0 < W) (hno : ¬hasGoodLeftRight good)
    {p q : GridPoint} (hp : reached good p) (hq : ¬reached good q)
    (hlink : gridNearest p q) :
    0 < q.1 ∧ q.1 ≤ W ∧
      ∀ a : RectangleSite W H, a.1.val + 1 = q.1 → a.2.val = q.2 → ¬good a := by
  have hpW := reached_lt_of_no_crossing hW hno hp
  have hq₀ : 0 < q.1 := Nat.pos_of_ne_zero (fun he => hq (Or.inl he))
  have hqW : q.1 ≤ W := by
    unfold gridNearest at hlink
    omega
  refine ⟨hq₀, hqW, ?_⟩
  intro a ha₁ ha₂ hgood
  apply hq
  right
  refine ⟨a, ha₁, ha₂, ?_⟩
  rcases hp with hzero | ⟨b, hb₁, hb₂, bstart, hb₀, hgood₀, hreach⟩
  · have hcol : a.1.val = 0 := by
      unfold gridNearest at hlink
      omega
    exact ⟨a, hcol, hgood, .refl⟩
  · refine ⟨bstart, hb₀, hgood₀, hreach.tail ⟨?_, hgood⟩⟩
    unfold rectangleNearest gridNearest
    unfold gridNearest at hlink
    omega

private theorem cut_end_is_bad {good : RectangleSite W H → Prop}
    (hW : 0 < W) (hno : ¬hasGoodLeftRight good)
    (e : Edge) (he : jump (colorOf good) e ≠ 0) (hy : e.2.2 < H) (hy' : (upper e).2 < H) :
    let q := unreachedEnd good e
    0 < q.1 ∧ q.1 ≤ W ∧ q.2 < H ∧
      ∀ a : RectangleSite W H, a.1.val + 1 = q.1 → a.2.val = q.2 → ¬good a := by
  rw [jump_eq_end_sum] at he
  change (if reached good e.2 then (1 : ZMod 2) else 0) +
    (if reached good (upper e) then (1 : ZMod 2) else 0) ≠ 0 at he
  by_cases hh : reached good e.2
  · have h' : ¬reached good (upper e) := by
      intro h
      exact he (by simp [hh, h, show (1 : ZMod 2) + 1 = 0 by decide])
    obtain ⟨hp, hle, hb⟩ := bad_from_cut_neighbour hW hno hh h' (edge_nearest e)
    simpa [unreachedEnd, hh] using And.intro hp (And.intro hle (And.intro hy' hb))
  · have h' : reached good (upper e) := by
      by_contra hp
      exact he (by simp [hh, hp])
    obtain ⟨hp, hle, hb⟩ := bad_from_cut_neighbour hW hno h' hh (gridNearest_symm (edge_nearest e))
    simpa [unreachedEnd, hh] using And.intro hp (And.intro hle (And.intro hy hb))

private def cutSite (good : RectangleSite W H → Prop) (hW : 0 < W) (hH : 0 < H) (e : Edge) :
    RectangleSite W H :=
  let q := unreachedEnd good e
  (⟨(q.1 - 1) % W, Nat.mod_lt _ hW⟩, ⟨q.2 % H, Nat.mod_lt _ hH⟩)

private theorem cutSite_properties {good : RectangleSite W H → Prop}
    (hW : 0 < W) (hH : 0 < H) (hno : ¬hasGoodLeftRight good)
    (e : Edge) (he : jump (colorOf good) e ≠ 0) (hy : e.2.2 < H) (hy' : (upper e).2 < H) :
    let q := unreachedEnd good e
    let a := cutSite good hW hH e
    a.1.val + 1 = q.1 ∧ a.2.val = q.2 ∧ ¬good a := by
  obtain ⟨h₁, h₂, h₃, hb⟩ := cut_end_is_bad hW hno e he hy hy'
  have hx : (cutSite good hW hH e).1.val + 1 = (unreachedEnd good e).1 := by
    change ((unreachedEnd good e).1 - 1) % W + 1 = _
    rw [Nat.mod_eq_of_lt (by omega : (unreachedEnd good e).1 - 1 < W)]
    omega
  have heq : (cutSite good hW hH e).2.val = (unreachedEnd good e).2 := Nat.mod_eq_of_lt h₃
  exact ⟨hx, heq, hb _ hx heq⟩

private def inUnitSquare (x y : ℕ) (p : GridPoint) : Prop :=
  x ≤ p.1 ∧ p.1 ≤ x + 1 ∧ y ≤ p.2 ∧ p.2 ≤ y + 1

private theorem edge_inside_square {x y : ℕ} {e : Edge} (he : onSquare x y e) :
    inUnitSquare x y e.2 ∧ inUnitSquare x y (upper e) := by
  rcases he with rfl | rfl | rfl | rfl <;>
    simp [inUnitSquare, horizontal, vertical, upper]

private theorem horizontal_cut_site {good : RectangleSite W H → Prop}
    (hW : 0 < W) (hH : 0 < H) (hno : ¬hasGoodLeftRight good)
    {x y : ℕ} (hy : y < H) (he : jump (colorOf good) (horizontal x y) ≠ 0) :
    (cutSite good hW hH (horizontal x y)).2.val = y ∧
      ¬good (cutSite good hW hH (horizontal x y)) := by
  obtain ⟨_, hy', hb⟩ := cutSite_properties hW hH hno (horizontal x y) he hy hy
  have hend : (unreachedEnd good (horizontal x y)).2 = y := by
    unfold unreachedEnd
    split <;> rfl
  exact ⟨hy'.trans hend, hb⟩

private theorem lift_cut_step {good : RectangleSite W H → Prop}
    (hW : 0 < W) (hH : 0 < H) (hno : ¬hasGoodLeftRight good)
    {e f : Edge} (h : cutStep (colorOf good) (W + 1) (H - 1) e f) :
    Relation.ReflTransGen (fun a b => rectangleStar a b ∧ ¬good b)
      (cutSite good hW hH e) (cutSite good hW hH f) := by
  obtain ⟨he, hf, x, _, y, hy, heS, hfS⟩ := h
  have hheight : y + 1 < H := by omega
  have hdata (g : Edge) (hg : jump (colorOf good) g ≠ 0) (hgS : onSquare x y g) :
      inUnitSquare x y (unreachedEnd good g) ∧
        (cutSite good hW hH g).1.val + 1 = (unreachedEnd good g).1 ∧
        (cutSite good hW hH g).2.val = (unreachedEnd good g).2 ∧
        ¬good (cutSite good hW hH g) := by
    obtain ⟨hl, hh⟩ := edge_inside_square hgS
    have hu : inUnitSquare x y (unreachedEnd good g) := by
      unfold unreachedEnd
      split
      · exact hh
      · exact hl
    exact ⟨hu, cutSite_properties hW hH hno g hg (hl.2.2.2.trans_lt hheight) (hh.2.2.2.trans_lt hheight)⟩
  obtain ⟨hse, hxe, hye, _⟩ := hdata e he heS
  obtain ⟨hsf, hxf, hyf, hbf⟩ := hdata f hf hfS
  by_cases heq : cutSite good hW hH e = cutSite good hW hH f
  · exact heq ▸ Relation.ReflTransGen.refl
  · have hstar : rectangleStar (cutSite good hW hH e) (cutSite good hW hH f) := by
      unfold inUnitSquare at hse hsf
      exact ⟨heq, by omega, by omega, by omega, by omega⟩
    exact .single ⟨hstar, hbf⟩

/-- When no good nearest-neighbor path crosses from left to right, an actual
bottom-to-top star path consists entirely of bad sites. This includes
single-row and single-column rectangles. -/
theorem badStar_bottom_top_of_no_good_left_right (hW : 0 < W) (hH : 0 < H)
    (good : RectangleSite W H → Prop) (hno : ¬hasGoodLeftRight good) :
    ∃ a b : RectangleSite W H, a.2.val = 0 ∧ b.2.val + 1 = H ∧ ¬good a ∧
      Relation.ReflTransGen (fun u v => rectangleStar u v ∧ ¬good v) a b := by
  let c := colorOf good
  have hl (y : ℕ) (_ : y ≤ H - 1) : c 0 y = 1 := by
    simp [c, colorOf, reached]
  have hr (y : ℕ) (_ : y ≤ H - 1) : c (W + 1) y = 0 := by
    have hn : ¬reached good (W + 1, y) :=
      fun hp => (Nat.not_lt_of_ge (Nat.le_succ W)) (reached_lt_of_no_crossing hW hno hp)
    simp [c, colorOf, hn]
  obtain ⟨a, _, b, _, ha, hb, hw⟩ := exists_cut_contour c (W + 1) (H - 1) hl hr
  have hab (e f : Edge) (path : Relation.ReflTransGen (cutStep c (W + 1) (H - 1)) e f) :
      Relation.ReflTransGen (fun u v => rectangleStar u v ∧ ¬good v)
        (cutSite good hW hH e) (cutSite good hW hH f) := by
    induction path with
    | refl => exact .refl
    | tail _ hs ih => exact ih.trans (lift_cut_step hW hH hno hs)
  obtain ⟨hrowA, hbadA⟩ := horizontal_cut_site hW hH hno hH ha
  obtain ⟨hrowB, _⟩ := horizontal_cut_site hW hH hno (by omega : H - 1 < H) hb
  exact ⟨_, _, hrowA, by omega, hbadA, hab _ _ hw⟩

end RectangleContour

/-- The probability estimate now has a proved rectangular blocker. -/
theorem rectangle_good_crossing_failure_le {Ω : Type*} [Fintype Ω]
    (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (W H : ℕ) (hW : 0 < W) (hH : 0 < H)
    (bad : RectangleSite W H → Ω → Prop)
    (joint : ∀ A, eventMass μ (allBad bad A) ≤ (1 / 32 : ℝ) ^ A.card) :
    eventMass μ (fun ω => ¬hasGoodLeftRight (fun v => ¬bad v ω)) ≤ (W : ℝ) * (1 / 4 : ℝ) ^ H := by
  apply rectangle_failure_le_of_planar_alternative μ hμ W H hH bad joint
  intro ω hω
  simpa only [not_not] using RectangleContour.badStar_bottom_top_of_no_good_left_right hW hH (fun v => ¬bad v ω) hω

end
end PaperA.FiniteBadEvents
-/
-- P1 END PaperA.RectangleSiteSeparation

-- P1 SOURCE PaperA.RectangularBadCrossing block
/-
module

public import PaperA.BadStarPaths

/-! The finite rectangle geometry and loop erasure needed to count a
planar crossing blocker. The planar good-crossing/bad-path alternative
is the hypothesis of the final probability theorem. -/

@[expose] public section
namespace PaperA.FiniteBadEvents

noncomputable section
open scoped BigOperators Classical

variable {S : Type*}

/-- An observed walk, with both endpoints and its exact visited support. -/
inductive SiteWalkTo (rel : S → S → Prop) : S → S → ℕ → Finset S → Prop where
  | nil (u : S) : SiteWalkTo rel u u 0 {u}
  | cons {u v w : S} {n : ℕ} {A : Finset S} (link : rel u v) (tail : SiteWalkTo rel v w n A) :
      SiteWalkTo rel u w (n + 1) (insert u A)

theorem exists_siteWalkTo_of_reach {rel : S → S → Prop} {u v : S}
    (h : Relation.ReflTransGen rel u v) :
    ∃ n A, SiteWalkTo rel u v n A := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, _, .nil _⟩
  | head link _ ih =>
    obtain ⟨n, A, p⟩ := ih
    exact ⟨n + 1, _, .cons link p⟩

namespace SiteWalkTo

variable {rel : S → S → Prop} {u v : S} {n : ℕ} {A : Finset S}

theorem forget_end {rel' : S → S → Prop} (p : SiteWalkTo rel u v n A)
    (hrel : ∀ a b, rel a b → rel' a b) : SiteWalk rel' u n A := by
  induction p with
  | nil a => exact .nil a
  | cons link _ ih => exact .cons (hrel _ _ link) ih

theorem card_le_length (p : SiteWalkTo rel u v n A) : A.card ≤ n + 1 := by
  induction p with
  | nil => simp
  | cons _ _ ih => exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ih 1)

theorem suffix_from_mem (p : SiteWalkTo rel u v n A) (simple : A.card = n + 1)
    {x : S} (hx : x ∈ A) :
    ∃ n' A', A' ⊆ A ∧ A'.card = n' + 1 ∧ SiteWalkTo rel x v n' A' := by
  induction p with
  | nil a =>
    have h := Finset.mem_singleton.mp hx
    subst x
    exact ⟨0, _, Finset.Subset.rfl, by simp, .nil _⟩
  | @cons a b c k T hab tail ih =>
    rcases Finset.mem_insert.mp hx with h | h
    · subst x
      exact ⟨k + 1, _, Finset.Subset.rfl, simple, .cons hab tail⟩
    · have hnot : a ∉ T := by
        intro hmem
        have hle := tail.card_le_length
        rw [Finset.insert_eq_of_mem hmem] at simple
        omega
      have hsize : T.card = k + 1 := by rw [Finset.card_insert_of_notMem hnot] at simple; omega
      obtain ⟨k', T', hsub, hc, hp⟩ := ih hsize h
      exact ⟨k', T', hsub.trans (Finset.subset_insert _ _), hc, hp⟩

/-- Erase loops without changing either endpoint. -/
theorem exists_simple (p : SiteWalkTo rel u v n A) :
    ∃ n' A', A' ⊆ A ∧ A'.card = n' + 1 ∧ SiteWalkTo rel u v n' A' := by
  induction p with
  | nil u => exact ⟨0, _, Finset.Subset.rfl, by simp, .nil u⟩
  | @cons a b c k T hab _ ih =>
    obtain ⟨k', T', hsub, hc, p⟩ := ih
    by_cases h : a ∈ T'
    · obtain ⟨k'', T'', hsub', hc', p'⟩ := p.suffix_from_mem hc h
      exact ⟨k'', T'', (hsub'.trans hsub).trans (Finset.subset_insert _ _), hc', p'⟩
    · refine ⟨k' + 1, insert a T', Finset.insert_subset_iff.mpr ⟨by simp, ?_⟩, ?_, .cons hab p⟩
      · exact hsub.trans (Finset.subset_insert _ _)
      · rw [Finset.card_insert_of_notMem h, hc]

/-- A walk with unit-bounded upward steps visits every level between
the heights of its endpoints. -/
theorem visits_level (p : SiteWalkTo rel u v n A) (height : S → ℕ)
    (hrel : ∀ a b, rel a b → height b ≤ height a + 1)
    (j : ℕ) (hlo : height u ≤ j) (hhi : j ≤ height v) :
    ∃ a ∈ A, height a = j := by
  induction p with
  | nil a => exact ⟨a, by simp, by omega⟩
  | @cons a b c k T hlink _ ih =>
    by_cases ha : height a = j
    · exact ⟨a, Finset.mem_insert_self _ _, ha⟩
    · have hb := hrel a b hlink
      obtain ⟨x, hx, he⟩ := ih (by omega) hhi
      exact ⟨x, Finset.mem_insert_of_mem hx, he⟩

theorem allBad_of_links {Ω : Type*} (p : SiteWalkTo rel u v n A) (bad : S → Ω → Prop)
    (ω : Ω) (hu : bad u ω) (hrel : ∀ a b, rel a b → bad b ω) :
    allBad bad A ω := by
  induction p with
  | nil a =>
    intro x hx
    have h := Finset.mem_singleton.mp hx
    exact h.symm ▸ hu
  | @cons a b c k T hab _ ih =>
    intro x hx
    rcases Finset.mem_insert.mp hx with he | h
    · exact he.symm ▸ hu
    · exact ih (hrel a b hab) x h

end SiteWalkTo

abbrev RectangleSite (W H : ℕ) := Fin W × Fin H

def rectangleStar {W H : ℕ} (u v : RectangleSite W H) : Prop :=
  u ≠ v ∧ v.1.val ≤ u.1.val + 1 ∧ u.1.val ≤ v.1.val + 1 ∧
    v.2.val ≤ u.2.val + 1 ∧ u.2.val ≤ v.2.val + 1

abbrev StarDirection := {d : Fin 3 × Fin 3 // d ≠ (1, 1)}

def directionCode : Fin 8 ≃ StarDirection := Fintype.equivOfCardEq (by decide)

def rectangleStep {W H : ℕ} (u : RectangleSite W H) (i : Fin 8) : RectangleSite W H :=
  let d := (directionCode i).val
  let x := u.1.val + d.1.val - 1
  let y := u.2.val + d.2.val - 1
  if hx : x < W then if hy : y < H then (⟨x, hx⟩, ⟨y, hy⟩) else u else u

theorem rectangleStar_exists_code {W H : ℕ} (u v : RectangleSite W H) (h : rectangleStar u v) :
    ∃ d, rectangleStep u d = v := by
  obtain ⟨hne, hx, hx', hy, hy'⟩ := h
  let x : Fin 3 := ⟨v.1.val + 1 - u.1.val, by omega⟩
  let y : Fin 3 := ⟨v.2.val + 1 - u.2.val, by omega⟩
  have hxt : u.1.val + x.val - 1 = v.1.val := by dsimp [x]; omega
  have hyt : u.2.val + y.val - 1 = v.2.val := by dsimp [y]; omega
  have hne' : (x, y) ≠ ((1, 1) : Fin 3 × Fin 3) := by
    intro h
    have hx₀ : x.val = 1 := congrArg (fun z : Fin 3 × Fin 3 => z.1.val) h
    have hy₀ : y.val = 1 := congrArg (fun z : Fin 3 × Fin 3 => z.2.val) h
    apply hne
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  let d : StarDirection := ⟨(x, y), hne'⟩
  refine ⟨directionCode.symm d, ?_⟩
  unfold rectangleStep
  simp only [directionCode.apply_symm_apply]
  change (if hx : u.1.val + x.val - 1 < W then
    if hy : u.2.val + y.val - 1 < H then
      (⟨_, hx⟩, ⟨_, hy⟩) else u else u) = v
  rw [hxt, hyt, dite_eq_left v.1.isLt, dite_eq_left v.2.isLt]

/-- Identifies the bottom row with its W distinct columns. -/
def bottomRow (W H : ℕ) (hH : 0 < H) : Finset (RectangleSite W H) :=
  Finset.univ.map ⟨fun x => (x, ⟨0, hH⟩), fun _ _ he => congrArg Prod.fst he⟩

theorem mem_bottomRow {W H : ℕ} (hH : 0 < H) (u : RectangleSite W H) :
    u ∈ bottomRow W H hH ↔ u.2.val = 0 := by
  constructor
  · intro h
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp h
    rfl
  · intro h
    refine Finset.mem_map.mpr ⟨u.1, Finset.mem_univ _, ?_⟩
    exact Prod.ext rfl (Fin.ext h.symm)

/-- Actual rectangular interface to sharp:eq:rectangle-crossing.
The planar alternative only has to give bad-star connectivity from bottom
to top. Loop erasure, the height bound, and the eight-direction count are proved. -/
theorem rectangle_failure_le_of_planar_alternative {Ω : Type*} [Fintype Ω]
    (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (W H : ℕ) (hH : 0 < H)
    (bad : RectangleSite W H → Ω → Prop)
    (joint : ∀ A, eventMass μ (allBad bad A) ≤ (1 / 32 : ℝ) ^ A.card)
    (failure : Ω → Prop) (planar : ∀ ω, failure ω → ∃ u v,
      u.2.val = 0 ∧ v.2.val + 1 = H ∧ bad u ω ∧
        Relation.ReflTransGen (fun a b => rectangleStar a b ∧ bad b ω) u v) :
    eventMass μ failure ≤ (W : ℝ) * (1 / 4 : ℝ) ^ H := by
  apply crossing_failure_le_of_bad_star_path μ hμ bad joint rectangleStar rectangleStep
    rectangleStar_exists_code (bottomRow W H hH) W H (by simp [bottomRow]) hH failure
  intro ω hω
  obtain ⟨u, v, hu, hv, hbad, walk⟩ := planar ω hω
  obtain ⟨_, _, p⟩ := exists_siteWalkTo_of_reach walk
  obtain ⟨n, A, _, hcard, p'⟩ := p.exists_simple
  have hproj : A.image Prod.snd = (Finset.univ : Finset (Fin H)) := by
    apply Finset.eq_univ_of_forall
    intro j
    obtain ⟨z, hz, he⟩ := p'.visits_level (fun w : RectangleSite W H => w.2.val)
      (fun a b h => h.1.2.2.2.1) j.val (by omega) (by have := j.isLt; omega)
    exact Finset.mem_image.mpr ⟨z, hz, Fin.ext he⟩
  have hheight : H ≤ A.card := by
    have h := Finset.card_image_le (s := A) (f := Prod.snd)
    simpa only [hproj, Finset.card_univ, Fintype.card_fin] using h
  have hidentity : n + 1 - 1 = n := by omega
  refine ⟨n + 1, u, A, hcard ▸ hheight, (mem_bottomRow hH u).2 hu, hcard, ?_, ?_⟩
  · rw [hidentity]
    exact p'.forget_end (fun _ _ h => h.1)
  · exact p'.allBad_of_links bad ω hbad (fun _ _ h => h.2)

/-- Local inputs to a rectangle estimate. The observation can be represented
by padding the erased halo coordinates, so it has the same finite type as the sample. -/
structure LocalRectangleInput {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ)
    (W H : ℕ) (failure : Ω → Prop) where
  height_pos : 0 < H
  bad : RectangleSite W H → Ω → Prop
  near : RectangleSite W H → Finset (RectangleSite W H)
  outside : RectangleSite W H → Ω → Ω
  deletionCap : ℕ
  self_near (s : RectangleSite W H) : s ∈ near s
  near_symm (u v : RectangleSite W H) : u ∈ near v → v ∈ near u
  card_near (s : RectangleSite W H) : (near s).card ≤ deletionCap
  measurable (u v : RectangleSite W H) : v ∉ near u →
    ∃ B : Ω → Prop, ∀ ω, bad v ω ↔ B (outside u ω)
  local_bound (u : RectangleSite W H) (x : Ω) :
    eventMass μ (fun ω => bad u ω ∧ outside u ω = x) ≤
      (1 / 32 : ℝ) ^ deletionCap * eventMass μ (fun ω => outside u ω = x)
  planar (ω : Ω) : failure ω → ∃ u v,
    u.2.val = 0 ∧ v.2.val + 1 = H ∧ bad u ω ∧
      Relation.ReflTransGen (fun a b => rectangleStar a b ∧ bad b ω) u v

theorem LocalRectangleInput.failure_tail {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ}
    {W H : ℕ} {failure : Ω → Prop} (d : LocalRectangleInput μ W H failure)
    (hμ : ∀ ω, 0 ≤ μ ω) (hm : ∑ ω, μ ω = 1) :
    eventMass μ failure ≤ (W : ℝ) * (1 / 4 : ℝ) ^ H := by
  have hjoint (A : Finset (RectangleSite W H)) :
      eventMass μ (allBad d.bad A) ≤ (1 / 32 : ℝ) ^ A.card :=
    allBad_le_base_pow μ hμ hm d.bad d.outside d.near d.deletionCap (1 / 32)
      (by norm_num) (by norm_num) d.self_near d.near_symm d.card_near d.local_bound d.measurable A
  exact rectangle_failure_le_of_planar_alternative μ hμ W H d.height_pos d.bad hjoint failure d.planar

end
end PaperA.FiniteBadEvents
-/
-- P1 END PaperA.RectangularBadCrossing

-- P1 SOURCE PaperA.RootedStarAnimals block
/-
module

public import PaperA.RectangularBadCrossing
public import Mathlib.Data.List.OfFn

/-! The rooted-animal count in Appendix U. Insert one out-and-back
detour at a time until the support of the given connected set is covered. -/

@[expose] public section
namespace PaperA.FiniteBadEvents

noncomputable section
open scoped Classical BigOperators

variable {S : Type*}

def listWalkSupport (step : S → Fin 8 → S) : S → List (Fin 8) → Finset S
  | u, [] => {u}
  | u, a :: as => insert u (listWalkSupport step (step u a) as)

def listWalkEnd (step : S → Fin 8 → S) : S → List (Fin 8) → S
  | u, [] => u
  | u, a :: as => listWalkEnd step (step u a) as

theorem root_mem_listWalkSupport (step : S → Fin 8 → S) (u : S) (cs : List (Fin 8)) :
    u ∈ listWalkSupport step u cs := by
  cases cs <;> simp [listWalkSupport]

private theorem insert_detour (step : S → Fin 8 → S) {u v : S} {out back : Fin 8}
    (hout : step u out = v) (hback : step v back = u) (cs : List (Fin 8)) :
    listWalkSupport step u (out :: back :: cs) = insert v (listWalkSupport step u cs) ∧
      listWalkEnd step u (out :: back :: cs) = listWalkEnd step u cs := by
  simp only [listWalkSupport, listWalkEnd, hout, hback, and_true]
  rw [Finset.insert_comm, Finset.insert_eq_of_mem (root_mem_listWalkSupport step u cs)]

private theorem splice_detour (step : S → Fin 8 → S) {u v : S} {out back : Fin 8}
    (hout : step u out = v) (hback : step v back = u) (root : S) (cs : List (Fin 8))
    (hu : u ∈ listWalkSupport step root cs) :
    ∃ cs', cs'.length = cs.length + 2 ∧
      listWalkSupport step root cs' = insert v (listWalkSupport step root cs) ∧
      listWalkEnd step root cs' = listWalkEnd step root cs := by
  induction cs generalizing root with
  | nil =>
    have he : u = root := Finset.mem_singleton.mp hu
    subst root
    exact ⟨[out, back], rfl, insert_detour step hout hback []⟩
  | cons a cs ih =>
    have he : u = root ∨ u ∈ listWalkSupport step (step root a) cs := Finset.mem_insert.mp hu
    rcases he with he | he
    · subst root
      exact ⟨out :: back :: a :: cs, by simp, insert_detour step hout hback (a :: cs)⟩
    · obtain ⟨ds, hl, hs, hd⟩ := ih (step root a) he
      refine ⟨a :: ds, by simp [hl], ?_, ?_⟩
      · simp only [listWalkSupport, hs, Finset.insert_comm]
      · simpa only [listWalkEnd] using hd

private theorem exists_link_across {r : S → S → Prop} {x y : S}
    (walk : Relation.ReflTransGen r x y) (A : Finset S) (hx : x ∈ A) (hy : y ∉ A) :
    ∃ u ∈ A, ∃ v ∉ A, r u v := by
  induction walk using Relation.ReflTransGen.head_induction_on with
  | refl => exact (hy hx).elim
  | @head a b link tail ih =>
    by_cases hb : b ∈ A
    · exact ih hb
    · exact ⟨a, hx, b, hb, link⟩

/-- A connected animal of t sites has a rooted closed traversal of
2(t-1) direction symbols. Children can be inserted as out-and-back detours. -/
theorem exists_rooted_animal_traversal (star : S → S → Prop)
    (hsymm : ∀ a b, star a b → star b a)
    (step : S → Fin 8 → S) (hstep : ∀ u v, star u v → ∃ d, step u d = v)
    (C : Finset S) (root : S) (hroot : root ∈ C)
    (connected : ∀ v ∈ C, Relation.ReflTransGen (fun a b => a ∈ C ∧ b ∈ C ∧ star a b) root v) :
    ∃ cs : List (Fin 8), cs.length = 2 * (C.card - 1) ∧
      listWalkSupport step root cs = C ∧ listWalkEnd step root cs = root := by
  have grow (remaining : ℕ) :
      ∀ cs : List (Fin 8), listWalkSupport step root cs ⊆ C →
        cs.length = 2 * ((listWalkSupport step root cs).card - 1) →
        listWalkEnd step root cs = root →
        C.card - (listWalkSupport step root cs).card = remaining →
        ∃ ds : List (Fin 8), ds.length = 2 * (C.card - 1) ∧
          listWalkSupport step root ds = C ∧ listWalkEnd step root ds = root := by
    induction remaining using Nat.strong_induction_on with
    | ind remaining ih =>
      intro cs hsub hlength hend hremaining
      let A := listWalkSupport step root cs
      have hrootA : root ∈ A := root_mem_listWalkSupport step root cs
      have hA₀ : 0 < A.card := Finset.card_pos.mpr ⟨root, hrootA⟩
      by_cases hA : A = C
      · exact ⟨cs, hA ▸ hlength, hA, hend⟩
      · have hnot : ¬ C ⊆ A := fun h => hA (Finset.Subset.antisymm hsub h)
        obtain ⟨target, htarget⟩ := Finset.sdiff_nonempty.mpr hnot
        obtain ⟨htC, htA⟩ := Finset.mem_sdiff.mp htarget
        obtain ⟨u, hu, v, hv, _, hvC, huv⟩ :=
          exists_link_across (connected target htC) A hrootA htA
        obtain ⟨out, hout⟩ := hstep u v huv
        obtain ⟨back, hback⟩ := hstep v u (hsymm u v huv)
        obtain ⟨ds, hdlen, hds, hdend⟩ := splice_detour step hout hback root cs hu
        have hcard : (listWalkSupport step root ds).card = A.card + 1 := by
          rw [hds, Finset.card_insert_of_notMem hv]
        have hsub' : listWalkSupport step root ds ⊆ C := by
          rw [hds]
          exact Finset.insert_subset_iff.mpr ⟨hvC, hsub⟩
        have hlt : C.card - (listWalkSupport step root ds).card < remaining := by
          have hle := Finset.card_le_card hsub'
          change C.card - A.card = remaining at hremaining
          rw [hcard] at hle ⊢
          omega
        apply ih _ hlt ds hsub' _ (hdend.trans hend) rfl
        change cs.length = 2 * (A.card - 1) at hlength
        rw [hdlen, hlength, hcard]
        omega
  apply grow (C.card - (listWalkSupport step root []).card) []
  · intro u hu
    have he : u = root := Finset.mem_singleton.mp hu
    exact he.symm ▸ hroot
  · simp [listWalkSupport]
  · rfl
  · rfl

/-- Supports of all connected rooted animals of t sites are contained in
this finite family, of size at most 8^(2(t-1)). -/
def animalCodes (step : S → Fin 8 → S) (root : S) (t : ℕ) : Finset (Finset S) :=
  Finset.univ.image (fun f : Fin (2 * (t - 1)) → Fin 8 => listWalkSupport step root (List.ofFn f))

theorem animalCodes_card (step : S → Fin 8 → S) (root : S) (t : ℕ) :
    (animalCodes step root t).card ≤ 8 ^ (2 * (t - 1)) := by
  unfold animalCodes
  simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using
    (Finset.card_image_le (s := (Finset.univ : Finset (Fin (2 * (t - 1)) → Fin 8)))
      (f := fun f => listWalkSupport step root (List.ofFn f)))

theorem list_ofFn_cast_get {A : Type*} (code : List A) {n : ℕ} (hlen : code.length = n) :
    List.ofFn (code.get ∘ Fin.cast hlen.symm) = code := by
  subst n
  have he : code.get ∘ Fin.cast (rfl : code.length = code.length) = code.get := by
    funext j
    rfl
  rw [he]
  exact List.ofFn_get code

theorem mem_animalCodes_of_connected (star : S → S → Prop)
    (hsymm : ∀ a b, star a b → star b a)
    (step : S → Fin 8 → S) (hstep : ∀ u v, star u v → ∃ d, step u d = v)
    (C : Finset S) (root : S) (hroot : root ∈ C)
    (connected : ∀ v ∈ C, Relation.ReflTransGen (fun a b => a ∈ C ∧ b ∈ C ∧ star a b) root v) :
    C ∈ animalCodes step root C.card := by
  obtain ⟨code, hlen, hs, _⟩ := exists_rooted_animal_traversal star hsymm step hstep C root hroot connected
  apply Finset.mem_image.mpr
  refine ⟨code.get ∘ Fin.cast hlen.symm, Finset.mem_univ _, ?_⟩
  rw [list_ofFn_cast_get code hlen]
  exact hs

end
end PaperA.FiniteBadEvents
-/
-- P1 END PaperA.RootedStarAnimals

-- P1 SOURCE PaperA.SlabFineBoundarySeparator block
/-
module

public import PaperA.RectangleBadArc

/-! The matching separator discharges the geometric input in Appendix U's
boundary-shadow estimate on the actual four sides. -/

@[expose] public section
namespace PaperA.FiniteBadEvents

noncomputable section
open scoped BigOperators Classical
open RectangleContour

private theorem mem_fineSide_iff_coordinate {W H : ℕ} (hW : 0 < W) (hH : 0 < H)
    (i : Fin 4) (x : RectangleSite W H) : x ∈ fineSide hW hH i ↔
      if i.val < 2 then x.1.val = (if i.val = 0 then 0 else W - 1)
      else x.2.val = (if i.val = 2 then 0 else H - 1) := by
  have hm : x ∈ fineSide hW hH i ↔ ∃ z, fineSideEmbedding hW hH i z = x := by
    simp [fineSide, Finset.mem_map]
  rw [hm]
  by_cases hi : i.val < 2
  · simp only [if_pos hi]
    constructor
    · rintro ⟨z, rfl⟩
      simp [fineSideEmbedding, hi]
    · intro he
      let z : Fin (fineSideRowCount W H i) := ⟨x.2.val, by simpa [fineSideRowCount, hi] using x.2.isLt⟩
      refine ⟨z, ?_⟩
      simp only [fineSideEmbedding, hi, dite_true, Function.Embedding.coeFn_mk]
      exact Prod.ext (Fin.ext he.symm) (Fin.ext rfl)
  · simp only [if_neg hi]
    constructor
    · rintro ⟨z, rfl⟩
      simp only [fineSideEmbedding, hi, dite_false]
      rfl
    · intro he
      let z : Fin (fineSideRowCount W H i) := ⟨x.1.val, by simpa [fineSideRowCount, hi] using x.1.isLt⟩
      refine ⟨z, ?_⟩
      simp only [fineSideEmbedding, hi, dite_false, Function.Embedding.coeFn_mk]
      exact Prod.ext (Fin.ext rfl) (Fin.ext he.symm)

private theorem boundaryVertex_of_side {W H : ℕ} (i : Fin 4) (x : RectangleSite (W + 1) (H + 1))
    (hx : x ∈ fineSide (by omega) (by omega) i) : boundaryVertex W H (rectanglePoint x) := by
  have hm := (mem_fineSide_iff_coordinate (by omega) (by omega) i x).mp hx
  refine ⟨Nat.le_of_lt_succ x.1.isLt, Nat.le_of_lt_succ x.2.isLt, ?_⟩
  fin_cases i <;> simp_all <;> tauto

private theorem mem_fineBoundary_of_boundaryVertex {W H : ℕ} (x : RectangleSite (W + 1) (H + 1))
    (hx : boundaryVertex W H (rectanglePoint x)) : x ∈ fineBoundary (by omega) (by omega) := by
  rcases hx.2.2 with h | h | h | h <;> unfold fineBoundary <;> apply Finset.mem_biUnion.mpr
  · exact ⟨0, Finset.mem_univ _, (mem_fineSide_iff_coordinate _ _ _ _).mpr (by simpa using h)⟩
  · exact ⟨1, Finset.mem_univ _, (mem_fineSide_iff_coordinate _ _ _ _).mpr (by simpa using h)⟩
  · exact ⟨2, Finset.mem_univ _, (mem_fineSide_iff_coordinate _ _ _ _).mpr (by simpa using h)⟩
  · exact ⟨3, Finset.mem_univ _, (mem_fineSide_iff_coordinate _ _ _ _).mpr (by simpa using h)⟩

private theorem star_symmetric {W H : ℕ} (u v : RectangleSite W H) (h : rectangleStar u v) : rectangleStar v u := by
  rcases h with ⟨hne, ha, hb, hc, hd⟩
  exact ⟨hne.symm, hb, ha, hd, hc⟩

private theorem badCluster_connected {W H : ℕ} {bad : RectangleSite W H → Prop}
    {u : RectangleSite W H} (hu : bad u) {v : RectangleSite W H} (hv : v ∈ fineBadCluster bad u) :
    Relation.ReflTransGen (fun a b => a ∈ fineBadCluster bad u ∧ b ∈ fineBadCluster bad u ∧ rectangleStar a b) u v := by
  have reach := (mem_fineBadCluster.mp hv).2
  induction reach with
  | refl => exact .refl
  | tail h step ih =>
    apply (ih (mem_fineBadCluster.mpr ⟨step.2.1,h⟩)).tail
    exact ⟨mem_fineBadCluster.mpr ⟨step.2.1,h⟩, mem_fineBadCluster.mpr ⟨step.2.2,h.tail step⟩, step.1⟩

private theorem between_mem_image {S : Type*} {C : Finset S} {axis : S → ℕ} {lo hi n : ℕ}
    (projection : C.image axis = Finset.Icc lo hi) {u v : S} (hu : u ∈ C) (hv : v ∈ C)
    (hn : (axis u ≤ n ∧ n ≤ axis v) ∨ (axis v ≤ n ∧ n ≤ axis u)) :
    n ∈ C.image axis := by
  have h₁ := Finset.mem_image_of_mem axis hu
  have h₂ := Finset.mem_image_of_mem axis hv
  rw [projection] at h₁ h₂ ⊢
  obtain ⟨_,_⟩ := Finset.mem_Icc.mp h₁
  obtain ⟨_,_⟩ := Finset.mem_Icc.mp h₂
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

private theorem le_card_of_full_projection {S : Type*} {C : Finset S} {axis : S → ℕ}
    {lo hi k : ℕ} (projection : C.image axis = Finset.Icc lo hi)
    (h₀ : 0 ∈ C.image axis) (hk : k ∈ C.image axis) : k + 1 ≤ C.card := by
  have bound : (C.image axis).card ≤ C.card := Finset.card_image_le
  rw [projection] at h₀ hk bound
  obtain ⟨_,_⟩ := Finset.mem_Icc.mp h₀
  obtain ⟨_,_⟩ := Finset.mem_Icc.mp hk
  rw [Nat.card_Icc] at bound
  omega

set_option maxHeartbeats 2000000 in
/-- Any two disconnected good sites on the boundary are separated by a
boundary-touching bad cluster of size at least the short side, or one of
the sites is in the projection of that cluster to its assigned side. -/
theorem fineBoundarySeparator_rect {W H : ℕ} {Ω : Type*}
    (hW : 0 < W) (hH : 0 < H) (hN : 2 ≤ min W H)
    (bad : RectangleSite W H → Ω → Prop) : fineBoundarySeparator hW hH bad := by
  obtain ⟨W, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show W ≠ 0 by omega)
  obtain ⟨H, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show H ≠ 0 by omega)
  intro ω i j x y hxi hyj hx hy hn
  let b := fun u => bad u ω
  have notReach : ¬goodReach rectangleNearest (fun v (_ : Unit) => b v) () x y := hn
  obtain ⟨u,v,hub,hu,hv,reach,hgeo⟩ := exists_badStar_box_of_disconnected (by omega) (by omega) b x y
    (boundaryVertex_of_side i x hxi) (boundaryVertex_of_side j y hyj) hx hy notReach
  let C := fineBadCluster b u
  have huC : u ∈ C := mem_fineBadCluster.mpr ⟨hu,.refl⟩
  have hvC : v ∈ C := mem_fineBadCluster.mpr ⟨hv,reach⟩
  have hC : C ∈ fineBoundaryClusters hW hH b :=
    Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨mem_fineBoundary_of_boundaryVertex u hub, hu⟩, rfl⟩
  refine ⟨C, hC, ?_⟩
  let X (z : RectangleSite (W + 1) (H + 1)) := z.1.val
  let Y (z : RectangleSite (W + 1) (H + 1)) := z.2.val
  have conn : ∀ z ∈ C, Relation.ReflTransGen (fun a b => a ∈ C ∧ b ∈ C ∧ rectangleStar a b) u z :=
    fun _ hz => badCluster_connected hu hz
  obtain ⟨loX, hiX, projX, _⟩ := projection_eq_Icc_of_connected rectangleStar star_symmetric X
    (fun _ _ h => h.2.1) C u huC conn
  obtain ⟨loY, hiY, projY, _⟩ := projection_eq_Icc_of_connected rectangleStar star_symmetric Y
    (fun _ _ h => h.2.2.2.1) C u huC conn
  have shadow (t : Fin 4) (z : RectangleSite (W + 1) (H + 1)) (hz : z ∈ fineSide hW hH t)
      (box : betweenCoords (rectanglePoint u) (rectanglePoint v) (rectanglePoint z)) :
      z ∈ projectedShadow (fineSide hW hH t) (fineSideAxis t) C := by
    have hmem : fineSideAxis t z ∈ C.image (fineSideAxis t) := by
      by_cases ht : t.val < 2
      · have axis_eq : fineSideAxis t = Y := funext fun _ => if_pos ht
        rw [axis_eq]
        exact between_mem_image projY huC hvC box.2
      · have axis_eq : fineSideAxis t = X := funext fun _ => if_neg ht
        rw [axis_eq]
        exact between_mem_image projX huC hvC box.1
    obtain ⟨q,hq,eq⟩ := Finset.mem_image.mp hmem
    apply Finset.mem_filter.mpr
    exact ⟨hz, q, hq, by omega, by omega⟩
  rcases hgeo with span | box | box
  · left
    have fullX (h₀ : 0 ∈ C.image X) (hW' : W ∈ C.image X) : min (W+1) (H+1) ≤ C.card :=
      (min_le_left _ _).trans (le_card_of_full_projection projX h₀ hW')
    have fullY (h₀ : 0 ∈ C.image Y) (hH' : H ∈ C.image Y) : min (W+1) (H+1) ≤ C.card :=
      (min_le_right _ _).trans (le_card_of_full_projection projY h₀ hH')
    have xu := Finset.mem_image_of_mem X huC
    have xv := Finset.mem_image_of_mem X hvC
    have yu := Finset.mem_image_of_mem Y huC
    have yv := Finset.mem_image_of_mem Y hvC
    change (X u = 0 ∧ X v = W) ∨ (X v = 0 ∧ X u = W) ∨
      (Y u = 0 ∧ Y v = H) ∨ (Y v = 0 ∧ Y u = H) at span
    rcases span with ⟨h₀,he⟩ | ⟨h₀,he⟩ | ⟨h₀,he⟩ | ⟨h₀,he⟩
    · exact fullX (by simpa only [h₀] using xu) (by simpa only [he] using xv)
    · exact fullX (by simpa only [h₀] using xv) (by simpa only [he] using xu)
    · exact fullY (by simpa only [h₀] using yu) (by simpa only [he] using yv)
    · exact fullY (by simpa only [h₀] using yv) (by simpa only [he] using yu)
  · exact Or.inr (Or.inl (shadow i x hxi box))
  · exact Or.inr (Or.inr (shadow j y hyj box))

set_option maxHeartbeats 850000 in
/-- Appendix U's boundary-shadow estimate for a nearly square site
rectangle, with the original joint-bad exponent and four-side bound. -/
theorem fineRectangle_boundaryShadow {W H : ℕ} {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ)
    (hμ : ∀ ω, 0 ≤ μ ω) (hm : ∑ ω, μ ω = 1)
    (hW : 0 < W) (hH : 0 < H) (hN : 2 ≤ min W H) (hWH : W ≤ H + 1) (hHW : H ≤ W + 1)
    (bad : RectangleSite W H → Ω → Prop)
    (hjoint : ∀ A, eventMass μ (allBad bad A) ≤ (1 / (2 : ℝ)^512) ^ A.card) :
    1 - 2 * (1 / 2 : ℝ) ^ (10 * min W H) ≤
      eventMass μ (goodBoundary rectangleNearest bad (fineSide hW hH) (min W H)) :=
  fineRectangle_goodBoundary_mass μ hμ hm hW hH hN hWH hHW bad hjoint
    (fineBoundarySeparator_rect hW hH hN bad)

end
end PaperA.FiniteBadEvents
-/
-- P1 END PaperA.SlabFineBoundarySeparator

-- P1 SOURCE PaperA.SlabFineBoundarySites block
/-
module

public import PaperA.BoundaryShadowGeometry
public import PaperA.RectangleSiteSeparation

/-! The boundary-shadow count on the actual fine rectangle. The four
sides and the bad star components are finite sets of real fine sites. -/

@[expose] public section
namespace PaperA.FiniteBadEvents

noncomputable section
open scoped BigOperators Classical

def fineSideRowCount (W H : ℕ) (i : Fin 4) : ℕ := if i.val < 2 then H else W

/-- Low and high first-coordinate sides, then low and high
second-coordinate sides, with the original varying row index. -/
def fineSideEmbedding {W H : ℕ} (hW : 0 < W) (hH : 0 < H) (i : Fin 4) :
    Fin (fineSideRowCount W H i) ↪ RectangleSite W H :=
  if hi : i.val < 2 then
    ⟨fun a => (⟨if i.val = 0 then 0 else W - 1, by split <;> omega⟩,
      ⟨a.val, by simpa [fineSideRowCount, hi] using a.isLt⟩),
      fun _ _ he => Fin.ext (congrArg (fun z : RectangleSite W H => z.2.val) he)⟩
  else
    ⟨fun a => (⟨a.val, by simpa [fineSideRowCount, hi] using a.isLt⟩,
      ⟨if i.val = 2 then 0 else H - 1, by split <;> omega⟩),
      fun _ _ he => Fin.ext (congrArg (fun z : RectangleSite W H => z.1.val) he)⟩

def fineSide {W H : ℕ} (hW : 0 < W) (hH : 0 < H) (i : Fin 4) : Finset (RectangleSite W H) :=
  Finset.univ.map (fineSideEmbedding hW hH i)

def fineSideAxis {W H : ℕ} (i : Fin 4) (x : RectangleSite W H) : ℕ :=
  if i.val < 2 then x.2.val else x.1.val

theorem fineSide_card {W H : ℕ} (hW : 0 < W) (hH : 0 < H) (i : Fin 4) :
    (fineSide hW hH i).card = fineSideRowCount W H i := by
  simp [fineSide]

theorem fineSideAxis_embedding {W H : ℕ} (hW : 0 < W) (hH : 0 < H) (i : Fin 4)
    (x : Fin (fineSideRowCount W H i)) : fineSideAxis i (fineSideEmbedding hW hH i x) = x.val := by
  by_cases hi : i.val < 2
  · simp only [fineSideAxis, if_pos hi, fineSideEmbedding, dif_pos hi] <;> rfl
  · simp only [fineSideAxis, if_neg hi, fineSideEmbedding, dif_neg hi] <;> rfl

def fineBoundary {W H : ℕ} (hW : 0 < W) (hH : 0 < H) : Finset (RectangleSite W H) :=
  Finset.univ.biUnion (fineSide hW hH)

theorem fineBoundary_card_le {W H : ℕ} (hW : 0 < W) (hH : 0 < H)
    (hN : 2 ≤ min W H) (hWH : W ≤ H + 1) (hHW : H ≤ W + 1) :
    (fineBoundary hW hH).card ≤ 5 * min W H := by
  have h := Finset.card_biUnion_le (s := (Finset.univ : Finset (Fin 4))) (t := fineSide hW hH)
  simp only [fineSide_card, Fin.sum_univ_four, fineSideRowCount] at h
  change (fineBoundary hW hH).card ≤ H + H + W + W at h
  exact h.trans (by omega)

variable {W H : ℕ} {Ω : Type*}

abbrev rectangleBadStarLink (bad : RectangleSite W H → Prop) (x y : RectangleSite W H) :=
  rectangleStar x y ∧ bad x ∧ bad y

private theorem rectangleStar_symm' {x y : RectangleSite W H} (h : rectangleStar x y) : rectangleStar y x := by
  rcases h with ⟨hne, ha, hb, hc, hd⟩
  exact ⟨Ne.symm hne, hb, ha, hd, hc⟩

private theorem badReach_symm {bad : RectangleSite W H → Prop} {x y : RectangleSite W H}
    (reach : Relation.ReflTransGen (rectangleBadStarLink bad) x y) : Relation.ReflTransGen (rectangleBadStarLink bad) y x := by
  induction reach with
  | refl => exact .refl
  | tail _ h ih => exact ih.head ⟨rectangleStar_symm' h.1, h.2.2, h.2.1⟩

/-- A boundary cluster uses exactly one connected component of bad sites. -/
def fineBadCluster (bad : RectangleSite W H → Prop) (x : RectangleSite W H) : Finset (RectangleSite W H) :=
  Finset.univ.filter fun y => bad y ∧ Relation.ReflTransGen (rectangleBadStarLink bad) x y

@[simp] theorem mem_fineBadCluster {bad : RectangleSite W H → Prop} {x y : RectangleSite W H} :
    y ∈ fineBadCluster bad x ↔ bad y ∧ Relation.ReflTransGen (rectangleBadStarLink bad) x y := by
  simp [fineBadCluster]

def fineBoundaryClusters (hW : 0 < W) (hH : 0 < H) (bad : RectangleSite W H → Prop) :
    Finset (Finset (RectangleSite W H)) :=
  ((fineBoundary hW hH).filter bad).image (fineBadCluster bad)

private theorem fineBoundaryClusters_disjoint (hW : 0 < W) (hH : 0 < H) (bad : RectangleSite W H → Prop) :
    (↑(fineBoundaryClusters hW hH bad) : Set (Finset (RectangleSite W H))).PairwiseDisjoint id := by
  intro S hS T hT hne
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hS
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hT
  apply Finset.disjoint_left.mpr
  intro z hz hzy
  have hxy := (mem_fineBadCluster.mp hz).2.trans (badReach_symm (mem_fineBadCluster.mp hzy).2)
  apply hne
  ext t
  simp only [mem_fineBadCluster]
  exact and_congr_right (fun _ => ⟨fun ht => (badReach_symm hxy).trans ht, hxy.trans⟩)

private theorem fineBoundaryClusters_root (hW : 0 < W) (hH : 0 < H) (bad : RectangleSite W H → Prop)
    {C : Finset (RectangleSite W H)} (hC : C ∈ fineBoundaryClusters hW hH bad) :
    ∃ x ∈ fineBoundary hW hH, x ∈ C ∧
      ∀ y ∈ C, Relation.ReflTransGen (fun u v => u ∈ C ∧ v ∈ C ∧ rectangleStar u v) x y := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hC
  obtain ⟨hxb, hbad⟩ := Finset.mem_filter.mp hx
  refine ⟨x, hxb, mem_fineBadCluster.mpr ⟨hbad, .refl⟩, ?_⟩
  intro y hy
  have reach := (mem_fineBadCluster.mp hy).2
  induction reach with
  | refl => exact .refl
  | tail hp hs ih =>
    exact (ih (mem_fineBadCluster.mpr ⟨hs.2.1, hp⟩)).tail
      ⟨mem_fineBadCluster.mpr ⟨hs.2.1, hp⟩, mem_fineBadCluster.mpr ⟨hs.2.2, hp.tail hs⟩, hs.1⟩

/-- The boundary pair separator needed for the shadow step, stated on
the real boundary-touching bad components. -/
def fineBoundarySeparator (hW : 0 < W) (hH : 0 < H) (bad : RectangleSite W H → Ω → Prop) : Prop :=
  ∀ ω i j x y, x ∈ fineSide hW hH i → y ∈ fineSide hW hH j → ¬ bad x ω → ¬ bad y ω →
    ¬goodReach rectangleNearest bad ω x y → ∃ C ∈ fineBoundaryClusters hW hH (fun u => bad u ω),
      min W H ≤ C.card ∨ x ∈ projectedShadow (fineSide hW hH i) (fineSideAxis i) C ∨
        y ∈ projectedShadow (fineSide hW hH j) (fineSideAxis j) C

set_option maxHeartbeats 850000 in
/-- Instantiate the shadow count with the actual fine rectangle and its
boundary-touching components. The planar matching separator is the
geometric obligation for these same components. -/
theorem fineRectangle_goodBoundary_mass [Fintype Ω] (μ : Ω → ℝ)
    (hμ : ∀ ω, 0 ≤ μ ω) (hm : ∑ ω, μ ω = 1)
    (hW : 0 < W) (hH : 0 < H) (hN : 2 ≤ min W H) (hWH : W ≤ H + 1) (hHW : H ≤ W + 1)
    (bad : RectangleSite W H → Ω → Prop)
    (hjoint : ∀ A, eventMass μ (allBad bad A) ≤ (1 / (2 : ℝ)^512) ^ A.card)
    (separator : fineBoundarySeparator hW hH bad) :
    1 - 2 * (1 / 2 : ℝ) ^ (10 * min W H) ≤
      eventMass μ (goodBoundary rectangleNearest bad (fineSide hW hH) (min W H)) := by
  let e := Fintype.equivFin (RectangleSite W H)
  let : LinearOrder (RectangleSite W H) := LinearOrder.lift' e e.injective
  apply boundary_shadow_of_projected_clusters μ hμ hm rectangleNearest rectangleStar
    (fun _ _ h => rectangleStar_symm' h) rectangleStep rectangleStar_exists_code bad (fineSide hW hH)
    fineSideAxis ?_ ?_ (fun ω => fineBoundaryClusters hW hH (fun u => bad u ω))
    (min W H) (by omega) ?_ (fun ω => fineBoundaryClusters_disjoint hW hH _) ?_ ?_ separator hjoint
    (fineBoundary hW hH) (fineBoundary_card_le hW hH hN hWH hHW) (fun _ C hC => fineBoundaryClusters_root hW hH _ hC)
  · intro i u v hv
    rcases hv with ⟨_, hx, _, hy, _⟩
    by_cases h : i.val < 2 <;> simp only [fineSideAxis, h, ite_true, ite_false, hx, hy]
  · intro i u hu v hv he
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hv
    rw [fineSideAxis_embedding, fineSideAxis_embedding] at he
    exact congrArg (fineSideEmbedding hW hH i) (Fin.ext he)
  · intro i
    rw [fineSide_card]
    unfold fineSideRowCount
    split <;> omega
  · intro ω x hx
    have hmemAll : ∃ C ∈ fineBoundaryClusters hW hH (fun u => bad u ω), x ∈ C := by
      let : DecidableEq (RectangleSite W H) := Classical.decEq _
      exact Finset.mem_biUnion.mp hx
    obtain ⟨C, hC, hmem⟩ := hmemAll
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hC
    exact (mem_fineBadCluster.mp hmem).1
  · intro ω i x hx hbad
    refine ⟨fineBadCluster (fun u => bad u ω) x, Finset.mem_image.mpr ⟨x, ?_, rfl⟩,
      mem_fineBadCluster.mpr ⟨hbad, .refl⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩, hbad⟩

end
end PaperA.FiniteBadEvents
-/
-- P1 END PaperA.SlabFineBoundarySites
