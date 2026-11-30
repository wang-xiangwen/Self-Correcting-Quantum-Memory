module
public import PaperA.ProjectionSafety

/-! The shifted dual cell correspondence and the physical edge stabilizers. -/
@[expose] public section
namespace PaperA.Cubical.Grid
noncomputable section
open scoped Classical Fin.NatCast
open Tile
variable {L : ℕ} [NeZero L]

/-- An active dual interval at x becomes a primal vertex at x+1. -/
def dualTile : Tile L → Tile L | vertex x => edge x | edge x => vertex (x+1)
def undoTile : Tile L → Tile L | vertex x => edge (x-1) | edge x => vertex x
def tileMap (f : Tile L → Tile L) : {n : ℕ} → Word L n → Word L n
  | 0, _ => ()
  | _+1, (a,w) => (f a,tileMap f w)

private theorem undo_word {n : ℕ} (w : Word L n) :
    tileMap undoTile (tileMap dualTile w) = w := by
  induction n with
  | zero => cases w; rfl
  | succ n ih =>
    obtain ⟨a,w⟩ := w
    cases a <;> simp [tileMap,undoTile,dualTile,ih w]

theorem dual_degree {n : ℕ} (w : Word L n) : degree (tileMap dualTile w) + degree w = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,w⟩ := w
    have h := ih w
    cases a <;> simp only [tileMap,dualTile,degree] <;> omega

theorem dual_native (I : Finset Axis) (y : Vertex L) :
    tileMap dualTile (native I y) = native Iᶜ (fun i => if i ∈ I then y i+1 else y i) := by
  have map_four (t : Axis → Tile L) : tileMap dualTile (four t) = four (fun i => dualTile (t i)) := rfl
  rw [native,map_four,native]
  congr 1; funext i
  by_cases hi : i ∈ I <;> simp [hi,dualTile]

/-- Cellular coboundary on primal cells. A vertex at x is incident to the
positive edges based at x-1 and x. In degree one this gives the edge star. -/
def coboundary : (n : ℕ) → Map (Word L n) (Word L n)
  | 0 => 0
  | n+1 => extend fun a => match a with
    | edge x => (cons (edge x)).comp (coboundary n)
    | vertex x => (cons (vertex x)).comp (coboundary n) + cons (edge (x-1)) + cons (edge x)

def dualChain (n : ℕ) : Map (Word L n) (Word L n) := recode (tileMap dualTile)

private theorem co_edge {n} (x : Fin L) (c : Chain (Word L n)) :
    coboundary (n+1) (cons (edge x) c) = cons (edge x) (coboundary n c) := by
  rw [coboundary,extend_cons]; rfl

private theorem co_vertex {n} (x : Fin L) (c : Chain (Word L n)) :
    coboundary (n+1) (cons (vertex x) c) = cons (vertex x) (coboundary n c) +
      cons (edge (x-1)) c + cons (edge x) c := by
  rw [coboundary,extend_cons]; rfl

private theorem dual_cons {n} (a : Tile L) (c : Chain (Word L n)) :
    dualChain (n+1) (cons a c) = cons (dualTile a) (dualChain n c) := by
  apply on_support ((dualChain (n+1)).comp (cons a)) ((cons (dualTile a)).comp (dualChain n)) c
  intro w _
  simp only [LinearMap.comp_apply,dualChain,cons_atom (n:=n),recode_atom,tileMap]

theorem dual_boundary (n : ℕ) (c : Chain (Word L n)) :
    dualChain n (d n c) = coboundary n (dualChain n c) := by
  induction n with
  | zero => simp [d,coboundary]
  | succ n ih =>
    apply on_support ((dualChain (n+1)).comp (d (n+1))) ((coboundary (n+1)).comp (dualChain (n+1))) c
    rintro ⟨a,w⟩ _
    simp only [LinearMap.comp_apply,← cons_atom (n:=n) a w]
    cases a with
    | vertex x =>
      rw [d_vertex,dual_cons,dual_cons,dualTile,co_edge,ih]
    | edge x =>
      rw [d_edge,map_add,map_add,dual_cons,dual_cons,dual_cons,dual_cons]
      simp only [dualTile,co_vertex (n:=n),show x+1-1=x by abel,ih]

theorem dual_exists (hL : 5 ≤ L) {p : Face (Fin L)} (hp : legalFace p) :
    ∃ q, legalFace q ∧ faceKey q = tileMap dualTile (faceKey p) := by
  obtain ⟨di,_⟩ := word_shape hL {p.first,p.second} p.shape (by simpa [legal,legalFace] using hp)
  have hd : degree (faceKey p) = 2 := by rw [degree_dirs,faceKey,di]; simp [p.ordered.ne]
  have hh := dual_degree (faceKey p)
  exact every_face hL _ (by omega)

/-- On legal faces this is equation (B-dual-map). The total extension fixes
unused malformed endpoint records so the physical order pulls back verbatim. -/
def dualFace (hL : 5 ≤ L) (p : Face (Fin L)) : Face (Fin L) :=
  if hp : legalFace p then (dual_exists hL hp).choose else p

theorem dualFace_spec (hL : 5 ≤ L) {p : Face (Fin L)} (hp : legalFace p) :
    legalFace (dualFace hL p) ∧ faceKey (dualFace hL p) = tileMap dualTile (faceKey p) := by
  simpa only [dualFace,dite_eq_left hp] using (dual_exists hL hp).choose_spec

theorem dualFace_injective (hL : 5 ≤ L) : Function.Injective (dualFace (L:=L) hL) := by
  intro p q eqn
  by_cases hp : legalFace p <;> by_cases hq : legalFace q
  · apply faceKey_injective hL hp hq
    have h := (dualFace_spec hL hp).2.symm.trans ((congrArg faceKey eqn).trans (dualFace_spec hL hq).2)
    simpa only [undo_word] using congrArg (tileMap undoTile) h
  · rw [show dualFace hL q = q by simp [dualFace,hq]] at eqn
    exact (hq (eqn ▸ (dualFace_spec hL hp).1)).elim
  · have same : dualFace hL p = p := by simp [dualFace,hp]
    exact (hp ((same.symm.trans eqn) ▸ (dualFace_spec hL hq).1)).elim
  · simpa [dualFace,hp,hq] using eqn

@[instance_reducible] def dualOrder [LinearOrder (Face (Fin L))] (hL : 5 ≤ L) : LinearOrder (Face (Fin L)) :=
  LinearOrder.lift' (dualFace hL) (dualFace_injective hL)

private theorem dual_face_chain (hL : 5 ≤ L) (c : FC L) (hc : ∀ p ∈ c.support, legalFace p) :
    recode faceKey (recode (dualFace hL) c) = dualChain 4 (recode faceKey c) := by
  apply on_support ((recode faceKey).comp _) ((dualChain 4).comp _) c
  intro p hp
  simp only [LinearMap.comp_apply,dualChain,recode_atom,(dualFace_spec hL (hc p hp)).2]

/-- The dual residue on physical faces is a sum of primal edge stars. All
minimum-filling ties are resolved in the supplied physical face order. -/
theorem dual_projection_safety [LinearOrder (Face (Fin L))] (hL : 32 ≤ L)
    (s : EC L) (physical : ∃ c, fills s c) (f : Face (Fin L)) (hf : legalFace f)
    (τ : ℕ) (cut : 2*(2*τ+1)<L) (hs : good s τ) :
    let size : 5 ≤ L := by omega
    letI := dualOrder (L:=L) size
    let r := localCorrection s + atom f + localCorrection (s + boundaryFace f)
    ∃ g : Chain (Word L 4), (∀ w ∈ g.support, degree w = 1) ∧
      coboundary 4 g = recode faceKey (recode (dualFace size) r) := by
  let size : 5 ≤ L := by omega
  let := dualOrder (L:=L) size
  let r := localCorrection s + atom f + localCorrection (s + boundaryFace f)
  obtain ⟨B,g,hg,hr,er,_⟩ := projection_certificate hL s physical f hf τ cut hs
  refine ⟨dualChain 4 g,?_,?_⟩
  · intro w hw
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
    have deg := (hg hv).2
    have sum := dual_degree v
    omega
  · change coboundary 4 (dualChain 4 g) = recode faceKey (recode (dualFace size) r)
    rw [← dual_boundary,dual_face_chain size r hr,er]

end
end PaperA.Cubical.Grid
