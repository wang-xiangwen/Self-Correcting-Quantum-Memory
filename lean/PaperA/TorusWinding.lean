module
public import PaperA.DecoderAgreement
public import PaperA.TorusHomotopy

@[expose] public section
namespace PaperA.Cubical.Grid
noncomputable section
open scoped Classical Fin.NatCast
variable {L : ℕ} [NeZero L]

private theorem is_last (x : Fin L) : x.val+1 = L ↔ x = -1 := by
  constructor
  · intro h
    have z : x+1 = 0 := by simpa using congrArg (fun k : ℕ => (k : Fin L)) h
    exact eq_neg_of_add_eq_zero_left z
  · intro h
    by_contra hn
    have v := Fin.val_add_one_of_lt' (by omega : x.val+1 < L)
    rw [h,neg_add_cancel,Fin.val_zero] at v
    omega

private theorem cut_pair (size : 5 ≤ L) (x : Fin L) :
    (min x (x+1),max x (x+1)) = (0,-1) ↔ x.val+1=L := by
  by_cases last : x.val+1=L
  · have eq := (is_last x).mp last
    have z : x+1=0 := by rw [eq,neg_add_cancel]
    rw [z, min_eq_right (Fin.zero_le _), max_eq_left (Fin.zero_le _)]
    exact ⟨fun _ => last,fun _ => congrArg (fun a : Fin L => ((0 : Fin L),a)) eq⟩
  · have v := Fin.val_add_one_of_lt' (by omega : x.val+1<L)
    have lt : x < x+1 := Fin.lt_def.mpr (by omega)
    simp only [min_eq_left lt.le,max_eq_right lt.le,Prod.mk.injEq,last,iff_false]
    rintro ⟨h₁,h₂⟩
    have top := (is_last (x+1)).mpr h₂
    have lo : x.val = 0 := congrArg Fin.val h₁
    omega

def circleClass (k : Axis) : Chain (Word L 4) := torusP 4 (atom (native {k} (fun _ => -1)))

private theorem p_atom {n} (a : Tile L) (w : Word L n) :
    torusP (n+1) (atom (Prod.mk a w : Word L (n+1))) = circleP a (torusP n (atom w)) := by
  rw [← cons_atom (n:=n),p_cons]

private theorem p_native (k : Axis) (x : Vertex L) :
    torusP 4 (atom (native {k} x)) = if (x k).val+1=L then circleClass k else 0 := by
  have last := (is_last (-1 : Fin L)).mpr rfl
  by_cases h : (x k).val+1=L <;> fin_cases k <;>
    simp_all [circleClass,native,four,p_atom (n:=3),p_atom (n:=2),p_atom (n:=1),p_atom (n:=0),
      circleP,show torusP (L:=L) 0 = LinearMap.id from rfl]

theorem projection_of_edge (size : 5 ≤ L) (e : Edge (Fin L)) (he : legalEdge e) :
    torusP 4 (atom (edgeKey e)) = cutValue e.axis e • circleClass e.axis := by
  obtain ⟨k,s⟩ := e
  have hl : legal (· ∈ ({k} : Finset Axis)) s := by simpa [legalEdge,legal] using he
  obtain ⟨x,hx,_⟩ := (legal_iff_unique_anchor size _ _).mp hl
  subst s
  change torusP 4 (atom (word {k} _)) = _
  rw [word_realize size,p_native]
  by_cases last : (x k).val+1=L <;> simp [cutValue,cellShape,cut_pair size,last]

theorem torus_projection (size : 5 ≤ L) (b : EC L) (valid : ∀ e ∈ b.support, legalEdge e) :
    torusP 4 (recode edgeKey b) = ∑ k, winding k b • circleClass k := by
  let F := (torusP (L:=L) 4).comp (recode edgeKey)
  let K := ∑ k : Axis, (winding (L:=L) k).smulRight (circleClass (L:=L) k)
  suffices eqn : F b = K b by simpa [F,K,LinearMap.sum_apply,LinearMap.smulRight_apply] using eqn
  apply on_support F K b
  intro e he
  have sum : ∑ k : Axis, cutValue k e • circleClass (L:=L) k = cutValue e.axis e • circleClass (L:=L) e.axis := by
    apply Finset.sum_eq_single e.axis
    · intro k _ hk; simp [cutValue,Ne.symm hk]
    · simp
  simpa [F,K,winding,LinearMap.sum_apply,atom,recode,Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single] using (projection_of_edge size e (valid e he)).trans sum.symm

theorem physical_iff_even_zero_winding (size : 5 ≤ L) (b : EC L)
    (valid : ∀ e ∈ b.support, legalEdge e) :
    (∃ c, fills b c) ↔ boundary₁ b = 0 ∧ ∀ k, winding k b = 0 := by
  constructor
  · rintro ⟨c,_,rfl⟩
    exact ⟨boundary_boundary c,fun k => winding_boundary k c⟩
  · rintro ⟨closed,zero⟩
    let u := recode edgeKey b
    have hu : u ∈ grade 1 := by
      intro w hw
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
      obtain ⟨dirsEq,_⟩ := word_shape size {e.axis} e.shape (by simpa [legal,legalEdge] using valid e he)
      change degree (edgeKey e) = 1
      simp [degree_dirs,edgeKey,dirsEq]
    have dz : d 4 u = 0 := by rw [show d 4 u = _ from d_edges b valid,closed,map_zero]
    have pz : torusP 4 u = 0 := by simp [u,torus_projection size b valid,zero]
    apply fills_of_word_boundary size b valid (torusH 4 u) (fun _ hw => (torusH_grade hu) hw)
    simpa only [dz,map_zero,pz,add_zero] using torus_homotopy 4 u

end
end PaperA.Cubical.Grid
