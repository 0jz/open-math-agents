import OMAStatements.S_mo_124261
import Mathlib
open OMA.S_mo_124261
private lemma compat {n r} (R : Fin r → Word n) (f : Fin n → Word n) (φ : PresentedGroup (rels R) ≃* PresentedGroup (rels R)) (h : ∀ i, φ (PresentedGroup.of i) = PresentedGroup.mk (rels R) (FreeGroup.mk (f i))) (x : FreeGroup (Fin n)) : PresentedGroup.mk (rels R) (FreeGroup.lift (fun j => FreeGroup.mk (f j)) x) = φ (PresentedGroup.mk (rels R) x) := by
  have he : (PresentedGroup.mk (rels R)).comp (FreeGroup.lift (fun j => FreeGroup.mk (f j))) = φ.toMonoidHom.comp (PresentedGroup.mk (rels R)) := by
    apply FreeGroup.ext_hom
    intro i
    dsimp
    simpa [PresentedGroup.of] using (h i).symm
  exact DFunLike.congr_fun he x
private lemma kill {n r} (R : Fin r → Word n) (c : List (Factor n r)) : PresentedGroup.mk (rels R) (c.map (factor R)).prod = 1 := by
  induction c with
  | nil => simp
  | cons p c ih =>
    have h := PresentedGroup.one_of_mem (rels := rels R) (Set.mem_range_self p.2.1)
    cases hb : p.2.2 <;> simp only [List.map_cons,List.prod_cons,map_mul, factor, hb, Bool.false_eq_true, if_false, if_true,map_inv,h,inv_one,mul_one,mul_inv_cancel,ih]
theorem OMA.solution : type_of% @OMA.S_mo_124261.main := by
  intro n r R f φ h i
  constructor
  · obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (φ.symm (PresentedGroup.of i))
    let w := x.toWord
    have hw : PresentedGroup.mk (rels R) (FreeGroup.mk w) = φ.symm (PresentedGroup.of i) := by rw [FreeGroup.mk_toWord]; exact hx
    let y := FreeGroup.lift (fun j => FreeGroup.mk (f j)) (FreeGroup.mk w) * (FreeGroup.of i)⁻¹
    have hy : y ∈ Subgroup.normalClosure (rels R) := by
      apply (QuotientGroup.eq_one_iff y).mp
      change PresentedGroup.mk (rels R) (_ * _) = 1
      rw [map_mul, map_inv, compat R f φ h]
      change φ _ * (PresentedGroup.of i)⁻¹ = 1
      rw [hw, φ.apply_symm_apply, mul_inv_cancel]
    obtain ⟨c,hc⟩ : ∃ c : List (Factor n r), y = (c.map (factor R)).prod := by
      have rep (a) (ha : a ∈ Group.conjugatesOfSet (rels R)) : ∃ (j : Fin r) (u : FreeGroup (Fin n)), a = u * FreeGroup.mk (R j) * u⁻¹ := by
        simp only [Group.conjugatesOfSet, Set.mem_iUnion] at ha
        obtain ⟨_, ⟨j,rfl⟩, v,hv⟩ := ha
        exact ⟨j,v,(eq_mul_inv_of_mul_eq (show (↑v : FreeGroup (Fin n)) * _ = a * ↑v from hv).symm)⟩
      clear_value y
      change y ∈ Subgroup.closure _ at hy
      induction hy using Subgroup.closure_induction_left with
      | one => exact ⟨[], rfl⟩
      | mul_left a ha b hb ih =>
        obtain ⟨j,u,rfl⟩ := rep a ha
        obtain ⟨l,rfl⟩ := ih
        exact ⟨(u.toWord,j,true)::l, by simp only [List.map_cons,List.prod_cons,factor,if_true,FreeGroup.mk_toWord]⟩
      | inv_mul_cancel a ha b hb ih =>
        obtain ⟨j,u,rfl⟩ := rep a ha
        obtain ⟨l,rfl⟩ := ih
        exact ⟨(u.toWord,j,false)::l, by simp only [List.map_cons,List.prod_cons,factor,Bool.false_eq_true,if_false,FreeGroup.mk_toWord,mul_inv_rev,inv_inv,mul_assoc]⟩
    use Encodable.encode (w,c)
    dsimp only [y] at hc
    simp only [candidate, Encodable.encodek, if_pos hc, Option.isSome_some]
  · intro k w hw
    unfold candidate at hw
    split at hw
    · contradiction
    ·
      split at hw
      · rename_i he
        simp only [Option.some.injEq] at hw
        subst w
        have hh := congrArg (PresentedGroup.mk (rels R)) he
        rw [map_mul,map_inv,compat R f φ h,kill] at hh
        apply φ.injective
        simpa [PresentedGroup.of] using eq_of_mul_inv_eq_one hh
      · contradiction
