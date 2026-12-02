import OMAStatements.S_mo_155179

open Set

namespace OMA.S_mo_155179

lemma regular_additive_characterization {A R : Type*} [AddCommGroup A] [Ring R]
    (e : R ≃+ A) : ∃ S : Subring (AddMonoid.End A),
    (∀ a : A, ∃ f : S, (f : AddMonoid.End A) (e 1) = a) ∧
    (∀ f : S, (f : AddMonoid.End A) (e 1) = 0 → (f : AddMonoid.End A) = 0) := by
  let L (r : R) : AddMonoid.End A :=
    e.toAddMonoidHom.comp ((AddMonoidHom.mulLeft r).comp e.symm.toAddMonoidHom)
  have hL (r : R) (a : A) : L r a = e (r * e.symm a) := rfl
  let F : R →+* AddMonoid.End A :=
    { toFun := L
      map_one' := by
        ext a
        change L 1 a = a
        rw [hL, one_mul, e.apply_symm_apply]
      map_mul' := by
        intro r s
        ext a
        change L (r * s) a = L r (L s a)
        simp only [hL, e.symm_apply_apply, mul_assoc]
      map_zero' := by
        ext a
        change L 0 a = 0
        rw [hL, zero_mul, map_zero]
      map_add' := by
        intro r s
        ext a
        change L (r + s) a = L r a + L s a
        simp only [hL, add_mul, map_add] }
  have eval (r : R) : F r (e 1) = e r := by
    change L r (e 1) = e r
    rw [hL, e.symm_apply_apply, mul_one]
  refine ⟨F.range, ?_, ?_⟩
  · intro a
    exact ⟨⟨F (e.symm a), ⟨e.symm a, rfl⟩⟩, (eval _).trans (e.apply_symm_apply a)⟩
  · rintro ⟨f, r, hr⟩ hf
    have h : F r (e 1) = 0 := hr ▸ hf
    have hr0 : r = 0 := e.injective ((eval r).symm.trans (h.trans e.map_zero.symm))
    change f = 0
    rw [← hr, hr0, map_zero]

lemma additive_equiv_of_evaluation {A : Type*} [AddCommGroup A] (x : A)
    (S : Subring (AddMonoid.End A))
    (hs : ∀ a : A, ∃ f : S, (f : AddMonoid.End A) x = a)
    (hi : ∀ f : S, (f : AddMonoid.End A) x = 0 → (f : AddMonoid.End A) = 0) :
    ∃ e : S ≃+ A, e 1 = x := by
  let E : S →+ A :=
    { toFun := fun f => (f : AddMonoid.End A) x
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hE : Function.Injective E := by
    intro f g h
    have hz : E (f - g) = 0 := by rw [map_sub, h, sub_self]
    have hfg : f - g = 0 := Subtype.ext (hi (f - g) hz)
    exact sub_eq_zero.mp hfg
  exact ⟨AddEquiv.ofBijective E ⟨hE, hs⟩, rfl⟩

end OMA.S_mo_155179

theorem OMA.solution : type_of% @OMA.S_mo_155179.main := by
  classical
  intro A _ _
  ext x
  simp only [Set.mem_iUnion, Set.mem_iInter, Set.mem_diff, Set.mem_setOf_eq]
  constructor
  · rintro ⟨R, r, e, he⟩
    letI : Ring R := r
    obtain ⟨S, hs, hi⟩ := OMA.S_mo_155179.regular_additive_characterization e
    rw [← he]
    exact ⟨S, hs, fun ⟨f, hn, hz⟩ => hn (hi f hz)⟩
  · rintro ⟨S, hs, hi⟩
    have hz (f : S) (hf : (f : AddMonoid.End A) x = 0) : (f : AddMonoid.End A) = 0 := by
      by_contra hn
      exact hi ⟨f, hn, hf⟩
    obtain ⟨e, he⟩ := OMA.S_mo_155179.additive_equiv_of_evaluation x S hs hz
    exact ⟨S, inferInstance, e, he⟩
