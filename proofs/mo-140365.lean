import OMAStatements.S_mo_140365

namespace OMA.FusionProof
open OMA.S_mo_140365
open TensorProduct Coalgebra
open scoped TensorProduct

lemma sqZero {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (F : V →ₗ[K] V) : HasSquareZeroLift K V F ↔ Function.Bijective F := by
  letI : Module (MulOpposite K) V :=
    Module.compHom V (RingEquiv.toOpposite K).symm.toRingHom
  letI : IsCentralScalar K V := ⟨fun _ _ => rfl⟩
  unfold HasSquareZeroLift
  constructor
  · rintro ⟨e, _, hr⟩
    have he : e.toAlgHom = TrivSqZeroExt.map F := by
      apply TrivSqZeroExt.algHom_ext
      intro x
      rw [hr, TrivSqZeroExt.map_inr]
    constructor
    · intro x y h
      have h' : e.toAlgHom (TrivSqZeroExt.inr x) = e.toAlgHom (TrivSqZeroExt.inr y) := by
        rw [hr, hr, h]
      exact congrArg TrivSqZeroExt.snd (e.injective h')
    · intro y
      obtain ⟨z, hz⟩ := e.surjective (TrivSqZeroExt.inr (R := K) y)
      refine ⟨z.snd, ?_⟩
      change e.toAlgHom z = _ at hz
      rw [he] at hz
      simpa using congrArg TrivSqZeroExt.snd hz
  · intro h
    have hm : Function.Bijective (TrivSqZeroExt.map F) := by
      constructor
      · intro x y hxy
        apply TrivSqZeroExt.ext
        · simpa using congrArg TrivSqZeroExt.fst hxy
        · apply h.1
          simpa using congrArg TrivSqZeroExt.snd hxy
      · intro y
        obtain ⟨x, hx⟩ := h.2 y.snd
        let z : TrivSqZeroExt K V := ⟨y.fst, x⟩
        refine ⟨z, TrivSqZeroExt.ext (TrivSqZeroExt.fst_map F z) ?_⟩
        exact (TrivSqZeroExt.snd_map F z).trans hx
    exact ⟨AlgEquiv.ofBijective (TrivSqZeroExt.map F) hm, TrivSqZeroExt.map_inl F,
      TrivSqZeroExt.map_inr F⟩

variable {K A : Type*} [Field K] [Ring A] [Bialgebra K A]

noncomputable abbrev delta : A →ₗ[K] A ⊗[K] A := comul
noncomputable def eps : A ⊗[K] A →ₗ[K] A :=
  (TensorProduct.lid K A).toLinearMap ∘ₗ (counit (R := K)).rTensor A
noncomputable abbrev ins (b : A) : A →ₗ[K] A ⊗[K] A := (TensorProduct.mk K A A).flip b
noncomputable abbrev rmul (b : A) : A →ₗ[K] A := (LinearMap.mul K A).flip b
noncomputable def act (b : A) : A ⊗[K] A →ₗ[K] A ⊗[K] A := TensorProduct.map LinearMap.id (rmul b)
noncomputable def coact : A ⊗[K] A →ₗ[K] A ⊗[K] (A ⊗[K] A) :=
  (TensorProduct.assoc K A A A).toLinearMap ∘ₗ (delta (K := K) (A := A)).rTensor A

noncomputable def liftS (S : A →ₗ[K] A) : A ⊗[K] A →ₗ[K] A ⊗[K] A :=
  TensorProduct.lift ((LinearMap.mul K (A ⊗[K] A)).compl₁₂
    (TensorProduct.map LinearMap.id S ∘ₗ delta) (TensorProduct.mk K A A 1))

lemma act_tmul (a b c : A) : act c (a ⊗ₜ[K] b) = a ⊗ₜ[K] (b * c) := rfl

lemma act_mul (b : A) (z : A ⊗[K] A) : z * ((1 : A) ⊗ₜ[K] b) = act b z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a c => simp [Algebra.TensorProduct.tmul_mul_tmul, act_tmul]
  | add x y hx hy => simp [add_mul, hx, hy]

lemma liftS_tmul (S : A →ₗ[K] A) (a b : A) :
    liftS S (a ⊗ₜ[K] b) = TensorProduct.map LinearMap.id (rmul b ∘ₗ S) (delta a) := by
  change TensorProduct.map LinearMap.id S (delta a) * ((1 : A) ⊗ₜ[K] b) = _
  rw [act_mul, act, TensorProduct.map_map, LinearMap.id_comp]

lemma liftS_unit (S : A →ₗ[K] A) (a : A) :
    liftS S (a ⊗ₜ[K] (1 : A)) = TensorProduct.map LinearMap.id S (delta a) := by
  have h : rmul (1 : A) ∘ₗ S = S := LinearMap.ext fun x => mul_one (S x)
  rw [liftS_tmul, h]

lemma fusion_eq : fusion K A = liftS (LinearMap.id : A →ₗ[K] A) := by
  apply TensorProduct.ext'
  intro a b
  change delta (K := K) a * ((1 : A) ⊗ₜ[K] b) =
    TensorProduct.map LinearMap.id LinearMap.id (delta a) * ((1 : A) ⊗ₜ[K] b)
  simp

lemma coact_tmul (a b : A) : coact (a ⊗ₜ[K] b) =
    TensorProduct.map LinearMap.id (ins b) (delta a) := by
  change TensorProduct.assoc K A A A (delta (K := K) a ⊗ₜ[K] b) = _
  generalize delta (K := K) a = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => rfl
  | add x y hx hy => simp [add_tmul, hx, hy]

lemma coact_map (g : A →ₗ[K] A) (z : A ⊗[K] A) :
    coact (TensorProduct.map LinearMap.id g z) =
    TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id g) (coact z) := by
  have h : coact ∘ₗ TensorProduct.map LinearMap.id g =
      TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id g) ∘ₗ coact := by
    apply TensorProduct.ext'
    intro a b
    change coact (a ⊗ₜ[K] g b) = TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id g) (coact (a ⊗ₜ[K] b))
    have hm : (TensorProduct.map LinearMap.id g) ∘ₗ ins b = ins (g b) :=
      LinearMap.ext fun _ => rfl
    rw [coact_tmul, coact_tmul, TensorProduct.map_map, LinearMap.id_comp, hm]
  exact LinearMap.congr_fun h z

lemma liftS_coact (S : A →ₗ[K] A) (z : A ⊗[K] A) :
    coact (liftS S z) = TensorProduct.map LinearMap.id (liftS S) (coact z) := by
  have h : coact ∘ₗ liftS S = TensorProduct.map LinearMap.id (liftS S) ∘ₗ coact := by
    apply TensorProduct.ext'
    intro a b
    change coact (liftS S (a ⊗ₜ[K] b)) = TensorProduct.map LinearMap.id (liftS S) (coact (a ⊗ₜ[K] b))
    have hd : coact (delta (K := K) a) = TensorProduct.map LinearMap.id delta (delta a) :=
      Coalgebra.coassoc_apply a
    have hm : liftS S ∘ₗ ins b = TensorProduct.map LinearMap.id (rmul b ∘ₗ S) ∘ₗ delta :=
      LinearMap.ext fun x => liftS_tmul S x b
    rw [liftS_tmul, coact_map, hd, coact_tmul]
    simp only [TensorProduct.map_map, LinearMap.id_comp, hm]
  exact LinearMap.congr_fun h z

lemma act_liftS (S : A →ₗ[K] A) (b : A) (z : A ⊗[K] A) :
    liftS S (act b z) = act b (liftS S z) := by
  have h : liftS S ∘ₗ act b = act b ∘ₗ liftS S := by
    apply TensorProduct.ext'
    intro a c
    change liftS S (act b (a ⊗ₜ[K] c)) = act b (liftS S (a ⊗ₜ[K] c))
    have hm : rmul (c * b) ∘ₗ S = rmul b ∘ₗ (rmul c ∘ₗ S) :=
      LinearMap.ext fun x => (mul_assoc (S x) c b).symm
    rw [act_tmul, liftS_tmul, liftS_tmul, act, TensorProduct.map_map, LinearMap.id_comp, hm]
  exact LinearMap.congr_fun h z

lemma eps_tmul (a b : A) : eps (a ⊗ₜ[K] b) = (counit (R := K) a) • b := rfl

lemma eps_map_delta (g : A →ₗ[K] A) (a : A) :
    eps (TensorProduct.map LinearMap.id g (delta a)) = g a := by
  have h : eps ∘ₗ TensorProduct.map LinearMap.id g = g ∘ₗ eps := by
    apply TensorProduct.ext'
    intro x y
    change eps (x ⊗ₜ[K] g y) = g (eps (x ⊗ₜ[K] y))
    rw [eps_tmul, eps_tmul, map_smul]
  have he : eps (delta (K := K) a) = a := by
    change TensorProduct.lid K A ((counit (R := K)).rTensor A (delta a)) = a
    rw [Coalgebra.rTensor_counit_comul]
    simp
  exact (LinearMap.congr_fun h (delta a)).trans (congrArg g he)

lemma delta_eval (a b : A) :
    TensorProduct.map LinearMap.id
      (((TensorProduct.lid K A).toLinearMap ∘ₗ (TensorProduct.mk K K A).flip b) ∘ₗ counit)
      (delta a) = a ⊗ₜ[K] b := by
  let L := (TensorProduct.lid K A).toLinearMap ∘ₗ (TensorProduct.mk K K A).flip b
  have h : TensorProduct.map (LinearMap.id : A →ₗ[K] A) (L ∘ₗ counit) =
      TensorProduct.map LinearMap.id L ∘ₗ (counit (A := A)).lTensor A := by
    rw [LinearMap.lTensor_def, ← TensorProduct.map_comp, LinearMap.id_comp]
  change TensorProduct.map LinearMap.id (L ∘ₗ counit) (delta a) = _
  rw [h]
  change TensorProduct.map LinearMap.id L ((counit (R := K)).lTensor A (delta a)) = _
  rw [Coalgebra.lTensor_counit_comul]
  change a ⊗ₜ[K] ((1 : K) • b) = _
  rw [one_smul]

lemma coact_cancel (z : A ⊗[K] A) : TensorProduct.map LinearMap.id eps (coact z) = z := by
  have h : TensorProduct.map LinearMap.id eps ∘ₗ coact = (LinearMap.id : (A ⊗[K] A) →ₗ[K] _) := by
    apply TensorProduct.ext'
    intro a b
    change TensorProduct.map LinearMap.id eps (coact (a ⊗ₜ[K] b)) = a ⊗ₜ[K] b
    have hm : eps ∘ₗ ins b = ((TensorProduct.lid K A).toLinearMap ∘ₗ (TensorProduct.mk K K A).flip b) ∘ₗ counit :=
      LinearMap.ext fun _ => rfl
    rw [coact_tmul, TensorProduct.map_map, LinearMap.id_comp, hm, delta_eval]
  exact LinearMap.congr_fun h z

lemma extract_mul (S : A →ₗ[K] A) : eps ∘ₗ liftS S = LinearMap.mul' K A ∘ₗ S.rTensor A := by
  apply TensorProduct.ext'
  intro a b
  change eps (liftS S (a ⊗ₜ[K] b)) = S a * b
  rw [liftS_tmul, eps_map_delta]
  rfl

noncomputable abbrev core (G : (A ⊗[K] A) →ₗ[K] A ⊗[K] A) : A →ₗ[K] A :=
  eps ∘ₗ G ∘ₗ ins (1 : A)

lemma recover (G : (A ⊗[K] A) →ₗ[K] A ⊗[K] A)
    (hc : ∀ z, coact (G z) = TensorProduct.map LinearMap.id G (coact z))
    (hr : ∀ b z, G (act b z) = act b (G z)) : G = liftS (core G) := by
  apply TensorProduct.ext'
  intro a b
  have hu : G (a ⊗ₜ[K] (1 : A)) = TensorProduct.map LinearMap.id (core G) (delta a) := by
    rw [← coact_cancel (G (a ⊗ₜ[K] (1 : A))), hc, coact_tmul]
    simp only [TensorProduct.map_map, LinearMap.id_comp]
  have hb : act b (a ⊗ₜ[K] (1 : A)) = a ⊗ₜ[K] b := by rw [act_tmul, one_mul]
  rw [liftS_tmul, ← hb, hr, hu, act, TensorProduct.map_map, LinearMap.id_comp]

lemma liftS_comp (S T : A →ₗ[K] A) :
    liftS S ∘ₗ liftS T = liftS (LinearMap.mul' K A ∘ₗ TensorProduct.map S T ∘ₗ delta) := by
  rw [recover (liftS S ∘ₗ liftS T) ?_ ?_]
  · congr 1
    apply LinearMap.ext
    intro a
    change eps (liftS S (liftS T (a ⊗ₜ[K] (1 : A)))) = _
    rw [liftS_unit]
    have h := LinearMap.congr_fun (extract_mul S) (TensorProduct.map LinearMap.id T (delta a))
    change eps (liftS S _) = LinearMap.mul' K A (S.rTensor A _) at h
    rw [h, LinearMap.rTensor_def, TensorProduct.map_map, LinearMap.comp_id, LinearMap.id_comp]
    rfl
  · intro z
    change coact (liftS S (liftS T z)) = _
    rw [liftS_coact, liftS_coact, TensorProduct.map_map, LinearMap.id_comp]
  · intro b z
    change liftS S (liftS T (act b z)) = act b (liftS S (liftS T z))
    rw [act_liftS, act_liftS]

lemma liftS_counit : liftS (Algebra.linearMap K A ∘ₗ (counit (A := A))) = LinearMap.id := by
  apply TensorProduct.ext'
  intro a b
  have h : rmul b ∘ₗ (Algebra.linearMap K A ∘ₗ counit (R := K) (A := A)) =
      ((TensorProduct.lid K A).toLinearMap ∘ₗ (TensorProduct.mk K K A).flip b) ∘ₗ counit (R := K) (A := A) := by
    apply LinearMap.ext
    intro x
    exact (Algebra.smul_def (counit (R := K) x) b).symm
  rw [liftS_tmul, h, delta_eval]
  rfl

lemma liftS_injective : Function.Injective (liftS (K := K) (A := A)) := by
  intro S T h
  apply LinearMap.ext
  intro a
  have he := congrArg (fun G : (A ⊗[K] A) →ₗ[K] A ⊗[K] A => eps (G (a ⊗ₜ[K] (1 : A)))) h
  simpa only [liftS_unit, eps_map_delta] using he

end OMA.FusionProof

open OMA.FusionProof
open TensorProduct Coalgebra
open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_140365.main := by
  intro K A hk ha b
  rw [sqZero, fusion_eq]
  constructor
  · rintro ⟨h, he⟩
    subst b
    letI : HopfAlgebra K A := h
    have hl : liftS (HopfAlgebra.antipode K) ∘ₗ liftS (LinearMap.id : A →ₗ[K] A) = LinearMap.id := by
      rw [liftS_comp, ← LinearMap.rTensor_def, HopfAlgebra.mul_antipode_rTensor_comul, liftS_counit]
    have hr : liftS (LinearMap.id : A →ₗ[K] A) ∘ₗ liftS (HopfAlgebra.antipode K) = LinearMap.id := by
      rw [liftS_comp, ← LinearMap.lTensor_def, HopfAlgebra.mul_antipode_lTensor_comul, liftS_counit]
    exact ⟨(show Function.LeftInverse (liftS (HopfAlgebra.antipode K)) (liftS LinearMap.id) from
      LinearMap.congr_fun hl).injective,
      (show Function.RightInverse (liftS (HopfAlgebra.antipode K)) (liftS LinearMap.id) from
      LinearMap.congr_fun hr).surjective⟩
  · intro hf
    let F := liftS (LinearMap.id : A →ₗ[K] A)
    let e := LinearEquiv.ofBijective F hf
    let G := e.symm.toLinearMap
    have hfg (z : A ⊗[K] A) : F (G z) = z := e.apply_symm_apply z
    have hgf (z : A ⊗[K] A) : G (F z) = z := e.symm_apply_apply z
    have hFG : F ∘ₗ G = LinearMap.id := LinearMap.ext hfg
    have hGF : G ∘ₗ F = LinearMap.id := LinearMap.ext hgf
    have hc (z : A ⊗[K] A) : coact (G z) = TensorProduct.map LinearMap.id G (coact z) := by
      have hi : Function.Injective (TensorProduct.map (LinearMap.id : A →ₗ[K] A) F) :=
        (TensorProduct.congr (LinearEquiv.refl K A) e).injective
      apply hi
      have hh : TensorProduct.map LinearMap.id F (coact (G z)) = coact (F (G z)) :=
        (liftS_coact LinearMap.id (G z)).symm
      rw [hh, hfg, TensorProduct.map_map, LinearMap.id_comp, hFG]
      simp
    have hr (c : A) (z : A ⊗[K] A) : G (act c z) = act c (G z) := by
      apply hf.1
      change F (G (act c z)) = F (act c (G z))
      have hh : F (act c (G z)) = act c (F (G z)) := act_liftS LinearMap.id c (G z)
      rw [hh, hfg, hfg]
    let S := core G
    have hG : G = liftS S := recover G hc hr
    have hleft : LinearMap.mul' K A ∘ₗ S.rTensor A ∘ₗ delta = Algebra.linearMap K A ∘ₗ counit := by
      apply liftS_injective
      rw [liftS_counit, LinearMap.rTensor_def, ← liftS_comp, ← hG]
      exact hGF
    have hright : LinearMap.mul' K A ∘ₗ S.lTensor A ∘ₗ delta = Algebra.linearMap K A ∘ₗ counit := by
      apply liftS_injective
      rw [liftS_counit, LinearMap.lTensor_def, ← liftS_comp, ← hG]
      exact hFG
    let h : HopfAlgebra K A :=
      { toHopfAlgebraStruct := { toBialgebra := b, antipode := S }
        mul_antipode_rTensor_comul := hleft
        mul_antipode_lTensor_comul := hright }
    exact ⟨h, rfl⟩
