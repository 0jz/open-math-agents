import OMAStatements.S_mo_147302

namespace OMA.HopfProof
open TensorProduct Coalgebra HopfAlgebra LinearMap
open scoped TensorProduct
variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A]

noncomputable def slice (l : A →ₗ[k] k) : A ⊗[k] A →ₗ[k] A :=
  (TensorProduct.rid k A).toLinearMap ∘ₗ l.lTensor A

@[simp] lemma slice_tmul (l : A →ₗ[k] k) (a b : A) :
    slice l (a ⊗ₜ[k] b) = l b • a := by simp [slice]

lemma slice_counit (a : A) : slice (counit (R := k)) (comul a) = a := by
  have hh := DFunLike.congr_fun (Coalgebra.lTensor_counit_comp_comul (R := k) (A := A)) a
  change (counit (R := k)).lTensor A (comul a) = a ⊗ₜ[k] (1 : k) at hh
  simp [slice, hh]

noncomputable def windAlg (g : A →ₐ[k] k) : A →ₐ[k] A :=
  ((Algebra.TensorProduct.rid k k A).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id k A) g)).comp (Bialgebra.comulAlgHom k A)

lemma windAlg_apply (g : A →ₐ[k] k) (a : A) :
    windAlg g a = slice g.toLinearMap (comul a) := by
  change ((Algebra.TensorProduct.rid k k A).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id k A) g)) (comul a) = _
  generalize comul (R := k) a = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y => simp

lemma counit_windAlg (g : A →ₐ[k] k) (a : A) :
    counit (R := k) (windAlg g a) = g a := by
  rw [windAlg_apply]
  let s := Coalgebra.Repr.arbitrary k a
  rw [← s.eq]
  have he := congrArg g (Coalgebra.sum_counit_smul s)
  simp only [map_sum, map_smul, smul_eq_mul] at he ⊢
  simp only [slice_tmul, map_smul, smul_eq_mul]
  simpa only [mul_comm, AlgHom.toLinearMap_apply] using he

noncomputable def fusion (f : A →ₗ[k] A) : (A ⊗[k] A) →ₗ[k] (A ⊗[k] A) :=
  TensorProduct.lift ((LinearMap.mul k (A ⊗[k] A)).compl₁₂
    (TensorProduct.map LinearMap.id f ∘ₗ comul) ((TensorProduct.mk k A A) 1))

@[simp] lemma fusion_tmul (f : A →ₗ[k] A) (a b : A) :
    fusion f (a ⊗ₜ[k] b) = TensorProduct.map LinearMap.id f (comul a) * (1 ⊗ₜ[k] b) := by
  simp [fusion]

lemma fusion_scalar (l : A →ₗ[k] k) (a b : A) :
    fusion (Algebra.linearMap k A ∘ₗ l) (a ⊗ₜ[k] b) = slice l (comul a) ⊗ₜ[k] b := by
  rw [fusion_tmul]
  generalize comul (R := k) a = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [add_mul, add_tmul, hx, hy]
  | tmul x y => simp [Algebra.TensorProduct.tmul_mul_tmul, ← Algebra.smul_def, TensorProduct.smul_tmul']

lemma fusion_counit (z : A ⊗[k] A) :
    fusion (Algebra.linearMap k A ∘ₗ counit) z = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | tmul a b => rw [fusion_scalar, slice_counit]

lemma fusion_right (f : A →ₗ[k] A) (z : A ⊗[k] A) (b : A) :
    fusion f (z * (1 ⊗ₜ[k] b)) = fusion f z * (1 ⊗ₜ[k] b) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [add_mul, hx, hy]
  | tmul a c => rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, fusion_tmul, fusion_tmul, mul_assoc,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul]

lemma fusion_comp (f q : A →ₗ[k] A) (z : A ⊗[k] A) :
    fusion f (fusion q z) = fusion (LinearMap.mul' k A ∘ₗ TensorProduct.map f q ∘ₗ comul) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | tmul a b =>
    rw [fusion_tmul q, fusion_right, fusion_tmul]
    congr 1
    let F : A ⊗[k] (A ⊗[k] A) →ₗ[k] A ⊗[k] A :=
      TensorProduct.map LinearMap.id (LinearMap.mul' k A ∘ₗ TensorProduct.map f q)
    have hh := congrArg F (DFunLike.congr_fun (Coalgebra.coassoc (R := k) (A := A)) a)
    change F (TensorProduct.assoc k A A A ((comul (R := k)).rTensor A (comul a))) =
      F ((comul (R := k)).lTensor A (comul a)) at hh
    let r := Coalgebra.Repr.arbitrary k a
    rw [← r.eq] at hh ⊢
    simp only [map_sum, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.map_tmul, id_apply,
      comp_apply] at hh ⊢
    change ∑ i ∈ r.index, fusion f (r.left i ⊗ₜ[k] q (r.right i)) =
      ∑ i ∈ r.index, F (r.left i ⊗ₜ[k] comul (r.right i))
    rw [← hh]
    apply Finset.sum_congr rfl
    intro i hi
    let s := Coalgebra.Repr.arbitrary k (r.left i)
    rw [fusion_tmul, ← s.eq]
    simp [F, map_sum, Finset.sum_mul, TensorProduct.sum_tmul, Algebra.TensorProduct.tmul_mul_tmul]

lemma fusion_mul_left (a : A) (z : A ⊗[k] A) :
    fusion (LinearMap.id : A →ₗ[k] A) ((a ⊗ₜ[k] (1 : A)) * z) =
      comul a * fusion LinearMap.id z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [mul_add, hx, hy]
  | tmul b c => simp [Algebra.TensorProduct.tmul_mul_tmul, Bialgebra.comul_mul, mul_assoc]

lemma fusion_left_inv (z : A ⊗[k] A) :
    fusion (antipode k) (fusion LinearMap.id z) = z := by
  rw [fusion_comp]
  have he : LinearMap.mul' k A ∘ₗ TensorProduct.map (antipode k) LinearMap.id ∘ₗ comul =
      Algebra.linearMap k A ∘ₗ counit := by
    simpa only [LinearMap.rTensor, ← LinearMap.comp_assoc] using
      (HopfAlgebra.mul_antipode_rTensor_comul (R := k) (A := A))
  rw [he, fusion_counit]

lemma fusion_right_inv (z : A ⊗[k] A) :
    fusion (LinearMap.id : A →ₗ[k] A) (fusion (antipode k) z) = z := by
  rw [fusion_comp]
  have he : LinearMap.mul' k A ∘ₗ TensorProduct.map LinearMap.id (antipode k) ∘ₗ comul =
      Algebra.linearMap k A ∘ₗ counit := by
    simpa only [LinearMap.lTensor, ← LinearMap.comp_assoc] using
      (HopfAlgebra.mul_antipode_lTensor_comul (R := k) (A := A))
  rw [he, fusion_counit]

lemma conv_g (g : A →ₐ[k] k) :
    LinearMap.mul' k A ∘ₗ TensorProduct.map
      (Algebra.linearMap k A ∘ₗ g.toLinearMap)
      (Algebra.linearMap k A ∘ₗ (g.toLinearMap ∘ₗ antipode k)) ∘ₗ comul =
      Algebra.linearMap k A ∘ₗ counit := by
  ext a
  let s := Coalgebra.Repr.arbitrary k a
  have he := congrArg ((Algebra.ofId k A).comp g) (HopfAlgebra.sum_mul_antipode_eq_algebraMap_counit s)
  simp only [comp_apply, ← s.eq, map_sum, map_tmul, LinearMap.mul'_apply]
  simpa using he

lemma wind_surj (g : A →ₐ[k] k) : Function.Surjective (windAlg g) := by
  intro a
  let l := g.toLinearMap ∘ₗ antipode k
  refine ⟨slice l (comul a), ?_⟩
  have hh := fusion_comp (Algebra.linearMap k A ∘ₗ g.toLinearMap)
    (Algebra.linearMap k A ∘ₗ l) (a ⊗ₜ[k] (1 : A))
  dsimp only [l] at hh
  rw [conv_g, fusion_counit, fusion_scalar, fusion_scalar, ← windAlg_apply] at hh
  simpa using congrArg (slice (counit (R := k))) hh

lemma comul_mul_integral (t : A) (ht : ∀ a : A, a * t = counit (R := k) a • t) (a : A) :
    comul a * (t ⊗ₜ[k] (1 : A)) = t ⊗ₜ[k] a := by
  let r := Coalgebra.Repr.arbitrary k a
  rw [← r.eq, Finset.sum_mul]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, ht, TensorProduct.smul_tmul, ← TensorProduct.tmul_sum]
  rw [Coalgebra.sum_counit_smul r]

lemma sep_of_integral (t : A) (hε : counit (R := k) t = 1)
    (ht : ∀ a : A, a * t = counit (R := k) a • t) :
    ∃ e : A ⊗[k] A, LinearMap.mul' k A e = 1 ∧
      ∀ a : A, (a ⊗ₜ[k] (1 : A)) * e = e * (1 ⊗ₜ[k] a) := by
  let e := fusion (antipode k) (t ⊗ₜ[k] (1 : A))
  refine ⟨e, ?_, ?_⟩
  · change LinearMap.mul' k A (fusion (antipode k) (t ⊗ₜ[k] (1 : A))) = 1
    rw [fusion_tmul, ← Algebra.TensorProduct.one_def, mul_one, ← LinearMap.lTensor,
      mul_antipode_lTensor_comul_apply, hε, map_one]
  · intro a
    have hInv : Function.LeftInverse (fusion (antipode k)) (fusion (LinearMap.id : A →ₗ[k] A)) :=
      fusion_left_inv
    have he : fusion (LinearMap.id : A →ₗ[k] A) e = t ⊗ₜ[k] (1 : A) := fusion_right_inv _
    apply hInv.injective
    rw [fusion_mul_left, fusion_right, he, comul_mul_integral t ht,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

lemma normalize (g : A →ₐ[k] k) (x : A) (hx : x ∈ OMA.S_mo_147302.L g) (hne : g x ≠ 0) :
    ∃ t : A, counit (R := k) t = 1 ∧ ∀ a : A, a * t = counit (R := k) a • t := by
  refine ⟨(g x)⁻¹ • windAlg g x, ?_, ?_⟩
  · simp [counit_windAlg, hne]
  · intro a
    obtain ⟨b, rfl⟩ := wind_surj g a
    change ∀ h : A, h * x = g h • x at hx
    rw [mul_smul_comm, ← map_mul, hx, map_smul, counit_windAlg, smul_comm]

noncomputable def avg (p : A →ₗ[k] A) : (A ⊗[k] A) →ₗ[k] (A →ₗ[k] A) :=
  TensorProduct.lift ((LinearMap.mul k (Module.End k A)).compl₁₂ (LinearMap.mul k A)
    (LinearMap.mulLeft k p ∘ₗ LinearMap.mul k A))

@[simp] lemma avg_tmul (p : A →ₗ[k] A) (a b y : A) :
    avg p (a ⊗ₜ[k] b) y = a * p (b * y) := by
  simp [avg, Module.End.mul_apply]

lemma avg_left (p : A →ₗ[k] A) (a y : A) (z : A ⊗[k] A) :
    avg p ((a ⊗ₜ[k] (1 : A)) * z) y = a * avg p z y := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add v w hv hw => simp [mul_add, hv, hw]
  | tmul b c => simp [Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]

lemma avg_right (p : A →ₗ[k] A) (a y : A) (z : A ⊗[k] A) :
    avg p (z * (1 ⊗ₜ[k] a)) y = avg p z (a * y) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add v w hv hw => simp [add_mul, hv, hw]
  | tmul b c => simp [Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]

lemma avg_mem (I : Submodule A A) (p : A →ₗ[k] A) (hp : ∀ y, p y ∈ I)
    (y : A) (z : A ⊗[k] A) : avg p z y ∈ I := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add v w hv hw => simp only [map_add, LinearMap.add_apply]; exact I.add_mem hv hw
  | tmul b c =>
    rw [avg_tmul]
    exact I.smul_mem b (hp (c * y))

lemma avg_fix (I : Submodule A A) (p : A →ₗ[k] A) (hp : ∀ y ∈ I, p y = y)
    (y : A) (hy : y ∈ I) (z : A ⊗[k] A) : avg p z y = LinearMap.mul' k A z * y := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add v w hv hw => simp [add_mul, hv, hw]
  | tmul b c => rw [avg_tmul, LinearMap.mul'_apply, hp (c * y) (I.smul_mem c hy), mul_assoc]

lemma semisimple_of_sep (e : A ⊗[k] A) (he : LinearMap.mul' k A e = 1)
    (hc : ∀ a : A, (a ⊗ₜ[k] (1 : A)) * e = e * (1 ⊗ₜ[k] a)) : IsSemisimpleRing A := by
  change IsSemisimpleModule A A
  rw [isSemisimpleModule_iff]
  constructor
  intro I
  let J : Submodule k A := I.restrictScalars k
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl J
  let p : A →ₗ[k] A := J.subtype.comp (J.projectionOnto K hK)
  have hp : ∀ y, p y ∈ I := fun y => (J.projectionOnto K hK y).property
  have hp' : ∀ y ∈ I, p y = y := by
    intro y hy
    change y ∈ J at hy
    change (↑(J.projectionOnto K hK (⟨y, hy⟩ : J)) : A) = y
    simp [hy]
  let r : A →ₗ[A] I :=
    { toFun := fun y => ⟨avg p e y, avg_mem I p hp y e⟩
      map_add' := fun x y => Subtype.ext (map_add (avg p e) x y)
      map_smul' := by
        intro a y
        apply Subtype.ext
        change avg p e (a * y) = a * avg p e y
        rw [← avg_right, ← hc, avg_left] }
  refine ⟨r.ker, LinearMap.isCompl_of_proj ?_⟩
  intro y
  apply Subtype.ext
  change avg p e y = (y : A)
  rw [avg_fix I p hp' y y.property, he, one_mul]

end OMA.HopfProof

theorem OMA.solution : type_of% @OMA.S_mo_147302.main := by
  intro k A _ _ _ hn
  rintro ⟨g, x, hx, hne⟩
  obtain ⟨t, hε, ht⟩ := OMA.HopfProof.normalize g x hx hne
  obtain ⟨e, he, hc⟩ := OMA.HopfProof.sep_of_integral t hε ht
  exact hn (OMA.HopfProof.semisimple_of_sep e he hc)
