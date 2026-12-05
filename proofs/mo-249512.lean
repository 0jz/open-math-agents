import OMAStatements.S_mo_249512

open OMA.S_mo_249512
open scoped TensorProduct

namespace OMA

theorem planeTrdeg (k : Type*) [Field k] : Algebra.trdeg k (PlaneFunctionField k) = 2 := by
  let P := MvPolynomial (Fin 2) k
  have : Algebra.IsAlgebraic P (PlaneFunctionField k) :=
    IsLocalization.isAlgebraic (PlaneFunctionField k) (nonZeroDivisors P)
  have h := trdeg_add_eq k P (A := PlaneFunctionField k)
  rw [trdeg_eq_zero (R := P) (A := PlaneFunctionField k), add_zero] at h
  simpa [P] using h.symm

theorem planeDomain (k L : Type*) [Field k] [Field L] [Algebra k L] :
    IsDomain (L ⊗[k] PlaneFunctionField k) := by
  let P := MvPolynomial (Fin 2) k
  let S := L ⊗[k] P
  let T := L ⊗[k] PlaneFunctionField k
  let e : S ≃ₐ[L] MvPolynomial (Fin 2) L := MvPolynomial.algebraTensorAlgEquiv k L
  have : IsDomain S := e.injective.isDomain e
  let g : P →+* S := (Algebra.TensorProduct.includeRight (R := k) (A := L) (B := P)).toRingHom
  have hi : Function.Injective g := by
    intro a b hab
    have hh := congrArg e hab
    change MvPolynomial.algebraTensorAlgEquiv k L (1 ⊗ₜ[k] a) =
      MvPolynomial.algebraTensorAlgEquiv k L (1 ⊗ₜ[k] b) at hh
    simp only [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul] at hh
    exact MvPolynomial.map_injective _ (algebraMap k L).injective hh
  let M := (nonZeroDivisors P).map g
  have hm : M ≤ nonZeroDivisors S := by
    rintro _ ⟨x, hx, rfl⟩
    change x ∈ nonZeroDivisors P at hx
    rw [mem_nonZeroDivisors_iff_ne_zero] at hx ⊢
    exact fun h => hx (hi (h.trans g.map_zero.symm))
  let f : S →ₐ[L] T := Algebra.TensorProduct.map (AlgHom.id L L) (IsScalarTower.toAlgHom k P (PlaneFunctionField k))
  let _ : Algebra S T := f.toAlgebra
  have : IsScalarTower L S T := IsScalarTower.of_algebraMap_eq fun a => (f.commutes a).symm
  have : IsLocalization M T := by
    apply IsLocalization.tensorProduct_tensorProduct_right k L (nonZeroDivisors P) (PlaneFunctionField k)
    apply RingHom.ext
    intro x
    change f (1 ⊗ₜ[k] x) = 1 ⊗ₜ[k] ((algebraMap P (PlaneFunctionField k)) x)
    dsimp only [f]
    rw [Algebra.TensorProduct.map_tmul]
    rfl
  exact IsLocalization.isDomain_of_le_nonZeroDivisors T hm

theorem planeNotSquare (k : Type*) [Field k] : ¬ Function.Surjective (fun x : PlaneFunctionField k => x ^ 2) := by
  intro h
  let P := MvPolynomial (Fin 2) k
  let K := PlaneFunctionField k
  let X : P := MvPolynomial.X 0
  let f := algebraMap P K
  have hX : X ≠ 0 := MvPolynomial.X_ne_zero _
  obtain ⟨x, hx⟩ := h (f X)
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective P x
  have hb0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hb' : f b ≠ 0 := fun h => hb0 ((IsFractionRing.injective P K) (h.trans f.map_zero.symm))
  have hp : a ^ 2 = b ^ 2 * X := by
    apply IsFractionRing.injective P K
    simp only [map_pow, map_mul]
    change (f a / f b) ^ 2 = f X at hx
    rw [div_pow] at hx
    simpa only [mul_comm] using (div_eq_iff (pow_ne_zero 2 hb')).mp hx
  have ha : a ≠ 0 := by
    intro hz
    exact (mul_ne_zero (pow_ne_zero 2 hb0) hX) (by simpa [hz] using hp.symm)
  have hd := congrArg (MvPolynomial.degreeOf (R := k) (0 : Fin 2)) hp
  change MvPolynomial.degreeOf 0 (a ^ 2) = MvPolynomial.degreeOf 0 (b ^ 2 * MvPolynomial.X 0) at hd
  rw [MvPolynomial.degreeOf_pow_eq _ _ _ ha,
    (MvPolynomial.degreeOf_mul_X_eq_degreeOf_add_one_iff _ _).mpr (pow_ne_zero 2 hb0),
    MvPolynomial.degreeOf_pow_eq _ _ _ hb0] at hd
  omega

lemma degreeOneIff {F E : Type*} [Field F] [Field E] (f : F →+* E) :
    extensionDegree f = 1 ↔ Function.Bijective f := by
  let _ := f.toAlgebra
  exact Algebra.finrank_eq_one_iff_bijective_algebraMap

lemma pureOfCharTwo {F E : Type*} [Field F] [Field E] [CharP F 2] (f : F →+* E)
    (h : ∀ x : E, ∃ n : ℕ, ∃ y : F, f y = x ^ (2 ^ n)) : f.IsPurelyInseparable := by
  let _ := f.toAlgebra
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (isPurelyInseparable_iff_pow_mem F 2).mpr h

abbrev cb := ULift (ZMod 2)
abbrev ck := ULift (PlaneFunctionField (ZMod 2))

noncomputable def planeRingIso : PlaneFunctionField cb.{u} ≃+* ck.{v} :=
  let e : PlaneFunctionField cb.{u} ≃+* PlaneFunctionField (ZMod 2) :=
    IsFractionRing.ringEquivOfRingEquiv (MvPolynomial.mapEquiv (Fin 2) (ULift.ringEquiv : cb.{u} ≃+* ZMod 2))
  e.trans ULift.ringEquiv.symm

lemma isoTrdeg {k K : Type*} [Field k] [Field K] [Algebra k K]
    (e : PlaneFunctionField k ≃ₐ[k] K) : Algebra.trdeg k K = 2 := by
  have ht := e.lift_trdeg_eq
  rw [planeTrdeg] at ht
  simpa only [Cardinal.lift_ofNat, Cardinal.lift_eq_ofNat_iff] using ht.symm

lemma isoDomain {k K : Type*} [Field k] [Field K] [Algebra k K]
    (e : PlaneFunctionField k ≃ₐ[k] K) : IsDomain (AlgebraicClosure k ⊗[k] K) := by
  have := planeDomain k (AlgebraicClosure k)
  let g := Algebra.TensorProduct.congr (AlgEquiv.refl : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) e.symm
  exact g.injective.isDomain g

noncomputable def cbFrob : PlaneFunctionField cb.{u} →ₐ[cb.{u}] PlaneFunctionField cb.{u} := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : CharP (PlaneFunctionField cb.{u}) 2 := charP_of_injective_algebraMap (algebraMap cb.{u} (PlaneFunctionField cb.{u})).injective 2
  refine { frobenius (PlaneFunctionField cb.{u}) 2 with commutes' := ?_ }
  rintro ⟨a⟩
  change (algebraMap cb.{u} (PlaneFunctionField cb.{u}) (ULift.up a)) ^ 2 = _
  rw [← map_pow]
  congr 1
  apply ULift.ext
  exact ZMod.pow_card a

lemma cbFrob_apply (x : PlaneFunctionField cb.{u}) : cbFrob x = x ^ 2 := rfl

end OMA

open OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_249512.main) := by
  intro h
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let e := planeRingIso
  let _ : Algebra cb ck := (e.toRingHom.comp (algebraMap cb (PlaneFunctionField cb))).toAlgebra
  let E : PlaneFunctionField cb ≃ₐ[cb] ck := { e with commutes' := fun _ => rfl }
  have hh := h cb 2 Nat.prime_two (Or.inr (inferInstance : Finite cb)) ck
    ((Algebra.EssFiniteType.iff_of_algEquiv E).mp inferInstance) (isoTrdeg E) (isoDomain E)
  have : CharP (PlaneFunctionField cb) 2 := charP_of_injective_algebraMap (algebraMap cb (PlaneFunctionField cb)).injective 2
  have : CharP ck 2 := charP_of_injective_ringHom E.toAlgHom.toRingHom.injective 2
  let φ := E.toAlgHom
  let ψ := cbFrob.comp E.symm.toAlgHom
  have hφ : φ.toRingHom.IsPurelyInseparable := pureOfCharTwo _ (fun x => ⟨0, E.symm x, by simp [φ]⟩)
  have hψ : ψ.toRingHom.IsPurelyInseparable := pureOfCharTwo _ (fun x => ⟨1, E x, by
    change cbFrob (E.symm (E x)) = x ^ (2 ^ 1)
    simp [cbFrob_apply]⟩)
  have h1 : extensionDegree φ.toRingHom = 1 := (degreeOneIff _).mpr E.bijective
  have hs := ((degreeOneIff ψ.toRingHom).mp ((hh.2 φ ψ hφ hψ).symm.trans h1)).2
  apply planeNotSquare cb
  intro z
  obtain ⟨x, hx⟩ := hs z
  change cbFrob (E.symm x) = z at hx
  exact ⟨E.symm x, (cbFrob_apply _).symm.trans hx⟩