import OMAStatements.S_mo_469005
import Mathlib

open scoped TensorProduct

namespace OMA.S_mo_469005

private lemma isIntegral_tensor_of_isIntegral (p : ℕ) [Fact p.Prime]
    (K L : Type) [Field K] [Field L]
    [Algebra ℚ_[p] K] [Algebra ℚ_[p] L]
    [Algebra ℤ_[p] K] [Algebra ℤ_[p] L]
    [IsScalarTower ℤ_[p] ℚ_[p] K] [IsScalarTower ℤ_[p] ℚ_[p] L] :
    Algebra.IsIntegral ℤ_[p] (integralClosure ℤ_[p] K ⊗[ℤ_[p]] integralClosure ℤ_[p] L) := by
  refine ⟨fun x => ?_⟩
  induction x using TensorProduct.induction_on with
  | zero => exact isIntegral_zero
  | tmul a b =>
    have ha : IsIntegral ℤ_[p] a :=
      (isIntegral_algHom_iff (integralClosure ℤ_[p] K).val Subtype.val_injective).2
        ((mem_integralClosure_iff ℤ_[p] K).1 a.2)
    have hb : IsIntegral ℤ_[p] b :=
      (isIntegral_algHom_iff (integralClosure ℤ_[p] L).val Subtype.val_injective).2
        ((mem_integralClosure_iff ℤ_[p] L).1 b.2)
    have h1 : IsIntegral ℤ_[p] ((a ⊗ₜ[ℤ_[p]] (1 : integralClosure ℤ_[p] L)) :
        integralClosure ℤ_[p] K ⊗[ℤ_[p]] integralClosure ℤ_[p] L) :=
      ha.map (Algebra.TensorProduct.includeLeft :
        integralClosure ℤ_[p] K →ₐ[ℤ_[p]] integralClosure ℤ_[p] K ⊗[ℤ_[p]] integralClosure ℤ_[p] L)
    have h2 : IsIntegral ℤ_[p] (((1 : integralClosure ℤ_[p] K) ⊗ₜ[ℤ_[p]] b) :
        integralClosure ℤ_[p] K ⊗[ℤ_[p]] integralClosure ℤ_[p] L) :=
      hb.map (Algebra.TensorProduct.includeRight :
        integralClosure ℤ_[p] L →ₐ[ℤ_[p]] integralClosure ℤ_[p] K ⊗[ℤ_[p]] integralClosure ℤ_[p] L)
    have hmul : (a ⊗ₜ[ℤ_[p]] b) =
        (a ⊗ₜ[ℤ_[p]] (1 : integralClosure ℤ_[p] L)) * ((1 : integralClosure ℤ_[p] K) ⊗ₜ[ℤ_[p]] b) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [hmul]
    exact h1.mul h2
  | add x y hx hy => exact hx.add hy

private theorem main_proof :
    ∀ (p : ℕ) [Fact p.Prime]
      (K L : Type) [Field K] [Field L]
      [Algebra ℚ_[p] K] [Algebra ℚ_[p] L]
      [Algebra ℤ_[p] K] [Algebra ℤ_[p] L]
      [IsScalarTower ℤ_[p] ℚ_[p] K] [IsScalarTower ℤ_[p] ℚ_[p] L]
      [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] L]
      (ι : Type) [Finite ι] (E : ι → Type) [∀ i, Field (E i)]
      [∀ i, Algebra ℚ_[p] (E i)] [∀ i, Algebra ℤ_[p] (E i)]
      [∀ i, IsScalarTower ℤ_[p] ℚ_[p] (E i)]
      [∀ i, FiniteDimensional ℚ_[p] (E i)]
      (e : K ⊗[ℚ_[p]] L ≃ₐ[ℚ_[p]] (∀ i, E i)),
      letI := (integerTensorMap p K L).toRingHom.toAlgebra
      ∀ z : K ⊗[ℚ_[p]] L,
        IsIntegral (integralClosure ℤ_[p] K ⊗[ℤ_[p]] integralClosure ℤ_[p] L) z ↔
          ∀ i, IsIntegral ℤ_[p] (e z i) := by
  intro p _ K L _ _ _ _ _ _ _ _ _ _ ι _ E _ _ _ _ _ e z
  let _ : Algebra (integralClosure ℤ_[p] K ⊗[ℤ_[p]] integralClosure ℤ_[p] L) (K ⊗[ℚ_[p]] L) :=
    (integerTensorMap p K L).toRingHom.toAlgebra
  have htower : IsScalarTower ℤ_[p]
      (integralClosure ℤ_[p] K ⊗[ℤ_[p]] integralClosure ℤ_[p] L) (K ⊗[ℚ_[p]] L) :=
    IsScalarTower.of_algebraMap_eq fun r => ((integerTensorMap p K L).commutes r).symm
  have hint_alg : Algebra.IsIntegral ℤ_[p]
      (integralClosure ℤ_[p] K ⊗[ℤ_[p]] integralClosure ℤ_[p] L) :=
    isIntegral_tensor_of_isIntegral p K L
  let eZ : (K ⊗[ℚ_[p]] L) ≃ₐ[ℤ_[p]] (∀ i, E i) := e.restrictScalars ℤ_[p]
  constructor
  · intro hz i
    have hzZ : IsIntegral ℤ_[p] z := isIntegral_trans z hz
    have hez : IsIntegral ℤ_[p] (eZ z) := hzZ.map eZ.toAlgHom
    exact hez.map (Pi.evalAlgHom ℤ_[p] E i)
  · intro hi
    have _ : Fintype ι := Fintype.ofFinite ι
    have hez : IsIntegral ℤ_[p] (eZ z) := by
      have hpoly : ∀ i : ι, ∃ P : Polynomial ℤ_[p], P.Monic ∧ Polynomial.aeval (e z i) P = 0 := hi
      choose P hPmon hPzero using hpoly
      let Q : Polynomial ℤ_[p] := ∏ i : ι, P i
      refine ⟨Q, Polynomial.monic_prod_of_monic _ _ fun i _ => hPmon i, ?_⟩
      ext i
      change Polynomial.aeval (eZ z) Q i = 0
      have heval : Polynomial.aeval (eZ z) Q i = Polynomial.aeval (e z i) Q := by
        have h := Polynomial.aeval_algHom_apply (Pi.evalAlgHom ℤ_[p] E i) (eZ z) Q
        simpa [eZ] using h.symm
      rw [heval]
      dsimp only [Q]
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (hPzero i)
    have hzZ : IsIntegral ℤ_[p] z := by
      simpa [eZ] using hez.map eZ.symm.toAlgHom
    exact hzZ.tower_top

end OMA.S_mo_469005

theorem OMA.solution : type_of% @OMA.S_mo_469005.main := OMA.S_mo_469005.main_proof
