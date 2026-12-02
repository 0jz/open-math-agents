import OMAStatements.S_mo_80031
import Mathlib

namespace OMA.W235

open scoped TensorProduct
open OMA.S_mo_80031

theorem aux.{u, v} (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B]
    (hC : CokernelCriterion A B) : Module.Flat A B := by
  apply Module.Flat.of_forall_isTrivialRelation
  intro l f x hfx
  let φ : A →ₗ[A] (Fin l → A) := LinearMap.toSpanSingleton A (Fin l → A) f
  have b1 : Function.Bijective (alpha A B A A) := by
    have := (rTensorHomEquivHomRTensor A A A B).bijective
    convert this using 1
    funext z
    exact (rTensorHomEquivHomRTensor_apply z).symm
  have b2 : Function.Bijective (alpha A B (Fin l → A) A) := by
    have := (rTensorHomEquivHomRTensor A (Fin l → A) A B).bijective
    convert this using 1
    funext z
    exact (rTensorHomEquivHomRTensor_apply z).symm
  have hb := hC A A (Fin l → A) φ b1 b2
  let ψ0 : (Fin l → A) →ₗ[A] (A ⊗[A] B) :=
    ∑ i, (LinearMap.proj i : (Fin l → A) →ₗ[A] A).smulRight ((1 : A) ⊗ₜ[A] x i)
  have ψ0_apply : ∀ w, ψ0 w = ∑ i, w i • ((1 : A) ⊗ₜ[A] x i) := by
    intro w
    simp [ψ0, LinearMap.sum_apply]
  have hker : LinearMap.range φ ≤ LinearMap.ker ψ0 := by
    rintro _ ⟨r, rfl⟩
    rw [LinearMap.mem_ker, ψ0_apply]
    have : ∑ i, (φ r) i • ((1 : A) ⊗ₜ[A] x i) = r • ((1 : A) ⊗ₜ[A] (∑ i, f i • x i)) := by
      rw [TensorProduct.tmul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [TensorProduct.tmul_smul]
      simp [φ, mul_smul]
    rw [this, hfx, TensorProduct.tmul_zero, smul_zero]
  let ψ := (LinearMap.range φ).liftQ ψ0 hker
  obtain ⟨z, hz⟩ := hb.2 ψ
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset z
  let e := S.equivFin.symm
  refine ⟨S.card, fun i j => (e j).1.1 (Submodule.Quotient.mk (Pi.single i 1)),
    fun j => (e j).1.2, ?_, ?_⟩
  · intro i
    have h1 : TensorProduct.lid A B (alpha A B _ A z (Submodule.Quotient.mk (Pi.single i 1)))
        = TensorProduct.lid A B (ψ (Submodule.Quotient.mk (Pi.single i 1))) := by rw [hz]
    have h2 : TensorProduct.lid A B (ψ (Submodule.Quotient.mk (Pi.single i 1))) = x i := by
      simp only [ψ, Submodule.liftQ_apply]
      rw [ψ0_apply]
      simp [Pi.single_apply]
    have h3 : TensorProduct.lid A B (alpha A B _ A z (Submodule.Quotient.mk (Pi.single i 1)))
        = ∑ s ∈ S, s.1 (Submodule.Quotient.mk (Pi.single i 1)) • s.2 := by
      rw [hS, map_sum, LinearMap.sum_apply, map_sum]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      simp [alpha]
    rw [← h2, ← h1, h3, ← Finset.sum_coe_sort S, ← Equiv.sum_comp e]
  · intro j
    have : ∑ i, f i * (e j).1.1 (Submodule.Quotient.mk (Pi.single i 1))
        = (e j).1.1 (Submodule.Quotient.mk (φ 1)) := by
      have hf : φ 1 = ∑ i, f i • (Pi.single i (1 : A) : Fin l → A) := by
        ext k
        simp [φ, Pi.single_apply]
      rw [hf, ← Submodule.mkQ_apply, map_sum, map_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [map_smul, map_smul, smul_eq_mul]
      rfl
    rw [this]
    have h0 : (Submodule.Quotient.mk (φ 1) : (Fin l → A) ⧸ LinearMap.range φ) = 0 := by
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨1, rfl⟩
    rw [h0, map_zero]

end OMA.W235

theorem OMA.solution : type_of% @OMA.S_mo_80031.main := by
  intro A B _ _ _ h
  exact OMA.W235.aux A B h
