import OMAStatements.S_mo_484483
import Mathlib

namespace OMA.W484483
open TensorAlgebra OMA.S_mo_484483

theorem inj {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (I : Ideal (TensorAlgebra k V)) (hI : Quadratic I) (v : V) (hv : ι k v ∈ I) : v = 0 := by
  let : Module kᵐᵒᵖ V := Module.compHom _ ((RingHom.id k).fromOpposite mul_comm)
  have : IsCentralScalar k V := ⟨fun r m => rfl⟩
  let φ : TensorAlgebra k V →ₐ[k] TrivSqZeroExt k V := TensorAlgebra.toTrivSqZeroExt
  have hφ : ∀ x : V, φ (ι k x) = TrivSqZeroExt.inr x := fun x => toTrivSqZeroExt_ι x
  have hq : ∀ q ∈ quadrics k V, φ q = 0 := by
    intro q hq
    have hle : quadrics k V ≤ LinearMap.ker φ.toLinearMap := by
      unfold quadrics
      rw [Submodule.span_le]
      rintro _ ⟨p, rfl⟩
      show φ (ι k p.1 * ι k p.2) = 0
      rw [map_mul, hφ, hφ, TrivSqZeroExt.inr_mul_inr]
    exact hle hq
  obtain ⟨S, hS, rfl⟩ := hI
  have hle : Ideal.span {x | ∃ q ∈ S, ∃ a : TensorAlgebra k V, x = q * a} ≤ RingHom.ker φ := by
    rw [Ideal.span_le]
    rintro _ ⟨q, hqS, a, rfl⟩
    show φ (q * a) = 0
    rw [map_mul, hq q (hS hqS), zero_mul]
  have h0 : φ (ι k v) = 0 := hle hv
  rw [hφ] at h0
  exact TrivSqZeroExt.inr_injective (by simpa using h0)

theorem main' :
    ∀ (k V : Type) [Field k] [AddCommGroup V] [Module k V]
      (I J : Ideal (TensorAlgebra k V)) [I.IsTwoSided] [J.IsTwoSided],
      Quadratic I → Quadratic J →
      ∀ E : (TensorAlgebra k V ⧸ I) ≃ₐ[k] (TensorAlgebra k V ⧸ J),
      let jI := (Ideal.Quotient.mkₐ k I).toLinearMap.comp (ι k)
      let jJ := (Ideal.Quotient.mkₐ k J).toLinearMap.comp (ι k)
      (jI.range.map E.toLinearMap = jJ.range) →
      ∃ e : V ≃ₗ[k] V, ∃ F : TensorAlgebra k V ≃ₐ[k] TensorAlgebra k V,
        (∀ v : V, F (ι k v) = ι k (e v)) ∧
        (∀ a : TensorAlgebra k V, Ideal.Quotient.mkₐ k J (F a) =
          E (Ideal.Quotient.mkₐ k I a)) ∧
        I.map F.toRingHom = J := by
  intro k V _ _ _ I J _ _ hI hJ E jI jJ hrange
  have hjI : ∀ v, jI v = Ideal.Quotient.mkₐ k I (ι k v) := fun v => rfl
  have hjJ : ∀ v, jJ v = Ideal.Quotient.mkₐ k J (ι k v) := fun v => rfl
  have injI : Function.Injective jI := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    rw [hjI, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at hv
    exact inj I hI v hv
  have injJ : Function.Injective jJ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    rw [hjJ, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at hv
    exact inj J hJ v hv
  have ex1 : ∀ v, ∃ w, jJ w = E (jI v) := by
    intro v
    have : E (jI v) ∈ jJ.range := by
      rw [← hrange]
      exact ⟨jI v, ⟨v, rfl⟩, rfl⟩
    exact this
  have ex2 : ∀ w, ∃ v, E (jI v) = jJ w := by
    intro w
    have : jJ w ∈ jI.range.map E.toLinearMap := by
      rw [hrange]
      exact ⟨w, rfl⟩
    obtain ⟨_, ⟨v, rfl⟩, hx⟩ := this
    exact ⟨v, hx⟩
  choose g hg using ex1
  choose g' hg' using ex2
  let e : V ≃ₗ[k] V :=
    { toFun := g
      map_add' := by
        intro a b
        apply injJ
        rw [hg, map_add, map_add, map_add, hg, hg]
      map_smul' := by
        intro c a
        apply injJ
        rw [hg, map_smul, map_smul, RingHom.id_apply, map_smul, hg]
      invFun := g'
      left_inv := by
        intro a
        apply injI
        apply E.injective
        rw [hg', hg]
      right_inv := by
        intro a
        apply injJ
        rw [hg, hg'] }
  have he : ∀ v, jJ (e v) = E (jI v) := hg
  let F : TensorAlgebra k V ≃ₐ[k] TensorAlgebra k V :=
    AlgEquiv.ofAlgHom (lift k ((ι k).comp e.toLinearMap)) (lift k ((ι k).comp e.symm.toLinearMap))
      (by ext v; simp) (by ext v; simp)
  have hF : ∀ v : V, F (ι k v) = ι k (e v) := by
    intro v
    simp [F]
  have hcomp : (Ideal.Quotient.mkₐ k J).comp F.toAlgHom = E.toAlgHom.comp (Ideal.Quotient.mkₐ k I) := by
    apply TensorAlgebra.hom_ext
    ext v
    show Ideal.Quotient.mkₐ k J (F (ι k v)) = E (Ideal.Quotient.mkₐ k I (ι k v))
    rw [hF]
    exact he v
  have hFE : ∀ a : TensorAlgebra k V, Ideal.Quotient.mkₐ k J (F a) =
      E (Ideal.Quotient.mkₐ k I a) := fun a => DFunLike.congr_fun hcomp a
  refine ⟨e, F, hF, hFE, ?_⟩
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    show F a ∈ J
    have h1 := hFE a
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.mkₐ_eq_mk,
      (Ideal.Quotient.eq_zero_iff_mem).mpr ha, map_zero, Ideal.Quotient.eq_zero_iff_mem] at h1
    exact h1
  · intro b hb
    have h1 := hFE (F.symm b)
    rw [AlgEquiv.apply_symm_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.mkₐ_eq_mk,
      (Ideal.Quotient.eq_zero_iff_mem).mpr hb] at h1
    have h2 : Ideal.Quotient.mk I (F.symm b) = 0 := by
      apply E.injective
      rw [← h1, map_zero]
    rw [Ideal.Quotient.eq_zero_iff_mem] at h2
    have := Ideal.mem_map_of_mem F.toRingHom h2
    simpa using this

end OMA.W484483

theorem OMA.solution : type_of% @OMA.S_mo_484483.main := OMA.W484483.main'
