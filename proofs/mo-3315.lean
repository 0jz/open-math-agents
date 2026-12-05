import OMAStatements.S_mo_3315
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_3315.main := by
  intro R _ _ _ t ht0 htu
  have hT : ∀ q : OMA.S_mo_3315.T t, t • q = 0 := fun q => by
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self t), zero_mul]
  refine ⟨?_, ?_⟩
  · intro hfree
    have hne : (((0 : R), (1 : OMA.S_mo_3315.T t)) : OMA.S_mo_3315.M t) ≠ 0 := by
      intro h
      have h1 : (1 : OMA.S_mo_3315.T t) = 0 := (Prod.ext_iff.mp h).2
      rw [← map_one (Ideal.Quotient.mk (Ideal.span {t})), Ideal.Quotient.eq_zero_iff_mem,
        ← Ideal.eq_top_iff_one, Ideal.span_singleton_eq_top] at h1
      exact htu h1
    have hsm : t • (((0 : R), (1 : OMA.S_mo_3315.T t)) : OMA.S_mo_3315.M t) = 0 := by
      rw [Prod.smul_mk, smul_zero, hT]
      rfl
    exact hne ((smul_eq_zero_iff_right ht0).mp hsm)
  · have hinj : ∀ f : Module.Dual R (OMA.S_mo_3315.M t),
        f ((1 : R), (0 : OMA.S_mo_3315.T t)) = 0 → f = 0 := by
      intro f hf
      refine LinearMap.ext (fun m => ?_)
      obtain ⟨a, q⟩ := m
      have h1 : f ((0 : R), q) = 0 := by
        have h2 : t • f ((0 : R), q) = 0 := by
          rw [← map_smul, Prod.smul_mk, smul_zero, hT]
          exact map_zero f
        exact (smul_eq_zero_iff_right ht0).mp h2
      have h3 : ((a, q) : OMA.S_mo_3315.M t)
          = a • ((1 : R), (0 : OMA.S_mo_3315.T t)) + ((0 : R), q) := by
        simp
      rw [h3, map_add, map_smul, hf, h1]
      simp
    have hbij : Function.Bijective
        (LinearMap.applyₗ (R := R) (M₂ := R) (((1 : R), (0 : OMA.S_mo_3315.T t)) :
          OMA.S_mo_3315.M t)) := by
      constructor
      · rw [injective_iff_map_eq_zero]
        intro f hf
        exact hinj f hf
      · intro r
        refine ⟨r • LinearMap.fst R R (OMA.S_mo_3315.T t), ?_⟩
        simp
    exact ⟨(SymmetricAlgebra.equivMvPolynomial
      ((Module.Basis.singleton Unit R).map (LinearEquiv.ofBijective _ hbij).symm)).trans
      (MvPolynomial.uniqueAlgEquiv R Unit)⟩
