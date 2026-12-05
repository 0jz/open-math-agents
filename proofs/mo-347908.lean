import OMAStatements.S_mo_347908
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_347908.main := by
  intro K L _ _ _ _ _ _ _ n f α perm g hf hdeg hrank hrange hperm
  intro y S
  have hy : IsIntegral K y := Algebra.IsIntegral.isIntegral y
  have hσy : ∀ σ : L ≃ₐ[K] L, MvPolynomial.aeval (fun i => α (perm σ i)) g = σ y := by
    intro σ
    have h := MvPolynomial.comp_aeval_apply (f := fun i => α i) (σ : L →ₐ[K] L) g
    simp only [AlgEquiv.coe_toAlgHom, hperm] at h
    exact h.symm
  have hne : (minpoly K y).map (algebraMap K L) ≠ 0 :=
    Polynomial.map_ne_zero (minpoly.ne_zero hy)
  have hS : ∀ z, z ∈ ((minpoly K y).map (algebraMap K L)).roots ↔ z ∈ S := by
    intro z
    rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hz
      have h1 : minpoly K z = minpoly K y := minpoly.eq_of_root hy.isAlgebraic hz
      obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit L).1 h1
      exact ⟨σ, (hσy σ).trans hσ⟩
    · rintro ⟨σ, rfl⟩
      rw [hσy σ, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  have hsep : ((minpoly K y).map (algebraMap K L)).Separable :=
    Polynomial.Separable.map (p := minpoly K y) (Algebra.IsSeparable.isSeparable K y)
  have hroots : ((minpoly K y).map (algebraMap K L)).roots = S.val :=
    (Multiset.Nodup.ext (Polynomial.nodup_roots hsep) S.nodup).2 hS
  have hprod := (Normal.splits (inferInstance : Normal K L) y).eq_prod_roots_of_monic
    ((minpoly.monic hy).map _)
  rw [hroots] at hprod
  have hprod' : (minpoly K y).map (algebraMap K L) = ∏ z ∈ S, (X - C z) := hprod
  refine ⟨hprod', fun P hP => ?_⟩
  exact Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective
    (hP.trans hprod'.symm)
