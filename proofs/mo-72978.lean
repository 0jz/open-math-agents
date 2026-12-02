import OMAStatements.S_mo_72978
import Mathlib

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_72978.main := by
  intro G _ _ _ _ _ _ _ P _ _ _
  let κ : Kernel G G :=
    Kernel.map (Kernel.deterministic (fun x : G => x) measurable_id ×ₖ Kernel.const G P)
      (fun q : G × G => q.1⁻¹ * q.2)
  have hm : Measurable (fun q : G × G => q.1⁻¹ * q.2) := by fun_prop
  have hκ : ∀ x, κ x = OMA.S_mo_72978.leftTranslate G P x := by
    intro x
    simp only [κ, Kernel.map_apply _ hm, Kernel.prod_apply, Kernel.deterministic_apply,
      Kernel.const_apply, Measure.dirac_prod, OMA.S_mo_72978.leftTranslate]
    rw [Measure.map_map hm measurable_prodMk_left]
    rfl
  have : IsFiniteKernel κ := by
    simp only [κ]; infer_instance
  refine ⟨fun p => (Kernel.rnDeriv κ (Kernel.const G P) p.1 p.2).toReal,
    fun p => ENNReal.toReal_nonneg, ?_, ?_⟩
  · exact (Kernel.measurable_rnDeriv κ (Kernel.const G P)).ennreal_toReal
  · intro x
    have h := Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := Kernel.const G P) (a := x)
    rw [Kernel.const_apply, hκ x] at h
    filter_upwards [h] with y hy
    simp only [hy]
