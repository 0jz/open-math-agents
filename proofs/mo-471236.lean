import OMAStatements.S_mo_471236
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_471236.main := by
  intro X Y Z _ _ _ _ _ _ _ _ _ ν ρ _ _ F hF g hg hcont hFg μ K
  have hgy : ∀ y, Measurable (fun z => g (y, z)) := fun y => hg.comp measurable_prodMk_left
  refine ⟨?_, ?_, ?_, ?_⟩
  · show ((ν.prod ρ).map g).map F = ν
    rw [MeasureTheory.Measure.map_map hF hg]
    have hc : F ∘ g = Prod.fst := by
      funext p
      exact hFg p.1 p.2
    rw [hc, MeasureTheory.Measure.map_fst_prod]
    simp
  · intro A hA
    have hK : ∀ y, K y A = ρ (Prod.mk y ⁻¹' (g ⁻¹' A)) := by
      intro y
      show (ρ.map (fun z => g (y, z))) A = _
      rw [MeasureTheory.Measure.map_apply (hgy y) hA]
      rfl
    constructor
    · simp_rw [hK]
      exact measurable_measure_prodMk_left (hg hA)
    · show ((ν.prod ρ).map g) A = _
      rw [MeasureTheory.Measure.map_apply hg hA, MeasureTheory.Measure.prod_apply (hg hA)]
      simp_rw [hK]
  · intro y
    show (ρ.map (fun z => g (y, z))) (F ⁻¹' {y}) = 1
    rw [MeasureTheory.Measure.map_apply (hgy y) (hF (measurableSet_singleton y))]
    have hu : (fun z => g (y, z)) ⁻¹' (F ⁻¹' {y}) = Set.univ := by
      ext z
      simp [hFg]
    rw [hu]
    simp
  · intro f
    have hint : ∀ y, ∫ x, f x ∂K y = ∫ z, f (g (y, z)) ∂ρ := by
      intro y
      show ∫ x, f x ∂(ρ.map (fun z => g (y, z))) = _
      rw [MeasureTheory.integral_map (hgy y).aemeasurable f.continuous.aestronglyMeasurable]
    simp_rw [hint]
    refine MeasureTheory.continuous_of_dominated (bound := fun _ => ‖f‖) ?_ ?_ ?_ ?_
    · intro y
      exact (f.continuous.measurable.comp (hgy y)).aestronglyMeasurable
    · intro y
      exact Filter.Eventually.of_forall (fun z => f.norm_coe_le_norm _)
    · exact MeasureTheory.integrable_const _
    · exact Filter.Eventually.of_forall (fun z => f.continuous.comp (hcont z))
