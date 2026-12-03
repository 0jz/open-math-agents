import OMAStatements.S_mo_434652
import Mathlib

open MeasureTheory ProbabilityTheory unitInterval
open scoped ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_434652.main := by
  intro Y _ _ _ K hK
  let κ := Kernel.const Unit (volume : Measure I)
  let μ := (K ∘ₖ κ) ()
  have hμ : IsProbabilityMeasure μ := by infer_instance
  obtain ⟨g, hg, heq⟩ := Measure.exists_measurable_map_eq μ
  refine ⟨g, hg, ?_⟩
  intro e he hC
  rw [← integral_map hg.aemeasurable he.aestronglyMeasurable, heq]
  obtain ⟨C, hC⟩ := hC
  have hi : Integrable e μ := Integrable.of_bound he.aestronglyMeasurable C (Filter.Eventually.of_forall hC)
  exact Kernel.integral_comp (κ := κ) (η := K) hi
