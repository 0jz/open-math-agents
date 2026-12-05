import OMAStatements.S_mo_88129
import Mathlib

instance omaMS88129 {E : Type*} [TopologicalSpace E] : MeasurableSpace (OnePoint E) :=
  OMA.S_mo_88129.instMeasurableSpaceOnePointOfTopologicalSpace_oMAStatements

instance omaBS88129 {E : Type*} [TopologicalSpace E] : BorelSpace (OnePoint E) :=
  ⟨rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_88129.main := by
  intro E _ _ _ _
  refine ⟨?_, ?_⟩
  · intro μ
    rw [MeasureTheory.ProbabilityMeasure.continuous_iff_forall_continuous_integral]
    constructor
    · intro h f _
      exact h f
    · intro h f
      have h1 := h (f - BoundedContinuousFunction.const _ (f OnePoint.infty)) (by simp)
      have h3 := h1.add (continuous_const (y := f OnePoint.infty))
      refine h3.congr (fun x => ?_)
      have e : ∀ y, (f - BoundedContinuousFunction.const (OnePoint E) (f OnePoint.infty) :
          BoundedContinuousFunction (OnePoint E) ℝ) y = f y - f OnePoint.infty := fun y => rfl
      simp only [e, Pi.add_apply]
      rw [MeasureTheory.integral_sub (f.integrable _) (MeasureTheory.integrable_const _)]
      simp
  · intro Ω _ P _ X hX hcont f hf
    refine MeasureTheory.continuous_of_dominated (bound := fun _ => ‖f‖) ?_ ?_ ?_ ?_
    · intro p
      exact (f.continuous.measurable.comp (hX p.1 p.2)).aestronglyMeasurable
    · intro p
      exact Filter.Eventually.of_forall (fun ω => f.norm_coe_le_norm _)
    · exact MeasureTheory.integrable_const _
    · filter_upwards [hcont] with ω hω
      exact f.continuous.comp hω
