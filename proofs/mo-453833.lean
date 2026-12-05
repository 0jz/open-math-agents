import OMAStatements.S_mo_453833
import Mathlib

open MeasureTheory Set OMA.S_mo_453833 in
theorem OMA.aux_ce (loc : ℝ → ℝ) (hloc : Measurable loc) :
    (volume.restrict (Icc (0 : ℝ) 1))[eventIndicator | observations loc] = eventIndicator := by
  have hind : Measurable eventIndicator :=
    measurable_const.indicator measurableSet_Ioo
  have hg : Measurable (fun ω => (fieldAt (loc ω) ω, fieldAt 0 ω)) := by
    unfold fieldAt
    fun_prop
  have hm : observations loc ≤ (inferInstance : MeasurableSpace ℝ) := hg.comap_le
  have hsm : StronglyMeasurable[observations loc] eventIndicator := by
    have h1 : Measurable[observations loc]
        (fun ω => (eventIndicator ∘ Prod.snd) (fieldAt (loc ω) ω, fieldAt 0 ω)) :=
      (hind.comp measurable_snd).comp (comap_measurable _)
    have h2 : (fun ω => (eventIndicator ∘ Prod.snd) (fieldAt (loc ω) ω, fieldAt 0 ω))
        = eventIndicator := by
      funext ω
      simp [fieldAt]
    rw [h2] at h1
    exact h1.stronglyMeasurable
  have hint : Integrable eventIndicator (volume.restrict (Icc (0 : ℝ) 1)) :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Ioo
  exact condExp_of_stronglyMeasurable hm hsm hint

open MeasureTheory Set OMA.S_mo_453833 in
theorem OMA.solution : type_of% @OMA.S_mo_453833.main := by
  intro μ X
  refine ⟨fun ω => by unfold fieldAt; fun_prop, by show Measurable (fun ω : ℝ => fieldAt 0 ω); unfold fieldAt; fun_prop, ?_⟩
  have hind : Measurable eventIndicator :=
    measurable_const.indicator measurableSet_Ioo
  refine ⟨fun y ω => eventIndicator ω + if y = ω then 1 else 0, ?_, ?_, ?_⟩
  · show Measurable (fun z : ℝ × ℝ => eventIndicator z.2 + if z.1 = z.2 then (1 : ℝ) else 0)
    exact (hind.comp measurable_snd).add
      (Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd)
        measurable_const measurable_const)
  · intro y
    rw [OMA.aux_ce _ measurable_const]
    have hy : ∀ᵐ ω ∂μ, ω ≠ y := by
      have h0 : μ {y} = 0 := measure_singleton y
      exact compl_mem_ae_iff.mpr h0
    filter_upwards [hy] with ω hω
    simp [Ne.symm hω]
  · have hX : Measurable X := by
      show Measurable (fun ω : ℝ => fieldAt 0 ω)
      unfold fieldAt; fun_prop
    rw [OMA.aux_ce _ hX]
    intro h
    have hF : ∀ᵐ ω ∂μ, False := by
      filter_upwards [h] with ω hω
      have hXω : X ω = ω := by show fieldAt 0 ω = ω; simp [fieldAt]
      simp [hXω] at hω
    rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot] at hF
    have h1 : μ Set.univ = 0 := by rw [hF]; simp
    simp [μ] at h1
