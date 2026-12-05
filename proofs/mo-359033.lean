import OMAStatements.S_mo_359033
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_359033.main := by
  intro X Y _ _ _ _ _ _ _ _ μ ν π _ hcoup
  have hcl : IsClosed π.support := MeasureTheory.Measure.isClosed_support
  have hc0 : ∀ z : X × Y, min (1 : ENNReal) (Metric.infEDist z π.support) = 0 ↔ z ∈ π.support := by
    intro z
    rw [Metric.mem_iff_infEDist_zero_of_closed hcl]
    constructor
    · intro h
      rcases min_eq_iff.mp h with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact absurd h1 one_ne_zero
      · exact h2
    · intro h
      rw [h]
      exact min_eq_right (zero_le)
  have hcont : Continuous (fun z : X × Y => min (1 : ENNReal) (Metric.infEDist z π.support)) :=
    continuous_const.min Metric.continuous_infEDist
  have hπ : ∫⁻ z, min (1 : ENNReal) (Metric.infEDist z π.support) ∂π = 0 := by
    rw [MeasureTheory.lintegral_eq_zero_iff hcont.measurable]
    have hs : π.support ∈ MeasureTheory.ae π := MeasureTheory.Measure.support_mem_ae
    filter_upwards [hs] with z hz
    exact (hc0 z).mpr hz
  refine ⟨fun z => min 1 (Metric.infEDist z π.support), hcont, fun z => min_le_left _ _, hc0, ?_⟩
  intro γ hγ
  have hset : {a : X × Y | ¬ (min (1 : ENNReal) (Metric.infEDist a π.support)
      = (0 : X × Y → ENNReal) a)} = π.supportᶜ := by
    ext z
    simp only [Set.mem_setOf_eq, Pi.zero_apply, Set.mem_compl_iff]
    rw [hc0 z]
  refine ⟨?_, ?_⟩
  · rw [hπ]
    exact zero_le
  · rw [hπ, MeasureTheory.lintegral_eq_zero_iff hcont.measurable, Filter.EventuallyEq,
      MeasureTheory.ae_iff, hset]
