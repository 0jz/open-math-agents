import OMAStatements.S_mo_419275
import Mathlib

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_419275.main := by
  intro Ω _ P _ F W hW _ _
  refine ⟨fun i => stronglyMeasurable_const, fun _ _ => rfl, ?_⟩
  intro had
  have h1 := (had 1).measurable
  have hmeas : Measurable[⊥] (W 1) := by
    refine h1.mono ?_ le_rfl
    refine iSup₂_le fun j _ => ?_
    show MeasurableSpace.comap (fun _ : Ω => (0 : ℝ)) _ ≤ ⊥
    rw [MeasurableSpace.comap_const]
  obtain ⟨ω0⟩ := nonempty_of_isProbabilityMeasure P
  have hconst : ∀ ω, W 1 ω = W 1 ω0 := by
    intro ω
    have hs : MeasurableSet[⊥] (W 1 ⁻¹' {W 1 ω0}) := hmeas (measurableSet_singleton _)
    rw [MeasurableSpace.measurableSet_bot_iff] at hs
    rcases hs with hs | hs
    · have h0 : ω0 ∈ W 1 ⁻¹' {W 1 ω0} := rfl
      rw [hs] at h0
      exact absurd h0 (Set.notMem_empty _)
    · have h0 : ω ∈ W 1 ⁻¹' {W 1 ω0} := by
        rw [hs]
        exact Set.mem_univ _
      exact h0
  have hlaw := hW.toIsPreBrownianReal.hasLaw_eval 1
  have hmap : P.map (W 1) {W 1 ω0} = 1 := by
    rw [Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton _)]
    have huniv : W 1 ⁻¹' {W 1 ω0} = Set.univ := by
      ext ω
      simp [hconst ω]
    rw [huniv, measure_univ]
  rw [hlaw.map_eq] at hmap
  have hzero : gaussianReal 0 1 {W 1 ω0} = 0 :=
    (nullSingletonClass_gaussianReal one_ne_zero).measure_singleton _
  rw [hzero] at hmap
  exact zero_ne_one hmap
