import OMAStatements.S_mo_458817

open Filter MeasureTheory
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_458817.main := by
  intro F
  have hF (t : ℝ) : F t = (if t = 0 then 1 else 0) := by
    simp [F, Measure.real, Real.volume_Ioo]
  have hzero : F 0 = 1 := by simp [hF]
  refine ⟨hzero, ?_⟩
  intro hcont
  let u (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hu : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlimit : Tendsto (F ∘ u) atTop (𝓝 1) := by
    simpa only [hzero] using hcont.tendsto.comp hu
  have hvalues : (F ∘ u) = fun _ => (0 : ℝ) := by
    funext n
    have hn : u n ≠ 0 := by
      dsimp [u]
      positivity
    simp [Function.comp_apply, hF, hn]
  rw [hvalues] at hlimit
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hlimit)
