import OMAStatements.S_mo_118847

open MeasureTheory

namespace OMA.S_mo_118847

lemma spike_indicator_memLp (a : unitInterval) :
    MemLp ((Set.Iic a).indicator (fun _ => (1 : ℝ))) 2
      (volume : Measure unitInterval) := by
  have hs : MeasurableSet (Set.Iic a) := measurableSet_Iic
  exact memLp_indicator_const (μ := (volume : Measure unitInterval)) 2
    hs (1 : ℝ) (Or.inr (measure_ne_top volume _))

lemma spike_indicator_norm (a : unitInterval) :
    lpNorm ((Set.Iic a).indicator (fun _ : unitInterval => (1 : ℝ))) 2
      (volume : Measure unitInterval) = Real.sqrt (a : ℝ) := by
  have hs : MeasurableSet (Set.Iic a) := measurableSet_Iic
  rw [← toReal_eLpNorm, eLpNorm_indicator_const (μ := (volume : Measure unitInterval))
    (c := (1 : ℝ)) hs (by norm_num) (by simp : (2 : ENNReal) ≠ ⊤),
    unitInterval.volume_Iic, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal a.property.1, Real.sqrt_eq_rpow]
  all_goals first | exact (spike_indicator_memLp a).aestronglyMeasurable | norm_num

lemma small_spike (δ : ℝ) (hδ : 0 < δ) :
    ∃ v : ContinuousMap unitInterval ℝ, v 0 = 1 ∧
      lpNorm (fun x => v x) 2 (volume : Measure unitInterval) < δ := by
  let a : unitInterval := ⟨min 1 ((δ / 2) ^ 2), le_min zero_le_one (sq_nonneg _), min_le_left _ _⟩
  have ha : 0 < (a : ℝ) := lt_min zero_lt_one (by positivity)
  let v : ContinuousMap unitInterval ℝ :=
    ⟨fun x => max 0 (1 - (x : ℝ) / (a : ℝ)),
      continuous_const.max (continuous_const.sub (continuous_subtype_val.div_const _))⟩
  refine ⟨v, ?_, ?_⟩
  · change max 0 (1 - (0 : ℝ) / (a : ℝ)) = 1
    simp
  have hb : lpNorm (fun x => v x) 2 (volume : Measure unitInterval) ≤
      lpNorm ((Set.Iic a).indicator (fun _ : unitInterval => (1 : ℝ))) 2 volume := by
    apply lpNorm_mono_real (spike_indicator_memLp a)
    intro x
    change ‖max 0 (1 - (x : ℝ) / (a : ℝ))‖ ≤ (Set.Iic a).indicator (fun _ => (1 : ℝ)) x
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    by_cases hx : x ∈ Set.Iic a
    · rw [Set.indicator_of_mem hx]
      exact max_le zero_le_one (sub_le_self _ (div_nonneg x.property.1 ha.le))
    · have hx' : (a : ℝ) ≤ (x : ℝ) := (lt_of_not_ge hx).le
      have hvx : max 0 (1 - (x : ℝ) / (a : ℝ)) ≤ 0 :=
        max_le le_rfl (sub_nonpos.mpr ((le_div_iff₀ ha).2 (by simpa using hx')))
      simpa [Set.indicator, Set.piecewise, hx] using hvx
  rw [spike_indicator_norm] at hb
  have hc : (a : ℝ) ≤ (δ / 2)^2 := min_le_right _ _
  have he := Real.sqrt_le_sqrt hc
  rw [Real.sqrt_sq (by positivity : 0 ≤ δ / 2)] at he
  linarith

lemma terminal_spike (h : (0 : ℝ) < 1) (v : ContinuousMap unitInterval ℝ)
    (hv : v 0 = 1) :
    lpNorm (fun x => solutionSlice 1 h v ⟨1, ⟨h.le, le_rfl⟩⟩ x -
      solutionSlice 1 h 0 ⟨1, ⟨h.le, le_rfl⟩⟩ x) 2
      (volume : Measure unitInterval) = 1 := by
  have hf : (fun x => solutionSlice 1 h v ⟨1, ⟨h.le, le_rfl⟩⟩ x -
      solutionSlice 1 h 0 ⟨1, ⟨h.le, le_rfl⟩⟩ x) = (fun _ => (1 : ℝ)) := by
    funext x
    simp [solutionSlice, hv]
  rw [hf, lpNorm_const' (by norm_num) (by simp : (2 : ENNReal) ≠ ⊤)]
  simp [Measure.real]

end OMA.S_mo_118847

open OMA.S_mo_118847

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_118847.main) := by
  intro H
  have h : (0 : ℝ) < 1 := zero_lt_one
  obtain ⟨δ, hδ, hd⟩ := H 1 h 0 1 h
  obtain ⟨v, hv, hsmall⟩ := small_spike δ hδ
  have hbad := hd v (by simpa using hsmall) ⟨1, ⟨h.le, le_rfl⟩⟩
  rw [terminal_spike h v hv] at hbad
  exact (lt_irrefl _ hbad)
