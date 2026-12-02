import OMAStatements.S_mo_148548

open scoped NNReal ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_148548.main := by
  intro d scale a hd hs ha0 hR
  have hrad : 1 ≤ (FormalMultilinearSeries.ofScalars ℂ (OMA.S_mo_148548.lagged d scale a)).radius := by
    apply ENNReal.le_of_forall_nnreal_lt
    intro r hr
    have hr1' : (r:ℝ) < 1 := NNReal.coe_lt_one.mpr (ENNReal.coe_lt_one_iff.mp hr)
    let s : ℝ≥0 := ⟨(1 + (r:ℝ)) / 2, by positivity⟩
    have hsR : ((s:ℝ≥0) : ℝ) = (1 + r) / 2 := rfl
    have hs1 : (s:ℝ) ≤ 1 := by rw [hsR]; linarith
    have hs_lt : (s:ℝ≥0∞) < (FormalMultilinearSeries.ofScalars ℂ a).radius := by
      refine lt_of_lt_of_le (ENNReal.coe_lt_one_iff.mpr ?_) hR
      rw [← NNReal.coe_lt_coe, hsR, NNReal.coe_one]
      linarith
    obtain ⟨C, hCpos, hC⟩ := (FormalMultilinearSeries.ofScalars ℂ a).norm_mul_pow_le_of_lt_radius hs_lt
    simp only [FormalMultilinearSeries.ofScalars_norm] at hC
    have hC0 : 0 ≤ C := hCpos.le
    refine FormalMultilinearSeries.le_radius_of_bound _ (scale ^ d * C ^ 2) (fun k => ?_)
    rw [FormalMultilinearSeries.ofScalars_norm]
    unfold OMA.S_mo_148548.lagged
    split_ifs with hk
    · rw [norm_mul, norm_mul, norm_star, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs.le]
      have h1 := hC k
      have h2 := hC (k - d)
      have hrs : (r:ℝ) ^ k ≤ (s:ℝ) ^ k * (s:ℝ) ^ (k - d) := by
        have e1 : (r:ℝ) ≤ (s:ℝ) ^ 2 := by rw [hsR]; nlinarith [sq_nonneg (1 - (r:ℝ))]
        have e2 : (s:ℝ) ^ k ≤ (s:ℝ) ^ (k - d) :=
          pow_le_pow_of_le_one (by positivity) hs1 (Nat.sub_le k d)
        calc (r:ℝ) ^ k ≤ ((s:ℝ) ^ 2) ^ k := pow_le_pow_left₀ r.2 e1 k
          _ = (s:ℝ) ^ k * (s:ℝ) ^ k := by ring
          _ ≤ (s:ℝ) ^ k * (s:ℝ) ^ (k - d) := mul_le_mul_of_nonneg_left e2 (by positivity)
      calc scale ^ d * ‖a k‖ * ‖a (k - d)‖ * (r:ℝ) ^ k
          ≤ scale ^ d * ‖a k‖ * ‖a (k - d)‖ * ((s:ℝ) ^ k * (s:ℝ) ^ (k - d)) :=
            mul_le_mul_of_nonneg_left hrs (by positivity)
        _ = scale ^ d * ((‖a k‖ * (s:ℝ) ^ k) * (‖a (k - d)‖ * (s:ℝ) ^ (k - d))) := by ring
        _ ≤ scale ^ d * (C * C) :=
            mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity) hC0) (by positivity)
        _ = scale ^ d * C ^ 2 := by ring
    · simp only [norm_zero, zero_mul]
      positivity
  refine ⟨hrad, ?_⟩
  have hpos : 0 < (FormalMultilinearSeries.ofScalars ℂ (OMA.S_mo_148548.lagged d scale a)).radius :=
    lt_of_lt_of_le zero_lt_one hrad
  have hb := ((FormalMultilinearSeries.ofScalars ℂ
    (OMA.S_mo_148548.lagged d scale a)).hasFPowerSeriesOnBall hpos).mono zero_lt_one hrad
  exact hb.analyticOnNhd
