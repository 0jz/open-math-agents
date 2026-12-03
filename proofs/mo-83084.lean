import OMAStatements.S_mo_83084

theorem OMA.solution : type_of% @OMA.S_mo_83084.main := by
  intro a b c ha hc hb
  let d := Real.sqrt a * Real.sqrt c
  have hd : 0 < d := mul_pos (Real.sqrt_pos.mpr ha) (Real.sqrt_pos.mpr hc)
  have hd_sq : d ^ 2 = a * c := by
    dsimp only [d]
    rw [mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hc.le]
  have hb_sq : b ^ 2 ≤ d ^ 2 := by rwa [hd_sq]
  have hb_abs : |b| ≤ d := by
    simpa only [abs_of_pos hd] using sq_le_sq.mp hb_sq
  have hρ : |b / d| ≤ 1 := by
    rwa [abs_div, abs_of_pos hd, div_le_iff₀ hd, one_mul]
  have hρ_sq : (b / d) ^ 2 ≤ (1 : ℝ) ^ 2 :=
    sq_le_sq.mpr (by simpa only [abs_one] using hρ)
  exact ⟨hρ, sub_nonneg.mpr (by simpa only [one_pow] using hρ_sq)⟩
