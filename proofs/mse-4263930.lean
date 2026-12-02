import OMAStatements.S_mse_4263930

theorem OMA.solution : type_of% @OMA.S_mse_4263930.main := by
  intro m t r ht hm
  have h2 : (0 : ℤ) < 2 ^ r := by positivity
  rcases le_total ((2 : ℤ) ^ r) t with hle | hle
  · rw [min_eq_left hle, max_eq_right hle] at hm
    rw [min_eq_left hle, abs_of_nonpos (by omega)]
    nlinarith
  · rw [min_eq_right hle, max_eq_left hle] at hm
    rw [min_eq_right hle, abs_of_nonneg (by omega)]
    nlinarith
