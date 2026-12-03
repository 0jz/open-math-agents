import OMAStatements.S_arxiv_2105_02686

theorem OMA.solution : type_of% @OMA.S_arxiv_2105_02686.main := by
  intro f x₀ ν hx₀ hrec n hn hfn hfn1
  dsimp only
  have h1 := hrec n
  have h0 := hrec (n - 1)
  have hsub1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
  rw [hsub1, hcast] at h0
  have h0' : x₀ * (n : ℝ) * f n + ν * f (n - 1) = ((n : ℝ) - 1) * f (n - 1) := by
    linarith
  set D : ℝ := ((n : ℝ) + 1) * f (n + 1) * f (n - 1) - (n : ℝ) * f n ^ 2
  have hxD : x₀ * D = f n * f (n - 1) := by
    dsimp [D]
    linear_combination f (n - 1) * h1 - f n * h0'
  have hD : D ≠ 0 := by
    intro h0D
    rw [h0D, mul_zero] at hxD
    exact mul_ne_zero hfn hfn1 hxD.symm
  have hνD : ν * D = (((n : ℝ) ^ 2 - 1) * f (n + 1) * f (n - 1)) - (n : ℝ) ^ 2 * f n ^ 2 := by
    dsimp [D]
    linear_combination ((n : ℝ) + 1) * f (n + 1) * h0' - (n : ℝ) * f n * h1
  exact ⟨(eq_div_iff hD).mpr hxD, (eq_div_iff hD).mpr hνD⟩
