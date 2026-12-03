import OMAStatements.S_mo_76592

theorem OMA.solution : type_of% @OMA.S_mo_76592.main := by
  intro α _ S θ
  have h1 : ∀ i ∈ S, ‖Complex.exp (Complex.I * θ i) - 1‖ ≤ |θ i| := by
    intro i _
    simpa using Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ i)
  have h2 : ‖∑ i ∈ S, Complex.exp (Complex.I * θ i) - (S.card : ℂ)‖ ≤ ∑ i ∈ S, |θ i| := by
    have : ∑ i ∈ S, Complex.exp (Complex.I * θ i) - (S.card : ℂ)
        = ∑ i ∈ S, (Complex.exp (Complex.I * θ i) - 1) := by
      simp [Finset.sum_sub_distrib]
    rw [this]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum h1)
  have h3 := norm_sub_norm_le (S.card : ℂ) (∑ i ∈ S, Complex.exp (Complex.I * θ i))
  rw [norm_sub_rev] at h3
  have h4 : ‖(S.card : ℂ)‖ = (S.card : ℝ) := by simp
  linarith
