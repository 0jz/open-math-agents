import OMAStatements.S_arxiv_2205_07144

theorem OMA.solution : type_of% @OMA.S_arxiv_2205_07144.main := by
  intro α ρ q₀ q₁ _ _ hρ0 hρ1 _ hq₀ hq1_lo _
  have hq1_nn : 0 ≤ q₁ := (mul_nonneg (Real.exp_pos (-α)).le hq₀).trans hq1_lo
  nlinarith
