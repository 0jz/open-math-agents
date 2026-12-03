import OMAStatements.S_arxiv_2211_02778

theorem OMA.solution : type_of% @OMA.S_arxiv_2211_02778.main := by
  intro d A B p₁ p₂ _ hlt x₁ x₂ h₁ h₂
  have h1 := h₁ x₂
  have h2 := h₂ x₁
  nlinarith
