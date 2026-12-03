import OMAStatements.S_arxiv_2302_09866

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_09866.main := by
  intro Ω _ μ _ X hm a b hb
  have h := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc hm hb
  have heq : ((nnnorm (b - a) / 2) ^ 2 : NNReal) = ⟨(b - a) ^ 2 / 4, by positivity⟩ := by
    ext
    change (↑(nnnorm (b - a)) / 2 : ℝ) ^ 2 = (b - a) ^ 2 / 4
    rw [coe_nnnorm, Real.norm_eq_abs, div_pow, sq_abs]
    ring
  rwa [heq] at h
