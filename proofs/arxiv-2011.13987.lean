import OMAStatements.S_arxiv_2011_13987

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_13987.main := by
  intro d₁ d₂ hd₂ J hJ
  let i₀ : Fin d₂ := ⟨0, hd₂⟩
  let μ : Fin d₂ → ℝ := fun i => if i = i₀ then 1 else 0
  have hμ : μ ≠ 0 := by
    intro h
    have h0 := congrFun h i₀
    simp [μ] at h0
  have hsum : Finset.sum Finset.univ (fun i : Fin d₂ => μ i ^ 2) = 1 := by
    rw [Finset.sum_eq_single i₀]
    · simp [μ]
    · intro b _ hb
      simp [μ, hb]
    · intro h
      exact absurd (Finset.mem_univ i₀) h
  have hsq : J μ * J μ = (-1 : Matrix (Fin d₁) (Fin d₁) ℝ) := by
    have h := hJ μ hμ
    rw [hsum, neg_smul, one_smul] at h
    exact h
  have hdet : (J μ).det * (J μ).det = (-1 : ℝ) ^ d₁ := by
    have h := congrArg Matrix.det hsq
    rw [Matrix.det_mul, Matrix.det_neg, Matrix.det_one, Fintype.card_fin, mul_one] at h
    exact h
  by_contra hnot
  have hodd : Odd d₁ := Nat.not_even_iff_odd.mp hnot
  rw [hodd.neg_one_pow] at hdet
  nlinarith [mul_self_nonneg (J μ).det]
