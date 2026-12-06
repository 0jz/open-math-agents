import OMAReductions.R_OeisA114362_conjecture1_R1
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

theorem OMA.solution : OMA.R_OeisA114362_conjecture1_R1.H2 := by
  intro n hn
  have hk : n ≠ 0 := by omega
  refine ⟨(-1) ^ (n + 1) * (2 : ℚ) ^ (2 * n - 1) * bernoulli (2 * n) / ((2 * n).factorial : ℚ), ?_, ?_⟩
  · intro h0
    have hz := riemannZeta_two_mul_nat hk
    have hne : riemannZeta (2 * n : ℂ) ≠ 0 := by
      apply riemannZeta_ne_zero_of_one_lt_re
      have : ((2 * n : ℂ)).re = 2 * n := by simp
      rw [this]
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    apply hne
    rw [hz]
    have hc : ((((-1) ^ (n + 1) * (2 : ℚ) ^ (2 * n - 1) * bernoulli (2 * n) /
        ((2 * n).factorial : ℚ)) : ℚ) : ℂ) = 0 := by rw [h0]; simp
    push_cast at hc
    calc (-1) ^ (n + 1) * (2 : ℂ) ^ (2 * n - 1) * (Real.pi : ℂ) ^ (2 * n) * (bernoulli (2 * n) : ℂ)
          / ((2 * n).factorial : ℂ)
        = ((-1) ^ (n + 1) * (2 : ℂ) ^ (2 * n - 1) * (bernoulli (2 * n) : ℂ)
          / ((2 * n).factorial : ℂ)) * (Real.pi : ℂ) ^ (2 * n) := by ring
      _ = 0 := by rw [hc, zero_mul]
  · rw [riemannZeta_two_mul_nat hk]
    push_cast
    ring
