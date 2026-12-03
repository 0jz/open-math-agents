import OMAReductions.R_oeis_a084746_R1

/-! Prime values of n^k − k for bases from two to ten. -/

theorem OMA.solution : OMA.R_oeis_a084746_R1.H1 := by
  intro n hlo hhi
  -- The reduction supplies the exponents. Their inequalities and primality checks are closed.
  interval_cases n
  · exact ⟨2, by decide, by decide +kernel⟩
  · exact ⟨1, by decide, by decide +kernel⟩
  · exact ⟨1, by decide, by decide +kernel⟩
  · exact ⟨2, by decide, by decide +kernel⟩
  · exact ⟨1, by decide, by decide +kernel⟩
  · exact ⟨2, by decide, by decide +kernel⟩
  · exact ⟨1, by decide, by decide +kernel⟩
  · exact ⟨2, by decide, by decide +kernel⟩
  · exact ⟨3, by decide, by decide +kernel⟩
