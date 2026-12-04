import OMAReductions.R_oeis_a214496_R1

-- Step oeis-a214496.R1.H1: hypothesis H1 of reduction oeis-a214496.R1
-- Explicit witnesses k = 1, 3, 3, 7, 21, 29, 113, 31 giving twin primes.

theorem OMA.solution : OMA.R_oeis_a214496_R1.H1 := by
  show ∀ n : ℕ, n ≤ 8 → (0 < n → ∃ k : ℕ, 0 < k ∧ Nat.Prime ((3 ^ n + k) * 3 ^ n - 1) ∧
    Nat.Prime ((3 ^ n + k) * 3 ^ n + 1))
  intro n h1 h2
  interval_cases n
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨113, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
