import OMAReductions.R_oeis_a068704_R1

-- Step oeis-a068704.R1.H1: hypothesis H1 of reduction oeis-a068704.R1
-- Explicit witnesses k = 1, 2, 1, 1, 2, 1, 1, 2, 2, 1 (primes 11, 421, 31, 41, 2551, 61, 71, 6481, 8191, 101).

open OMA.S_oeis_a068704 in
theorem OMA.solution : OMA.R_oeis_a068704_R1.H1 := by
  show ∀ n : ℕ, 1 ≤ n → n ≤ 10 → ∃ k : ℕ, 1 ≤ k ∧ Nat.Prime (powerConcat n k)
  intro n h1 h2
  interval_cases n
  · exact ⟨1, le_refl _, by decide +kernel⟩
  · exact ⟨2, by norm_num, by decide +kernel⟩
  · exact ⟨1, le_refl _, by decide +kernel⟩
  · exact ⟨1, le_refl _, by decide +kernel⟩
  · exact ⟨2, by norm_num, by decide +kernel⟩
  · exact ⟨1, le_refl _, by decide +kernel⟩
  · exact ⟨1, le_refl _, by decide +kernel⟩
  · exact ⟨2, by norm_num, by rw [show powerConcat 8 2 = 6481 by decide +kernel]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [show powerConcat 9 2 = 8191 by decide +kernel]; norm_num⟩
  · exact ⟨1, le_refl _, by decide +kernel⟩
