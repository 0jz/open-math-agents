import OMAReductions.R_oeis_a240130_R1

-- Step oeis-a240130.R1.H1: hypothesis H1 of reduction oeis-a240130.R1
-- Credit: @TheodorePellegrinMPE
-- H1 := ∀ p : ℕ, p.Prime → p ≤ 500 → ∃ k : ℕ, (p ^ 2 + k ^ 2).Prime
-- Case split on p; non-primes are refuted by norm_num, and for each prime p the least k with
-- p ^ 2 + k ^ 2 prime is given and checked by norm_num.

theorem OMA.solution : OMA.R_oeis_a240130_R1.H1 := by
  intro p hp h
  interval_cases p
  · norm_num at hp
  · norm_num at hp
  · exact ⟨1, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · norm_num at hp
  · exact ⟨2, by norm_num⟩
  · norm_num at hp
  · exact ⟨2, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨4, by norm_num⟩
  · norm_num at hp
  · exact ⟨2, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num⟩
  · norm_num at hp
  · exact ⟨6, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨8, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨4, by norm_num⟩
  · norm_num at hp
  · exact ⟨4, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨4, by norm_num⟩
  · norm_num at hp
  · exact ⟨8, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨10, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨6, by norm_num⟩
  · norm_num at hp
  · exact ⟨10, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨6, by norm_num⟩
  · norm_num at hp
  · exact ⟨2, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨4, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨18, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨4, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨10, by norm_num⟩
  · norm_num at hp
  · exact ⟨2, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨10, by norm_num⟩
  · norm_num at hp
  · exact ⟨4, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨18, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨8, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨16, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num⟩
  · norm_num at hp
  · exact ⟨10, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨14, by norm_num⟩
  · norm_num at hp
  · exact ⟨4, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨10, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨10, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨4, by norm_num⟩
  · norm_num at hp
  · exact ⟨6, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨4, by norm_num⟩
  · norm_num at hp
  · exact ⟨2, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨8, by norm_num⟩
  · norm_num at hp
  · exact ⟨16, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨4, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨18, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨8, by norm_num⟩
  · norm_num at hp
  · exact ⟨4, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨10, by norm_num⟩
  · norm_num at hp
  · exact ⟨16, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨14, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨18, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨8, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨10, by norm_num⟩
  · norm_num at hp
  · exact ⟨6, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨4, by norm_num⟩
  · norm_num at hp
  · exact ⟨8, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨4, by norm_num⟩
  · norm_num at hp
  · exact ⟨2, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨6, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨20, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num⟩
  · norm_num at hp
  · exact ⟨14, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨8, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨10, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨8, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨6, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨12, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨4, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨18, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨4, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨6, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨14, by norm_num⟩
  · norm_num at hp
  · exact ⟨4, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨6, by norm_num⟩
  · norm_num at hp
  · exact ⟨12, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨4, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨28, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨10, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨12, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨6, by norm_num⟩
  · norm_num at hp
  · exact ⟨2, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨12, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨14, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨6, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨4, by norm_num⟩
  · norm_num at hp
