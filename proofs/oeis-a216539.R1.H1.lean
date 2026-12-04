import OMAReductions.R_oeis_a216539_R1

-- Step oeis-a216539.R1.H1: hypothesis H1 of reduction oeis-a216539.R1
-- 37 is prime, and for no difference d > 0 are 37 - d and 37 - 2d both prime.

open OMA.S_oeis_a216539 in
theorem OMA.solution : OMA.R_oeis_a216539_R1.H1 := by
  show 37 ∈ NoAPPrimes 3
  refine ⟨by norm_num, ?_⟩
  rintro ⟨d, hd, h⟩
  have h1 := h 1 (by norm_num)
  have h2 := h 2 (by norm_num)
  have hd' : d ≤ 18 := by
    by_contra hc
    have : 37 - d * 2 = 0 := by omega
    rw [this] at h2; exact Nat.not_prime_zero h2
  interval_cases d <;> revert h1 h2 <;> norm_num
