import OMAReductions.R_oeis_a059917_R1

-- Step oeis-a059917.R1.H1: hypothesis H1 of reduction oeis-a059917.R1
-- Explicit prime factors 257, 12289, 134382593, 59393, 790529 of a n for n = 7, ..., 11 (kernel remainder checks).

open OMA.S_oeis_a059917 in
theorem OMA.solution : OMA.R_oeis_a059917_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero (by decide +kernel) : 257 ∣ a 7) (by norm_num) (by decide +kernel)
  · exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero (by decide +kernel) : 12289 ∣ a 8) (by norm_num) (by decide +kernel)
  · exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero (by decide +kernel) : 134382593 ∣ a 9) (by norm_num) (by decide +kernel)
  · exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero (by decide +kernel) : 59393 ∣ a 10) (by norm_num) (by decide +kernel)
  · exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero (by decide +kernel) : 790529 ∣ a 11) (by norm_num) (by decide +kernel)
