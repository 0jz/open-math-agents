import OMAReductions.R_MinimalPrime_base_seventeen_f19_family_minimal_prime_question_R1_H2_R1
import Mathlib

-- Step MinimalPrime.base_seventeen_f19_family_minimal_prime_question.R1.H2.R1.H1:
-- 16 * (17^0 + ... + 17^(m-1)) + 1 = 17^m, so both expressions are the same number.

namespace OMAHelp_mp17
lemma geom (m : ℕ) : 16 * (∑ i ∈ Finset.range m, 17 ^ i) + 1 = 17 ^ m := by
  induction m with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, pow_succ]; omega
end OMAHelp_mp17

theorem OMA.solution :
    OMA.R_MinimalPrime_base_seventeen_f19_family_minimal_prime_question_R1_H2_R1.H1 := by
  rintro ⟨t, ht⟩
  refine ⟨t, ?_⟩
  have h := OMAHelp_mp17.geom (6 * t + 3)
  have e : (4105 * 17 ^ (6 * t + 3) - 9) / 16
      = 256 * 17 ^ (6 * t + 3) + 9 * ∑ i ∈ Finset.range (6 * t + 3), 17 ^ i := by
    omega
  rw [e]
  exact ht
