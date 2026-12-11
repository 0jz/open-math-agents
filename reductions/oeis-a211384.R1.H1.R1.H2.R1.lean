import OMAReductions.R_oeis_a211384_R1_H1_R1

-- Reduction oeis-a211384.R1.H1.R1.H2.R1 of step oeis-a211384.R1.H1.R1.H2
-- Credit: @woud420

namespace OMA.R_oeis_a211384_R1_H1_R1_H2_R1

open OMA.S_oeis_a211384
open OMA.R_oeis_a211384_R1_H1_R1

set_option maxRecDepth 8192 in
private theorem a21 : a 21 = 156 := by decide

private theorem a2 : a 2 = 3 := by decide

/-- The term at index 21 forces a factor of 3 in a prime cofactor term. -/
theorem divisible_by_21 {n : ℕ} (hn : 26 ≤ n) (hodd : ¬ 2 ∣ n) (h21 : 21 ∣ n) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ a (n / p) ∣ a (n - 1) + 1 := by
  obtain ⟨m, hm⟩ := h21
  have hm1 : m ≠ 1 := by
    intro heq
    rw [heq, mul_one] at hm
    omega
  obtain ⟨p, hp, t, ht⟩ := Nat.exists_prime_and_dvd hm1
  have heq : n = (21 * t) * p := by rw [hm, ht]; simp [Nat.mul_assoc, Nat.mul_comm]
  have hp_n : p ∣ n := heq ▸ dvd_mul_left _ _
  have hnq : n / p = 21 * t := by rw [heq, Nat.mul_div_cancel _ hp.pos]
  have heven : 2 ∣ n - 1 := by omega
  have ha3 : 3 ∣ a (n - 1) := by rw [← a2]; exact term_dvd heven
  have hcofactor : 3 ∣ a (n / p) := by
    apply dvd_trans (show 3 ∣ a 21 by rw [a21]; decide)
    apply term_dvd
    rw [hnq]
    exact dvd_mul_right _ _
  refine ⟨p, hp, hp_n, ?_⟩
  intro hd
  have hnxt : 3 ∣ a (n - 1) + 1 := dvd_trans hcofactor hd
  have hm3 := Nat.mod_eq_zero_of_dvd ha3
  have hnxt3 := Nat.mod_eq_zero_of_dvd hnxt
  omega

/-- Odd indices with no factor of 3. -/
def H1 : Prop := ∀ n : ℕ, 26 ≤ n → ¬ 2 ∣ n → ¬ IsPrimePow n → ¬ 3 ∣ n →
  ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ a (n / p) ∣ a (n - 1) + 1

/-- Odd indices divisible by 3 but not by 21. -/
def H2 : Prop := ∀ n : ℕ, 26 ≤ n → ¬ 2 ∣ n → ¬ IsPrimePow n → 3 ∣ n → ¬ 21 ∣ n →
  ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ a (n / p) ∣ a (n - 1) + 1

theorem main : H1 → H2 → OMA.R_oeis_a211384_R1_H1_R1.H2 := by
  intro h1 h2 n hn hodd hpow
  by_cases h21 : 21 ∣ n
  · exact divisible_by_21 hn hodd h21
  · by_cases h3 : 3 ∣ n
    · exact h2 n hn hodd hpow h3 h21
    · exact h1 n hn hodd hpow h3

end OMA.R_oeis_a211384_R1_H1_R1_H2_R1
