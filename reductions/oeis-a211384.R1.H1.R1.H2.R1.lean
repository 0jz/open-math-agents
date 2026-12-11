import OMAReductions.R_oeis_a211384_R1_H1_R1

-- Reduction oeis-a211384.R1.H1.R1.H2.R1 of step oeis-a211384.R1.H1.R1.H2
-- Credit: @woud420

namespace OMA.R_oeis_a211384_R1_H1_R1_H2_R1

open OMA.S_oeis_a211384
open OMA.R_oeis_a211384_R1_H1_R1

private theorem a2 : a 2 = 3 := by decide

/-- A proper divisor with a term divisible by 3 obstructs the next candidate. -/
theorem divisible_term_obstruction {n d : ℕ} (hodd : ¬ 2 ∣ n) (hlt : d < n)
    (hd : d ∣ n) (h3 : 3 ∣ a d) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ a (n / p) ∣ a (n - 1) + 1 := by
  obtain ⟨m, hm⟩ := hd
  have hm1 : m ≠ 1 := by
    intro heq
    rw [heq, mul_one] at hm
    omega
  obtain ⟨p, hp, t, ht⟩ := Nat.exists_prime_and_dvd hm1
  have heq : n = (d * t) * p := by rw [hm, ht]; ac_rfl
  have hp_n : p ∣ n := heq ▸ dvd_mul_left _ _
  have hnq : n / p = d * t := by rw [heq, Nat.mul_div_cancel _ hp.pos]
  have heven : 2 ∣ n - 1 := by omega
  have ha3 : 3 ∣ a (n - 1) := by rw [← a2]; exact term_dvd heven
  have hcofactor : 3 ∣ a (n / p) := by
    apply dvd_trans h3
    apply term_dvd
    rw [hnq]
    exact dvd_mul_right _ _
  refine ⟨p, hp, hp_n, ?_⟩
  intro h
  have hnxt : 3 ∣ a (n - 1) + 1 := dvd_trans hcofactor h
  have hm3 := Nat.mod_eq_zero_of_dvd ha3
  have hnxt3 := Nat.mod_eq_zero_of_dvd hnxt
  omega

set_option maxRecDepth 8192 in
private theorem a21 : a 21 = 156 := by decide

/-- In particular, every odd multiple of 21 beyond 21 is covered. -/
theorem divisible_by_21 {n : ℕ} (hn : 26 ≤ n) (hodd : ¬ 2 ∣ n) (h21 : 21 ∣ n) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ a (n / p) ∣ a (n - 1) + 1 := by
  exact divisible_term_obstruction hodd (by omega) h21 (by rw [a21]; decide)

/-- Odd indices with no factor of 3 and no proper divisor with a term divisible by 3. -/
def H1 : Prop := ∀ n : ℕ, 26 ≤ n → ¬ 2 ∣ n → ¬ IsPrimePow n → ¬ 3 ∣ n →
  (∀ d : ℕ, d < n → d ∣ n → ¬ 3 ∣ a d) →
  ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ a (n / p) ∣ a (n - 1) + 1

/-- Odd indices divisible by 3 with no proper divisor whose term is divisible by 3. -/
def H2 : Prop := ∀ n : ℕ, 26 ≤ n → ¬ 2 ∣ n → ¬ IsPrimePow n → 3 ∣ n →
  (∀ d : ℕ, d < n → d ∣ n → ¬ 3 ∣ a d) →
  ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ a (n / p) ∣ a (n - 1) + 1

theorem main : H1 → H2 → OMA.R_oeis_a211384_R1_H1_R1.H2 := by
  intro h1 h2 n hn hodd hpow
  by_cases hd : ∃ d : ℕ, d < n ∧ d ∣ n ∧ 3 ∣ a d
  · obtain ⟨d, hlt, hdvd, h3⟩ := hd
    exact divisible_term_obstruction hodd hlt hdvd h3
  · have hnone : ∀ d : ℕ, d < n → d ∣ n → ¬ 3 ∣ a d := by
      intro d hlt hdvd h3
      exact hd ⟨d, hlt, hdvd, h3⟩
    by_cases h3 : 3 ∣ n
    · exact h2 n hn hodd hpow h3 hnone
    · exact h1 n hn hodd hpow h3 hnone

end OMA.R_oeis_a211384_R1_H1_R1_H2_R1
