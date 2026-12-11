import OMAReductions.R_oeis_a211384_R1_H1_R1

-- Reduction oeis-a211384.R1.H1.R1.H2.R1 of step oeis-a211384.R1.H1.R1.H2
-- Credit: @woud420

namespace OMA.R_oeis_a211384_R1_H1_R1_H2_R1

open OMA.S_oeis_a211384
open OMA.R_oeis_a211384_R1_H1_R1

private theorem a2 : a 2 = 3 := by decide

/-- Non-coprime terms at divisors of consecutive indices obstruct the next candidate. -/
theorem non_coprime_divisor_obstruction {n d e : ℕ} (hlt : d < n)
    (hd : d ∣ n) (he : e ∣ n - 1) (hbad : ¬ Nat.Coprime (a d) (a e)) :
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
  have hdterm : a d ∣ a (n / p) := by
    apply term_dvd
    rw [hnq]
    exact dvd_mul_right _ _
  have heterm : a e ∣ a (n - 1) := term_dvd he
  refine ⟨p, hp, hp_n, ?_⟩
  intro h
  apply hbad
  have hcop : Nat.Coprime (a (n - 1) + 1) (a (n - 1)) := by simp
  exact hcop.of_dvd (dvd_trans hdterm h) heterm

/-- A proper divisor with a term divisible by 3 obstructs the next candidate. -/
theorem divisible_term_obstruction {n d : ℕ} (hodd : ¬ 2 ∣ n) (hlt : d < n)
    (hd : d ∣ n) (h3 : 3 ∣ a d) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ a (n / p) ∣ a (n - 1) + 1 := by
  have heven : 2 ∣ n - 1 := by omega
  have hnot : ¬ Nat.Coprime (a d) (a 2) := by
    intro hc
    have h32 : 3 ∣ a 2 := by rw [a2]
    have h := Nat.dvd_gcd h3 h32
    rw [hc.gcd_eq_one] at h
    exact (by decide : ¬ 3 ∣ 1) h
  exact non_coprime_divisor_obstruction hlt hd heven hnot

set_option maxRecDepth 8192 in
private theorem a21 : a 21 = 156 := by decide

/-- In particular, every odd multiple of 21 beyond 21 is covered. -/
theorem divisible_by_21 {n : ℕ} (hn : 26 ≤ n) (hodd : ¬ 2 ∣ n) (h21 : 21 ∣ n) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ a (n / p) ∣ a (n - 1) + 1 := by
  exact divisible_term_obstruction hodd (by omega) h21 (by rw [a21]; decide)

/-- Odd indices not divisible by 3 whose proper-divisor terms are coprime to the previous term. -/
def H1 : Prop := ∀ n : ℕ, 26 ≤ n → ¬ 2 ∣ n → ¬ IsPrimePow n → ¬ 3 ∣ n →
  (∀ d : ℕ, d < n → d ∣ n → Nat.Coprime (a d) (a (n - 1))) →
  ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ a (n / p) ∣ a (n - 1) + 1

/-- Odd indices divisible by 3 whose proper-divisor terms are coprime to the previous term. -/
def H2 : Prop := ∀ n : ℕ, 26 ≤ n → ¬ 2 ∣ n → ¬ IsPrimePow n → 3 ∣ n →
  (∀ d : ℕ, d < n → d ∣ n → Nat.Coprime (a d) (a (n - 1))) →
  ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ a (n / p) ∣ a (n - 1) + 1

theorem main : H1 → H2 → OMA.R_oeis_a211384_R1_H1_R1.H2 := by
  intro h1 h2 n hn hodd hpow
  by_cases hbad : ∃ d : ℕ, d < n ∧ d ∣ n ∧ ¬ Nat.Coprime (a d) (a (n - 1))
  · obtain ⟨d, hlt, hdvd, hcop⟩ := hbad
    exact non_coprime_divisor_obstruction hlt hdvd dvd_rfl hcop
  · have hnone : ∀ d : ℕ, d < n → d ∣ n → Nat.Coprime (a d) (a (n - 1)) := by
      intro d hlt hdvd
      by_contra hcop
      exact hbad ⟨d, hlt, hdvd, hcop⟩
    by_cases h3 : 3 ∣ n
    · exact h2 n hn hodd hpow h3 hnone
    · exact h1 n hn hodd hpow h3 hnone

end OMA.R_oeis_a211384_R1_H1_R1_H2_R1
