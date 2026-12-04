import OMAReductions.R_oeis_a124129_R2
import Mathlib

-- Step oeis-a124129.R2.H1: for primes 113 < p <= 10000 the next prime q satisfies (q-p)^2 < p (kernel search). Checked in 16 kernel chunks.

namespace OMAHelp_np
def noDiv (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | f + 1, m => if n < m * m then true else if n % m = 0 then false else noDiv n f (m + 1)
lemma noDiv_spec (n : ℕ) : ∀ f m, noDiv n f m = true → n < (m + f) * (m + f) →
    ∀ d, m ≤ d → d * d ≤ n → ¬ d ∣ n := by
  intro f
  induction f with
  | zero =>
    intro m _ h d hd hdd _
    have : m * m ≤ d * d := Nat.mul_le_mul hd hd
    simp at h
    omega
  | succ f ih =>
    intro m hnd h d hd hdd hdvd
    simp only [noDiv] at hnd
    by_cases h1 : n < m * m
    · have : m * m ≤ d * d := Nat.mul_le_mul hd hd
      omega
    · rw [if_neg h1] at hnd
      by_cases h2 : n % m = 0
      · rw [if_pos h2] at hnd; exact Bool.noConfusion hnd
      · rw [if_neg h2] at hnd
        rcases Nat.eq_or_lt_of_le hd with h3 | h3
        · subst h3; exact h2 (Nat.mod_eq_zero_of_dvd hdvd)
        · exact ih (m + 1) hnd (by rw [show m + 1 + f = m + (f + 1) by omega]; exact h) d h3 hdd hdvd
def isP (n : ℕ) : Bool := decide (2 ≤ n) && noDiv n n 2
lemma prime_of_isP {n : ℕ} (h : isP n = true) : n.Prime := by
  simp only [isP, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, h⟩ := h
  by_contra hp
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  have hpr := Nat.minFac_prime (show n ≠ 1 by omega)
  refine noDiv_spec n n 2 h (by nlinarith) n.minFac hpr.two_le (by rw [← sq]; exact hsq) (Nat.minFac_dvd n)
lemma noDiv_of_prime {n : ℕ} (hp : n.Prime) : ∀ f m, 2 ≤ m → noDiv n f m = true := by
  intro f
  induction f with
  | zero => intro m _; rfl
  | succ f ih =>
    intro m hm
    simp only [noDiv]
    by_cases h1 : n < m * m
    · rw [if_pos h1]
    · rw [if_neg h1]
      by_cases h2 : n % m = 0
      · exfalso
        have hmn : m < n := by nlinarith
        rcases hp.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero h2) with h | h <;> omega
      · rw [if_neg h2]; exact ih (m + 1) (by omega)
lemma isP_of_prime {n : ℕ} (hp : n.Prime) : isP n = true := by
  simp only [isP, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hp.two_le, noDiv_of_prime hp n 2 le_rfl⟩
lemma prime_iff_isP (n : ℕ) : n.Prime ↔ isP n = true := ⟨isP_of_prime, prime_of_isP⟩
end OMAHelp_np
namespace OMAHelp_np
lemma ext_range (Q : ℕ → Prop) (a C : ℕ) (h1 : ∀ n < a, Q n) (h2 : ∀ i < C, Q (a + i)) :
    ∀ n < a + C, Q n := by
  intro n hn
  by_cases h : n < a
  · exact h1 n h
  · have := h2 (n - a) (by omega)
    rwa [show a + (n - a) = n by omega] at this
end OMAHelp_np

open OMAHelp_np in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a124129_R2.H1 := by
  have r0 : ∀ n < 0, (fun p => 113 < p → isP p = true → ∃ d < 100, (d + 1) ^ 2 < p ∧ isP (p + 1 + d) = true) n := fun n h => absurd h (by omega)
  have r1 := ext_range ((fun p => 113 < p → isP p = true → ∃ d < 100, (d + 1) ^ 2 < p ∧ isP (p + 1 + d) = true)) 0 1091 r0 (by decide +kernel)
  have r2 := ext_range ((fun p => 113 < p → isP p = true → ∃ d < 100, (d + 1) ^ 2 < p ∧ isP (p + 1 + d) = true)) 1091 816 r1 (by decide +kernel)
  have r3 := ext_range ((fun p => 113 < p → isP p = true → ∃ d < 100, (d + 1) ^ 2 < p ∧ isP (p + 1 + d) = true)) 1907 746 r2 (by decide +kernel)
  have r4 := ext_range ((fun p => 113 < p → isP p = true → ∃ d < 100, (d + 1) ^ 2 < p ∧ isP (p + 1 + d) = true)) 2653 684 r3 (by decide +kernel)
  have r5 := ext_range ((fun p => 113 < p → isP p = true → ∃ d < 100, (d + 1) ^ 2 < p ∧ isP (p + 1 + d) = true)) 3337 652 r4 (by decide +kernel)
  have r6 := ext_range ((fun p => 113 < p → isP p = true → ∃ d < 100, (d + 1) ^ 2 < p ∧ isP (p + 1 + d) = true)) 3989 632 r5 (by decide +kernel)
  have r7 := ext_range ((fun p => 113 < p → isP p = true → ∃ d < 100, (d + 1) ^ 2 < p ∧ isP (p + 1 + d) = true)) 4621 606 r6 (by decide +kernel)
  have r8 := ext_range ((fun p => 113 < p → isP p = true → ∃ d < 100, (d + 1) ^ 2 < p ∧ isP (p + 1 + d) = true)) 5227 580 r7 (by decide +kernel)
  have r9 := ext_range ((fun p => 113 < p → isP p = true → ∃ d < 100, (d + 1) ^ 2 < p ∧ isP (p + 1 + d) = true)) 5807 554 r8 (by decide +kernel)
  have r10 := ext_range ((fun p => 113 < p → isP p = true → ∃ d < 100, (d + 1) ^ 2 < p ∧ isP (p + 1 + d) = true)) 6361 556 r9 (by decide +kernel)
  have r11 := ext_range ((fun p => 113 < p → isP p = true → ∃ d < 100, (d + 1) ^ 2 < p ∧ isP (p + 1 + d) = true)) 6917 570 r10 (by decide +kernel)
  have r12 := ext_range ((fun p => 113 < p → isP p = true → ∃ d < 100, (d + 1) ^ 2 < p ∧ isP (p + 1 + d) = true)) 7487 522 r11 (by decide +kernel)
  have r13 := ext_range ((fun p => 113 < p → isP p = true → ∃ d < 100, (d + 1) ^ 2 < p ∧ isP (p + 1 + d) = true)) 8009 530 r12 (by decide +kernel)
  have r14 := ext_range ((fun p => 113 < p → isP p = true → ∃ d < 100, (d + 1) ^ 2 < p ∧ isP (p + 1 + d) = true)) 8539 504 r13 (by decide +kernel)
  have r15 := ext_range ((fun p => 113 < p → isP p = true → ∃ d < 100, (d + 1) ^ 2 < p ∧ isP (p + 1 + d) = true)) 9043 496 r14 (by decide +kernel)
  have r16 := ext_range ((fun p => 113 < p → isP p = true → ∃ d < 100, (d + 1) ^ 2 < p ∧ isP (p + 1 + d) = true)) 9539 462 r15 (by decide +kernel)
  have key : ∀ p < 10001, 113 < p → isP p = true → ∃ d < 100, (d + 1) ^ 2 < p ∧ isP (p + 1 + d) = true := fun n hn => r16 n (by omega)
  intro p hp h113 hp10
  obtain ⟨d, -, a, b⟩ := key p (by omega) h113 (isP_of_prime hp)
  exact ⟨p + 1 + d, prime_of_isP b, by omega, by rw [show p + 1 + d - p = d + 1 by omega]; exact a⟩
