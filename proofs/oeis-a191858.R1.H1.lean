import OMAReductions.R_oeis_a191858_R1
import Mathlib

-- Step oeis-a191858.R1.H1: for each m <= 1000 the kernel finds a prime m^2+1+k with k < 2m (trial division up to the square root, in chunks).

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
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a191858_R1.H1 := by
  have r0 : ∀ n < 0, (fun n => 0 < n → ∃ k < 2 * n, isP (n ^ 2 + 1 + k) = true) n := fun n h => absurd h (by omega)
  have r1 := ext_range ((fun n => 0 < n → ∃ k < 2 * n, isP (n ^ 2 + 1 + k) = true)) 0 166 r0 (by decide +kernel)
  have r2 := ext_range ((fun n => 0 < n → ∃ k < 2 * n, isP (n ^ 2 + 1 + k) = true)) 166 73 r1 (by decide +kernel)
  have r3 := ext_range ((fun n => 0 < n → ∃ k < 2 * n, isP (n ^ 2 + 1 + k) = true)) 239 53 r2 (by decide +kernel)
  have r4 := ext_range ((fun n => 0 < n → ∃ k < 2 * n, isP (n ^ 2 + 1 + k) = true)) 292 45 r3 (by decide +kernel)
  have r5 := ext_range ((fun n => 0 < n → ∃ k < 2 * n, isP (n ^ 2 + 1 + k) = true)) 337 40 r4 (by decide +kernel)
  have r6 := ext_range ((fun n => 0 < n → ∃ k < 2 * n, isP (n ^ 2 + 1 + k) = true)) 377 36 r5 (by decide +kernel)
  have r7 := ext_range ((fun n => 0 < n → ∃ k < 2 * n, isP (n ^ 2 + 1 + k) = true)) 413 37 r6 (by decide +kernel)
  have r8 := ext_range ((fun n => 0 < n → ∃ k < 2 * n, isP (n ^ 2 + 1 + k) = true)) 450 32 r7 (by decide +kernel)
  have r9 := ext_range ((fun n => 0 < n → ∃ k < 2 * n, isP (n ^ 2 + 1 + k) = true)) 482 32 r8 (by decide +kernel)
  have r10 := ext_range ((fun n => 0 < n → ∃ k < 2 * n, isP (n ^ 2 + 1 + k) = true)) 514 26 r9 (by decide +kernel)
  have r11 := ext_range ((fun n => 0 < n → ∃ k < 2 * n, isP (n ^ 2 + 1 + k) = true)) 540 25 r10 (by decide +kernel)
  have r12 := ext_range ((fun n => 0 < n → ∃ k < 2 * n, isP (n ^ 2 + 1 + k) = true)) 565 25 r11 (by decide +kernel)
  have r13 := ext_range ((fun n => 0 < n → ∃ k < 2 * n, isP (n ^ 2 + 1 + k) = true)) 590 23 r12 (by decide +kernel)
  have r14 := ext_range ((fun n => 0 < n → ∃ k < 2 * n, isP (n ^ 2 + 1 + k) = true)) 613 25 r13 (by decide +kernel)
  have r15 := ext_range ((fun n => 0 < n → ∃ k < 2 * n, isP (n ^ 2 + 1 + k) = true)) 638 21 r14 (by decide +kernel)
  have r16 := ext_range ((fun n => 0 < n → ∃ k < 2 * n, isP (n ^ 2 + 1 + k) = true)) 659 24 r15 (by decide +kernel)
  have r17 := ext_range ((fun n => 0 < n → ∃ k < 2 * n, isP (n ^ 2 + 1 + k) = true)) 683 21 r16 (by decide +kernel)
  have r18 := ext_range ((fun n => 0 < n → ∃ k < 2 * n, isP (n ^ 2 + 1 + k) = true)) 704 21 r17 (by decide +kernel)
  have r19 := ext_range ((fun n => 0 < n → ∃ k < 2 * n, isP (n ^ 2 + 1 + k) = true)) 725 21 r18 (by decide +kernel)
  have r20 := ext_range ((fun n => 0 < n → ∃ k < 2 * n, isP (n ^ 2 + 1 + k) = true)) 746 19 r19 (by decide +kernel)
  have r21 := ext_range ((fun n => 0 < n → ∃ k < 2 * n, isP (n ^ 2 + 1 + k) = true)) 765 19 r20 (by decide +kernel)
  have r22 := ext_range ((fun n => 0 < n → ∃ k < 2 * n, isP (n ^ 2 + 1 + k) = true)) 784 18 r21 (by decide +kernel)
  have r23 := ext_range ((fun n => 0 < n → ∃ k < 2 * n, isP (n ^ 2 + 1 + k) = true)) 802 18 r22 (by decide +kernel)
  have r24 := ext_range ((fun n => 0 < n → ∃ k < 2 * n, isP (n ^ 2 + 1 + k) = true)) 820 16 r23 (by decide +kernel)
  have r25 := ext_range ((fun n => 0 < n → ∃ k < 2 * n, isP (n ^ 2 + 1 + k) = true)) 836 17 r24 (by decide +kernel)
  have r26 := ext_range ((fun n => 0 < n → ∃ k < 2 * n, isP (n ^ 2 + 1 + k) = true)) 853 19 r25 (by decide +kernel)
  have r27 := ext_range ((fun n => 0 < n → ∃ k < 2 * n, isP (n ^ 2 + 1 + k) = true)) 872 13 r26 (by decide +kernel)
  have r28 := ext_range ((fun n => 0 < n → ∃ k < 2 * n, isP (n ^ 2 + 1 + k) = true)) 885 15 r27 (by decide +kernel)
  have r29 := ext_range ((fun n => 0 < n → ∃ k < 2 * n, isP (n ^ 2 + 1 + k) = true)) 900 15 r28 (by decide +kernel)
  have r30 := ext_range ((fun n => 0 < n → ∃ k < 2 * n, isP (n ^ 2 + 1 + k) = true)) 915 15 r29 (by decide +kernel)
  have r31 := ext_range ((fun n => 0 < n → ∃ k < 2 * n, isP (n ^ 2 + 1 + k) = true)) 930 17 r30 (by decide +kernel)
  have r32 := ext_range ((fun n => 0 < n → ∃ k < 2 * n, isP (n ^ 2 + 1 + k) = true)) 947 17 r31 (by decide +kernel)
  have r33 := ext_range ((fun n => 0 < n → ∃ k < 2 * n, isP (n ^ 2 + 1 + k) = true)) 964 17 r32 (by decide +kernel)
  have r34 := ext_range ((fun n => 0 < n → ∃ k < 2 * n, isP (n ^ 2 + 1 + k) = true)) 981 17 r33 (by decide +kernel)
  have r35 := ext_range ((fun n => 0 < n → ∃ k < 2 * n, isP (n ^ 2 + 1 + k) = true)) 998 3 r34 (by decide +kernel)
  have key : ∀ n < 1001, 0 < n → ∃ k < 2 * n, isP (n ^ 2 + 1 + k) = true := fun n hn => r35 n (by omega)
  intro n h1 hn
  obtain ⟨k, hk, hp⟩ := key n (by omega) h1
  have e : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
  exact ⟨n ^ 2 + 1 + k, prime_of_isP hp, by omega, by omega⟩
