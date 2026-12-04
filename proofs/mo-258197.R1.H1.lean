import OMAReductions.R_mo_258197_R1
import Mathlib

-- Step mo-258197.R1.H1: for 2 <= n <= 100 the kernel finds two indices i giving primes n^2-n+1+2i. Checked in 20 kernel chunks.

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
theorem OMA.solution : OMA.R_mo_258197_R1.H1 := by
  have r0 : ∀ n < 0, (fun n => 2 ≤ n → ∃ i < n, ∃ j < n, i ≠ j ∧ isP (n ^ 2 - n + 1 + 2 * i) = true ∧ isP (n ^ 2 - n + 1 + 2 * j) = true) n := fun n h => absurd h (by omega)
  have r1 := ext_range ((fun n => 2 ≤ n → ∃ i < n, ∃ j < n, i ≠ j ∧ isP (n ^ 2 - n + 1 + 2 * i) = true ∧ isP (n ^ 2 - n + 1 + 2 * j) = true)) 0 35 r0 (by decide +kernel)
  have r2 := ext_range ((fun n => 2 ≤ n → ∃ i < n, ∃ j < n, i ≠ j ∧ isP (n ^ 2 - n + 1 + 2 * i) = true ∧ isP (n ^ 2 - n + 1 + 2 * j) = true)) 35 10 r1 (by decide +kernel)
  have r3 := ext_range ((fun n => 2 ≤ n → ∃ i < n, ∃ j < n, i ≠ j ∧ isP (n ^ 2 - n + 1 + 2 * i) = true ∧ isP (n ^ 2 - n + 1 + 2 * j) = true)) 45 7 r2 (by decide +kernel)
  have r4 := ext_range ((fun n => 2 ≤ n → ∃ i < n, ∃ j < n, i ≠ j ∧ isP (n ^ 2 - n + 1 + 2 * i) = true ∧ isP (n ^ 2 - n + 1 + 2 * j) = true)) 52 6 r3 (by decide +kernel)
  have r5 := ext_range ((fun n => 2 ≤ n → ∃ i < n, ∃ j < n, i ≠ j ∧ isP (n ^ 2 - n + 1 + 2 * i) = true ∧ isP (n ^ 2 - n + 1 + 2 * j) = true)) 58 5 r4 (by decide +kernel)
  have r6 := ext_range ((fun n => 2 ≤ n → ∃ i < n, ∃ j < n, i ≠ j ∧ isP (n ^ 2 - n + 1 + 2 * i) = true ∧ isP (n ^ 2 - n + 1 + 2 * j) = true)) 63 4 r5 (by decide +kernel)
  have r7 := ext_range ((fun n => 2 ≤ n → ∃ i < n, ∃ j < n, i ≠ j ∧ isP (n ^ 2 - n + 1 + 2 * i) = true ∧ isP (n ^ 2 - n + 1 + 2 * j) = true)) 67 4 r6 (by decide +kernel)
  have r8 := ext_range ((fun n => 2 ≤ n → ∃ i < n, ∃ j < n, i ≠ j ∧ isP (n ^ 2 - n + 1 + 2 * i) = true ∧ isP (n ^ 2 - n + 1 + 2 * j) = true)) 71 3 r7 (by decide +kernel)
  have r9 := ext_range ((fun n => 2 ≤ n → ∃ i < n, ∃ j < n, i ≠ j ∧ isP (n ^ 2 - n + 1 + 2 * i) = true ∧ isP (n ^ 2 - n + 1 + 2 * j) = true)) 74 3 r8 (by decide +kernel)
  have r10 := ext_range ((fun n => 2 ≤ n → ∃ i < n, ∃ j < n, i ≠ j ∧ isP (n ^ 2 - n + 1 + 2 * i) = true ∧ isP (n ^ 2 - n + 1 + 2 * j) = true)) 77 3 r9 (by decide +kernel)
  have r11 := ext_range ((fun n => 2 ≤ n → ∃ i < n, ∃ j < n, i ≠ j ∧ isP (n ^ 2 - n + 1 + 2 * i) = true ∧ isP (n ^ 2 - n + 1 + 2 * j) = true)) 80 3 r10 (by decide +kernel)
  have r12 := ext_range ((fun n => 2 ≤ n → ∃ i < n, ∃ j < n, i ≠ j ∧ isP (n ^ 2 - n + 1 + 2 * i) = true ∧ isP (n ^ 2 - n + 1 + 2 * j) = true)) 83 2 r11 (by decide +kernel)
  have r13 := ext_range ((fun n => 2 ≤ n → ∃ i < n, ∃ j < n, i ≠ j ∧ isP (n ^ 2 - n + 1 + 2 * i) = true ∧ isP (n ^ 2 - n + 1 + 2 * j) = true)) 85 2 r12 (by decide +kernel)
  have r14 := ext_range ((fun n => 2 ≤ n → ∃ i < n, ∃ j < n, i ≠ j ∧ isP (n ^ 2 - n + 1 + 2 * i) = true ∧ isP (n ^ 2 - n + 1 + 2 * j) = true)) 87 2 r13 (by decide +kernel)
  have r15 := ext_range ((fun n => 2 ≤ n → ∃ i < n, ∃ j < n, i ≠ j ∧ isP (n ^ 2 - n + 1 + 2 * i) = true ∧ isP (n ^ 2 - n + 1 + 2 * j) = true)) 89 2 r14 (by decide +kernel)
  have r16 := ext_range ((fun n => 2 ≤ n → ∃ i < n, ∃ j < n, i ≠ j ∧ isP (n ^ 2 - n + 1 + 2 * i) = true ∧ isP (n ^ 2 - n + 1 + 2 * j) = true)) 91 2 r15 (by decide +kernel)
  have r17 := ext_range ((fun n => 2 ≤ n → ∃ i < n, ∃ j < n, i ≠ j ∧ isP (n ^ 2 - n + 1 + 2 * i) = true ∧ isP (n ^ 2 - n + 1 + 2 * j) = true)) 93 2 r16 (by decide +kernel)
  have r18 := ext_range ((fun n => 2 ≤ n → ∃ i < n, ∃ j < n, i ≠ j ∧ isP (n ^ 2 - n + 1 + 2 * i) = true ∧ isP (n ^ 2 - n + 1 + 2 * j) = true)) 95 2 r17 (by decide +kernel)
  have r19 := ext_range ((fun n => 2 ≤ n → ∃ i < n, ∃ j < n, i ≠ j ∧ isP (n ^ 2 - n + 1 + 2 * i) = true ∧ isP (n ^ 2 - n + 1 + 2 * j) = true)) 97 2 r18 (by decide +kernel)
  have r20 := ext_range ((fun n => 2 ≤ n → ∃ i < n, ∃ j < n, i ≠ j ∧ isP (n ^ 2 - n + 1 + 2 * i) = true ∧ isP (n ^ 2 - n + 1 + 2 * j) = true)) 99 2 r19 (by decide +kernel)
  have key : ∀ n < 101, 2 ≤ n → ∃ i < n, ∃ j < n, i ≠ j ∧ isP (n ^ 2 - n + 1 + 2 * i) = true ∧ isP (n ^ 2 - n + 1 + 2 * j) = true := fun n hn => r20 n (by omega)
  intro n h2 hn
  obtain ⟨i, hi, j, hj, hij, a, b⟩ := key n (by omega) h2
  have : 1 < ((Finset.range n).filter fun i => (n ^ 2 - n + 1 + 2 * i).Prime).card :=
    Finset.one_lt_card.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, prime_of_isP a⟩,
      j, Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, prime_of_isP b⟩, hij⟩
  omega
