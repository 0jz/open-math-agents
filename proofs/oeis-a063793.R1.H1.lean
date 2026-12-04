import OMAReductions.R_oeis_a063793_R1
import Mathlib

-- Step oeis-a063793.R1.H1: for odd primes p <= 100 a prime gap of length p+1, from a table, checked by kernel trial division. Checked in 3 kernel chunks.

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

namespace OMAHelp_t63

/-- Table of the first prime starting a gap of length p + 1. -/
def T : List ℕ := [0, 0, 0, 7, 0, 23, 0, 89, 0, 0, 0, 199, 0, 113, 0, 0, 0, 523, 0, 887, 0, 0, 0, 1669, 0, 0, 0, 0, 0, 4297, 0, 5591, 0, 0, 0, 0, 0, 30593, 0, 0, 0, 16141, 0, 15683, 0, 0, 0, 28229, 0, 0, 0, 0, 0, 35617, 0, 0, 0, 0, 0, 43331, 0, 34061, 0, 0, 0, 0, 0, 134513, 0, 0, 0, 31397, 0, 404597, 0, 0, 0, 0, 0, 542603, 0, 0, 0, 461717, 0, 0, 0, 0, 0, 404851, 0, 0, 0, 0, 0, 0, 0, 604073, 0, 0, 0]

end OMAHelp_t63

open OMAHelp_np in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem OMA.solution : OMA.R_oeis_a063793_R1.H1 := by
  have r0 : ∀ n < 0, (fun p => isP p = true → p ≠ 2 → isP (OMAHelp_t63.T.getD p 0) = true ∧ isP (OMAHelp_t63.T.getD p 0 + p + 1) = true ∧ ∀ j < p + 1, 0 < j → isP (OMAHelp_t63.T.getD p 0 + j) = false) n := fun n h => absurd h (by omega)
  have c1 : ∀ i < 73, isP (0 + i) = true → (0 + i) ≠ 2 → isP (OMAHelp_t63.T.getD (0 + i) 0) = true ∧ isP (OMAHelp_t63.T.getD (0 + i) 0 + (0 + i) + 1) = true ∧ ∀ j < (0 + i) + 1, 0 < j → isP (OMAHelp_t63.T.getD (0 + i) 0 + j) = false := by decide +kernel
  have r1 := ext_range (fun p => isP p = true → p ≠ 2 → isP (OMAHelp_t63.T.getD p 0) = true ∧ isP (OMAHelp_t63.T.getD p 0 + p + 1) = true ∧ ∀ j < p + 1, 0 < j → isP (OMAHelp_t63.T.getD p 0 + j) = false) 0 73 r0 c1
  have c2 : ∀ i < 24, isP (73 + i) = true → (73 + i) ≠ 2 → isP (OMAHelp_t63.T.getD (73 + i) 0) = true ∧ isP (OMAHelp_t63.T.getD (73 + i) 0 + (73 + i) + 1) = true ∧ ∀ j < (73 + i) + 1, 0 < j → isP (OMAHelp_t63.T.getD (73 + i) 0 + j) = false := by decide +kernel
  have r2 := ext_range (fun p => isP p = true → p ≠ 2 → isP (OMAHelp_t63.T.getD p 0) = true ∧ isP (OMAHelp_t63.T.getD p 0 + p + 1) = true ∧ ∀ j < p + 1, 0 < j → isP (OMAHelp_t63.T.getD p 0 + j) = false) 73 24 r1 c2
  have c3 : ∀ i < 4, isP (97 + i) = true → (97 + i) ≠ 2 → isP (OMAHelp_t63.T.getD (97 + i) 0) = true ∧ isP (OMAHelp_t63.T.getD (97 + i) 0 + (97 + i) + 1) = true ∧ ∀ j < (97 + i) + 1, 0 < j → isP (OMAHelp_t63.T.getD (97 + i) 0 + j) = false := by decide +kernel
  have r3 := ext_range (fun p => isP p = true → p ≠ 2 → isP (OMAHelp_t63.T.getD p 0) = true ∧ isP (OMAHelp_t63.T.getD p 0 + p + 1) = true ∧ ∀ j < p + 1, 0 < j → isP (OMAHelp_t63.T.getD p 0 + j) = false) 97 4 r2 c3
  have key : ∀ p < 101, isP p = true → p ≠ 2 → isP (OMAHelp_t63.T.getD p 0) = true ∧ isP (OMAHelp_t63.T.getD p 0 + p + 1) = true ∧ ∀ j < p + 1, 0 < j → isP (OMAHelp_t63.T.getD p 0 + j) = false := fun n hn => r3 n (by omega)
  intro p hp hpp h2
  obtain ⟨a, b, c⟩ := key p (by omega) (isP_of_prime hpp) h2
  refine ⟨_, prime_of_isP a, prime_of_isP b, fun r hr1 hr2 hr => ?_⟩
  have := c (r - OMAHelp_t63.T.getD p 0) (by omega) (by omega)
  rw [show OMAHelp_t63.T.getD p 0 + (r - OMAHelp_t63.T.getD p 0) = r by omega, isP_of_prime hr] at this
  exact Bool.noConfusion this
