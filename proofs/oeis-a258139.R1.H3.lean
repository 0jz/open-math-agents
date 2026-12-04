import OMAReductions.R_oeis_a258139_R1
import Mathlib

-- Step oeis-a258139.R1.H3: for the eight exceptional k, every p with p^2 <= 6k+2 is below 157,
-- and for each prime p the number 6k+2-p^2 has a divisor below 157 (checked by the kernel).

namespace OMAHelp_a258139
def pc (B n : ℕ) : Bool := decide (2 ≤ n ∧ ∀ m < B, 2 ≤ m → m < n → n % m ≠ 0)
lemma pc_of_prime {B n : ℕ} (h : n.Prime) : pc B n = true := by
  simp only [pc, decide_eq_true_eq]
  refine ⟨h.two_le, fun m _ hm2 hmn hmod => ?_⟩
  rcases h.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h' | h' <;> omega
end OMAHelp_a258139

open OMAHelp_a258139 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a258139_R1.H3 := by
  have key : ∀ k ∈ [0, 1, 12, 28, 102, 117, 168, 4079], ∀ p < 157, p ^ 2 ≤ 6 * k + 2 →
      p.Prime → pc 157 (6 * k + 2 - p ^ 2) = false := by
    decide +kernel
  intro k hk ⟨p, q, hp, hq, he⟩
  have hk' : k ∈ [0, 1, 12, 28, 102, 117, 168, 4079] := by simpa using hk
  have hk4 : k ≤ 4079 := by simp at hk; omega
  have hp2 : p ^ 2 ≤ 6 * k + 2 := by omega
  have hp157 : p < 157 := by
    by_contra hc
    have : 157 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have := key k hk' p hp157 hp2 hp
  rw [show 6 * k + 2 - p ^ 2 = q by omega, pc_of_prime hq] at this
  exact Bool.noConfusion this
