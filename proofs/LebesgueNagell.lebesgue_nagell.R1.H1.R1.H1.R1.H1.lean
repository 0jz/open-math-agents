import OMAReductions.R_LebesgueNagell_lebesgue_nagell_R1_H1_R1_H1_R1
import Mathlib

/-!
Step LebesgueNagell.lebesgue_nagell.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction
LebesgueNagell.lebesgue_nagell.R1.H1.R1.H1.R1.

The paired form of the binomial sum, `∑_{j ≤ m} (C(p, 2j) a^(p-2j) b^(2j) + C(p, 2j+1) a^(p-2j-1)
b^(2j+1)) 2^j` with `p = 2m + 1`, implies the single-sum form `∑_{k ≤ p} C(p, k) a^(p-k) b^k
2^(k/2)` for every odd prime `p`.

Proof. An odd prime is `p = 2m + 1` with `m ≥ 1`. Splitting the range `k < 2m + 2` into the pairs
`k = 2j, 2j + 1` for `j < m + 1` (induction on `m`), and using `2j / 2 = (2j + 1) / 2 = j` and
`(2m + 1) - (2j + 1) = 2m - 2j`, the single sum equals the paired sum term by term.
-/

namespace OMA.LebesgueNagellR1H1R1H1R1H1Proof

open Finset

/-- A sum over `range (2 * (m + 1))` is the sum of consecutive pairs. -/
theorem sum_pairs (f : ℕ → ℤ) (m : ℕ) :
    ∑ k ∈ range (2 * (m + 1)), f k = ∑ j ∈ range (m + 1), (f (2 * j) + f (2 * j + 1)) := by
  induction m with
  | zero => simp [sum_range_succ]
  | succ m ih =>
    rw [show 2 * (m + 1 + 1) = 2 * (m + 1) + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ (fun j => f (2 * j) + f (2 * j + 1)) (m + 1)]
    ring

end OMA.LebesgueNagellR1H1R1H1R1H1Proof

theorem OMA.solution :
    OMA.R_LebesgueNagell_lebesgue_nagell_R1_H1_R1_H1_R1.H1 := by
  intro h p hp hodd a b hsum
  obtain ⟨m, rfl⟩ := hodd
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; exact absurd hp (by norm_num)
    · exact h0
  apply h m hm hp a b
  rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring,
    OMA.LebesgueNagellR1H1R1H1R1H1Proof.sum_pairs] at hsum
  rw [← hsum]
  apply Finset.sum_congr rfl
  intro j _
  have e1 : 2 * j / 2 = j := by omega
  have e2 : (2 * j + 1) / 2 = j := by omega
  have e3 : 2 * m + 1 - (2 * j + 1) = 2 * m - 2 * j := by omega
  rw [e1, e2, e3]
  ring
