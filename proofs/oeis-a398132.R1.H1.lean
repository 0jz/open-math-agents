import OMAReductions.R_oeis_a398132_R1

-- Step oeis-a398132.R1.H1: hypothesis H1 of reduction oeis-a398132.R1
-- Kernel-checked Boolean search: for each prime n in (3, 400] some prime p < n has 2n - p prime.

namespace OMAHelp_a398132

def chk398 : Bool := (List.range 401).all fun n =>
  !(decide (Nat.Prime n) && decide (3 < n)) || (List.range n).any fun p =>
    decide (Nat.Prime p) && decide (Nat.Prime (2 * n - p))

end OMAHelp_a398132

open OMAHelp_a398132 in
theorem OMA.solution : OMA.R_oeis_a398132_R1.H1 := by
  show ∀ n : ℕ, n ≤ 400 → n.Prime → 3 < n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < n ∧ n < q ∧
    p + q = 2 * n
  have hc : chk398 = true := by decide +kernel
  intro n h1 h2 h3
  unfold chk398 at hc
  simp only [List.all_eq_true, List.mem_range] at hc
  have := hc n (by omega)
  simp only [h2, h3, decide_true, Bool.and_true, Bool.not_true, Bool.false_or, List.any_eq_true,
    List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨p, hp, hp1, hp2⟩ := this
  exact ⟨p, 2 * n - p, hp1, hp2, hp, by omega, by omega⟩
