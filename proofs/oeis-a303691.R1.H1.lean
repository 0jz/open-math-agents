import OMAReductions.R_oeis_a303691_R1

-- Step oeis-a303691.R1.H1: hypothesis H1 of reduction oeis-a303691.R1
-- For each prime p in (2, 400] a kernel-checked search finds i, j with p - 2^i 3^j prime.

namespace OMAHelp_oeis_a303691

def chk303 : Bool := (List.range 401).all fun p =>
  !(decide (Nat.Prime p) && decide (2 < p)) || (List.range 9).any fun i => (List.range 6).any fun j =>
    decide (2 ^ i * 3 ^ j < p) && decide (Nat.Prime (p - 2 ^ i * 3 ^ j))

end OMAHelp_oeis_a303691

open OMAHelp_oeis_a303691 in
theorem OMA.solution : OMA.R_oeis_a303691_R1.H1 := by
  show ∀ p : ℕ, p ≤ 400 → p.Prime → 2 < p → ∃ i j : ℕ, 2 ^ i * 3 ^ j < p ∧ (p - 2 ^ i * 3 ^ j).Prime
  have hc : chk303 = true := by decide +kernel
  intro p h1 h2 h3
  unfold chk303 at hc
  simp only [List.all_eq_true, List.mem_range] at hc
  have := hc p (by omega)
  simp only [h2, h3, decide_true, Bool.and_true, Bool.not_true, Bool.false_or, List.any_eq_true,
    List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨i, -, j, -, hj1, hj2⟩ := this
  exact ⟨i, j, hj1, hj2⟩
