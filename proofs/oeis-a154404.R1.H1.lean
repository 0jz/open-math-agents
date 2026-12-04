import OMAReductions.R_oeis_a154404_R1
import Mathlib

-- Step oeis-a154404.R1.H1: for 4 < n <= 200 the kernel finds s < 13 and t < 7 with
-- n - F(s) - C(t) an odd prime, which gives an element of the counted set.

open OMA.S_oeis_a154404 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a154404_R1.H1 := by
  have key : ∀ n < 201, 4 < n → ∃ s < 13, ∃ t < 7, 2 ≤ s ∧ 1 ≤ t ∧
      Nat.fib s + catalan t ≤ n ∧ (n - Nat.fib s - catalan t).Prime ∧
      Odd (n - Nat.fib s - catalan t) := by
    decide +kernel
  intro n hn h4
  obtain ⟨s, hs, t, ht, hs2, ht1, hle, hp, hodd⟩ := key n (by omega) h4
  have hsf : s ≤ Nat.fib s + 1 := by interval_cases s <;> decide
  unfold a
  apply Finset.card_pos.2
  refine ⟨(n - Nat.fib s - catalan t, s, t), ?_⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
  refine ⟨⟨by omega, ⟨hs2, by omega⟩, ⟨ht1, ?_⟩⟩, hp, hodd, by omega⟩
  have : t ≤ catalan t := by interval_cases t <;> decide +kernel
  omega
