import OMAReductions.R_oeis_a077391_R1

-- Step oeis-a077391.R1.H1: hypothesis H1 of reduction oeis-a077391.R1
-- a 1 = 2 and a 2 = 11.

open OMA.S_oeis_a077391 in
theorem OMA.solution : OMA.R_oeis_a077391_R1.H1 := by
  have h1 : a 1 = 2 := by
    simp [a, List.range_succ, List.find?, goodF]
    norm_num
  have h2 : a 2 = 11 := by
    unfold a
    rw [show 9 * 10 ^ (2-1) = 2 + 88 by norm_num, List.range_add, List.find?_append]
    have e : (List.range 2).find? (fun k => goodF 2 2 (10 ^ (2 - 1) + k)) = some 1 := by
      simp [List.range_succ, List.find?, goodF]
      norm_num
    rw [e]
    rfl
  show a 1 ≠ 0 ∧ a 2 ≠ 0
  simp [h1, h2]
