import OMAReductions.R_oeis_a188861_R1

-- Step oeis-a188861.R1.H1: hypothesis H1 of reduction oeis-a188861.R1
-- A 1 x 4 array has no next row, so no array contains the pattern: all 2^4 = 16 arrays count.

open OMA.S_oeis_a188861 in
theorem OMA.solution : OMA.R_oeis_a188861_R1.H1 := by
  show a 1 = 16
  unfold a
  rw [Finset.filter_true_of_mem]
  · simp
  · rintro x - ⟨i, j, h, -⟩
    have := i.isLt; have := j.isLt; omega
