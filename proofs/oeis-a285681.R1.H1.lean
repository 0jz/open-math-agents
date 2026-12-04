import OMAReductions.R_oeis_a285681_R1

-- Step oeis-a285681.R1.H1: hypothesis H1 of reduction oeis-a285681.R1
-- With s = sqrt 5: 1/t = (15 - s)/22, 1/u = (8 - 2 s)/22, 1/v = (3 s - 1)/22, summing to 1.

theorem OMA.solution : OMA.R_oeis_a285681_R1.H1 := by
  show 1 / ((15 + Real.sqrt 5) / 10) + 1 / (4 + Real.sqrt 5) + 1 / ((1 + 3 * Real.sqrt 5) / 2) = 1
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 5 := by positivity
  have a1 : (15 + Real.sqrt 5) ≠ 0 := by positivity
  have a2 : (4 + Real.sqrt 5) ≠ 0 := by positivity
  have a3 : (1 + 3 * Real.sqrt 5) ≠ 0 := by positivity
  field_simp
  nlinarith [h5]
