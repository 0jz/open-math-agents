import OMAReductions.R_oeis_a078444_R2

-- Step oeis-a078444.R2.H2: hypothesis H2 of reduction oeis-a078444.R2
-- With x = sqrt a, y = sqrt b one has (a + b)/2 - sqrt(a b) = (y - x)^2 / 2 < 1/2.

theorem OMA.solution : OMA.R_oeis_a078444_R2.H2 := by
  intro a b ha hab h
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hx := Real.sq_sqrt ha.le
  have hy := Real.sq_sqrt hb.le
  have hxy : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt hab
  rw [Real.sqrt_mul ha.le]
  nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]
