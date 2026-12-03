import OMAStatements.S_mo_228147
import Mathlib

 theorem OMA.solution : type_of% @OMA.S_mo_228147.main := by
  intro K _ r b c x y hr
  constructor
  · intro h
    have hd : r ^ 6 * (y ^ 2 - (x ^ 3 + b * x + c)) = 0 := by
      linear_combination h
    have hn : r ^ 6 ≠ 0 := pow_ne_zero 6 hr
    have hz : y ^ 2 - (x ^ 3 + b * x + c) = 0 := by
      rcases mul_eq_zero.mp hd with hzero | hzero
      · exact False.elim (hn hzero)
      · exact hzero
    exact sub_eq_zero.mp hz
  · intro h
    grind
