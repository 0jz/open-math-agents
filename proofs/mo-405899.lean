import OMAStatements.S_mo_405899
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_405899.main := by
  have h1 : Complex.Gamma ((3:ℂ)+1) = 6 := by
    have := Complex.Gamma_nat_eq_factorial 3
    push_cast at this
    rw [this]
    norm_num [Nat.factorial]
  rw [h1, Complex.Gamma_one]
  norm_num
