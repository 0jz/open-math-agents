import OMAStatements.S_mo_190770
import Mathlib

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_190770.main := by
  constructor
  · have hc : ∀ g h : Equiv.Perm (Fin 3), (g * h * g⁻¹ * h⁻¹)^3 = 1 := by decide
    intro g h he
    have hd := orderOf_dvd_of_pow_eq_one (hc g h)
    rw [he] at hd
    norm_num at hd
  · decide
