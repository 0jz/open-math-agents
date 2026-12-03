import OMAStatements.S_mo_239685
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_239685.main := by
  intro R _ h β cent cancel hb x y z
  have step (a b c : R) : h * (h * β (β a b) c) = (a*b-b*a)*c - c*(a*b-b*a) := by
    rw [hb (β a b) c, mul_sub, ← mul_assoc, hb a b, ← mul_assoc, cent c, mul_assoc, hb a b]
  apply cancel
  apply cancel
  simp only [mul_add, step]
  noncomm_ring
