import OMAStatements.S_mo_239731
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_239731.main := by
  intro a b c hbc
  have hgc : Nat.gcd (2 * b) c = Nat.gcd 2 c := by
    simpa [Nat.mul_comm] using hbc.gcd_mul_left_cancel 2
  have heq : Nat.gcd (Nat.gcd a (2 * b)) c = Nat.gcd a (Nat.gcd 2 c) := by
    rw [Nat.gcd_assoc, hgc]
  constructor
  · exact heq
  · intro hc
    rw [heq]
    rw [hc]
    norm_num
