import OMAStatements.S_mo_462247
import Mathlib

lemma choose_step (n : ℕ) :
    (n+1) * Nat.choose (2*(n+1)) (n+1) = 2*(2*n+1)*Nat.choose (2*n) n := by
  have hp : Nat.choose (2*n+1) (n+1) = Nat.choose (2*n+1) n := by
    apply Nat.mul_right_cancel (m := n+1) (by omega)
    simpa only [show 2*n+1-n = n+1 by omega] using Nat.choose_succ_right_eq (2*n+1) n
  have ha := Nat.choose_succ_right_eq (2*n) n
  rw [show 2*n-n = n by omega] at ha
  change (n+1) * Nat.choose (2*(n+1)) (n+1) = _
  rw [show 2*(n+1) = (2*n+1)+1 by omega, Nat.choose_succ_succ, ← hp, Nat.choose_succ_succ]
  nlinarith [ha]

theorem OMA.solution : type_of% @OMA.S_mo_462247.main := by
  intro n
  constructor
  · exact choose_step n
  · rw [← mul_pow, choose_step]
    ring
