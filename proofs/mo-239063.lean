import OMAStatements.S_mo_239063
import Mathlib

private lemma power_rule (A : Type) [CommRing A] (D : Derivation ℤ A A) (x : A) (n : ℕ) :
    D (x ^ n) = n • (x ^ (n - 1) * D x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, D.leibniz, ih]
    cases n <;> simp [pow_succ] <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_239063.main := by
  intro p A _ _ D x
  rw [power_rule]
  simp
