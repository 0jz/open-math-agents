import OMAStatements.S_mo_124923
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_124923.main := by
  intro x hx
  have h1 : ∀ i : ℕ, i ≠ 0 → OMA.S_mo_124923.e0 (x * (0:ℝ) ^ i) = 1 := by
    intro i hi
    unfold OMA.S_mo_124923.e0
    rw [zero_pow hi, mul_zero]
    rw [tsum_eq_single 0]
    · simp
    · intro b hb
      simp [zero_pow hb]
  have h0 : OMA.S_mo_124923.e0 (x * (0:ℝ) ^ 0) = (1 - x)⁻¹ := by
    unfold OMA.S_mo_124923.e0
    rw [pow_zero, mul_one]
    exact tsum_geometric_of_abs_lt_one hx
  rw [← h0]
  exact hasProd_single 0 h1
