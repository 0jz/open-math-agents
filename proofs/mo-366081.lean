import OMAStatements.S_mo_366081
import Mathlib

open Polynomial OMA.S_mo_366081

private lemma degBound (n : ℕ) : (legendre n).natDegree ≤ n := by
  unfold legendre
  rw [natDegree_comp]
  have h : ((1 - X : ℝ[X]) * C (1 / 2)).natDegree ≤ 1 := by
    calc
      _ ≤ (1 - X : ℝ[X]).natDegree + (C (1 / 2 : ℝ)).natDegree := natDegree_mul_le
      _ ≤ 1 := by simpa using (natDegree_sub_le (1 : ℝ[X]) X)
  calc
    _ ≤ (shiftedLegendre n).natDegree * 1 := Nat.mul_le_mul natDegree_map_le h
    _ = n := by simp

theorem OMA.solution : type_of% @OMA.S_mo_366081.main := by
  intro m n h
  have hz := iterate_derivative_eq_zero (lt_of_le_of_lt (degBound n) h)
  simp [ferrers, hz]
