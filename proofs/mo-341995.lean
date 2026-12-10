import OMAStatements.S_mo_341995
import Mathlib

open OMA.S_mo_341995


theorem OMA.solution : type_of% @OMA.S_mo_341995.main := by
  intro x y t m
  have : ∀ k, x ^ k * y ^ k * t ^ k = (x * y * t) ^ k := fun k => by rw [mul_pow, mul_pow]
  simp_rw [this]
  exact mul_neg_geom_sum _ _
