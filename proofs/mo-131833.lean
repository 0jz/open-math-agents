import OMAStatements.S_mo_131833
import Mathlib

open Polynomial

lemma w249_c3 : 4 * cyclotomic 3 ℤ = (C (1) + C (2) * X ^ 1) ^ 2 - (-1 : ℤ[X]) * (3 : ℤ[X]) * (C (-1)) ^ 2 := by
  have := Fact.mk (by norm_num : Nat.Prime 3)
  rw [cyclotomic_prime ℤ 3]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one]
  simp only [map_neg, C_ofNat, C_neg, C_1, map_one, C_0]
  ring

lemma w249_c5 : 4 * cyclotomic 5 ℤ = (C (2) + C (1) * X ^ 1 + C (2) * X ^ 2) ^ 2 - (1 : ℤ[X]) * (5 : ℤ[X]) * (C (-1) * X ^ 1) ^ 2 := by
  have := Fact.mk (by norm_num : Nat.Prime 5)
  rw [cyclotomic_prime ℤ 5]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one]
  simp only [map_neg, C_ofNat, C_neg, C_1, map_one, C_0]
  ring

lemma w249_c7 : 4 * cyclotomic 7 ℤ = (C (-2) + C (-1) * X ^ 1 + C (1) * X ^ 2 + C (2) * X ^ 3) ^ 2 - (-1 : ℤ[X]) * (7 : ℤ[X]) * (C (-1) * X ^ 1 + C (-1) * X ^ 2) ^ 2 := by
  have := Fact.mk (by norm_num : Nat.Prime 7)
  rw [cyclotomic_prime ℤ 7]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one]
  simp only [map_neg, C_ofNat, C_neg, C_1, map_one, C_0]
  ring

lemma w249_c11 : 4 * cyclotomic 11 ℤ = (C (-2) + C (-1) * X ^ 1 + C (2) * X ^ 2 + C (-2) * X ^ 3 + C (1) * X ^ 4 + C (2) * X ^ 5) ^ 2 - (-1 : ℤ[X]) * (11 : ℤ[X]) * (C (-1) * X ^ 1 + C (-1) * X ^ 4) ^ 2 := by
  have := Fact.mk (by norm_num : Nat.Prime 11)
  rw [cyclotomic_prime ℤ 11]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one]
  simp only [map_neg, C_ofNat, C_neg, C_1, map_one, C_0]
  ring

lemma w249_c13 : 4 * cyclotomic 13 ℤ = (C (2) + C (1) * X ^ 1 + C (4) * X ^ 2 + C (-1) * X ^ 3 + C (4) * X ^ 4 + C (1) * X ^ 5 + C (2) * X ^ 6) ^ 2 - (1 : ℤ[X]) * (13 : ℤ[X]) * (C (-1) * X ^ 1 + C (-1) * X ^ 3 + C (-1) * X ^ 5) ^ 2 := by
  have := Fact.mk (by norm_num : Nat.Prime 13)
  rw [cyclotomic_prime ℤ 13]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one]
  simp only [map_neg, C_ofNat, C_neg, C_1, map_one, C_0]
  ring

lemma w249_c15 : 4 * cyclotomic 15 ℤ = (C (2) + C (-1) * X ^ 1 + C (-4) * X ^ 2 + C (-1) * X ^ 3 + C (2) * X ^ 4) ^ 2 - (-1 : ℤ[X]) * (15 : ℤ[X]) * (C (1) * X ^ 1 + C (-1) * X ^ 3) ^ 2 := by
  have := Fact.mk (by norm_num : Nat.Prime 3)
  have h := cyclotomic_expand_eq_cyclotomic_mul (p := 5) (n := 3) (by norm_num) (by norm_num) ℤ
  have hq : cyclotomic 3 ℤ = (1 + X ^ 1 + X ^ 2) := by
    rw [cyclotomic_prime ℤ 3]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add]
  have hne : cyclotomic 3 ℤ ≠ 0 := cyclotomic_ne_zero _ _
  rw [show (3 * 5 : ℕ) = 15 by norm_num, hq] at h
  simp only [map_add, map_one, map_pow, expand_X] at h
  have key : (4 * cyclotomic 15 ℤ - ((C (2) + C (-1) * X ^ 1 + C (-4) * X ^ 2 + C (-1) * X ^ 3 + C (2) * X ^ 4) ^ 2 - (-1 : ℤ[X]) * (15 : ℤ[X]) * (C (1) * X ^ 1 + C (-1) * X ^ 3) ^ 2)) * cyclotomic 3 ℤ = 0 := by
    rw [hq]
    simp only [map_neg, C_ofNat, C_neg, C_1, map_one, C_0]
    linear_combination (-4 : ℤ[X]) * h
  exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_right hne)

lemma w249_c17 : 4 * cyclotomic 17 ℤ = (C (2) + C (1) * X ^ 1 + C (5) * X ^ 2 + C (7) * X ^ 3 + C (4) * X ^ 4 + C (7) * X ^ 5 + C (5) * X ^ 6 + C (1) * X ^ 7 + C (2) * X ^ 8) ^ 2 - (1 : ℤ[X]) * (17 : ℤ[X]) * (C (-1) * X ^ 1 + C (-1) * X ^ 2 + C (-1) * X ^ 3 + C (-2) * X ^ 4 + C (-1) * X ^ 5 + C (-1) * X ^ 6 + C (-1) * X ^ 7) ^ 2 := by
  have := Fact.mk (by norm_num : Nat.Prime 17)
  rw [cyclotomic_prime ℤ 17]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one]
  simp only [map_neg, C_ofNat, C_neg, C_1, map_one, C_0]
  ring

lemma w249_c19 : 4 * cyclotomic 19 ℤ = (C (-2) + C (-1) * X ^ 1 + C (4) * X ^ 2 + C (-3) * X ^ 3 + C (-5) * X ^ 4 + C (5) * X ^ 5 + C (3) * X ^ 6 + C (-4) * X ^ 7 + C (1) * X ^ 8 + C (2) * X ^ 9) ^ 2 - (-1 : ℤ[X]) * (19 : ℤ[X]) * (C (-1) * X ^ 1 + C (1) * X ^ 3 + C (-1) * X ^ 4 + C (-1) * X ^ 5 + C (1) * X ^ 6 + C (-1) * X ^ 8) ^ 2 := by
  have := Fact.mk (by norm_num : Nat.Prime 19)
  rw [cyclotomic_prime ℤ 19]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one]
  simp only [map_neg, C_ofNat, C_neg, C_1, map_one, C_0]
  ring

lemma w249_c21 : 4 * cyclotomic 21 ℤ = (C (2) + C (-1) * X ^ 1 + C (5) * X ^ 2 + C (-7) * X ^ 3 + C (5) * X ^ 4 + C (-1) * X ^ 5 + C (2) * X ^ 6) ^ 2 - (1 : ℤ[X]) * (21 : ℤ[X]) * (C (-1) * X ^ 1 + C (1) * X ^ 2 + C (-1) * X ^ 3 + C (1) * X ^ 4 + C (-1) * X ^ 5) ^ 2 := by
  have := Fact.mk (by norm_num : Nat.Prime 3)
  have h := cyclotomic_expand_eq_cyclotomic_mul (p := 7) (n := 3) (by norm_num) (by norm_num) ℤ
  have hq : cyclotomic 3 ℤ = (1 + X ^ 1 + X ^ 2) := by
    rw [cyclotomic_prime ℤ 3]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add]
  have hne : cyclotomic 3 ℤ ≠ 0 := cyclotomic_ne_zero _ _
  rw [show (3 * 7 : ℕ) = 21 by norm_num, hq] at h
  simp only [map_add, map_one, map_pow, expand_X] at h
  have key : (4 * cyclotomic 21 ℤ - ((C (2) + C (-1) * X ^ 1 + C (5) * X ^ 2 + C (-7) * X ^ 3 + C (5) * X ^ 4 + C (-1) * X ^ 5 + C (2) * X ^ 6) ^ 2 - (1 : ℤ[X]) * (21 : ℤ[X]) * (C (-1) * X ^ 1 + C (1) * X ^ 2 + C (-1) * X ^ 3 + C (1) * X ^ 4 + C (-1) * X ^ 5) ^ 2)) * cyclotomic 3 ℤ = 0 := by
    rw [hq]
    simp only [map_neg, C_ofNat, C_neg, C_1, map_one, C_0]
    linear_combination (-4 : ℤ[X]) * h
  exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_right hne)

lemma w249_c23 : 4 * cyclotomic 23 ℤ = (C (-2) + C (-1) * X ^ 1 + C (5) * X ^ 2 + C (8) * X ^ 3 + C (7) * X ^ 4 + C (4) * X ^ 5 + C (-4) * X ^ 6 + C (-7) * X ^ 7 + C (-8) * X ^ 8 + C (-5) * X ^ 9 + C (1) * X ^ 10 + C (2) * X ^ 11) ^ 2 - (-1 : ℤ[X]) * (23 : ℤ[X]) * (C (-1) * X ^ 1 + C (-1) * X ^ 2 + C (1) * X ^ 4 + C (2) * X ^ 5 + C (2) * X ^ 6 + C (1) * X ^ 7 + C (-1) * X ^ 9 + C (-1) * X ^ 10) ^ 2 := by
  have := Fact.mk (by norm_num : Nat.Prime 23)
  rw [cyclotomic_prime ℤ 23]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one]
  simp only [map_neg, C_ofNat, C_neg, C_1, map_one, C_0]
  ring

lemma w249_c29 : 4 * cyclotomic 29 ℤ = (C (2) + C (1) * X ^ 1 + C (8) * X ^ 2 + C (-3) * X ^ 3 + C (1) * X ^ 4 + C (-2) * X ^ 5 + C (3) * X ^ 6 + C (9) * X ^ 7 + C (3) * X ^ 8 + C (-2) * X ^ 9 + C (1) * X ^ 10 + C (-3) * X ^ 11 + C (8) * X ^ 12 + C (1) * X ^ 13 + C (2) * X ^ 14) ^ 2 - (1 : ℤ[X]) * (29 : ℤ[X]) * (C (-1) * X ^ 1 + C (-1) * X ^ 3 + C (1) * X ^ 4 + C (-1) * X ^ 6 + C (-1) * X ^ 7 + C (-1) * X ^ 8 + C (1) * X ^ 10 + C (-1) * X ^ 11 + C (-1) * X ^ 13) ^ 2 := by
  have := Fact.mk (by norm_num : Nat.Prime 29)
  rw [cyclotomic_prime ℤ 29]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one]
  simp only [map_neg, C_ofNat, C_neg, C_1, map_one, C_0]
  ring

lemma w249_c31 : 4 * cyclotomic 31 ℤ = (C (-2) + C (-1) * X ^ 1 + C (7) * X ^ 2 + C (11) * X ^ 3 + C (-2) * X ^ 4 + C (-8) * X ^ 5 + C (3) * X ^ 6 + C (5) * X ^ 7 + C (-5) * X ^ 8 + C (-3) * X ^ 9 + C (8) * X ^ 10 + C (2) * X ^ 11 + C (-11) * X ^ 12 + C (-7) * X ^ 13 + C (1) * X ^ 14 + C (2) * X ^ 15) ^ 2 - (-1 : ℤ[X]) * (31 : ℤ[X]) * (C (-1) * X ^ 1 + C (-1) * X ^ 2 + C (1) * X ^ 3 + C (2) * X ^ 4 + C (-1) * X ^ 6 + C (1) * X ^ 7 + C (1) * X ^ 8 + C (-1) * X ^ 9 + C (2) * X ^ 11 + C (1) * X ^ 12 + C (-1) * X ^ 13 + C (-1) * X ^ 14) ^ 2 := by
  have := Fact.mk (by norm_num : Nat.Prime 31)
  rw [cyclotomic_prime ℤ 31]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one]
  simp only [map_neg, C_ofNat, C_neg, C_1, map_one, C_0]
  ring

lemma w249_c33 : 4 * cyclotomic 33 ℤ = (C (2) + C (-1) * X ^ 1 + C (8) * X ^ 2 + C (5) * X ^ 3 + C (2) * X ^ 4 + C (14) * X ^ 5 + C (2) * X ^ 6 + C (5) * X ^ 7 + C (8) * X ^ 8 + C (-1) * X ^ 9 + C (2) * X ^ 10) ^ 2 - (1 : ℤ[X]) * (33 : ℤ[X]) * (C (-1) * X ^ 1 + C (-1) * X ^ 3 + C (-2) * X ^ 4 + C (-2) * X ^ 6 + C (-1) * X ^ 7 + C (-1) * X ^ 9) ^ 2 := by
  have := Fact.mk (by norm_num : Nat.Prime 3)
  have h := cyclotomic_expand_eq_cyclotomic_mul (p := 11) (n := 3) (by norm_num) (by norm_num) ℤ
  have hq : cyclotomic 3 ℤ = (1 + X ^ 1 + X ^ 2) := by
    rw [cyclotomic_prime ℤ 3]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add]
  have hne : cyclotomic 3 ℤ ≠ 0 := cyclotomic_ne_zero _ _
  rw [show (3 * 11 : ℕ) = 33 by norm_num, hq] at h
  simp only [map_add, map_one, map_pow, expand_X] at h
  have key : (4 * cyclotomic 33 ℤ - ((C (2) + C (-1) * X ^ 1 + C (8) * X ^ 2 + C (5) * X ^ 3 + C (2) * X ^ 4 + C (14) * X ^ 5 + C (2) * X ^ 6 + C (5) * X ^ 7 + C (8) * X ^ 8 + C (-1) * X ^ 9 + C (2) * X ^ 10) ^ 2 - (1 : ℤ[X]) * (33 : ℤ[X]) * (C (-1) * X ^ 1 + C (-1) * X ^ 3 + C (-2) * X ^ 4 + C (-2) * X ^ 6 + C (-1) * X ^ 7 + C (-1) * X ^ 9) ^ 2)) * cyclotomic 3 ℤ = 0 := by
    rw [hq]
    simp only [map_neg, C_ofNat, C_neg, C_1, map_one, C_0]
    linear_combination (-4 : ℤ[X]) * h
  exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_right hne)

lemma w249_c35 : 4 * cyclotomic 35 ℤ = (C (2) + C (-1) * X ^ 1 + C (-9) * X ^ 2 + C (13) * X ^ 3 + C (-5) * X ^ 4 + C (-13) * X ^ 5 + C (24) * X ^ 6 + C (-13) * X ^ 7 + C (-5) * X ^ 8 + C (13) * X ^ 9 + C (-9) * X ^ 10 + C (-1) * X ^ 11 + C (2) * X ^ 12) ^ 2 - (-1 : ℤ[X]) * (35 : ℤ[X]) * (C (1) * X ^ 1 + C (-1) * X ^ 2 + C (-1) * X ^ 3 + C (3) * X ^ 4 + C (-3) * X ^ 5 + C (3) * X ^ 7 + C (-3) * X ^ 8 + C (1) * X ^ 9 + C (1) * X ^ 10 + C (-1) * X ^ 11) ^ 2 := by
  have := Fact.mk (by norm_num : Nat.Prime 5)
  have h := cyclotomic_expand_eq_cyclotomic_mul (p := 7) (n := 5) (by norm_num) (by norm_num) ℤ
  have hq : cyclotomic 5 ℤ = (1 + X ^ 1 + X ^ 2 + X ^ 3 + X ^ 4) := by
    rw [cyclotomic_prime ℤ 5]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add]
  have hne : cyclotomic 5 ℤ ≠ 0 := cyclotomic_ne_zero _ _
  rw [show (5 * 7 : ℕ) = 35 by norm_num, hq] at h
  simp only [map_add, map_one, map_pow, expand_X] at h
  have key : (4 * cyclotomic 35 ℤ - ((C (2) + C (-1) * X ^ 1 + C (-9) * X ^ 2 + C (13) * X ^ 3 + C (-5) * X ^ 4 + C (-13) * X ^ 5 + C (24) * X ^ 6 + C (-13) * X ^ 7 + C (-5) * X ^ 8 + C (13) * X ^ 9 + C (-9) * X ^ 10 + C (-1) * X ^ 11 + C (2) * X ^ 12) ^ 2 - (-1 : ℤ[X]) * (35 : ℤ[X]) * (C (1) * X ^ 1 + C (-1) * X ^ 2 + C (-1) * X ^ 3 + C (3) * X ^ 4 + C (-3) * X ^ 5 + C (3) * X ^ 7 + C (-3) * X ^ 8 + C (1) * X ^ 9 + C (1) * X ^ 10 + C (-1) * X ^ 11) ^ 2)) * cyclotomic 5 ℤ = 0 := by
    rw [hq]
    simp only [map_neg, C_ofNat, C_neg, C_1, map_one, C_0]
    linear_combination (-4 : ℤ[X]) * h
  exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_right hne)

lemma w249_d3 : 4 * cyclotomic 3 ℤ = (C (1) + C (2) * X ^ 1) ^ 2 - (-1 : ℤ[X]) ^ ((3 - 1) / 2) * ((3 : ℕ) : ℤ[X]) * (C (-1)) ^ 2 := by
  rw [w249_c3, show ((3 - 1) / 2 : ℕ) = 1 by norm_num, Nat.cast_ofNat]
  norm_num

lemma w249_d5 : 4 * cyclotomic 5 ℤ = (C (2) + C (1) * X ^ 1 + C (2) * X ^ 2) ^ 2 - (-1 : ℤ[X]) ^ ((5 - 1) / 2) * ((5 : ℕ) : ℤ[X]) * (C (-1) * X ^ 1) ^ 2 := by
  rw [w249_c5, show ((5 - 1) / 2 : ℕ) = 2 by norm_num, Nat.cast_ofNat]
  norm_num

lemma w249_d7 : 4 * cyclotomic 7 ℤ = (C (-2) + C (-1) * X ^ 1 + C (1) * X ^ 2 + C (2) * X ^ 3) ^ 2 - (-1 : ℤ[X]) ^ ((7 - 1) / 2) * ((7 : ℕ) : ℤ[X]) * (C (-1) * X ^ 1 + C (-1) * X ^ 2) ^ 2 := by
  rw [w249_c7, show ((7 - 1) / 2 : ℕ) = 3 by norm_num, Nat.cast_ofNat]
  norm_num

lemma w249_d11 : 4 * cyclotomic 11 ℤ = (C (-2) + C (-1) * X ^ 1 + C (2) * X ^ 2 + C (-2) * X ^ 3 + C (1) * X ^ 4 + C (2) * X ^ 5) ^ 2 - (-1 : ℤ[X]) ^ ((11 - 1) / 2) * ((11 : ℕ) : ℤ[X]) * (C (-1) * X ^ 1 + C (-1) * X ^ 4) ^ 2 := by
  rw [w249_c11, show ((11 - 1) / 2 : ℕ) = 5 by norm_num, Nat.cast_ofNat]
  norm_num

lemma w249_d13 : 4 * cyclotomic 13 ℤ = (C (2) + C (1) * X ^ 1 + C (4) * X ^ 2 + C (-1) * X ^ 3 + C (4) * X ^ 4 + C (1) * X ^ 5 + C (2) * X ^ 6) ^ 2 - (-1 : ℤ[X]) ^ ((13 - 1) / 2) * ((13 : ℕ) : ℤ[X]) * (C (-1) * X ^ 1 + C (-1) * X ^ 3 + C (-1) * X ^ 5) ^ 2 := by
  rw [w249_c13, show ((13 - 1) / 2 : ℕ) = 6 by norm_num, Nat.cast_ofNat]
  norm_num

lemma w249_d15 : 4 * cyclotomic 15 ℤ = (C (2) + C (-1) * X ^ 1 + C (-4) * X ^ 2 + C (-1) * X ^ 3 + C (2) * X ^ 4) ^ 2 - (-1 : ℤ[X]) ^ ((15 - 1) / 2) * ((15 : ℕ) : ℤ[X]) * (C (1) * X ^ 1 + C (-1) * X ^ 3) ^ 2 := by
  rw [w249_c15, show ((15 - 1) / 2 : ℕ) = 7 by norm_num, Nat.cast_ofNat]
  norm_num

lemma w249_d17 : 4 * cyclotomic 17 ℤ = (C (2) + C (1) * X ^ 1 + C (5) * X ^ 2 + C (7) * X ^ 3 + C (4) * X ^ 4 + C (7) * X ^ 5 + C (5) * X ^ 6 + C (1) * X ^ 7 + C (2) * X ^ 8) ^ 2 - (-1 : ℤ[X]) ^ ((17 - 1) / 2) * ((17 : ℕ) : ℤ[X]) * (C (-1) * X ^ 1 + C (-1) * X ^ 2 + C (-1) * X ^ 3 + C (-2) * X ^ 4 + C (-1) * X ^ 5 + C (-1) * X ^ 6 + C (-1) * X ^ 7) ^ 2 := by
  rw [w249_c17, show ((17 - 1) / 2 : ℕ) = 8 by norm_num, Nat.cast_ofNat]
  norm_num

lemma w249_d19 : 4 * cyclotomic 19 ℤ = (C (-2) + C (-1) * X ^ 1 + C (4) * X ^ 2 + C (-3) * X ^ 3 + C (-5) * X ^ 4 + C (5) * X ^ 5 + C (3) * X ^ 6 + C (-4) * X ^ 7 + C (1) * X ^ 8 + C (2) * X ^ 9) ^ 2 - (-1 : ℤ[X]) ^ ((19 - 1) / 2) * ((19 : ℕ) : ℤ[X]) * (C (-1) * X ^ 1 + C (1) * X ^ 3 + C (-1) * X ^ 4 + C (-1) * X ^ 5 + C (1) * X ^ 6 + C (-1) * X ^ 8) ^ 2 := by
  rw [w249_c19, show ((19 - 1) / 2 : ℕ) = 9 by norm_num, Nat.cast_ofNat]
  norm_num

lemma w249_d21 : 4 * cyclotomic 21 ℤ = (C (2) + C (-1) * X ^ 1 + C (5) * X ^ 2 + C (-7) * X ^ 3 + C (5) * X ^ 4 + C (-1) * X ^ 5 + C (2) * X ^ 6) ^ 2 - (-1 : ℤ[X]) ^ ((21 - 1) / 2) * ((21 : ℕ) : ℤ[X]) * (C (-1) * X ^ 1 + C (1) * X ^ 2 + C (-1) * X ^ 3 + C (1) * X ^ 4 + C (-1) * X ^ 5) ^ 2 := by
  rw [w249_c21, show ((21 - 1) / 2 : ℕ) = 10 by norm_num, Nat.cast_ofNat]
  norm_num

lemma w249_d23 : 4 * cyclotomic 23 ℤ = (C (-2) + C (-1) * X ^ 1 + C (5) * X ^ 2 + C (8) * X ^ 3 + C (7) * X ^ 4 + C (4) * X ^ 5 + C (-4) * X ^ 6 + C (-7) * X ^ 7 + C (-8) * X ^ 8 + C (-5) * X ^ 9 + C (1) * X ^ 10 + C (2) * X ^ 11) ^ 2 - (-1 : ℤ[X]) ^ ((23 - 1) / 2) * ((23 : ℕ) : ℤ[X]) * (C (-1) * X ^ 1 + C (-1) * X ^ 2 + C (1) * X ^ 4 + C (2) * X ^ 5 + C (2) * X ^ 6 + C (1) * X ^ 7 + C (-1) * X ^ 9 + C (-1) * X ^ 10) ^ 2 := by
  rw [w249_c23, show ((23 - 1) / 2 : ℕ) = 11 by norm_num, Nat.cast_ofNat]
  norm_num

lemma w249_d29 : 4 * cyclotomic 29 ℤ = (C (2) + C (1) * X ^ 1 + C (8) * X ^ 2 + C (-3) * X ^ 3 + C (1) * X ^ 4 + C (-2) * X ^ 5 + C (3) * X ^ 6 + C (9) * X ^ 7 + C (3) * X ^ 8 + C (-2) * X ^ 9 + C (1) * X ^ 10 + C (-3) * X ^ 11 + C (8) * X ^ 12 + C (1) * X ^ 13 + C (2) * X ^ 14) ^ 2 - (-1 : ℤ[X]) ^ ((29 - 1) / 2) * ((29 : ℕ) : ℤ[X]) * (C (-1) * X ^ 1 + C (-1) * X ^ 3 + C (1) * X ^ 4 + C (-1) * X ^ 6 + C (-1) * X ^ 7 + C (-1) * X ^ 8 + C (1) * X ^ 10 + C (-1) * X ^ 11 + C (-1) * X ^ 13) ^ 2 := by
  rw [w249_c29, show ((29 - 1) / 2 : ℕ) = 14 by norm_num, Nat.cast_ofNat]
  norm_num

lemma w249_d31 : 4 * cyclotomic 31 ℤ = (C (-2) + C (-1) * X ^ 1 + C (7) * X ^ 2 + C (11) * X ^ 3 + C (-2) * X ^ 4 + C (-8) * X ^ 5 + C (3) * X ^ 6 + C (5) * X ^ 7 + C (-5) * X ^ 8 + C (-3) * X ^ 9 + C (8) * X ^ 10 + C (2) * X ^ 11 + C (-11) * X ^ 12 + C (-7) * X ^ 13 + C (1) * X ^ 14 + C (2) * X ^ 15) ^ 2 - (-1 : ℤ[X]) ^ ((31 - 1) / 2) * ((31 : ℕ) : ℤ[X]) * (C (-1) * X ^ 1 + C (-1) * X ^ 2 + C (1) * X ^ 3 + C (2) * X ^ 4 + C (-1) * X ^ 6 + C (1) * X ^ 7 + C (1) * X ^ 8 + C (-1) * X ^ 9 + C (2) * X ^ 11 + C (1) * X ^ 12 + C (-1) * X ^ 13 + C (-1) * X ^ 14) ^ 2 := by
  rw [w249_c31, show ((31 - 1) / 2 : ℕ) = 15 by norm_num, Nat.cast_ofNat]
  norm_num

lemma w249_d33 : 4 * cyclotomic 33 ℤ = (C (2) + C (-1) * X ^ 1 + C (8) * X ^ 2 + C (5) * X ^ 3 + C (2) * X ^ 4 + C (14) * X ^ 5 + C (2) * X ^ 6 + C (5) * X ^ 7 + C (8) * X ^ 8 + C (-1) * X ^ 9 + C (2) * X ^ 10) ^ 2 - (-1 : ℤ[X]) ^ ((33 - 1) / 2) * ((33 : ℕ) : ℤ[X]) * (C (-1) * X ^ 1 + C (-1) * X ^ 3 + C (-2) * X ^ 4 + C (-2) * X ^ 6 + C (-1) * X ^ 7 + C (-1) * X ^ 9) ^ 2 := by
  rw [w249_c33, show ((33 - 1) / 2 : ℕ) = 16 by norm_num, Nat.cast_ofNat]
  norm_num

lemma w249_d35 : 4 * cyclotomic 35 ℤ = (C (2) + C (-1) * X ^ 1 + C (-9) * X ^ 2 + C (13) * X ^ 3 + C (-5) * X ^ 4 + C (-13) * X ^ 5 + C (24) * X ^ 6 + C (-13) * X ^ 7 + C (-5) * X ^ 8 + C (13) * X ^ 9 + C (-9) * X ^ 10 + C (-1) * X ^ 11 + C (2) * X ^ 12) ^ 2 - (-1 : ℤ[X]) ^ ((35 - 1) / 2) * ((35 : ℕ) : ℤ[X]) * (C (1) * X ^ 1 + C (-1) * X ^ 2 + C (-1) * X ^ 3 + C (3) * X ^ 4 + C (-3) * X ^ 5 + C (3) * X ^ 7 + C (-3) * X ^ 8 + C (1) * X ^ 9 + C (1) * X ^ 10 + C (-1) * X ^ 11) ^ 2 := by
  rw [w249_c35, show ((35 - 1) / 2 : ℕ) = 17 by norm_num, Nat.cast_ofNat]
  norm_num

theorem OMA.solution : type_of% @OMA.S_mo_131833.main := by
  intro n hn hodd hsq
  rw [Finset.mem_Icc] at hn
  obtain ⟨h1, h2⟩ := hn
  interval_cases n
  · exact ⟨_, _, w249_d3⟩
  · exact absurd hodd (by decide)
  · exact ⟨_, _, w249_d5⟩
  · exact absurd hodd (by decide)
  · exact ⟨_, _, w249_d7⟩
  · exact absurd hodd (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsq 3 ⟨1, rfl⟩)) (by norm_num)
  · exact absurd hodd (by decide)
  · exact ⟨_, _, w249_d11⟩
  · exact absurd hodd (by decide)
  · exact ⟨_, _, w249_d13⟩
  · exact absurd hodd (by decide)
  · exact ⟨_, _, w249_d15⟩
  · exact absurd hodd (by decide)
  · exact ⟨_, _, w249_d17⟩
  · exact absurd hodd (by decide)
  · exact ⟨_, _, w249_d19⟩
  · exact absurd hodd (by decide)
  · exact ⟨_, _, w249_d21⟩
  · exact absurd hodd (by decide)
  · exact ⟨_, _, w249_d23⟩
  · exact absurd hodd (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsq 5 ⟨1, rfl⟩)) (by norm_num)
  · exact absurd hodd (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsq 3 ⟨3, rfl⟩)) (by norm_num)
  · exact absurd hodd (by decide)
  · exact ⟨_, _, w249_d29⟩
  · exact absurd hodd (by decide)
  · exact ⟨_, _, w249_d31⟩
  · exact absurd hodd (by decide)
  · exact ⟨_, _, w249_d33⟩
  · exact absurd hodd (by decide)
  · exact ⟨_, _, w249_d35⟩
