import OMAReductions.R_mse_1416221_R1_H2_R1_H1_R1
import Mathlib

-- Step mse-1416221.R1.H2.R1.H1.R1.H1: 3^(M-1) = 9^(2^(q-1)-1) for M = 2^q - 1, and M divides X - 1 means X mod M = 1.

theorem OMA.solution : OMA.R_mse_1416221_R1_H2_R1_H1_R1.H1 := by
  intro h q hq hq2 hd
  apply h q hq hq2
  have h2q : 2 ^ q = 2 * 2 ^ (q - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have h1 : 1 ≤ 2 ^ (q - 1) := Nat.one_le_two_pow
  have e : 3 ^ (mersenne q - 1) = 9 ^ (2 ^ (q - 1) - 1) := by
    rw [show (9 : ℕ) = 3 ^ 2 by norm_num, ← pow_mul]
    congr 1
    unfold mersenne
    omega
  rw [e] at hd
  unfold mersenne at hd
  have h8 : 2 ^ 3 ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hM : 1 < 2 ^ q - 1 := by norm_num at h8; omega
  have hX : 1 ≤ 9 ^ (2 ^ (q - 1) - 1) := Nat.one_le_pow _ _ (by norm_num)
  have hm := (Nat.modEq_iff_dvd' hX).mpr hd
  unfold Nat.ModEq at hm
  rw [Nat.mod_eq_of_lt hM] at hm
  exact hm.symm
