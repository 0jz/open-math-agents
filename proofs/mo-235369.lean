import OMAStatements.S_mo_235369
import Mathlib

namespace OMA.S_mo_235369

private lemma hermite_cd_identity :
    ∀ (n : ℕ) (x y : ℝ), x ≠ y →
      ∑ k ∈ Finset.range (n + 1), H (k + 1) x * H k y / (2 ^ k * (k.factorial : ℝ)) =
        1 / (2 ^ (n + 2) * ((n + 1).factorial : ℝ)) *
          (2 * (((n : ℝ) + 2) * H (n + 1) x * H (n + 1) y -
              ((n : ℝ) + 1) * H (n + 2) x * H n y) / (y - x) +
            (H (n + 2) x * H (n + 1) y - H (n + 1) x * H (n + 2) y) / (y - x) ^ 2) := by
  intro n x y hxy
  have hyx : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  induction n with
  | zero =>
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
      mul_one, div_one, Nat.cast_zero, zero_add]
    have h0x : H 0 x = 1 := rfl
    have h0y : H 0 y = 1 := rfl
    have h1x : H 1 x = 2 * x := rfl
    have h1y : H 1 y = 2 * y := rfl
    have h2x : H 2 x = 2 * x * (2 * x) - 2 * 1 * 1 := by simp [H]
    have h2y : H 2 y = 2 * y * (2 * y) - 2 * 1 * 1 := by simp [H]
    rw [h0y, h1x, h1y, h2x, h2y]
    norm_num
    field_simp [hyx]
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hfac1 : ((n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfac2 : ((n + 2).factorial : ℝ) = ((n : ℝ) + 2) * ((n + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
      push_cast
      ring
    have hfac2_ne : ((n + 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hH3x : H (n + 3) x = 2 * x * H (n + 2) x - 2 * ((n : ℝ) + 2) * H (n + 1) x := by
      change 2 * x * H (n + 2) x - 2 * (((n + 1 : ℕ) : ℝ) + 1) * H (n + 1) x = _
      push_cast; ring
    have hH2y : H (n + 2) y = 2 * y * H (n + 1) y - 2 * ((n : ℝ) + 1) * H n y := rfl
    have hH3y : H (n + 3) y = 2 * y * H (n + 2) y - 2 * ((n : ℝ) + 2) * H (n + 1) y := by
      change 2 * y * H (n + 2) y - 2 * (((n + 1 : ℕ) : ℝ) + 1) * H (n + 1) y = _
      push_cast; ring
    rw [hH3x, hH3y, hH2y]
    push_cast
    rw [hfac2]
    have h2n1 : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
    have h2n2 : (2 : ℝ) ^ (n + 2) ≠ 0 := by positivity
    have h2n3 : (2 : ℝ) ^ (n + 3) ≠ 0 := by positivity
    have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
    have hpow2 : (2 : ℝ) ^ (n + 2) = 2 * (2 : ℝ) ^ (n + 1) := by ring
    have hpow3 : (2 : ℝ) ^ (n + 3) = 4 * (2 : ℝ) ^ (n + 1) := by ring
    field_simp [hyx, hfac1, h2n1, h2n2, h2n3, hn2_ne]
    rw [hpow2, hpow3]
    ring

end OMA.S_mo_235369

theorem OMA.solution : type_of% @OMA.S_mo_235369.main :=
  OMA.S_mo_235369.hermite_cd_identity
