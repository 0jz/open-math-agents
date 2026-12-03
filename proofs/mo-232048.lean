import OMAStatements.S_mo_232048

namespace OMA.P_mo_232048

open OMA.S_mo_232048

theorem solution : type_of% @OMA.S_mo_232048.main := by
  rintro ⟨y, hy⟩
  have heq : y ^ 3 = (PowerSeries.X : PowerSeries ℂ) ^ 2 := by
    exact (sub_eq_zero.mp hy).symm
  have hc0 : PowerSeries.coeff 0 y = 0 := by
    have h := congr_arg (PowerSeries.coeff 0) heq
    simp only [pow_succ, pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff,
      map_mul, PowerSeries.constantCoeff_X, mul_zero] at h
    have hz : PowerSeries.constantCoeff y = 0 := by
      rcases mul_eq_zero.mp h with h1 | h2
      · rcases mul_eq_zero.mp h1 with h1' | h1'
        · exact h1'
        · exact h1'
      · exact h2
    simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hz
  have hsq0 : PowerSeries.coeff 0 (y * y) = 0 := by
    rw [PowerSeries.coeff_mul]
    have h0 : Finset.antidiagonal 0 = {(0, 0)} := by decide
    rw [h0]
    simp [hc0]
  have hsq1 : PowerSeries.coeff 1 (y * y) = 0 := by
    rw [PowerSeries.coeff_mul]
    have h1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
    rw [h1]
    simp [hc0]
  have hcube2 : PowerSeries.coeff 2 (y ^ 3) = 0 := by
    rw [show y ^ 3 = y * (y * y) by ring, PowerSeries.coeff_mul]
    have h2 : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
    rw [h2]
    simp [hc0, hsq0, hsq1]
  have hX2 : PowerSeries.coeff 2 ((PowerSeries.X : PowerSeries ℂ) ^ 2) = 1 := by
    simp [PowerSeries.coeff_X_pow]
  have hcontra := congr_arg (PowerSeries.coeff 2) heq
  rw [hcube2, hX2] at hcontra
  norm_num at hcontra

end OMA.P_mo_232048

theorem OMA.solution : type_of% @OMA.S_mo_232048.main :=
  OMA.P_mo_232048.solution
