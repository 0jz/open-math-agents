import OMAStatements.S_mo_242401

open scoped BigOperators
open Polynomial
open OMA.S_mo_242401

namespace MahlerCounterexample

abbrev rootsPair (t : ℝ) : Fin 2 → ℂ := ![(t : ℂ) * Complex.I, -((t : ℂ) * Complex.I)]

lemma norm_sub_int_mul (z : ℂ) (hz : z.re = 0) (m n : ℤ) (hm : m ≠ 0) :
    1 ≤ ‖(m : ℂ) - z * (n : ℂ)‖ := by
  have hr := Complex.abs_re_le_norm ((m : ℂ) - z * (n : ℂ))
  simp [Complex.sub_re, Complex.mul_re, hz] at hr
  have hm' : (1 : ℤ) ≤ |m| := by
    rcases le_total 0 m with h | h
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_nonpos h]; omega
  exact (by exact_mod_cast hm' : (1 : ℝ) ≤ |(m : ℝ)|).trans hr

lemma measure_linear (a b : ℂ) : (C a * X + C b).mahlerMeasure = max ‖a‖ ‖b‖ := by
  by_cases ha : a = 0
  · simp [ha]
  · exact mahlerMeasure_C_mul_X_add_C ha b

lemma pair_lower (t : ℝ) : 1 ≤ reducedMahlerMeasure 1 (rootsPair t) := by
  unfold reducedMahlerMeasure
  apply le_ciInf
  intro A
  have hdet : A.val.det ≠ 0 := A.det.ne_zero
  have hrow : A.val 0 0 ≠ 0 ∨ A.val 0 1 ≠ 0 := by
    by_contra! h
    exact hdet (by simp [Matrix.det_fin_two, h.1, h.2])
  have hfactor (i : Fin 2) : 1 ≤ (C ((A.val 0 0 : ℂ) - rootsPair t i * (A.val 1 0 : ℂ)) * X +
      C ((A.val 0 1 : ℂ) - rootsPair t i * (A.val 1 1 : ℂ))).mahlerMeasure := by
    have hi : (rootsPair t i).re = 0 := by fin_cases i <;> simp [rootsPair, Complex.mul_re]
    rw [measure_linear]
    rcases hrow with h | h
    · exact (norm_sub_int_mul _ hi _ _ h).trans (le_max_left _ _)
    · exact (norm_sub_int_mul _ hi _ _ h).trans (le_max_right _ _)
  simpa only [transformedPolynomial, map_one, one_mul, Fin.prod_univ_two, mahlerMeasure_mul] using
    (one_le_mul_of_one_le_of_one_le (hfactor 0) (hfactor 1))

lemma pair_discr (t : ℝ) : (transformedPolynomial 1 (rootsPair t) 1).discr = -(4 * (t : ℂ)^2) := by
  have hp : transformedPolynomial 1 (rootsPair t) 1 = X ^ 2 + C ((t : ℂ)^2) := by
    simp [transformedPolynomial, Fin.prod_univ_two, rootsPair]
    have hc : (C (t : ℂ) * C Complex.I)^2 = - C ((t : ℂ)^2) := by
      rw [← map_mul, ← map_pow, mul_pow, Complex.I_sq, mul_neg_one, map_neg]
    rw [show (X + -(C (t : ℂ) * C Complex.I)) * (X + C (t : ℂ) * C Complex.I) =
      X ^ 2 - (C (t : ℂ) * C Complex.I)^2 by ring, hc, sub_neg_eq_add, map_pow]
  rw [hp, discr_of_degree_eq_two]
  · simp only [coeff_X_pow, coeff_C, coeff_add]
    norm_num
  · rw [degree_add_eq_left_of_degree_lt (degree_C_le.trans_lt (by simp : (0 : WithBot ℕ) < (X ^ 2 : ℂ[X]).degree))]
    simp

end MahlerCounterexample

open MahlerCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_242401.main) := by
  intro h
  obtain ⟨c, e, hc, he, hbound⟩ := h 2 (by decide)
  let t : ℝ := Real.sqrt c / 4
  have ht : 0 < t := div_pos (Real.sqrt_pos.2 hc) (by norm_num)
  have ht2 : 4 * t ^ 2 = c / 4 := by
    dsimp [t]
    nlinarith [Real.sq_sqrt hc.le]
  have hd : (transformedPolynomial 1 (rootsPair t) 1).discr ≠ 0 := by
    rw [pair_discr]
    exact neg_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero _ (by exact_mod_cast ht.ne')))
  have hb := hbound 1 (rootsPair t) one_ne_zero hd
  have hr : 1 ≤ Real.rpow (reducedMahlerMeasure 1 (rootsPair t)) e :=
    Real.one_le_rpow (pair_lower t) he.le
  have hn : ‖(transformedPolynomial 1 (rootsPair t) 1).discr‖ = c / 4 := by
    rw [pair_discr, norm_neg, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le]
    simpa using ht2
  change c * Real.rpow (reducedMahlerMeasure 1 (rootsPair t)) e ≤ ‖(transformedPolynomial 1 (rootsPair t) 1).discr‖ at hb
  rw [hn] at hb
  nlinarith [mul_le_mul_of_nonneg_left hr hc.le]
