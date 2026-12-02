import OMAStatements.S_mo_461857
import Mathlib

open Polynomial in
noncomputable def OMA.w242F (t : ℝ) : Polynomial ℝ :=
  C 3 + C (6 * Real.exp (-4 * t)) * (X ^ 2 - 1) +
    C (Real.exp (-16 * t)) * (X ^ 4 - 6 * X ^ 2 + 3)

open Polynomial in
theorem OMA.w242F_eval (t x : ℝ) : (OMA.w242F t).eval x =
    3 + 6 * Real.exp (-4 * t) * (x ^ 2 - 1) + Real.exp (-16 * t) * (x ^ 4 - 6 * x ^ 2 + 3) := by
  simp [OMA.w242F]

open Polynomial in
theorem OMA.w242F_op (t x : ℝ) :
    (OMA.S_mo_461857.operator (OMA.S_mo_461857.operator (OMA.w242F t))).eval x =
    24 * Real.exp (-4 * t) * (x ^ 2 - 1) + 16 * Real.exp (-16 * t) * (x ^ 4 - 6 * x ^ 2 + 3) := by
  simp [OMA.S_mo_461857.operator, OMA.w242F, derivative_mul]
  ring

open Polynomial in
theorem OMA.w242F_deg (t : ℝ) : (OMA.w242F t).natDegree ≤ 4 := by
  unfold OMA.w242F
  compute_degree

theorem OMA.solution : type_of% @OMA.S_mo_461857.main := by
  refine ⟨OMA.w242F, OMA.w242F_deg, ?_, ?_, ?_⟩
  · intro x
    rw [OMA.w242F_eval]
    simp
    nlinarith [sq_nonneg (x ^ 2)]
  · intro t x
    have h : (fun s => (OMA.w242F s).eval x) = fun s =>
        3 + 6 * Real.exp (-4 * s) * (x ^ 2 - 1) + Real.exp (-16 * s) * (x ^ 4 - 6 * x ^ 2 + 3) := by
      funext s; exact OMA.w242F_eval s x
    rw [h, OMA.w242F_op]
    have h1 : HasDerivAt (fun s : ℝ => Real.exp (-4 * s)) (Real.exp (-4 * t) * (-4)) t := by
      have := ((hasDerivAt_id t).const_mul (-4 : ℝ)).exp
      simpa using this
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (-16 * s)) (Real.exp (-16 * t) * (-16)) t := by
      have := ((hasDerivAt_id t).const_mul (-16 : ℝ)).exp
      simpa using this
    have := (((h1.const_mul 6).mul_const (x ^ 2 - 1)).const_add 3).add
      (h2.mul_const (x ^ 4 - 6 * x ^ 2 + 3))
    exact this.congr_deriv (by ring)
  · refine ⟨Real.log (10 / 9) / 4, 0, ?_, ?_⟩
    · apply div_pos (Real.log_pos (by norm_num)) (by norm_num)
    · rw [OMA.w242F_eval]
      have e1 : Real.exp (-4 * (Real.log (10 / 9) / 4)) = 9 / 10 := by
        rw [show -4 * (Real.log (10 / 9) / 4) = Real.log (9 / 10) by
          rw [show (9 / 10 : ℝ) = (10 / 9)⁻¹ by norm_num, Real.log_inv]; ring]
        exact Real.exp_log (by norm_num)
      have e2 : Real.exp (-16 * (Real.log (10 / 9) / 4)) = (9 / 10) ^ 4 := by
        rw [show -16 * (Real.log (10 / 9) / 4) = Real.log ((9 / 10) ^ 4) by
          rw [Real.log_pow, show (9 / 10 : ℝ) = (10 / 9)⁻¹ by norm_num, Real.log_inv]; push_cast; ring]
        exact Real.exp_log (by norm_num)
      rw [e1, e2]
      norm_num

