import OMAStatements.S_arxiv_2206_12057
import Mathlib

open OMA.S_arxiv_2206_12057

theorem OMA.aux_hs2 : radical ^ 2 = -3 := by
  unfold radical
  rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem OMA.aux_hroot : root ^ 2 = (-1 + radical) / 2 := by
  have hw : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hr : root = 1 / 2 + ((Real.sqrt 3 : ℝ) : ℂ) / 2 * Complex.I := by
    unfold root
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_three,
      Real.sin_pi_div_three]
    push_cast
    ring
  rw [hr]
  unfold radical
  linear_combination (Complex.I ^ 2 / 4) * hw + (3 / 4 : ℂ) * Complex.I_sq

set_option maxHeartbeats 4000000 in
theorem OMA.aux_mat (t s : ℂ) (ht : t ≠ 0) (hs2 : s ^ 2 = -3) (i j : Fin 9) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) i j =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      (((-1 + s) / 2) / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      (((-1 + s) / 2) / t ^ 2 - ((-1 + s) / 2) + t ^ 2) • adoMatrix t s) i j := by
  have hs3 : s ^ 3 = -3 * s := by linear_combination s * hs2
  fin_cases i <;> fin_cases j
  all_goals
    simp [adoMatrix, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.smul_apply,
      Matrix.neg_apply]
  all_goals (try field_simp)
  all_goals (try ring_nf)
  all_goals (try simp only [hs2, hs3])
  all_goals (try ring)

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_12057.main := by
  intro t ht R
  have e3 : ∀ M : Matrix (Fin 9) (Fin 9) ℂ, M ^ 3 = M * M * M := fun M => by
    rw [pow_succ, pow_succ, pow_one]
  rw [e3, pow_two R, OMA.aux_hroot]
  ext i j
  exact OMA.aux_mat t radical ht OMA.aux_hs2 i j
