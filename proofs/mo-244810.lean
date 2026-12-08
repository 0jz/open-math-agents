import OMAStatements.S_mo_244810
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_244810 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_244810.main := by
  constructor
  · intro i
    fin_cases i <;>
      norm_num [f, jac, pderiv_mul, pderiv_pow, Pi.single_apply, Fin.ext_iff] <;> ring
  · intro p
    constructor
    · rintro ⟨hf, h⟩
      have hx : 5 * p 0 ^ 4 + 3 * p 0 ^ 2 * p 1 ^ 2 = 0 := by
        simpa [jac, eval_add, eval_mul, eval_pow] using h 0
      have hy : 5 * p 1 ^ 4 + 2 * p 0 ^ 3 * p 1 = 0 := by
        simpa [jac, eval_add, eval_mul, eval_pow] using h 1
      have hz : p 2 ^ 2 * p 4 ^ 2 = 0 := by
        simpa [jac, eval_mul, eval_pow] using h 3
      have hx0 : p 0 = 0 := by
        by_contra hn
        have h1 : p 0 ^ 2 * (5 * p 0 ^ 2 + 3 * p 1 ^ 2) = 0 := by
          linear_combination hx
        have h2 := (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hn)
        have hyn : p 1 ≠ 0 := by
          intro he
          rw [he] at h2
          have hh : (5 : ℂ) * p 0 ^ 2 = 0 := by simpa using h2
          exact (mul_ne_zero (by norm_num) (pow_ne_zero _ hn)) hh
        have h3 : p 1 * (5 * p 1 ^ 3 + 2 * p 0 ^ 3) = 0 := by
          linear_combination hy
        have h4 := (mul_eq_zero.mp h3).resolve_left hyn
        have h5 : 3 * p 1 ^ 2 = -5 * p 0 ^ 2 := by
          linear_combination h2
        have h6 : 5 * p 1 ^ 3 = -2 * p 0 ^ 3 := by
          linear_combination h4
        have hh5 := congrArg (fun t : ℂ => t ^ 3) h5
        have hh6 := congrArg (fun t : ℂ => t ^ 2) h6
        have hc : (3233 : ℂ) * p 0 ^ 6 = 0 := by
          linear_combination 25 * hh5 - 27 * hh6
        exact (mul_ne_zero (by norm_num) (pow_ne_zero _ hn)) hc
      have hy0 : p 1 = 0 := by
        rw [hx0] at hy
        have hh : (5 : ℂ) * p 1 ^ 4 = 0 := by simpa using hy
        by_contra hn
        exact (mul_ne_zero (by norm_num) (pow_ne_zero _ hn)) hh
      refine ⟨hx0, hy0, ?_⟩
      rcases mul_eq_zero.mp hz with h | h
      · exact Or.inl (by_contradiction fun hn => pow_ne_zero _ hn h)
      · exact Or.inr (by_contradiction fun hn => pow_ne_zero _ hn h)
    · rintro ⟨hx, hy, hz | hu⟩
      all_goals
        constructor
        · simp [f, eval_add, eval_mul, eval_pow, hx, hy, *]
        · intro i
          fin_cases i <;> simp [jac, eval_add, eval_mul, eval_pow, hx, hy, *]
