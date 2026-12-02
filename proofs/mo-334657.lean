import OMAStatements.S_mo_334657
import Mathlib

open Polynomial OMA.S_mo_334657

private lemma ep (z : ℂ) : P.eval z = (z ^ 5 - z) ^ 4 := by simp [P]
private lemma dp (z : ℂ) : (derivative P).eval z = 4 * (z ^ 5 - z) ^ 3 * (5 * z ^ 4 - 1) := by
  simp [P, Polynomial.derivative_pow] <;> ring
private lemma val (z : ℂ) (h : 5 * z ^ 4 - 1 = 0) : P.eval z = 256 / 3125 := by
  have h4 : z ^ 4 = 1 / 5 := by linear_combination h / 5
  rw [ep, show z ^ 5 - z = z * (z ^ 4 - 1) by ring, mul_pow, h4]
  norm_num

theorem OMA.solution : type_of% @OMA.S_mo_334657.main := by
  constructor
  · ext v
    change (∃ c : ℂ, (derivative P).eval c = 0 ∧ P.eval c = v) ↔ v = 0 ∨ v = 256 / 3125
    constructor
    · rintro ⟨c, hc, rfl⟩
      rw [dp] at hc
      rcases mul_eq_zero.mp hc with h | h
      · left
        rcases mul_eq_zero.mp h with h | h
        · norm_num at h
        · rw [ep, pow_succ _ 3, h, zero_mul]
      · exact Or.inr (val c h)
    · rintro (rfl | rfl)
      · exact ⟨0, by simp [dp], by simp [ep]⟩
      · obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (X ^ 4 - C (1 / 5 : ℂ)) (by
          rw [degree_sub_eq_left_of_degree_lt (by simp)]
          simp)
        have h : z ^ 4 = 1 / 5 := by simpa [Polynomial.IsRoot, sub_eq_zero] using hz
        have hh : 5 * z ^ 4 - 1 = 0 := by rw [h]; norm_num
        exact ⟨z, by simp [dp, hh], val z hh⟩
  · intro x hx
    rw [ep, sub_eq_zero.mp hx]
    norm_num
