import OMAStatements.S_mo_410392
import Mathlib

namespace OMA.S_mo_410392

private theorem w_main :
    ∃ x : Fin 4 → ℝ × ℝ,
      (∀ k, 0 ≤ (x k).1 ∧ (x k).1 ≤ 1 ∧ 0 ≤ (x k).2 ∧ (x k).2 ≤ 1) ∧
      (∀ k l, k ≠ l →
        1 ≤ Real.sqrt (((x k).1 - (x l).1) ^ 2 + ((x k).2 - (x l).2) ^ 2)) ∧
      Int.floor ((1 + 4 * 1) / (Real.pi * 1 ^ 2)) + 1 < 4 := by
  refine ⟨![(0, 0), (1, 0), (0, 1), (1, 1)], ?_, ?_, ?_⟩
  · intro k
    fin_cases k <;> norm_num
  · intro k l hkl
    have hsq : (1 : ℝ) ≤ ((![((0 : ℝ), (0 : ℝ)), (1, 0), (0, 1), (1, 1)] k).1 -
        (![((0 : ℝ), (0 : ℝ)), (1, 0), (0, 1), (1, 1)] l).1) ^ 2 +
        ((![((0 : ℝ), (0 : ℝ)), (1, 0), (0, 1), (1, 1)] k).2 -
        (![((0 : ℝ), (0 : ℝ)), (1, 0), (0, 1), (1, 1)] l).2) ^ 2 := by
      fin_cases k <;> fin_cases l <;> simp_all <;> norm_num
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ _ := Real.sqrt_le_sqrt hsq
  · have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hlt : (1 + 4 * 1 : ℝ) / (Real.pi * 1 ^ 2) < 3 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    have hfl : Int.floor ((1 + 4 * 1 : ℝ) / (Real.pi * 1 ^ 2)) < 3 := Int.floor_lt.mpr (by exact_mod_cast hlt)
    omega

end OMA.S_mo_410392

theorem OMA.solution : type_of% @OMA.S_mo_410392.main := OMA.S_mo_410392.w_main
