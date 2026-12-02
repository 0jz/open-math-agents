import OMAStatements.S_mo_354390
import Mathlib

private lemma bounds (x y z w : ℝ) (h : x - 2*y + z - w = 0) :
    -2 ≤ ⌊x⌋ - 2*⌊y⌋ + ⌊z⌋ - ⌊w⌋ ∧ ⌊x⌋ - 2*⌊y⌋ + ⌊z⌋ - ⌊w⌋ ≤ 3 := by
  constructor <;> by_contra! hn <;> push_cast at *
  · have hh : (⌊x⌋ : ℝ) - 2*⌊y⌋ + ⌊z⌋ - ⌊w⌋ ≤ -3 := by exact_mod_cast (show ⌊x⌋ - 2*⌊y⌋ + ⌊z⌋ - ⌊w⌋ ≤ -3 by omega)
    linarith [Int.lt_floor_add_one x, Int.lt_floor_add_one z, Int.floor_le y, Int.floor_le w]
  · have hh : (4 : ℝ) ≤ (⌊x⌋ : ℝ) - 2*⌊y⌋ + ⌊z⌋ - ⌊w⌋ := by exact_mod_cast (show 4 ≤ ⌊x⌋ - 2*⌊y⌋ + ⌊z⌋ - ⌊w⌋ by omega)
    linarith [Int.floor_le x, Int.floor_le z, Int.lt_floor_add_one y, Int.lt_floor_add_one w]

theorem OMA.solution : type_of% @OMA.S_mo_354390.main := by
  intro a _ ha n
  have h : a^(n+3) - 2*a^(n+2) + a^(n+1) - a^n = 0 := by
    simp only [pow_add]
    linear_combination a^n * ha
  apply Finset.prod_eq_zero (Finset.mem_Icc.mpr (bounds _ _ _ _ h))
  exact sub_self _
