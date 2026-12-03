import OMAStatements.S_mo_233902
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_233902.main := by
  intro x y w v t hxy hw hv
  refine ⟨?_, ?_, ?_⟩
  · have h : y - x ≤ |t-x| + |t-y| := by
      linarith [le_abs_self (t-x), neg_le_abs (t-y)]
    calc
      min w v * (y-x) ≤ min w v * (|t-x| + |t-y|) :=
        mul_le_mul_of_nonneg_left h (le_min hw hv)
      _ = min w v * |t-x| + min w v * |t-y| := mul_add ..
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (min_le_left w v) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right (min_le_right w v) (abs_nonneg _))
  · intro h
    simp [min_eq_right h, abs_of_nonpos (sub_nonpos.mpr hxy)]
  · intro h
    simp [min_eq_left h, abs_of_nonneg (sub_nonneg.mpr hxy)]
