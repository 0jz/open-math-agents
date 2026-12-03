import OMAStatements.S_mo_231469
import Mathlib

open scoped Interval

lemma h_sq (x : ℝ) : (OMA.S_mo_231469.h x)^2 = (1 / 2 : ℝ) := by
  unfold OMA.S_mo_231469.h
  split_ifs <;> field_simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp at *
  all_goals norm_num

theorem OMA.solution : type_of% @OMA.S_mo_231469.main := by
  constructor
  · have heq : (fun x : ℝ => (OMA.S_mo_231469.h x)^2) = (fun _ : ℝ => (1 / 2 : ℝ)) := by
      funext x
      exact h_sq x
    rw [heq]
    simp
  · intro hcontra
    have hfirst : (∫ x in (0 : ℝ)..1, (OMA.S_mo_231469.h x)^2) = (1 / 2 : ℝ) := by
      have heq : (fun x : ℝ => (OMA.S_mo_231469.h x)^2) = (fun _ : ℝ => (1 / 2 : ℝ)) := by
        funext x
        exact h_sq x
      rw [heq]
      simp
    refine Nat.not_succ_le_zero ?right.n ?right.a
    all_goals linarith
