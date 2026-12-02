import OMAStatements.S_mse_3626640
import Mathlib

open OMA.S_mse_3626640

theorem OMA.solution : type_of% @OMA.S_mse_3626640.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    unfold IsSolution
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by decide, by decide, by decide, by omega, by norm_num⟩
