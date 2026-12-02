import OMAReductions.R_OeisA218656_conjecture_2_R1_H2_R1
import Mathlib

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_OeisA218656_conjecture_2_R1_H2_R1.H1 := by
  intro n _ _
  refine (?_ : ∃ x ∈ [1, 2, 4, 5, 7, 8, 23, 25, 34, 37, 51, 55, 58, 74, 80, 85, 97], _).imp fun _ => (·.2)
  interval_cases n <;> norm_num
