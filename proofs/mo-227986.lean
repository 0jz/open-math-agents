import OMAStatements.S_mo_227986
import Mathlib

 theorem OMA.solution : type_of% @OMA.S_mo_227986.main := by
  intro C
  let t : ℝ := max C 0 + 1
  have ht : 0 < t := by
    dsimp [t]
    have h : 0 ≤ max C 0 := le_max_right C 0
    linarith
  have hCt : C < t := by
    dsimp [t]
    have h : C ≤ max C 0 := le_max_left C 0
    linarith
  refine ⟨t, ht, ?_⟩
  apply (div_lt_one ht).2
  exact hCt
