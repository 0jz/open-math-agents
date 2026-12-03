import OMAStatements.S_mo_202834
import Mathlib

 theorem OMA.solution : type_of% @OMA.S_mo_202834.main := by
  intro K _ σ z w
  simp only [map_sub]
  ring
