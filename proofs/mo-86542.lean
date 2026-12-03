import OMAStatements.S_mo_86542
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_86542.main := fun _ _ _ _ hs hne =>
  hs.extremePoints_nonempty hne
