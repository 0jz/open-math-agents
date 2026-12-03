import OMAStatements.S_mo_473444
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_473444.main :=
  fun _ hf hb z w => hf.apply_eq_apply_of_bounded hb z w
