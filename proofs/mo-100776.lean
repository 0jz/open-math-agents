import OMAStatements.S_mo_100776

-- Problem: mo-100776
-- Credit: @green-notes

theorem OMA.solution : type_of% @OMA.S_mo_100776.main :=
  fun _ hf => Complex.exists_root hf
