import OMAStatements.S_mo_108364

theorem OMA.solution : type_of% @OMA.S_mo_108364.main := by
  intro steps
  induction steps with
  | nil =>
      intro _
      rfl
  | cons v steps ih =>
      intro h
      have head : (v.1 + v.2) % 2 = (1 : ℤ) % 2 := by
        rcases h v (by simp) with hv | hv | hv | hv <;> rw [hv] <;> decide
      have tail := ih (fun w hw => h w (List.mem_cons_of_mem v hw))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
      rw [add_comm (v.1 + v.2) _, Int.add_emod _ (v.1 + v.2) 2, head, tail,
        Int.add_emod (steps.length : ℤ) 1 2]
