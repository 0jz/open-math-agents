import OMAStatements.S_mo_218827

theorem OMA.solution : type_of% @OMA.S_mo_218827.main := by
  intro steps hsteps hsum
  have parity : ∀ xs : List (ℤ × ℤ),
      (∀ v ∈ xs, v = (1,0) ∨ v = (-1,0) ∨ v = (0,1) ∨ v = (0,-1)) →
      (xs.map (fun v => v.1 + v.2)).sum % 2 = (xs.length : ℤ) % 2 := by
    intro xs
    induction xs with
    | nil => simp
    | cons v xs ih =>
      intro h
      have tailParity := ih (fun w hw => h w (List.mem_cons_of_mem v hw))
      have headParity : (v.1 + v.2) % 2 = 1 := by
        rcases h v (by simp) with hv | hv | hv | hv <;> rw [hv] <;> norm_num
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
      rw [Int.add_emod (v.1 + v.2), Int.add_emod (xs.length : ℤ), headParity, tailParity]
      simp [add_comm]
  simpa [hsum] using (parity steps hsteps).symm
