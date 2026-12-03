import OMAStatements.S_mo_433591

theorem OMA.solution : type_of% @OMA.S_mo_433591.main := by
  intro n
  dsimp only
  refine ⟨(ZMod.natCast_self (n + 3)).symm, ?_, ?_⟩
  · intro i
    exact Nat.cast_add_one i
  · constructor
    · intro i j hij
      apply Fin.ext
      have h := congrArg (ZMod.val (n := n + 3)) hij
      simpa only [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt] using h
    · intro x
      let _ : NeZero (n + 3) := ⟨Nat.succ_ne_zero (n + 2)⟩
      exact ⟨⟨x.val, ZMod.val_lt x⟩, ZMod.natCast_zmod_val x⟩
