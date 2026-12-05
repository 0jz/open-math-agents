import OMAStatements.S_mo_188699

lemma OMA.swap_products_ne :
    Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ≠
      Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 := by
  intro h
  have he := congrArg (fun p : Equiv.Perm (Fin 3) => p 0) h
  change (1 : Fin 3) = 2 at he
  exact (by decide : (1 : Fin 3) ≠ 2) he

theorem OMA.solution : type_of% @OMA.S_mo_188699.main := by
  intro G _ f hf
  obtain ⟨a, ha⟩ := hf (Equiv.swap 0 1)
  obtain ⟨b, hb⟩ := hf (Equiv.swap 1 2)
  apply OMA.swap_products_ne
  rw [← ha, ← hb, ← map_mul, ← map_mul, mul_comm a b]
