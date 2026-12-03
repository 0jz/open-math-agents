import OMAStatements.S_mo_435656

theorem OMA.solution : type_of% @OMA.S_mo_435656.main := by
  constructor
  · rintro G _ ⟨c, hc⟩
    have hc_one : c = 1 := by simpa using (hc 1 1).symm
    apply (commutator_eq_bot_iff G).2
    apply isMulCommutative_iff.2
    intro a b
    exact commutatorElement_eq_one_iff_mul_comm.mp ((hc a b).trans hc_one)
  · rw [Real.one_rpow]
    exact lt_irrefl 1
