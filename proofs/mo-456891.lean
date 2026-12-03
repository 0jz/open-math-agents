import OMAStatements.S_mo_456891

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_456891.main := by
  intro G _ _ f
  have translate_sum (x : G) : (∑ y : G, f (x + y)) = ∑ z : G, f z := by
    simpa only [Equiv.coe_addLeft] using Equiv.sum_comp (Equiv.addLeft x) f
  simp only [translate_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
