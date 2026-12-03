import OMAStatements.S_mo_176222

theorem OMA.solution : type_of% @OMA.S_mo_176222.main := by
  have count_eq_one (n : ℕ) : OMA.S_mo_176222.rowCount n = 1 := by
    unfold OMA.S_mo_176222.rowCount
    apply Fintype.card_eq_one_iff.mpr
    refine ⟨⟨id, fun _ _ h => h⟩, ?_⟩
    intro f
    exact Subtype.ext f.property.eq_id
  refine ⟨count_eq_one, ?_⟩
  intro q hq
  simpa only [count_eq_one, Nat.cast_one, one_mul, one_div] using
    tsum_geometric_of_norm_lt_one hq
