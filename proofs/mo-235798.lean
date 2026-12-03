import OMAStatements.S_mo_235798

theorem OMA.solution : type_of% @OMA.S_mo_235798.main := by
  intro κ hκ
  have htwo : (2 : Cardinal) ≤ κ :=
    (Cardinal.ofNat_le_aleph0 (n := 2)).trans hκ
  have hmul : 2 * κ = κ :=
    Cardinal.mul_eq_right hκ htwo (OfNat.ofNat_ne_zero 2)
  exact ⟨(one_mul κ).trans hmul.symm, OfNat.one_ne_ofNat 2⟩
