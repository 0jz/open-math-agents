import OMAStatements.S_mo_380524

theorem OMA.solution : type_of% @OMA.S_mo_380524.main := by
  intro G _ a b ha hb hne hfour
  have haInv : a⁻¹ = a := inv_eq_of_mul_eq_one_left (by simpa only [pow_two] using ha)
  have hbInv : b⁻¹ = b := inv_eq_of_mul_eq_one_left (by simpa only [pow_two] using hb)
  have hsquare : (a * b) ^ 2 ≠ 1 := by
    intro h
    apply hne
    calc
      a * b = (a * b)⁻¹ := eq_inv_of_mul_eq_one_left (by simpa only [pow_two] using h)
      _ = b * a := by rw [mul_inv_rev, hbInv, haInv]
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime_pow (p := 2) (n := 1) hsquare hfour
