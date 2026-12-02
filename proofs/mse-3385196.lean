import OMAStatements.S_mse_3385196

theorem OMA.solution : type_of% @OMA.S_mse_3385196.main := by
  intro S hS k hk
  have hS' : (S : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
  have hden : (1 : ℚ) + 2 * (S : ℚ) ≠ 0 := by positivity
  unfold OMA.S_mse_3385196.similarity at hk
  simp only [Nat.gcd_one_left, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at hk
  field_simp [hS', hden] at hk
  have hq : ((2 * S) * (2 * S) : ℚ) = ((2 * S + 1) * k : ℚ) := by
    linarith
  have hnat : (2 * S) * (2 * S) = (2 * S + 1) * k := by exact_mod_cast hq
  have hcop : Nat.Coprime (2 * S + 1) (2 * S) := by
    simp [Nat.coprime_self_add_left]
  have hdvd : 2 * S + 1 ∣ (2 * S) * (2 * S) := ⟨k, hnat⟩
  have hdvd2 : 2 * S + 1 ∣ 2 * S := hcop.dvd_of_dvd_mul_left hdvd
  have hle : 2 * S + 1 ≤ 2 * S := Nat.le_of_dvd (by omega) hdvd2
  omega
