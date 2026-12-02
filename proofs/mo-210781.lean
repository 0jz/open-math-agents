import OMAStatements.S_mo_210781

open OMA.S_mo_210781

theorem OMA.solution : type_of% @OMA.S_mo_210781.main := by
  intro R ε hR hε
  constructor
  · intro hblock
    have h11 := hblock 1 1 zero_le_one zero_le_one (by norm_num)
    obtain ⟨p, q, hp, hq, hpq, hRpq, t, _, _, hεpq⟩ := h11
    have hp2 : (2 : ℕ) ≤ p := hp.two_le
    have hq2 : (2 : ℕ) ≤ q := hq.two_le
    have hR2 : 1 ≤ R ^ 2 := by
      rcases hpq with hpne | hqne
      · have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (by omega : 3 ≤ p)
        nlinarith
      · have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast (by omega : 3 ≤ q)
        nlinarith
    have h1R : 1 ≤ R := by nlinarith
    refine ⟨h1R, ?_⟩
    split_ifs with hlt
    · have hnot33 : ¬ (3 ≤ p ∧ 3 ≤ q) := by
        rintro ⟨hp3, hq3⟩
        have hp3' : (3 : ℝ) ≤ p := by exact_mod_cast hp3
        have hq3' : (3 : ℝ) ≤ q := by exact_mod_cast hq3
        nlinarith
      have hdiff1 : (1 : ℝ) ≤ (((p : ℝ) - 2) - ((q : ℝ) - 2)) ^ 2 := by
        have hdiff_int : ((p : ℤ) - 2 - ((q : ℤ) - 2)) ≠ 0 := by omega
        have hsq : (1 : ℤ) ≤ ((p : ℤ) - 2 - ((q : ℤ) - 2)) ^ 2 := by
          rcases le_or_gt ((p : ℤ) - 2 - ((q : ℤ) - 2)) (-1) with h1 | h1
          · nlinarith
          · have : 1 ≤ (p : ℤ) - 2 - ((q : ℤ) - 2) := by omega
            nlinarith
        exact_mod_cast hsq
      nlinarith [sq_nonneg (((p : ℝ) - 2) + ((q : ℝ) - 2) - 2 * t)]
    · have h21 := hblock 2 1 (by norm_num) (by norm_num) (by norm_num)
      obtain ⟨p', q', hp', hq', hpq', _, t', _, _, hεpq'⟩ := h21
      have hp'2 : 2 ≤ p' := hp'.two_le
      have hq'2 : 2 ≤ q' := hq'.two_le
      have hne0 : ((p' : ℤ) - 2 - 2 * ((q' : ℤ) - 2)) ≠ 0 := by
        intro heq
        rcases eq_or_lt_of_le hq'2 with hq2eq | hq2gt
        · subst hq2eq
          have hp2eq : p' = 2 := by omega
          rcases hpq' with h | h
          · exact h hp2eq
          · exact h rfl
        · have heven : Even p' := ⟨q' - 1, by omega⟩
          have hp2eq : p' = 2 := (Nat.Prime.even_iff hp').mp heven
          omega
      have hsq : (1 : ℝ) ≤ (((p' : ℝ) - 2) - 2 * ((q' : ℝ) - 2)) ^ 2 := by
        have hsqz : (1 : ℤ) ≤ ((p' : ℤ) - 2 - 2 * ((q' : ℤ) - 2)) ^ 2 := by
          rcases le_or_gt ((p' : ℤ) - 2 - 2 * ((q' : ℤ) - 2)) (-1) with h1 | h1
          · nlinarith
          · have : 1 ≤ (p' : ℤ) - 2 - 2 * ((q' : ℤ) - 2) := by omega
            nlinarith
        exact_mod_cast hsqz
      nlinarith [sq_nonneg (5 * t' - 2 * ((p' : ℝ) - 2) - ((q' : ℝ) - 2))]
  · rintro ⟨h1R, hcond⟩ a b ha hb hab
    have hR2 : 1 ≤ R ^ 2 := by nlinarith
    have hden : 0 < a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (a - b)]
    split_ifs at hcond with hlt
    · rcases le_total b a with hba | hab'
      · refine ⟨3, 2, by decide, by decide, Or.inl (by decide),
          by rw [show ((↑(3 : ℕ) : ℝ) - 2) ^ 2 + ((↑(2 : ℕ) : ℝ) - 2) ^ 2 = 1 by norm_num]; exact hR2,
          a / (a ^ 2 + b ^ 2), div_nonneg ha hden.le, ?_, ?_⟩
        · have h1 : (a / (a ^ 2 + b ^ 2) * a) ^ 2 + (a / (a ^ 2 + b ^ 2) * b) ^ 2 =
              a ^ 2 / (a ^ 2 + b ^ 2) := by field_simp
          rw [h1, div_le_iff₀ hden]
          nlinarith
        · norm_num
          have h2 : (1 - a / (a ^ 2 + b ^ 2) * a) ^ 2 + (a / (a ^ 2 + b ^ 2) * b) ^ 2 =
              b ^ 2 / (a ^ 2 + b ^ 2) := by field_simp; ring
          rw [h2, div_le_iff₀ hden]
          nlinarith
      · refine ⟨2, 3, by decide, by decide, Or.inr (by decide),
          by rw [show ((↑(2 : ℕ) : ℝ) - 2) ^ 2 + ((↑(3 : ℕ) : ℝ) - 2) ^ 2 = 1 by norm_num]; exact hR2,
          b / (a ^ 2 + b ^ 2), div_nonneg hb hden.le, ?_, ?_⟩
        · have h1 : (b / (a ^ 2 + b ^ 2) * a) ^ 2 + (b / (a ^ 2 + b ^ 2) * b) ^ 2 =
              b ^ 2 / (a ^ 2 + b ^ 2) := by field_simp
          rw [h1, div_le_iff₀ hden]
          nlinarith
        · norm_num
          have h2 : (b / (a ^ 2 + b ^ 2) * a) ^ 2 + (1 - b / (a ^ 2 + b ^ 2) * b) ^ 2 =
              a ^ 2 / (a ^ 2 + b ^ 2) := by field_simp; ring
          rw [h2, div_le_iff₀ hden]
          nlinarith
    · have h2R2 : 2 ≤ R ^ 2 := not_lt.mp hlt
      by_cases h1 : 2 * b ≤ a
      · refine ⟨3, 2, by decide, by decide, Or.inl (by decide),
          by rw [show ((↑(3 : ℕ) : ℝ) - 2) ^ 2 + ((↑(2 : ℕ) : ℝ) - 2) ^ 2 = 1 by norm_num]; exact hR2,
          a / (a ^ 2 + b ^ 2), div_nonneg ha hden.le, ?_, ?_⟩
        · have h1' : (a / (a ^ 2 + b ^ 2) * a) ^ 2 + (a / (a ^ 2 + b ^ 2) * b) ^ 2 =
              a ^ 2 / (a ^ 2 + b ^ 2) := by field_simp
          rw [h1', div_le_iff₀ hden]
          nlinarith
        · norm_num
          have h2' : (1 - a / (a ^ 2 + b ^ 2) * a) ^ 2 + (a / (a ^ 2 + b ^ 2) * b) ^ 2 =
              b ^ 2 / (a ^ 2 + b ^ 2) := by field_simp; ring
          rw [h2', div_le_iff₀ hden]
          nlinarith
      · by_cases h2 : 2 * a ≤ b
        · refine ⟨2, 3, by decide, by decide, Or.inr (by decide),
            by rw [show ((↑(2 : ℕ) : ℝ) - 2) ^ 2 + ((↑(3 : ℕ) : ℝ) - 2) ^ 2 = 1 by norm_num]; exact hR2,
            b / (a ^ 2 + b ^ 2), div_nonneg hb hden.le, ?_, ?_⟩
          · have h1' : (b / (a ^ 2 + b ^ 2) * a) ^ 2 + (b / (a ^ 2 + b ^ 2) * b) ^ 2 =
                b ^ 2 / (a ^ 2 + b ^ 2) := by field_simp
            rw [h1', div_le_iff₀ hden]
            nlinarith
          · norm_num
            have h2' : (b / (a ^ 2 + b ^ 2) * a) ^ 2 + (1 - b / (a ^ 2 + b ^ 2) * b) ^ 2 =
                a ^ 2 / (a ^ 2 + b ^ 2) := by field_simp; ring
            rw [h2', div_le_iff₀ hden]
            nlinarith
        · have ha2b : a < 2 * b := not_le.mp h1
          have hb2a : b < 2 * a := not_le.mp h2
          refine ⟨3, 3, by decide, by decide, Or.inl (by decide),
            by rw [show ((↑(3 : ℕ) : ℝ) - 2) ^ 2 + ((↑(3 : ℕ) : ℝ) - 2) ^ 2 = 2 by norm_num]; exact h2R2,
            (a + b) / (a ^ 2 + b ^ 2), div_nonneg hab.le hden.le, ?_, ?_⟩
          · have h1' : ((a + b) / (a ^ 2 + b ^ 2) * a) ^ 2 +
                ((a + b) / (a ^ 2 + b ^ 2) * b) ^ 2 =
                (a + b) ^ 2 / (a ^ 2 + b ^ 2) := by field_simp
            rw [h1', div_le_iff₀ hden]
            nlinarith [sq_nonneg (a - b)]
          · norm_num
            have h2' : (1 - (a + b) / (a ^ 2 + b ^ 2) * a) ^ 2 +
                (1 - (a + b) / (a ^ 2 + b ^ 2) * b) ^ 2 =
                (a - b) ^ 2 / (a ^ 2 + b ^ 2) := by field_simp; ring
            rw [h2', div_le_iff₀ hden]
            have hprod : 0 ≤ (2 * a - b) * (2 * b - a) := by
              nlinarith
            nlinarith
