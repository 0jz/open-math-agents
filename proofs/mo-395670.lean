import OMAStatements.S_mo_395670

open Polynomial IntermediateField

theorem OMA.solution : type_of% @OMA.S_mo_395670.main := by
  have h3 : ‖(3 : ℚ_[3])‖ = 3⁻¹ := by simpa using Padic.norm_p (p := 3)
  have noroot : ∀ (x c : ℚ_[3]) (k : ℕ), ‖c‖ = 3⁻¹ → 2 ≤ k → x ^ k ≠ c := by
    intro x c k hc hk hxk
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [zero_pow (by omega)] at hxk
      rw [← hxk, norm_zero] at hc
      norm_num at hc
    have hn := Padic.norm_eq_zpow_neg_valuation hx0
    push_cast at hn
    have h2 : ‖x‖ ^ k = (3:ℝ)⁻¹ := by rw [← norm_pow, hxk, hc]
    rw [hn, ← zpow_natCast, ← zpow_mul] at h2
    have h4 : (3:ℝ) ^ (-x.valuation * (k:ℤ)) = (3:ℝ) ^ (-1 : ℤ) := by rw [h2, zpow_neg_one]
    have h5 := zpow_right_injective₀ (by norm_num : (0:ℝ) < 3) (by norm_num) h4
    have h6 : x.valuation * (k:ℤ) = 1 := by linarith
    have h7 : (k:ℤ) = 1 := Int.eq_one_of_dvd_one (by positivity) ⟨x.valuation, by linarith⟩
    omega
  have : CharZero (AlgebraicClosure ℚ_[3]) :=
    charZero_of_injective_algebraMap (algebraMap ℚ_[3] _).injective
  have h3L : (algebraMap ℚ_[3] (AlgebraicClosure ℚ_[3])) 3 = 3 := by
    simpa using map_natCast (algebraMap ℚ_[3] (AlgebraicClosure ℚ_[3])) 3
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (3 : AlgebraicClosure ℚ_[3]) (by norm_num : 0 < 3)
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : AlgebraicClosure ℚ_[3]) (by norm_num : 0 < 2)
  obtain ⟨γ, hγ⟩ : ∃ γ : AlgebraicClosure ℚ_[3], γ = α * (β - 1) / 2 := ⟨_, rfl⟩
  have hγ3 : γ ^ 3 = 3 := by
    rw [hγ]; linear_combination hα + (α ^ 3 * (β - 3) / 8) * hβ
  have hirr3 : Irreducible (X ^ 3 - C 3 : ℚ_[3][X]) := by
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · rw [natDegree_X_pow_sub_C]; decide
    · intro x hx
      have hx' : eval x (X ^ 3 - C 3 : ℚ_[3][X]) = 0 := hx
      simp only [eval_sub, eval_pow, eval_X, eval_C] at hx'
      exact noroot x 3 3 h3 (by norm_num) (by linear_combination hx')
  have hirr2 : Irreducible (X ^ 2 + C 3 : ℚ_[3][X]) := by
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · rw [natDegree_X_pow_add_C]; decide
    · intro x hx
      have hx' : eval x (X ^ 2 + C 3 : ℚ_[3][X]) = 0 := hx
      simp only [eval_add, eval_pow, eval_X, eval_C] at hx'
      exact noroot x (-3) 2 (by rw [norm_neg, h3]) le_rfl (by linear_combination hx')
  have fin3 : ∀ x : AlgebraicClosure ℚ_[3], x ^ 3 = 3 →
      Module.finrank ℚ_[3] ℚ_[3]⟮x⟯ = 3 ∧ FiniteDimensional ℚ_[3] ℚ_[3]⟮x⟯ := by
    intro x hx
    have hroot : aeval x (X ^ 3 - C 3 : ℚ_[3][X]) = 0 := by simp [hx, h3L]
    have hmon : (X ^ 3 - C 3 : ℚ_[3][X]).Monic := monic_X_pow_sub_C _ (by norm_num)
    have hint : IsIntegral ℚ_[3] x := ⟨_, hmon, hroot⟩
    refine ⟨?_, IntermediateField.adjoin.finiteDimensional hint⟩
    rw [IntermediateField.adjoin.finrank hint,
      ← minpoly.eq_of_irreducible_of_monic hirr3 hroot hmon, natDegree_X_pow_sub_C]
  have fin2 : Module.finrank ℚ_[3] ℚ_[3]⟮β⟯ = 2 := by
    have hroot : aeval β (X ^ 2 + C 3 : ℚ_[3][X]) = 0 := by simp [hβ, h3L]
    have hmon : (X ^ 2 + C 3 : ℚ_[3][X]).Monic := monic_X_pow_add_C _ (by norm_num)
    have hint : IsIntegral ℚ_[3] β := ⟨_, hmon, hroot⟩
    rw [IntermediateField.adjoin.finrank hint,
      ← minpoly.eq_of_irreducible_of_monic hirr2 hroot hmon, natDegree_X_pow_add_C]
  obtain ⟨hE1, fE1⟩ := fin3 α hα
  obtain ⟨hE2, fE2⟩ := fin3 γ hγ3
  have disj : ∀ K : IntermediateField ℚ_[3] (AlgebraicClosure ℚ_[3]),
      Module.finrank ℚ_[3] K = 3 → K ⊓ ℚ_[3]⟮β⟯ = ⊥ := by
    intro K hK
    apply IntermediateField.finrank_eq_one_iff.mp
    have d1 := IntermediateField.finrank_dvd_of_le_right (inf_le_left : K ⊓ ℚ_[3]⟮β⟯ ≤ K)
    have d2 := IntermediateField.finrank_dvd_of_le_right
      (inf_le_right : K ⊓ ℚ_[3]⟮β⟯ ≤ ℚ_[3]⟮β⟯)
    rw [hK] at d1
    rw [fin2] at d2
    have d3 : Module.finrank ℚ_[3] ↥(K ⊓ ℚ_[3]⟮β⟯) ∣ 1 := by
      simpa using Nat.dvd_gcd d1 d2
    exact Nat.dvd_one.mp d3
  refine ⟨ℚ_[3]⟮β⟯, ℚ_[3]⟮α⟯, ℚ_[3]⟮γ⟯, fin2, fE1, fE2, disj _ hE1, disj _ hE2, ?_,
    by rw [hE1]; norm_num, by rw [hE2]; norm_num⟩
  rw [IntermediateField.adjoin_simple_le_iff]
  have hαm : α ∈ ℚ_[3]⟮α⟯ ⊔ ℚ_[3]⟮γ⟯ :=
    (le_sup_left : ℚ_[3]⟮α⟯ ≤ _) (IntermediateField.mem_adjoin_simple_self ℚ_[3] α)
  have hγm : γ ∈ ℚ_[3]⟮α⟯ ⊔ ℚ_[3]⟮γ⟯ :=
    (le_sup_right : ℚ_[3]⟮γ⟯ ≤ _) (IntermediateField.mem_adjoin_simple_self ℚ_[3] γ)
  have hα0 : α ≠ 0 := by rintro rfl; norm_num at hα
  have hβeq : β = (γ + γ) * α⁻¹ + 1 := by
    rw [hγ, show α * (β - 1) / 2 + α * (β - 1) / 2 = α * (β - 1) by ring, mul_comm α,
      mul_assoc, mul_inv_cancel₀ hα0, mul_one]
    ring
  rw [hβeq]
  exact add_mem (mul_mem (add_mem hγm hγm) (inv_mem hαm)) (one_mem _)
