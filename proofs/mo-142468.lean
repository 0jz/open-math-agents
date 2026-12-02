import OMAStatements.S_mo_142468

namespace OMA.S_mo_142468

lemma bernoulli4_value : bernoulli 4 = (-1 / 30 : ℚ) := by
  have b0 : bernoulli' 0 = 1 := by rw [bernoulli'_def]; simp
  have b1 : bernoulli' 1 = (1 / 2 : ℚ) := by
    rw [bernoulli'_def]
    norm_num [Finset.sum_range_succ, b0]
  have b2 : bernoulli' 2 = (1 / 6 : ℚ) := by
    rw [bernoulli'_def]
    norm_num [Finset.sum_range_succ, b0, b1]
  have b3 : bernoulli' 3 = 0 := by
    have h : Nat.choose 3 2 = 3 := rfl
    rw [bernoulli'_def]
    norm_num [Finset.sum_range_succ, b0, b1, b2, h]
  have b4 : bernoulli' 4 = (-1 / 30 : ℚ) := by
    have h2 : Nat.choose 4 2 = 6 := rfl
    have h3 : Nat.choose 4 3 = 4 := rfl
    rw [bernoulli'_def]
    norm_num [Finset.sum_range_succ, b0, b1, b2, b3, h2, h3]
  norm_num [bernoulli, b4]

lemma E4_integral : HasPIntegralQExpansion 2
    ⇑(ModularForm.E (k := 4) (by decide))
    (fun n => if n = 0 then 1 else ((240 * ArithmeticFunction.sigma 3 n : ℕ) : ℚ)) := by
  intro n
  constructor
  · dsimp only
    rw [EisensteinSeries.E_qExpansion_coeff (by decide : 3 ≤ (4 : ℕ))
      (by decide : Even (4 : ℕ)) n, bernoulli4_value]
    split_ifs <;> push_cast <;> norm_num
  · change Nat.Coprime 2 (if n = 0 then 1 else ((240 * ArithmeticFunction.sigma 3 n : ℕ) : ℚ)).den
    split_ifs
    · decide
    · rw [Rat.den_natCast]
      exact Nat.coprime_one_right _

lemma levelTwo_weightThree_zero (g : ModularForm
    ((CongruenceSubgroup.Gamma0 2).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 3) : g = 0 := by
  apply ModularForm.eq_zero_of_neg_one_mem _ (by decide : Odd (3 : ℤ))
  refine ⟨-1, CongruenceSubgroup.Gamma0_mem.mpr (by simp), ?_⟩
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.SpecialLinearGroup.mapGL]

end OMA.S_mo_142468

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_142468.main) := by
  intro h
  rw [CongruenceSubgroup.Gamma_one_coe_eq_SL] at h
  obtain ⟨g, b, hb, hc⟩ := h 2 Nat.prime_two 4 (by norm_num) _ _ OMA.S_mo_142468.E4_integral
  have hg : g = 0 := OMA.S_mo_142468.levelTwo_weightThree_zero g
  have hb0 := (hb 0).1
  rw [hg, FunLike.coe_zero, UpperHalfPlane.qExpansion_zero, map_zero] at hb0
  have hb' : b 0 = 0 := by exact_mod_cast hb0.symm
  have hc0 := hc 0
  norm_num [hb', Int.ModEq] at hc0
