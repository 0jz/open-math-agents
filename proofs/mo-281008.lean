import OMAStatements.S_mo_281008

open OMA.S_mo_281008

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_281008.main) := by
  rintro ⟨c, hc, h⟩
  set m : ℕ := max 2 (Nat.ceil (64 / c ^ 2) + 4)
  have hm2 : 2 ≤ m := le_max_left _ _
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_gt : 64 / c ^ 2 < (m : ℝ) := by
    have h1 : (Nat.ceil (64 / c ^ 2) + 4 : ℕ) ≤ m := le_max_right _ _
    have h2 : 64 / c ^ 2 ≤ (Nat.ceil (64 / c ^ 2) : ℝ) := Nat.le_ceil _
    have h3 : ((Nat.ceil (64 / c ^ 2) + 4 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast h1
    push_cast at h3
    linarith
  let i0 : Fin m := ⟨0, by omega⟩
  let x : Fin m → ℝ := fun i => if i = i0 then 1 else 0
  have hx : ∀ i : Fin m, 0 ≤ x i ∧ x i ≤ 1 := fun i => by
    dsimp only [x]
    split_ifs <;> constructor <;> norm_num
  have hsum : ∑ i : Fin m, x i = 1 := by
    dsimp only [x]
    simp
  have hmean : sampleMean m 1 x = 1 / (m : ℝ) := by
    simp [sampleMean, hsum]
  set ε : ℝ := (m : ℝ) - 1
  have hε : 0 < ε := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    linarith
  have hbound := h m 1 x Nat.one_pos (by omega) hx ε hε
  have htail : (1 : ℝ) / (m : ℝ) ≤ sampleTail m 1 x ε := by
    unfold sampleTail
    rw [Nat.choose_one_right]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hmem : ({i0} : Finset (Fin m)) ∈
        ((Finset.univ : Finset (Fin m)).powersetCard 1).filter
          (fun S => (1 + ε) * sampleMean m 1 x ≤ S.sum x) := by
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, Finset.card_singleton _⟩, ?_⟩
      rw [hmean, Finset.sum_singleton]
      dsimp only [x, ε]
      rw [if_pos rfl]
      have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
      have : (1 + ((m : ℝ) - 1)) * (1 / (m : ℝ)) = 1 := by field_simp [hm_ne]; ring
      linarith
    have hpos : 1 ≤ (((Finset.univ : Finset (Fin m)).powersetCard 1).filter
        (fun S => (1 + ε) * sampleMean m 1 x ≤ S.sum x)).card :=
      Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨{i0}, hmem⟩)
    exact_mod_cast hpos
  have hle : (1 : ℝ) / (m : ℝ) ≤ Real.exp (-c * ε ^ 2 * sampleMean m 1 x) :=
    htail.trans hbound
  set t : ℝ := c * ((m : ℝ) - 1) ^ 2 / (m : ℝ)
  have hexp_eq : -c * ε ^ 2 * sampleMean m 1 x = -t := by
    rw [hmean]; simp only [t, ε]; ring
  rw [hexp_eq, Real.exp_neg, one_div] at hle
  have hexp_le : Real.exp t ≤ (m : ℝ) :=
    (inv_le_inv₀ hm_pos (Real.exp_pos t)).mp hle
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have ht_ge : c * (m : ℝ) / 4 ≤ t := by
    dsimp only [t]
    rw [le_div_iff₀ hm_pos]
    have hsq : (m : ℝ) ^ 2 ≤ 4 * ((m : ℝ) - 1) ^ 2 := by nlinarith
    nlinarith
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht_ge
  have hexp_half : t / 2 < Real.exp (t / 2) := by
    linarith [Real.add_one_le_exp (t / 2)]
  have hexp_sq : (t / 2) ^ 2 < Real.exp t := by
    have hsq := sq_lt_sq' (by linarith [Real.exp_pos (t / 2)]) hexp_half
    have hadd : (Real.exp (t / 2)) ^ 2 = Real.exp t := by
      rw [sq, ← Real.exp_add, add_halves]
    linarith
  have hm_lt : (m : ℝ) < (t / 2) ^ 2 := by
    have hcm : 64 < c ^ 2 * (m : ℝ) := by
      have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
      have := (div_lt_iff₀ hc2).mp hm_gt
      linarith
    have h1 : (m : ℝ) < (c * (m : ℝ) / 8) ^ 2 := by
      have : 64 * (m : ℝ) < c ^ 2 * (m : ℝ) ^ 2 := by nlinarith
      nlinarith
    have h2 : (c * (m : ℝ) / 8) ^ 2 ≤ (t / 2) ^ 2 := by
      have h3 : c * (m : ℝ) / 8 ≤ t / 2 := by linarith
      exact pow_le_pow_left₀ (by positivity) h3 2
    linarith
  linarith
