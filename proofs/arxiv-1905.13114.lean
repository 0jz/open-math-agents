import OMAStatements.S_arxiv_1905_13114

open OMA.S_arxiv_1905_13114

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_13114.main := by
  intro α β hα hαβ z hz
  have hlogα : 0 < Real.log ‖α‖ := Real.log_pos hα
  have hβ : 1 < ‖β‖ := lt_of_lt_of_le hα hαβ
  have hlogβ : 0 < Real.log ‖β‖ := Real.log_pos hβ
  have hden : 0 < Real.log ‖α‖ + Real.log ‖β‖ := add_pos hlogα hlogβ
  have hk1 : 0 < k₁ α β := div_pos hlogα hden
  have hk2 : 0 < k₂ α β := div_pos hlogβ hden
  let g : ℝ → ℝ := fun s =>
    ‖z.1‖ ^ 2 * s ^ (-2 * k₁ α β) + ‖z.2‖ ^ 2 * s ^ (-2 * k₂ α β)
  have hz_pos : 0 < ‖z.1‖ ^ 2 ∨ 0 < ‖z.2‖ ^ 2 := by
    by_contra h
    push_neg at h
    have h1 : z.1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h.1 (sq_nonneg _)))
    have h2 : z.2 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h.2 (sq_nonneg _)))
    exact hz (Prod.ext h1 h2)
  have hanti : StrictAntiOn g (Set.Ioi 0) := by
    intro s hs t ht hst
    have hs0 : 0 < s := hs
    have ht0 : 0 < t := ht
    have hp1 : t ^ (-2 * k₁ α β) < s ^ (-2 * k₁ α β) :=
      Real.rpow_lt_rpow_of_neg hs0 hst (by linarith)
    have hp2 : t ^ (-2 * k₂ α β) < s ^ (-2 * k₂ α β) :=
      Real.rpow_lt_rpow_of_neg hs0 hst (by linarith)
    dsimp only [g]
    rcases hz_pos with h1 | h2
    · have ha : ‖z.1‖ ^ 2 * t ^ (-2 * k₁ α β) < ‖z.1‖ ^ 2 * s ^ (-2 * k₁ α β) :=
        mul_lt_mul_of_pos_left hp1 h1
      have hb : ‖z.2‖ ^ 2 * t ^ (-2 * k₂ α β) ≤ ‖z.2‖ ^ 2 * s ^ (-2 * k₂ α β) :=
        mul_le_mul_of_nonneg_left hp2.le (sq_nonneg _)
      linarith
    · have ha : ‖z.1‖ ^ 2 * t ^ (-2 * k₁ α β) ≤ ‖z.1‖ ^ 2 * s ^ (-2 * k₁ α β) :=
        mul_le_mul_of_nonneg_left hp1.le (sq_nonneg _)
      have hb : ‖z.2‖ ^ 2 * t ^ (-2 * k₂ α β) < ‖z.2‖ ^ 2 * s ^ (-2 * k₂ α β) :=
        mul_lt_mul_of_pos_left hp2 h2
      linarith
  let m : ℝ := min (2 * k₁ α β) (2 * k₂ α β)
  have hm_pos : 0 < m := lt_min (by linarith) (by linarith)
  have hm1 : m ≤ 2 * k₁ α β := min_le_left _ _
  have hm2 : m ≤ 2 * k₂ α β := min_le_right _ _
  let c : ℝ := max (‖z.1‖ ^ 2) (‖z.2‖ ^ 2)
  have hc_pos : 0 < c := by
    rcases hz_pos with h1 | h2
    · exact lt_of_lt_of_le h1 (le_max_left _ _)
    · exact lt_of_lt_of_le h2 (le_max_right _ _)
  let a : ℝ := min 1 (c ^ (1 / m))
  have ha_pos : 0 < a := lt_min zero_lt_one (Real.rpow_pos_of_pos hc_pos _)
  have ha_le1 : a ≤ 1 := min_le_left _ _
  have hga : 1 ≤ g a := by
    have hpow_ge : ∀ k : ℝ, m ≤ 2 * k → a ^ (-m) ≤ a ^ (-2 * k) := fun k hk => by
      exact Real.rpow_le_rpow_of_exponent_ge ha_pos ha_le1 (by linarith)
    have h1 : c * a ^ (-m) ≤ g a := by
      have hp1 := hpow_ge (k₁ α β) hm1
      have hp2 := hpow_ge (k₂ α β) hm2
      have hterm1 : ‖z.1‖ ^ 2 * a ^ (-m) ≤ ‖z.1‖ ^ 2 * a ^ (-2 * k₁ α β) :=
        mul_le_mul_of_nonneg_left hp1 (sq_nonneg _)
      have hterm2 : ‖z.2‖ ^ 2 * a ^ (-m) ≤ ‖z.2‖ ^ 2 * a ^ (-2 * k₂ α β) :=
        mul_le_mul_of_nonneg_left hp2 (sq_nonneg _)
      have hnn1 : 0 ≤ ‖z.1‖ ^ 2 * a ^ (-2 * k₁ α β) :=
        mul_nonneg (sq_nonneg _) (Real.rpow_nonneg ha_pos.le _)
      have hnn2 : 0 ≤ ‖z.2‖ ^ 2 * a ^ (-2 * k₂ α β) :=
        mul_nonneg (sq_nonneg _) (Real.rpow_nonneg ha_pos.le _)
      dsimp only [g, c]
      rcases le_total (‖z.1‖ ^ 2) (‖z.2‖ ^ 2) with hle | hle
      · rw [max_eq_right hle]; linarith
      · rw [max_eq_left hle]; linarith
    have ham : c⁻¹ ≤ a ^ (-m) := by
      have ha_le : a ≤ c ^ (1 / m) := min_le_right _ _
      calc c⁻¹ = (c ^ (1 / m)) ^ (-m) := by
            rw [← Real.rpow_mul hc_pos.le]
            have : 1 / m * (-m) = -1 := by field_simp [hm_pos.ne']
            rw [this, Real.rpow_neg_one]
        _ ≤ a ^ (-m) := Real.rpow_le_rpow_of_nonpos ha_pos ha_le (by linarith)
    have h2 : 1 ≤ c * a ^ (-m) := by
      calc (1 : ℝ) = c * c⁻¹ := (mul_inv_cancel₀ hc_pos.ne').symm
        _ ≤ c * a ^ (-m) := mul_le_mul_of_nonneg_left ham hc_pos.le
    exact h2.trans h1
  let S : ℝ := ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2
  have hS_pos : 0 < S := by
    dsimp only [S]
    rcases hz_pos with h1 | h2
    · linarith [sq_nonneg ‖z.2‖]
    · linarith [sq_nonneg ‖z.1‖]
  let b : ℝ := max 1 (S ^ (1 / m))
  have hb_ge1 : 1 ≤ b := le_max_left _ _
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb_ge1
  have hab : a ≤ b := ha_le1.trans hb_ge1
  have hgb : g b ≤ 1 := by
    have hpow_le : ∀ k : ℝ, m ≤ 2 * k → b ^ (-2 * k) ≤ b ^ (-m) := fun k hk =>
      Real.rpow_le_rpow_of_exponent_le hb_ge1 (by linarith)
    have h1 : g b ≤ S * b ^ (-m) := by
      have hp1 := hpow_le (k₁ α β) hm1
      have hp2 := hpow_le (k₂ α β) hm2
      dsimp only [g, S]
      have hterm1 : ‖z.1‖ ^ 2 * b ^ (-2 * k₁ α β) ≤ ‖z.1‖ ^ 2 * b ^ (-m) :=
        mul_le_mul_of_nonneg_left hp1 (sq_nonneg _)
      have hterm2 : ‖z.2‖ ^ 2 * b ^ (-2 * k₂ α β) ≤ ‖z.2‖ ^ 2 * b ^ (-m) :=
        mul_le_mul_of_nonneg_left hp2 (sq_nonneg _)
      linarith
    have hbm : b ^ (-m) ≤ S⁻¹ := by
      have hb_ge : S ^ (1 / m) ≤ b := le_max_right _ _
      calc b ^ (-m) ≤ (S ^ (1 / m)) ^ (-m) :=
            Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hS_pos _) hb_ge (by linarith)
        _ = S⁻¹ := by
            rw [← Real.rpow_mul hS_pos.le]
            have : 1 / m * (-m) = -1 := by field_simp [hm_pos.ne']
            rw [this, Real.rpow_neg_one]
    have h2 : S * b ^ (-m) ≤ 1 := by
      calc S * b ^ (-m) ≤ S * S⁻¹ := mul_le_mul_of_nonneg_left hbm hS_pos.le
        _ = 1 := mul_inv_cancel₀ hS_pos.ne'
    exact h1.trans h2
  have hcont : ContinuousOn g (Set.Icc a b) := by
    intro s hs
    have hs_ne : s ≠ 0 := (lt_of_lt_of_le ha_pos hs.1).ne'
    have h1 : ContinuousAt (fun x : ℝ => ‖z.1‖ ^ 2 * x ^ (-2 * k₁ α β)) s :=
      continuousAt_const.mul (Real.continuousAt_rpow_const s _ (Or.inl hs_ne))
    have h2 : ContinuousAt (fun x : ℝ => ‖z.2‖ ^ 2 * x ^ (-2 * k₂ α β)) s :=
      continuousAt_const.mul (Real.continuousAt_rpow_const s _ (Or.inl hs_ne))
    exact (h1.add h2).continuousWithinAt
  obtain ⟨s, hs_mem, hgs⟩ := intermediate_value_Icc' hab hcont ⟨hgb, hga⟩
  have hs_pos : 0 < s := lt_of_lt_of_le ha_pos hs_mem.1
  refine ⟨s, ⟨hs_pos, hgs⟩, fun t ⟨ht_pos, hgt⟩ => ?_⟩
  rcases lt_trichotomy t s with hlt | heq | hgt'
  · have := hanti ht_pos hs_pos hlt
    linarith
  · exact heq
  · have := hanti hs_pos ht_pos hgt'
    linarith
