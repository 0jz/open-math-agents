import OMAStatements.S_mo_266008

lemma OMA.S_mo_266008.factor_bound {p : ℕ} {x : ℝ} (hp : Nat.Prime p)
    (hx : 0 ≤ x) (hx' : x < 1) :
    0 ≤ (1 - x / (p : ℝ))⁻¹ ∧ (1 - x / (p : ℝ))⁻¹ ≤ (1 - x)⁻¹ := by
  have hp' : (1 : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast hp.one_lt.le
  have hd : 1 - x ≤ 1 - x / (p : ℝ) := sub_le_sub_left (div_le_self hx hp') 1
  exact ⟨inv_nonneg.mpr ((sub_pos.mpr hx').le.trans hd), inv_anti₀ (sub_pos.mpr hx') hd⟩

theorem OMA.solution : type_of% @OMA.S_mo_266008.main := by
  intro S f Y h hY
  refine le_trans (Finset.prod_le_prod (fun p hp => ?_) (fun p hp => ?_)) hY
  · obtain ⟨hprime, hnonneg, hlt⟩ := h p hp
    exact (OMA.S_mo_266008.factor_bound hprime hnonneg hlt).1
  · obtain ⟨hprime, hnonneg, hlt⟩ := h p hp
    exact (OMA.S_mo_266008.factor_bound hprime hnonneg hlt).2
