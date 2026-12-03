import OMAStatements.S_arxiv_2304_11368

open OMA.S_arxiv_2304_11368

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_11368.main := by
  intro k σ β hσ hβ
  have hσ_pos : 0 < σ := by
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  refine ⟨max 1 ((4 * σ / β) ^ σ), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro m ε hm hε hε_le i ρ x hi hρ0 hρσ hx
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have h2m_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by positivity
  have hε_lt1 : ε < 1 := by
    have h1 : ((2 * m : ℕ) : ℝ)⁻¹ ≤ (1 / 4 : ℝ) := by
      rw [inv_eq_one_div, div_le_div_iff₀ h2m_pos (by norm_num)]
      have : (4 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast (show 4 ≤ 2 * m by omega)
      linarith
    linarith
  let t0 : ℝ := 1 - (1 - ε) * (i : ℝ) / (m : ℝ)
  let t1 : ℝ := 1 - (1 - ε) * ((i + 1 : ℕ) : ℝ) / (m : ℝ)
  have ht1_ge : 1 / (m : ℝ) ≤ t1 := by
    dsimp only [t1]
    have hi_le : ((i + 1 : ℕ) : ℝ) ≤ (m : ℝ) - 1 := by
      have : i + 1 + 1 ≤ m := by omega
      have hcast : ((i + 1 + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
      push_cast at hcast ⊢
      linarith
    have hmul_le : (1 - ε) * ((i + 1 : ℕ) : ℝ) ≤ (m : ℝ) - 1 := by
      have hnn : 0 ≤ ((i + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hdiv : (1 - ε) * ((i + 1 : ℕ) : ℝ) / (m : ℝ) ≤ ((m : ℝ) - 1) / (m : ℝ) :=
      div_le_div_of_nonneg_right hmul_le hm_pos.le
    have hsub : 1 - ((m : ℝ) - 1) / (m : ℝ) = 1 / (m : ℝ) := by
      field_simp [hm_pos.ne']
      ring
    linarith
  have ht1_pos : 0 < t1 := lt_of_lt_of_le (by positivity) ht1_ge
  have ht0_eq : t0 = t1 + (1 - ε) / (m : ℝ) := by
    dsimp only [t0, t1]
    push_cast
    field_simp [hm_pos.ne']
    ring
  have ht0_pos : 0 < t0 := by
    rw [ht0_eq]
    have : 0 < (1 - ε) / (m : ℝ) := div_pos (by linarith) hm_pos
    linarith
  have ht0_le1 : t0 ≤ 1 := by
    dsimp only [t0]
    have : 0 ≤ (1 - ε) * (i : ℝ) / (m : ℝ) := div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg i)) hm_pos.le
    linarith
  have ht0_le2t1 : t0 ≤ 2 * t1 := by
    have hle : (1 - ε) / (m : ℝ) ≤ 1 / (m : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hm_pos.le
    linarith
  have hdiff_eq : fineNode σ ε β m (i + 1) - fineNode σ ε β m i =
      (σ * ε / β) * Real.log (t0 / t1) := by
    unfold fineNode
    change -(σ * ε / β) * Real.log t1 - -(σ * ε / β) * Real.log t0 = _
    rw [Real.log_div ht0_pos.ne' ht1_pos.ne']
    ring
  have hdiff_nn : 0 ≤ fineNode σ ε β m (i + 1) - fineNode σ ε β m i := by
    rw [hdiff_eq]
    have hge1 : 1 ≤ t0 / t1 := (one_le_div ht1_pos).mpr (by
      have : 0 ≤ (1 - ε) / (m : ℝ) := div_nonneg (by linarith) hm_pos.le
      linarith)
    exact mul_nonneg (by positivity) (Real.log_nonneg hge1)
  have hdiff_le : fineNode σ ε β m (i + 1) - fineNode σ ε β m i ≤
      (σ * ε / β) * (1 / ((m : ℝ) * t1)) := by
    rw [hdiff_eq]
    have hlog : Real.log (t0 / t1) ≤ t0 / t1 - 1 := Real.log_le_sub_one_of_pos (div_pos ht0_pos ht1_pos)
    have hsub : t0 / t1 - 1 = (1 - ε) / ((m : ℝ) * t1) := by
      rw [ht0_eq]
      field_simp [hm_pos.ne', ht1_pos.ne']
      ring
    have hle1 : (1 - ε) / ((m : ℝ) * t1) ≤ 1 / ((m : ℝ) * t1) :=
      div_le_div_of_nonneg_right (by linarith) (mul_pos hm_pos ht1_pos).le
    have hcoeff : 0 ≤ σ * ε / β := by positivity
    exact mul_le_mul_of_nonneg_left (hlog.trans (hsub ▸ hle1)) hcoeff
  have hexp_le : Real.exp (-β * x / ε) ≤ t0 ^ σ := by
    have hx_ge : fineNode σ ε β m i ≤ x := hx.1
    have harg_le : -β * x / ε ≤ -β * fineNode σ ε β m i / ε := by
      have hneg : -β * x ≤ -β * fineNode σ ε β m i := by nlinarith
      exact div_le_div_of_nonneg_right hneg hε.le
    have heq : -β * fineNode σ ε β m i / ε = Real.log t0 * σ := by
      unfold fineNode
      change -β * (-(σ * ε / β) * Real.log t0) / ε = Real.log t0 * σ
      field_simp [hβ.ne', hε.ne']
    calc Real.exp (-β * x / ε)
        ≤ Real.exp (-β * fineNode σ ε β m i / ε) := Real.exp_le_exp.mpr harg_le
      _ = Real.exp (Real.log t0 * σ) := by rw [heq]
      _ = t0 ^ σ := (Real.rpow_def_of_pos ht0_pos σ).symm
  have ht0_rpow : t0 ^ σ ≤ (2 * t1) ^ ρ := by
    calc t0 ^ σ ≤ t0 ^ ρ := Real.rpow_le_rpow_of_exponent_ge ht0_pos ht0_le1 hρσ
      _ ≤ (2 * t1) ^ ρ := Real.rpow_le_rpow ht0_pos.le ht0_le2t1 hρ0
  have hstep1 : (fineNode σ ε β m (i + 1) - fineNode σ ε β m i) ^ ρ * Real.exp (-β * x / ε) ≤
      ((σ * ε / β) * (1 / ((m : ℝ) * t1))) ^ ρ * (2 * t1) ^ ρ := by
    refine mul_le_mul (Real.rpow_le_rpow hdiff_nn hdiff_le hρ0)
      (hexp_le.trans ht0_rpow) (Real.exp_pos _).le (Real.rpow_nonneg (by positivity) ρ)
  have hprod_eq : ((σ * ε / β) * (1 / ((m : ℝ) * t1))) ^ ρ * (2 * t1) ^ ρ =
      (4 * σ / β) ^ ρ * ε ^ ρ * (((2 * m : ℕ) : ℝ)⁻¹) ^ ρ := by
    have hbase : ((σ * ε / β) * (1 / ((m : ℝ) * t1))) * (2 * t1) =
        ((4 * σ / β) * ε) * ((2 * m : ℕ) : ℝ)⁻¹ := by
      push_cast
      field_simp [hβ.ne', hm_pos.ne', ht1_pos.ne']
      ring
    rw [← Real.mul_rpow (by positivity) (by positivity), hbase,
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) hε.le]
  have hconst_le : (4 * σ / β) ^ ρ ≤ max 1 ((4 * σ / β) ^ σ) := by
    rcases le_total (4 * σ / β) 1 with hle1 | hge1
    · exact (Real.rpow_le_one (by positivity) hle1 hρ0).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow_of_exponent_le hge1 hρσ).trans (le_max_right _ _)
  calc (fineNode σ ε β m (i + 1) - fineNode σ ε β m i) ^ ρ * Real.exp (-β * x / ε)
      ≤ ((σ * ε / β) * (1 / ((m : ℝ) * t1))) ^ ρ * (2 * t1) ^ ρ := hstep1
    _ = (4 * σ / β) ^ ρ * (ε ^ ρ * (((2 * m : ℕ) : ℝ)⁻¹) ^ ρ) := by rw [hprod_eq, mul_assoc]
    _ ≤ max 1 ((4 * σ / β) ^ σ) * (ε ^ ρ * (((2 * m : ℕ) : ℝ)⁻¹) ^ ρ) :=
        mul_le_mul_of_nonneg_right hconst_le (by positivity)
    _ = max 1 ((4 * σ / β) ^ σ) * ε ^ ρ * (((2 * m : ℕ) : ℝ)⁻¹) ^ ρ := by ring
