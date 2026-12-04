import OMAStatements.S_arxiv_1903_08779

open Real Complex Filter

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_08779.main := by
  intro τ hτ
  have hpi : 0 < π := Real.pi_pos
  have hτ_mem : τ ∈ UpperHalfPlane.upperHalfPlaneSet := hτ
  have heta_ne : ModularForm.eta τ ≠ 0 := ModularForm.eta_ne_zero hτ_mem
  have hq_norm : ‖Function.Periodic.qParam 1 τ‖ = Real.exp (-2 * π * τ.im) := by
    unfold Function.Periodic.qParam
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
  have hq24_norm : ‖Function.Periodic.qParam 24 τ‖ = Real.exp (-π * τ.im / 12) := by
    unfold Function.Periodic.qParam
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.div_ofNat_re, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  let r : ℝ := Real.exp (-2 * π * τ.im)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt1 : r < 1 := by
    rw [Real.exp_lt_one_iff]
    nlinarith
  have hq_lt1 : ‖Function.Periodic.qParam 1 τ‖ < 1 := by rwa [hq_norm]
  have hmult : Multipliable (fun n : ℕ => 1 - ModularForm.eta_q n τ) :=
    ModularForm.multipliable_one_sub_pow hq_lt1
  have hr_sum : Summable (fun n : ℕ => r ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hr_pos.le hr_lt1)
  have htprod_le : ‖∏' n : ℕ, (1 - ModularForm.eta_q n τ)‖ ≤ Real.exp (∑' n : ℕ, r ^ (n + 1)) := by
    have htend : Tendsto (fun N : ℕ => ‖∏ n ∈ Finset.range N, (1 - ModularForm.eta_q n τ)‖)
        atTop (nhds ‖∏' n : ℕ, (1 - ModularForm.eta_q n τ)‖) :=
      hmult.hasProd.tendsto_prod_nat.norm
    refine le_of_tendsto htend (Filter.Eventually.of_forall fun N => ?_)
    rw [norm_prod]
    calc ∏ n ∈ Finset.range N, ‖1 - ModularForm.eta_q n τ‖
        ≤ ∏ n ∈ Finset.range N, Real.exp (r ^ (n + 1)) := by
          refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun n _ => ?_
          have hqn : ‖ModularForm.eta_q n τ‖ = r ^ (n + 1) := by
            simp [ModularForm.eta_q, norm_pow, hq_norm, r]
          calc ‖1 - ModularForm.eta_q n τ‖
              ≤ ‖(1 : ℂ)‖ + ‖ModularForm.eta_q n τ‖ := norm_sub_le _ _
            _ = r ^ (n + 1) + 1 := by rw [norm_one, hqn]; ring
            _ ≤ Real.exp (r ^ (n + 1)) := Real.add_one_le_exp _
      _ = Real.exp (∑ n ∈ Finset.range N, r ^ (n + 1)) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (∑' n : ℕ, r ^ (n + 1)) :=
          Real.exp_le_exp.mpr (hr_sum.sum_le_tsum (Finset.range N) (fun n _ => pow_nonneg hr_pos.le _))
  have htsum_eq : (∑' n : ℕ, r ^ (n + 1)) = r / (1 - r) := by
    have h1 : ∀ n : ℕ, r ^ (n + 1) = r * r ^ n := fun n => by rw [pow_succ, mul_comm]
    simp_rw [h1, tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt1, div_eq_mul_inv]
  have htsum_le : (∑' n : ℕ, r ^ (n + 1)) ≤ 1 / (2 * π * τ.im) := by
    rw [htsum_eq]
    have h1mr : 0 < 1 - r := by linarith
    have hexp : 1 + 2 * π * τ.im ≤ Real.exp (2 * π * τ.im) := by
      linarith [Real.add_one_le_exp (2 * π * τ.im)]
    have hinv : r * Real.exp (2 * π * τ.im) = 1 := by
      dsimp [r]
      rw [← Real.exp_add]
      simp
    rw [div_le_div_iff₀ h1mr (by positivity : 0 < 2 * π * τ.im)]
    have hmul := mul_le_mul_of_nonneg_left hexp hr_pos.le
    rw [hinv] at hmul
    linarith
  have heta_norm_le : ‖ModularForm.eta τ‖ ≤ Real.exp (-π * τ.im / 12 + 1 / (2 * π * τ.im)) := by
    rw [ModularForm.eta, norm_mul, hq24_norm, Real.exp_add]
    exact mul_le_mul_of_nonneg_left (htprod_le.trans (Real.exp_le_exp.mpr htsum_le))
      (Real.exp_pos _).le
  have heta6_le : ‖ModularForm.eta τ‖ ^ 6 ≤ Real.exp (-π * τ.im / 2 + 6 / (π * τ.im)) := by
    calc ‖ModularForm.eta τ‖ ^ 6
        ≤ (Real.exp (-π * τ.im / 12 + 1 / (2 * π * τ.im))) ^ 6 :=
          pow_le_pow_left₀ (norm_nonneg _) heta_norm_le 6
      _ = Real.exp (6 * (-π * τ.im / 12 + 1 / (2 * π * τ.im))) := (Real.exp_nat_mul _ 6).symm
      _ ≤ Real.exp (-π * τ.im / 2 + 6 / (π * τ.im)) := by
          refine Real.exp_le_exp.mpr ?_
          have hpos : 0 < π * τ.im := mul_pos hpi hτ
          have h3 : 6 * (-π * τ.im / 12 + 1 / (2 * π * τ.im)) = -π * τ.im / 2 + 3 / (π * τ.im) := by
            field_simp [hpos.ne']
            ring
          rw [h3]
          have h36 : 3 / (π * τ.im) ≤ 6 / (π * τ.im) :=
            div_le_div_of_nonneg_right (by norm_num) hpos.le
          linarith
  have hprod_pos : 0 < τ.im ^ 2 * ‖ModularForm.eta τ‖ ^ 6 :=
    mul_pos (pow_pos hτ 2) (pow_pos (norm_pos_iff.mpr heta_ne) 6)
  have hlog_le : Real.log (τ.im ^ 2 * ‖ModularForm.eta τ‖ ^ 6) ≤
      Real.log (τ.im ^ 2 * Real.exp (-π * τ.im / 2 + 6 / (π * τ.im))) :=
    Real.log_le_log hprod_pos (mul_le_mul_of_nonneg_left heta6_le (by positivity))
  rw [Real.log_mul (pow_pos hτ 2).ne' (Real.exp_pos _).ne', Real.log_pow, Real.log_exp] at hlog_le
  push_cast at hlog_le
  linarith
