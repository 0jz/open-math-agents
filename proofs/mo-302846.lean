import OMAStatements.S_mo_302846

open MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_302846.main := by
  have hae : ∀ (u v : ℝ → ℝ), u =ᵐ[volume] v →
      OMA.S_mo_302846.functional u = OMA.S_mo_302846.functional v := by
    intro u v huv
    simp only [OMA.S_mo_302846.functional]
    rw [integral_congr_ae (huv.mono fun x hx => congr_arg abs hx)]
  have htrans : ∀ (u : ℝ → ℝ) (z : ℝ),
      OMA.S_mo_302846.functional (fun x => u (x - z)) = OMA.S_mo_302846.functional u := by
    intro u z
    simp only [OMA.S_mo_302846.functional]
    rw [integral_sub_right_eq_self (fun x => |u x|) z]
  refine ⟨hae, htrans, ?_⟩
  rintro ⟨f, hf_meas, hrep⟩
  have hf00 : f (0, 0) = 0 := by
    have h0 := hrep 0 contDiff_const (HasCompactSupport.zero)
    have hfunc0 : OMA.S_mo_302846.functional 0 = 0 := by
      simp [OMA.S_mo_302846.functional]
    rw [hfunc0] at h0
    have hderiv0 : (fun x : ℝ => f ((0 : ℝ → ℝ) x, deriv (0 : ℝ → ℝ) x)) = fun _ => f (0, 0) := by
      ext x
      simp
    rw [hderiv0, lintegral_const, Real.volume_univ] at h0
    by_contra hne
    have hmul : f (0, 0) * ⊤ = ⊤ := ENNReal.mul_top hne
    rw [hmul] at h0
    exact ENNReal.zero_ne_top h0
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let u₁ : ℝ → ℝ := b
  let u₂ : ℝ → ℝ := fun x => b (x - 6)
  have hu₁_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) u₁ := b.contDiff
  have hu₂_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) u₂ :=
    b.contDiff.comp (contDiff_id.sub contDiff_const)
  have hu₁_cs : HasCompactSupport u₁ := b.hasCompactSupport
  have hu₂_cs : HasCompactSupport u₂ := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 6 2) ?_
    intro x hx
    by_contra hx6
    apply hx
    have hnotball : x - 6 ∉ Metric.ball (0 : ℝ) 2 := by
      rw [Metric.mem_closedBall, not_le] at hx6
      rw [Metric.mem_ball, not_lt]
      simpa [Real.dist_eq, sub_zero] using hx6.le
    rw [← b.support_eq, Function.mem_support, not_not] at hnotball
    exact hnotball
  have hu₁₂_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) (u₁ + u₂) := hu₁_cd.add hu₂_cd
  have hu₁₂_cs : HasCompactSupport (u₁ + u₂) := hu₁_cs.add hu₂_cs
  have hdisj1 : ∀ x ∈ Metric.closedBall (0 : ℝ) 2, u₂ =ᶠ[nhds x] 0 := by
    intro x hx
    have hmem : (Metric.closedBall (6 : ℝ) 2)ᶜ ∈ nhds x := by
      refine Metric.isClosed_closedBall.isOpen_compl.mem_nhds ?_
      rw [Set.mem_compl_iff, Metric.mem_closedBall, not_le]
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hx
      rw [Real.dist_eq]
      have := abs_le.mp hx
      rw [abs_of_neg (by linarith)]
      linarith
    refine Filter.Eventually.mono hmem fun y hy => ?_
    rw [Metric.mem_closedBall, not_le] at hy
    have hnotball : y - 6 ∉ Metric.ball (0 : ℝ) 2 := by
      rw [Metric.mem_ball, not_lt]
      simpa [Real.dist_eq] using hy.le
    rw [← b.support_eq, Function.mem_support, not_not] at hnotball
    exact hnotball
  have hdisj2 : ∀ x ∉ Metric.closedBall (0 : ℝ) 2, u₁ =ᶠ[nhds x] 0 := by
    intro x hx
    have hmem : (Metric.closedBall (0 : ℝ) 2)ᶜ ∈ nhds x :=
      Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx
    refine Filter.Eventually.mono hmem fun y hy => ?_
    rw [Metric.mem_closedBall, not_le] at hy
    have hnotball : y ∉ Metric.ball (0 : ℝ) 2 := by
      rw [Metric.mem_ball, not_lt]
      exact hy.le
    rw [← b.support_eq, Function.mem_support, not_not] at hnotball
    exact hnotball
  have hpoint : ∀ x : ℝ,
      f ((u₁ + u₂) x, deriv (u₁ + u₂) x) = f (u₁ x, deriv u₁ x) + f (u₂ x, deriv u₂ x) := by
    intro x
    by_cases hx : x ∈ Metric.closedBall (0 : ℝ) 2
    · have hev := hdisj1 x hx
      have hu2x : u₂ x = 0 := hev.eq_of_nhds
      have hdu2x : deriv u₂ x = 0 := by
        rw [hev.deriv_eq]
        simp
      have hsum : (u₁ + u₂) =ᶠ[nhds x] u₁ := by
        filter_upwards [hev] with y hy
        simp [hy]
      rw [hsum.eq_of_nhds, hsum.deriv_eq, hu2x, hdu2x, hf00, add_zero]
    · have hev := hdisj2 x hx
      have hu1x : u₁ x = 0 := hev.eq_of_nhds
      have hdu1x : deriv u₁ x = 0 := by
        rw [hev.deriv_eq]
        simp
      have hsum : (u₁ + u₂) =ᶠ[nhds x] u₂ := by
        filter_upwards [hev] with y hy
        simp [hy]
      rw [hsum.eq_of_nhds, hsum.deriv_eq, hu1x, hdu1x, hf00, zero_add]
  have hm1 : Measurable (fun x : ℝ => f (u₁ x, deriv u₁ x)) := by
    refine hf_meas.comp (Measurable.prodMk hu₁_cd.continuous.measurable ?_)
    exact (hu₁_cd.continuous_deriv (by simp)).measurable
  have hm2 : Measurable (fun x : ℝ => f (u₂ x, deriv u₂ x)) := by
    refine hf_meas.comp (Measurable.prodMk hu₂_cd.continuous.measurable ?_)
    exact (hu₂_cd.continuous_deriv (by simp)).measurable
  have hadd_f : OMA.S_mo_302846.functional (u₁ + u₂) =
      OMA.S_mo_302846.functional u₁ + OMA.S_mo_302846.functional u₂ := by
    rw [hrep (u₁ + u₂) hu₁₂_cd hu₁₂_cs, hrep u₁ hu₁_cd hu₁_cs, hrep u₂ hu₂_cd hu₂_cs]
    simp_rw [hpoint]
    exact lintegral_add_left hm1 _
  have hu2_func : OMA.S_mo_302846.functional u₂ = OMA.S_mo_302846.functional u₁ :=
    htrans u₁ 6
  have hint1 : Integrable u₁ := hu₁_cd.continuous.integrable_of_hasCompactSupport hu₁_cs
  have hint2 : Integrable u₂ := hu₂_cd.continuous.integrable_of_hasCompactSupport hu₂_cs
  have hI_pos : 0 < ∫ x : ℝ, |u₁ x| := by
    have hnonneg : ∀ x : ℝ, 0 ≤ |u₁ x| := fun x => abs_nonneg _
    have hnn : 0 ≤ ∫ x : ℝ, |u₁ x| := integral_nonneg hnonneg
    refine lt_of_le_of_ne hnn ?_
    intro heq
    have hae0 : (fun x => |u₁ x|) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg hnonneg hint1.abs).mp heq.symm
    have hcont : Continuous (fun x => |u₁ x|) := hu₁_cd.continuous.abs
    have h0 : |u₁ 0| = 0 := by
      have := hcont.ae_eq_iff_eq volume continuous_zero |>.mp hae0
      exact congr_fun this 0
    have hb0 : u₁ 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
    rw [hb0] at h0
    norm_num at h0
  have hI2 : (∫ x : ℝ, |(u₁ + u₂) x|) = 2 * ∫ x : ℝ, |u₁ x| := by
    have ha1 : ∀ x, |u₁ x| = u₁ x := fun x => abs_of_nonneg (b.nonneg' x)
    have ha12 : ∀ x, |(u₁ + u₂) x| = u₁ x + u₂ x := fun x =>
      abs_of_nonneg (add_nonneg (b.nonneg' x) (b.nonneg' (x - 6)))
    simp only [ha1, ha12]
    rw [integral_add hint1 hint2]
    have hsub : (∫ x : ℝ, u₂ x) = ∫ x : ℝ, u₁ x :=
      integral_sub_right_eq_self u₁ 6
    linarith
  have hfunc4 : OMA.S_mo_302846.functional (u₁ + u₂) = 4 * OMA.S_mo_302846.functional u₁ := by
    simp only [OMA.S_mo_302846.functional, hI2]
    have hmul : (2 * ∫ x : ℝ, |u₁ x|) ^ 2 = 4 * (∫ x : ℝ, |u₁ x|) ^ 2 := by ring
    rw [hmul, ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have heq_func : 4 * OMA.S_mo_302846.functional u₁ = 2 * OMA.S_mo_302846.functional u₁ := by
    rw [← hfunc4, hadd_f, hu2_func, two_mul]
  have hpos_func : 0 < OMA.S_mo_302846.functional u₁ := by
    simp only [OMA.S_mo_302846.functional, ENNReal.ofReal_pos]
    exact sq_pos_of_pos hI_pos
  have htop_func : OMA.S_mo_302846.functional u₁ ≠ ⊤ := by
    simp [OMA.S_mo_302846.functional]
  have hsub : (4 : ℝ≥0∞) = 2 :=
    (ENNReal.mul_left_inj hpos_func.ne' htop_func).mp heq_func
  norm_num at hsub
