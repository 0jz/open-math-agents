import OMAStatements.S_mo_186083

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_186083.main := by
  intro φ hφ hnn hsupp hint
  have hc : Continuous φ := hφ.continuous
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  set K := max C 1 with hK
  have hK1 : 1 ≤ K := le_max_right _ _
  have hφK : ∀ y, φ y ≤ K := by
    intro y
    by_cases hy : y ∈ Icc (-1 : ℝ) 1
    · have := hC y hy
      rw [Real.norm_eq_abs] at this
      exact (le_abs_self _).trans (this.trans (le_max_left _ _))
    · rw [hsupp y hy]; linarith
  set δ := 1 / (4 * K) with hδ
  have hδpos : 0 < δ := by positivity
  have hδle : δ ≤ 1 / 4 := by
    rw [hδ, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h2δK : 2 * δ * K = 1 / 2 := by
    rw [hδ]; field_simp; ring
  let P : ℝ → ℝ := fun x => max 0 (min 1 (x - 5))
  let T : ℝ → ℝ := fun x => max 0 (1 - |x| / δ)
  let f : ℝ → ℝ := fun x => 1 / 2 * P x + T x
  have hPc : Continuous P :=
    continuous_const.max (continuous_const.min (continuous_id.sub continuous_const))
  have hTc : Continuous T :=
    continuous_const.max (continuous_const.sub (continuous_abs.div_const _))
  have hfc : Continuous f := (continuous_const.mul hPc).add hTc
  have hP0 : ∀ x, 0 ≤ P x := fun x => le_max_left _ _
  have hP1 : ∀ x, P x ≤ 1 := fun x => max_le (by norm_num) (min_le_left _ _)
  have hPz : ∀ x, x ≤ 5 → P x = 0 := fun x hx =>
    max_eq_left (min_le_of_right_le (by linarith))
  have hPo : ∀ x, 6 ≤ x → P x = 1 := fun x hx => by
    simp only [P]; rw [min_eq_left (by linarith)]; norm_num
  have hT0 : ∀ x, 0 ≤ T x := fun x => le_max_left _ _
  have hT1 : ∀ x, T x ≤ 1 := fun x => max_le (by norm_num) (by
    have : 0 ≤ |x| / δ := by positivity
    linarith)
  have hTz : ∀ x, δ ≤ |x| → T x = 0 := fun x hx =>
    max_eq_left (by rw [sub_nonpos, le_div_iff₀ hδpos]; linarith)
  have hTlt : ∀ x, x ≠ 0 → T x < 1 := by
    intro x hx
    have : 0 < |x| / δ := div_pos (abs_pos.2 hx) hδpos
    exact max_lt (by norm_num) (by linarith)
  have hII : ∀ x, IntervalIntegrable (fun y => φ y * f (x - y)) volume (-1) 1 := fun x =>
    (hc.mul (hfc.comp (continuous_const.sub continuous_id))).intervalIntegrable _ _
  have hplat : ∀ x, 7 ≤ x → OMA.S_mo_186083.mollify φ f x = 1 / 2 := by
    intro x hx
    unfold OMA.S_mo_186083.mollify
    rw [show (1 / 2 : ℝ) = ∫ y in (-1 : ℝ)..1, φ y * (1 / 2) by
      rw [intervalIntegral.integral_mul_const, hint]; ring]
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le (by norm_num)] at hy
    simp only [f]
    rw [hPo _ (by linarith [hy.2]),
      hTz _ (by rw [abs_of_pos (by linarith [hy.2])]; linarith [hy.2])]
    ring
  have hbound : ∀ x, OMA.S_mo_186083.mollify φ f x ≤ 1 / 2 := by
    intro x
    unfold OMA.S_mo_186083.mollify
    rcases le_or_gt |x| 2 with hx | hx
    · have hx' := abs_le.1 hx
      have heq : ∀ y ∈ Icc (-1 : ℝ) 1, φ y * f (x - y) = φ y * T (x - y) := by
        intro y hy
        simp only [f]
        rw [hPz _ (by linarith [hy.1])]
        ring
      have hmeas : (volume.restrict (Ioc (-1 : ℝ) 1)).real (Icc (x - δ) (x + δ)) ≤
          volume.real (Icc (x - δ) (x + δ)) := by
        simp only [measureReal_def]
        exact ENNReal.toReal_mono measure_Icc_lt_top.ne (Measure.restrict_apply_le _ _)
      calc ∫ y in (-1 : ℝ)..1, φ y * f (x - y)
          = ∫ y in Ioc (-1 : ℝ) 1, φ y * T (x - y) := by
            rw [intervalIntegral.integral_of_le (by norm_num)]
            exact setIntegral_congr_fun measurableSet_Ioc
              (fun y hy => heq y (Ioc_subset_Icc_self hy))
        _ ≤ ∫ y in Ioc (-1 : ℝ) 1, (Icc (x - δ) (x + δ)).indicator (fun _ => K) y := by
            apply setIntegral_mono_on
            · exact (hc.mul (hTc.comp (continuous_const.sub continuous_id))).integrableOn_Ioc
            · exact (integrable_const K).indicator measurableSet_Icc
            · exact measurableSet_Ioc
            · intro y _
              by_cases hy : y ∈ Icc (x - δ) (x + δ)
              · rw [indicator_of_mem hy]
                calc φ y * T (x - y) ≤ K * 1 :=
                      mul_le_mul (hφK y) (hT1 _) (hT0 _) (by linarith)
                  _ = K := mul_one _
              · rw [indicator_of_notMem hy, hTz _ ?_, mul_zero]
                simp only [mem_Icc, not_and_or, not_le] at hy
                rcases hy with h | h
                · rw [abs_of_pos (by linarith)]; linarith
                · rw [abs_of_neg (by linarith)]; linarith
        _ = (volume.restrict (Ioc (-1 : ℝ) 1)).real (Icc (x - δ) (x + δ)) * K := by
            rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul]
        _ ≤ volume.real (Icc (x - δ) (x + δ)) * K := by
            gcongr
        _ = 1 / 2 := by
            rw [Real.volume_real_Icc, max_eq_left (by linarith), ← h2δK]
            ring
    · calc ∫ y in (-1 : ℝ)..1, φ y * f (x - y) ≤ ∫ y in (-1 : ℝ)..1, φ y * (1 / 2) := by
            apply intervalIntegral.integral_mono_on (by norm_num) (hII x)
              ((hc.mul (continuous_const (y := (1 / 2 : ℝ)))).intervalIntegrable _ _)
            intro y hy
            apply mul_le_mul_of_nonneg_left _ (hnn y)
            have h1 := abs_sub_abs_le_abs_sub x y
            have h2 : |y| ≤ 1 := abs_le.2 ⟨hy.1, hy.2⟩
            simp only [f]
            rw [hTz _ (by linarith)]
            linarith [hP1 (x - y)]
        _ = 1 / 2 := by rw [intervalIntegral.integral_mul_const, hint]; ring
  refine ⟨f, hfc, fun x => add_nonneg (mul_nonneg (by norm_num) (hP0 x)) (hT0 x), ?_,
    7, 8, by norm_num, ?_, ?_⟩
  · intro x hx
    have hf0 : f 0 = 1 := by
      simp only [f]
      rw [hPz 0 (by norm_num)]
      simp [T]
    rw [hf0]
    by_cases h : |x| < δ
    · simp only [f]
      rw [hPz x (by have := (abs_lt.1 h).2; linarith)]
      have := hTlt x hx
      linarith
    · simp only [f]
      rw [hTz x (not_lt.1 h)]
      have := hP1 x
      linarith
  · intro x; rw [hplat 7 (by norm_num)]; exact hbound x
  · intro x; rw [hplat 8 (by norm_num)]; exact hbound x
