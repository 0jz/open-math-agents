import OMAStatements.S_mo_317021

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_317021.main := by
  intro c b f hc hf_meas hf_int heq
  let B : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..t, Real.exp (-b * u)
  let φ : ℝ → ℝ := fun s => Real.exp (-b * s) * f s
  let g : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, φ s
  have hB_exp : ∀ t : ℝ, Real.exp (-b * t) * (∫ s in (0 : ℝ)..t, Real.exp (b * s)) = B t := by
    intro t
    rw [← intervalIntegral.integral_const_mul]
    have h1 : (fun s => Real.exp (-b * t) * Real.exp (b * s)) = fun s => Real.exp (-b * (t - s)) := by
      funext s
      rw [← Real.exp_add]
      congr 1
      ring
    rw [h1]
    simpa [B] using
      intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := t)
        (fun u => Real.exp (-b * u)) t
  have hB_pos : ∀ t : ℝ, 0 < t → 0 < B t := by
    intro t ht
    exact intervalIntegral.integral_pos ht
      (by fun_prop : Continuous fun u => Real.exp (-b * u)).continuousOn
      (fun u _ => le_of_lt (Real.exp_pos _))
      ⟨0, ⟨le_refl 0, le_of_lt ht⟩, Real.exp_pos _⟩
  have hB_deriv : ∀ t : ℝ, HasDerivAt B (Real.exp (-b * t)) t := by
    intro t
    have hcont : Continuous fun u => Real.exp (-b * u) := by fun_prop
    exact intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable 0 t)
      hcont.measurable.stronglyMeasurable.stronglyMeasurableAtFilter
      hcont.continuousAt
  have hB_cont : Continuous B := continuous_iff_continuousAt.mpr fun t => (hB_deriv t).continuousAt
  have hrel : ∀ t ∈ Ioc (0 : ℝ) 1, f t * B t + g t = 0 := by
    intro t ht
    have h0 := heq t ht
    have hterm1 : ∫ s in (0 : ℝ)..t, c * Real.exp (b * s) =
        c * ∫ s in (0 : ℝ)..t, Real.exp (b * s) :=
      intervalIntegral.integral_const_mul c _
    have hterm2 : ∫ s in (0 : ℝ)..t, c * Real.exp (b * (t - s)) * f s =
        (c * Real.exp (b * t)) * g t := by
      have hfun : (fun s => c * Real.exp (b * (t - s)) * f s) =
          fun s => (c * Real.exp (b * t)) * φ s := by
        funext s
        dsimp only [φ]
        have hexp : Real.exp (b * (t - s)) = Real.exp (b * t) * Real.exp (-b * s) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [hexp]
        ring
      rw [hfun, intervalIntegral.integral_const_mul]
    rw [hterm1, hterm2] at h0
    have hmul : (c * Real.exp (b * t)) * (f t * B t + g t) = 0 := by
      have hB' : Real.exp (b * t) * B t = ∫ s in (0 : ℝ)..t, Real.exp (b * s) := by
        rw [← hB_exp t, ← mul_assoc, ← Real.exp_add]
        simp
      calc (c * Real.exp (b * t)) * (f t * B t + g t)
          = f t * (c * (Real.exp (b * t) * B t)) + (c * Real.exp (b * t)) * g t := by ring
        _ = f t * (c * ∫ s in (0 : ℝ)..t, Real.exp (b * s)) + (c * Real.exp (b * t)) * g t := by
            rw [hB']
        _ = 0 := h0
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hc (Real.exp_ne_zero _))
  have hφ_int : IntervalIntegrable φ volume 0 1 :=
    hf_int.continuousOn_mul (by fun_prop : Continuous fun s => Real.exp (-b * s)).continuousOn
  have hg_cont : ContinuousOn g (Icc 0 1) := by
    have hφ_icc : IntegrableOn φ (uIcc 0 1) volume := by
      rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
      exact hφ_int.1.congr_set_ae Ioc_ae_eq_Icc.symm
    simpa [g, Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using
      intervalIntegral.continuousOn_primitive_interval hφ_icc
  have hφ_sm : StronglyMeasurable φ :=
    ((by fun_prop : Continuous fun s => Real.exp (-b * s)).measurable.mul hf_meas).stronglyMeasurable
  have hg_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt g (φ t) t := by
    intro t ht
    have ht_nhds_Ioo : Ioo (0 : ℝ) 1 ∈ nhds t := isOpen_Ioo.mem_nhds ht
    have hg_at : ContinuousAt g t :=
      hg_cont.continuousAt (Filter.mem_of_superset ht_nhds_Ioo Ioo_subset_Icc_self)
    have hf_eq : f =ᶠ[nhds t] fun s => -g s / B s := by
      refine Filter.mem_of_superset ht_nhds_Ioo fun s hs => ?_
      have hs_rel := hrel s ⟨hs.1, le_of_lt hs.2⟩
      have hBs : B s ≠ 0 := ne_of_gt (hB_pos s hs.1)
      exact (eq_div_iff hBs).mpr (by linarith)
    have hf_cont : ContinuousAt f t :=
      ((hg_at.neg).div hB_cont.continuousAt (ne_of_gt (hB_pos t ht.1))).congr hf_eq.symm
    have hφ_cont : ContinuousAt φ t :=
      (by fun_prop : Continuous fun s => Real.exp (-b * s)).continuousAt.mul hf_cont
    have hφ_int_t : IntervalIntegrable φ volume 0 t :=
      hφ_int.mono_set (by
        rw [Set.uIcc_of_le (le_of_lt ht.1), Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
        exact Set.Icc_subset_Icc_right (le_of_lt ht.2))
    exact intervalIntegral.integral_hasDerivAt_right hφ_int_t
      hφ_sm.stronglyMeasurableAtFilter hφ_cont
  let H : ℝ → ℝ := fun t => B t * g t
  have hH_cont : ContinuousOn H (Icc 0 1) := hB_cont.continuousOn.mul hg_cont
  have hH_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt H 0 t := by
    intro t ht
    have hmul := (hB_deriv t).mul (hg_deriv t ht)
    have hzero : Real.exp (-b * t) * g t + B t * φ t = 0 := by
      have ht_rel := hrel t ⟨ht.1, le_of_lt ht.2⟩
      dsimp only [φ]
      calc Real.exp (-b * t) * g t + B t * (Real.exp (-b * t) * f t)
          = Real.exp (-b * t) * (f t * B t + g t) := by ring
        _ = 0 := by rw [ht_rel, mul_zero]
    rwa [hzero] at hmul
  intro t ht
  have hH_zero : H t = 0 := by
    have hH0 : H 0 = 0 := by simp [H, B]
    have hcont_t : ContinuousOn H (Icc 0 t) :=
      hH_cont.mono (Set.Icc_subset_Icc_right ht.2)
    have hderiv_t : ∀ x ∈ Ioo 0 t, HasDerivAt H 0 x :=
      fun x hx => hH_deriv x ⟨hx.1, lt_of_lt_of_le hx.2 ht.2⟩
    obtain ⟨x, _, hx⟩ := exists_hasDerivAt_eq_slope H (fun _ => 0) ht.1 hcont_t hderiv_t
    rw [hH0, sub_zero, sub_zero] at hx
    exact (div_eq_zero_iff.mp hx.symm).resolve_right (ne_of_gt ht.1)
  have hBt : B t ≠ 0 := ne_of_gt (hB_pos t ht.1)
  have hg_zero : g t = 0 := (mul_eq_zero.mp hH_zero).resolve_left hBt
  have hrel_t := hrel t ht
  rw [hg_zero, add_zero] at hrel_t
  exact (mul_eq_zero.mp hrel_t).resolve_right hBt
