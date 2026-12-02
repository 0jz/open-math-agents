import OMAStatements.S_mo_328722

open MeasureTheory Set

private lemma integral_Ioo_exp_neg {a b : ℝ} (hab : a ≤ b) :
    ∫ y in Ioo a b, Real.exp (-y) = Real.exp (-a) - Real.exp (-b) := by
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hab]
  have hderiv : ∀ y ∈ uIcc a b,
      HasDerivAt (fun t : ℝ => -Real.exp (-t)) (Real.exp (-y)) y := by
    intro y _
    have h1 : HasDerivAt (fun t : ℝ => -t) (-1) y := (hasDerivAt_id y).neg
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-y) * (-1)) y :=
      (Real.hasDerivAt_exp (-y)).comp y h1
    have h3 := h2.neg
    simp only [mul_neg, mul_one, neg_neg] at h3
    exact h3
  have hint : IntervalIntegrable (fun y => Real.exp (-y)) volume a b :=
    (continuous_neg.rexp).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_328722.main := by
  intro a b lam p hab hp
  haveI : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp⟩
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have h_int_exp : ∫ y in Ioo a b, Real.exp (-y) = Real.exp (-a) - Real.exp (-b) :=
    integral_Ioo_exp_neg hab.le
  have h_meas : (volume.restrict (Ioo a b) univ).toReal = b - a := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, ENNReal.toReal_ofReal hba_pos.le]
  constructor
  · rintro ⟨f, hfp, hae⟩
    have hf1 : Integrable f (volume.restrict (Ioo a b)) :=
      memLp_one_iff_integrable.mp (hfp.mono_exponent hp)
    have h_exp_f_int : Integrable (fun y => Real.exp (-y) * f y) (volume.restrict (Ioo a b)) := by
      refine hf1.bdd_mul (c := Real.exp (-a)) (continuous_neg.rexp.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (by linarith [hy.1])
    set α : ℝ := ∫ y in Ioo a b, Real.exp (-y) * f y
    have h_f_eq : ∀ᵐ x ∂(volume.restrict (Ioo a b)), f x = 1 + lam * α * Real.exp x := by
      refine hae.mono fun x hx => ?_
      have h_inner : ∫ y in Ioo a b, Real.exp (x - y) * f y = Real.exp x * α := by
        calc ∫ y in Ioo a b, Real.exp (x - y) * f y
            = ∫ y in Ioo a b, Real.exp x * (Real.exp (-y) * f y) := by
                refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
                dsimp only
                rw [sub_eq_add_neg, Real.exp_add, mul_assoc]
          _ = Real.exp x * α := integral_const_mul _ _
      rw [h_inner] at hx
      linarith
    have h_mul_eq : ∀ᵐ y ∂(volume.restrict (Ioo a b)),
        Real.exp (-y) * f y = Real.exp (-y) + lam * α := by
      refine h_f_eq.mono fun y hy => ?_
      rw [hy]
      calc Real.exp (-y) * (1 + lam * α * Real.exp y)
          = Real.exp (-y) + lam * α * (Real.exp (-y) * Real.exp y) := by ring
        _ = Real.exp (-y) + lam * α * 1 := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        _ = Real.exp (-y) + lam * α := by ring
    have h_int_eq : α = (∫ y in Ioo a b, Real.exp (-y)) +
        ∫ _ in Ioo a b, lam * α := by
      have h1 : Integrable (fun y => Real.exp (-y)) (volume.restrict (Ioo a b)) :=
        continuous_neg.rexp.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have h2 : Integrable (fun _ : ℝ => lam * α) (volume.restrict (Ioo a b)) :=
        integrable_const _
      calc α = ∫ y in Ioo a b, Real.exp (-y) * f y := rfl
        _ = ∫ y in Ioo a b, (Real.exp (-y) + lam * α) := integral_congr_ae h_mul_eq
        _ = (∫ y in Ioo a b, Real.exp (-y)) + ∫ _ in Ioo a b, lam * α := integral_add h1 h2
    rw [h_int_exp, integral_const, Measure.real_def, h_meas, smul_eq_mul] at h_int_eq
    intro hlam
    rw [hlam] at h_int_eq
    have hcancel : (1 / (b - a)) * α * (b - a) = α := by
      field_simp [hba_pos.ne']
    have heq0 : Real.exp (-a) - Real.exp (-b) = 0 := by linarith
    have hlt : Real.exp (-b) < Real.exp (-a) := Real.exp_lt_exp.mpr (by linarith)
    linarith
  · intro hlam
    have hden : 1 - lam * (b - a) ≠ 0 := by
      intro h0
      apply hlam
      have h1 : lam * (b - a) = 1 := by linarith
      exact (eq_div_iff hba_pos.ne').mpr h1
    set α : ℝ := (Real.exp (-a) - Real.exp (-b)) / (1 - lam * (b - a))
    let f : ℝ → ℝ := fun x => 1 + lam * α * Real.exp x
    refine ⟨f, ?_, ?_⟩
    · refine MemLp.of_bound ?_ (1 + |lam * α| * Real.exp b) ?_
      · exact (continuous_const.add (continuous_const.mul Real.continuous_exp)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        rw [Real.norm_eq_abs]
        have hexp : |Real.exp x| ≤ Real.exp b := by
          rw [abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_exp.mpr hx.2.le
        calc |1 + lam * α * Real.exp x|
            ≤ |1| + |lam * α * Real.exp x| := abs_add_le _ _
          _ = 1 + |lam * α| * |Real.exp x| := by rw [abs_one, abs_mul]
          _ ≤ 1 + |lam * α| * Real.exp b := by gcongr
    · refine Filter.Eventually.of_forall fun x => ?_
      have h1 : Integrable (fun y => Real.exp (-y)) (volume.restrict (Ioo a b)) :=
        continuous_neg.rexp.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have h2 : Integrable (fun _ : ℝ => lam * α) (volume.restrict (Ioo a b)) :=
        integrable_const _
      have h_int : ∫ y in Ioo a b, Real.exp (x - y) * f y = Real.exp x * α := by
        calc ∫ y in Ioo a b, Real.exp (x - y) * f y
            = ∫ y in Ioo a b, Real.exp x * (Real.exp (-y) + lam * α) := by
                refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
                simp only [f]
                rw [sub_eq_add_neg, Real.exp_add]
                have hexp_cancel : Real.exp (-y) * Real.exp y = 1 := by
                  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
                calc Real.exp x * Real.exp (-y) * (1 + lam * α * Real.exp y)
                    = Real.exp x * (Real.exp (-y) + lam * α * (Real.exp (-y) * Real.exp y)) := by ring
                  _ = Real.exp x * (Real.exp (-y) + lam * α) := by rw [hexp_cancel, mul_one]
          _ = Real.exp x * ∫ y in Ioo a b, (Real.exp (-y) + lam * α) := integral_const_mul _ _
          _ = Real.exp x * ((∫ y in Ioo a b, Real.exp (-y)) + ∫ _ in Ioo a b, lam * α) := by
                rw [integral_add h1 h2]
          _ = Real.exp x * ((Real.exp (-a) - Real.exp (-b)) + (b - a) * (lam * α)) := by
                rw [h_int_exp, integral_const, Measure.real_def, h_meas, smul_eq_mul]
          _ = Real.exp x * α := by
                have hα : (Real.exp (-a) - Real.exp (-b)) + (b - a) * (lam * α) = α := by
                  have hmul : α * (1 - lam * (b - a)) = Real.exp (-a) - Real.exp (-b) :=
                    div_mul_cancel₀ _ hden
                  linarith
                rw [hα]
      rw [h_int]
      simp only [f]
      ring
