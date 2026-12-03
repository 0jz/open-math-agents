import OMAStatements.S_mo_79332

theorem OMA.solution : type_of% @OMA.S_mo_79332.main := by
  intro x hx
  refine tendsto_tsum_of_dominated_convergence
    (f := fun (h : ℝ) (n : ℕ) => (Real.sinc ((n : ℝ) * h) : ℂ) * x n) hx ?_ ?_
  · intro n
    have hc : Continuous (fun h : ℝ => (Real.sinc ((n : ℝ) * h) : ℂ) * x n) :=
      (Complex.continuous_ofReal.comp
        (Real.continuous_sinc.comp (continuous_const.mul continuous_id))).mul continuous_const
    have ht := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa only [mul_zero, Real.sinc_zero, Complex.ofReal_one, one_mul] using ht
  · refine Filter.Eventually.of_forall ?_
    intro h n
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, one_mul] using
      mul_le_mul_of_nonneg_right (Real.abs_sinc_le_one ((n : ℝ) * h)) (norm_nonneg (x n))
