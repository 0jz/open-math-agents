import OMAStatements.S_mo_143126

open MeasureTheory Set Filter intervalIntegral
open scoped Topology Interval

lemma OMA.cutoff_intervalIntegrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Continuous f) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun x => x⁻¹ • f x) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact (continuous_id.continuousOn.inv₀ (fun x hx => (ha.trans_le hx.1).ne')).smul hf.continuousOn

lemma OMA.cutoff_divergence_real {f : ℝ → ℝ} (hf : Continuous f) (h0 : 0 < f 0)
    {b : ℝ} (hb : 0 < b) :
    Tendsto (fun e : ℝ => ∫ x in e..b, f x / x) (𝓝[>] 0) atTop := by
  let c : ℝ := f 0 / 2
  have hc : 0 < c := half_pos h0
  have hc0 : c < f 0 := by dsimp [c]; linarith
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hf) 0 hc0
  let d : ℝ := min b (r / 2)
  have hd : 0 < d := lt_min hb (half_pos hr)
  have hdb : d ≤ b := min_le_left _ _
  have hdr : d < r := (min_le_right _ _).trans_lt (by linarith)
  have hi {a z : ℝ} (ha : 0 < a) (haz : a ≤ z) :
      IntervalIntegrable (fun x => f x / x) volume a z := by
    simpa only [smul_eq_mul, div_eq_inv_mul] using OMA.cutoff_intervalIntegrable hf ha haz
  let T : ℝ := ∫ x in d..b, f x / x
  refine tendsto_atTop.2 fun K => ?_
  have hpos : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  have hsmall : ∀ᶠ e : ℝ in 𝓝[>] 0, e < d := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hd)
  have hlog := tendsto_atBot.1 Real.tendsto_log_nhdsGT_zero (Real.log d - (K - T) / c)
  filter_upwards [hpos, hsmall, hlog] with e he hed hle
  change K ≤ ∫ x in e..b, f x / x
  have hci : IntervalIntegrable (fun x => c * x⁻¹) volume e d := by
    simpa only [smul_eq_mul, mul_comm] using
      OMA.cutoff_intervalIntegrable (continuous_const : Continuous (fun _ : ℝ => c)) he hed.le
  have hm := intervalIntegral.integral_mono_on hed.le hci (hi he hed.le) (fun x hx => by
    have hx0 : 0 < x := he.trans_le hx.1
    have hxc := hball (show x ∈ Metric.ball 0 r by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx0]
      exact hx.2.trans_lt hdr)
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (le_of_lt hxc) (inv_nonneg.mpr hx0.le))
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos he hd,
    Real.log_div hd.ne' he.ne'] at hm
  rw [← integral_add_adjacent_intervals (hi he hed.le) (hi hd hdb)]
  change K ≤ (∫ x in e..d, f x / x) + T
  have hh : (K - T) / c ≤ Real.log d - Real.log e := by linarith
  have hh' := (div_le_iff₀ hc).mp hh
  calc
    K ≤ c * (Real.log d - Real.log e) + T := by linarith only [hh', mul_comm (Real.log d - Real.log e) c]
    _ ≤ (∫ x in e..d, f x / x) + T := add_le_add hm le_rfl

lemma OMA.cutoff_divergence_complex {g : ℝ → ℂ} (hg : Continuous g)
    (h0 : 0 < (g 0).re) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun e : ℝ => (∫ x in e..b, g x / (x : ℂ)).re) (𝓝[>] 0) atTop := by
  refine (OMA.cutoff_divergence_real (Complex.continuous_re.comp hg) h0 hb).congr' ?_
  have hpos : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  have hsmall : ∀ᶠ e : ℝ in 𝓝[>] 0, e < b := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hb)
  filter_upwards [hpos, hsmall] with e he heb
  have hi : IntervalIntegrable (fun x : ℝ => g x / (x : ℂ)) volume e b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le heb.le]
    refine hg.continuousOn.div (Complex.continuous_ofReal.continuousOn) fun x hx => ?_
    exact Complex.ofReal_ne_zero.mpr (he.trans_le hx.1).ne'
  simpa only [Function.comp_apply, Complex.reCLM_apply, Complex.div_ofReal_re] using
    Complex.reCLM.intervalIntegral_comp_comm hi

theorem OMA.solution : type_of% @OMA.S_mo_143126.main := by
  intro α β σ L hσ b hb
  let d : ℝ → ℝ := fun x => 1 + x ^ (2 : ℕ) * σ ^ (2 : ℕ)
  have hd : ∀ x, 0 < d x := by
    intro x
    dsimp [d]
    positivity
  have hdc : Continuous d := by dsimp [d]; fun_prop
  let g : ℝ → ℂ := fun x =>
    Complex.exp ((Complex.ofReal α - Complex.I * Complex.ofReal x * Complex.ofReal β) /
      Complex.ofReal (d x)) / Complex.ofReal (Real.rpow (d x) L)
  have hpow : Continuous (fun x => Real.rpow (d x) L) :=
    hdc.rpow_const fun x => Or.inl (hd x).ne'
  have hnum : Continuous (fun x : ℝ =>
      Complex.ofReal α - Complex.I * Complex.ofReal x * Complex.ofReal β) := by fun_prop
  have hg : Continuous g := by
    refine (Complex.continuous_exp.comp (hnum.div (Complex.continuous_ofReal.comp hdc)
      (fun x => Complex.ofReal_ne_zero.mpr (hd x).ne'))).div
      (Complex.continuous_ofReal.comp hpow) (fun x => ?_)
    exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (hd x) L).ne'
  have hg0 : 0 < (g 0).re := by
    simpa [g, d, ← Complex.ofReal_exp] using Real.exp_pos α
  simpa only [g, d, div_div, ← Complex.ofReal_mul] using OMA.cutoff_divergence_complex hg hg0 hb