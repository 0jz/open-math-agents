import OMAStatements.S_mo_338042

open MeasureTheory Set Filter OMA.S_mo_338042
open scoped Topology Interval

private lemma continuous_memLp_two_Ioc {a b : ℝ} {g : ℝ → ℂ} (hg : Continuous g) :
    MemLp g 2 (volume.restrict (Ioc a b)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a b) hg.continuousOn
  refine MemLp.of_bound hg.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact hC x (Ioc_subset_Icc_self hx)

private lemma fourier_exp_two_pi (n : ℤ) (x : ℝ) :
    fourier (-n) (x : AddCircle (2 * Real.pi - 0)) =
      Complex.exp (-(n : ℂ) * Complex.I * (x : ℂ)) := by
  rw [fourier_coe_apply]
  congr 1
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    have h0 : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    exact_mod_cast h0
  push_cast
  field_simp [hpi]
  ring

private lemma fourierCoeffOn_deriv_two_pi (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g)
    (hg_per : Function.Periodic g (2 * Real.pi)) (n : ℤ) :
    coeff (fun x : ℝ => ((deriv g x : ℝ) : ℂ)) n =
      (n : ℂ) * Complex.I * coeff (fun x : ℝ => (g x : ℂ)) n := by
  dsimp [coeff]
  rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral]
  simp only [smul_eq_mul, fourier_exp_two_pi]
  set u : ℝ → ℂ := fun x => Complex.exp (-(n : ℂ) * Complex.I * (x : ℂ))
  set u' : ℝ → ℂ := fun x => -(n : ℂ) * Complex.I * u x
  set v : ℝ → ℂ := fun x => (g x : ℂ)
  set v' : ℝ → ℂ := fun x => ((deriv g x : ℝ) : ℂ)
  have hu : ∀ x ∈ uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt u (u' x) x := by
    intro x _
    have hlin : HasDerivAt (fun t : ℝ => -(n : ℂ) * Complex.I * (t : ℂ))
        (-(n : ℂ) * Complex.I * 1) x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-(n : ℂ) * Complex.I)
    have hexp := hlin.cexp
    simpa [u, u', mul_comm, mul_left_comm, mul_assoc] using hexp
  have hv : ∀ x ∈ uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt v (v' x) x := by
    intro x _
    have hdg : HasDerivAt g (deriv g x) x := (hg.differentiable one_ne_zero x).hasDerivAt
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hdg
  have hu'_cont : Continuous u' := by
    refine continuous_const.mul (Complex.continuous_exp.comp ?_)
    exact continuous_const.mul Complex.continuous_ofReal
  have hv'_cont : Continuous v' :=
    Complex.continuous_ofReal.comp (hg.continuous_deriv le_rfl)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    (hu'_cont.intervalIntegrable _ _) (hv'_cont.intervalIntegrable _ _)
  have hu2pi : u (2 * Real.pi) = 1 := by
    dsimp [u]
    have harg : -(n : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ) =
        ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      ring
    rw [harg]
    exact Complex.exp_int_mul_two_pi_mul_I (-n)
  have hu0 : u 0 = 1 := by simp [u]
  have hv2pi : v (2 * Real.pi) = v 0 := by
    dsimp [v]
    congr 1
    simpa using hg_per 0
  have hbdry : u (2 * Real.pi) * v (2 * Real.pi) - u 0 * v 0 = 0 := by
    rw [hu2pi, hu0, hv2pi, sub_self]
  rw [hbdry, zero_sub] at hibp
  have hint_eq : (∫ x in (0 : ℝ)..(2 * Real.pi), u' x * v x) =
      (-(n : ℂ) * Complex.I) * ∫ x in (0 : ℝ)..(2 * Real.pi), u x * v x := by
    have hmul : (fun x : ℝ => u' x * v x) =
        fun x : ℝ => (-(n : ℂ) * Complex.I) * (u x * v x) := by
      ext x
      dsimp [u']
      ring
    rw [hmul, intervalIntegral.integral_const_mul]
  change (1 / (2 * Real.pi - 0)) • (∫ x in (0 : ℝ)..(2 * Real.pi), u x * v' x) =
    (n : ℂ) * Complex.I * ((1 / (2 * Real.pi - 0)) • ∫ x in (0 : ℝ)..(2 * Real.pi), u x * v x)
  rw [hibp, hint_eq, Complex.real_smul, Complex.real_smul]
  ring

private lemma coeff_decay_of_contDiff :
    ∀ (k : ℕ) (h : ℝ → ℝ),
      Function.Periodic h (2 * Real.pi) →
      ContDiff ℝ k h →
      Tendsto (fun n : ℕ => (n : ℝ) ^ k * ‖coeff (fun x => (h x : ℂ)) n‖) atTop (𝓝 0) := by
  intro k
  induction k with
  | zero =>
    intro h _ hh_cd
    have hT : (0 : ℝ) < 2 * Real.pi := by positivity
    have hcont : Continuous (fun x => (h x : ℂ)) :=
      Complex.continuous_ofReal.comp hh_cd.continuous
    have hsum : Summable (fun m : ℤ => ‖coeff (fun x => (h x : ℂ)) m‖ ^ 2) :=
      (hasSum_sq_fourierCoeffOn hT (continuous_memLp_two_Ioc hcont)).summable
    have hsum_nat : Summable (fun n : ℕ => ‖coeff (fun x => (h x : ℂ)) n‖ ^ 2) :=
      hsum.comp_injective Int.ofNat_injective
    have htend_sq : Tendsto (fun n : ℕ => ‖coeff (fun x => (h x : ℂ)) n‖ ^ 2) atTop (𝓝 0) :=
      hsum_nat.tendsto_atTop_zero
    have htend_sqrt :
        Tendsto (fun n : ℕ => Real.sqrt (‖coeff (fun x => (h x : ℂ)) n‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp htend_sq
    rw [Real.sqrt_zero] at htend_sqrt
    simpa only [pow_zero, one_mul, Real.sqrt_sq (norm_nonneg _)] using htend_sqrt
  | succ k ih =>
    intro h hh_per hh_cd
    have hh_cd1 : ContDiff ℝ 1 h := hh_cd.of_le (by norm_cast; omega)
    have hh_deriv_cd : ContDiff ℝ k (deriv h) := (contDiff_succ_iff_deriv.mp hh_cd).2.2
    have hh_deriv_per : Function.Periodic (deriv h) (2 * Real.pi) := by
      intro x
      have h1 : (fun y => h (y + 2 * Real.pi)) = h := funext hh_per
      rw [← deriv_comp_add_const h (2 * Real.pi), h1]
    have h_ih := ih (deriv h) hh_deriv_per hh_deriv_cd
    refine h_ih.congr fun n => ?_
    have hrel := fourierCoeffOn_deriv_two_pi h hh_cd1 hh_per (n : ℤ)
    have hnorm := congrArg norm hrel
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast, Int.cast_natCast,
      abs_of_nonneg (Nat.cast_nonneg n)] at hnorm
    rw [hnorm, pow_succ, mul_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_338042.main := by
  intro k f g _ hg_per hf_cd hg_cd
  have h_per : Function.Periodic (fun x => f (g x)) (2 * Real.pi) := by
    intro x
    dsimp only
    rw [hg_per x]
  have h_cd : ContDiff ℝ k (fun x => f (g x)) := hf_cd.comp hg_cd
  exact coeff_decay_of_contDiff k (fun x => f (g x)) h_per h_cd
