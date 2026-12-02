import OMAStatements.S_mo_155841

open OMA.S_mo_155841

theorem OMA.solution : type_of% @OMA.S_mo_155841.main := by
  intro p hp
  have hp2 : 2 ≤ p := hp.two_le
  let f₁ : ℂ → ℂ := fun z => Complex.sin ((Real.pi : ℂ) * z)
  let f₂ : ℂ → ℂ := fun z => Complex.sin ((Real.pi : ℂ) * (Complex.Gamma z + 1) / z)
  have hPeq : P = fun z => f₁ z ^ 2 + f₂ z ^ 2 := rfl
  let s : Set ℂ := Metric.ball (p : ℂ) 1
  have hs_mem : s ∈ nhds (p : ℂ) := Metric.ball_mem_nhds _ one_pos
  have hs_pos : ∀ z ∈ s, z ≠ 0 ∧ ∀ m : ℕ, z ≠ -(m : ℂ) := by
    intro z hz
    rw [Metric.mem_ball, Complex.dist_eq] at hz
    have hre_abs : |(z - p).re| ≤ ‖z - p‖ := Complex.abs_re_le_norm _
    have hre : 1 ≤ z.re := by
      have hsub : (z - p).re = z.re - p := by simp
      have hp_re : (2 : ℝ) ≤ p := by exact_mod_cast hp2
      linarith [abs_le.mp (hre_abs.trans_lt hz).le]
    refine ⟨fun h => by simp [h] at hre; linarith, fun m h => ?_⟩
    have := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.natCast_re] at this
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hf₁_diff : ∀ z : ℂ, DifferentiableAt ℂ f₁ z := fun z =>
    (Complex.differentiableAt_sin).comp z (differentiableAt_id.const_mul _)
  have hf₂_diff : ∀ z ∈ s, DifferentiableAt ℂ f₂ z := fun z hz => by
    obtain ⟨hz0, hzm⟩ := hs_pos z hz
    exact (Complex.differentiableAt_sin).comp z
      ((((Complex.differentiableAt_Gamma z hzm).add (differentiableAt_const _)).const_mul _).div
        differentiableAt_id hz0)
  have hP_diff : DifferentiableOn ℂ P s := fun z hz =>
    (((hf₁_diff z).pow 2).add ((hf₂_diff z hz).pow 2)).differentiableWithinAt
  have hP_an : AnalyticAt ℂ P p := hP_diff.analyticAt hs_mem
  have hf₁_an : AnalyticAt ℂ f₁ p :=
    DifferentiableOn.analyticAt (fun z _ => (hf₁_diff z).differentiableWithinAt) hs_mem
  have hf₂_an : AnalyticAt ℂ f₂ p :=
    DifferentiableOn.analyticAt (fun z hz => (hf₂_diff z hz).differentiableWithinAt) hs_mem
  have hf₁_val : f₁ p = 0 := by
    simp [f₁, mul_comm, Complex.sin_nat_mul_pi]
  have hf₂_val : f₂ p = 0 := by
    have : Fact (Nat.Prime p) := ⟨hp⟩
    have hw : ((Nat.factorial (p - 1) + 1 : ℕ) : ZMod p) = 0 := by
      push_cast
      rw [ZMod.wilsons_lemma, neg_add_cancel]
    obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff (Nat.factorial (p - 1) + 1) p).mp hw
    have hgamma : Complex.Gamma (p : ℂ) = (Nat.factorial (p - 1) : ℂ) := by
      have hp1 : (p : ℂ) = ((p - 1 : ℕ) : ℂ) + 1 := by
        norm_cast
        omega
      rw [hp1, Complex.Gamma_nat_eq_factorial]
    have harg : (Real.pi : ℂ) * (Complex.Gamma (p : ℂ) + 1) / p = (k : ℂ) * Real.pi := by
      rw [hgamma]
      have hcast : (Nat.factorial (p - 1) : ℂ) + 1 = (p : ℂ) * (k : ℂ) := by exact_mod_cast hk
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      rw [hcast]
      field_simp [hp0]
    simp [f₂, harg, Complex.sin_nat_mul_pi]
  have hderivP_eq : ∀ z ∈ s, deriv P z = 2 * (f₁ z * deriv f₁ z) + 2 * (f₂ z * deriv f₂ z) := by
    intro z hz
    have h1 : HasDerivAt (fun w => f₁ w ^ 2) (2 * (f₁ z * deriv f₁ z)) z := by
      simpa only [sq] using
        ((hf₁_diff z).hasDerivAt.fun_mul (hf₁_diff z).hasDerivAt).congr_deriv (by ring)
    have h2 : HasDerivAt (fun w => f₂ w ^ 2) (2 * (f₂ z * deriv f₂ z)) z := by
      simpa only [sq] using
        ((hf₂_diff z hz).hasDerivAt.fun_mul (hf₂_diff z hz).hasDerivAt).congr_deriv (by ring)
    exact (h1.add h2).deriv
  have hP0 : iteratedDeriv 0 P p = 0 := by
    rw [iteratedDeriv_zero, hPeq]
    simp [hf₁_val, hf₂_val]
  have hP1 : iteratedDeriv 1 P p = 0 := by
    rw [iteratedDeriv_one, hderivP_eq p (Metric.mem_ball_self one_pos), hf₁_val, hf₂_val]
    ring
  have hP2_has : HasDerivAt (deriv P) (2 * (deriv f₁ p ^ 2 + deriv f₂ p ^ 2)) p := by
    have h1 : HasDerivAt (fun z => 2 * (f₁ z * deriv f₁ z)) (2 * deriv f₁ p ^ 2) p := by
      have hm := (hf₁_diff p).hasDerivAt.fun_mul hf₁_an.deriv.differentiableAt.hasDerivAt
      simpa [hf₁_val, sq, mul_assoc] using hm.const_mul (2 : ℂ)
    have h2 : HasDerivAt (fun z => 2 * (f₂ z * deriv f₂ z)) (2 * deriv f₂ p ^ 2) p := by
      have hm := (hf₂_diff p (Metric.mem_ball_self one_pos)).hasDerivAt.fun_mul
        hf₂_an.deriv.differentiableAt.hasDerivAt
      simpa [hf₂_val, sq, mul_assoc] using hm.const_mul (2 : ℂ)
    have hsum := h1.add h2
    have hev : deriv P =ᶠ[nhds (p : ℂ)] fun z => 2 * (f₁ z * deriv f₁ z) + 2 * (f₂ z * deriv f₂ z) :=
      Filter.eventually_of_mem hs_mem hderivP_eq
    simpa [mul_add] using hsum.congr_of_eventuallyEq hev
  have hP2 : iteratedDeriv 2 P p = 2 * (deriv f₁ p ^ 2 + deriv f₂ p ^ 2) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    exact hP2_has.deriv
  have hdf₁_sq : deriv f₁ p ^ 2 = (Real.pi : ℂ) ^ 2 := by
    have h1 : HasDerivAt f₁ (Complex.cos ((Real.pi : ℂ) * p) * Real.pi) p := by
      have ha : HasDerivAt (fun z : ℂ => (Real.pi : ℂ) * z) Real.pi (p : ℂ) := by
        simpa using (hasDerivAt_id (p : ℂ)).const_mul (Real.pi : ℂ)
      exact (Complex.hasDerivAt_sin _).comp (p : ℂ) ha
    rw [h1.deriv]
    have hsc := Complex.sin_sq_add_cos_sq ((Real.pi : ℂ) * p)
    have hsin0 : Complex.sin ((Real.pi : ℂ) * p) = 0 := hf₁_val
    rw [hsin0, zero_pow two_ne_zero, zero_add] at hsc
    calc
      (Complex.cos ((Real.pi : ℂ) * p) * (Real.pi : ℂ)) ^ 2
          = (Real.pi : ℂ) ^ 2 * Complex.cos ((Real.pi : ℂ) * p) ^ 2 := by ring
      _ = (Real.pi : ℂ) ^ 2 := by rw [hsc, mul_one]
  have hdf₂_im : (deriv f₂ p).im = 0 := by
    have hmul : HasDerivAt (fun z : ℂ => -Complex.I * f₂ z) (-Complex.I * deriv f₂ p) p :=
      (hf₂_diff p (Metric.mem_ball_self one_pos)).hasDerivAt.const_mul (-Complex.I)
    have hreal := hmul.real_of_complex
    have hzero : (fun x : ℝ => (-Complex.I * f₂ x).re) = fun _ : ℝ => (0 : ℝ) := by
      ext x
      have hx : f₂ x = ((Real.sin (Real.pi * (Real.Gamma x + 1) / x) : ℝ) : ℂ) := by
        simp only [f₂, Complex.Gamma_ofReal, Complex.ofReal_sin, Complex.ofReal_div,
          Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one]
      rw [hx]
      simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hzero] at hreal
    have huniq := hreal.unique (hasDerivAt_const (p : ℝ) (0 : ℝ))
    simpa [Complex.mul_re] using huniq
  have hdf₂_eq : deriv f₂ p = ((deriv f₂ p).re : ℂ) := Complex.ext rfl hdf₂_im
  have hP2_ne : iteratedDeriv 2 P p ≠ 0 := by
    rw [hP2, hdf₁_sq, hdf₂_eq]
    have hpos : 0 < 2 * (Real.pi ^ 2 + (deriv f₂ p).re ^ 2) := by positivity [Real.pi_pos]
    exact_mod_cast hpos.ne'
  rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl,
    analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hf := hP_an)]
  exact ⟨fun k hk => by interval_cases k <;> assumption, hP2_ne⟩
