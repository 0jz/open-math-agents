import OMAStatements.S_mo_262805

open OMA.S_mo_262805

private def aCoeff (j : ℤ) : ℝ :=
  if j = 6 then 1 else if j = 2 then -4 else if j = -2 then -1 else 0

private lemma L_eq (z : ℂ) :
    L 2 6 aCoeff z = z ^ 6 - 4 * z ^ 2 - (z ^ 2)⁻¹ := by
  unfold L
  have hsub : ({-2, 2, 6} : Finset ℤ) ⊆ Finset.Icc (-(2 : ℕ) : ℤ) (6 : ℕ) := by decide
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    have ha1 : aCoeff (-2) = -1 := by norm_num [aCoeff]
    have ha2 : aCoeff 2 = -4 := by norm_num [aCoeff]
    have ha3 : aCoeff 6 = 1 := by norm_num [aCoeff]
    rw [ha1, ha2, ha3]
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast,
      show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast,
      show (6 : ℤ) = ((6 : ℕ) : ℤ) by rfl, zpow_natCast]
    push_cast
    ring
  · intro x _ hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    have h0 : aCoeff x = 0 := by
      unfold aCoeff
      rw [if_neg hx.2.2, if_neg hx.2.1, if_neg hx.1]
    simp [h0]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_262805.main) := by
  intro hmain
  let c : Circle → ℝ := fun u => ((u : ℂ) ^ 2).re
  let s : Circle → ℝ := fun u => Real.sqrt (5 - 4 * (c u) ^ 2)
  let t : Circle → ℝ := fun u => (2 + s u)⁻¹
  let R : Circle → ℝ := fun u => Real.sqrt (t u)
  let rad : Circle → ℝ := fun u => Real.sqrt (R u)
  let γ : Circle → ℂ := fun u => (rad u : ℂ) * (u : ℂ)
  have hu_norm : ∀ u : Circle, ‖(u : ℂ)‖ = 1 := fun u => mem_sphere_zero_iff_norm.1 u.2
  have hw_norm : ∀ u : Circle, ‖(u : ℂ) ^ 2‖ = 1 := fun u => by
    rw [norm_pow, hu_norm u, one_pow]
  have hc_sq_le : ∀ u : Circle, (c u) ^ 2 ≤ 1 := fun u => by
    have h1 : ‖(u : ℂ) ^ 2‖ ^ 2 - ((u : ℂ) ^ 2).re ^ 2 = ((u : ℂ) ^ 2).im ^ 2 :=
      Complex.sq_norm_sub_sq_re ((u : ℂ) ^ 2)
    rw [hw_norm u, one_pow] at h1
    dsimp only [c]
    nlinarith [sq_nonneg ((u : ℂ) ^ 2).im]
  have h5_pos : ∀ u : Circle, 1 ≤ 5 - 4 * (c u) ^ 2 := fun u => by
    linarith [hc_sq_le u]
  have hs_ge1 : ∀ u : Circle, 1 ≤ s u := fun u => by
    dsimp only [s]
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (5 - 4 * (c u) ^ 2) := Real.sqrt_le_sqrt (h5_pos u)
  have h2s_pos : ∀ u : Circle, 0 < 2 + s u := fun u => by linarith [hs_ge1 u]
  have ht_pos : ∀ u : Circle, 0 < t u := fun u => inv_pos.mpr (h2s_pos u)
  have hR_pos : ∀ u : Circle, 0 < R u := fun u => Real.sqrt_pos.mpr (ht_pos u)
  have hrad_pos : ∀ u : Circle, 0 < rad u := fun u => Real.sqrt_pos.mpr (hR_pos u)
  have hγ_norm : ∀ u : Circle, ‖γ u‖ = rad u := fun u => by
    dsimp only [γ]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hrad_pos u).le, hu_norm u, mul_one]
  have hγ_cont : Continuous γ := by
    have hc_cont : Continuous c := Complex.continuous_re.comp (continuous_subtype_val.pow 2)
    have hs_cont : Continuous s :=
      Real.continuous_sqrt.comp (continuous_const.sub (continuous_const.mul (hc_cont.pow 2)))
    have ht_cont : Continuous t :=
      (continuous_const.add hs_cont).inv₀ fun u => (h2s_pos u).ne'
    have hrad_cont : Continuous rad :=
      Real.continuous_sqrt.comp (Real.continuous_sqrt.comp ht_cont)
    exact (Complex.continuous_ofReal.comp hrad_cont).mul continuous_subtype_val
  have hγ_inj : Function.Injective γ := by
    intro u₁ u₂ h
    have hnorm : rad u₁ = rad u₂ := by
      have := congrArg norm h
      rwa [hγ_norm u₁, hγ_norm u₂] at this
    have hcoe : (u₁ : ℂ) = (u₂ : ℂ) := by
      have h1 : (rad u₁ : ℂ) * (u₁ : ℂ) = (rad u₁ : ℂ) * (u₂ : ℂ) := by
        simpa only [γ, ← hnorm] using h
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (hrad_pos u₁).ne') h1
    exact Subtype.ext hcoe
  have hγ_prop : ∀ u : Circle, γ u ≠ 0 ∧ (L 2 6 aCoeff (γ u)).im = 0 := fun u => by
    refine ⟨?_, ?_⟩
    · intro h0
      have := hγ_norm u
      rw [h0, norm_zero] at this
      linarith [hrad_pos u]
    · rw [L_eq]
      set w : ℂ := (u : ℂ) ^ 2
      have hw_n : ‖w‖ = 1 := hw_norm u
      have hw_nsq : Complex.normSq w = 1 := by
        rw [Complex.normSq_eq_norm_sq, hw_n, one_pow]
      have hw_im2 : w.im ^ 2 = 1 - w.re ^ 2 := by
        have := Complex.sq_norm_sub_sq_re w
        rw [hw_n, one_pow] at this
        linarith
      have hrad2 : (rad u) ^ 2 = R u := Real.sq_sqrt (hR_pos u).le
      have hR2 : (R u) ^ 2 = t u := Real.sq_sqrt (ht_pos u).le
      have hγ2 : (γ u) ^ 2 = (R u : ℂ) * w := by
        dsimp only [γ]
        rw [mul_pow, ← Complex.ofReal_pow, hrad2]
      have hγ6 : (γ u) ^ 6 = ((R u) ^ 3 : ℂ) * w ^ 3 := by
        calc (γ u) ^ 6 = ((γ u) ^ 2) ^ 3 := by ring
          _ = ((R u : ℂ) * w) ^ 3 := by rw [hγ2]
          _ = ((R u) ^ 3 : ℂ) * w ^ 3 := by rw [mul_pow]
      have hγinv : ((γ u) ^ 2)⁻¹ = ((R u)⁻¹ : ℂ) * w⁻¹ := by
        rw [hγ2, mul_inv]
      rw [hγ6, hγinv, hγ2]
      have hw3_im : (w ^ 3).im = w.im * (4 * w.re ^ 2 - 1) := by
        have h3 : w ^ 3 = w * (w * w) := by ring
        simp only [h3, Complex.mul_im, Complex.mul_re]
        calc w.re * (w.re * w.im + w.im * w.re) + w.im * (w.re * w.re - w.im * w.im)
            = w.im * (3 * w.re ^ 2 - w.im ^ 2) := by ring
          _ = w.im * (4 * w.re ^ 2 - 1) := by rw [hw_im2]; ring
      have hwinv_im : w⁻¹.im = -w.im := by
        rw [Complex.inv_im, hw_nsq, div_one]
      have him_calc :
          (((R u) ^ 3 : ℂ) * w ^ 3 - 4 * ((R u : ℂ) * w) - ((R u)⁻¹ : ℂ) * w⁻¹).im =
            w.im * ((R u) ^ 3 * (4 * (c u) ^ 2 - 1) - 4 * R u + (R u)⁻¹) := by
        have h1 : (((R u) ^ 3 : ℂ) * w ^ 3).im = (R u) ^ 3 * (w ^ 3).im := by
          rw [show ((R u) ^ 3 : ℂ) = (((R u) ^ 3 : ℝ) : ℂ) by push_cast; rfl,
            Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
        have h2 : (4 * ((R u : ℂ) * w)).im = 4 * (R u * w.im) := by
          rw [show (4 : ℂ) * ((R u : ℂ) * w) = (((4 * R u : ℝ) : ℂ)) * w by push_cast; ring,
            Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
        have h3 : (((R u)⁻¹ : ℂ) * w⁻¹).im = (R u)⁻¹ * w⁻¹.im := by
          rw [show ((R u)⁻¹ : ℂ) = (((R u)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
            Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
        rw [Complex.sub_im, Complex.sub_im, h1, h2, h3, hw3_im, hwinv_im]
        dsimp only [c]
        ring
      rw [him_calc]
      have hquad : (4 * (c u) ^ 2 - 1) * (t u) ^ 2 - 4 * t u + 1 = 0 := by
        have hs2 : (s u) ^ 2 = 5 - 4 * (c u) ^ 2 := Real.sq_sqrt (by linarith [h5_pos u])
        have hne : 2 + s u ≠ 0 := (h2s_pos u).ne'
        dsimp only [t]
        field_simp [hne]
        nlinarith [hs2]
      have hfac : (R u) ^ 3 * (4 * (c u) ^ 2 - 1) - 4 * R u + (R u)⁻¹ = 0 := by
        have hRne : R u ≠ 0 := (hR_pos u).ne'
        apply mul_left_cancel₀ hRne
        rw [mul_zero]
        have h4 : (R u) ^ 4 = (t u) ^ 2 := by
          calc (R u) ^ 4 = ((R u) ^ 2) ^ 2 := by ring
            _ = (t u) ^ 2 := by rw [hR2]
        have hmul : R u * ((R u) ^ 3 * (4 * (c u) ^ 2 - 1) - 4 * R u + (R u)⁻¹) =
            (4 * (c u) ^ 2 - 1) * (R u) ^ 4 - 4 * (R u) ^ 2 + 1 := by
          rw [mul_add, mul_sub, mul_inv_cancel₀ hRne]; ring
        rw [hmul, h4, hR2, hquad]
      rw [hfac, mul_zero]
  set ρ : ℝ := Real.sqrt (Real.sqrt (1 / 4))
  have hρ_range : ∃ u₁ u₂ : Circle, ‖γ u₁‖ < ρ ∧ ρ < ‖γ u₂‖ := by
    refine ⟨Circle.exp (Real.pi / 4), 1, ?_, ?_⟩
    · rw [hγ_norm]
      dsimp only [rad, R, ρ]
      refine Real.sqrt_lt_sqrt (Real.sqrt_nonneg _) (Real.sqrt_lt_sqrt (ht_pos _).le ?_)
      have hc1 : c (Circle.exp (Real.pi / 4)) = 0 := by
        dsimp only [c]
        rw [Circle.coe_exp, sq, ← Complex.exp_add,
          show ((Real.pi / 4 : ℝ) : ℂ) * Complex.I + ((Real.pi / 4 : ℝ) : ℂ) * Complex.I =
            (Real.pi : ℂ) / 2 * Complex.I by push_cast; ring,
          Complex.exp_pi_div_two_mul_I, Complex.I_re]
      have hs1 : s (Circle.exp (Real.pi / 4)) = Real.sqrt 5 := by
        dsimp only [s]; rw [hc1]; norm_num
      have hgt4 : (4 : ℝ) < 2 + Real.sqrt 5 := by
        have h2 : (2 : ℝ) < Real.sqrt 5 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
          exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        linarith
      dsimp only [t]
      rw [hs1, one_div]
      exact (inv_lt_inv₀ (by positivity) (by norm_num)).mpr hgt4
    · rw [hγ_norm]
      dsimp only [rad, R, ρ]
      refine Real.sqrt_lt_sqrt (Real.sqrt_nonneg _) (Real.sqrt_lt_sqrt (by norm_num) ?_)
      have hc2 : c 1 = 1 := by dsimp only [c]; simp
      have hs2 : s 1 = 1 := by dsimp only [s]; rw [hc2]; norm_num
      dsimp only [t]
      rw [hs2]
      norm_num
  have hnonconst : ∃ j ∈ Finset.Icc (-(2 : ℕ) : ℤ) (6 : ℕ), j ≠ 0 ∧ aCoeff j ≠ 0 :=
    ⟨6, by decide, by decide, by norm_num [aCoeff]⟩
  have hmono := hmain 2 6 aCoeff hnonconst γ hγ_cont hγ_inj hγ_prop ρ hρ_range
  have h0 : (0 : ℝ) ∈ angles γ ρ := ⟨⟨le_rfl, Real.pi_pos.le⟩, Or.inl rfl⟩
  have hpi : Real.pi ∈ angles γ ρ := ⟨⟨Real.pi_pos.le, le_rfl⟩, Or.inr (Or.inl rfl)⟩
  have heq : val 2 6 aCoeff ρ Real.pi = val 2 6 aCoeff ρ 0 := by
    unfold val
    rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
      Complex.exp_pi_mul_I, mul_neg_one, L_eq, L_eq]
    have hneg2 : (-(ρ : ℂ)) ^ 2 = (ρ : ℂ) ^ 2 := by ring
    have hneg6 : (-(ρ : ℂ)) ^ 6 = (ρ : ℂ) ^ 6 := by ring
    rw [hneg2, hneg6]
  rcases hmono with hm | ha
  · exact (hm h0 hpi Real.pi_pos).ne heq.symm
  · exact (ha h0 hpi Real.pi_pos).ne heq
