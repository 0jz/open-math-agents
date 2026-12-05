import OMAStatements.S_mo_468110

namespace OMA.S_mo_468110
open Complex MeasureTheory Filter Set
open scoped Topology

lemma omaAlphaCube : alpha ^ 3 = 1 := by
  rw [alpha, ← Complex.exp_nat_mul]
  have h : (3 : ℂ) * (2 * (Real.pi : ℂ) * I / 3) = 2 * (Real.pi : ℂ) * I := by ring
  simpa only [Nat.cast_ofNat, h] using Complex.exp_two_pi_mul_I

lemma omaAlphaNe : alpha ≠ 1 := by
  simpa [alpha] using (Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (k := 1) (N := 3) (by decide))

lemma omaAlphaSum : 1 + alpha + alpha^2 = 0 := by
  have h : (alpha - 1) * (1 + alpha + alpha^2) = 0 := by
    linear_combination omaAlphaCube
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr omaAlphaNe)

lemma omaExpD (r : ℂ) (t : ℝ) :
    HasDerivAt (fun x : ℝ => cexp (r * (x : ℂ))) (r * cexp (r * (t : ℂ))) t := by
  have h := (Complex.hasDerivAt_exp (r * (t : ℂ))).comp (t : ℂ)
    ((hasDerivAt_id (t : ℂ)).const_mul r)
  simpa [mul_comm] using h.comp_ofReal

noncomputable def omaV (r : ℂ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  cexp (r * (x : ℂ)) * ∫ t in 0..x, cexp (-r * (t : ℂ)) * f t

lemma omaV_eq (r : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    omaV r f x = ∫ t in 0..x, cexp (r * ((x : ℂ) - (t : ℂ))) * f t := by
  simp only [omaV, ← intervalIntegral.integral_const_mul, ← mul_assoc,
    ← Complex.exp_add, neg_mul, sub_eq_add_neg, mul_add, mul_neg]

lemma omaVD (r : ℂ) {f : ℝ → ℂ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (omaV r f) (r * omaV r f x + f x) x := by
  have hc : Continuous (fun t : ℝ => cexp (-r * (t : ℂ)) * f t) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul hf
  have h := (omaExpD r x).fun_mul (hc.integral_hasStrictDerivAt 0 x).hasDerivAt
  change HasDerivAt (omaV r f) _ x at h
  convert h using 1
  rw [omaV, mul_assoc r, add_right_inj, ← mul_assoc, ← Complex.exp_add]
  simp [neg_mul]

noncomputable def omaR (k a : ℂ) : ℂ := I * a * k

noncomputable def omaM (k : ℂ) (f : ℝ → ℂ) (n : ℕ) (x : ℝ) : ℂ :=
  (omaR k 1)^n * omaV (omaR k 1) f x +
    alpha * (omaR k alpha)^n * omaV (omaR k alpha) f x +
    alpha^2 * (omaR k (alpha^2))^n * omaV (omaR k (alpha^2)) f x

noncomputable def omaS (k : ℂ) (n : ℕ) : ℂ :=
  (omaR k 1)^n + alpha * (omaR k alpha)^n + alpha^2 * (omaR k (alpha^2))^n

lemma omaMD (k : ℂ) {f : ℝ → ℂ} (hf : Continuous f) (n : ℕ) (x : ℝ) :
    HasDerivAt (omaM k f n) (omaM k f (n+1) x + omaS k n * f x) x := by
  have h := (((omaVD (omaR k 1) hf x).const_mul ((omaR k 1)^n)).add
    ((omaVD (omaR k alpha) hf x).const_mul (alpha * (omaR k alpha)^n))).add
    ((omaVD (omaR k (alpha^2)) hf x).const_mul (alpha^2 * (omaR k (alpha^2))^n))
  change HasDerivAt (omaM k f n) _ x at h
  convert h using 1
  simp only [omaM, omaS, pow_succ]
  ring

lemma omaRCube (k a : ℂ) (ha : a^3 = 1) : omaR k a ^ 3 = (I*k)^3 := by
  calc
    _ = (I*k)^3 * a^3 := by unfold omaR; ring
    _ = _ := by rw [ha, mul_one]

lemma omaMCube (k : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    omaM k f 3 x = (I*k)^3 * omaM k f 0 x := by
  have h : (alpha^2)^3 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, omaAlphaCube, one_pow]
  simp only [omaM, omaRCube k 1 (one_pow _), omaRCube k _ omaAlphaCube, omaRCube k _ h,
    pow_zero, mul_one, one_mul]
  ring

lemma omaS0 (k : ℂ) : omaS k 0 = 0 := by simpa [omaS] using omaAlphaSum

lemma omaS1 (k : ℂ) : omaS k 1 = 0 := by
  simp only [omaS, omaR, pow_one]
  linear_combination (I*k) * omaAlphaSum + (I*k*alpha) * omaAlphaCube

lemma omaS2 (k : ℂ) : omaS k 2 = -(3*k^2) := by
  calc
    _ = Complex.I^2*k^2*(1 + alpha^3 + (alpha^3)^2) := by unfold omaS omaR; ring
    _ = _ := by rw [omaAlphaCube, Complex.I_sq]; ring

lemma omaM_eq (k : ℂ) {f : ℝ → ℂ} (hf : Continuous f) (x : ℝ) :
    omaM k f 0 x = ∫ t in 0..x,
      (cexp (I*k*((x : ℂ)-(t : ℂ))) + alpha * cexp (I*alpha*k*((x : ℂ)-(t : ℂ))) +
        alpha^2 * cexp (I*alpha^2*k*((x : ℂ)-(t : ℂ)))) * f t := by
  have hc (r : ℂ) : Continuous (fun t : ℝ => cexp (r*((x : ℂ)-(t : ℂ))) * f t) :=
    (Complex.continuous_exp.comp (continuous_const.mul (continuous_const.sub Complex.continuous_ofReal))).mul hf
  have h₀ := (hc (I*k)).intervalIntegrable (μ := volume) 0 x
  have h₁ := ((hc (I*alpha*k)).const_mul alpha).intervalIntegrable (μ := volume) 0 x
  have h₂ := ((hc (I*alpha^2*k)).const_mul (alpha^2)).intervalIntegrable (μ := volume) 0 x
  simp only [mul_assoc] at h₀ h₁ h₂
  simp only [omaM, pow_zero, one_mul, mul_one, omaV_eq, omaR, ← intervalIntegral.integral_const_mul,
    add_mul, mul_assoc]
  rw [intervalIntegral.integral_add (h₀.add h₁) h₂, intervalIntegral.integral_add h₀ h₁]

end OMA.S_mo_468110

open OMA.S_mo_468110 Complex Filter Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_468110.main := by
  intro u k j ψ hu hk hψ hEq
  let f : ℝ → ℂ := fun t => (u t : ℂ) * ψ t
  have hf : Continuous f := (Complex.continuous_ofReal.comp hu).mul hψ
  let r := omaR k (alpha ^ (j : ℕ))
  have hr : r ^ 3 = (I*k)^3 := omaRCube k _ (by rw [← pow_mul, Nat.mul_comm, pow_mul, omaAlphaCube, one_pow])
  let d : ℂ := 1 / (3*k^2)
  have hd : d * (3*k^2) = 1 := div_mul_cancel₀ _ (mul_ne_zero (by norm_num) (pow_ne_zero _ hk))
  let Y (n : ℕ) (x : ℝ) := r^n * cexp (r * (x : ℂ)) + d * omaM k f n x
  have hY (n : ℕ) (x : ℝ) : HasDerivAt (Y n) (Y (n+1) x + d * (omaS k n * f x)) x := by
    have h := ((omaExpD r x).const_mul (r^n)).add ((omaMD k hf n x).const_mul d)
    change HasDerivAt (Y n) _ x at h
    convert h using 1
    simp only [Y, pow_succ]
    ring
  have hY0 (x : ℝ) : HasDerivAt (Y 0) (Y 1 x) x := by simpa only [omaS0, zero_mul, mul_zero, add_zero] using hY 0 x
  have hY1 (x : ℝ) : HasDerivAt (Y 1) (Y 2 x) x := by simpa only [omaS1, zero_mul, mul_zero, add_zero] using hY 1 x
  have hY2 (x : ℝ) : HasDerivAt (Y 2) ((I*k)^3 * Y 0 x - f x) x := by
    have h := hY 2 x
    rw [omaS2, neg_mul, mul_neg, ← mul_assoc d, hd, one_mul, ← sub_eq_add_neg] at h
    change HasDerivAt (Y 2) (Y 3 x - f x) x at h
    convert h using 1
    simp only [Y, omaMCube, hr, pow_zero, one_mul]
    ring
  have h0 (x : ℝ) (hx : 0 < x) : ψ x = Y 0 x := by
    rw [hEq x hx.le]
    simp only [Y, pow_zero, one_mul, omaM_eq k hf, r, omaR, d, f, mul_assoc]
  have h1 (x : ℝ) (hx : 0 < x) : deriv ψ x = Y 1 x := by
    apply ((hY0 x).congr_of_eventuallyEq ?_).deriv
    filter_upwards [Ioi_mem_nhds hx] with t ht using h0 t ht
  have h2 (x : ℝ) (hx : 0 < x) : deriv (deriv ψ) x = Y 2 x := by
    apply ((hY1 x).congr_of_eventuallyEq ?_).deriv
    filter_upwards [Ioi_mem_nhds hx] with t ht using h1 t ht
  intro x hx
  have h3 : deriv (deriv (deriv ψ)) x = (I*k)^3 * Y 0 x - f x := by
    apply ((hY2 x).congr_of_eventuallyEq ?_).deriv
    filter_upwards [Ioi_mem_nhds hx] with t ht using h2 t ht
  rw [h3, ← h0 x hx]
  dsimp [f]
  ring