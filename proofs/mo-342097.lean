import OMAStatements.S_mo_342097

open MeasureTheory Filter Set Polynomial ProbabilityTheory
open scoped Topology

namespace OMA.S_mo_342097

noncomputable def hpol (k : ℕ) (x : ℝ) : ℝ := Polynomial.aeval x (Polynomial.hermite k)
noncomputable def gw (b x : ℝ) : ℝ := Real.exp (-b * x^2)
noncomputable def hi (n : ℕ) (b : ℝ) : ℝ := ∫ x : ℝ, hpol n x * gw b x
noncomputable def hj (n : ℕ) (b : ℝ) : ℝ := ∫ x : ℝ, (x * hpol n x) * gw b x

lemma hg_poly {b : ℝ} (hb : 0 < b) (p : Polynomial ℤ) : Integrable (fun x : ℝ => aeval x p * gw b x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    refine (hp.add hq).congr (ae_of_all _ fun x => ?_)
    dsimp only [Pi.add_apply]
    rw [map_add, add_mul]
  | monomial n a =>
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have h := (integrable_rpow_mul_exp_neg_mul_sq hb (s := (n : ℝ)) (by linarith)).const_mul (a : ℝ)
    refine h.congr (ae_of_all _ fun x => ?_)
    dsimp only
    rw [Polynomial.aeval_monomial, Real.rpow_natCast]
    simp [gw, mul_assoc]

lemma hd_pol (n : ℕ) : derivative (hermite (n+1)) = C ((n : ℤ)+1) * hermite n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hermite_succ (n+1), derivative_sub, derivative_mul, derivative_X, ih, derivative_mul, derivative_C, zero_mul, zero_add]
    calc
      _ = hermite (n+1) + C ((n : ℤ)+1) * (X * hermite n - derivative (hermite n)) := by ring
      _ = _ := by rw [← hermite_succ n]; push_cast; simp only [map_add, add_mul, C_1, one_mul]; abel

lemma hpol_neg (n : ℕ) (x : ℝ) : hpol n (-x) = (-1 : ℝ)^n * hpol n x := by
  induction n using Nat.twoStepInduction with
  | zero => simp [hpol]
  | one => simp [hpol]
  | more n h₀ h₁ =>
    simp only [hpol] at *
    simp only [hermite_succ (n+1), hd_pol, map_sub, map_mul, aeval_X, aeval_C, h₀, h₁, pow_succ _ (n+1), pow_succ _ n]
    ring

lemma hg_xp {b : ℝ} (hb : 0 < b) (p : Polynomial ℤ) : Integrable (fun x : ℝ => (x * aeval x p) * gw b x) := by
  refine (hg_poly hb (X*p)).congr (ae_of_all _ fun x => ?_)
  dsimp only
  rw [map_mul, aeval_X]

lemma hg_x {b : ℝ} (hb : 0 < b) (n : ℕ) : Integrable (fun x : ℝ => (x * hpol n x) * gw b x) := hg_xp hb _

lemma by_parts {b : ℝ} (hb : 0 < b) (p : Polynomial ℤ) :
    (∫ x : ℝ, aeval x (derivative p) * gw b x) = 2*b * (∫ x : ℝ, (x * aeval x p) * gw b x) := by
  have hd (x : ℝ) : HasDerivAt (fun x : ℝ => aeval x p * gw b x)
      (aeval x (derivative p) * gw b x - 2*b * ((x * aeval x p) * gw b x)) x := by
    have h₁ : HasDerivAt (fun y : ℝ => aeval y p) (aeval x (derivative p)) x := Polynomial.hasDerivAt_aeval p x
    have h₂ : HasDerivAt (gw b) ((-b * (2*x)) * gw b x) x := by
      change HasDerivAt (fun y : ℝ => Real.exp (-b * y^2)) _ x
      simpa [gw, mul_comm] using (((hasDerivAt_id x).pow 2).const_mul (-b)).exp
    have hh := h₁.mul h₂
    change HasDerivAt (fun y : ℝ => aeval y p * gw b y) _ x at hh
    convert hh using 1
    ring
  have h₁ := hg_poly hb (derivative p)
  have h₂ := hg_xp hb p
  have hz := integral_eq_zero_of_hasDerivAt_of_integrable hd (h₁.sub (h₂.const_mul (2*b))) (hg_poly hb p)
  rwa [integral_sub h₁ (h₂.const_mul _), integral_const_mul, sub_eq_zero] at hz

lemma hi_succ {b : ℝ} (hb : 0 < b) (n : ℕ) : hi (n+1) b = (1 - 2*b) * hj n b := by
  unfold hi hj
  simp only [hpol, hermite_succ n, map_sub, map_mul, aeval_X, sub_mul]
  have hh := hg_x hb n
  unfold hpol at hh
  rw [integral_sub hh (hg_poly hb (derivative (hermite n))), by_parts hb]
  ring

lemma hj_succ {b : ℝ} (hb : 0 < b) (n : ℕ) : hj (n+1) b = ((n : ℝ)+1) / (2*b) * hi n b := by
  have h := by_parts hb (hermite (n+1))
  rw [hd_pol] at h
  have he (x : ℝ) : aeval x (C ((n : ℤ)+1) * hermite n) * gw b x = ((n : ℝ)+1) * (hpol n x * gw b x) := by
    simp only [hpol, map_mul, map_add, map_natCast, map_one, mul_assoc]
  simp_rw [he, integral_const_mul] at h
  change ((n : ℝ)+1) * hi n b = 2*b * hj (n+1) b at h
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity : 2*b ≠ 0)]
  linarith

lemma hj_odd {b : ℝ} (hb : 0 < b) (m : ℕ) :
    (-1 : ℝ)^m * hj (2*m+1) b = (Nat.doubleFactorial (2*m+1) : ℝ) * ((2*b-1)/(2*b))^m * ((2*b)⁻¹ * Real.sqrt (Real.pi/b)) := by
  induction m with
  | zero =>
    have he : Nat.doubleFactorial 1 = 1 := rfl
    have hg : hi 0 b = Real.sqrt (Real.pi/b) := by
      unfold hi
      simp only [hpol, hermite_zero, map_one, one_mul, gw]
      exact integral_gaussian b
    simpa [he, hg, one_div] using hj_succ hb 0
  | succ m ih =>
    have he : 2*(m+1)+1 = (2*m+1)+2 := by omega
    rw [he, Nat.doubleFactorial_add_two, Nat.cast_mul, pow_succ (-1 : ℝ), pow_succ]
    rw [show 2*m+1+2 = (2*m+1+1)+1 by omega, hj_succ hb, hi_succ hb]
    push_cast
    calc
      _ = ((2*(m : ℝ)+1+2) * ((2*b-1)/(2*b))) * ((-1 : ℝ)^m * hj (2*m+1) b) := by ring
      _ = _ := by rw [ih]; ring

noncomputable def pole (n : ℕ) : ℝ := Real.pi * ((n : ℝ) + 1 / 2)
lemma pole_pos (n : ℕ) : 0 < pole n := by unfold pole; positivity
noncomputable def rat (n : ℕ) (x : ℝ) : ℝ := 2 * x / (x^2 + pole n ^ 2)
noncomputable def kr (k n : ℕ) : ℝ := ∫ x : ℝ, hpol k x * gw (1/2) x * rat n x
noncomputable def kt (k : ℕ) : ℝ := ∫ x : ℝ, hpol k x * gw (1/2) x * Real.tanh x

lemma cot_im (x : ℝ) : (Complex.cot ((Real.pi : ℂ) / 2 + (x : ℂ) * Complex.I)).im = -Real.tanh x := by
  rw [add_comm, Complex.cot_eq_cos_div_sin, Complex.cos_add_pi_div_two, Complex.sin_add_pi_div_two,
    neg_div, ← Complex.tan_eq_sin_div_cos, Complex.tan_mul_I]
  simp [Complex.mul_im, Complex.tanh_ofReal_re]

lemma cot_limit (x : ℝ) : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, rat n x) atTop (𝓝 (Real.tanh x)) := by
  let z : ℂ := 1 / 2 + ((x / Real.pi : ℝ) : ℂ) * Complex.I
  have hre : z.re = 1 / 2 := by simp [z, Complex.add_re, Complex.mul_re, Complex.div_re, Complex.normSq_apply]
  have him : z.im = x / Real.pi := by simp [z, Complex.add_im, Complex.mul_im, Complex.div_im, Complex.normSq_apply]
  have hz : z ∈ Complex.integerComplement := by
    rw [Complex.mem_integerComplement_iff]
    rintro ⟨j, hj⟩
    have hh := congrArg Complex.re hj
    rw [hre, Complex.intCast_re] at hh
    have h : ((2*j : ℤ) : ℝ) = 1 := by push_cast; linarith
    exact (by omega : 2*j ≠ 1) (by exact_mod_cast h)
  let v (n : ℕ) : ℝ := ((z + (n : ℂ))⁻¹).im
  have hv (n : ℕ) : v n = -(x / Real.pi) / (((n : ℝ) + 1 / 2)^2 + (x / Real.pi)^2) := by
    simp only [v, Complex.inv_im, Complex.normSq_apply, Complex.add_im, Complex.add_re,
      Complex.natCast_im, Complex.natCast_re, add_zero, hre, him]
    ring
  have hvlim : Tendsto v atTop (𝓝 0) := by
    have h₀ : Tendsto (fun n : ℕ => (n : ℝ) + 1 / 2) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have h : Tendsto (fun n : ℕ => ((n : ℝ) + 1 / 2)^2 + (x / Real.pi)^2) atTop atTop :=
      tendsto_atTop_add_const_right _ _ ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp h₀)
    have ht := (tendsto_inv_atTop_zero.comp h).const_mul (-(x / Real.pi))
    have ht' : Tendsto (fun n : ℕ => -(x / Real.pi) / (((n : ℝ) + 1 / 2)^2 + (x / Real.pi)^2)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using ht
    exact ht'.congr (fun n => (hv n).symm)
  have hterm (n : ℕ) : (cotTerm z n).im + v n - v (n+1) = -Real.pi * rat n x := by
    have hm : ((z - ((n : ℂ)+1))⁻¹).im = v n := by
      rw [hv]
      simp only [Complex.inv_im, Complex.normSq_apply, Complex.sub_im, Complex.sub_re,
        Complex.add_im, Complex.add_re, Complex.natCast_im, Complex.natCast_re, Complex.one_im,
        Complex.one_re, hre, him, add_zero, sub_zero]
      ring
    have hv' : ((z + ((n : ℂ)+1))⁻¹).im = v (n+1) := by simp only [v, Nat.cast_add, Nat.cast_one]
    simp only [cotTerm, Complex.add_im, one_div, hm, hv']
    rw [show v n + v (n+1) + v n - v (n+1) = 2*v n by ring, hv, rat, pole]
    have hp : x^2 + (Real.pi * ((n : ℝ) + 1 / 2))^2 ≠ 0 := by positivity
    have he : ((n : ℝ)+1/2)^2+(x/Real.pi)^2 = (x^2+(Real.pi*((n : ℝ)+1/2))^2)/Real.pi^2 := by
      field_simp [Real.pi_ne_zero]; ring
    rw [he]
    field_simp [Real.pi_ne_zero, hp]
  have hc := Complex.continuous_im.continuousAt.tendsto.comp (tendsto_logDeriv_euler_cot_sub hz)
  have hlim : Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, cotTerm z n).im - v N + v 0) atTop
      (𝓝 (-Real.pi * Real.tanh x)) := by
    have hzz : (Real.pi : ℂ) * z = (Real.pi : ℂ) / 2 + (x : ℂ) * Complex.I := by
      dsimp [z]
      push_cast
      have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      field_simp
    simpa [Function.comp_def, Complex.sub_im, Complex.mul_im, hzz, cot_im, v, one_div] using
      (hc.sub hvlim).add (tendsto_const_nhds (x := v 0))
  have heq (N : ℕ) : (∑ n ∈ Finset.range N, cotTerm z n).im - v N + v 0 =
      -Real.pi * ∑ n ∈ Finset.range N, rat n x := by
    rw [Finset.mul_sum]
    change Complex.imAddGroupHom (∑ n ∈ Finset.range N, cotTerm z n) - v N + v 0 = _
    rw [map_sum]
    change (∑ n ∈ Finset.range N, (cotTerm z n).im) - v N + v 0 = _
    calc
      _ = (∑ n ∈ Finset.range N, (cotTerm z n).im) - ∑ n ∈ Finset.range N, (v (n+1) - v n) := by rw [Finset.sum_range_sub]; ring
      _ = _ := by rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro n hn; rw [← hterm n]; ring
  have h := hlim.const_mul ((-Real.pi)⁻¹)
  change Tendsto (fun N : ℕ => (-Real.pi)⁻¹ * ((∑ n ∈ Finset.range N, cotTerm z n).im - v N + v 0)) atTop _ at h
  simp_rw [heq, ← mul_assoc, inv_mul_cancel₀ (neg_ne_zero.mpr Real.pi_ne_zero), one_mul] at h
  exact h

lemma continuous_rat (n : ℕ) : Continuous (rat n) := by
  unfold rat
  exact (by fun_prop : Continuous fun x : ℝ => 2*x).div (by fun_prop) (fun x => by have := pole_pos n; positivity)

lemma abs_partial_eq (x : ℝ) (M : ℕ) : |∑ n ∈ Finset.range M, rat n x| = ∑ n ∈ Finset.range M, |rat n x| := by
  by_cases hx : 0 ≤ x
  · have hp (n : ℕ) : 0 ≤ rat n x := by unfold rat; positivity
    rw [abs_of_nonneg (Finset.sum_nonneg (fun n _ => hp n))]
    simp_rw [abs_of_nonneg (hp _)]
  · have hp (n : ℕ) : rat n x ≤ 0 := by
      unfold rat
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    rw [abs_of_nonpos (Finset.sum_nonpos (fun n _ => hp n)), ← Finset.sum_neg_distrib]
    simp_rw [abs_of_nonpos (hp _)]

lemma partial_abs (x : ℝ) (N : ℕ) : |∑ n ∈ Finset.range N, rat n x| ≤ 1 := by
  have hmono : Monotone (fun M : ℕ => ∑ n ∈ Finset.range M, |rat n x|) :=
    monotone_nat_of_le_succ (fun M => by rw [Finset.sum_range_succ]; exact le_add_of_nonneg_right (abs_nonneg _))
  have HH : Tendsto (fun M : ℕ => |∑ n ∈ Finset.range M, rat n x|) atTop (𝓝 |Real.tanh x|) := (cot_limit x).abs
  have H : |∑ n ∈ Finset.range N, rat n x| ≤ |Real.tanh x| :=
    ge_of_tendsto HH (by filter_upwards [eventually_ge_atTop N] with M hM; rw [abs_partial_eq, abs_partial_eq]; exact hmono hM)
  exact H.trans (Real.abs_tanh_lt_one x).le

lemma kr_limit (k : ℕ) : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, kr k n) atTop (𝓝 (kt k)) := by
  let f (x : ℝ) := hpol k x * gw (1/2) x
  have hk : Integrable f := hg_poly (by norm_num) (hermite k)
  have hf : Continuous f := by unfold f hpol gw; fun_prop
  have hI (n : ℕ) : Integrable (fun x => f x * rat n x) := by
    refine hk.norm.mono' (hf.mul (continuous_rat n)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs (rat n x)]
    have h := partial_abs x (n+1)
    rw [abs_partial_eq] at h
    have h' : |rat n x| ≤ ∑ j ∈ Finset.range (n+1), |rat j x| :=
      Finset.single_le_sum (f := fun j => |rat j x|) (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self n))
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (h'.trans h) (norm_nonneg (f x))
  have I (N : ℕ) : (∫ x : ℝ, f x * (∑ n ∈ Finset.range N, rat n x)) = ∑ n ∈ Finset.range N, kr k n := by
    simp_rw [Finset.mul_sum]
    exact integral_finsetSum _ (fun i _ => hI i)
  have H : Tendsto (fun N : ℕ => ∫ x : ℝ, f x * ∑ n ∈ Finset.range N, rat n x) atTop (𝓝 (kt k)) := by
    refine tendsto_integral_of_dominated_convergence (fun x : ℝ => ‖f x‖) (fun N => ?_)
      hk.norm (fun N => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · exact (hf.mul (continuous_finsetSum _ fun i _ => continuous_rat i)).aestronglyMeasurable
    · rw [norm_mul, Real.norm_eq_abs (∑ n ∈ Finset.range N, rat n x)]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (partial_abs x N) (norm_nonneg (f x))
    · exact (cot_limit x).const_mul (f x)
  simpa only [I] using H

lemma laplace_kernel (k : ℕ) (a : ℝ) (ha : 0 < a) :
    ((∫ x : ℝ, hpol k x * gw (1/2) x * (2*x/(x^2+a^2))) =
      ∫ t in Ioi (0 : ℝ), (2*Real.exp (-a^2*t))*hj k (t+1/2)) ∧
    IntegrableOn (fun t : ℝ => (2*Real.exp (-a^2*t))*hj k (t+1/2)) (Ioi 0) := by
  let P (x : ℝ) := 2*((x*hpol k x)*gw (1/2) x)
  let F (x t : ℝ) := P x * Real.exp (-(x^2+a^2)*t)
  have hp : Integrable (Function.uncurry F) (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have ha' : -(a^2) < 0 := neg_lt_zero.mpr (pow_pos ha 2)
    have hxint : Integrable P := (hg_x (by norm_num : (0 : ℝ) < 1/2) k).const_mul 2
    have h := hxint.norm.mul_prod (integrableOn_exp_mul_Ioi ha' 0)
    refine h.mono' ?_ ?_
    · apply Continuous.aestronglyMeasurable
      unfold Function.uncurry F P hpol gw
      fun_prop
    · have hts : ∀ᵐ p : ℝ × ℝ ∂(volume.prod (volume.restrict (Ioi (0 : ℝ)))), 0 < p.2 :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
      filter_upwards [hts] with p ht
      change ‖P p.1 * Real.exp (-(p.1^2+a^2)*p.2)‖ ≤ ‖P p.1‖ * Real.exp (-a^2*p.2)
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sq_nonneg p.1) ht.le])) (norm_nonneg _)
  have hleft (x : ℝ) : (∫ t in Ioi (0 : ℝ), F x t) = hpol k x * gw (1/2) x * (2*x/(x^2+a^2)) := by
    have hpos : 0 < x^2+a^2 := by positivity
    unfold F P
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hpos)]
    simp only [mul_zero, Real.exp_zero, neg_div_neg_eq]
    ring
  have hright (t : ℝ) : (∫ x : ℝ, F x t) = (2*Real.exp (-a^2*t))*hj k (t+1/2) := by
    unfold hj
    rw [← integral_const_mul]
    apply integral_congr_ae (ae_of_all _ fun x => ?_)
    unfold F P gw
    rw [show -(x^2+a^2)*t = -a^2*t + -(t*x^2) by ring, Real.exp_add,
      show -(t+1/2)*x^2 = -(1/2)*x^2 + -(t*x^2) by ring, Real.exp_add]
    ring
  constructor
  · simpa only [hleft, hright] using integral_integral_swap hp
  · have h := hp.integral_prod_right
    change Integrable (fun t : ℝ => ∫ x : ℝ, F x t) _ at h
    unfold IntegrableOn
    simpa only [hright] using h

noncomputable def shape (m : ℕ) (a t : ℝ) : ℝ :=
  Real.exp (-a^2*t) * ((2*(t+1/2)-1)/(2*(t+1/2)))^m *
    ((2*(t+1/2))⁻¹ * Real.sqrt (Real.pi/(t+1/2)))
noncomputable def rb (m : ℕ) (a : ℝ) : ℝ := 1/18 * Real.exp (-((2*a^2+3)*Real.sqrt (2*(m : ℝ)+1)))

lemma shape_nonneg (m : ℕ) (a t : ℝ) (ht : 0 < t) : 0 ≤ shape m a t := by
  have hb : 0 ≤ 2*(t+1/2)-1 := by linarith
  unfold shape
  positivity

lemma kernel_lower (m : ℕ) (a : ℝ) (t : ℝ)
    (ht : t ∈ Icc (Real.sqrt (2*(m : ℝ)+1)) (Real.sqrt (2*(m : ℝ)+1)+1)) : rb m a ≤ shape m a t := by
  let s := Real.sqrt (2*(m : ℝ)+1)
  let b := t+1/2
  have hs₂ : s^2 = 2*(m : ℝ)+1 := Real.sq_sqrt (by positivity)
  have hs : 1 ≤ s := calc
    1 = Real.sqrt 1 := by simp
    _ ≤ s := Real.sqrt_le_sqrt (by linarith [show 0 ≤ (m : ℝ) by positivity])
  have ht₁ : s ≤ t := ht.1
  have ht₂ : t ≤ s+1 := ht.2
  have htpos : 0 < t := by linarith
  have hb : 0 < b := by dsimp [b]; linarith
  have haexp : Real.exp (-(2*a^2*s)) ≤ Real.exp (-a^2*t) := by
    apply Real.exp_le_exp.mpr
    have hh : t ≤ 2*s := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hh (sq_nonneg a)]
  have hq : Real.exp (-(1/(2*t))) ≤ (2*b-1)/(2*b) := by
    have hh := Real.add_one_le_exp (1/(2*t))
    rw [Real.exp_neg]
    have hqeq : (2*b-1)/(2*b) = (1/(2*t)+1)⁻¹ := by
      dsimp [b]
      field_simp [show 2*t+1 ≠ 0 by positivity]
      ring
    rw [hqeq]
    exact inv_anti₀ (by positivity) hh
  have hpow : Real.exp (-s) ≤ ((2*b-1)/(2*b))^m := by
    calc
      _ ≤ Real.exp (-(1/(2*t)) * (m : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have h : (m : ℝ) / (2*t) ≤ s := (div_le_iff₀ (by positivity)).2 (by nlinarith [mul_le_mul_of_nonneg_left ht₁ (show 0 ≤ s by linarith)])
        rw [neg_mul, one_div, mul_comm (2*t)⁻¹, ← div_eq_mul_inv]
        linarith
      _ = Real.exp (-(1/(2*t))) ^ m := by rw [← Real.exp_nat_mul, mul_comm]
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le hq _
  have hsb : b ≤ 3 * Real.exp s := by
    have hse : s ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
    dsimp [b]; linarith
  have hsqrt : b⁻¹ ≤ Real.sqrt (Real.pi/b) := by
    refine (Real.le_sqrt (by positivity) (by positivity)).2 ?_
    have hp : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
    have hb1 : 1 ≤ b := by dsimp [b]; linarith
    field_simp
    nlinarith [mul_le_mul hp hb1 (by norm_num : (0 : ℝ) ≤ 1) Real.pi_pos.le]
  have hden : (1/18)*Real.exp (-(2*s)) ≤ (2*b)⁻¹ * Real.sqrt (Real.pi/b) := by
    calc
      _ = (2*(3*Real.exp s)^2)⁻¹ := by
        rw [show -(2*s) = -(s+s) by ring, Real.exp_neg, Real.exp_add]
        ring
      _ ≤ (2*b^2)⁻¹ := inv_anti₀ (by positivity) (by gcongr)
      _ = (2*b)⁻¹ * b⁻¹ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsqrt (by positivity)
  have hh := mul_le_mul (mul_le_mul haexp hpow (Real.exp_pos _).le
    ((Real.exp_pos _).le.trans haexp)) hden (by positivity)
    (mul_nonneg (Real.exp_pos _).le (pow_nonneg ((Real.exp_pos _).le.trans hq) _))
  have he : rb m a = Real.exp (-(2*a^2*s)) * Real.exp (-s) * (1/18 * Real.exp (-(2*s))) := by
    change 1/18 * Real.exp (-((2*a^2+3)*s)) = _
    rw [show -((2*a^2+3)*s) = (-(2*a^2*s)+ -s)+ -(2*s) by ring, Real.exp_add, Real.exp_add]
    ring
  rw [he]
  exact hh

lemma signed_bound (m n : ℕ) :
    0 ≤ (-1 : ℝ)^m * kr (2*m+1) n ∧
    (2 * (Nat.doubleFactorial (2*m+1) : ℝ))*rb m (pole n) ≤ (-1 : ℝ)^m * kr (2*m+1) n := by
  let a := pole n
  let J (t : ℝ) := (2*Real.exp (-a^2*t))*hj (2*m+1) (t+1/2)
  let f (t : ℝ) := (-1 : ℝ)^m * J t
  obtain ⟨hj', hJ⟩ := laplace_kernel (2*m+1) a (pole_pos n)
  change kr (2*m+1) n = ∫ t in Ioi (0 : ℝ), J t at hj'
  have hf (t : ℝ) (ht : 0 < t) : f t = (2 * (Nat.doubleFactorial (2*m+1) : ℝ)) * shape m a t := by
    calc
      _ = (2*Real.exp (-a^2*t))*((-1 : ℝ)^m * hj (2*m+1) (t+1/2)) := by unfold f J; ring
      _ = _ := by rw [hj_odd (by positivity)]; unfold shape; ring
  rw [hj', ← integral_const_mul]
  change 0 ≤ (∫ t in Ioi (0 : ℝ), f t) ∧ _ ≤ (∫ t in Ioi (0 : ℝ), f t)
  have hnon : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := (volume : Measure ℝ))] with t ht
    change 0 ≤ f t
    rw [hf t ht]
    exact mul_nonneg (by positivity) (shape_nonneg m a t ht)
  refine ⟨integral_nonneg_of_ae hnon, ?_⟩
  let s := Real.sqrt (2*(m : ℝ)+1)
  let L := (2 * (Nat.doubleFactorial (2*m+1) : ℝ))*rb m a
  have hs : 0 < s := by dsimp [s]; positivity
  have hsub : Icc s (s+1) ⊆ Ioi 0 := fun t ht => hs.trans_le ht.1
  have hif : IntegrableOn f (Ioi 0) := hJ.const_mul _
  have hconst : IntegrableOn (fun _ : ℝ => L) (Icc s (s+1)) := integrableOn_const (C := L) (by simp)
  calc
    L = ∫ _t in Icc s (s+1), L := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith : s ≤ s+1)]
      simp
    _ ≤ ∫ t in Icc s (s+1), f t := by
      refine setIntegral_mono_on hconst (hif.mono_set hsub) measurableSet_Icc ?_
      intro t ht
      change L ≤ f t
      rw [hf t (hsub ht)]
      exact mul_le_mul_of_nonneg_left (kernel_lower m a t ht) (by positivity)
    _ ≤ _ := setIntegral_mono_set hif hnon (ae_of_all _ fun _ hx => hsub hx)

lemma signed_limit (m : ℕ) : (2 * (Nat.doubleFactorial (2*m+1) : ℝ))*rb m (pole 0) ≤ |kt (2*m+1)| := by
  let k := 2*m+1
  let L := (2 * (Nat.doubleFactorial (2*m+1) : ℝ))*rb m (pole 0)
  have h := (kr_limit k).const_mul ((-1 : ℝ)^m)
  have H : L ≤ (-1 : ℝ)^m * kt k := by
    apply ge_of_tendsto h
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    change L ≤ (-1 : ℝ)^m * ∑ n ∈ Finset.range N, kr k n
    rw [Finset.mul_sum]
    exact (signed_bound m 0).2.trans (Finset.single_le_sum (f := fun n => (-1 : ℝ)^m * kr k n)
      (fun i _ => (signed_bound m i).1) (Finset.mem_range.mpr (by omega)))
  apply H.trans
  rcases Nat.even_or_odd m with he | ho
  · simpa [he.neg_one_pow] using le_abs_self (kt k)
  · rw [ho.neg_one_pow, neg_one_mul]
    exact neg_le_abs _

lemma df_sq (m : ℕ) : (2*m+1).factorial ≤ (Nat.doubleFactorial (2*m+1))^2 := by
  induction m with
  | zero => decide
  | succ m ih =>
    have hm : 2*(m+1)+1 = (2*m+1)+2 := by omega
    rw [hm, Nat.doubleFactorial_add_two, Nat.factorial_succ, Nat.factorial_succ (2*m+1), mul_pow]
    rw [pow_two ((2*m+1)+2), Nat.mul_assoc]
    exact Nat.mul_le_mul_left (2*m+1+2) (Nat.mul_le_mul (by omega : 2*m+1+1 ≤ 2*m+1+2) ih)

lemma sqrt_df (m : ℕ) : Real.sqrt (((2*m+1).factorial : ℕ) : ℝ) ≤ Nat.doubleFactorial (2*m+1) := by
  have h : (((2*m+1).factorial : ℕ) : ℝ) ≤ (Nat.doubleFactorial (2*m+1) : ℝ)^2 := by exact_mod_cast df_sq m
  simpa only [Real.sqrt_sq (Nat.cast_nonneg _)] using Real.sqrt_le_sqrt h

noncomputable def gaussC : ℝ := (Real.sqrt (2*Real.pi))⁻¹
lemma gaussC_pos : 0 < gaussC := by unfold gaussC; positivity
lemma coeff_eq (k : ℕ) : tanhCoeff k = (gaussC / Real.sqrt (k.factorial : ℝ)) * kt k := by
  unfold tanhCoeff
  rw [integral_gaussianReal_eq_integral_smul (by norm_num)]
  unfold kt
  rw [← integral_const_mul]
  apply integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul, normalizedHermite, gaussC, hpol, gw]
  rw [show -(x^2)/2 = -(1/2)*x^2 by ring]
  ring

lemma coeff_even (k : ℕ) (hk : Even k) : tanhCoeff k = 0 := by
  have HH : kt k = -kt k := by
    calc
      kt k = ∫ x : ℝ, hpol k (-x) * gw (1/2) (-x) * Real.tanh (-x) :=
        (integral_neg_eq_self (fun x : ℝ => hpol k x * gw (1/2) x * Real.tanh x) volume).symm
      _ = -kt k := by
        unfold kt
        rw [← integral_neg]
        exact integral_congr_ae (ae_of_all _ fun x => by simp [hpol_neg, hk.neg_one_pow, gw])
  rw [coeff_eq, show kt k = 0 by linarith, mul_zero]

lemma normalized_bound (m : ℕ) :
    (gaussC/9)*Real.exp (-((2*(pole 0)^2+3) * Real.sqrt ((2*m+1 : ℕ) : ℝ))) ≤ |tanhCoeff (2*m+1)| := by
  let s := Real.sqrt (((2*m+1).factorial : ℕ) : ℝ)
  have hs : 0 < s := Real.sqrt_pos.2 (by exact_mod_cast Nat.factorial_pos (2*m+1))
  have hr : 0 ≤ rb m (pole 0) := by unfold rb; positivity
  have hfac : (2*s)*rb m (pole 0) ≤ |kt (2*m+1)| :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sqrt_df m) (by norm_num : (0:ℝ) ≤ 2)) hr).trans (signed_limit m)
  rw [coeff_eq, abs_mul, abs_of_pos (div_pos gaussC_pos hs)]
  calc
    _ = (gaussC / s)*((2*s)*rb m (pole 0)) := by
      unfold rb
      push_cast
      field_simp [hs.ne']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hfac (div_pos gaussC_pos hs).le

lemma odd_count (N : ℕ) : ((Finset.range N).filter Odd).card = N / 2 := by
  classical
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp), ih]
      rcases h with ⟨j,hj⟩
      omega
    · rw [ih]
      have hh : n % 2 ≠ 1 := by
        intro hn
        apply h
        exact ⟨n/2, by omega⟩
      omega

lemma odd_density : Tendsto (fun N : ℕ => ((N / 2 : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 (1 / 2 : ℝ)) := by
  have hn : Tendsto (fun N : ℕ => ((N : ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hN : Tendsto (fun N : ℕ => 1 / 2 - (N : ℝ)⁻¹) atTop (𝓝 (1 / 2 : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub hn
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hN tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hnat : n ≤ 2 * (n / 2) + 1 := by omega
    have hh : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
    have he : (1 / 2 : ℝ) - (n : ℝ)⁻¹ = ((n : ℝ)/2-1)/(n : ℝ) := by field_simp
    rw [he]
    exact div_le_div_of_nonneg_right (by linarith) hn'.le
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    apply (div_le_iff₀ hn').2
    have hnat : 2 * (n / 2) ≤ n := by omega
    have hh : 2 * ((n / 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hnat
    linarith

end OMA.S_mo_342097

open OMA.S_mo_342097

theorem OMA.solution : type_of% @OMA.S_mo_342097.main := by
  let a := gaussC/9
  let b := 2*(pole 0)^2+3
  have ha : 0 < a := div_pos gaussC_pos (by norm_num)
  have hb : 0 < b := by dsimp [b]; positivity
  have ho (k : ℕ) (hk : Odd k) : a * Real.exp (-(b * Real.sqrt (k : ℝ))) ≤ |tanhCoeff k| := by
    obtain ⟨m, rfl⟩ := hk
    exact normalized_bound m
  constructor
  · refine ⟨a,b,ha,hb,fun k hk => ?_⟩
    have hodd : Odd k := Nat.not_even_iff_odd.mp (fun h => hk (coeff_even k h))
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hodd.pos
    have hsq : Real.sqrt (k : ℝ) ≤ k := by
      refine (Real.sqrt_le_iff).2 ⟨by positivity, ?_⟩
      nlinarith
    have hle := neg_le_neg (mul_le_mul_of_nonneg_left hsq hb.le)
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) ha.le).trans (ho k hodd)
  · intro e he'
    refine ⟨a,b,ha,hb,?_⟩
    have hqual (k : ℕ) : (a * Real.exp (-(b * Real.rpow (k : ℝ) (1/2+e))) ≤ |tanhCoeff k|) ↔ Odd k := by
      constructor
      · intro hk
        apply Nat.not_even_iff_odd.mp
        intro h
        rw [coeff_even k h, abs_zero] at hk
        exact (not_le_of_gt (mul_pos ha (Real.exp_pos _))) hk
      · intro hk
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.pos
        have hsq : Real.sqrt (k : ℝ) ≤ Real.rpow (k : ℝ) (1/2+e) := by
          rw [Real.sqrt_eq_rpow]
          exact Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
        have hle := neg_le_neg (mul_le_mul_of_nonneg_left hsq hb.le)
        exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) ha.le).trans (ho k hk)
    have hh (N : ℕ) : countBelow (fun k => a * Real.exp (-(b * Real.rpow (k : ℝ) (1/2+e))) ≤ |tanhCoeff k|) N = N/2 := by
      classical
      unfold countBelow
      simpa only [hqual] using odd_count N
    simpa only [hh] using odd_density