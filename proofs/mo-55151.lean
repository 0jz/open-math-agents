import OMAStatements.S_mo_55151

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BoundedContinuousFunction FourierTransform
namespace OMA.S_mo_55151

section
open Complex
def damping (x : ℝ) : ℂ := (Real.exp (-2*Real.pi*|x|) : ℝ)
def density (x : ℝ) : ℂ := (cauchyPDFReal 0 1 x : ℝ)
def leftRate (w : ℝ) : ℂ := 2*(Real.pi:ℂ)*(1-(w:ℂ)*I)
def rightRate (w : ℝ) : ℂ := -2*(Real.pi:ℂ)*(1+(w:ℂ)*I)

theorem left_pos (w : ℝ) : 0 < (leftRate w).re := by
  simp [leftRate,mul_re,mul_im]; positivity

theorem right_neg (w : ℝ) : (rightRate w).re < 0 := by
  simp [rightRate,mul_re,mul_im]; positivity

def integrand (w x : ℝ) := Complex.exp ((-2*Real.pi*x*w : ℝ) * Complex.I)*damping x

theorem left_kernel (w : ℝ) : EqOn (integrand w) (fun x : ℝ => Complex.exp (leftRate w*x)) (Iic 0) := by
  intro x hx
  simp only [integrand,damping,abs_of_nonpos (show x ≤ 0 from hx),Complex.ofReal_exp,← Complex.exp_add]
  congr 1; push_cast; unfold leftRate; ring

theorem right_kernel (w : ℝ) : EqOn (integrand w) (fun x : ℝ => Complex.exp (rightRate w*x)) (Ioi 0) := by
  intro x hx
  simp only [integrand,damping,abs_of_pos (show 0 < x from hx),Complex.ofReal_exp,← Complex.exp_add]
  congr 1; push_cast; unfold rightRate; ring

theorem integrable_kernel (w : ℝ) : Integrable (integrand w) := by
  have a := (integrableOn_exp_mul_complex_Iic (left_pos w) 0).congr_fun (left_kernel w).symm measurableSet_Iic
  have b := (integrableOn_exp_mul_complex_Ioi (right_neg w) 0).congr_fun (right_kernel w).symm measurableSet_Ioi
  simpa using a.union b

theorem rational (w : ℝ) : 1 / leftRate w - 1 / rightRate w = density w := by
  have ha : leftRate w ≠ 0 := fun e => by have h := left_pos w; rw [e] at h; exact lt_irrefl _ h
  have hb : rightRate w ≠ 0 := fun e => by have h := right_neg w; rw [e] at h; exact lt_irrefl _ h
  have hw : ((w:ℂ)^2+1) ≠ 0 := by exact_mod_cast (show w^2+1 ≠ 0 by positivity)
  have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp only [density,cauchyPDFReal_def,NNReal.coe_one,sub_zero,one_pow,mul_one,
    Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_one]
  field_simp
  unfold leftRate rightRate
  ring_nf
  rw [Complex.I_sq]
  ring

theorem Fourier_damping : 𝓕 damping = density := by
  funext w
  rw [Real.fourier_real_eq_integral_exp_smul]
  change (∫ x : ℝ, integrand w x) = density w
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0) (integrable_kernel w).integrableOn (integrable_kernel w).integrableOn,
    setIntegral_congr_fun measurableSet_Iic (left_kernel w),setIntegral_congr_fun measurableSet_Ioi (right_kernel w),
    integral_exp_mul_complex_Iic (left_pos w),integral_exp_mul_complex_Ioi (right_neg w)]
  simpa [sub_eq_add_neg,neg_div] using rational w

theorem characteristic (t : ℝ) : charFun (cauchyMeasure 0 1) t = (Real.exp (-|t|):ℝ) := by
  have hc : Continuous damping := by unfold damping; fun_prop
  have hi : Integrable damping := by
    have h0 : integrand 0 = damping := by funext x; simp [integrand]
    exact h0 ▸ integrable_kernel 0
  have hj : Integrable density := (integrable_cauchyPDFReal 0 (γ := 1)).ofReal
  have hv := hc.fourierInv_fourier_eq hi (Fourier_damping ▸ hj)
  have hv' := congrFun hv (t/(2*Real.pi))
  rw [Fourier_damping,Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul] at hv'
  calc
    charFun (cauchyMeasure 0 1) t = ∫ x : ℝ, Complex.exp ((-2*Real.pi*x*(-(t/(2*Real.pi))) : ℝ)*I) • density x := by
      rw [charFun_apply_real,cauchyMeasure_of_scale_ne_zero _ (by norm_num),
        integral_withDensity_eq_integral_toReal_smul (measurable_cauchyPDF 0 1) (by filter_upwards with x; exact ENNReal.ofReal_lt_top)]
      apply integral_congr_ae; filter_upwards with x
      rw [show -2*Real.pi*x*(-(t/(2*Real.pi))) = t*x by field_simp]
      have hd : 0 ≤ cauchyPDFReal 0 1 x := (cauchyPDF_pos 0 one_ne_zero x).le
      simp [density,cauchyPDF,hd,
        Complex.real_smul,smul_eq_mul,mul_comm]
    _ = damping (t/(2*Real.pi)) := hv'
    _ = _ := by
      unfold damping
      rw [abs_div,abs_of_pos (by positivity : 0 < 2*Real.pi)]
      congr 2; field_simp
end

section
open Complex
theorem cf_ref (t : ℝ) : charFun reference t = (Real.exp (-|t|) : ℝ) := characteristic t

theorem cf_sign (h t : ℝ) : charFun (signLaw h) t = (Real.cos (h*t) : ℝ) := by
  rw [charFun_apply_real]
  unfold signLaw
  rw [ProbabilityMeasure.coe_mk,integral_bernoulliMeasure]
  simp only [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_cos,
    Complex.cos,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,Complex.ofReal_sub]
  have e : (t:ℂ)*h*I = ((h:ℂ)*t)*I := by ring
  have e' : (t:ℂ)*(-h)*I = -(((h:ℂ)*t)*I) := by ring
  rw [e,e']; ring_nf

theorem cf_add (a b : ProbabilityMeasure ℝ) (t : ℝ) :
    charFun (addLaw a b) t = charFun a t * charFun b t :=
  charFun_conv t

theorem cf_displaced (t : ℝ) : charFun displaced t =
    ((Real.exp (-|t|) * Real.cos t : ℝ) : ℂ) := by
  simp [displaced,cf_add,cf_ref,cf_sign]

theorem cf_repeat (a : ProbabilityMeasure ℝ) (t : ℝ) (k : ℕ) :
    charFun (repeated a k) t = (charFun a t)^k := by
  induction k with
  | zero => simp [repeated]
  | succ k ih => rw [repeated,cf_add,ih,pow_succ]

theorem cf_scaled (c t : ℝ) (a : ProbabilityMeasure ℝ) :
    charFun (scaled c a) t = charFun a (c*t) := charFun_map_mul c t

theorem cf_mixed {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) (t : ℝ) :
    charFun (mixed n k) t = charFun reference t * ((Real.cos (t/n) : ℝ) : ℂ)^k := by
  have pos : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold mixed
  rw [cf_scaled,cf_add,cf_repeat,cf_repeat,cf_ref,cf_displaced,Complex.ofReal_mul,mul_pow,
    ← mul_assoc,← pow_add,Nat.sub_add_cancel hk,cf_ref,← Complex.ofReal_pow,← Real.exp_nat_mul]
  have h : (n:ℝ)*(-|((n:ℝ)⁻¹*t)|) = -|t| := by rw [abs_mul,abs_of_pos (inv_pos.mpr pos)]; field_simp
  rw [h,show (n:ℝ)⁻¹*t=t/n by ring]

theorem cauchy_stable {n : ℕ} (hn : 0 < n) :
    scaled (n:ℝ)⁻¹ (repeated reference n) = reference := by
  apply Subtype.ext
  change ((scaled (n:ℝ)⁻¹ (repeated reference n)) : Measure ℝ) = (reference : Measure ℝ)
  apply Measure.ext_of_charFun
  funext t
  rw [cf_scaled,cf_repeat,cf_ref,cf_ref,← Complex.ofReal_pow,← Real.exp_nat_mul]
  congr 2
  have h : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [abs_mul,abs_of_pos (inv_pos.mpr h)]; field_simp
end

section
open Complex
theorem cusp (a : ℝ → ℝ) (ha : DifferentiableAt ℝ a 0) (ha₀ : a 0 ≠ 0) :
    ¬ DifferentiableAt ℝ (fun t : ℝ => Real.exp (-|t|)*a t) 0 := by
  intro hd
  have h := hd.div ha ha₀
  have hn := ha.continuousAt.eventually_ne ha₀
  have he : (fun t : ℝ => Real.exp (-|t|)) =ᶠ[𝓝 0] (fun t => (Real.exp (-|t|)*a t)/a t) :=
    hn.mono fun t ht => (mul_div_cancel_right₀ _ ht).symm
  have hl := (h.congr_of_eventuallyEq he).log (by simp)
  apply not_differentiableAt_abs_zero
  have hneg : DifferentiableAt ℝ (fun t : ℝ => -Real.log (Real.exp (-|t|))) 0 := hl.neg
  simpa only [Real.log_exp,neg_neg] using hneg

theorem no_moment {a : ProbabilityMeasure ℝ} {g : ℝ → ℝ} (hg : DifferentiableAt ℝ g 0) (h0 : g 0 ≠ 0)
    (hf : ∀ t, (charFun a t).re = Real.exp (-|t|)*g t) : ¬ MemLp id 2 (a : Measure ℝ) := by
  intro hm
  have hd := (contDiff_charFun (n := 2) hm).differentiable (by norm_num) (0:ℝ)
  have hre := Complex.reCLM.differentiableAt.comp 0 hd
  have heq : (fun t : ℝ => (charFun a t).re) = fun t => Real.exp (-|t|)*g t := funext hf
  change DifferentiableAt ℝ (fun t : ℝ => (charFun a t).re) 0 at hre
  exact cusp g hg h0 (heq ▸ hre)

theorem ref_infinite : ¬ MemLp id 2 (reference : Measure ℝ) :=
  no_moment (g := fun _ => 1) (by fun_prop) (by norm_num) (fun t => by rw [cf_ref,Complex.ofReal_re,mul_one])

theorem displaced_infinite : ¬ MemLp id 2 (displaced : Measure ℝ) :=
  no_moment (g := Real.cos) (by fun_prop) (by simp) (fun t => by rw [cf_displaced]; rfl)

theorem distinct : displaced ≠ reference := by
  intro h
  have he := congrArg (fun a : ProbabilityMeasure ℝ => charFun a (Real.pi/2)) h
  change charFun displaced (Real.pi/2) = charFun reference (Real.pi/2) at he
  rw [cf_displaced,cf_ref,Real.cos_pi_div_two,mul_zero,Complex.ofReal_zero] at he
  exact (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)) he.symm
end

section
theorem parabolic {g d : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (d t) t) (M : ℝ)
    (hd : ∀ t, 0 ≤ t → d t ≤ 2*M*t) (h : ℝ) (hh : 0 ≤ h) :
    g h - g 0 ≤ M*h^2 := by
  let a (t : ℝ) := M*t^2-g t
  have da (t : ℝ) : HasDerivAt a (2*M*t-d t) t := by
    have hs := (((hasDerivAt_id t).pow 2).const_mul M).sub (hg t)
    convert! hs using 1 <;> dsimp [a] <;> ring
  have inc : MonotoneOn a (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (continuous_iff_continuousAt.mpr fun t => (da t).continuousAt).continuousOn
      (fun t _ => (da t).hasDerivWithinAt)
    intro t ht
    exact sub_nonneg.mpr (hd t (interior_subset ht))
  have hi := inc (mem_Ici.mpr le_rfl) (mem_Ici.mpr hh) hh
  simp [a] at hi; linarith

theorem second_diff {f d : ℝ → ℝ} (M : ℝ≥0) (hf : ∀ x, HasDerivAt f (d x) x)
    (hd : LipschitzWith M d) (x h : ℝ) (hh : 0 ≤ h) :
    |(f (x+h)+f (x-h))/2-f x| ≤ (M:ℝ)*h^2/2 := by
  let g (t : ℝ) := f (x+t)+f (x-t)
  let δ (t : ℝ) := d (x+t)-d (x-t)
  have dg (t : ℝ) : HasDerivAt g (δ t) t := by
    have hp := (hf (x+t)).comp t ((hasDerivAt_id t).const_add x)
    have hm := (hf (x-t)).comp t ((hasDerivAt_const t x).sub (hasDerivAt_id t))
    simpa [g,δ,Function.comp_def,Pi.add_def,Pi.sub_def,sub_eq_add_neg] using hp.add hm
  have db (t : ℝ) (ht : 0 ≤ t) : |δ t| ≤ 2*(M:ℝ)*t := by
    have hb := hd.dist_le_mul (x+t) (x-t)
    rwa [Real.dist_eq,Real.dist_eq,show x+t-(x-t) = 2*t by ring,abs_of_nonneg (show 0 ≤ 2*t by positivity),
      show (M:ℝ)*(2*t)=2*(M:ℝ)*t by ring] at hb
  have hu := parabolic dg M (fun t ht => (le_abs_self _).trans (db t ht)) h hh
  have hl := parabolic (g := fun t => -g t) (fun t => (dg t).neg) M
    (fun t ht => (neg_le_abs _).trans (db t ht)) h hh
  simp [g] at hu hl
  apply abs_le.mpr
  constructor <;> linarith
end

section
theorem ext_cf {a b : ProbabilityMeasure ℝ} (h : ∀ t : ℝ, charFun a t = charFun b t) : a = b := by
  apply Subtype.ext
  change (a : Measure ℝ) = (b : Measure ℝ)
  exact Measure.ext_of_charFun (funext h)

theorem mixed_zero {n : ℕ} (hn : 0 < n) : mixed n 0 = reference := by
  apply ext_cf
  intro t; simp [cf_mixed hn (Nat.zero_le n)]

theorem mixed_all {n : ℕ} (_hn : 0 < n) :
    mixed n n = scaled (n:ℝ)⁻¹ (repeated displaced n) := by
  apply ext_cf
  intro t
  rw [mixed,cf_scaled,cf_scaled,cf_add,Nat.sub_self,cf_repeat,pow_zero,one_mul]

theorem swap {n k : ℕ} (hk : k < n) :
    mixed n (k+1) = addLaw (mixed n k) (signLaw (n:ℝ)⁻¹) := by
  apply ext_cf
  intro t
  rw [cf_mixed (Nat.zero_lt_of_lt hk) hk,cf_add,cf_mixed (Nat.zero_lt_of_lt hk) hk.le,cf_sign,pow_succ]
  rw [show (n:ℝ)⁻¹*t = t/n by ring,mul_assoc]

theorem telescope {E : Type*} [PseudoMetricSpace E] (F : ℕ → E) (n : ℕ) (b : ℝ)
    (h : ∀ k < n, dist (F k) (F (k+1)) ≤ b) : dist (F 0) (F n) ≤ n*b := by
  apply (dist_le_range_sum_dist F n).trans
  calc
    _ ≤ ∑ _k ∈ Finset.range n, b := Finset.sum_le_sum fun i hi => h i (Finset.mem_range.mp hi)
    _ = _ := by simp

theorem cf_step {n k : ℕ} (hk : k < n) (t : ℝ) :
    dist (charFun (mixed n k) t) (charFun (mixed n (k+1)) t) ≤ (t/n)^2/2 := by
  rw [swap hk,cf_add,cf_sign,dist_eq_norm,← mul_one_sub]
  apply (norm_mul_le ..).trans
  have hcos : ‖(1:ℂ)- (Real.cos ((n:ℝ)⁻¹*t):ℝ)‖ ≤ (t/n)^2/2 := by
    rw [show (n:ℝ)⁻¹*t = t/n by ring,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
    linarith [Real.one_sub_sq_div_two_le_cos (x := t/n)]
  have h := mul_le_mul (norm_charFun_le_one (μ := (mixed n k : Measure ℝ)) t) hcos (norm_nonneg _) zero_le_one
  simpa using h

theorem cf_error {n : ℕ} (hn : 0 < n) (t : ℝ) :
    dist (charFun reference t) (charFun (scaled (n:ℝ)⁻¹ (repeated displaced n)) t) ≤ (t^2/2)/n := by
  have h := telescope (fun k => charFun (mixed n k) t) n _ (fun k hk => cf_step hk t)
  rw [mixed_zero hn,mixed_all hn] at h
  convert h using 1
  field_simp

theorem weak_limit : Tendsto (fun n : ℕ => scaled (n:ℝ)⁻¹ (repeated displaced n)) atTop (𝓝 reference) := by
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr; intro t
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (g := fun n : ℕ => (t^2/2)/(n:ℝ)) (Eventually.of_forall (fun _ => dist_nonneg))
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [dist_comm]; exact cf_error hn t
  · exact tendsto_const_div_atTop_nhds_zero_nat (t^2/2)
end

section
theorem smooth_step (a : ProbabilityMeasure ℝ) (f : ℝ →ᵇ ℝ) (d : ℝ → ℝ) (M : ℝ≥0)
    (hf : ∀ x, HasDerivAt f (d x) x) (hd : LipschitzWith M d) (h : ℝ) (hh : 0 ≤ h) :
    dist (expectation f a) (expectation f (addLaw a (signLaw h))) ≤ (M:ℝ)*h^2/2 := by
  let av (x : ℝ) := (f (x+h)+f (x-h))/2
  have hshift (y : ℝ) : Integrable (fun x => f (x+y)) (a:Measure ℝ) :=
    (integrable_const ‖f‖).mono' (by fun_prop) (Eventually.of_forall fun x => f.norm_coe_le_norm _)
  have hav : Integrable av (a:Measure ℝ) := by
    simpa [av,sub_eq_add_neg,Pi.add_def,Pi.div_def] using ((hshift h).add (hshift (-h))).div_const 2
  have he : expectation f (addLaw a (signLaw h)) = ∫ x, av x ∂(a:Measure ℝ) := by
    unfold expectation
    change (∫ x, f x ∂((a:Measure ℝ) ∗ (signLaw h:Measure ℝ))) = _
    rw [integral_conv (f.integrable _)]
    apply integral_congr_ae; filter_upwards with x
    unfold signLaw
    rw [ProbabilityMeasure.coe_mk,integral_bernoulliMeasure]
    dsimp [av]; rw [← sub_eq_add_neg]; ring
  rw [dist_comm,Real.dist_eq,he,expectation,← integral_sub hav (f.integrable _)]
  have hb := norm_integral_le_of_norm_le_const (μ := (a:Measure ℝ)) (f := fun x => av x-f x)
    (ae_of_all _ fun x => second_diff M hf hd x h hh)
  simpa [Real.norm_eq_abs] using hb

theorem exchange_bound {n : ℕ} (hn : 0 < n) (f : ℝ →ᵇ ℝ) (d : ℝ → ℝ) (M : ℝ≥0)
    (hf : ∀ x, HasDerivAt f (d x) x) (hd : LipschitzWith M d) :
    dist (expectation f reference) (expectation f (scaled (n:ℝ)⁻¹ (repeated displaced n))) ≤
    (M:ℝ)/(2*n) := by
  have h := telescope (fun k => expectation f (mixed n k)) n ((M:ℝ)*((n:ℝ)⁻¹)^2/2) (by
    intro k hk
    rw [swap hk]
    exact smooth_step _ f d M hf hd _ (by positivity))
  rw [mixed_zero hn,mixed_all hn] at h
  convert h using 1
  field_simp
end

section
def hybrid (a b : ProbabilityMeasure ℝ) (c : ℝ) (n k : ℕ) :=
  scaled c (addLaw (repeated a (n-k)) (repeated b k))

theorem cf_hybrid (a b : ProbabilityMeasure ℝ) (c : ℝ) (n k : ℕ) (t : ℝ) :
    charFun (hybrid a b c n k) t =
      (charFun a (c*t))^(n-k) * (charFun b (c*t))^k := by
  rw [hybrid,cf_scaled,cf_add,cf_repeat,cf_repeat]

theorem compare (a b : ProbabilityMeasure ℝ) (c : ℝ) (n : ℕ) (t : ℝ) :
    dist (charFun (scaled c (repeated a n)) t) (charFun (scaled c (repeated b n)) t) ≤
      n * dist (charFun a (c*t)) (charFun b (c*t)) := by
  let u := charFun a (c*t)
  let v := charFun b (c*t)
  have hu : ‖u‖ ≤ 1 := norm_charFun_le_one _
  have hv : ‖v‖ ≤ 1 := norm_charFun_le_one _
  have h := telescope (fun k => charFun (hybrid a b c n k) t) n (dist u v) (by
    intro k hk
    rw [cf_hybrid,cf_hybrid]
    change dist (u^(n-k)*v^k) (u^(n-(k+1))*v^(k+1)) ≤ dist u v
    rw [show n-k = n-(k+1)+1 by omega,pow_succ,pow_succ,dist_eq_norm,dist_eq_norm,
      show u^(n-(k+1))*u*v^k-u^(n-(k+1))*(v^k*v) = (u^(n-(k+1))*v^k)*(u-v) by ring,norm_mul,norm_mul]
    have h1 : ‖u^(n-(k+1))‖ * ‖v^k‖ ≤ 1 := by
      rw [norm_pow,norm_pow]
      exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) hu) (by positivity) (pow_le_one₀ (norm_nonneg _) hv)
    simpa using mul_le_mul_of_nonneg_right h1 (norm_nonneg (u-v)))
  simpa only [cf_hybrid,cf_scaled,cf_repeat,Nat.sub_zero,Nat.sub_self,pow_zero,mul_one,one_mul] using h

theorem factor_pos {α : ℝ} {n : ℕ} (hn : 0 < n) : 0 < factor α n :=
  Real.rpow_pos_of_pos (by exact_mod_cast hn) _

theorem scale_power {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 0 < n) (t : ℝ) :
    (n:ℝ) * |factor α n*t|^α = |t|^α := by
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [abs_mul,abs_of_pos (factor_pos hn),Real.mul_rpow (factor_pos hn).le (abs_nonneg t),
    factor,← Real.rpow_mul np.le,show (-1/α)*α = -1 by field_simp,Real.rpow_neg_one]
  field_simp

theorem scale_error {α β C : ℝ} {n : ℕ} (hn : 0 < n) (t : ℝ) :
    (n:ℝ) * (C*|factor α n*t|^β) = (C*|t|^β) * (n:ℝ)^(1-β/α) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [abs_mul,abs_of_pos (factor_pos hn),Real.mul_rpow (factor_pos hn).le (abs_nonneg t),
    factor,← Real.rpow_mul np.le,sub_eq_add_neg,Real.rpow_add np,Real.rpow_one,
    show -1/α*β = -(β/α) by ring]
  ring

theorem stable_scaling (a : ProbabilityMeasure ℝ) {α q : ℝ} (hα : 0 < α)
    (ha : ∀ s : ℝ, charFun a s = (Real.exp (-q*|s|^α) : ℝ)) {n : ℕ} (hn : 0 < n) :
    normalized α a n = a := by
  apply ext_cf; intro t
  rw [normalized,cf_scaled,cf_repeat,ha,ha,← Complex.ofReal_pow,← Real.exp_nat_mul,
    show (n:ℝ)*(-q*|factor α n*t|^α) = -q*((n:ℝ)*|factor α n*t|^α) by ring,scale_power hα hn]

theorem stable_exchange (a b : ProbabilityMeasure ℝ) {α β q C : ℝ}
    (hα : 0 < α) (hβ : α < β)
    (ha : ∀ s : ℝ, charFun a s = (Real.exp (-q*|s|^α) : ℝ))
    (hclose : ∀ᶠ s in 𝓝 (0:ℝ), dist (charFun a s) (charFun b s) ≤ C*|s|^β) :
    (∀ t : ℝ, ∀ᶠ n : ℕ in atTop, dist (charFun a t) (charFun (normalized α b n) t) ≤
      (C*|t|^β)*(n:ℝ)^(1-β/α)) ∧ Tendsto (normalized α b) atTop (𝓝 a) := by
  have bounds (t : ℝ) : ∀ᶠ n : ℕ in atTop, dist (charFun a t) (charFun (normalized α b n) t) ≤
      (C*|t|^β)*(n:ℝ)^(1-β/α) := by
    have ht : Tendsto (fun n : ℕ => factor α n*t) atTop (𝓝 0) := by
      have hlim := (tendsto_rpow_neg_atTop (one_div_pos.mpr hα)).comp tendsto_natCast_atTop_atTop
      simpa [factor,neg_div,Function.comp_def] using hlim.mul_const t
    filter_upwards [ht.eventually hclose,eventually_gt_atTop (0:ℕ)] with n hs hn
    calc
      dist (charFun a t) (charFun (normalized α b n) t) =
        dist (charFun (normalized α a n) t) (charFun (normalized α b n) t) := by rw [stable_scaling a hα ha hn]
      _ ≤ n*dist (charFun a (factor α n*t)) (charFun b (factor α n*t)) := compare .. 
      _ ≤ _ := (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg n)).trans_eq (scale_error hn t)
  refine ⟨bounds,ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr (fun t => ?_)⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (g := fun n : ℕ => (C*|t|^β)*(n:ℝ)^(1-β/α)) (Eventually.of_forall (fun _ => dist_nonneg))
  · simpa only [dist_comm] using bounds t
  · have he : 0 < β/α-1 := by have := (lt_div_iff₀ hα).2 (by simpa using hβ : 1*α < β); linarith
    have hlim := (tendsto_rpow_neg_atTop he).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [Function.comp_def,neg_sub] using hlim.const_mul (C*|t|^β)
end

section
theorem full :
    (¬ MemLp id 2 (reference : Measure ℝ)) ∧
    (¬ MemLp id 2 (displaced : Measure ℝ)) ∧ displaced ≠ reference ∧
    (∀ n : ℕ, 0 < n → scaled (n:ℝ)⁻¹ (repeated reference n) = reference) ∧
    (∀ n : ℕ, 0 < n → ∀ (f : ℝ →ᵇ ℝ) (d : ℝ → ℝ) (M : ℝ≥0),
      (∀ x, HasDerivAt f (d x) x) → LipschitzWith M d →
      dist (expectation f reference) (expectation f (scaled (n:ℝ)⁻¹ (repeated displaced n))) ≤
        (M:ℝ)/(2*n)) ∧
    (∀ n : ℕ, 0 < n → ∀ t : ℝ, dist (charFun reference t)
      (charFun (scaled (n:ℝ)⁻¹ (repeated displaced n)) t) ≤ (t^2/2)/n) ∧
    Tendsto (fun n : ℕ => scaled (n:ℝ)⁻¹ (repeated displaced n)) atTop (𝓝 reference) ∧
    (∀ (a b : ProbabilityMeasure ℝ) (α β q C : ℝ), 0 < α → α < β →
      (∀ s : ℝ, charFun a s = (Real.exp (-q*|s|^α) : ℝ)) →
      (∀ᶠ s in 𝓝 (0:ℝ), dist (charFun a s) (charFun b s) ≤ C*|s|^β) →
      (∀ t : ℝ, ∀ᶠ n : ℕ in atTop, dist (charFun a t) (charFun (normalized α b n) t) ≤
        (C*|t|^β)*(n:ℝ)^(1-β/α)) ∧ Tendsto (normalized α b) atTop (𝓝 a)) := by
  exact ⟨ref_infinite,displaced_infinite,distinct,fun _ hn => cauchy_stable hn,
    fun _ hn => exchange_bound hn,fun _ hn => cf_error hn,weak_limit,
    fun a b _ _ _ _ hα hβ => stable_exchange a b hα hβ⟩
end

end OMA.S_mo_55151

theorem OMA.solution : type_of% @OMA.S_mo_55151.main := by
  exact OMA.S_mo_55151.full
