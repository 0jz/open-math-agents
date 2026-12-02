import OMAStatements.S_mo_133632

open MeasureTheory Set Filter
open scoped FourierTransform Topology

namespace OMA.S_mo_133632

noncomputable def exf (x : ℝ) : ℂ := ((max x 0 * Real.exp (-x) : ℝ) : ℂ)

noncomputable def exF (z : ℂ) : ℂ := ((1 + Complex.I * z) ^ 2)⁻¹

lemma exf_cont : Continuous exf := by
  unfold exf
  fun_prop

lemma exf_norm (x : ℝ) : ‖exf x‖ = max x 0 * Real.exp (-x) := by
  rw [exf, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

lemma exF_analytic : AnalyticOnNhd ℂ exF {z : ℂ | |z.im| < 1} := by
  intro z hz
  have h : (1 + Complex.I * z : ℂ) ≠ 0 := by
    intro he
    have hRe := congrArg Complex.re he
    simp [Complex.mul_re] at hRe
    have hz' : z.im < 1 := (abs_lt.mp hz).2
    linarith
  exact (((analyticAt_const.add (analyticAt_const.mul analyticAt_id)).pow 2).inv (pow_ne_zero _ h))

lemma slice_norm (η x : ℝ) : ‖horizontalSlice exF η x‖ = ((1 - η)^2 + x^2)⁻¹ := by
  rw [horizontalSlice, exF, norm_inv, norm_pow, Complex.sq_norm]
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, pow_two, sub_eq_add_neg]

lemma slice_le {b η : ℝ} (hb : 0 < b) (hb' : b < 1) (hη : |η| < b) (x : ℝ) :
    ‖horizontalSlice exF η x‖ ≤ ((1 - b)^2)⁻¹ * (1 + x^2)⁻¹ := by
  rw [slice_norm, ← mul_inv]
  have he := (abs_lt.mp hη).2
  have h₁ : (1 - b)^2 ≤ (1 - η)^2 := by nlinarith [mul_nonneg (show 0 ≤ b - η by linarith) (show 0 ≤ 2 - b - η by linarith)]
  have h₂ : (1 - b)^2 ≤ 1 := by nlinarith [mul_nonneg hb.le (show 0 ≤ 2 - b by linarith)]
  apply inv_anti₀ (by positivity)
  nlinarith [mul_nonneg (show 0 ≤ 1 - (1 - b)^2 by linarith) (sq_nonneg x)]

lemma slice_meas (η : ℝ) : Measurable (horizontalSlice exF η) := by
  unfold horizontalSlice exF
  fun_prop

lemma slice_int {η : ℝ} (hη : |η| < 1) : Integrable (horizontalSlice exF η) := by
  let b := (|η| + 1) / 2
  have h : Integrable (fun x : ℝ => ((1 - b)^2)⁻¹ * (1 + x^2)⁻¹) := integrable_inv_one_add_sq.const_mul _
  apply h.mono' (slice_meas η).aestronglyMeasurable
  exact ae_of_all _ (slice_le (by dsimp [b]; linarith [abs_nonneg η]) (by dsimp [b]; linarith) (by dsimp [b]; linarith))

lemma slice_uniform (b : ℝ) (hb : 0 < b) (hb' : b < 1) : ∃ K : ℝ,
    ∀ η : ℝ, |η| < b → (∫ x : ℝ, ‖horizontalSlice exF η x‖) ≤ K := by
  refine ⟨∫ x : ℝ, ((1 - b)^2)⁻¹ * (1 + x^2)⁻¹, fun η hη => ?_⟩
  exact integral_mono (slice_int (hη.trans hb')).norm (integrable_inv_one_add_sq.const_mul _) (slice_le hb hb' hη)

lemma weight_le (x : ℝ) {r s : ℝ} (hs : 0 < s) :
    x * Real.exp (r * x) ≤ s⁻¹ * Real.exp ((s + r) * x) := by
  calc
    _ ≤ (s⁻¹ * Real.exp (s * x)) * Real.exp (r * x) := mul_le_mul_of_nonneg_right (Real.le_inv_mul_exp x hs) (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add, ← add_mul]

lemma exf_decay (b : ℝ) (hb : b < 1) : DecayBound exf b (1 - b)⁻¹ := by
  refine ⟨by positivity, fun x => ?_⟩
  rw [exf_norm]
  by_cases hx : 0 ≤ x
  · rw [max_eq_left hx, abs_of_nonneg hx]
    simpa only [neg_one_mul, show 1 - b + (-1) = -b by ring] using
      weight_le x (r := -1) (s := 1 - b) (sub_pos.mpr hb)
  · rw [max_eq_right (le_of_not_ge hx), zero_mul]
    positivity

lemma exf_diverge (M : ℝ) : ∃ ε : ℝ, 0 < ε ∧
    ∀ b : ℝ, 0 < b → b < 1 → 1 - ε < b → ∀ C : ℝ, DecayBound exf b C → M < C := by
  let x : ℝ := 2 * (max M 0 + 1)
  have hx : 0 < x := by dsimp [x]; positivity
  refine ⟨(2*x)⁻¹, by positivity, fun b _ _ hnear C hC => ?_⟩
  have hε : (1 - b) * x < 1 / 2 := by
    have hlt : 1 - b < (2*x)⁻¹ := by linarith
    have hm := (lt_div_iff₀ (show 0 < 2*x by positivity)).mp (by simpa [one_div] using hlt : 1 - b < 1 / (2*x))
    nlinarith
  have h := hC.2 x
  rw [exf_norm, max_eq_left hx.le, abs_of_nonneg hx.le] at h
  have h' : x * Real.exp (-((1-b)*x)) ≤ C := by
    apply (le_of_mul_le_mul_right ?_ (Real.exp_pos (-b*x)))
    rwa [mul_assoc, ← Real.exp_add, show -((1-b)*x) + -b*x = -x by ring]
  have hlow := Real.one_sub_le_exp_neg ((1-b)*x)
  have hm : M < x / 2 := by dsimp [x]; linarith [le_max_left M 0]
  have hh : (1/2 : ℝ) < Real.exp (-((1-b)*x)) := by linarith
  linarith [mul_lt_mul_of_pos_left hh hx]

lemma moment_bound {a : ℂ} (ha : a.re = -1) {x : ℝ} (hx : 0 ≤ x) :
    ‖(x : ℂ) * Complex.exp (a * x)‖ ≤ 2 * Real.exp (-(1/2) * x) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, ha]
  simpa only [show (1/2 : ℝ)⁻¹ = 2 by norm_num, show (1/2 : ℝ) + -1 = -(1/2) by norm_num] using
    weight_le x (r := -1) (s := 1/2) (by norm_num)

lemma moment_int {a : ℂ} (ha : a.re = -1) :
    IntegrableOn (fun x : ℝ => (x : ℂ) * Complex.exp (a * x)) (Ioi 0) := by
  have hd := (integrableOn_exp_mul_Ioi (a := -(1/2)) (by norm_num) 0).const_mul 2
  refine hd.mono' ((by fun_prop : Continuous (fun x : ℝ => (x : ℂ) * Complex.exp (a * x))).aestronglyMeasurable) ?_
  exact (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx => moment_bound ha hx.le)

lemma moment_eq {a : ℂ} (ha : a.re = -1) :
    (∫ x : ℝ in Ioi 0, (x : ℂ) * Complex.exp (a * x)) = (a^2)⁻¹ := by
  have ha₀ : a ≠ 0 := by intro hh; simp [hh] at ha
  have ht (r : ℝ) (hr : r < 0) : Tendsto (fun x : ℝ => Real.exp (r*x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hr)
  have hExp : Tendsto (fun x : ℝ => Complex.exp (a * x)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (ht (-1) (by norm_num))
    exact Eventually.of_forall fun x => by simp [Complex.norm_exp, Complex.mul_re, ha]
  have hMom : Tendsto (fun x : ℝ => (x : ℂ) * Complex.exp (a * x)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (show Tendsto (fun x : ℝ => 2 * Real.exp (-(1/2)*x)) atTop (𝓝 0) from by
      simpa using (ht (-(1/2)) (by norm_num)).const_mul 2)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx using moment_bound ha hx
  let P := fun x : ℝ => (a⁻¹ * (x : ℂ) - (a^2)⁻¹) * Complex.exp (a * x)
  have hP : Tendsto P atTop (𝓝 0) := by
    have ht' := (hMom.const_mul a⁻¹).sub (hExp.const_mul (a^2)⁻¹)
    simpa [P, sub_mul, mul_assoc] using ht'
  have hD (x : ℝ) : HasDerivAt P ((x : ℂ) * Complex.exp (a * x)) x := by
    have hd : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    have h := (((hd.const_mul a⁻¹).sub_const (a^2)⁻¹).mul ((hd.const_mul a).cexp))
    change HasDerivAt (fun x : ℝ => (a⁻¹ * (x : ℂ) - (a^2)⁻¹) * Complex.exp (a * x)) _ x at h
    convert h using 1
    field_simp
    ring
  simpa [P] using (integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hD x) (moment_int ha) hP)

lemma exf_int : Integrable exf := by
  have h : IntegrableOn exf (Ioi 0) := by
    apply (moment_int (a := -1) (by simp)).congr_fun _ measurableSet_Ioi
    intro x hx
    simp [exf, max_eq_left (le_of_lt (mem_Ioi.mp hx)), Complex.ofReal_exp]
  have h' : IntegrableOn exf (Iic 0) := by
    have hz : IntegrableOn (fun _ : ℝ => (0 : ℂ)) (Iic 0) := integrable_zero _ _ _
    apply hz.congr_fun _ measurableSet_Iic
    intro x hx
    simp [exf, max_eq_right (mem_Iic.mp hx)]
  simpa [Ioi_union_Iic] using h.union h'

lemma ex_fourier (ξ : ℝ) : 𝓕 exf ξ = exF (Complex.ofReal (2 * Real.pi * ξ)) := by
  let a : ℂ := -(1 + Complex.I * Complex.ofReal (2 * Real.pi * ξ))
  have ha : a.re = -1 := by simp [a, Complex.mul_re]
  calc
    _ = ∫ x : ℝ in Ioi 0, (x : ℂ) * Complex.exp (a * x) := by
      rw [Real.fourier_real_eq, ← integral_indicator measurableSet_Ioi]
      apply integral_congr_ae
      apply ae_of_all
      intro x
      by_cases hx : 0 < x
      · rw [indicator_of_mem (mem_Ioi.mpr hx)]
        simp only [Circle.smul_def, Real.fourierChar_apply, exf, max_eq_left hx.le, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, smul_eq_mul]
        rw [mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
        congr 2
        dsimp [a]
        push_cast
        ring
      · simp [exf, max_eq_right (le_of_not_gt hx), hx]
    _ = _ := by rw [moment_eq ha]; simp only [a, exF, neg_sq]

lemma int_schwartz_mul {g : ℝ → ℂ} (hg : Integrable g) (φ : SchwartzMap ℝ ℂ) :
    Integrable (fun x : ℝ => g x * φ x) := by
  change Integrable (g * (φ : ℝ → ℂ))
  rw [mul_comm]
  exact hg.mul_of_top_right (φ.memLp_top volume)

noncomputable def exT {g : ℝ → ℂ} (hg : Integrable g) : TemperedDistribution ℝ ℂ :=
  Lp.toTemperedDistribution ((memLp_one_iff_integrable.mpr hg).toLp g)

lemma exT_rep {g : ℝ → ℂ} (hg : Integrable g) : Represents (exT hg) g := by
  intro φ
  refine ⟨int_schwartz_mul hg φ, ?_⟩
  rw [exT, Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr hg)] with x hx
  rw [hx, smul_eq_mul, mul_comm]

lemma exFT_rep {g : ℝ → ℂ} (hg : Integrable g) (hg' : Integrable (𝓕 g)) : Represents (𝓕 (exT hg)) (𝓕 g) := by
  intro φ
  refine ⟨int_schwartz_mul hg' φ, ?_⟩
  rw [TemperedDistribution.fourier_apply, ((exT_rep hg) (𝓕 φ)).2]
  simp_rw [SchwartzMap.fourier_coe]
  have hflip : (innerₗ ℝ).flip = innerₗ ℝ := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    change inner ℝ y x = inner ℝ x y
    exact real_inner_comm x y
  have hc : Continuous (fun p : ℝ × ℝ => inner ℝ p.1 p.2) := continuous_inner
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (e := Real.fourierChar) (L := (innerₗ ℝ : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ)) (μ := volume) (ν := volume)
    (f := g) (g := (φ : ℝ → ℂ)) Real.continuous_fourierChar hc hg φ.integrable
  simp only [hflip, smul_eq_mul] at h
  exact h.symm

lemma ex_fourier_int : Integrable (𝓕 exf) := by
  have he : 𝓕 exf = fun x : ℝ => horizontalSlice exF 0 (2 * Real.pi * x) := by
    funext x
    simpa [horizontalSlice] using ex_fourier x
  rw [he]
  apply integrable_inv_one_add_sq.mono' ((slice_meas 0).comp (by fun_prop)).aestronglyMeasurable
  refine ae_of_all _ fun x => ?_
  change ‖horizontalSlice exF 0 (2 * Real.pi * x)‖ ≤ (1 + x^2)⁻¹
  rw [slice_norm, sub_zero, one_pow]
  apply inv_anti₀ (by positivity)
  have hc : 0 ≤ (2 * Real.pi)^2 - 1 := by nlinarith [Real.pi_gt_three, sq_nonneg (Real.pi - 1)]
  nlinarith [mul_nonneg hc (sq_nonneg x)]

end OMA.S_mo_133632

open OMA.S_mo_133632 in
theorem OMA.solution : type_of% @OMA.S_mo_133632.main := by
  have hF : Represents (𝓕 (exT exf_int)) (fun ξ : ℝ => exF (Complex.ofReal (2 * Real.pi * ξ))) := by
    rw [← funext ex_fourier]
    exact exFT_rep exf_int ex_fourier_int
  refine ⟨1, exT exf_int, exF, exf, by norm_num, exF_analytic, hF, fun η => slice_int, slice_uniform,
    exT_rep exf_int, exf_cont, ?_, fun b _ hb => ⟨_, exf_decay b hb⟩, exf_diverge⟩
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨1, ?_⟩
  rintro _ ⟨x, rfl⟩
  simpa using (exf_decay 0 zero_lt_one).2 x
