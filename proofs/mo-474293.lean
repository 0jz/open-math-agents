import OMAStatements.S_mo_474293

namespace OMA.S_mo_474293
open MeasureTheory Set Filter Bornology
open scoped FourierTransform ContDiff ENNReal Topology
abbrev Vect (d : ℕ) := EuclideanSpace ℝ (Fin d)
variable {d : ℕ}
section
variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma sliceSmooth (f : P × E → ℂ) (hf : ContDiff ℝ ∞ f) (n : ℕ) : ContDiff ℝ ∞ (fun z : P × E => iteratedFDeriv ℝ n (fun y => f (z.1,y)) z.2) := by
  induction n with
  | zero => simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def, Prod.mk.eta] using ((continuousMultilinearCurryFin0 ℝ E ℂ).symm.contDiff.comp hf)
  | succ n ih =>
    have h₁ : ContDiff ℝ ∞ (Function.uncurry (fun (z : P × E) (y : E) => iteratedFDeriv ℝ n (fun v => f (z.1,v)) y)) := ih.comp (by fun_prop : ContDiff ℝ ∞ (fun z : (P × E) × E => (z.1.1,z.2)))
    have h₂ := h₁.fderiv (g := Prod.snd) (n := ∞) contDiff_snd (by simp)
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) ℂ).symm.toContinuousLinearEquiv.contDiff.comp h₂
lemma sliceBound (f : P × E → ℂ) (hf : ContDiff ℝ ∞ f) {K : Set P} {L : Set E} (hK : IsCompact K) (hL : IsCompact L) (h : ∀ p, ∀ y ∉ L, f (p,y) = 0) (k n : ℕ) : ∃ B ≥ (0 : ℝ), ∀ p ∈ K, ∀ y : E, ‖y‖ ^ k * ‖iteratedFDeriv ℝ n (fun x => f (p,x)) y‖ ≤ B := by
  let g := fun z : P × E => ‖z.2‖ ^ k * ‖iteratedFDeriv ℝ n (fun y => f (z.1,y)) z.2‖
  have cg : Continuous g := (continuous_snd.norm.pow k).mul (sliceSmooth f hf n).continuous.norm
  obtain ⟨B,hB⟩ := (hK.prod hL).bddAbove_image cg.continuousOn
  refine ⟨max 0 B, le_max_left _ _, fun p hp y => ?_⟩
  by_cases hy : y ∈ L
  · exact (hB (mem_image_of_mem g (mk_mem_prod hp hy))).trans (le_max_right _ _)
  · have e : (fun x => f (p,x)) =ᶠ[𝓝 y] (0 : E → ℂ) := Filter.mem_of_superset (hL.isClosed.isOpen_compl.mem_nhds hy) (fun x hx => h p x hx)
    simp [(e.iteratedFDeriv ℝ n).eq_of_nhds]
end
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
noncomputable def specNorm (F : SchwartzMap V ℂ) : ℝ := ∫ x, ‖(𝓕⁻ F) x‖
lemma slices (f : (ℝ × ℝ) × V → ℂ) (hf : ContDiff ℝ ∞ f) {K : Set (ℝ × ℝ)} {L : Set V} (hK : IsCompact K) (hL : IsCompact L) (h : ∀ p, ∀ y ∉ L, f (p,y) = 0) : ∃ B : ℝ, ∀ p ∈ K, ∃ F : SchwartzMap V ℂ, (∀ y, F y = f (p,y)) ∧ specNorm F ≤ B := by
  have hs (p : ℝ × ℝ) : HasCompactSupport (fun y => f (p,y)) := HasCompactSupport.intro hL (h p)
  let F (p : ℝ × ℝ) : SchwartzMap V ℂ := (hs p).toSchwartzMap (hf.comp (contDiff_const.prodMk contDiff_id))
  have hF : IsVonNBounded ℝ (F '' K) := by
    apply ((schwartz_withSeminorms ℝ V ℂ).image_isVonNBounded_iff_seminorm_bounded F).2
    intro ⟨k,n⟩
    obtain ⟨B,hB,hb⟩ := sliceBound f hf hK hL h k n
    exact ⟨B+1, by linarith, fun p hp => lt_of_le_of_lt ((F p).seminorm_le_bound ℝ k n hB (hb p hp)) (by linarith)⟩
  let A := (SchwartzMap.toLpCLM ℝ ℂ 1 (volume : Measure V)).comp (FourierTransform.fourierInvCLM ℝ (SchwartzMap V ℂ))
  obtain ⟨B,hB⟩ := isBounded_iff_forall_norm_le.mp ((NormedSpace.isVonNBounded_iff ℝ).mp (hF.image A))
  refine ⟨B, fun p hp => ⟨F p, fun _ => rfl, ?_⟩⟩
  have hx := hB _ (mem_image_of_mem A (mem_image_of_mem F hp))
  change ‖(𝓕⁻ (F p)).toLp 1 volume‖ ≤ B at hx
  rw [L1.norm_eq_integral_norm] at hx
  unfold specNorm
  convert hx using 1
  apply integral_congr_ae
  filter_upwards [(𝓕⁻ (F p)).coeFn_toLp 1 volume] with x hx
  rw [hx]
noncomputable def rad (y : V) := Real.sqrt (‖y‖^2 + cutoff (8 * ‖y‖^2))
lemma cutoff_one {s : ℝ} (h : s ≤ 1) : cutoff s = 1 := by simp [cutoff, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h)]
lemma cutoff_zero {s : ℝ} (h : 2 ≤ s) : cutoff s = 0 := by simp [cutoff, Real.smoothTransition.one_of_one_le (show 1 ≤ s-1 by linarith)]
lemma cutoff_smooth : ContDiff ℝ ∞ cutoff := contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
lemma rad_arg_pos (y : V) : 0 < ‖y‖^2 + cutoff (8*‖y‖^2) := by
  by_cases hy : y = 0
  · simp [hy, cutoff_one]
  · have := Real.smoothTransition.le_one (8*‖y‖^2-1)
    dsimp [cutoff]
    nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hy)]
lemma rad_pos (y : V) : 0 < rad y := Real.sqrt_pos.mpr (rad_arg_pos y)
lemma rad_smooth : ContDiff ℝ ∞ (rad : V → ℝ) := by
  unfold rad
  apply ContDiff.sqrt _ (fun y => (rad_arg_pos y).ne')
  exact (contDiff_norm_sq ℝ).add (cutoff_smooth.comp (contDiff_const.mul (contDiff_norm_sq ℝ)))
lemma rad_eq {y : V} (h : 1/2 ≤ ‖y‖) : rad y = ‖y‖ := by
  rw [rad, cutoff_zero (by nlinarith [sq_nonneg (‖y‖-1/2)] : 2 ≤ 8*‖y‖^2), add_zero, Real.sqrt_sq (norm_nonneg _)]
noncomputable def num (z : (ℝ × ℝ) × V) : ℝ := (1-z.1.1)^2 * (rad z.2)^2 - z.1.1 * (1-z.1.1) * (z.1.2 * rad z.2 + 1)
noncomputable def prof (z : (ℝ × ℝ) × V) : ℝ := if z.1.1 = 0 then 0 else Real.exp (-num z / z.1.1^2)
lemma num_smooth : ContDiff ℝ ∞ (num (V := V)) := by
  have hr := (rad_smooth (V := V)).comp (contDiff_snd (E := ℝ × ℝ))
  unfold num
  fun_prop
lemma prof_smooth : ContDiff ℝ ∞ (prof (V := V)) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z.1.1 = 0
  · have hn : 0 < num z := by simpa [num,hz] using sq_pos_of_pos (rad_pos z.2)
    have ht : ContDiffAt ℝ ∞ (fun w : (ℝ × ℝ) × V => expNegInvGlue (w.1.1^2 / num w)) z := expNegInvGlue.contDiff.contDiffAt.comp _ (((contDiff_fst.comp contDiff_fst).pow 2).contDiffAt.div num_smooth.contDiffAt hn.ne')
    apply ht.congr_of_eventuallyEq
    filter_upwards [num_smooth.continuous.continuousAt (x := z) (Ioi_mem_nhds hn)] with w hw
    change 0 < num w at hw
    by_cases h : w.1.1 = 0
    · simp [prof,h]
    · have hpos : 0 < w.1.1^2 / num w := div_pos (sq_pos_of_ne_zero h) hw
      simp [prof,h,expNegInvGlue,hpos.not_ge,neg_div]
  · apply ContDiffAt.congr_of_eventuallyEq (f := fun w : (ℝ × ℝ) × V => Real.exp (-num w / w.1.1^2))
    · exact (num_smooth.contDiffAt.neg.div (((contDiff_fst.comp contDiff_fst).pow 2).contDiffAt) (pow_ne_zero _ hz)).exp
    · filter_upwards [((continuous_fst.comp continuous_fst).continuousAt (x := z)).eventually_ne hz] with w hw
      change w.1.1 ≠ 0 at hw
      simp [prof,hw]
lemma prof_val (t b : ℝ) (ht : 0 ≤ t) (y : V) : prof (((1+t)⁻¹,b),y) = Real.exp (-(t * rad y)^2 + b*t*rad y + t) := by
  have ht' : 0 < 1+t := by linarith
  simp only [prof, inv_eq_zero, ht'.ne', if_false, num]
  congr 1
  field_simp
  ring
noncomputable def cut (t : ℝ) (y : V) := cutoff (‖y‖^2/t^2)
noncomputable def band (y : V) := cut 2 y - cut 1 y
noncomputable def symb (b : ℝ) (y : V) : ℂ := ↑(Real.exp (-‖y‖^2 + b*‖y‖))
lemma symb_int (b : ℝ) : Integrable (symb (V := V) b) := by
  have hg := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (b := (1 / 2 : ℂ)) (by norm_num) 0 (0 : V)
  refine (hg.norm.const_mul (Real.exp (b^2/2))).mono' (by unfold symb; fun_prop) ?_
  filter_upwards with x
  simp [symb, Complex.norm_exp, ← Complex.ofReal_pow, ← Real.exp_add]
  nlinarith [sq_nonneg (‖x‖ - b)]
lemma cut_smooth (t : ℝ) : ContDiff ℝ ∞ (cut t : V → ℝ) := cutoff_smooth.comp ((contDiff_norm_sq ℝ).div_const _)
lemma cut_one {t : ℝ} {y : V} (ht : 0 < t) (hy : ‖y‖ ≤ t) : cut t y = 1 := cutoff_one ((div_le_one (sq_pos_of_pos ht)).2 (pow_le_pow_left₀ (norm_nonneg _) hy 2))
lemma cut_zero {t : ℝ} {y : V} (ht : 0 < t) (hy : 2*t ≤ ‖y‖) : cut t y = 0 := by
  apply cutoff_zero
  apply (le_div_iff₀ (sq_pos_of_pos ht)).2
  nlinarith [sq_nonneg (‖y‖-2*t), mul_nonneg ht.le (sub_nonneg.mpr hy)]
lemma cut_suppt {t : ℝ} (ht : 0<t) : HasCompactSupport (cut (V := V) t) := HasCompactSupport.intro (isCompact_closedBall (0:V) (2*t)) fun y hy => cut_zero ht (by simp at hy; exact hy.le)
lemma band_small {y : V} (hy : ‖y‖ ≤ 1) : band y = 0 := by simp [band,cut_one (by norm_num : 0<(2:ℝ)) (by linarith : ‖y‖ ≤ 2),cut_one zero_lt_one hy]
lemma band_big {y : V} (hy : 4 ≤ ‖y‖) : band y = 0 := by simp [band,cut_zero (by norm_num : 0<(2:ℝ)) (by linarith : 2*2 ≤ ‖y‖),cut_zero zero_lt_one (by linarith : 2*1 ≤ ‖y‖)]
lemma cut_inv (t s : ℝ) (y : V) : cut t (s⁻¹ • y) = cut (t*s) y := by simp [cut,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,div_eq_mul_inv,mul_comm,mul_left_comm]
lemma cut_range (t : ℝ) (y : V) : cut t y ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),sub_le_self _ (Real.smoothTransition.nonneg _)⟩
lemma spec_add (F G : SchwartzMap V ℂ) : specNorm (F+G) ≤ specNorm F + specNorm G := by
  simp only [specNorm, FourierTransform.fourierInv_add, SchwartzMap.add_apply]
  rw [← integral_add (𝓕⁻ F).integrable.norm (𝓕⁻ G).integrable.norm]
  exact integral_mono_of_nonneg (ae_of_all _ (fun _ => norm_nonneg _)) ((𝓕⁻ F).integrable.norm.add (𝓕⁻ G).integrable.norm) (ae_of_all _ (fun x => norm_add_le _ _))
lemma scaledPiece (F : SchwartzMap V ℂ) {t a : ℝ} (ht : 0 < t) (ha : 0 ≤ a) : ∃ G : SchwartzMap V ℂ, (∀ y, G y = (a:ℂ) * F (t⁻¹ • y)) ∧ specNorm G = a * specNorm F := by
  let e := (LinearEquiv.smulOfNeZero ℝ V t⁻¹ (inv_ne_zero ht.ne')).toContinuousLinearEquiv
  let H := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e F
  have hH (y : V) : H y = F (t⁻¹ • y) := rfl
  refine ⟨(a:ℂ) • H, fun _ => rfl, ?_⟩
  have hs (x : V) : (𝓕⁻ H) x = t ^ Module.finrank ℝ V • (𝓕⁻ F) (t • x) := by
    rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe, Real.fourierInv_eq, Real.fourierInv_eq]
    rw [← Measure.integral_comp_inv_smul_of_nonneg volume _ ht.le]
    apply integral_congr_ae
    filter_upwards with y
    simp [hH, real_inner_smul_left, real_inner_smul_right, ht.ne']
  simp only [specNorm, FourierTransform.fourierInv_smul, SchwartzMap.smul_apply, norm_smul, hs, Complex.norm_real, Real.norm_of_nonneg ha, Real.norm_of_nonneg (pow_nonneg ht.le _)]
  simp_rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume (fun x => ‖(𝓕⁻ F) x‖) t (hR := ht.le), smul_eq_mul]
  field_simp
lemma fatouFourier (F : ℕ → SchwartzMap V ℂ) (f : V → ℂ) (g : V → ℝ) (hg : Integrable g) (M : ℝ) (hbd : ∀ n x, ‖F n x‖ ≤ g x) (hlim : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))) (hM : ∀ n, specNorm (F n) ≤ M) : (∫⁻ x, ENNReal.ofReal ‖(𝓕⁻ f) x‖) ≤ ENNReal.ofReal M := by
  let G (n : ℕ) (x : V) := ENNReal.ofReal ‖(𝓕⁻ (F n)) x‖
  have ht (x : V) : Tendsto (fun n => G n x) atTop (𝓝 (ENNReal.ofReal ‖(𝓕⁻ f) x‖)) := by
    apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    apply Filter.Tendsto.norm
    simp_rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
    apply tendsto_integral_of_dominated_convergence g
    · intro n
      apply Continuous.aestronglyMeasurable
      have hc := (F n).continuous
      fun_prop
    · exact hg
    · intro n
      filter_upwards with y
      rw [Circle.norm_smul]
      exact hbd n y
    · filter_upwards with y using (hlim y).const_smul _
  have hu (n : ℕ) : ∫⁻ x, G n x ≤ ENNReal.ofReal M := by
    change ∫⁻ x, ENNReal.ofReal ‖(𝓕⁻ (F n)) x‖ ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal (𝓕⁻ (F n)).integrable.norm (ae_of_all _ (fun _ => norm_nonneg _))]
    exact ENNReal.ofReal_le_ofReal (hM n)
  calc
    _ = ∫⁻ x, liminf (fun n => G n x) atTop := lintegral_congr (fun x => (ht x).liminf_eq.symm)
    _ ≤ liminf (fun n => ∫⁻ x, G n x) atTop := lintegral_liminf_le (fun n => ENNReal.measurable_ofReal.comp (𝓕⁻ (F n)).continuous.norm.measurable)
    _ ≤ _ := liminf_le_of_frequently_le (Eventually.of_forall hu).frequently
lemma slopeSmooth : ContDiff ℝ ∞ (dslope Complex.exp 0) := by
  have h : Differentiable ℂ (dslope Complex.exp 0) := differentiableOn_univ.mp ((Complex.differentiableOn_dslope univ_mem).2 Complex.differentiable_exp.differentiableOn)
  exact (h.contDiff : ContDiff ℂ ∞ _).restrict_scalars ℝ
lemma slopeEval (v t : ℝ) : (t:ℂ) * (v * dslope Complex.exp 0 (t*v)) = ↑(Real.exp (t*v)) - 1 := by simpa [mul_assoc] using sub_smul_dslope Complex.exp 0 ((t:ℂ)*v)
noncomputable def vv (u b : ℝ) (y : V) := b*rad y - u*(rad y)^2
lemma annulusProfile (T : ℝ) : ∃ C ≥ (0:ℝ), ∀ b ∈ Icc 0 T, ∀ u ∈ Icc (0:ℝ) 1, (∃ F : SchwartzMap V ℂ, (∀ y, F y = ↑(band y * prof ((u,b),y))) ∧ specNorm F ≤ C) ∧ (∃ F : SchwartzMap V ℂ, (∀ y, F y = (band y : ℂ) * (↑(vv u b y) * dslope Complex.exp 0 (u * vv u b y))) ∧ specNorm F ≤ C) := by
  let K := Icc (0:ℝ) 1 ×ˢ Icc 0 T
  let L := Metric.closedBall (0:V) 4
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hL : IsCompact L := isCompact_closedBall _ _
  have hb : ContDiff ℝ ∞ (band : V → ℝ) := (cut_smooth 2).sub (cut_smooth 1)
  have hz (y : V) (hy : y ∉ L) : band y = 0 := band_big (by simp [L] at hy; exact hy.le)
  obtain ⟨A,hA⟩ := slices (fun z => ↑(band z.2 * prof z)) (Complex.ofRealCLM.contDiff.comp ((hb.comp contDiff_snd).mul prof_smooth)) hK hL (fun p y hy => by simp [hz y hy])
  have hrv := (rad_smooth (V := V)).comp (contDiff_snd (E := ℝ×ℝ))
  have hV : ContDiff ℝ ∞ (fun z : (ℝ×ℝ)×V => vv z.1.1 z.1.2 z.2) := by dsimp [vv]; fun_prop
  have hvc := Complex.ofRealCLM.contDiff.comp hV
  have huc := Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp (contDiff_fst (F := V)) : ContDiff ℝ ∞ (fun z : (ℝ×ℝ)×V => z.1.1))
  obtain ⟨B,hB⟩ := slices (fun z => (band z.2 : ℂ) * (↑(vv z.1.1 z.1.2 z.2) * dslope Complex.exp 0 (z.1.1 * vv z.1.1 z.1.2 z.2))) ((Complex.ofRealCLM.contDiff.comp (hb.comp contDiff_snd)).mul (hvc.mul (slopeSmooth.comp (huc.mul hvc)))) hK hL (fun p y hy => by simp [hz y hy])
  refine ⟨max 0 (max A B), le_max_left _ _, fun b hb u hu => ?_⟩
  exact ⟨(hA _ (mk_mem_prod hu hb)).imp (fun _ h => ⟨h.1,h.2.trans ((le_max_left _ _).trans (le_max_right _ _))⟩), (hB _ (mk_mem_prod hu hb)).imp (fun _ h => ⟨h.1,h.2.trans ((le_max_right _ _).trans (le_max_right _ _))⟩)⟩
abbrev High (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (b C : ℝ) := ∀ t > (0:ℝ), ∃ H : SchwartzMap V ℂ, (∀ x, H x = ↑(cut (2*t) x - cut t x) * symb b x) ∧ specNorm H ≤ Real.exp (-t) * C
abbrev Low (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (b C : ℝ) := ∀ t ∈ Ioc (0:ℝ) 1, ∃ H : SchwartzMap V ℂ, (∀ x, H x = ↑(cut (2*t) x - cut t x) * (symb b x - 1)) ∧ specNorm H ≤ t * C
lemma annulusScaled (T : ℝ) : ∃ C ≥ (0:ℝ), ∀ b ∈ Icc 0 T, High V b C ∧ Low V b C := by
  obtain ⟨C,hC,hprof⟩ := annulusProfile (V := V) T
  refine ⟨C,hC,fun b hb => ?_⟩
  have hrad' (t : ℝ) (ht : 0<t) (x : V) (h : band (t⁻¹ • x) ≠ 0) : t * rad (t⁻¹ • x) = ‖x‖ := by
    have h' : ¬ ‖t⁻¹ • x‖ ≤ 1 := fun e => h (band_small e)
    rw [rad_eq (by linarith), norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
  have he (t : ℝ) (x : V) : band (t⁻¹ • x) = cut (2*t) x - cut t x := by simp [band,cut_inv]
  constructor
  · intro t ht
    obtain ⟨F,hF,hCF⟩ := (hprof b hb (1+t)⁻¹ ⟨by positivity,inv_le_one_of_one_le₀ (by linarith)⟩).1
    obtain ⟨G,hG,hS⟩ := scaledPiece F ht (Real.exp_pos (-t)).le
    refine ⟨G, fun x => ?_, hS ▸ mul_le_mul_of_nonneg_left hCF (by positivity)⟩
    rw [hG, hF, ← he]
    by_cases hz : band (t⁻¹ • x) = 0
    · simp [hz]
    · rw [prof_val _ _ ht.le, mul_assoc b, hrad' _ ht _ hz, symb]
      norm_cast
      rw [Real.exp_add, Real.exp_neg]
      field_simp
  · intro t ht
    obtain ⟨F,hF,hCF⟩ := (hprof b hb t ⟨ht.1.le,ht.2⟩).2
    obtain ⟨G,hG,hS⟩ := scaledPiece F ht.1 ht.1.le
    refine ⟨G, fun x => ?_, hS ▸ mul_le_mul_of_nonneg_left hCF ht.1.le⟩
    rw [hG, hF, ← he, mul_left_comm, slopeEval]
    by_cases hz : band (t⁻¹ • x) = 0
    · simp [hz]
    · have h := hrad' _ ht.1 _ hz
      have he' : t * vv t b (t⁻¹ • x) = -‖x‖^2 + b*‖x‖ := by rw [vv, ← h]; ring
      rw [he', symb]
noncomputable def approxVal (b p : ℝ) (x : V) : ℂ := ↑(cut p x) * symb b x - ↑(cut p⁻¹ x) * (symb b x - 1)
lemma approximant (b C : ℝ) (hC : 0 ≤ C) (base : SchwartzMap V ℂ) (hbase : ∀ x, base x = ↑(cut 1 x)) (hH : High V b C) (hL : Low V b C) (n : ℕ) : ∃ F : SchwartzMap V ℂ, (∀ x, F x = approxVal b (2^n) x) ∧ specNorm F ≤ specNorm base + 3*C*(1-((2:ℝ)^n)⁻¹) := by
  induction n with
  | zero => refine ⟨base, fun x => ?_, by simp⟩; rw [hbase]; simp [approxVal]; ring
  | succ n ih =>
    obtain ⟨G,hG,hg⟩ := ih
    let p := (2:ℝ)^n
    have hp : 1 ≤ p := one_le_pow₀ (by norm_num : 1 ≤ (2:ℝ))
    have hp' : 0 < p := by linarith
    obtain ⟨H,hHx,hh⟩ := hH p hp'
    obtain ⟨L,hLx,hl⟩ := hL (2*p)⁻¹ ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩
    have he : Real.exp (-p) ≤ p⁻¹ := by rw [Real.exp_neg]; exact inv_anti₀ hp' (by linarith [Real.add_one_le_exp p])
    have e : 2 * (2*p)⁻¹ = p⁻¹ := by field_simp
    refine ⟨G+H+L, fun x => ?_, ?_⟩
    · simp only [SchwartzMap.add_apply, hG, hHx, hLx, approxVal, pow_succ', e]
      push_cast
      dsimp [p]
      ring
    · change specNorm G ≤ specNorm base + 3*C*(1-p⁻¹) at hg
      rw [pow_succ']
      apply (spec_add _ _).trans
      have hb := spec_add G H
      have he' := mul_le_mul_of_nonneg_right he hC
      change _ ≤ specNorm base + 3*C*(1-(2*p)⁻¹)
      rw [mul_inv_rev] at hl ⊢
      linarith
lemma approx_lims (b : ℝ) (x : V) : Tendsto (fun n : ℕ => approxVal b (2^n) x) atTop (𝓝 (symb b x)) := by
  have hh := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2:ℝ))
  apply tendsto_const_nhds.congr'
  filter_upwards [hh.eventually_ge_atTop ‖x‖, hh.eventually_ge_atTop (2/‖x‖)] with n hn hn'
  rw [approxVal, cut_one (by positivity) hn]
  by_cases hx : x = 0
  · simp [hx,symb]
  · have h : 2*((2:ℝ)^n)⁻¹ ≤ ‖x‖ := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      simpa [mul_comm] using (div_le_iff₀ (norm_pos_iff.mpr hx)).mp hn'
    simp [cut_zero (by positivity) h]
lemma approx_dom (b : ℝ) (n : ℕ) (x : V) : ‖approxVal b (2^n) x‖ ≤ 2 * ‖symb b x‖ + cut 2 x := by
  let p := (2:ℝ)^n
  have hp : 1 ≤ p := one_le_pow₀ (by norm_num : 1 ≤ (2:ℝ))
  have hp' : 0 < p := by linarith
  have nonneg (t : ℝ) : 0 ≤ cut t x := (cut_range t x).1
  have one (t : ℝ) : cut t x ≤ 1 := (cut_range t x).2
  have h : cut p⁻¹ x ≤ cut 2 x := by
    by_cases hx : ‖x‖ ≤ 2
    · rw [cut_one (by norm_num) hx]; exact one _
    · rw [cut_zero (by positivity) (show 2*p⁻¹ ≤ ‖x‖ by linarith [inv_le_one_of_one_le₀ hp])]; exact nonneg _
  apply (norm_sub_le _ _).trans
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (nonneg _)]
  change cut p x * _ + cut p⁻¹ x * _ ≤ _
  have h2 := norm_sub_le (symb b x) (1:ℂ)
  rw [norm_one] at h2
  nlinarith [mul_nonneg (sub_nonneg.mpr (one p)) (norm_nonneg (symb b x)), mul_nonneg (sub_nonneg.mpr (one p⁻¹)) (norm_nonneg (symb b x)), mul_le_mul_of_nonneg_left h2 (nonneg p⁻¹)]
lemma kernel_local (d : ℕ) (U : ℝ) (_ : 0 ≤ U) : KernelBound d (Icc 0 U) := by
  let V := Vect d
  have hc : HasCompactSupport (fun x : V => (cut 1 x : ℂ)) := (cut_suppt zero_lt_one).comp_left (show ((0:ℝ):ℂ) = 0 by simp)
  let F₀ : SchwartzMap V ℂ := hc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp (cut_smooth 1))
  obtain ⟨C,hC,hA⟩ := annulusScaled (V := V) (Real.sqrt U)
  have hn : 0 ≤ specNorm F₀ := integral_nonneg fun _ => norm_nonneg _
  refine ⟨specNorm F₀ + 3*C, by positivity, fun r hr => ?_⟩
  let b := Real.sqrt r
  obtain ⟨hh,hl⟩ := hA b ⟨Real.sqrt_nonneg _,Real.sqrt_le_sqrt hr.2⟩
  choose F hF hN using approximant b C hC F₀ (fun _ => rfl) hh hl
  apply fatouFourier F (symb b) (fun x => 2 * ‖symb b x‖ + cut 2 x) (((symb_int b).norm.const_mul 2).add ((cut_smooth 2).continuous.integrable_of_hasCompactSupport (cut_suppt (by norm_num))))
  · intro n x; rw [hF]; exact approx_dom _ _ _
  · intro x; simpa only [hF] using approx_lims b x
  · intro n; exact (hN n).trans (by have := inv_nonneg.mpr (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) n); nlinarith [mul_nonneg hC this])

noncomputable def emb (q : Fin d → ℤ) : Vect d := WithLp.toLp 2 (fun i => (q i : ℝ))
noncomputable def shift (c : ℝ) (y : Vect d) : UnitAddTorus (Fin d) := fun i => ((-c * y i : ℝ) : UnitAddCircle)
lemma char_add (q : Fin d → ℤ) (x y : UnitAddTorus (Fin d)) : UnitAddTorus.mFourier q (x+y) = UnitAddTorus.mFourier q x * UnitAddTorus.mFourier q y := by simp [UnitAddTorus.mFourier, AddCircle.toCircle_add, Finset.prod_mul_distrib]
lemma char_shift (q : Fin d → ℤ) (c : ℝ) (y : Vect d) : UnitAddTorus.mFourier q (shift c y) = (Real.fourierChar (-inner ℝ y (c • emb q)) : ℂ) := by
  change (∏ i, fourier (q i) ((-c * y i : ℝ) : UnitAddCircle)) = _
  rw [real_inner_smul_right]
  simp only [fourier_coe_apply, Complex.ofReal_one, div_one, ← Complex.exp_sum, Real.fourierChar_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, emb]
  push_cast
  congr 1
  simp only [Finset.mul_sum]
  ring_nf
  simp only [Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul, neg_inj]
  apply Finset.sum_congr rfl
  intros
  ring
lemma transfer (s : Finset (Fin d → ℤ)) (a : FourierCoefficients d) (c D : ℝ) (F : SchwartzMap (Vect d) ℂ) (hD : ∀ x : UnitAddTorus (Fin d), ‖∑ q ∈ s, a q * UnitAddTorus.mFourier q x‖ ≤ D) (x : UnitAddTorus (Fin d)) : ‖∑ q ∈ s, F (c • emb q) * (a q * UnitAddTorus.mFourier q x)‖ ≤ specNorm F * D := by
  unfold specNorm
  let K := 𝓕⁻ F
  have hf (w : Vect d) : F w = ∫ y, Real.fourierChar (-inner ℝ y w) • K y := by
    change F w = 𝓕 (K : Vect d → ℂ) w
    rw [← SchwartzMap.fourier_coe]
    simp [K]
  have hi (w : Vect d) : Integrable (fun y => Real.fourierChar (-inner ℝ y w) • K y) := (Real.fourierIntegral_convergent_iff w).2 K.integrable
  simp_rw [hf, ← integral_mul_const]
  rw [← integral_finsetSum _ (fun q _ => (hi (c • emb q)).mul_const _)]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_of_nonneg
  · filter_upwards with y using norm_nonneg _
  · exact K.integrable.norm.mul_const _
  · filter_upwards with y
    have he : ∑ q ∈ s, (Real.fourierChar (-inner ℝ y (c • emb q)) • K y) * (a q * UnitAddTorus.mFourier q x) = K y * ∑ q ∈ s, a q * UnitAddTorus.mFourier q (x + shift c y) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q hq
      rw [char_add, char_shift, Circle.smul_def, smul_eq_mul]
      ring
    rw [he, norm_mul]
    exact mul_le_mul_of_nonneg_left (hD _) (norm_nonneg _)
noncomputable def scale : ℕ → ℝ
  | 0 => 1
  | k+1 => 2^k
lemma scale_pos (j : ℕ) : 0 < scale j := by cases j <;> simp [scale]
lemma scale_lb (j : ℕ) : (2 : ℝ) ^ ((j:ℝ)-1) ≤ scale j := by cases j <;> norm_num [scale,Real.rpow_neg_one]
lemma bw_range {j : ℕ} {s : ℝ} (h : blockWeight j s ≠ 0) : s ≤ 4*scale j ∧ (scale j ≤ s ∨ j = 0) := by
  cases j with
  | zero =>
    refine ⟨?_, Or.inr rfl⟩
    by_contra! hn
    exact h (cutoff_zero (by simp [scale] at hn; linarith))
  | succ k =>
    change cutoff (s / 2^(k+1)) - cutoff (s / 2^k) ≠ 0 at h
    have hp : 0 < (2:ℝ)^k := by positivity
    constructor
    · by_contra! hn
      change 4 * 2^k < s at hn
      rw [cutoff_zero ((le_div_iff₀ (by positivity)).2 (by rw [pow_succ]; linarith)), cutoff_zero ((le_div_iff₀ hp).2 (by linarith)), sub_self] at h
      contradiction
    · left
      by_contra! hn
      change s < 2^k at hn
      rw [cutoff_one ((div_le_one (by positivity)).2 (by rw [pow_succ]; linarith)), cutoff_one ((div_le_one hp).2 hn.le), sub_self] at h
      contradiction
lemma lat_one {q : Fin d → ℤ} (hq : q ≠ 0) : 1 ≤ latticeNorm q := by
  obtain ⟨i,hi⟩ : ∃ i, q i ≠ 0 := by contrapose! hq; ext i; exact hq i
  apply le_trans _ (PiLp.norm_apply_le (emb q) i)
  change 1 ≤ |(q i : ℝ)|
  rw [← Int.cast_abs, ← Int.cast_one (R := ℝ), Int.cast_le]
  have := abs_pos.mpr hi
  omega
lemma latFinite (R : ℝ) : {q : Fin d → ℤ | latticeNorm q ≤ R}.Finite := by
  obtain ⟨N,hN⟩ := exists_int_gt R
  refine (Set.finite_Icc (fun _ : Fin d => -N) (fun _ : Fin d => N)).subset (fun q hq => ?_)
  have h (i : Fin d) : |(q i : ℝ)| ≤ (N : ℝ) := (PiLp.norm_apply_le (emb q) i).trans (le_trans hq hN.le)
  constructor
  · intro i; exact_mod_cast (abs_le.mp (h i)).1
  · intro i; exact_mod_cast (abs_le.mp (h i)).2
noncomputable def inds (d j : ℕ) := (latFinite (d := d) (4*scale j)).toFinset
lemma block_sum (j : ℕ) (a : FourierCoefficients d) (x : UnitAddTorus (Fin d)) : dyadicBlock j a x = ∑ q ∈ inds d j, (blockWeight j (latticeNorm q) : ℂ) * a q * UnitAddTorus.mFourier q x := by
  apply tsum_eq_sum
  intro q hq
  have h : blockWeight j (latticeNorm q) = 0 := by
    contrapose! hq
    simpa [inds] using (bw_range hq).1
  simp [h]
lemma symbol_agree (j : ℕ) (r : ℝ) (hr : 0 < r) (q : Fin d → ℤ) (hq : blockWeight j (latticeNorm q) ≠ 0) :
    let b := Real.sqrt r
    let t := b * scale j
    let y := (scale j)⁻¹ • emb q
    ‖y‖ ≤ 4 ∧ -(t * rad y)^2 + b*t*rad y = -r * (latticeNorm q ^ 2 - latticeNorm q) := by
  dsimp only
  have hrange := bw_range hq
  have h := scale_pos j
  have hy : ‖(scale j)⁻¹ • emb q‖ = latticeNorm q / scale j := by rw [norm_smul, Real.norm_of_nonneg (by positivity), div_eq_inv_mul]; rfl
  refine ⟨hy ▸ (div_le_iff₀ h).2 hrange.1, ?_⟩
  by_cases h0 : q = 0 ∧ j = 0
  · obtain ⟨rfl,rfl⟩ := h0
    have hz : emb (0 : Fin d → ℤ) = 0 := by ext; simp [emb]
    change _ = -r * (‖emb (0 : Fin d → ℤ)‖^2 - ‖emb 0‖)
    simp [hz, scale, rad, cutoff, Real.smoothTransition.zero_of_nonpos]
    nlinarith
  · have hle : scale j ≤ latticeNorm q := hrange.2.elim id fun hj => by subst j; exact lat_one (fun hq => h0 ⟨hq,rfl⟩)
    rw [rad_eq (hy ▸ (le_trans (by norm_num : (1:ℝ)/2 ≤ 1) ((one_le_div h).2 hle))), hy]
    field_simp
    rw [Real.sq_sqrt hr.le]
    ring
lemma block_est (d : ℕ) (U : ℝ) : ∃ B > (0:ℝ), ∀ (j : ℕ) (r : ℝ), r ∈ Ioc 0 U → ∀ (D : ℝ), 0 ≤ D → ∀ a : FourierCoefficients d, (∀ x, ‖dyadicBlock j a x‖ ≤ D) → ∀ x, ‖dyadicBlock j (semigroup r a) x‖ ≤ (B * D) * Real.exp (-(Real.sqrt r * scale j)) := by
  let f := fun z : (ℝ × ℝ) × Vect d => ((cut 4 z.2 * prof z : ℝ) : ℂ)
  have hf : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp (((cut_smooth 4).comp contDiff_snd).mul prof_smooth)
  obtain ⟨B,hB⟩ := slices f hf (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0:ℝ) 1 ×ˢ Icc 0 (Real.sqrt U))) (isCompact_closedBall (0 : Vect d) 8) (by
    intro p y hy
    simp at hy
    simp [f, cut_zero (by norm_num : (0:ℝ)<4) (by linarith : 2*4 ≤ ‖y‖)])
  refine ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun j r hr D hD0 a hD x => ?_⟩
  let b := Real.sqrt r
  let t := b * scale j
  have ht : 0 ≤ t := mul_nonneg (Real.sqrt_nonneg _) (scale_pos _).le
  obtain ⟨F,hF,hK⟩ := hB ((1+t)⁻¹,b) (mk_mem_prod ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩ ⟨Real.sqrt_nonneg _,Real.sqrt_le_sqrt hr.2⟩)
  have heq (q : Fin d → ℤ) (hq : blockWeight j (latticeNorm q) ≠ 0) : F ((scale j)⁻¹ • emb q) = (Real.exp (-r * (latticeNorm q ^ 2 - latticeNorm q) + t) : ℂ) := by
    have hs := symbol_agree j r hr.1 q hq
    simp only [hF,f,cut_one (by norm_num : 0<(4:ℝ)) hs.1,one_mul,prof_val _ _ ht,hs.2,t,b]
  let v : FourierCoefficients d := fun q => (blockWeight j (latticeNorm q) : ℂ) * a q
  have hb := transfer (inds d j) v (scale j)⁻¹ D F (fun x => block_sum j a x ▸ hD x) x
  have he : (Real.exp t : ℂ) * dyadicBlock j (semigroup r a) x = ∑ q ∈ inds d j, F ((scale j)⁻¹ • emb q) * (v q * UnitAddTorus.mFourier q x) := by
    rw [block_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    by_cases hz : blockWeight j (latticeNorm q) = 0
    · simp [hz,v]
    · rw [heq _ hz, Real.exp_add, Complex.ofReal_mul]
      unfold semigroup v
      ring
  rw [← he, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at hb
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact hb.trans (mul_le_mul_of_nonneg_right (hK.trans (le_max_left _ _)) hD0)
lemma powerDecay (δ : ℝ) (hδ : 0 < δ) (t : ℝ) (ht : 0 < t) : t ^ δ * Real.exp (-t) ≤ δ ^ δ := by
  have h := Real.rpow_le_rpow (show 0 ≤ t/δ by positivity) (le_trans (by linarith : t/δ ≤ t/δ+1) (Real.add_one_le_exp _)) hδ.le
  rw [Real.div_rpow ht.le hδ.le, ← Real.exp_mul, div_mul_cancel₀ _ hδ.ne'] at h
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hδ δ)] at h
  linarith only [le_of_eq (mul_comm (δ^δ) (Real.exp t)),h]
lemma schauder_local (d : ℕ) (U : ℝ) (_ : 0<U) : SchauderEstimate d (Ioc 0 U) := by
  obtain ⟨B,hB,hb⟩ := block_est d U
  intro δ hδ
  refine ⟨B * δ ^ δ, by positivity, fun α a _ r hr => ?_⟩
  have hr' := hr.1
  let N := besovNorm α a
  change _ ≤ ENNReal.ofReal (B * δ^δ * r^(-(δ/2))) * N
  by_cases hN : N = ⊤
  · simp [hN, ENNReal.mul_top, show 0 < B * δ^δ * r ^ (-(δ/2)) by positivity]
  · let n := N.toReal
    have hn : 0 ≤ n := ENNReal.toReal_nonneg
    refine iSup_le fun j => iSup_le fun x => ?_
    let w := (2:ℝ) ^ (((j:ℝ)-1)*α)
    have hw : 0 < w := by dsimp [w]; positivity
    have ha (z : UnitAddTorus (Fin d)) : ‖dyadicBlock j a z‖ ≤ n / w := by
      have h : ENNReal.ofReal (w * ‖dyadicBlock j a z‖) ≤ N := le_iSup_of_le j (le_iSup_of_le z le_rfl)
      have hh := ENNReal.toReal_mono hN h
      rw [ENNReal.toReal_ofReal (by positivity)] at hh
      exact (le_div_iff₀ hw).mpr (by simpa [mul_comm,n] using hh)
    have ht := hb j r hr _ (div_nonneg hn hw.le) a ha x
    let t := Real.sqrt r * scale j
    have hscale := scale_pos j
    have htpos : 0 < t := mul_pos (Real.sqrt_pos.2 hr.1) hscale
    have het := powerDecay δ hδ t htpos
    have he : (scale j)^δ * Real.exp (-t) ≤ (δ^δ) * r^(-(δ/2)) := by
      change (Real.sqrt r * scale j)^δ * Real.exp (-t) ≤ _ at het
      rw [Real.mul_rpow (Real.sqrt_nonneg _) hscale.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hr'.le, show (1:ℝ)/2*δ = δ/2 by ring] at het
      rw [Real.rpow_neg hr'.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hr' _)]
      linarith only [het]
    have he' : (2:ℝ)^(((j:ℝ)-1)*δ) ≤ (scale j)^δ := by
      rw [Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
      exact Real.rpow_le_rpow (by positivity) (scale_lb j) hδ.le
    rw [← ENNReal.ofReal_toReal hN, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    change (2:ℝ)^(((j:ℝ)-1)*(α+δ)) * _ ≤ _
    rw [mul_add, Real.rpow_add (by norm_num : 0 < (2:ℝ))]
    change w * _ * _ ≤ _
    calc
      _ ≤ (w * scale j ^ δ) * ((B * (n/w)) * Real.exp (-t)) := by gcongr
      _ = (B*n) * (scale j ^ δ * Real.exp (-t)) := by field_simp
      _ ≤ (B*n) * (δ^δ * r ^ (-(δ/2))) := mul_le_mul_of_nonneg_left he (by positivity)
      _ = _ := by dsimp [n]; ring

def constMode (d : ℕ) : FourierCoefficients d := fun q => if q = 0 then 1 else 0
lemma latZero (d : ℕ) : latticeNorm (0 : Fin d → ℤ) = 0 := by simp [latticeNorm]; rfl
lemma blockZero (j : ℕ) : blockWeight j 0 = if j = 0 then 1 else 0 := by cases j <;> simp [blockWeight, cutoff, Real.smoothTransition.zero_of_nonpos]
lemma constBlock (d j : ℕ) (x : UnitAddTorus (Fin d)) : dyadicBlock j (constMode d) x = if j = 0 then 1 else 0 := by
  classical
  unfold dyadicBlock
  rw [tsum_eq_single (0 : Fin d → ℤ)]
  · cases j <;> simp [constMode, latZero, blockZero, UnitAddTorus.mFourier_zero]
  · intro q hq; simp [constMode, hq]
lemma constNorm (d : ℕ) (s : ℝ) : besovNorm s (constMode d) = ENNReal.ofReal (2 ^ (-s)) := by
  unfold besovNorm
  simp only [constBlock]
  apply le_antisymm
  · refine iSup_le fun j => iSup_le fun x => ?_
    cases j <;> simp
  · refine le_iSup_of_le 0 (le_iSup_of_le (0 : UnitAddTorus (Fin d)) ?_)
    simp
lemma schauder_unbounded (d : ℕ) : ¬ SchauderEstimate d (Ioi 0) := by
  intro h
  obtain ⟨C,hC,h⟩ := h 2 (by norm_num)
  have ha : IsPeriodicDistribution (constMode d) := by
    refine ⟨1, zero_le_one, 0, fun q => ?_⟩
    by_cases h : q = 0 <;> simp [constMode, h]
  have he (r : ℝ) : semigroup r (constMode d) = constMode d := by
    ext q
    by_cases h : q = 0 <;> simp [semigroup, constMode, h, latZero]
  have hb := h 0 (constMode d) ha (8*C) (show 0 < 8*C by positivity)
  rw [he, constNorm, constNorm] at hb
  norm_num [Real.rpow_neg, Real.rpow_neg_one] at hb
  have hc : 8*C ≠ 0 := by positivity
  field_simp [hc, hC.ne'] at hb
  rw [ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hb
  norm_num at hb
lemma kernel_unbounded (d : ℕ) (hd : 0 < d) : ¬ KernelBound d (Ici 0) := by
  rintro ⟨M, hM, h⟩
  let b := M + 2
  have hb : 0 ≤ b := by dsimp [b]; linarith
  have hk := h (b^2) (show 0 ≤ b^2 by positivity)
  simp only [kernelL1, Real.sqrt_sq hb] at hk
  let E := Vect d
  let m : E → ℂ := fun y => ↑(Real.exp (-‖y‖^2+b*‖y‖))
  change ∫⁻ x, ENNReal.ofReal ‖(𝓕⁻ m) x‖ ≤ ENNReal.ofReal M at hk
  have cm : Continuous m := by dsimp [m]; fun_prop
  have hm : Integrable m := symb_int b
  have cK : Continuous (𝓕⁻ m) := by
    change Continuous (VectorFourier.fourierIntegral _ _ _ _)
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner.neg hm
  have hK : Integrable (𝓕⁻ m) := by
    refine ⟨cK.aestronglyMeasurable, ?_⟩
    simpa [hasFiniteIntegral_iff_norm] using hk.trans_lt ENNReal.ofReal_lt_top
  have hm' : 𝓕⁻ m = 𝓕 m := by simp [Real.fourierInv_eq_fourier_comp_neg, m]
  have hr := cm.fourier_fourierInv_eq hm (hm' ▸ hK)
  let w : E := EuclideanSpace.basisFun (Fin d) ℝ (⟨0, hd⟩ : Fin d)
  have hw : ‖w‖ = 1 := (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 _
  have hp : ‖𝓕 (𝓕⁻ m) w‖ ≤ ∫ x, ‖(𝓕⁻ m) x‖ := by
    rw [Real.fourier_eq]
    apply (norm_integral_le_integral_norm _).trans_eq
    apply integral_congr_ae
    filter_upwards with x
    exact Circle.norm_smul _ _
  rw [hr, integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fun x => norm_nonneg _)) hK.norm.1] at hp
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hk
  rw [ENNReal.toReal_ofReal hM] at hh
  have he : ‖m w‖ ≤ M := hp.trans hh
  simp [m,hw,Complex.norm_exp] at he
  have := Real.add_one_le_exp (-1+b)
  dsimp [b] at he this
  linarith
end OMA.S_mo_474293
open OMA.S_mo_474293

theorem OMA.solution : type_of% @OMA.S_mo_474293.main := by
  intro d hd
  exact ⟨schauder_unbounded d, schauder_local d, kernel_unbounded d hd, kernel_local d⟩