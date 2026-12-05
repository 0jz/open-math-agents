import OMAStatements.S_mo_171714

open MeasureTheory FourierTransform Set Filter
open scoped FourierTransform Convolution

namespace OMA.S_mo_171714
variable {n : ℕ}
noncomputable abbrev L1 (n : ℕ) := Lp ℂ 1 (volume : Measure (Rn n))

lemma wt_temp (s : ℝ) : (sobolevWeight (n := n) s).HasTemperateGrowth := by
  change Function.HasTemperateGrowth (fun x : Rn n => Complex.ofReal ((1 + ‖x‖ ^ (2 : ℕ)) ^ (s / 2)))
  fun_prop

lemma wt_norm (s : ℝ) (x : Rn n) : ‖sobolevWeight s x‖ = (1 + ‖x‖ ^ (2 : ℕ)) ^ (s / 2) := by
  change ‖Complex.ofReal ((1 + ‖x‖ ^ (2 : ℕ)) ^ (s / 2))‖ = _
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

lemma wt_add (s t : ℝ) (x : Rn n) :
    sobolevWeight (s+t) x = sobolevWeight s x * sobolevWeight t x := by
  change Complex.ofReal ((1 + ‖x‖ ^ (2 : ℕ)) ^ ((s+t)/2)) = Complex.ofReal ((1 + ‖x‖ ^ (2 : ℕ)) ^ (s/2)) * Complex.ofReal ((1 + ‖x‖ ^ (2 : ℕ)) ^ (t/2))
  rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity)]
  congr 2
  ring

@[simp] lemma wt_zero (x : Rn n) : sobolevWeight 0 x = 1 := by simp [sobolevWeight]

lemma wt_cancel (s : ℝ) (x : Rn n) : sobolevWeight (-s) x * sobolevWeight s x = 1 := by
  rw [← wt_add, neg_add_cancel, wt_zero]

lemma spectrum_eq (s t : ℝ) (a b : L2 n) (x : Rn n) :
    convolutionSpectrum s t a b x = sobolevWeight (-(s + t)) x * (a x * b x) := by
  unfold convolutionSpectrum
  rw [neg_add, wt_add]
  ring

noncomputable def prodLp : L2 n →L[ℂ] L2 n →L[ℂ] L1 n :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL volume 2 2 1

lemma prodLp_ae (a b : L2 n) : (prodLp a b : Rn n → ℂ) =ᵐ[volume] fun x => a x * b x :=
  (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder a b

lemma lp_one_int (f : L1 n) : Integrable (f : Rn n → ℂ) :=
  memLp_one_iff_integrable.mp (Lp.memLp f)

noncomputable def synth (s : ℝ) : L1 n →L[ℂ] TD n :=
  fourierInvCLM ℂ (TD n) ∘L TemperedDistribution.smulLeftCLM ℂ (sobolevWeight (-s)) ∘L
    Lp.toTemperedDistributionCLM ℂ (volume : Measure (Rn n)) 1

noncomputable def conv (s t : ℝ) : ConvolutionMap n :=
  LinearMap.mk₂ ℂ (fun a b => synth (s + t) (prodLp a b))
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)

lemma repr_congr {u : TD n} {f g : Rn n → ℂ} (hf : RepresentsFunction u f)
    (h : f =ᵐ[volume] g) : RepresentsFunction u g := by
  intro φ
  have heq : (fun x => f x * φ x) =ᵐ[volume] fun x => g x * φ x := by
    filter_upwards [h] with x hx using congrArg (· * φ x) hx
  exact ⟨(hf φ).1.congr heq, (hf φ).2.trans (integral_congr_ae heq)⟩

lemma repr_unique {u v : TD n} {f : Rn n → ℂ} (hu : RepresentsFunction u f)
    (hv : RepresentsFunction v f) : u = v := by
  ext φ
  exact (hu φ).2.trans (hv φ).2.symm

lemma repr_mul {u : TD n} {f g : Rn n → ℂ} (hg : g.HasTemperateGrowth) (hu : RepresentsFunction u f) :
    RepresentsFunction (TemperedDistribution.smulLeftCLM ℂ g u) (fun x => g x * f x) := by
  intro φ
  let ψ := SchwartzMap.smulLeftCLM ℂ g φ
  have heq (x : Rn n) : f x * ψ x = g x * f x * φ x := by
    change f x * SchwartzMap.smulLeftCLM ℂ g φ x = _
    rw [SchwartzMap.smulLeftCLM_apply_apply hg]
    change f x * (g x * φ x) = _
    ring
  exact ⟨(hu ψ).1.congr (Eventually.of_forall heq), (hu ψ).2.trans (integral_congr_ae (Eventually.of_forall heq))⟩

lemma sch_bdd (k : SchwartzMap (Rn n) ℂ) : BddAbove (range fun x => ‖k x‖) := by
  obtain ⟨M, _, hM⟩ := k.decay 0 0
  refine ⟨M, ?_⟩
  rintro _ ⟨x, rfl⟩
  simpa using hM x

lemma repr_l1 (f : L1 n) : RepresentsFunction (f : TD n) f := by
  intro φ
  refine ⟨?_, by simp [mul_comm]⟩
  obtain ⟨M, hM⟩ := sch_bdd φ
  exact (ContinuousLinearMap.mul ℂ ℂ).integrable_of_bilin_of_bdd_right M (lp_one_int f)
    φ.continuous.aestronglyMeasurable (Eventually.of_forall fun x => hM ⟨x,rfl⟩)

lemma synth_repr (s : ℝ) (f : L1 n) :
    RepresentsFunction (𝓕 (synth s f)) (fun x => sobolevWeight (-s) x * f x) := by
  simpa only [synth, ContinuousLinearMap.comp_apply, fourierInvCLM_apply, fourier_fourierInv_eq,
    Lp.toTemperedDistributionCLM_apply] using repr_mul (wt_temp (-s)) (repr_l1 f)

lemma conv_fourier_repr (s t : ℝ) (a b : L2 n) :
    RepresentsFunction (𝓕 (conv s t a b)) (convolutionSpectrum s t a b) := by
  refine repr_congr (synth_repr (s + t) (prodLp a b)) ?_
  filter_upwards [prodLp_ae a b] with x hx
  rw [spectrum_eq, hx]

lemma conv_cont (s t : ℝ) : Continuous (fun p : L2 n × L2 n => conv s t p.1 p.2) :=
  (synth (n := n) (s+t)).continuous.comp (prodLp (n := n)).continuous₂

lemma repr_schwartz (φ : SchwartzMap (Rn n) ℂ) : RepresentsFunction (φ : TD n) φ := by
  intro ψ
  refine ⟨(SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) φ ψ).integrable, ?_⟩
  simp [mul_comm]

lemma conv_agrees (s t : ℝ) (a b : L2 n) (φ ψ : SchwartzMap (Rn n) ℂ)
    (ha : IsSchwartzRepresentative s a φ) (hb : IsSchwartzRepresentative t b ψ) :
    RepresentsFunction (conv s t a b) (MeasureTheory.convolution φ ψ (ContinuousLinearMap.mul ℂ ℂ) volume) := by
  let γ := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) φ ψ
  have heq : (𝓕 (conv s t a b) : TD n) = 𝓕 (γ : TD n) := by
    rw [TemperedDistribution.fourier_toTemperedDistributionCLM_eq]
    refine repr_unique (repr_congr (conv_fourier_repr s t a b) ?_) (repr_schwartz (𝓕 γ))
    filter_upwards [ha, hb] with x hx hy
    simp [convolutionSpectrum, hx, hy, ← mul_assoc, wt_cancel, γ, SchwartzMap.fourier_convolution]
  have h : conv s t a b = (γ : TD n) := by
    simpa only [fourierInv_fourier_eq] using congrArg (𝓕⁻ : TD n → TD n) heq
  rw [h]
  exact repr_congr (repr_schwartz γ) (Eventually.of_forall fun x => SchwartzMap.convolution_apply _ _ _ _)

set_option maxHeartbeats 2000000 in
lemma dense_repr (s : ℝ) : Dense {a : L2 n | ∃ φ, IsSchwartzRepresentative s a φ} := by
  have h : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure (Rn n))) :=
    SchwartzMap.denseRange_toLpCLM (by simp)
  refine Dense.mono ?_ h
  rintro _ ⟨φ, rfl⟩
  refine ⟨𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (sobolevWeight (-s)) φ), ?_⟩
  change (∀ᵐ x ∂volume, (φ.toLp 2 : Rn n → ℂ) x = sobolevWeight s x *
    (𝓕 (𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (sobolevWeight (-s)) φ)) : SchwartzMap (Rn n) ℂ) x)
  rw [fourier_fourierInv_eq]
  filter_upwards [φ.coeFn_toLp 2 volume] with x hx
  rw [hx, SchwartzMap.smulLeftCLM_apply_apply (wt_temp _)]
  change φ x = sobolevWeight s x * (sobolevWeight (-s) x * φ x)
  rw [← mul_assoc, ← wt_add, add_neg_cancel, wt_zero, one_mul]

lemma conv_unique (s t : ℝ) (D : ConvolutionMap n) (hD : IsConvolution s t D) : D = conv s t := by
  ext a b : 2
  have heq := (dense_repr (n := n) s).prod (dense_repr (n := n) t)
  have h : Set.EqOn (fun p : L2 n × L2 n => D p.1 p.2) (fun p => conv s t p.1 p.2)
      ({a | ∃ φ, IsSchwartzRepresentative s a φ} ×ˢ {b | ∃ ψ, IsSchwartzRepresentative t b ψ}) := by
    rintro ⟨a, b⟩ ⟨⟨φ, ha⟩, ⟨ψ, hb⟩⟩
    exact repr_unique (hD.2 φ ψ a b ha hb) (conv_agrees s t a b φ ψ ha hb)
  exact h.closure hD.1 (conv_cont s t) (heq (a,b))

lemma inv_dual (f g : Rn n → ℂ) (hf : Integrable f) (hg : Integrable g) :
    (∫ x, 𝓕⁻ f x * g x) = ∫ x, f x * 𝓕⁻ g x := by
  have h : Continuous (fun p : Rn n × Rn n => ((-innerₗ (Rn n)) p.1) p.2) := by
    change Continuous (fun p : Rn n × Rn n => -inner ℝ p.1 p.2)
    fun_prop
  have hflip : (-innerₗ (Rn n)).flip = -innerₗ (Rn n) := by
    ext x y
    change -inner ℝ y x = -inner ℝ x y
    rw [real_inner_comm]
  have h' := VectorFourier.integral_bilin_fourierIntegral_eq_flip (ContinuousLinearMap.mul ℂ ℂ)
    (L := -innerₗ (Rn n)) Real.continuous_fourierChar h hf hg
  rw [hflip] at h'
  exact h'

lemma four_cont (f : Rn n → ℂ) (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf

lemma repr_inv {f : Rn n → ℂ} {u : TD n} (hf : Integrable f)
    (hu : RepresentsFunction (𝓕 u) f) : RepresentsFunction u (𝓕⁻ f) := by
  intro φ
  have hc : Continuous (𝓕⁻ f) := by
    rw [show (𝓕⁻ f : Rn n → ℂ) = fun x => 𝓕 f (-x) from funext (Real.fourierInv_eq_fourier_neg f)]
    exact (four_cont f hf).comp continuous_neg
  refine ⟨?_, ?_⟩
  · refine (ContinuousLinearMap.mul ℂ ℂ).integrable_of_bilin_of_bdd_left (∫ x, ‖f x‖) hc.aestronglyMeasurable ?_ φ.integrable
    filter_upwards with x
    change ‖𝓕⁻ f x‖ ≤ _
    rw [Real.fourierInv_eq_fourier_neg]
    exact VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume (innerₗ (Rn n)) f (-x)
  · rw [inv_dual f φ hf φ.integrable, ← SchwartzMap.fourierInv_coe]
    simpa only [TemperedDistribution.fourier_apply, fourier_fourierInv_eq] using (hu (𝓕⁻ φ)).2

lemma weighted_int {s : ℝ} (hs : 0 ≤ s) {f : Rn n → ℂ} (hf : Integrable f) :
    Integrable (fun x => sobolevWeight (-s) x * f x) := by
  apply (ContinuousLinearMap.mul ℂ ℂ).integrable_of_bilin_of_bdd_left 1
    (wt_temp _).1.continuous.aestronglyMeasurable _ hf
  exact Eventually.of_forall fun x => by
    rw [wt_norm]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by simp) (by linarith)

set_option maxHeartbeats 2000000 in
lemma point_good (s t : ℝ) (h : 0 ≤ s + t) (a b : L2 n) :
    Integrable (convolutionSpectrum s t a b) ∧
    Continuous (pointwiseConvolution s t a b) ∧
    RepresentsFunction (conv s t a b) (pointwiseConvolution s t a b) := by
  have hi : Integrable (convolutionSpectrum s t a b) := by
    refine (weighted_int h (lp_one_int (prodLp a b))).congr ?_
    filter_upwards [prodLp_ae a b] with x hx
    rw [spectrum_eq, hx]
  refine ⟨hi, (four_cont _ hi).comp continuous_neg, ?_⟩
  rw [show pointwiseConvolution s t a b = 𝓕⁻ (convolutionSpectrum s t a b) from
    (funext (Real.fourierInv_eq_fourier_neg _)).symm]
  exact repr_inv hi (conv_fourier_repr s t a b)

lemma repr_ae_eq {u : TD n} {f g : Rn n → ℂ} (hf : RepresentsFunction u f)
    (hg : RepresentsFunction u g) (hfl : LocallyIntegrable f volume) (hgl : LocallyIntegrable g volume) :
    f =ᵐ[volume] g := by
  apply ae_eq_of_integral_contDiff_smul_eq hfl hgl
  intro ψ hs hc
  have hc' : HasCompactSupport (fun x => Complex.ofReal (ψ x)) := hc.comp_left Complex.ofReal_zero
  have hs' : ContDiff ℝ (⊤ : ℕ∞) (fun x => Complex.ofReal (ψ x)) := Complex.ofRealCLM.contDiff.comp hs
  let p := hc'.toSchwartzMap hs'
  calc
    _ = ∫ x, f x * p x := by congr 1; ext x; simp [p, Complex.real_smul, mul_comm]
    _ = u p := (hf p).2.symm
    _ = ∫ x, g x * p x := (hg p).2
    _ = _ := by congr 1; ext x; simp [p, Complex.real_smul, mul_comm]

lemma repr_l2 (a : L2 n) : RepresentsFunction (a : TD n) a := by
  intro φ
  refine ⟨?_, by simp [mul_comm]⟩
  exact memLp_one_iff_integrable.mp ((ContinuousLinearMap.mul ℂ ℂ).memLp_of_bilin 1
    (Lp.memLp a) (φ.memLp 2 volume))

lemma glob_iff (t : ℝ) (u : TD n) : MemGlobalSobolev t u ↔
    ∃ a : L2 n, TemperedDistribution.smulLeftCLM ℂ (sobolevWeight t) (𝓕 u) = (a : TD n) :=
  TemperedDistribution.memSobolev_iff_exists_smulLeftCLM_fourier

lemma conn_global (t : ℝ) (u : TD n) (f : Rn n → ℂ) (h : RepresentsFunction (𝓕 u) f)
    (hl : LocallyIntegrable (fun x => sobolevWeight t x * f x) volume) :
    MemGlobalSobolev t u ↔ MemLp (fun x => sobolevWeight t x * f x) 2 volume := by
  rw [glob_iff]
  have hr := repr_mul (wt_temp t) h
  constructor
  · rintro ⟨a, ha⟩
    rw [ha] at hr
    have hEq := repr_ae_eq hr (repr_l2 a) hl ((Lp.memLp a).locallyIntegrable (by simp))
    exact (Lp.memLp a).ae_eq hEq.symm
  · intro hm
    exact ⟨hm.toLp _, repr_unique hr (repr_congr (repr_l2 _) hm.coeFn_toLp)⟩

lemma factor_l1 (f : Rn n → ℂ) (hf : Integrable f) :
    ∃ a b : L2 n, (fun x => a x * b x) =ᵐ[volume] f := by
  let a : Rn n → ℂ := fun x => Real.sqrt ‖f x‖
  let b : Rn n → ℂ := fun x => f x / a x
  have ham : AEStronglyMeasurable a volume :=
    (Complex.continuous_ofReal.comp Real.continuous_sqrt).comp_aestronglyMeasurable hf.aestronglyMeasurable.norm
  have hA (x : Rn n) : ‖a x‖ ^ 2 = ‖f x‖ := by
    simp [a, Complex.norm_real, abs_of_nonneg, Real.sq_sqrt, Real.sqrt_nonneg]
  have hB (x : Rn n) : ‖b x‖ ^ 2 = ‖f x‖ := by
    by_cases he : f x = 0
    · simp [b, he]
    change ‖f x / a x‖ ^ 2 = _
    rw [norm_div, div_pow, hA, pow_two, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr he)]
  have ha : MemLp a 2 volume := (memLp_two_iff_integrable_sq_norm ham).mpr (hf.norm.congr (Eventually.of_forall fun x => (hA x).symm))
  have hbm : AEStronglyMeasurable b volume := (hf.aestronglyMeasurable.aemeasurable.div ham.aemeasurable).aestronglyMeasurable
  have hb : MemLp b 2 volume := (memLp_two_iff_integrable_sq_norm hbm).mpr (hf.norm.congr (Eventually.of_forall fun x => (hB x).symm))
  use ha.toLp _, hb.toLp _
  filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with x hx hy
  rw [hx, hy]
  by_cases he : f x = 0
  · simp [b, he]
  have hn : a x ≠ 0 := fun h => he (norm_eq_zero.mp (by rw [← hA x, h]; simp))
  simpa [b, mul_comm] using div_mul_cancel₀ (f x) hn

lemma radial (hn : 0 < n) (q : ℝ) :
    IntegrableOn (fun x : Rn n => ‖x‖ ^ q) (Metric.ball 0 1) volume ↔ -(n : ℝ) < q := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let _ : Nontrivial (Rn n) := inferInstance
  rw [integrableOn_fun_norm_addHaar (f := fun y : ℝ => y ^ q) (volume : Measure (Rn n))]
  have hd : Module.finrank ℝ (Rn n) = n := by simp [Rn]
  rw [hd]
  have hh : (fun y : ℝ => y ^ (n-1 : ℕ) • y ^ q) =ᵐ[volume.restrict (Ioo (0:ℝ) 1)]
      fun y => y ^ ((n-1 : ℕ) + q : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    rw [smul_eq_mul, ← Real.rpow_natCast, Real.rpow_add hy.1]
  change Integrable _ (volume.restrict _) ↔ _
  rw [integrable_congr hh]
  change IntegrableOn (fun y : ℝ => y ^ ((n-1 : ℕ) + q : ℝ)) (Ioo 0 1) volume ↔ _
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one, Nat.cast_sub (show 1 ≤ n from hn), Nat.cast_one]
  constructor <;> intro h <;> linarith

noncomputable def singular (n : ℕ) : Rn n → ℂ :=
  (Metric.ball (0 : Rn n) 1).indicator (fun x => Complex.ofReal (‖x‖ ^ (-(n:ℝ)/2)))

lemma singular_int (hn : 0 < n) : Integrable (singular n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hi := (radial hn (-(n:ℝ)/2)).mpr (by linarith)
  apply (integrable_indicator_iff (measurableSet_ball : MeasurableSet (Metric.ball (0 : Rn n) 1))).2
  exact Complex.ofRealCLM.integrable_comp hi

lemma singular_not_L2 (hn : 0 < n) (t : ℝ) :
    ¬ MemLp (fun x : Rn n => sobolevWeight t x * singular n x) 2 volume := by
  intro hh
  have hi := (memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).mp hh
  have hn' := (radial hn (-(n:ℝ))).not.mpr (lt_irrefl _)
  apply hn'
  let C : ℝ := (2:ℝ) ^ (min t 0)
  have hC : 0 < C := by dsimp [C]; positivity
  have hh' : IntegrableOn (fun x : Rn n => C * ‖x‖ ^ (-(n:ℝ))) (Metric.ball 0 1) volume := by
    refine hi.integrableOn.mono' ?_ ?_
    · exact ((by fun_prop : Measurable (fun x : Rn n => C * ‖x‖ ^ (-(n:ℝ)))).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem (μ := (volume : Measure (Rn n))) measurableSet_ball] with x hx
    have hp : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have hb : (1:ℝ) ≤ 1 + ‖x‖ ^ (2 : ℕ) := by simp
    have hB : 1 + ‖x‖ ^ (2 : ℕ) ≤ 2 := by nlinarith [norm_nonneg x]
    have hw : C ≤ ‖sobolevWeight t x‖ ^ 2 := by
      rw [wt_norm, ← Real.rpow_mul_natCast (by positivity), Nat.cast_two, div_mul_cancel₀ _ (by norm_num)]
      dsimp [C]
      exact (Real.rpow_le_rpow_of_nonpos (by positivity) hB (min_le_right ..)).trans
        (Real.rpow_le_rpow_of_exponent_le hb (min_le_left ..))
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_mul, mul_pow, singular, indicator_of_mem hx,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have he : ((‖x‖ : ℝ) ^ (-(n:ℝ)/2)) ^ (2:ℕ) = ‖x‖ ^ (-(n:ℝ)) := by
      rw [← Real.rpow_mul_natCast (norm_nonneg _), Nat.cast_two, div_mul_cancel₀ _ (by norm_num)]
    rw [he]
    gcongr
  exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hC.ne') _).mp hh'

lemma loc_mul_cont {f g : Rn n → ℂ} (hf : Integrable f) (hg : Continuous g) :
    LocallyIntegrable (fun x => g x * f x) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  exact (ContinuousLinearMap.mul ℂ ℂ).integrable_of_bilin_of_bdd_left M hg.aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with x hx using hM x hx) hf.integrableOn

lemma global_counter (hn : 0 < n) (s t : ℝ) : ∃ a b : L2 n, ∀ r, ¬ MemGlobalSobolev r (conv s t a b) := by
  obtain ⟨a, b, hab⟩ := factor_l1 (singular n) (singular_int hn)
  refine ⟨a,b,fun r hr => ?_⟩
  have h := repr_congr (conv_fourier_repr s t a b) (g := fun x => sobolevWeight (-(s+t)) x * singular n x) (by
    filter_upwards [hab] with x hx
    rw [spectrum_eq, hx])
  have he : (fun x => sobolevWeight r x * (sobolevWeight (-(s+t)) x * singular n x)) =
      fun x => sobolevWeight (r + -(s+t)) x * singular n x := by
    funext x
    rw [wt_add, mul_assoc]
  have hl : LocallyIntegrable (fun x => sobolevWeight r x * (sobolevWeight (-(s+t)) x * singular n x)) volume := by
    rw [he]
    exact loc_mul_cont (singular_int hn) (wt_temp _).1.continuous
  have hm := (conn_global r _ _ h hl).mp hr
  rw [he] at hm
  exact singular_not_L2 hn _ hm

lemma wt_bound {s : ℝ} (hs : 0 ≤ s) (x y : Rn n) :
    ‖sobolevWeight s x‖ * ‖sobolevWeight (-s) y‖ ≤ 2 ^ (s/2) * ‖sobolevWeight s (x-y)‖ := by
  simp only [wt_norm, neg_div, Real.rpow_neg (by positivity : 0 ≤ 1 + ‖y‖ ^ (2 : ℕ)), ← div_eq_mul_inv]
  apply (div_le_iff₀ (by positivity)).2
  rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
  apply Real.rpow_le_rpow (by positivity) _ (by linarith)
  have hh : ‖x‖ ≤ ‖x-y‖ + ‖y‖ := by simpa using norm_add_le (x-y) y
  have h2 : ‖x‖ ^ 2 ≤ (‖x-y‖ + ‖y‖) ^ 2 := by gcongr
  nlinarith [sq_nonneg (‖x-y‖ - ‖y‖), mul_nonneg (sq_nonneg ‖x-y‖) (sq_nonneg ‖y‖)]

lemma cs_sq {f g : Rn n → ℝ} (hf : Integrable (fun x => f x ^ 2)) (hg : Integrable (fun x => g x ^ 2))
    (hfg : Integrable (fun x => f x * g x)) :
    (∫ x, f x * g x) ^ 2 ≤ (∫ x, f x ^ 2) * ∫ x, g x ^ 2 := by
  let A := ∫ x, f x ^ 2
  let B := ∫ x, f x * g x
  let C := ∫ x, g x ^ 2
  have h (r : ℝ) : 0 ≤ A*r^2 - (2*r)*B + C := by
    have heq : (fun x => (r*f x-g x)^2) = fun x => r^2*f x^2 - (2*r)*(f x*g x) + g x^2 := by
      funext x; ring
    have hp : 0 ≤ ∫ x, (r*f x-g x)^2 := integral_nonneg fun x => sq_nonneg _
    have hi : Integrable (fun x => r^2*f x^2 - (2*r)*(f x*g x)) := (hf.const_mul _).sub (hfg.const_mul _)
    rw [heq, integral_add hi hg, integral_sub (hf.const_mul (r^2)) (hfg.const_mul (2*r)), integral_const_mul, integral_const_mul] at hp
    simpa [A, B, C, mul_comm (r^2)] using hp
  have hA : 0 ≤ A := integral_nonneg fun x => sq_nonneg _
  by_cases ha : A = 0
  · have hb : B = 0 := by
      by_contra hb
      specialize h ((C+1)/(2*B))
      rw [ha, zero_mul, zero_sub] at h
      have hz : 2 * ((C+1)/(2*B)) * B = C+1 := by field_simp
      linarith
    change B ^ 2 ≤ A * C
    simp [hb, ha]
  · have hpos : 0 < A := lt_of_le_of_ne hA (Ne.symm ha)
    specialize h (B / A)
    change B ^ 2 ≤ A * C
    have hh : A * (B / A) ^ 2 - 2 * (B / A) * B + C = (A*C-B^2)/A := by field_simp; ring
    rw [hh, le_div_iff₀ hpos, zero_mul] at h
    linarith

noncomputable def kerConv (s : ℝ) (f : Rn n → ℂ) (k : SchwartzMap (Rn n) ℂ) : Rn n → ℂ :=
  (fun y => sobolevWeight (-s) y * f y) ⋆[ContinuousLinearMap.mul ℂ ℂ] (k : Rn n → ℂ)

lemma kerConv_cont {s : ℝ} (hs : 0 ≤ s) {f : Rn n → ℂ} (hf : Integrable f)
    (k : SchwartzMap (Rn n) ℂ) : Continuous (kerConv s f k) :=
  (sch_bdd k).continuous_convolution_right_of_integrable _ (weighted_int hs hf) k.continuous

set_option maxHeartbeats 2000000 in
lemma kerConv_L2 {s : ℝ} (hs : 0 ≤ s) {f : Rn n → ℂ} (hf : Integrable f)
    (k : SchwartzMap (Rn n) ℂ) : MemLp (fun x => sobolevWeight s x * kerConv s f k x) 2 volume := by
  let g := SchwartzMap.smulLeftCLM ℂ (sobolevWeight s) k
  have hg (x : Rn n) : g x = sobolevWeight s x * k x :=
    SchwartzMap.smulLeftCLM_apply_apply (wt_temp _) _ _
  let A := fun y : Rn n => ‖f y‖
  let G := fun y : Rn n => ‖g y‖
  let J := fun y : Rn n => G y ^ 2
  let K : ℝ := 2^(s/2)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hA : Integrable A := hf.norm
  have hJ : Integrable J := (memLp_two_iff_integrable_sq_norm g.continuous.aestronglyMeasurable).mp (g.memLp 2 volume)
  have hi : Integrable (A ⋆[ContinuousLinearMap.mul ℝ ℝ] J) := hA.integrable_convolution _ hJ
  have hco : Continuous (fun x => sobolevWeight s x * kerConv s f k x) :=
    (wt_temp s).1.continuous.mul (kerConv_cont hs hf k)
  apply (memLp_two_iff_integrable_sq_norm hco.aestronglyMeasurable).mpr
  refine (hi.const_mul (K^2 * ∫ y, A y)).mono' (hco.norm.pow 2).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hG : ∀ y, 0 ≤ G y := fun _ => norm_nonneg _
  have hAn : ∀ y, 0 ≤ A y := fun _ => norm_nonneg _
  obtain ⟨M, hM⟩ := sch_bdd g
  have bG : ∀ y, G (x-y) ≤ M := fun y => hM ⟨x-y,rfl⟩
  have hAG : Integrable (fun y => A y * G (x-y)) := by
    apply (ContinuousLinearMap.mul ℝ ℝ).integrable_of_bilin_of_bdd_right M hA _ _
    · exact (g.continuous.norm.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    · exact Eventually.of_forall fun y => by simpa [Real.norm_eq_abs, abs_of_nonneg (hG _)] using bG y
  have hAJ : Integrable (fun y => A y * J (x-y)) := by
    apply (ContinuousLinearMap.mul ℝ ℝ).integrable_of_bilin_of_bdd_right (M^2) hA _ _
    · exact ((g.continuous.norm.comp (continuous_const.sub continuous_id)).pow 2).aestronglyMeasurable
    · exact Eventually.of_forall fun y => by
        change ‖G (x-y)^2‖ ≤ _
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hG _) (bG y) _
  have hcs : (∫ y, A y * G (x-y)) ^ 2 ≤ (∫ y, A y) * ∫ y, A y * J (x-y) := by
    have h₁ (y) : (Real.sqrt (A y))^2 = A y := Real.sq_sqrt (hAn y)
    have h₂ (y) : (Real.sqrt (A y) * G (x-y))^2 = A y * J (x-y) := by rw [mul_pow,h₁]
    have h₃ (y) : Real.sqrt (A y) * (Real.sqrt (A y) * G (x-y)) = A y * G (x-y) := by rw [← mul_assoc, ← pow_two, h₁]
    simpa only [h₁,h₂,h₃] using cs_sq
      (hA.congr (Eventually.of_forall fun y => (h₁ y).symm))
      (hAJ.congr (Eventually.of_forall fun y => (h₂ y).symm))
      (hAG.congr (Eventually.of_forall fun y => (h₃ y).symm))
  have hb : ‖sobolevWeight s x * kerConv s f k x‖ ≤ K * ∫ y, A y * G (x-y) := by
    rw [kerConv, convolution_mul, ← integral_const_mul]
    apply (norm_integral_le_integral_norm _).trans
    rw [← integral_const_mul]
    have hi' : Integrable (fun y => sobolevWeight s x * ((sobolevWeight (-s) y * f y) * k (x-y))) := by
      apply Integrable.const_mul
      obtain ⟨L, hL⟩ := sch_bdd k
      exact (ContinuousLinearMap.mul ℂ ℂ).integrable_of_bilin_of_bdd_right L (weighted_int hs hf)
        (k.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
        (Eventually.of_forall fun y => hL ⟨x-y,rfl⟩)
    apply integral_mono hi'.norm (hAG.const_mul K)
    intro y
    simp only [norm_mul, G, hg]
    calc
      _ = (‖sobolevWeight s x‖ * ‖sobolevWeight (-s) y‖) * A y * ‖k (x-y)‖ := by dsimp [A]; ring
      _ ≤ (K * ‖sobolevWeight s (x-y)‖) * A y * ‖k (x-y)‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (wt_bound hs x y) (hAn _)) (norm_nonneg _)
      _ = _ := by ring
  change ‖sobolevWeight s x * kerConv s f k x‖ ^ 2 ≤ (K^2 * ∫ y, A y) * ∫ y, A y * J (x-y)
  calc
    _ ≤ (K * ∫ y, A y * G (x-y)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb _
    _ = K^2 * (∫ y, A y * G (x-y)) ^ 2 := mul_pow ..
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hcs (sq_nonneg _)

noncomputable def cut (s : ℝ) (χ : SchwartzMap (Rn n) ℂ) : L1 n →L[ℂ] TD n :=
  TemperedDistribution.smulLeftCLM ℂ χ ∘L synth s

lemma cut_repr {s : ℝ} (hs : 0 ≤ s) (χ : SchwartzMap (Rn n) ℂ) (f : L1 n) :
    RepresentsFunction (cut s χ f) (fun x => χ x * 𝓕⁻ (fun y => sobolevWeight (-s) y * f y) x) :=
  repr_mul χ.hasTemperateGrowth (repr_inv (weighted_int hs (lp_one_int f)) (synth_repr s f))

set_option maxHeartbeats 2000000 in
lemma cut_fourier {s : ℝ} (hs : 0 ≤ s) (χ : SchwartzMap (Rn n) ℂ) (f : L1 n) :
    RepresentsFunction (𝓕 (cut s χ f)) (kerConv s f (𝓕 χ)) := by
  let g : Rn n → ℂ := fun y => sobolevWeight (-s) y * f y
  let k : Rn n → ℂ := kerConv s f (𝓕 χ)
  have hg : Integrable g := weighted_int hs (lp_one_int f)
  have hk : Integrable k := hg.integrable_convolution _ (𝓕 χ : SchwartzMap (Rn n) ℂ).integrable
  let v := (memLp_one_iff_integrable.mpr hk).toLp k
  have h : RepresentsFunction (𝓕 (synth 0 v)) k := by
    refine repr_congr (synth_repr 0 v) ?_
    filter_upwards [(memLp_one_iff_integrable.mpr hk).coeFn_toLp] with x hx
    simpa using hx
  have heq : (𝓕⁻ k : Rn n → ℂ) = fun x => χ x * 𝓕⁻ g x := by
    funext x
    rw [Real.fourierInv_eq_fourier_neg]
    change 𝓕 (g ⋆[ContinuousLinearMap.mul ℂ ℂ] ((𝓕 χ : SchwartzMap (Rn n) ℂ) : Rn n → ℂ)) (-x) = _
    rw [Real.fourier_mul_convolution_eq hg (𝓕 χ : SchwartzMap (Rn n) ℂ).integrable]
    rw [← Real.fourierInv_eq_fourier_neg, ← Real.fourierInv_eq_fourier_neg,
      ← SchwartzMap.fourierInv_coe, fourierInv_fourier_eq, mul_comm]
  have hu := repr_inv hk h
  rw [heq] at hu
  rw [repr_unique (cut_repr hs χ f) hu]
  exact h

lemma cutoff_point {s t : ℝ} (hs : 0 ≤ s+t) (a b : L2 n) (χ : SchwartzMap (Rn n) ℂ) :
    RepresentsFunction (cut (s+t) χ (prodLp a b)) (fun x => χ x * pointwiseConvolution s t a b x) :=
  repr_mul χ.hasTemperateGrowth (point_good s t hs a b).2.2

lemma local_suff {s t r : ℝ} (hs : 0 ≤ s+t) (hr : r ≤ s+t) (a b : L2 n) :
    MemLocalSobolev r (pointwiseConvolution s t a b) := by
  intro χ _
  let u := cut (s+t) χ (prodLp a b)
  let k := kerConv (s+t) (prodLp a b) (𝓕 χ)
  refine ⟨u, cutoff_point hs a b χ, ?_⟩
  have hl : LocallyIntegrable (fun x => sobolevWeight (s+t) x * k x) volume :=
    ((wt_temp (s+t)).1.continuous.mul (kerConv_cont hs (lp_one_int (prodLp a b)) (𝓕 χ))).locallyIntegrable
  have hm := (conn_global (s+t) u k (cut_fourier hs χ (prodLp a b)) hl).mpr
    (kerConv_L2 hs (lp_one_int (prodLp a b)) (𝓕 χ))
  exact TemperedDistribution.MemSobolev.mono hr hm

lemma lift_range (T : L1 n →L[ℂ] TD n) (hT : ∀ f, ∃ a : L2 n, T f = (a : TD n)) :
    ∃ (M : ℝ), ∀ f : L1 n, ∃ a : L2 n, T f = (a : TD n) ∧ ‖a‖ ≤ M * ‖f‖ := by
  let J : L2 n →L[ℂ] TD n := Lp.toTemperedDistributionCLM ℂ volume 2
  have hinj : Function.Injective J := LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot
  choose g hg using hT
  have hJ (f : L1 n) : J (g f) = T f := (hg f).symm
  let L : L1 n →ₗ[ℂ] L2 n :=
    { toFun := g
      map_add' := fun a b => hinj (by rw [map_add, hJ, hJ, hJ, map_add])
      map_smul' := fun c a => hinj (by simp only [RingHom.id_apply, map_smul, hJ]) }
  have hG : IsClosed (L.graph : Set (L1 n × L2 n)) := by
    have hEq : (L.graph : Set (L1 n × L2 n)) = {p | J p.2 = T p.1} := by
      ext p
      change p ∈ L.graph ↔ J p.2 = T p.1
      rw [LinearMap.mem_graph_iff]
      change p.2 = g p.1 ↔ J p.2 = T p.1
      rw [← hJ]
      exact hinj.eq_iff.symm
    rw [hEq]
    exact isClosed_eq (J.continuous.comp continuous_snd) (T.continuous.comp continuous_fst)
  let B : L1 n →L[ℂ] L2 n := ⟨L, L.continuous_of_isClosed_graph hG⟩
  exact ⟨‖B‖, fun f => ⟨g f, hg f, B.le_opNorm f⟩⟩

lemma cutoff_exists : ∃ χ : SchwartzMap (Rn n) ℂ, HasCompactSupport (fun x => χ x) ∧
    ∃ c r : ℝ, 0 < c ∧ 0 < r ∧ r ≤ 1 ∧ ∀ x : Rn n, ‖x‖ < 2*r → c ≤ (𝓕 χ x).re := by
  let β : ContDiffBump (0 : Rn n) := default
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun x => Complex.ofReal (β x)) := Complex.ofRealCLM.contDiff.comp β.contDiff
  have hc : HasCompactSupport (fun x => Complex.ofReal (β x)) := β.hasCompactSupport.comp_left Complex.ofReal_zero
  let χ := hc.toSchwartzMap hs
  have h0 : 0 < (𝓕 χ (0 : Rn n)).re := by
    change 0 < (𝓕 (χ : Rn n → ℂ) (0 : Rn n)).re
    rw [Real.fourier_eq]
    simp only [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul]
    change 0 < (∫ x : Rn n, Complex.ofReal (β x)).re
    have hβ : Integrable (β : Rn n → ℝ) := β.integrable
    have he : (∫ x : Rn n, Complex.ofReal (β x)) = Complex.ofReal (∫ x, β x) :=
      Complex.ofRealCLM.integral_comp_comm hβ
    rw [he]
    exact β.integral_pos
  let c := (𝓕 χ (0 : Rn n)).re / 2
  have hc' : Continuous (fun x => (𝓕 χ x).re) := Complex.continuous_re.comp (𝓕 χ : SchwartzMap (Rn n) ℂ).continuous
  have he : {x : Rn n | c < (𝓕 χ x).re} ∈ nhds (0 : Rn n) :=
    (isOpen_lt continuous_const hc').mem_nhds (by dsimp [c]; linarith)
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp he
  let r := min 1 (ε/2)
  have hr : 0 < r := lt_min (by norm_num) (by linarith)
  refine ⟨χ, hc, c, r, by dsimp [c]; linarith, hr, min_le_left .., ?_⟩
  intro x hx
  have hmem : x ∈ Metric.ball (0 : Rn n) ε := by
    rw [Metric.mem_ball, dist_zero_right]
    have hle : r ≤ ε/2 := min_le_right ..
    linarith
  exact le_of_lt (hsub hmem)

lemma ball_const (z : Rn n) (r : ℝ) : (volume : Measure (Rn n)) (Metric.ball z r) = volume (Metric.ball (0 : Rn n) r) := by
  have h := measurePreserving_add_left (volume : Measure (Rn n)) z
  rw [← h.measure_preimage (measurableSet_ball : MeasurableSet (Metric.ball z r)).nullMeasurableSet]
  congr 1
  ext x
  simp [Metric.mem_ball, dist_eq_norm]

lemma indicator_bound (r : ℝ) (z : Rn n) (a : L2 n) (D : ℝ) (hD : 0 ≤ D)
    (ha : ∀ᵐ x ∂volume, x ∈ Metric.ball z r → D ≤ ‖a x‖) :
    D * ((volume : Measure (Rn n)).real (Metric.ball z r)) ^ (1/2 : ℝ) ≤ ‖a‖ := by
  let b : L2 n := indicatorConstLp (s := Metric.ball z r) 2 measurableSet_ball measure_ball_lt_top.ne (D : ℂ)
  have hbf : (b : Rn n → ℂ) =ᵐ[volume] (Metric.ball z r).indicator (fun _ => (D : ℂ)) := indicatorConstLp_coeFn
  have hba : ‖b‖ ≤ ‖a‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    apply ENNReal.toReal_mono (Lp.memLp a).eLpNorm_ne_top
    apply eLpNorm_mono_ae
    filter_upwards [ha, hbf] with x hx he
    change ‖b x‖ ≤ _
    by_cases h : x ∈ Metric.ball z r
    · simpa [he, h, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hD] using (show D ≤ ‖a x‖ from hx h)
    · simp [he, h]
  have hb : ‖b‖ = D * ((volume : Measure (Rn n)).real (Metric.ball z r)) ^ (1/2 : ℝ) := by
    change ‖indicatorConstLp (s := Metric.ball z r) 2 measurableSet_ball measure_ball_lt_top.ne (D : ℂ)‖ = _
    rw [norm_indicatorConstLp (by simp : (2:ENNReal) ≠ 0) (by simp : (2:ENNReal) ≠ ⊤)]
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hD]
  exact hb ▸ hba

set_option maxHeartbeats 2000000 in
lemma ker_unbounded (hn : 0 < n) {s t : ℝ} (hs : 0 ≤ s) (ht : s < t)
    (k : SchwartzMap (Rn n) ℂ) (c r : ℝ) (hc : 0 < c) (hr : 0 < r) (hr1 : r ≤ 1)
    (hk : ∀ x : Rn n, ‖x‖ < 2*r → c ≤ (k x).re) (M : ℝ) :
    ∃ f : L1 n, ∀ a : L2 n,
      (fun x => sobolevWeight t x * kerConv s f k x) =ᵐ[volume] (a : Rn n → ℂ) → M * ‖f‖ < ‖a‖ := by
  let m := (volume : Measure (Rn n)).real (Metric.ball (0 : Rn n) r)
  have hm : 0 < m := ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : Rn n) hr).ne' measure_ball_lt_top.ne
  let K : ℝ := 2^(s/2) * 5^(s/2)
  have hK : 0 < K := by dsimp [K]; positivity
  let D : ℝ := |M| / m^(1/2 : ℝ) + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have hex : ∃ R : ℝ, 1 ≤ R ∧ D * K / c < R^((t-s)/2) := by
    have h := (tendsto_rpow_atTop (by linarith : 0 < (t-s)/2)).eventually_gt_atTop (D*K/c)
    exact ((eventually_ge_atTop 1).and h).exists
  obtain ⟨R, hR, hR'⟩ := hex
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let _ : Nontrivial (Rn n) := inferInstance
  obtain ⟨u, hu⟩ := exists_ne (0 : Rn n)
  let z : Rn n := ((R+1)/‖u‖) • u
  have hz : ‖z‖ = R+1 := by
    change ‖((R+1)/‖u‖) • u‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (R+1)/‖u‖)]
    exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hu)
  let B := Metric.ball z r
  let f : L1 n := indicatorConstLp (s := B) 1 measurableSet_ball measure_ball_lt_top.ne (1 : ℂ)
  have hf : (f : Rn n → ℂ) =ᵐ[volume] B.indicator (fun _ => 1) := indicatorConstLp_coeFn
  have hnorm : ‖f‖ = m := by
    simp [f, norm_indicatorConstLp (by simp : (1:ENNReal) ≠ 0) (by simp : (1:ENNReal) ≠ ⊤), m, B, Measure.real, ball_const]
  use f
  intro a ha
  have hlow : ∀ᵐ x ∂volume, x ∈ B → D*m ≤ ‖a x‖ := by
    filter_upwards [ha] with x hx hxB
    rw [← hx]
    have hxz : ‖x-z‖ < r := hxB
    have hnx : R ≤ ‖x‖ := by
      have hh : ‖z‖ ≤ ‖x‖ + ‖x-z‖ := by simpa [norm_sub_rev, add_comm] using norm_add_le (z-x) x
      linarith
    have hpow : D*K/c ≤ ‖sobolevWeight (t-s) x‖ := by
      rw [wt_norm]
      exact hR'.le.trans (Real.rpow_le_rpow (by positivity) (by nlinarith [sq_nonneg (‖x‖-1)]) (by linarith))
    have hprod (y : Rn n) (hy : y ∈ B) : D ≤
        ‖sobolevWeight t x‖ * ‖sobolevWeight (-s) y‖ * (k (x-y)).re := by
      have hny : ‖y-z‖ < r := hy
      have hxy : ‖x-y‖ < 2*r := by
        have hh : ‖x-y‖ ≤ ‖x-z‖ + ‖y-z‖ := by simpa [norm_sub_rev] using norm_sub_le (x-z) (y-z)
        linarith
      have hwt : ‖sobolevWeight s y‖ * ‖sobolevWeight (-s) x‖ ≤ K := by
        apply (wt_bound hs y x).trans
        dsimp [K]
        rw [wt_norm]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.rpow_le_rpow (by positivity) _ (by linarith)
        have hh : ‖y-x‖ ≤ 2 := by rw [norm_sub_rev]; linarith
        nlinarith [norm_nonneg (y-x)]
      have hmul : (‖sobolevWeight s y‖ * ‖sobolevWeight (-s) x‖) *
          (‖sobolevWeight t x‖ * ‖sobolevWeight (-s) y‖) = ‖sobolevWeight (t-s) x‖ := by
        calc
          _ = ‖sobolevWeight (-s) y * sobolevWeight s y‖ * ‖sobolevWeight t x * sobolevWeight (-s) x‖ := by simp only [norm_mul]; ring
          _ = _ := by rw [wt_cancel, norm_one, one_mul, ← wt_add, sub_eq_add_neg]
      have hh := mul_le_mul_of_nonneg_right hwt (show 0 ≤ ‖sobolevWeight t x‖ * ‖sobolevWeight (-s) y‖ by positivity)
      rw [hmul] at hh
      have hP : D*K ≤ K * (‖sobolevWeight t x‖ * ‖sobolevWeight (-s) y‖) * c := (div_le_iff₀ hc).mp (hpow.trans hh)
      have hC : D ≤ (‖sobolevWeight t x‖ * ‖sobolevWeight (-s) y‖) * c := by
        apply le_of_mul_le_mul_left _ hK
        simpa [mul_assoc, mul_comm, mul_left_comm] using hP
      exact hC.trans (mul_le_mul_of_nonneg_left (hk _ hxy) (by positivity))
    have hRe : D*m ≤ (sobolevWeight t x * kerConv s f k x).re := by
      have hp (s' : ℝ) (y : Rn n) : sobolevWeight s' y = Complex.ofReal ‖sobolevWeight s' y‖ := by rw [wt_norm]; rfl
      have heq : kerConv s f k x = ∫ y in B, sobolevWeight (-s) y * k (x-y) := by
        rw [kerConv, convolution_mul, ← integral_indicator (measurableSet_ball : MeasurableSet B)]
        apply integral_congr_ae
        filter_upwards [hf] with y hy
        by_cases h : y ∈ B
        · rw [hy, indicator_of_mem h, indicator_of_mem h, mul_one]
        · rw [hy, indicator_of_notMem h, indicator_of_notMem h, mul_zero, zero_mul]
      rw [heq, ← integral_const_mul]
      have hco : Continuous (fun y : Rn n => sobolevWeight t x * (sobolevWeight (-s) y * k (x-y))) := by
        have hh := (wt_temp (n := n) (-s)).1.continuous
        fun_prop
      have hi : IntegrableOn (fun y : Rn n => sobolevWeight t x * (sobolevWeight (-s) y * k (x-y))) B volume :=
        (hco.continuousOn.integrableOn_compact (isCompact_closedBall z r)).mono_set Metric.ball_subset_closedBall
      have hE : (∫ y in B, (sobolevWeight t x * (sobolevWeight (-s) y * k (x - y))).re) =
          (∫ y in B, sobolevWeight t x * (sobolevWeight (-s) y * k (x - y))).re :=
        Complex.reCLM.integral_comp_comm hi
      rw [← hE]
      have hi' := Complex.reCLM.integrable_comp hi
      have hV : D*m = ∫ y in B, D := by simp [m, B, Measure.real, ball_const, mul_comm]
      rw [hV]
      apply setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) hi' measurableSet_ball
      intro y hy
      change D ≤ (sobolevWeight t x * (sobolevWeight (-s) y * k (x-y))).re
      rw [hp t x, hp (-s) y]
      simpa [Complex.mul_re, mul_assoc] using hprod y hy
    exact hRe.trans (Complex.re_le_norm _)
  have hB := indicator_bound r z a (D*m) (by positivity) hlow
  have hball : (volume : Measure (Rn n)).real (Metric.ball z r) = m := by simp [Measure.real, m, ball_const]
  rw [hball] at hB
  rw [hnorm]
  have hP : M < D * m^(1/2 : ℝ) := by
    dsimp [D]
    rw [add_mul, div_mul_cancel₀ _ (by positivity : m^(1/2 : ℝ) ≠ 0), one_mul]
    have := le_abs_self M
    have : 0 < m^(1/2 : ℝ) := by positivity
    linarith
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_right hP hm)
  simpa [mul_assoc, mul_comm, mul_left_comm] using hB

set_option maxHeartbeats 2000000 in
lemma local_nec (hn : 0 < n) {s t r : ℝ} (hs : 0 ≤ s+t)
    (h : ∀ a b : L2 n, MemLocalSobolev r (pointwiseConvolution s t a b)) : r ≤ s+t := by
  by_contra! hlt
  obtain ⟨χ, hχ, c, ρ, hc, hρ, hρ', hk⟩ := cutoff_exists (n := n)
  let T : L1 n →L[ℂ] TD n := TemperedDistribution.smulLeftCLM ℂ (sobolevWeight r) ∘L
    fourierCLM ℂ (TD n) ∘L cut (s+t) χ
  have hT (f : L1 n) : ∃ a : L2 n, T f = (a : TD n) := by
    obtain ⟨a,b,hab⟩ := factor_l1 f (lp_one_int f)
    have heq : prodLp a b = f := Lp.ext ((prodLp_ae a b).trans hab)
    obtain ⟨v, hv, hm⟩ := h a b χ hχ
    rw [repr_unique hv (cutoff_point hs a b χ), heq] at hm
    exact (glob_iff r _).mp hm
  obtain ⟨M, hM⟩ := lift_range T hT
  obtain ⟨f, hf⟩ := ker_unbounded hn hs hlt (𝓕 χ) c ρ hc hρ hρ' hk M
  obtain ⟨a, ha, hA⟩ := hM f
  have hr := repr_mul (wt_temp r) (cut_fourier hs χ f)
  change RepresentsFunction (T f) _ at hr
  rw [ha] at hr
  have hl : LocallyIntegrable (fun x => sobolevWeight r x * kerConv (s+t) f (𝓕 χ) x) volume :=
    ((wt_temp r).1.continuous.mul (kerConv_cont hs (lp_one_int f) (𝓕 χ))).locallyIntegrable
  exact (not_lt_of_ge hA) (hf a (repr_ae_eq hr (repr_l2 a) hl ((Lp.memLp a).locallyIntegrable (by simp))))

end OMA.S_mo_171714

open OMA.S_mo_171714 in
theorem OMA.solution : type_of% @OMA.S_mo_171714.main := by
  intro n hn s t
  refine ⟨conv s t, ⟨conv_cont s t, fun φ ψ a b ha hb => conv_agrees s t a b φ ψ ha hb⟩, conv_unique s t, ?_⟩
  intro ht
  refine ⟨point_good s t ht, ?_, global_counter hn s t⟩
  intro r
  exact ⟨local_nec hn ht, fun hr a b => local_suff ht hr a b⟩
