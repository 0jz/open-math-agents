import OMAStatements.S_mo_148723

open Set MeasureTheory Filter OMA.S_mo_148723
open scoped Topology InnerProductSpace BigOperators ENNReal

namespace OMA
lemma cutoff_aux (n : ℕ) (R : ℝ) (hR : 0 < R) :
    ∃ (S : Set (Space n)) (η : Space n → ℝ), IsCompact S ∧
      S ⊆ Metric.closedBall 0 (4*R) \ Metric.closedBall 0 R ∧
      Metric.closedBall 0 (3*R) \ Metric.closedBall 0 (2*R) ⊆ S ∧
      tsupport η ⊆ S ∧ ContDiff ℝ 2 η ∧ (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
      (∀ x ∈ Metric.closedBall 0 (3*R) \ Metric.closedBall 0 (2*R), η x = 1) := by
  let b : ContDiffBump ((13/2 : ℝ) * R^2) :=
    ⟨(5/2 : ℝ)*R^2, (9/2 : ℝ)*R^2, by positivity, by nlinarith [sq_pos_of_pos hR]⟩
  let η : Space n → ℝ := fun x => b (‖x‖^2)
  let S : Set (Space n) := {x | ‖x‖^2 ∈ Icc (2*R^2) (11*R^2)}
  have hS : IsClosed S := isClosed_Icc.preimage (by fun_prop)
  have hbound : S ⊆ Metric.closedBall 0 (4*R) := by
    intro x hx
    rw [mem_setOf_eq, mem_Icc] at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! hh
    have hh' := mul_self_lt_mul_self (by positivity : 0 ≤ 4*R) hh
    nlinarith [sq_pos_of_pos hR]
  refine ⟨S, η, (isCompact_closedBall 0 (4*R)).of_isClosed_subset hS hbound, ?_, ?_, ?_, ?_,
    fun x => ⟨b.nonneg, b.le_one⟩, ?_⟩
  · intro x hx
    refine ⟨hbound hx, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [mem_setOf_eq, mem_Icc] at hx
    intro h
    have hh := mul_self_le_mul_self (norm_nonneg x) h
    nlinarith [sq_pos_of_pos hR]
  · intro x hx
    have h1 : ‖x‖ ≤ 3*R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx.1
    have h2 : 2*R < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx.2
    have a := mul_self_le_mul_self (norm_nonneg x) h1
    have c := mul_self_lt_mul_self (by positivity : 0 ≤ 2*R) h2
    change 2*R^2 ≤ ‖x‖^2 ∧ ‖x‖^2 ≤ 11*R^2
    constructor <;> nlinarith [sq_pos_of_pos hR]
  · apply hS.closure_subset_iff.mpr
    intro x hx
    have h : ‖x‖^2 ∈ Function.support b := hx
    rw [b.support_eq, Metric.mem_ball, Real.dist_eq, abs_lt] at h
    change -(9/2*R^2) < ‖x‖^2 - 13/2*R^2 ∧ ‖x‖^2 - 13/2*R^2 < 9/2*R^2 at h
    change 2*R^2 ≤ ‖x‖^2 ∧ ‖x‖^2 ≤ 11*R^2
    constructor <;> linarith [h.1, h.2]
  · exact b.contDiff.comp (contDiff_norm_sq ℝ)
  · intro x hx
    apply b.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    change -(5/2*R^2) ≤ ‖x‖^2 - 13/2*R^2 ∧ ‖x‖^2 - 13/2*R^2 ≤ 5/2*R^2
    have h1 : ‖x‖ ≤ 3*R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx.1
    have h2 : 2*R < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx.2
    have a := mul_self_le_mul_self (norm_nonneg x) h1
    have c := mul_self_lt_mul_self (by positivity : 0 ≤ 2*R) h2
    constructor <;> nlinarith

lemma flux_zero_aux {n : ℕ} {S : Set (Space n)} (hS : IsCompact S)
    {F d : Space n → ℝ} (hc : ContinuousOn F S) (hd : ContinuousOn d S)
    (hs : tsupport F ⊆ S) (v : Space n)
    (h : ∀ x ∈ S, (fderiv ℝ F x) v = d x) (hF : Differentiable ℝ F) :
    (∫ x in S, d x) = 0 := by
  have hz : ∀ x ∉ S, F x = 0 := fun x hx => (
    notMem_tsupport_iff_eventuallyEq.mp (fun hh => hx (hs hh))).eq_of_nhds
  have hdz : ∀ x ∉ S, (fderiv ℝ F x) v = 0 := fun x hx => by
    rw [fderiv_of_notMem_tsupport ℝ (fun hh => hx (hs hh)), zero_apply]
  have hi : Integrable F := (hc.integrableOn_compact hS).integrable_of_forall_notMem_eq_zero hz
  have hj : Integrable (fun x => (fderiv ℝ F x) v) := by
    apply IntegrableOn.integrable_of_forall_notMem_eq_zero _ hdz
    exact (hd.integrableOn_compact hS).congr_fun (fun x hx => (h x hx).symm) hS.measurableSet
  have hh := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := fun _ : Space n => (1 : ℝ)) (g := F) (v := v)
    (by simp) (by simpa using hj) (by simpa using hi)
    (fun x _ => differentiableAt_const _) (fun x _ => hF x)
  calc
    (∫ x in S, d x) = ∫ x in S, (fderiv ℝ F x) v :=
      setIntegral_congr_fun hS.measurableSet (fun x hx => (h x hx).symm)
    _ = ∫ x, (fderiv ℝ F x) v := setIntegral_eq_integral_of_forall_compl_eq_zero hdz
    _ = 0 := by simpa using hh

lemma spatial_aux {n : ℕ} {S Ω : Set (Space n)} (hS : IsCompact S) (ho : IsOpen Ω)
    (hso : S ⊆ Ω) {η U : Space n → ℝ} (hη : ContDiff ℝ 2 η)
    (hs : tsupport η ⊆ S) (hu : ContDiffOn ℝ 2 U Ω) :
    (∫ x in S, η x ^ 2 * ‖gradient U x‖^2 +
      2 * η x * U x * ⟪gradient η x, gradient U x⟫_ℝ +
      η x ^ 2 * U x * Laplacian.laplacian U x) = 0 := by
  classical
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let F (i : Fin n) (x : Space n) := η x ^ 2 * U x * (fderiv ℝ U x) (b i)
  let D (i : Fin n) (x : Space n) :=
    η x ^ 2 * ((fderiv ℝ U x) (b i)) ^ 2 +
    2 * η x * U x * ((fderiv ℝ η x) (b i) * (fderiv ℝ U x) (b i)) +
    η x ^ 2 * U x * iteratedFDeriv ℝ 2 U x ![b i, b i]
  have hcu : ∀ x ∈ Ω, ContDiffAt ℝ 2 U x := fun x hx => hu.contDiffAt (ho.mem_nhds hx)
  have h1 : ContinuousOn (fderiv ℝ U) S := fun x hx =>
    ((hcu x (hso hx)).fderiv_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  have h2 : ContinuousOn (iteratedFDeriv ℝ 2 U) S := fun x hx =>
    ((hcu x (hso hx)).iteratedFDeriv_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  have h3 : ContinuousOn U S := hu.continuousOn.mono hso
  have h4 : Continuous (fderiv ℝ η) := hη.continuous_fderiv (by norm_num)
  have h5 := hη.continuous
  have hFC : ∀ i, ContinuousOn (F i) S := by intro i; dsimp [F]; fun_prop
  have hDC : ∀ i, ContinuousOn (D i) S := by
    intro i
    have hc : ContinuousOn (fun x => iteratedFDeriv ℝ 2 U x ![b i,b i]) S :=
      (ContinuousMultilinearMap.apply ℝ _ ℝ ![b i,b i]).continuous.comp_continuousOn h2
    dsimp [D]
    fun_prop
  have hzero : ∀ i, (∫ x in S, D i x) = 0 := by
    intro i
    have hsup : tsupport (F i) ⊆ tsupport η := by
      apply isClosed_closure.closure_subset_iff.mpr
      intro x hx
      apply subset_tsupport η
      contrapose! hx
      simp [F, Function.notMem_support.mp hx]
    have hdiff : ∀ x ∈ Ω, DifferentiableAt ℝ (F i) x := by
      intro x hx
      have hd := (hcu x hx).differentiableAt (by norm_num)
      have hf : DifferentiableAt ℝ (fderiv ℝ U) x :=
        ((hcu x hx).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      have he := hη.differentiable (by norm_num) x
      dsimp [F]
      fun_prop
    apply flux_zero_aux hS (hFC i) (hDC i) (hsup.trans hs) (b i) _
      (fun x => by
        by_cases hx : x ∈ Ω
        · exact hdiff x hx
        · exact (HasFDerivAt.of_notMem_tsupport ℝ (fun h => hx (hso (hs (hsup h))))).differentiableAt)
    intro x hx
    have hu' := ((hcu x (hso hx)).differentiableAt (by norm_num)).hasFDerivAt
    have he' := (hη.differentiable (by norm_num) x).hasFDerivAt
    have hf' := (((hcu x (hso hx)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt.clm_apply (hasFDerivAt_const (b i) x)
    have H := (((he'.pow 2).mul hu').mul hf').fderiv
    change (fderiv ℝ (((fun y => η y ^ 2) * U) * (fun y => fderiv ℝ U y (b i))) x) (b i) = _
    rw [H]
    simp [D, iteratedFDeriv_two_apply]
    ring
  have hsum (x : Space n) :
      (∑ i, D i x) = η x ^ 2 * ‖gradient U x‖^2 +
        2 * η x * U x * ⟪gradient η x, gradient U x⟫_ℝ +
        η x ^ 2 * U x * Laplacian.laplacian U x := by
    simp only [D, Finset.sum_add_distrib, ← Finset.mul_sum, ← inner_gradient_left,
      b.sum_sq_inner_left, InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis U b]
    rw [show (∑ i, ⟪gradient η x, b i⟫_ℝ * ⟪gradient U x, b i⟫_ℝ) =
        ⟪gradient η x, gradient U x⟫_ℝ by
      simpa only [real_inner_comm (b _) (gradient U x)] using b.sum_inner_mul_inner (gradient η x) (gradient U x)]
  simp_rw [← hsum]
  rw [integral_finsetSum]
  · simp [hzero]
  · exact fun i _ => (hDC i).integrableOn_compact hS

lemma time_aux {f ft : ℝ → ℝ} (h : DifferentiableOn ℝ f (Icc 0 1))
    (ht : ContinuousOn ft (Icc 0 1))
    (he : ∀ t ∈ Icc 0 1, ft t = derivWithin f (Icc 0 1) t) :
    (∫ t in Icc (0:ℝ) 1, (1-t)*f t*ft t - f t ^ 2 / 2) ≤ 0 := by
  let A := fun t : ℝ => (1-t)*f t^2/2
  let D := fun t : ℝ => (1-t)*f t*ft t - f t^2/2
  have hc : ContinuousOn A (Icc 0 1) := by dsimp [A]; have := h.continuousOn; fun_prop
  have hd : ContinuousOn D (Icc 0 1) := by dsimp [D]; have := h.continuousOn; fun_prop
  have hD : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt A (D t) t := by
    intro t ht'
    have hm := Ioo_subset_Icc_self ht'
    have hf := (h t hm).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds ht'.1 ht'.2)
    rw [← he t hm] at hf
    have H := (((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).mul (hf.pow 2)).div_const 2
    let d : ℝ := ((0 - 1) * f t^2 + (1-t)*((↑(2 : ℕ) : ℝ)* f t^(2-1 : ℕ)*ft t))/2
    have hDt : D t = d := by dsimp [D,d]; norm_num; ring
    rw [hDt]
    exact H
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0:ℝ) ≤ 1)
    hc hD (hd.intervalIntegrable_of_Icc (by norm_num))
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    Measure.restrict_congr_set Ioc_ae_eq_Icc] at H
  change (∫ t in Icc (0:ℝ) 1, D t) ≤ 0
  rw [H]
  dsimp [A]
  nlinarith [sq_nonneg (f 0)]

lemma algebra_aux {u g z d dt e w C M : ℝ} (hg : 0 ≤ g) (he : 0 ≤ e) (he' : e ≤ 1)
    (hw : 0 ≤ w) (hw' : w ≤ 1) (hC : 0 ≤ C) (_hM : 0 ≤ M)
    (hz : |z| ≤ M*g) (hp : |dt+d| ≤ C*(|u|+g)) :
    w*e^2*g^2 / 2 ≤ (1+C+(C+2*M)^2)*u^2 +
      (w*(e^2*g^2 + 2*e*u*z + e^2*u*d)) +
      e^2*(w*u*dt-u^2/2) := by
  have hE : e^2 ≤ e := by nlinarith [mul_nonneg he (sub_nonneg.mpr he')]
  have hu : 0 ≤ |u| := abs_nonneg _
  have hsq : |u|^2 = u^2 := sq_abs _
  have hp' : -(u*(dt+d)) ≤ C*(|u|+g)*|u| := by
    calc
      _ ≤ |u*(dt+d)| := neg_le_abs _
      _ ≤ _ := by rw [abs_mul, mul_comm |u|]; exact mul_le_mul_of_nonneg_right hp hu
  have hz' : -(u*z) ≤ M*g*|u| := by
    calc
      _ ≤ |u*z| := neg_le_abs _
      _ ≤ _ := by rw [abs_mul, mul_comm |u|]; exact mul_le_mul_of_nonneg_right hz hu
  have hP : -(w*e^2*u*(dt+d)) ≤ w*(C*u^2 + C*e*g*|u|) := by
    have H := mul_le_mul_of_nonneg_left hp' (show 0 ≤ w*e^2 by positivity)
    have H₁ := mul_le_mul_of_nonneg_right (hE.trans he') (show 0 ≤ w*C*u^2 by positivity)
    have H₂ := mul_le_mul_of_nonneg_right hE (show 0 ≤ w*C*g*|u| by positivity)
    have H₃ := congrArg (fun k : ℝ => w*e^2*C*k) hsq
    linarith only [H, H₁, H₂, H₃]
  have hZ := mul_le_mul_of_nonneg_left hz' (show 0 ≤ 2*w*e by positivity)
  have hY : w*((C+2*M)* |u| *(e*g)) ≤ w*((C+2*M)^2*u^2/2 + (e*g)^2/2) := by
    apply mul_le_mul_of_nonneg_left _ hw
    linarith only [sq_nonneg ((C+2*M)*|u| - e*g), congrArg (fun k : ℝ => (C+2*M)^2*k) hsq]
  have hV := mul_le_mul_of_nonneg_right (hE.trans he') (sq_nonneg u)
  have hW := mul_le_mul_of_nonneg_right hw' (show 0 ≤ (C+2*M)^2*u^2 by positivity)
  have hUC := mul_le_mul_of_nonneg_right hw' (show 0 ≤ C*u^2 by positivity)
  linarith only [hP, hZ, hY, hV, hW, hUC, sq_nonneg u, show 0 ≤ (C+2*M)^2*u^2 by positivity]

lemma lp_aux {X : Type*} [MeasurableSpace X] {μ ν : Measure X} {f u : X → ℝ}
    (hs : Integrable (fun x => f x ^ 2) μ)
    (A : ℝ) (hA : 0 < A)
    (h : (∫ x, f x ^ 2 ∂μ) ≤ A * (eLpNorm u ⊤ ν).toReal ^ 2) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal (Real.sqrt A) * eLpNorm u ⊤ ν := by
  by_cases htop : eLpNorm u ⊤ ν = ⊤
  · rw [htop, ENNReal.mul_top (by positivity)]
    exact le_top
  have H : (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) = ENNReal.ofReal (∫ x, f x ^ 2 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hs (Eventually.of_forall fun x => sq_nonneg (f x))]
    congr 1
    funext x
    rw [show (2 : ℝ) = (2 : ℕ) by norm_num, ENNReal.rpow_natCast]
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    simp
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  have ht : (2 : ℝ≥0∞).toReal = (2:ℝ) := by norm_num
  rw [ht, H, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun x => sq_nonneg (f x)) (by norm_num)]
  conv_rhs => rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [← Real.sqrt_eq_rpow]
  simpa only [Real.sqrt_mul hA.le, Real.sqrt_sq ENNReal.toReal_nonneg] using Real.sqrt_le_sqrt h

lemma linfty_aux {X : Type*} [MeasurableSpace X] {μ ν : Measure X} {u : X → ℝ}
    [IsFiniteMeasure μ] (hm : μ ≤ ν) (ht : eLpNorm u ⊤ ν ≠ ⊤)
    (hu : Integrable (fun x => u x ^ 2) μ) :
    (∫ x, u x ^ 2 ∂μ) ≤ (μ univ).toReal * (eLpNorm u ⊤ ν).toReal ^ 2 := by
  have h : ∀ᵐ x ∂ν, ‖u x‖ₑ ≤ eLpNorm u ⊤ ν := by
    rw [eLpNorm_exponent_top]
    exact ae_le_essSup
  have hl : ∀ᵐ x ∂μ, u x ^ 2 ≤ (eLpNorm u ⊤ ν).toReal ^ 2 := by
    filter_upwards [ae_mono hm h] with x hx
    have H := ENNReal.toReal_mono ht hx
    rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at H
    simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (norm_nonneg (u x)) H 2
  have H := integral_mono_ae hu (integrable_const ((eLpNorm u ⊤ ν).toReal ^ 2)) hl
  simpa [measureReal_def, mul_comm] using H
end OMA

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_mo_148723.main := by
  classical
  intro n hn R C hR hC
  obtain ⟨S, η, hS, hSbig, hSsmall, hsup, hη, hrange, hone⟩ := OMA.cutoff_aux n R hR
  have hηg : Continuous (gradient η) :=
    (InnerProductSpace.toDual ℝ (Space n)).symm.continuous.comp (hη.continuous_fderiv (by norm_num))
  obtain ⟨m, hm⟩ := (hS.image hηg.norm).bddAbove
  let M := max 0 m
  have hM : 0 ≤ M := le_max_left _ _
  have hMb : ∀ x ∈ S, ‖gradient η x‖ ≤ M :=
    fun x hx => (hm ⟨x,hx,rfl⟩).trans (le_max_right _ _)
  let D := 1+C+(C+2*M)^2
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let P := S ×ˢ Icc (0:ℝ) 1
  let μ₀ : Measure (SpaceTime n) := volume.prod volume
  let ρ := μ₀.restrict P
  have hP : IsCompact P := hS.prod isCompact_Icc
  letI : IsLocallyFiniteMeasure μ₀ := by dsimp [μ₀]; infer_instance
  letI : IsFiniteMeasure ρ := ⟨by dsimp [ρ]; rw [Measure.restrict_apply_univ]; exact hP.measure_lt_top⟩
  let K₂ := (2+8*D)*(ρ univ).toReal+1
  have hK : 0 < K₂ := by dsimp [K₂]; positivity
  refine ⟨Real.sqrt K₂, Real.sqrt_pos.2 hK, ?_⟩
  intro u B Ω I Q ut gu lap hes f μ hu htime hspace hut hgu hhes hp
  let T := (B (3*R) \ B (2*R)) ×ˢ Icc (0:ℝ) (1/2)
  let ν := μ.restrict ((B (4*R) \ B R) ×ˢ I)
  change eLpNorm f 2 (μ.restrict T) ≤ ENNReal.ofReal (Real.sqrt K₂) * eLpNorm u ⊤ ν
  by_cases ht : eLpNorm u ⊤ ν = ⊤
  · rw [ht, ENNReal.mul_top (by positivity)]
    exact le_top
  have hSO : S ⊆ Ω := fun x hx => ⟨mem_univ _, (hSbig hx).2⟩
  have hO : IsOpen Ω := isOpen_univ.sdiff Metric.isClosed_closedBall
  have hPQ : P ⊆ Q := prod_mono hSO (Subset.rfl)
  have hTP : T ⊆ P := prod_mono hSsmall (Icc_subset_Icc le_rfl (by norm_num))
  have hTm : MeasurableSet T :=
    (Metric.isClosed_closedBall.measurableSet.diff Metric.isClosed_closedBall.measurableSet).prod measurableSet_Icc
  have hρν : ρ ≤ ν := Measure.restrict_mono (prod_mono hSbig (Subset.rfl)) le_rfl
  have hμ : μ.restrict T ≤ ρ := Measure.restrict_mono hTP le_rfl
  have huc := hu.mono hPQ
  have hgc := hgu.mono hPQ
  have htc := hut.mono hPQ
  have hηc := hη.continuous
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hlap : ContinuousOn lap P := by
    have heq : lap = fun p => ∑ i, hes p ![b i,b i] := by
      funext p
      exact congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (fun x => u (x,p.2)) b) p.1
    rw [heq]
    apply continuousOn_finsetSum _
    intro i _
    exact (ContinuousMultilinearMap.apply ℝ _ ℝ ![b i,b i]).continuous.comp_continuousOn (hhes.mono hPQ)
  let G : SpaceTime n → ℝ := fun p => (1-p.2)*η p.1^2*‖gu p‖^2
  let X : SpaceTime n → ℝ := fun p => (1-p.2)*(η p.1^2*‖gu p‖^2 +
      2*η p.1*u p*⟪gradient η p.1, gu p⟫_ℝ + η p.1^2*u p*lap p)
  let Y : SpaceTime n → ℝ := fun p => η p.1^2*((1-p.2)*u p*ut p-u p^2/2)
  have iG : Integrable G ρ := by
    apply ContinuousOn.integrableOn_compact (μ := μ₀) hP (f := G)
    dsimp [G]; fun_prop
  have iX : Integrable X ρ := by
    apply ContinuousOn.integrableOn_compact (μ := μ₀) hP (f := X)
    dsimp [X]; fun_prop
  have iY : Integrable Y ρ := by
    apply ContinuousOn.integrableOn_compact (μ := μ₀) hP (f := Y)
    dsimp [Y]; fun_prop
  have iU : Integrable (fun p => u p^2) ρ := (huc.pow 2).integrableOn_compact hP
  have iF : Integrable (fun p => f p^2) ρ := ((huc.norm.add hgc.norm).pow 2).integrableOn_compact hP
  have hr : ρ = (volume.restrict S).prod (volume.restrict I) := by
    exact (Measure.prod_restrict S I).symm
  have eX : (∫ p, X p ∂ρ) = 0 := by
    rw [hr, integral_prod_symm X (hr ▸ iX)]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t (htI : t ∈ I)
    dsimp [X]
    rw [integral_const_mul]
    have he := OMA.spatial_aux hS hO hSO hη hsup (hspace t htI)
    simp only [gu, lap]
    rw [he, mul_zero]
  have eY : (∫ p, Y p ∂ρ) ≤ 0 := by
    rw [hr, integral_prod Y (hr ▸ iY)]
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
    have hsli : ContinuousOn (fun t => ut (x,t)) I :=
      htc.comp (by fun_prop) (fun t htI => ⟨hx,htI⟩)
    dsimp [Y]
    rw [integral_const_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (OMA.time_aux (htime x (hSO hx)) hsli (fun _ _ => rfl))
  have henergy : (∫ p, G p ∂ρ) ≤ 2*D*(∫ p, u p^2 ∂ρ) := by
    have H : (∫ p, G p / 2 ∂ρ) ≤ ∫ p, (D*u p^2+X p)+Y p ∂ρ := by
      apply integral_mono_ae (iG.div_const 2) (((iU.const_mul D).add iX).add iY)
      filter_upwards [ae_restrict_mem hP.measurableSet] with p hpP
      have hpI : p.2 ∈ I := hpP.2
      have hz : |⟪gradient η p.1, gu p⟫_ℝ| ≤ M * ‖gu p‖ :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hMb _ hpP.1) (norm_nonneg _))
      exact OMA.algebra_aux (norm_nonneg _) (hrange _).1 (hrange _).2 (sub_nonneg.mpr hpI.2)
        (sub_le_self _ hpI.1) hC hM hz (by simpa only [Real.norm_eq_abs, f] using hp p (hPQ hpP))
    change (∫ p, G p / 2 ∂ρ) ≤ ∫ p, (((fun p => D*u p^2)+X)+Y) p ∂ρ at H
    rw [integral_div, integral_add' ((iU.const_mul D).add iX) iY, integral_add' (iU.const_mul D) iX,
      integral_const_mul, eX, add_zero] at H
    linarith only [H,eY]
  have iW : Integrable (fun p => 2*u p^2+4*G p) ρ := (iU.const_mul 2).add (iG.const_mul 4)
  have hWT : (∫ p in T, f p^2 ∂μ) ≤ ∫ p, 2*u p^2+4*G p ∂ρ := by
    calc
      _ ≤ ∫ p in T, 2*u p^2+4*G p ∂μ := by
        apply setIntegral_mono_on (iF.mono_measure hμ) (iW.mono_measure hμ) hTm
        intro p hpT
        have he := hone p.1 hpT.1
        have hhalf : p.2 ≤ 1/2 := hpT.2.2
        have hh := mul_nonneg (show 0 ≤ 1/2-p.2 by linarith) (sq_nonneg ‖gu p‖)
        simp only [G, he, one_pow, mul_one, f, Real.norm_eq_abs]
        linarith only [sq_nonneg (|u p| - ‖gu p‖), sq_abs (u p), hh]
      _ ≤ _ := by
        apply setIntegral_mono_set iW _ (Eventually.of_forall hTP)
        filter_upwards [ae_restrict_mem hP.measurableSet] with p hpP
        have hh : 0 ≤ 1-p.2 := sub_nonneg.mpr hpP.2.2
        change 0 ≤ 2*u p^2+4*G p
        dsimp [G]
        positivity
  have hU := OMA.linfty_aux hρν ht iU
  apply OMA.lp_aux (iF.mono_measure hμ) K₂ hK
  calc
    _ ≤ ∫ p, 2*u p^2+4*G p ∂ρ := hWT
    _ = 2*(∫ p, u p^2 ∂ρ)+4*(∫ p, G p ∂ρ) := by
      have hh := integral_add' (iU.const_mul 2) (iG.const_mul 4)
      change (∫ p, 2*u p^2+4*G p ∂ρ) = (∫ p, 2*u p^2 ∂ρ) + (∫ p, 4*G p ∂ρ) at hh
      rw [hh, integral_const_mul, integral_const_mul]
    _ ≤ (2+8*D)*(∫ p, u p^2 ∂ρ) := by linarith only [henergy]
    _ ≤ K₂*(eLpNorm u ⊤ ν).toReal^2 := by
      have h := mul_le_mul_of_nonneg_left hU (show 0 ≤ 2+8*D by positivity)
      dsimp [K₂]
      linarith only [h, sq_nonneg (eLpNorm u ⊤ ν).toReal]
