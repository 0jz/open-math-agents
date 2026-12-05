import OMAStatements.S_mo_394192
import Mathlib

open InnerProductSpace Metric in
lemma OMA.aux_max (u : ℂ → ℝ) (hu : HarmonicOnNhd u Set.univ)
    (h4 : ∀ z : ℂ, ‖z‖ = 2 → u z = 4) : u 1 = 4 := by
  have h1 : (1 : ℂ) ∈ ball (0 : ℂ) 2 := by simp
  have hu' : HarmonicOnNhd u (closedBall (0 : ℂ) 2) := fun x _ => hu x (Set.mem_univ x)
  have hc : HarmonicOnNhd (fun _ : ℂ => (4 : ℝ)) (closedBall (0 : ℂ) 2) := harmonicOnNhd_const 4
  have e1 := hu'.circleAverage_poissonKernel_smul h1
  have e2 := hc.circleAverage_poissonKernel_smul h1
  rw [← e1]
  refine Eq.trans ?_ e2
  apply Real.circleAverage_congr_sphere
  intro z hz
  have hz' : ‖z‖ = 2 := by simpa using hz
  simp [h4 z hz']

lemma OMA.aux_analytic : AnalyticOnNhd ℝ (fun z : ℂ => Complex.normSq z) Set.univ := by
  have : (fun z : ℂ => Complex.normSq z) =
      fun z => Complex.reCLM z * Complex.reCLM z + Complex.imCLM z * Complex.imCLM z := by
    ext z; simp [Complex.normSq_apply]
  rw [this]
  exact ((Complex.reCLM.analyticOnNhd _).mul (Complex.reCLM.analyticOnNhd _)).add
    ((Complex.imCLM.analyticOnNhd _).mul (Complex.imCLM.analyticOnNhd _))

lemma OMA.aux_analytic_g :
    AnalyticOnNhd ℝ (fun z : ℂ => (Complex.normSq z - 1) * (Complex.normSq z - 4)) Set.univ :=
  (OMA.aux_analytic.sub analyticOnNhd_const).mul (OMA.aux_analytic.sub analyticOnNhd_const)

lemma OMA.aux_regular (z : ℂ) (hz : (Complex.normSq z - 1) * (Complex.normSq z - 4) = 0) :
    fderiv ℝ (fun z : ℂ => (Complex.normSq z - 1) * (Complex.normSq z - 4)) z ≠ 0 := by
  intro hd
  have hg : DifferentiableAt ℝ (fun z : ℂ => (Complex.normSq z - 1) * (Complex.normSq z - 4)) z :=
    (OMA.aux_analytic_g z (Set.mem_univ z)).differentiableAt
  have hγ : HasDerivAt (fun t : ℝ => (t : ℂ) * z) z 1 := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := (1 : ℝ))).mul_const z
  have hpt : HasFDerivAt (fun z : ℂ => (Complex.normSq z - 1) * (Complex.normSq z - 4))
      (fderiv ℝ (fun z : ℂ => (Complex.normSq z - 1) * (Complex.normSq z - 4)) z)
      ((fun t : ℝ => (t : ℂ) * z) 1) := by
    simpa using hg.hasFDerivAt
  have h1 := hpt.comp_hasDerivAt (1 : ℝ) hγ
  rw [hd] at h1
  have h2 : HasDerivAt (fun t : ℝ => (t ^ 2 * Complex.normSq z - 1) * (t ^ 2 * Complex.normSq z - 4))
      (2 * Complex.normSq z * (2 * Complex.normSq z - 5)) 1 := by
    have a := (((hasDerivAt_pow 2 (1 : ℝ)).mul_const (Complex.normSq z)).sub_const 1).mul
      (((hasDerivAt_pow 2 (1 : ℝ)).mul_const (Complex.normSq z)).sub_const 4)
    refine a.congr_deriv ?_
    simp only [Nat.cast_ofNat, one_pow, mul_one, one_mul]
    ring
  have h3 : ((fun z : ℂ => (Complex.normSq z - 1) * (Complex.normSq z - 4)) ∘
      fun t : ℝ => (t : ℂ) * z) =
      fun t : ℝ => (t ^ 2 * Complex.normSq z - 1) * (t ^ 2 * Complex.normSq z - 4) := by
    ext t
    simp [Complex.normSq_mul, pow_two]
  rw [h3] at h1
  have h5 := h1.unique h2
  simp only [zero_apply] at h5
  rcases mul_eq_zero.1 hz with h | h
  · have : Complex.normSq z = 1 := by linarith
    rw [this] at h5; norm_num at h5
  · have : Complex.normSq z = 4 := by linarith
    rw [this] at h5; norm_num at h5

lemma OMA.aux_compact :
    IsCompact ((fun z : ℂ => (Complex.normSq z - 1) * (Complex.normSq z - 4)) ⁻¹' {0}) := by
  have hcont : Continuous (fun z : ℂ => (Complex.normSq z - 1) * (Complex.normSq z - 4)) :=
    (Complex.continuous_normSq.sub continuous_const).mul
      (Complex.continuous_normSq.sub continuous_const)
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℂ) 2)
    (isClosed_singleton.preimage hcont) ?_
  intro z hz
  have hz' : (Complex.normSq z - 1) * (Complex.normSq z - 4) = 0 := hz
  have hn : ‖z‖ ^ 2 ≤ 4 := by
    rw [← Complex.normSq_eq_norm_sq]
    rcases mul_eq_zero.1 hz' with h | h <;> linarith
  have : ‖z‖ ≤ 2 := by
    by_contra hc
    push Not at hc
    nlinarith [norm_nonneg z]
  simpa using this

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_394192.main) := by
  intro h
  obtain ⟨u, hu, heq⟩ := h (fun z => (Complex.normSq z - 1) * (Complex.normSq z - 4))
    OMA.aux_analytic_g OMA.aux_regular OMA.aux_compact (fun z => Complex.normSq z) OMA.aux_analytic
  have h4 : ∀ z : ℂ, ‖z‖ = 2 → u z = 4 := by
    intro z hz
    have hn : Complex.normSq z = 4 := by rw [Complex.normSq_eq_norm_sq, hz]; norm_num
    have := heq (show z ∈ _ by simp [hn])
    simpa [hn] using this
  have h1 : u 1 = 1 := by
    have := heq (show (1 : ℂ) ∈ _ by simp)
    simpa using this
  have := OMA.aux_max u hu h4
  linarith
