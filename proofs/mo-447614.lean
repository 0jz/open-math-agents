import OMAStatements.S_mo_447614
import Mathlib

namespace OMA.P447614

lemma key_ineq (c : ℝ) (hc : 0 ≤ c) (t w : ℂ) (ht : ‖t‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖2 * (1 - t) * w + c * (1 + t) * (1 - w)‖ ^ 2 + 4 * ‖1 - t‖ ^ 2 * (1 - ‖w‖ ^ 2) ≤
      ‖2 * (1 - t) + c * (1 + t) * (1 - w)‖ ^ 2 := by
  have ht2 : t.re ^ 2 + t.im ^ 2 ≤ 1 := by
    have := pow_le_one₀ (norm_nonneg t) ht (n := 2)
    rw [Complex.sq_norm, Complex.normSq_apply] at this; nlinarith
  have hw2 : w.re ^ 2 + w.im ^ 2 ≤ 1 := by
    have := pow_le_one₀ (norm_nonneg w) hw (n := 2)
    rw [Complex.sq_norm, Complex.normSq_apply] at this; nlinarith
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
  have h1 : 0 ≤ c * ((1 - w.re) ^ 2 + w.im ^ 2) * (1 - t.re ^ 2 - t.im ^ 2) :=
    mul_nonneg (mul_nonneg hc (by positivity)) (by linarith)
  nlinarith [h1]

noncomputable def Phi (c : ℝ) (t w : ℂ) : ℂ :=
  (2 * (1 - t) * w + c * (1 + t) * (1 - w)) / (2 * (1 - t) + c * (1 + t) * (1 - w))

lemma D_ne (c : ℝ) (hc : 0 < c) (t w : ℂ) (ht : ‖t‖ ≤ 1) (hw : ‖w‖ < 1) :
    2 * (1 - t) + c * (1 + t) * (1 - w) ≠ 0 := by
  intro h0
  have k := key_ineq c hc.le t w ht hw.le
  rw [h0, norm_zero] at k
  have hw2 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have : ‖1 - t‖ ^ 2 * (1 - ‖w‖ ^ 2) ≤ 0 := by nlinarith [sq_nonneg ‖2 * (1 - t) * w + c * (1 + t) * (1 - w)‖]
  have h1 : ‖1 - t‖ ^ 2 = 0 := by
    have := (mul_nonpos_iff.mp this)
    rcases this with ⟨_, h⟩ | ⟨h, _⟩
    · linarith
    · nlinarith [sq_nonneg ‖1 - t‖]
  have ht1 : t = 1 := by
    have : ‖1 - t‖ = 0 := by nlinarith [norm_nonneg (1 - t)]
    rw [norm_eq_zero, sub_eq_zero] at this; exact this.symm
  subst ht1
  have hw1 : (1 : ℂ) - w ≠ 0 := by
    intro h; rw [sub_eq_zero] at h; rw [← h] at hw; simp at hw
  have : (c : ℂ) * (1 + 1) * (1 - w) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by exact_mod_cast hc.ne') (by norm_num)) hw1
  apply this; simpa using h0

lemma Phi_le (c : ℝ) (hc : 0 < c) (t w : ℂ) (ht : ‖t‖ ≤ 1) (hw : ‖w‖ < 1) :
    ‖Phi c t w‖ ≤ 1 := by
  unfold Phi
  rw [norm_div]
  have hD := D_ne c hc t w ht hw
  rw [div_le_one (norm_pos_iff.mpr hD)]
  have k := key_ineq c hc.le t w ht hw.le
  have : ‖2 * (1 - t) * w + c * (1 + t) * (1 - w)‖ ^ 2 ≤
      ‖2 * (1 - t) + c * (1 + t) * (1 - w)‖ ^ 2 := by
    have : 0 ≤ 4 * ‖1 - t‖ ^ 2 * (1 - ‖w‖ ^ 2) := by
      have : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
      positivity
    linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp this

lemma Phi_one (c : ℝ) (hc : 0 < c) (w : ℂ) (hw : ‖w‖ < 1) : Phi c 1 w = 1 := by
  have hD := D_ne c hc 1 w (by simp) hw
  unfold Phi
  rw [div_eq_one_iff_eq hD]
  ring

lemma Phi_sub (c : ℝ) (hc : 0 < c) (t w : ℂ) (ht : ‖t‖ ≤ 1) (hw : ‖w‖ < 1) :
    Phi c t w - w = c * (1 + t) * (1 - w) ^ 2 / (2 * (1 - t) + c * (1 + t) * (1 - w)) := by
  have hD := D_ne c hc t w ht hw
  unfold Phi
  field_simp
  ring

lemma Phi_close (c : ℝ) (hc : 0 < c) (t w : ℂ) (ρ : ℝ) (htρ : ‖t‖ ≤ ρ) (hρ : ρ < 1)
    (hc4 : 4 * c ≤ 1 - ρ) (hw : ‖w‖ < 1) :
    ‖Phi c t w - w‖ ≤ 8 * c / (1 - ρ) := by
  have ht : ‖t‖ ≤ 1 := by linarith
  rw [Phi_sub c hc t w ht hw, norm_div]
  have hn : ‖(c : ℂ) * (1 + t) * (1 - w) ^ 2‖ ≤ 8 * c := by
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hc.le]
    have h1 : ‖1 + t‖ ≤ 2 := by
      calc ‖1 + t‖ ≤ ‖(1:ℂ)‖ + ‖t‖ := norm_add_le _ _
        _ ≤ 2 := by simp; linarith
    have h2 : ‖1 - w‖ ≤ 2 := by
      calc ‖1 - w‖ ≤ ‖(1:ℂ)‖ + ‖w‖ := norm_sub_le _ _
        _ ≤ 2 := by simp; linarith
    have h3 : ‖1 - w‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (1 - w)]
    have := mul_le_mul h1 h3 (by positivity) (by norm_num)
    nlinarith [norm_nonneg (1 + t)]
  have hd : 1 - ρ ≤ ‖2 * (1 - t) + c * (1 + t) * (1 - w)‖ := by
    have e1 : 2 * (1 - ρ) ≤ ‖2 * (1 - t)‖ := by
      rw [norm_mul]
      have : 1 - ‖t‖ ≤ ‖1 - t‖ := by
        have := norm_sub_norm_le (1 : ℂ) t; simpa using this
      simp only [Complex.norm_ofNat]; linarith
    have e2 : ‖(c : ℂ) * (1 + t) * (1 - w)‖ ≤ 4 * c := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
      have h1 : ‖1 + t‖ ≤ 2 := by
        calc ‖1 + t‖ ≤ ‖(1:ℂ)‖ + ‖t‖ := norm_add_le _ _
          _ ≤ 2 := by simp; linarith
      have h2 : ‖1 - w‖ ≤ 2 := by
        calc ‖1 - w‖ ≤ ‖(1:ℂ)‖ + ‖w‖ := norm_sub_le _ _
          _ ≤ 2 := by simp; linarith
      have := mul_le_mul h1 h2 (by positivity) (by norm_num)
      nlinarith [norm_nonneg (1 + t)]
    have := norm_sub_norm_le (2 * (1 - t) + c * (1 + t) * (1 - w)) (-(c * (1 + t) * (1 - w)))
    have e3 : ‖2 * (1 - t)‖ ≤ ‖2 * (1 - t) + c * (1 + t) * (1 - w)‖ + ‖(c : ℂ) * (1 + t) * (1 - w)‖ := by
      have := norm_add_le (2 * (1 - t) + c * (1 + t) * (1 - w)) (-(c * (1 + t) * (1 - w)))
      rw [norm_neg] at this
      simpa using this
    linarith
  have h1ρ : 0 < 1 - ρ := by linarith
  calc ‖(c : ℂ) * (1 + t) * (1 - w) ^ 2‖ / ‖2 * (1 - t) + c * (1 + t) * (1 - w)‖
      ≤ 8 * c / ‖2 * (1 - t) + c * (1 + t) * (1 - w)‖ := by
        gcongr
    _ ≤ 8 * c / (1 - ρ) := by
        gcongr

end OMA.P447614

theorem OMA.solution : type_of% @OMA.S_mo_447614.main := by
  intro n f hf hbd K hK hKsub ε hε
  -- radius of K
  obtain ⟨ρ, hρ1, hKρ⟩ := exists_lt_subset_ball hK.isClosed hKsub
  set ρ0 : ℝ := max ρ (1 / 2) with hρ0
  have hρ0lt : ρ0 < 1 := max_lt hρ1 (by norm_num)
  have hρ0pos : 0 < ρ0 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hKρ0 : ∀ z ∈ K, ‖z‖ ≤ ρ0 := by
    intro z hz
    have := hKρ hz
    rw [mem_ball_zero_iff] at this
    exact le_trans this.le (le_max_left _ _)
  -- uniform continuity of f on a closed ball
  set ρ1 : ℝ := (1 + ρ0) / 2 with hρ1def
  have hρ1lt : ρ1 < 1 := by linarith
  have hcb : Metric.closedBall (0 : EuclideanSpace ℂ (Fin (n + 2))) ρ1 ⊆ Metric.ball 0 1 :=
    Metric.closedBall_subset_ball hρ1lt
  have hfc : ContinuousOn f (Metric.closedBall 0 ρ1) :=
    (hf.continuousOn).mono hcb
  have huc := (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin (n + 2))) ρ1).uniformContinuousOn_of_continuous hfc
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδf⟩ := huc (ε / 3) (by linarith)
  set η : ℝ := min (δ / 2) (min (ε / 4) (1 / 2)) with hηdef
  have hηpos : 0 < η := lt_min (by linarith) (lt_min (by linarith) (by norm_num))
  have hηδ : η < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hηε : η ≤ ε / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hηh : η ≤ 1 / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  set r : ℝ := 1 - η with hrdef
  have hr0 : 0 < r := by linarith
  have hr1 : r < 1 := by linarith
  set c : ℝ := min ((1 - ρ0) / 4) ((1 - ρ0) * ε / 100) with hcdef
  have hcpos : 0 < c := lt_min (by linarith) (div_pos (mul_pos (by linarith) hε) (by norm_num))
  have hc4 : 4 * c ≤ 1 - ρ0 := by have := min_le_left ((1 - ρ0) / 4) ((1 - ρ0) * ε / 100); linarith
  have hcε : c ≤ (1 - ρ0) * ε / 100 := min_le_right _ _
  -- the approximant
  set F : EuclideanSpace ℂ (Fin (n + 2)) → ℂ := fun z => (r : ℂ) * f ((r : ℂ) • z) with hFdef
  set g : EuclideanSpace ℂ (Fin (n + 2)) → ℂ := fun z => OMA.P447614.Phi c (z 0) (F z) with hgdef
  have hsm : ∀ z : EuclideanSpace ℂ (Fin (n + 2)), ‖(r : ℂ) • z‖ = r * ‖z‖ := by
    intro z; rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have hF1 : ∀ z, ‖z‖ ≤ 1 → ‖F z‖ < 1 := by
    intro z hz
    have hm : (r : ℂ) • z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin (n + 2))) 1 := by
      rw [mem_ball_zero_iff, hsm]; nlinarith [norm_nonneg z]
    have := hbd _ hm
    simp only [hFdef, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    nlinarith [norm_nonneg (f ((r : ℂ) • z))]
  have ht1 : ∀ z : EuclideanSpace ℂ (Fin (n + 2)), ‖z 0‖ ≤ ‖z‖ := fun z => PiLp.norm_apply_le z 0
  -- analyticity on the ball of radius 1/r
  have hFan : ∀ z : EuclideanSpace ℂ (Fin (n + 2)), ‖z‖ < 1 / r → AnalyticAt ℂ F z := by
    intro z hz
    have hm : (r : ℂ) • z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin (n + 2))) 1 := by
      rw [mem_ball_zero_iff, hsm]
      rw [lt_div_iff₀ hr0] at hz; linarith
    have h1 : AnalyticAt ℂ (fun z : EuclideanSpace ℂ (Fin (n + 2)) => (r : ℂ) • z) z :=
      by fun_prop
    have h2 : AnalyticAt ℂ (fun z => f ((r : ℂ) • z)) z := (hf _ hm).comp h1
    exact analyticAt_const.mul h2
  have hproj : ∀ z : EuclideanSpace ℂ (Fin (n + 2)), AnalyticAt ℂ (fun z : EuclideanSpace ℂ (Fin (n + 2)) => z 0) z :=
    fun z => (EuclideanSpace.proj (0 : Fin (n + 2)) : EuclideanSpace ℂ (Fin (n + 2)) →L[ℂ] ℂ).analyticAt z
  set Dn : EuclideanSpace ℂ (Fin (n + 2)) → ℂ :=
    fun z => 2 * (1 - z 0) + c * (1 + z 0) * (1 - F z) with hDdef
  have hDan : ∀ z : EuclideanSpace ℂ (Fin (n + 2)), ‖z‖ < 1 / r → AnalyticAt ℂ Dn z := by
    intro z hz
    have := hFan z hz
    have := hproj z
    fun_prop
  have hgan : ∀ z : EuclideanSpace ℂ (Fin (n + 2)), ‖z‖ < 1 / r → Dn z ≠ 0 → AnalyticAt ℂ g z := by
    intro z hz hD
    have := hFan z hz
    have := hproj z
    have hnum : AnalyticAt ℂ (fun z : EuclideanSpace ℂ (Fin (n + 2)) =>
        2 * (1 - z 0) * F z + c * (1 + z 0) * (1 - F z)) z := by fun_prop
    exact hnum.div (hDan z hz) hD
  have hDne : ∀ z : EuclideanSpace ℂ (Fin (n + 2)), ‖z‖ ≤ 1 → Dn z ≠ 0 := by
    intro z hz
    exact OMA.P447614.D_ne c hcpos _ _ ((ht1 z).trans hz) (hF1 z hz)
  have hr1' : 1 < 1 / r := by rw [lt_div_iff₀ hr0]; linarith
  -- the open set V
  set V : Set (EuclideanSpace ℂ (Fin (n + 2))) :=
    Metric.ball 0 (1 / r) ∩ Dn ⁻¹' {0}ᶜ with hVdef
  have hVopen : IsOpen V := by
    apply ContinuousOn.isOpen_inter_preimage _ Metric.isOpen_ball isOpen_compl_singleton
    intro z hz
    rw [mem_ball_zero_iff] at hz
    exact (hDan z hz).continuousAt.continuousWithinAt
  have hcbV : Metric.closedBall (0 : EuclideanSpace ℂ (Fin (n + 2))) 1 ⊆ V := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff]; linarith
    · exact hDne z hz
  have hgV : AnalyticOnNhd ℂ g V := by
    intro z hz
    have h1 := hz.1
    rw [mem_ball_zero_iff] at h1
    exact hgan z h1 hz.2
  have hgcd : ContDiffOn ℂ 1 g V := hgV.contDiffOn hVopen.uniqueDiffOn
  have hfdc : ContinuousOn (fderiv ℂ g) V := hgcd.continuousOn_fderiv_of_isOpen hVopen le_rfl
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin (n + 2))) 1).exists_bound_of_continuousOn
    (hfdc.mono hcbV)
  refine ⟨g, Real.toNNReal C, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    apply hgV
    apply hcbV
    exact Metric.ball_subset_closedBall hz
  · apply Convex.lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℂ)
    · intro z hz
      exact (hgV z (hcbV hz)).differentiableAt
    · intro z hz
      have := hC z hz
      rw [← NNReal.coe_le_coe, coe_nnnorm]
      exact this.trans (Real.le_coe_toNNReal C)
    · exact convex_closedBall 0 1
  · intro z hz
    rw [mem_closedBall_zero_iff] at hz
    exact OMA.P447614.Phi_le c hcpos _ _ ((ht1 z).trans hz) (hF1 z hz)
  · have he : ‖(PiLp.single 2 (0 : Fin (n + 2)) (1 : ℂ) : EuclideanSpace ℂ (Fin (n + 2)))‖ ≤ 1 := by
      simp
    have := OMA.P447614.Phi_one c hcpos _ (hF1 _ he)
    simpa [hgdef] using this
  · intro z hz
    have hzρ := hKρ0 z hz
    have hz1 : ‖z‖ ≤ 1 := by linarith
    have e1 := OMA.P447614.Phi_close c hcpos (z 0) (F z) ρ0 ((ht1 z).trans hzρ) hρ0lt hc4 (hF1 z hz1)
    have e2 : ‖F z - f ((r : ℂ) • z)‖ ≤ η := by
      simp only [hFdef]
      have : (r : ℂ) * f ((r : ℂ) • z) - f ((r : ℂ) • z) = (-(η : ℂ)) * f ((r : ℂ) • z) := by
        simp only [hrdef]; push_cast; ring
      rw [this, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hηpos.le]
      have hm : (r : ℂ) • z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin (n + 2))) 1 := by
        rw [mem_ball_zero_iff, hsm]; nlinarith [norm_nonneg z]
      have := hbd _ hm
      nlinarith
    have e3 : ‖f ((r : ℂ) • z) - f z‖ < ε / 3 := by
      have hm1 : (r : ℂ) • z ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin (n + 2))) ρ1 := by
        rw [mem_closedBall_zero_iff, hsm]; nlinarith [norm_nonneg z]
      have hm2 : z ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin (n + 2))) ρ1 := by
        rw [mem_closedBall_zero_iff]; linarith
      have hd : dist ((r : ℂ) • z) z < δ := by
        rw [dist_eq_norm]
        have : (r : ℂ) • z - z = (-(η : ℂ)) • z := by
          simp only [hrdef]; push_cast
          rw [sub_smul, one_smul]; abel_nf; simp
        rw [this, norm_smul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hηpos.le]
        nlinarith [norm_nonneg z]
      have := hδf _ hm1 _ hm2 hd
      rwa [dist_eq_norm] at this
    have e4 : 8 * c / (1 - ρ0) ≤ ε / 10 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    calc ‖g z - f z‖ = ‖(g z - F z) + (F z - f ((r : ℂ) • z)) + (f ((r : ℂ) • z) - f z)‖ := by
          congr 1; ring
      _ ≤ ‖g z - F z‖ + ‖F z - f ((r : ℂ) • z)‖ + ‖f ((r : ℂ) • z) - f z‖ := norm_add₃_le
      _ < ε := by
          have : ‖g z - F z‖ ≤ 8 * c / (1 - ρ0) := e1
          linarith
