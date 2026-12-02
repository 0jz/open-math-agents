import OMAStatements.S_mo_461305

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

open OMA.S_mo_461305

theorem OMA.solution : type_of% @OMA.S_mo_461305.main := by
  intro n w v hw_nonneg hw_sum hv_pos
  have h_cf : ∀ t : ℝ,
      charFun (mixture w v) t =
        ∑ i : Fin n, (w i : ℂ) * (Real.exp (-(v i : ℝ) * t ^ 2 / 2) : ℂ) := by
    intro t
    rw [charFun_apply_real]
    let f : ℝ → ℂ := fun x => Complex.exp (↑t * ↑x * Complex.I)
    have hf_cont : Continuous f := by unfold f; fun_prop
    have hf_int : ∀ i : Fin n,
        Integrable f (ENNReal.ofReal (w i) • gaussianReal 0 (v i)) := by
      intro i
      have : IsFiniteMeasure (ENNReal.ofReal (w i) • gaussianReal 0 (v i)) := by
        refine ⟨?_⟩
        simp [measure_univ, ENNReal.ofReal_lt_top]
      refine Integrable.of_bound hf_cont.aestronglyMeasurable 1 ?_
      refine Eventually.of_forall fun x => ?_
      dsimp [f]
      rw [show (↑t * ↑x * Complex.I : ℂ) = ↑(t * x) * Complex.I by push_cast; rfl]
      simp [Complex.norm_exp]
    change (∫ x, f x ∂(∑ i : Fin n, ENNReal.ofReal (w i) • gaussianReal 0 (v i))) = _
    rw [integral_finsetSum_measure (fun i _ => hf_int i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hw_nonneg i)]
    have h_g : (∫ x, f x ∂gaussianReal 0 (v i)) = (Real.exp (-(v i : ℝ) * t ^ 2 / 2) : ℂ) := by
      dsimp [f]
      rw [← charFun_apply_real, charFun_gaussianReal]
      push_cast
      simp [neg_div, neg_mul]
    rw [h_g, Complex.real_smul]
  refine ⟨?_, ?_, ?_⟩
  · intro t
    rw [h_cf t, Complex.im_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Complex.ofReal_mul, Complex.ofReal_im]
  · intro t₁ ht₁ t₂ ht₂ hlt
    simp only [h_cf, Complex.re_sum]
    have h_re : ∀ t : ℝ, ∑ i : Fin n, ((w i : ℂ) * (Real.exp (-(v i : ℝ) * t ^ 2 / 2) : ℂ)).re =
        ∑ i : Fin n, w i * Real.exp (-(v i : ℝ) * t ^ 2 / 2) := by
      intro t
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Complex.ofReal_mul, Complex.ofReal_re]
    rw [h_re t₁, h_re t₂]
    have h_exists_pos : ∃ i₀ : Fin n, 0 < w i₀ := by
      by_contra h_none
      push Not at h_none
      have hw_zero : ∀ i, w i = 0 := fun i => le_antisymm (h_none i) (hw_nonneg i)
      simp [hw_zero] at hw_sum
    obtain ⟨i₀, hi₀⟩ := h_exists_pos
    have ht_sq : t₁ ^ 2 < t₂ ^ 2 := by
      have ht₁_pos : 0 < t₁ := ht₁
      nlinarith
    refine Finset.sum_lt_sum ?_ ⟨i₀, Finset.mem_univ _, ?_⟩
    · intro i _
      refine mul_le_mul_of_nonneg_left ?_ (hw_nonneg i)
      refine Real.exp_le_exp.mpr ?_
      have hvi : (0 : ℝ) < v i := hv_pos i
      nlinarith
    · refine mul_lt_mul_of_pos_left ?_ hi₀
      refine Real.exp_lt_exp.mpr ?_
      have hvi : (0 : ℝ) < v i₀ := hv_pos i₀
      nlinarith
  · have h_fun : charFun (mixture w v) =
        fun t => ∑ i : Fin n, (w i : ℂ) * (Real.exp (-(v i : ℝ) * t ^ 2 / 2) : ℂ) :=
      funext h_cf
    rw [h_fun]
    have h_sum_zero : (0 : ℂ) = ∑ _i : Fin n, (0 : ℂ) := by simp
    rw [h_sum_zero]
    refine tendsto_finsetSum Finset.univ fun i _ => ?_
    rw [show (0 : ℂ) = (w i : ℂ) * ((0 : ℝ) : ℂ) by simp]
    refine Tendsto.mul tendsto_const_nhds ?_
    refine Complex.continuous_ofReal.continuousAt.tendsto.comp ?_
    refine Real.tendsto_exp_atBot.comp ?_
    have hvi : (0 : ℝ) < v i := hv_pos i
    have h_sq_top : Tendsto (fun t : ℝ => t ^ 2) atTop atTop :=
      tendsto_pow_atTop (by norm_num)
    have h_mul : Tendsto (fun t : ℝ => (v i : ℝ) / 2 * t ^ 2) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) h_sq_top
    have h_neg : Tendsto (fun t : ℝ => -((v i : ℝ) / 2 * t ^ 2)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp h_mul
    simpa only [show ∀ t : ℝ, -((v i : ℝ) / 2 * t ^ 2) = -(v i : ℝ) * t ^ 2 / 2 by intro t; ring]
      using h_neg
