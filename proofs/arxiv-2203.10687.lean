import OMAStatements.S_arxiv_2203_10687
import Mathlib

open InnerProductGeometry OMA.S_arxiv_2203_10687 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2203_10687.main := by
  intro m hm r hr
  have hN : ∀ x y : EuclideanSpace ℝ (Fin m), r ≤ ‖x‖ → r ≤ ‖y‖ →
      ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ (2 / r) * ‖x - y‖ := by
    intro x y hx hy
    have hx0 : 0 < ‖x‖ := lt_of_lt_of_le hr hx
    have hy0 : 0 < ‖y‖ := lt_of_lt_of_le hr hy
    have h1 : ‖x‖⁻¹ • x - ‖y‖⁻¹ • y = ‖x‖⁻¹ • (x - y) + (‖x‖⁻¹ - ‖y‖⁻¹) • y := by
      rw [smul_sub, sub_smul]; abel
    have h2 : ‖(‖x‖⁻¹ - ‖y‖⁻¹) • y‖ ≤ ‖x‖⁻¹ * ‖x - y‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have e1 : ‖x‖⁻¹ - ‖y‖⁻¹ = (‖y‖ - ‖x‖) / (‖x‖ * ‖y‖) := by field_simp
      rw [e1, abs_div, abs_of_pos (mul_pos hx0 hy0)]
      have h3 : |‖y‖ - ‖x‖| ≤ ‖x - y‖ := by
        rw [abs_sub_comm]; exact abs_norm_sub_norm_le x y
      rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hx0 hy0)]
      have e2 : ‖x‖⁻¹ * ‖x - y‖ * (‖x‖ * ‖y‖) = ‖x - y‖ * ‖y‖ := by field_simp
      rw [e2]
      exact mul_le_mul_of_nonneg_right h3 hy0.le
    have h4 : ‖x‖⁻¹ ≤ 1 / r := by rw [one_div]; exact inv_anti₀ hr hx
    calc ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ = ‖‖x‖⁻¹ • (x - y) + (‖x‖⁻¹ - ‖y‖⁻¹) • y‖ := by rw [h1]
      _ ≤ ‖‖x‖⁻¹ • (x - y)‖ + ‖(‖x‖⁻¹ - ‖y‖⁻¹) • y‖ := norm_add_le _ _
      _ ≤ ‖x‖⁻¹ * ‖x - y‖ + ‖x‖⁻¹ * ‖x - y‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx0)]; linarith
      _ ≤ (2 / r) * ‖x - y‖ := by
          have h5 := mul_le_mul_of_nonneg_right h4 (norm_nonneg (x - y))
          have e : (2 / r) * ‖x - y‖ = 2 * (1 / r * ‖x - y‖) := by ring
          rw [e]; linarith
  have hpair : UniformContinuousOn
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
        (‖p.1‖⁻¹ • p.1, ‖p.2‖⁻¹ • p.2)) (angleDomain m r) := by
    apply LipschitzOnWith.uniformContinuousOn (K := ⟨2 / r, by positivity⟩)
    apply LipschitzOnWith.of_dist_le_mul
    rintro ⟨x, y⟩ ⟨hx, hy⟩ ⟨x', y'⟩ ⟨hx', hy'⟩
    show max (dist (‖x‖⁻¹ • x) (‖x'‖⁻¹ • x')) (dist (‖y‖⁻¹ • y) (‖y'‖⁻¹ • y')) ≤
      (2 / r) * max (dist x x') (dist y y')
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, dist_eq_norm]
    apply max_le
    · exact (hN x x' hx hx').trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
    · exact (hN y y' hy hy').trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
  have hinner : UniformContinuousOn
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) => (inner ℝ p.1 p.2 : ℝ))
      (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1) :=
    ((isCompact_closedBall 0 1).prod (isCompact_closedBall 0 1)).uniformContinuousOn_of_continuous
      continuous_inner.continuousOn
  have hmaps : Set.MapsTo (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
        (‖p.1‖⁻¹ • p.1, ‖p.2‖⁻¹ • p.2)) (angleDomain m r)
      (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1) := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    have hx0 : 0 < ‖x‖ := lt_of_lt_of_le hr hx
    have hy0 : 0 < ‖y‖ := lt_of_lt_of_le hr hy
    constructor
    · simp [norm_smul, hx0.ne']
    · simp [norm_smul, hy0.ne']
  have hcos : UniformContinuousOn (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
      Real.cos (angle p.1 p.2)) (angleDomain m r) := by
    refine (hinner.comp hpair hmaps).congr ?_
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    have hx0 : 0 < ‖x‖ := lt_of_lt_of_le hr hx
    have hy0 : 0 < ‖y‖ := lt_of_lt_of_le hr hy
    simp only [Function.comp]
    rw [cos_angle, real_inner_smul_left, real_inner_smul_right]
    field_simp
  refine ⟨hcos, ?_⟩
  have hsqrt : UniformContinuousOn (fun c : ℝ => Real.sqrt (1 - c ^ 2)) (Set.Icc (-1) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (by fun_prop : Continuous _).continuousOn
  refine (hsqrt.comp hcos (fun p _ => ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)).congr ?_
  intro p _
  simp only [Function.comp]
  exact (Real.sin_eq_sqrt_one_sub_cos_sq (angle_nonneg _ _) (angle_le_pi _ _)).symm
