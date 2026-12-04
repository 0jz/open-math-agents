import OMAStatements.S_arxiv_2203_10687

open OMA.S_arxiv_2203_10687

private lemma norm_unit_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 < r) {x y : E} (hx : r ≤ ‖x‖) (hy : r ≤ ‖y‖) :
    ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ (2 / r) * ‖x - y‖ := by
  have hxpos : 0 < ‖x‖ := lt_of_lt_of_le hr hx
  have hypos : 0 < ‖y‖ := lt_of_lt_of_le hr hy
  have hxne : ‖x‖ ≠ 0 := hxpos.ne'
  have hyne : ‖y‖ ≠ 0 := hypos.ne'
  have hsplit : ‖x‖⁻¹ • x - ‖y‖⁻¹ • y =
      ‖x‖⁻¹ • (x - y) + (‖x‖⁻¹ - ‖y‖⁻¹) • y := by
    rw [smul_sub, sub_smul]
    abel
  rw [hsplit]
  have h1 : ‖‖x‖⁻¹ • (x - y)‖ ≤ r⁻¹ * ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxpos)]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hr hx) (norm_nonneg _)
  have h2 : ‖(‖x‖⁻¹ - ‖y‖⁻¹) • y‖ ≤ r⁻¹ * ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hdiff : ‖x‖⁻¹ - ‖y‖⁻¹ = (‖y‖ - ‖x‖) / (‖x‖ * ‖y‖) := by
      field_simp
    rw [hdiff, abs_div, abs_of_pos (mul_pos hxpos hypos)]
    have hcancel : |‖y‖ - ‖x‖| / (‖x‖ * ‖y‖) * ‖y‖ = |‖y‖ - ‖x‖| / ‖x‖ := by
      field_simp
    rw [hcancel, div_eq_inv_mul]
    have htri : |‖y‖ - ‖x‖| ≤ ‖x - y‖ := by
      rw [abs_sub_comm]
      exact abs_norm_sub_norm_le x y
    calc ‖x‖⁻¹ * |‖y‖ - ‖x‖| ≤ r⁻¹ * |‖y‖ - ‖x‖| :=
          mul_le_mul_of_nonneg_right (inv_anti₀ hr hx) (abs_nonneg _)
      _ ≤ r⁻¹ * ‖x - y‖ :=
          mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hr.le)
  calc ‖‖x‖⁻¹ • (x - y) + (‖x‖⁻¹ - ‖y‖⁻¹) • y‖
      ≤ ‖‖x‖⁻¹ • (x - y)‖ + ‖(‖x‖⁻¹ - ‖y‖⁻¹) • y‖ := norm_add_le _ _
    _ ≤ r⁻¹ * ‖x - y‖ + r⁻¹ * ‖x - y‖ := add_le_add h1 h2
    _ = (2 / r) * ‖x - y‖ := by ring

private lemma cos_angle_eq_unit_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.cos (InnerProductGeometry.angle x y) = inner ℝ (‖x‖⁻¹ • x) (‖y‖⁻¹ • y) := by
  rw [InnerProductGeometry.cos_angle, real_inner_smul_left, real_inner_smul_right]
  have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hyn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  field_simp

private lemma abs_cos_angle_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℝ} (hr : 0 < r) {x₁ y₁ x₂ y₂ : E}
    (hx₁ : r ≤ ‖x₁‖) (hy₁ : r ≤ ‖y₁‖) (hx₂ : r ≤ ‖x₂‖) (hy₂ : r ≤ ‖y₂‖) :
    |Real.cos (InnerProductGeometry.angle x₁ y₁) -
      Real.cos (InnerProductGeometry.angle x₂ y₂)| ≤
      (2 / r) * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by
  have hx₁ne : x₁ ≠ 0 := norm_ne_zero_iff.mp (lt_of_lt_of_le hr hx₁).ne'
  have hy₁ne : y₁ ≠ 0 := norm_ne_zero_iff.mp (lt_of_lt_of_le hr hy₁).ne'
  have hx₂ne : x₂ ≠ 0 := norm_ne_zero_iff.mp (lt_of_lt_of_le hr hx₂).ne'
  have hy₂ne : y₂ ≠ 0 := norm_ne_zero_iff.mp (lt_of_lt_of_le hr hy₂).ne'
  rw [cos_angle_eq_unit_inner hx₁ne hy₁ne, cos_angle_eq_unit_inner hx₂ne hy₂ne]
  set u₁ := ‖x₁‖⁻¹ • x₁
  set v₁ := ‖y₁‖⁻¹ • y₁
  set u₂ := ‖x₂‖⁻¹ • x₂
  set v₂ := ‖y₂‖⁻¹ • y₂
  have hv₁ : ‖v₁‖ = 1 := by
    simp only [v₁, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (lt_of_lt_of_le hr hy₁))]
    exact inv_mul_cancel₀ (lt_of_lt_of_le hr hy₁).ne'
  have hu₂ : ‖u₂‖ = 1 := by
    simp only [u₂, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (lt_of_lt_of_le hr hx₂))]
    exact inv_mul_cancel₀ (lt_of_lt_of_le hr hx₂).ne'
  have hdecomp : inner ℝ u₁ v₁ - inner ℝ u₂ v₂ =
      inner ℝ (u₁ - u₂) v₁ + inner ℝ u₂ (v₁ - v₂) := by
    rw [inner_sub_left, inner_sub_right]
    ring
  rw [hdecomp]
  have ha : |inner ℝ (u₁ - u₂) v₁| ≤ ‖u₁ - u₂‖ := by
    simpa [hv₁] using abs_real_inner_le_norm (u₁ - u₂) v₁
  have hb : |inner ℝ u₂ (v₁ - v₂)| ≤ ‖v₁ - v₂‖ := by
    simpa [hu₂] using abs_real_inner_le_norm u₂ (v₁ - v₂)
  calc |inner ℝ (u₁ - u₂) v₁ + inner ℝ u₂ (v₁ - v₂)|
      ≤ |inner ℝ (u₁ - u₂) v₁| + |inner ℝ u₂ (v₁ - v₂)| := abs_add_le _ _
    _ ≤ ‖u₁ - u₂‖ + ‖v₁ - v₂‖ := add_le_add ha hb
    _ ≤ (2 / r) * ‖x₁ - x₂‖ + (2 / r) * ‖y₁ - y₂‖ :=
        add_le_add (norm_unit_sub_le hr hx₁ hx₂) (norm_unit_sub_le hr hy₁ hy₂)
    _ = (2 / r) * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_10687.main := by
  intro m _ r hr
  have hcos : UniformContinuousOn
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
        Real.cos (InnerProductGeometry.angle p.1 p.2)) (angleDomain m r) := by
    rw [Metric.uniformContinuousOn_iff]
    intro ε hε
    refine ⟨ε * r / 4, by positivity, ?_⟩
    intro p hp q hq hpq
    rw [Real.dist_eq]
    have h1 : ‖p.1 - q.1‖ < ε * r / 4 := by
      have hd : dist p.1 q.1 ≤ dist p q := le_max_left _ _
      rw [dist_eq_norm] at hd
      exact lt_of_le_of_lt hd hpq
    have h2 : ‖p.2 - q.2‖ < ε * r / 4 := by
      have hd : dist p.2 q.2 ≤ dist p q := le_max_right _ _
      rw [dist_eq_norm] at hd
      exact lt_of_le_of_lt hd hpq
    have hbound := abs_cos_angle_sub_le hr hp.1 hp.2 hq.1 hq.2
    have hsum : (2 / r) * (‖p.1 - q.1‖ + ‖p.2 - q.2‖) < ε := by
      have hlt : ‖p.1 - q.1‖ + ‖p.2 - q.2‖ < ε * r / 2 := by linarith
      have hmul := mul_lt_mul_of_pos_left hlt (show 0 < 2 / r by positivity)
      have hsimp : (2 / r) * (ε * r / 2) = ε := by field_simp
      linarith
    exact lt_of_le_of_lt hbound hsum
  refine ⟨hcos, ?_⟩
  have hsqrt : UniformContinuousOn (fun t : ℝ => Real.sqrt (1 - t ^ 2)) (Set.Icc (-1) 1) := by
    apply isCompact_Icc.uniformContinuousOn_of_continuous
    fun_prop
  have hmaps : Set.MapsTo
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
        Real.cos (InnerProductGeometry.angle p.1 p.2))
      (angleDomain m r) (Set.Icc (-1) 1) := by
    intro p _
    exact ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have hcomp := hsqrt.comp hcos hmaps
  refine hcomp.congr ?_
  intro p _
  dsimp only [Function.comp_apply]
  have hsin_nonneg : 0 ≤ Real.sin (InnerProductGeometry.angle p.1 p.2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi
      (InnerProductGeometry.angle_nonneg p.1 p.2)
      (InnerProductGeometry.angle_le_pi p.1 p.2)
  have hsq : Real.sin (InnerProductGeometry.angle p.1 p.2) ^ 2 =
      1 - Real.cos (InnerProductGeometry.angle p.1 p.2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (InnerProductGeometry.angle p.1 p.2)]
  rw [← hsq, Real.sqrt_sq hsin_nonneg]
