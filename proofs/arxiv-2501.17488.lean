import OMAStatements.S_arxiv_2501_17488

open scoped InnerProductSpace
open OMA.S_arxiv_2501_17488

private lemma first_order_opt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D η : ℝ} (hη : 0 < η) {q v x y : E}
    (hx : x ∈ Metric.closedBall (0 : E) D) (hy : y ∈ Metric.closedBall (0 : E) D)
    (hmin : IsMinOn (objective η q v) (Metric.closedBall (0 : E) D) x) :
    ⟪q, x - y⟫_ℝ ≤ (1 / (2 * η)) * (‖y - v‖ ^ 2 - ‖y - x‖ ^ 2 - ‖x - v‖ ^ 2) := by
  have h1 : 0 ≤ ⟪q, y - x⟫_ℝ + (1 / η) * ⟪x - v, y - x⟫_ℝ := by
    by_contra hlt
    push_neg at hlt
    set δ : ℝ := -(⟪q, y - x⟫_ℝ + (1 / η) * ⟪x - v, y - x⟫_ℝ)
    have hδ : 0 < δ := by linarith
    set t : ℝ := min 1 (δ * η / (‖y - x‖ ^ 2 + 1))
    have ht_pos : 0 < t := lt_min zero_lt_one (by positivity)
    have ht_le1 : t ≤ 1 := min_le_left _ _
    have ht_le2 : t ≤ δ * η / (‖y - x‖ ^ 2 + 1) := min_le_right _ _
    have hz_mem : (1 - t) • x + t • y ∈ Metric.closedBall (0 : E) D :=
      (convex_closedBall (0 : E) D) hx hy (by linarith) ht_pos.le (by ring)
    have hz_eq : (1 - t) • x + t • y = x + t • (y - x) := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hle : objective η q v x ≤ objective η q v (x + t • (y - x)) := by
      rw [← hz_eq]
      exact hmin hz_mem
    dsimp only [objective] at hle
    have hinner : ⟪q, x + t • (y - x)⟫_ℝ = ⟪q, x⟫_ℝ + t * ⟪q, y - x⟫_ℝ := by
      rw [inner_add_right, inner_smul_right]
    have hnorm : ‖x + t • (y - x) - v‖ ^ 2 =
        ‖x - v‖ ^ 2 + 2 * t * ⟪x - v, y - x⟫_ℝ + t ^ 2 * ‖y - x‖ ^ 2 := by
      have hsub : x + t • (y - x) - v = (x - v) + t • (y - x) := by abel
      rw [hsub, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le]
      ring
    rw [hinner, hnorm] at hle
    have hquad : 0 ≤ t * (⟪q, y - x⟫_ℝ + (1 / η) * ⟪x - v, y - x⟫_ℝ + (t / (2 * η)) * ‖y - x‖ ^ 2) := by
      have hdiff :
          (⟪q, x⟫_ℝ + t * ⟪q, y - x⟫_ℝ +
            1 / (2 * η) * (‖x - v‖ ^ 2 + 2 * t * ⟪x - v, y - x⟫_ℝ + t ^ 2 * ‖y - x‖ ^ 2)) -
          (⟪q, x⟫_ℝ + 1 / (2 * η) * ‖x - v‖ ^ 2) =
          t * (⟪q, y - x⟫_ℝ + (1 / η) * ⟪x - v, y - x⟫_ℝ + (t / (2 * η)) * ‖y - x‖ ^ 2) := by
        field_simp [hη.ne']
        ring
      linarith
    have hfac : 0 ≤ ⟪q, y - x⟫_ℝ + (1 / η) * ⟪x - v, y - x⟫_ℝ + (t / (2 * η)) * ‖y - x‖ ^ 2 :=
      nonneg_of_mul_nonneg_right hquad ht_pos
    have hterm : (t / (2 * η)) * ‖y - x‖ ^ 2 ≤ δ / 2 := by
      have h1' : t * ‖y - x‖ ^ 2 ≤ δ * η := by
        calc
          t * ‖y - x‖ ^ 2 ≤ (δ * η / (‖y - x‖ ^ 2 + 1)) * ‖y - x‖ ^ 2 :=
            mul_le_mul_of_nonneg_right ht_le2 (sq_nonneg _)
          _ ≤ (δ * η / (‖y - x‖ ^ 2 + 1)) * (‖y - x‖ ^ 2 + 1) := by
            gcongr; linarith
          _ = δ * η := div_mul_cancel₀ _ (by positivity)
      have h2' : (t / (2 * η)) * ‖y - x‖ ^ 2 = (t * ‖y - x‖ ^ 2) / (2 * η) := by ring
      rw [h2', div_le_iff₀ (by positivity : (0 : ℝ) < 2 * η)]
      linarith
    linarith
  have hpol : ‖y - v‖ ^ 2 - ‖y - x‖ ^ 2 - ‖x - v‖ ^ 2 = 2 * ⟪x - v, y - x⟫_ℝ := by
    have hsub : y - v = (x - v) + (y - x) := by abel
    rw [hsub, norm_add_sq_real]
    ring
  have hneg : ⟪q, y - x⟫_ℝ = -⟪q, x - y⟫_ℝ := by
    rw [← inner_neg_right, neg_sub]
  rw [hpol]
  rw [hneg] at h1
  have : 1 / (2 * η) * (2 * ⟪x - v, y - x⟫_ℝ) = (1 / η) * ⟪x - v, y - x⟫_ℝ := by
    field_simp [hη.ne']
  linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_17488.main := by
  intro d D η hη g h v Δ w u X hΔ hw hu hminΔ hminw
  have hopt1 := first_order_opt hη hΔ hw hminΔ
  have hopt2 := first_order_opt hη hw hu hminw
  have hnorm_sym : ‖w - Δ‖ = ‖Δ - w‖ := norm_sub_rev w Δ
  rw [hnorm_sym] at hopt1
  have hcs : ⟪g - h, Δ - w⟫_ℝ ≤ η * ‖h - g‖ ^ 2 + (1 / (4 * η)) * ‖Δ - w‖ ^ 2 := by
    have h1 : ⟪g - h, Δ - w⟫_ℝ ≤ ‖g - h‖ * ‖Δ - w‖ := real_inner_le_norm (g - h) (Δ - w)
    have h2 : ‖g - h‖ = ‖h - g‖ := norm_sub_rev g h
    rw [h2] at h1
    have hsq : 0 ≤ (2 * η * ‖h - g‖ - ‖Δ - w‖) ^ 2 := sq_nonneg _
    have h3 : ‖h - g‖ * ‖Δ - w‖ ≤ η * ‖h - g‖ ^ 2 + (1 / (4 * η)) * ‖Δ - w‖ ^ 2 := by
      have h4 : 4 * η * (‖h - g‖ * ‖Δ - w‖) ≤ 4 * η * (η * ‖h - g‖ ^ 2 + (1 / (4 * η)) * ‖Δ - w‖ ^ 2) := by
        have : 4 * η * (η * ‖h - g‖ ^ 2 + (1 / (4 * η)) * ‖Δ - w‖ ^ 2) =
            4 * η ^ 2 * ‖h - g‖ ^ 2 + ‖Δ - w‖ ^ 2 := by field_simp [hη.ne']
        rw [this]
        nlinarith
      exact le_of_mul_le_mul_left h4 (by positivity : (0 : ℝ) < 4 * η)
    exact h1.trans h3
  have hsplit : ⟪g, Δ - u⟫_ℝ = ⟪g - h, Δ - w⟫_ℝ + ⟪h, Δ - w⟫_ℝ + ⟪g, w - u⟫_ℝ := by
    have h1 : Δ - u = (Δ - w) + (w - u) := by abel
    rw [h1, inner_add_right, inner_sub_left]
    ring
  rw [hsplit]
  have halg :
      (1 / (2 * η)) * (‖w - v‖ ^ 2 - ‖Δ - w‖ ^ 2 - ‖Δ - v‖ ^ 2) +
      (1 / (2 * η)) * (‖u - v‖ ^ 2 - ‖u - w‖ ^ 2 - ‖w - v‖ ^ 2) +
      (η * ‖h - g‖ ^ 2 + (1 / (4 * η)) * ‖Δ - w‖ ^ 2) =
      (1 / (2 * η)) * ‖u - v‖ ^ 2 - (1 / (2 * η)) * ‖u - w‖ ^ 2 +
      η * ‖h - g‖ ^ 2 - (1 / (2 * η)) * ‖Δ - v‖ ^ 2 -
      (1 / (4 * η)) * ‖Δ - w‖ ^ 2 := by ring
  linarith
