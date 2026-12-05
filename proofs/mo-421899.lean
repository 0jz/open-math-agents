import OMAStatements.S_mo_421899
import Mathlib

open MeasureTheory

/-- Schwartz decay of `f` and of its derivative with the weight `(1 + ‖x‖) ^ (n + 1)`. -/
theorem OMA.aux421899_decay (n : ℕ) (f : SchwartzMap (EuclideanSpace ℝ (Fin (n + 1))) ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ (∀ x, ‖f x‖ ≤ K * ((1 + ‖x‖) ^ (n + 1))⁻¹) ∧
      (∀ x, ‖fderiv ℝ f x‖ ≤ K * ((1 + ‖x‖) ^ (n + 1))⁻¹) := by
  refine ⟨(2 : ℝ) ^ (n + 1) *
    ((Finset.Iic (n + 1, 1)).sup (fun m : ℕ × ℕ => SchwartzMap.seminorm ℝ m.1 m.2)) f,
    mul_nonneg (by positivity) (apply_nonneg _ _), ?_, ?_⟩
  · intro x
    have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (n + 1, 1))
      (k := n + 1) (n := 0) le_rfl (Nat.zero_le _) f x
    rw [norm_iteratedFDeriv_zero] at h
    have hpos : 0 < (1 + ‖x‖) ^ (n + 1) := by positivity
    rw [← div_eq_mul_inv, le_div_iff₀ hpos]
    simpa [mul_comm] using h
  · intro x
    have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (n + 1, 1))
      (k := n + 1) (n := 1) le_rfl le_rfl f x
    rw [norm_iteratedFDeriv_one] at h
    have hpos : 0 < (1 + ‖x‖) ^ (n + 1) := by positivity
    rw [← div_eq_mul_inv, le_div_iff₀ hpos]
    simpa [mul_comm] using h

/-- The weight is integrable on `ℝ^n`. -/
theorem OMA.aux421899_weight (n : ℕ) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) => ((1 + ‖y‖) ^ (n + 1))⁻¹) := by
  have h := integrable_one_add_norm (E := EuclideanSpace ℝ (Fin n)) (μ := volume)
    (r := ((n + 1 : ℕ) : ℝ)) (by simp)
  refine h.congr (Filter.Eventually.of_forall fun y => ?_)
  have hpos : (0 : ℝ) ≤ 1 + ‖y‖ := by positivity
  show (1 + ‖y‖) ^ (-((n + 1 : ℕ) : ℝ)) = ((1 + ‖y‖) ^ (n + 1))⁻¹
  rw [Real.rpow_neg hpos, Real.rpow_natCast]

/-- Pythagoras: the point `s • w + ι y` is at least as far from the origin as `y`. -/
theorem OMA.aux421899_pyth (n : ℕ) (w : EuclideanSpace ℝ (Fin (n + 1)))
    (ι : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (hι : ∀ y, inner ℝ (ι y) w = 0) (s : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    ‖y‖ ≤ ‖s • w + ι y‖ := by
  have h0 : inner ℝ (s • w) (ι y) = 0 := by
    rw [real_inner_smul_left, real_inner_comm, hι y, mul_zero]
  have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_real h0
  rw [ι.norm_map y] at h1
  refine (mul_self_le_mul_self_iff (norm_nonneg _) (norm_nonneg _)).2 ?_
  rw [h1]
  nlinarith [mul_self_nonneg ‖s • w‖]

/-- Monotonicity of the weight. -/
theorem OMA.aux421899_mono (n : ℕ) (K a c : ℝ) (hK : 0 ≤ K) (ha : 0 ≤ a) (hac : a ≤ c) :
    K * ((1 + c) ^ (n + 1))⁻¹ ≤ K * ((1 + a) ^ (n + 1))⁻¹ := by
  have h1 : (1 + a) ^ (n + 1) ≤ (1 + c) ^ (n + 1) :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have h2 : (0 : ℝ) < (1 + a) ^ (n + 1) := by positivity
  exact mul_le_mul_of_nonneg_left (inv_anti₀ h2 h1) hK

theorem OMA.solution : type_of% @OMA.S_mo_421899.main := by
  intro n f
  obtain ⟨K, hK0, hKf, hKd⟩ := OMA.aux421899_decay n f
  have hWint : Integrable
      (fun y : EuclideanSpace ℝ (Fin n) => K * ((1 + ‖y‖) ^ (n + 1))⁻¹) :=
    (OMA.aux421899_weight n).const_mul K
  have hI0 : 0 ≤ ∫ y : EuclideanSpace ℝ (Fin n), K * ((1 + ‖y‖) ^ (n + 1))⁻¹ :=
    integral_nonneg fun y => mul_nonneg hK0 (by positivity)
  -- pointwise bound for the integrand
  have hpt : ∀ (w : EuclideanSpace ℝ (Fin (n + 1)))
      (ι : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))),
      (∀ y, inner ℝ (ι y) w = 0) → ∀ (b : ℝ) (y : EuclideanSpace ℝ (Fin n)),
      ‖f (b • w + ι y)‖ ≤ K * ((1 + ‖y‖) ^ (n + 1))⁻¹ := by
    intro w ι hι b y
    exact (hKf _).trans (OMA.aux421899_mono n K _ _ hK0 (norm_nonneg _)
      (OMA.aux421899_pyth n w ι hι b y))
  -- pointwise bound for the derivative along the line
  have hptd : ∀ (w : EuclideanSpace ℝ (Fin (n + 1)))
      (ι : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))),
      (∀ y, inner ℝ (ι y) w = 0) → ∀ (b : ℝ) (y : EuclideanSpace ℝ (Fin n)),
      ‖fderiv ℝ f (b • w + ι y)‖ ≤ K * ((1 + ‖y‖) ^ (n + 1))⁻¹ := by
    intro w ι hι b y
    exact (hKd _).trans (OMA.aux421899_mono n K _ _ hK0 (norm_nonneg _)
      (OMA.aux421899_pyth n w ι hι b y))
  -- integrability of the integrand
  have hint : ∀ (w : EuclideanSpace ℝ (Fin (n + 1)))
      (ι : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))),
      (∀ y, inner ℝ (ι y) w = 0) → ∀ (b : ℝ),
      Integrable (fun y : EuclideanSpace ℝ (Fin n) => f (b • w + ι y)) := by
    intro w ι hι b
    refine hWint.mono' ?_ (Filter.Eventually.of_forall fun y => hpt w ι hι b y)
    exact (f.continuous.comp (continuous_const.add ι.continuous)).aestronglyMeasurable
  refine ⟨⟨∫ y : EuclideanSpace ℝ (Fin n), K * ((1 + ‖y‖) ^ (n + 1))⁻¹, ?_⟩,
    ⟨1, (∫ y : EuclideanSpace ℝ (Fin n), K * ((1 + ‖y‖) ^ (n + 1))⁻¹) + 1, one_pos,
      by linarith, ?_⟩⟩
  · intro w hw ι hι b
    unfold OMA.S_mo_421899.radonTransform
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le hWint
      (Filter.Eventually.of_forall fun y => hpt w ι hι b y)
  · intro w hw ι hι b b'
    unfold OMA.S_mo_421899.radonTransform
    rw [Real.rpow_one, ← integral_sub (hint w ι hι b') (hint w ι hι b), ← Real.norm_eq_abs]
    have hmv : ∀ y : EuclideanSpace ℝ (Fin n),
        ‖f (b' • w + ι y) - f (b • w + ι y)‖ ≤ K * ((1 + ‖y‖) ^ (n + 1))⁻¹ * |b' - b| := by
      intro y
      have hconv : Convex ℝ (Set.range fun s : ℝ => s • w + ι y) := by
        rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ a c ha hc hac
        refine ⟨a * s + c * t, ?_⟩
        show (a * s + c * t) • w + ι y = a • (s • w + ι y) + c • (t • w + ι y)
        have h1 : ι y = (a + c) • ι y := by rw [hac, one_smul]
        calc (a * s + c * t) • w + ι y = (a * s + c * t) • w + (a + c) • ι y := by rw [← h1]
          _ = a • (s • w + ι y) + c • (t • w + ι y) := by module
      have h := hconv.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := f)
        (C := K * ((1 + ‖y‖) ^ (n + 1))⁻¹)
        (fun x _ => f.differentiableAt)
        (by rintro _ ⟨s, rfl⟩; exact hptd w ι hι s y)
        (Set.mem_range_self b) (Set.mem_range_self b')
      have h2 : (b' • w + ι y) - (b • w + ι y) = (b' - b) • w := by module
      have h3 : ‖(b' • w + ι y) - (b • w + ι y)‖ = |b' - b| := by
        rw [h2, norm_smul, hw, mul_one, Real.norm_eq_abs]
      rw [h3] at h
      exact h
    calc ‖∫ y : EuclideanSpace ℝ (Fin n), (f (b' • w + ι y) - f (b • w + ι y))‖
        ≤ ∫ y : EuclideanSpace ℝ (Fin n), K * ((1 + ‖y‖) ^ (n + 1))⁻¹ * |b' - b| :=
          norm_integral_le_of_norm_le (hWint.mul_const _) (Filter.Eventually.of_forall hmv)
      _ = (∫ y : EuclideanSpace ℝ (Fin n), K * ((1 + ‖y‖) ^ (n + 1))⁻¹) * |b' - b| :=
          integral_mul_const _ _
      _ ≤ ((∫ y : EuclideanSpace ℝ (Fin n), K * ((1 + ‖y‖) ^ (n + 1))⁻¹) + 1) * |b' - b| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
