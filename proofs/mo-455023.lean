import OMAStatements.S_mo_455023

open MeasureTheory
open scoped FourierTransform ComplexConjugate Real

namespace OMA.P_mo_455023

noncomputable def F (y : ℝ) : ℝ := y ^ 2 / (1 + y ^ 2)

lemma F_nonneg : ∀ y ∈ Set.Ici (0 : ℝ), 0 ≤ F y := fun _ _ => by dsimp [F]; positivity

lemma F_mono : MonotoneOn F (Set.Ici 0) := by
  intro x hx y hy hxy
  dsimp [F]
  rw [← sub_nonneg, show y ^ 2 / (1 + y ^ 2) - x ^ 2 / (1 + x ^ 2) =
    (y - x) * (y + x) / ((1 + x ^ 2) * (1 + y ^ 2)) by field_simp; ring]
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr hxy) (add_nonneg hy hx)) (by positivity)

lemma F_c1 : ContDiffOn ℝ 1 F (Set.Ici 0) :=
  ((contDiff_id.pow 2).div (contDiff_const.add (contDiff_id.pow 2))
    (fun _ => by positivity)).contDiffOn

lemma F_lip : LipschitzOnWith 1 F (Set.Ici 0) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, F]
  rw [show x ^ 2 / (1 + x ^ 2) - y ^ 2 / (1 + y ^ 2) =
    (x - y) * ((x + y) / ((1 + x ^ 2) * (1 + y ^ 2))) by field_simp; ring, abs_mul]
  have h1 : 0 ≤ (x + y) / ((1 + x ^ 2) * (1 + y ^ 2)) := div_nonneg (add_nonneg hx0 hy0) (by positivity)
  have h2 : (x + y) / ((1 + x ^ 2) * (1 + y ^ 2)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [sq_nonneg (x - 1 / 2), sq_nonneg (y - 1 / 2), sq_nonneg (x * y)]
  rw [abs_of_nonneg h1]
  exact mul_le_of_le_one_right (abs_nonneg _) h2

noncomputable def e1 : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toLinearEquiv :=
    { toFun := fun x => (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ => x)
      invFun := fun v => v 0
      map_add' := fun _ _ => by ext i; simp
      map_smul' := fun _ _ => by ext i; simp
      left_inv := fun _ => by simp
      right_inv := fun v => by ext i; fin_cases i; simp }
  norm_map' := fun x => by simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

noncomputable abbrev I₁ : Set ℝ := Set.Icc (-1 / 2) (1 / 2)
noncomputable abbrev I₂ : Set ℝ := Set.Icc (5 / 6) (7 / 6)

lemma integrable_Icc_const (a b c : ℝ) : Integrable ((Set.Icc a b).indicator fun _ => c) :=
  (integrableOn_const (C := c) (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc

noncomputable def stepSum (c₁ c₂ x : ℝ) : ℝ :=
  I₁.indicator (fun _ => c₁) x + I₂.indicator (fun _ => c₂) x

lemma stepSum_integrable (c₁ c₂ : ℝ) : Integrable (stepSum c₁ c₂) :=
  (integrable_Icc_const _ _ c₁).add (integrable_Icc_const _ _ c₂)

lemma stepSum_nonneg {c₁ c₂ : ℝ} (hc1 : 0 ≤ c₁) (hc2 : 0 ≤ c₂) (x : ℝ) :
    0 ≤ stepSum c₁ c₂ x :=
  add_nonneg (Set.indicator_nonneg (fun _ _ => hc1) x) (Set.indicator_nonneg (fun _ _ => hc2) x)

lemma F_stepSum (c₁ c₂ x : ℝ) : F (stepSum c₁ c₂ x) = stepSum (F c₁) (F c₂) x := by
  have hF0 : F 0 = 0 := by norm_num [F]
  dsimp [stepSum]
  by_cases hx1 : x ∈ I₁
  · have hx2 : x ∉ I₂ := fun h => by dsimp [I₁, I₂] at hx1 h; linarith [hx1.2, h.1]
    simp [hx1, hx2]
  · by_cases hx2 : x ∈ I₂ <;> simp [hx1, hx2, hF0]

lemma fourier_indicator_Icc {a b : ℝ} (hab : a ≤ b) (c : ℝ) :
    𝓕 (fun x : ℝ => (Set.Icc a b).indicator (fun _ => (c : ℂ)) x) (1 / 2 : ℝ) =
      ((Complex.exp (-(π : ℂ) * Complex.I * b) -
        Complex.exp (-(π : ℂ) * Complex.I * a)) / (-(π : ℂ) * Complex.I)) * c := by
  rw [Real.fourier_eq']
  have hrewrite :
      (fun x : ℝ => Complex.exp (↑(-2 * π * inner ℝ x (1 / 2 : ℝ)) * Complex.I) •
        (Set.Icc a b).indicator (fun _ => (c : ℂ)) x) =
      (Set.Icc a b).indicator (fun x : ℝ => Complex.exp ((-(π : ℂ) * Complex.I) * x) * c) := by
    ext x
    have hinner : (-2 * π * inner ℝ x (1 / 2 : ℝ)) = -(π * x) := by simp [inner]; ring
    by_cases hx : x ∈ Set.Icc a b
    · simp only [Set.indicator_of_mem hx, smul_eq_mul, hinner]
      push_cast; ring_nf
    · simp [hx]
  rw [hrewrite, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_mul_const]
  have hc : (-(π : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  rw [integral_exp_mul_complex hc]

lemma fourier_stepSum (c₁ c₂ : ℝ) :
    𝓕 (fun x : ℝ => (stepSum c₁ c₂ x : ℂ)) (1 / 2 : ℝ) =
      (((2 * c₁ - c₂) / π : ℝ) : ℂ) := by
  have hi1 : Integrable (fun x : ℝ => I₁.indicator (fun _ => (c₁ : ℂ)) x) :=
    (integrableOn_const (C := (c₁ : ℂ)) (hs := measure_Icc_lt_top.ne)).integrable_indicator
      measurableSet_Icc
  have hi2 : Integrable (fun x : ℝ => I₂.indicator (fun _ => (c₂ : ℂ)) x) :=
    (integrableOn_const (C := (c₂ : ℂ)) (hs := measure_Icc_lt_top.ne)).integrable_indicator
      measurableSet_Icc
  have hstep : (fun x : ℝ => (stepSum c₁ c₂ x : ℂ)) = fun x =>
      I₁.indicator (fun _ => (c₁ : ℂ)) x + I₂.indicator (fun _ => (c₂ : ℂ)) x := by
    ext x
    dsimp [stepSum]
    by_cases hx1 : x ∈ I₁ <;> by_cases hx2 : x ∈ I₂ <;> simp [hx1, hx2]
  have hadd :
      𝓕 (fun x : ℝ => (stepSum c₁ c₂ x : ℂ)) (1 / 2 : ℝ) =
        𝓕 (fun x : ℝ => I₁.indicator (fun _ => (c₁ : ℂ)) x) (1 / 2 : ℝ) +
        𝓕 (fun x : ℝ => I₂.indicator (fun _ => (c₂ : ℂ)) x) (1 / 2 : ℝ) := by
    simp only [hstep, Real.fourier_eq, smul_add]
    exact integral_add ((Real.fourierIntegral_convergent_iff (1 / 2 : ℝ)).mpr hi1)
      ((Real.fourierIntegral_convergent_iff (1 / 2 : ℝ)).mpr hi2)
  rw [hadd]
  dsimp only [I₁, I₂]
  rw [fourier_indicator_Icc (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2),
    fourier_indicator_Icc (by norm_num : (5 / 6 : ℝ) ≤ 7 / 6)]
  have hexp1 : Complex.exp (-(π : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ)) = -Complex.I := by
    rw [show -(π : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) = ↑(-(π / 2)) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    simp
  have hexp2 : Complex.exp (-(π : ℂ) * Complex.I * ((-1 / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [show -(π : ℂ) * Complex.I * ((-1 / 2 : ℝ) : ℂ) = ↑(π / 2) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    simp
  have hexp3 : Complex.exp (-(π : ℂ) * Complex.I * ((7 / 6 : ℝ) : ℂ)) =
      -(Real.sqrt 3 / 2 : ℝ) + (1 / 2 : ℂ) * Complex.I := by
    rw [show -(π : ℂ) * Complex.I * ((7 / 6 : ℝ) : ℂ) = ↑(-(7 * π / 6)) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
      show (7 * π / 6 : ℝ) = π / 6 + π by ring, Real.cos_add_pi, Real.sin_add_pi,
      Real.cos_pi_div_six, Real.sin_pi_div_six]
    push_cast; ring
  have hexp4 : Complex.exp (-(π : ℂ) * Complex.I * ((5 / 6 : ℝ) : ℂ)) =
      -(Real.sqrt 3 / 2 : ℝ) - (1 / 2 : ℂ) * Complex.I := by
    rw [show -(π : ℂ) * Complex.I * ((5 / 6 : ℝ) : ℂ) = ↑(-(5 * π / 6)) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
      show (5 * π / 6 : ℝ) = π - π / 6 by ring, Real.cos_pi_sub, Real.sin_pi_sub,
      Real.cos_pi_div_six, Real.sin_pi_div_six]
    push_cast; ring
  rw [hexp1, hexp2, hexp3, hexp4]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi, Complex.I_ne_zero]
  ring

end OMA.P_mo_455023

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_455023.main) := by
  intro hmain
  let u : EuclideanSpace ℝ (Fin 1) → ℝ := OMA.P_mo_455023.stepSum (1 / 3) (3 / 5) ∘ OMA.P_mo_455023.e1.symm
  have hu_int : MeasureTheory.Integrable u :=
    (OMA.P_mo_455023.e1.symm.measurePreserving.integrable_comp_emb
      OMA.P_mo_455023.e1.symm.toHomeomorph.measurableEmbedding).mpr
      (OMA.P_mo_455023.stepSum_integrable _ _)
  have hFu_eq : (fun x => OMA.P_mo_455023.F (u x)) =
      OMA.P_mo_455023.stepSum (OMA.P_mo_455023.F (1 / 3)) (OMA.P_mo_455023.F (3 / 5)) ∘
        OMA.P_mo_455023.e1.symm := funext fun x => OMA.P_mo_455023.F_stepSum _ _ _
  have hFu_int : MeasureTheory.Integrable (fun x => OMA.P_mo_455023.F (u x)) := by
    rw [hFu_eq]
    exact (OMA.P_mo_455023.e1.symm.measurePreserving.integrable_comp_emb
      OMA.P_mo_455023.e1.symm.toHomeomorph.measurableEmbedding).mpr
      (OMA.P_mo_455023.stepSum_integrable _ _)
  have h := hmain 1 (by decide) OMA.P_mo_455023.F OMA.P_mo_455023.F_nonneg
    OMA.P_mo_455023.F_mono OMA.P_mo_455023.F_c1 1 OMA.P_mo_455023.F_lip (by norm_num [OMA.P_mo_455023.F])
    u hu_int (fun x => OMA.P_mo_455023.stepSum_nonneg (by norm_num) (by norm_num) _)
    hFu_int (OMA.P_mo_455023.e1 (1 / 2 : ℝ))
  have h1 : 𝓕 (fun x => (u x : ℂ)) (OMA.P_mo_455023.e1 (1 / 2 : ℝ)) =
      (((2 * (1 / 3 : ℝ) - (3 / 5 : ℝ)) / Real.pi : ℝ) : ℂ) := by
    rw [← Real.fourier_comp_linearIsometry OMA.P_mo_455023.e1 _ (1 / 2 : ℝ)]
    have hc : (fun x => (u x : ℂ)) ∘ OMA.P_mo_455023.e1 =
        fun x => (OMA.P_mo_455023.stepSum (1 / 3) (3 / 5) x : ℂ) := by
      ext x; dsimp [u]; rw [OMA.P_mo_455023.e1.symm_apply_apply]
    rw [hc]; exact OMA.P_mo_455023.fourier_stepSum _ _
  have h2 : 𝓕 (fun x => (OMA.P_mo_455023.F (u x) : ℂ)) (OMA.P_mo_455023.e1 (1 / 2 : ℝ)) =
      (((2 * OMA.P_mo_455023.F (1 / 3) - OMA.P_mo_455023.F (3 / 5)) / Real.pi : ℝ) : ℂ) := by
    rw [← Real.fourier_comp_linearIsometry OMA.P_mo_455023.e1 _ (1 / 2 : ℝ)]
    have hc : (fun x => (OMA.P_mo_455023.F (u x) : ℂ)) ∘ OMA.P_mo_455023.e1 =
        fun x => (OMA.P_mo_455023.stepSum (OMA.P_mo_455023.F (1 / 3))
          (OMA.P_mo_455023.F (3 / 5)) x : ℂ) := by
      ext x; dsimp [Function.comp, u]
      rw [OMA.P_mo_455023.e1.symm_apply_apply, OMA.P_mo_455023.F_stepSum]
    rw [hc]; exact OMA.P_mo_455023.fourier_stepSum _ _
  rw [h1, h2] at h
  simp only [Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re] at h
  have hnum : (2 * (1 / 3 : ℝ) - 3 / 5) *
      (2 * OMA.P_mo_455023.F (1 / 3) - OMA.P_mo_455023.F (3 / 5)) < 0 := by
    norm_num [OMA.P_mo_455023.F]
  have hneg : ((2 * (1 / 3 : ℝ) - 3 / 5) / Real.pi) *
      ((2 * OMA.P_mo_455023.F (1 / 3) - OMA.P_mo_455023.F (3 / 5)) / Real.pi) < 0 := by
    rw [div_mul_div_comm, ← sq]
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos Real.pi_pos)
  linarith
