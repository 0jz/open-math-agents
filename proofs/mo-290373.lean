import OMAStatements.S_mo_290373
import Mathlib

namespace OMA.W235

theorem pt (M u v : ℝ) (hu0 : 0 ≤ u) (_hv0 : 0 ≤ v) (hu : u ≤ M) (_hv : v ≤ M) (_hM : 1 ≤ M)
    (huv : v < 1) (hu1 : 1 < u) : -2 * (u ^ 2 - 1) * (v ^ 2 - 1) ≤ 4 * M * (u - v) := by
  have h1 : (u ^ 2 - 1) * (1 - v ^ 2) ≤ (u ^ 2 - 1) := by
    have : 0 ≤ (u ^ 2 - 1) * v ^ 2 := mul_nonneg (by nlinarith) (sq_nonneg v)
    nlinarith
  have h2 : u ^ 2 - 1 ≤ (u - v) * (2 * M) := by
    have : (u - 1) * (u + 1) ≤ (u - v) * (2 * M) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    nlinarith
  nlinarith

theorem pt2 (M f g : ℝ) (hf : |f| ≤ M) (hg : |g| ≤ M) (hM : 1 ≤ M) :
    -2 * (f ^ 2 - 1) * (g ^ 2 - 1) ≤ 4 * M * |f + g| := by
  have hfg1 : |f| - |g| ≤ |f + g| := by
    have := abs_sub_abs_le_abs_sub f (-g)
    simpa using this
  have hfg2 : |g| - |f| ≤ |f + g| := by
    have := abs_sub_abs_le_abs_sub g (-f)
    rw [abs_neg, sub_neg_eq_add, add_comm] at this
    exact this
  have ef : f ^ 2 = |f| ^ 2 := (sq_abs f).symm
  have eg : g ^ 2 = |g| ^ 2 := (sq_abs g).symm
  rw [ef, eg]
  have a0 : 0 ≤ |f + g| := abs_nonneg _
  have af := abs_nonneg f
  have ag := abs_nonneg g
  by_cases c1 : 1 < |f|
  · by_cases c2 : |g| < 1
    · have := pt M |f| |g| af ag hf hg hM c2 c1
      nlinarith
    · have : 0 ≤ (|f| ^ 2 - 1) * (|g| ^ 2 - 1) := mul_nonneg (by nlinarith) (by nlinarith)
      nlinarith
  · by_cases c2 : 1 < |g|
    · by_cases c3 : |f| < 1
      · have := pt M |g| |f| ag af hg hf hM c3 c2
        nlinarith
      · have : |f| = 1 := le_antisymm (not_lt.mp c1) (not_lt.mp c3)
        rw [this]; nlinarith
    · have : 0 ≤ (1 - |f| ^ 2) * (1 - |g| ^ 2) := mul_nonneg (by nlinarith) (by nlinarith)
      nlinarith

theorem aux {α : Type*} [MeasurableSpace α]
    (μ : MeasureTheory.Measure α) [MeasureTheory.IsProbabilityMeasure μ]
    (f g : α → ℝ) (M θ : ℝ)
    (hM : 0 < M) (hθ0 : 0 ≤ θ) (hθ : θ < 1) (hfm : Measurable f) (hgm : Measurable g)
    (hf : ∀ x, |f x| ≤ M) (hg : ∀ x, |g x| ≤ M)
    (hf2 : (∫ x, f x ^ 2 ∂μ) = 1) (hg2 : (∫ x, g x ^ 2 ∂μ) = 1)
    (hfg : (∫ x, (f x * g x)^2 ∂μ) ≤ θ) :
    ((1-θ)/(4*M^2)) * ((∫ x, |f x| ∂μ) + (∫ x, |g x| ∂μ)) ≤ ∫ x, |f x + g x| ∂μ := by
  have bdd : ∀ (h : α → ℝ) (C : ℝ), Measurable h → (∀ x, |h x| ≤ C) →
      MeasureTheory.Integrable h μ := by
    intro h C hm hb
    exact MeasureTheory.Integrable.of_bound hm.aestronglyMeasurable C
      (Filter.Eventually.of_forall (fun x => by rw [Real.norm_eq_abs]; exact hb x))
  have sqb : ∀ t : ℝ, |t| ≤ M → |t ^ 2| ≤ M ^ 2 := by
    intro t ht
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ht 2
  have If2 : MeasureTheory.Integrable (fun x => f x ^ 2) μ :=
    bdd _ (M ^ 2) (hfm.pow_const 2) (fun x => sqb _ (hf x))
  have Ig2 : MeasureTheory.Integrable (fun x => g x ^ 2) μ :=
    bdd _ (M ^ 2) (hgm.pow_const 2) (fun x => sqb _ (hg x))
  have Ifg : MeasureTheory.Integrable (fun x => (f x * g x) ^ 2) μ := by
    refine bdd _ (M ^ 2 * M ^ 2) ((hfm.mul hgm).pow_const 2) (fun x => ?_)
    rw [mul_pow, abs_mul]
    exact mul_le_mul (sqb _ (hf x)) (sqb _ (hg x)) (abs_nonneg _) (by positivity)
  have Iaf : MeasureTheory.Integrable (fun x => |f x|) μ :=
    bdd _ M hfm.abs (fun x => by rw [abs_abs]; exact hf x)
  have Iag : MeasureTheory.Integrable (fun x => |g x|) μ :=
    bdd _ M hgm.abs (fun x => by rw [abs_abs]; exact hg x)
  have Is : MeasureTheory.Integrable (fun x => |f x + g x|) μ := by
    refine bdd _ (M + M) (hfm.add hgm).abs (fun x => ?_)
    rw [abs_abs]
    exact (abs_add_le _ _).trans (add_le_add (hf x) (hg x))
  -- M ≥ 1
  have hM1 : 1 ≤ M := by
    have h1 : (∫ x, f x ^ 2 ∂μ) ≤ ∫ _x, M ^ 2 ∂μ :=
      MeasureTheory.integral_mono If2 (MeasureTheory.integrable_const _)
        (fun x => (le_abs_self _).trans (sqb _ (hf x)))
    rw [hf2] at h1
    simp at h1
    rw [abs_of_pos hM] at h1
    exact h1
  -- ∫|f| ≤ 1
  have habs : ∀ (h : α → ℝ), MeasureTheory.Integrable (fun x => |h x|) μ →
      MeasureTheory.Integrable (fun x => h x ^ 2) μ → (∫ x, h x ^ 2 ∂μ) = 1 →
      (∫ x, |h x| ∂μ) ≤ 1 := by
    intro h i1 i2 e
    have h1 : (∫ x, |h x| ∂μ) ≤ ∫ x, (1 + h x ^ 2) / 2 ∂μ := by
      refine MeasureTheory.integral_mono i1 (((MeasureTheory.integrable_const _).add i2).div_const 2)
        (fun x => ?_)
      have : h x ^ 2 = |h x| ^ 2 := (sq_abs _).symm
      show |h x| ≤ (1 + h x ^ 2) / 2
      rw [this]
      nlinarith [sq_nonneg (|h x| - 1)]
    have h2 : (∫ x, (1 + h x ^ 2) / 2 ∂μ) = 1 := by
      rw [MeasureTheory.integral_div, MeasureTheory.integral_add (MeasureTheory.integrable_const _) i2, e]
      simp
    linarith
  have hf1 := habs f Iaf If2 hf2
  have hg1 := habs g Iag Ig2 hg2
  -- main integral inequality
  have Ih : MeasureTheory.Integrable
      (fun x => 2 * f x ^ 2 + 2 * g x ^ 2 - 2 * (f x * g x) ^ 2 - 2) μ :=
    (((If2.const_mul 2).add (Ig2.const_mul 2)).sub (Ifg.const_mul 2)).sub
      (MeasureTheory.integrable_const _)
  have hmain : (∫ x, (2 * f x ^ 2 + 2 * g x ^ 2 - 2 * (f x * g x) ^ 2 - 2) ∂μ)
      ≤ ∫ x, 4 * M * |f x + g x| ∂μ := by
    refine MeasureTheory.integral_mono Ih (Is.const_mul _) (fun x => ?_)
    have := pt2 M (f x) (g x) (hf x) (hg x) hM1
    show 2 * f x ^ 2 + 2 * g x ^ 2 - 2 * (f x * g x) ^ 2 - 2 ≤ 4 * M * |f x + g x|
    nlinarith
  have hL : (∫ x, (2 * f x ^ 2 + 2 * g x ^ 2 - 2 * (f x * g x) ^ 2 - 2) ∂μ)
      = 2 - 2 * ∫ x, (f x * g x) ^ 2 ∂μ := by
    have e1 : (∫ x, (2 * f x ^ 2 + 2 * g x ^ 2) ∂μ) = 4 := by
      rw [MeasureTheory.integral_add (f := fun x => 2 * f x ^ 2) (g := fun x => 2 * g x ^ 2)
        (If2.const_mul 2) (Ig2.const_mul 2),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hf2, hg2]
      norm_num
    have e2 : (∫ x, (2 * f x ^ 2 + 2 * g x ^ 2 - 2 * (f x * g x) ^ 2) ∂μ)
        = 4 - 2 * ∫ x, (f x * g x) ^ 2 ∂μ := by
      rw [MeasureTheory.integral_sub (f := fun x => 2 * f x ^ 2 + 2 * g x ^ 2)
        (g := fun x => 2 * (f x * g x) ^ 2)
        ((If2.const_mul 2).add (Ig2.const_mul 2)) (Ifg.const_mul 2), e1,
        MeasureTheory.integral_const_mul]
    rw [MeasureTheory.integral_sub (f := fun x => 2 * f x ^ 2 + 2 * g x ^ 2 - 2 * (f x * g x) ^ 2)
        (g := fun _ => (2 : ℝ))
        (((If2.const_mul 2).add (Ig2.const_mul 2)).sub (Ifg.const_mul 2))
        (MeasureTheory.integrable_const _), e2]
    simp
    ring
  rw [hL, MeasureTheory.integral_const_mul] at hmain
  set S := ∫ x, |f x + g x| ∂μ with hS
  have hS0 : 0 ≤ S := MeasureTheory.integral_nonneg (fun x => abs_nonneg _)
  have h1θ : 0 < 1 - θ := by linarith
  have hkey : (1 - θ) ≤ 2 * M * S := by linarith
  have hM2 : 0 < 4 * M ^ 2 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hM2]
  have hA0 : 0 ≤ ∫ x, |f x| ∂μ := MeasureTheory.integral_nonneg (fun x => abs_nonneg _)
  have hB0 : 0 ≤ ∫ x, |g x| ∂μ := MeasureTheory.integral_nonneg (fun x => abs_nonneg _)
  have s1 : (1 - θ) * ((∫ x, |f x| ∂μ) + ∫ x, |g x| ∂μ) ≤ (1 - θ) * 2 :=
    mul_le_mul_of_nonneg_left (by linarith) h1θ.le
  have s2 : (1 - θ) * 2 ≤ 4 * M * S := by linarith
  have s3 : 4 * M * S ≤ S * (4 * M ^ 2) := by
    have : M * S ≤ M ^ 2 * S := by
      apply mul_le_mul_of_nonneg_right _ hS0
      nlinarith
    linarith
  linarith

end OMA.W235

theorem OMA.solution : type_of% @OMA.S_mo_290373.main := by
  intro α _ μ _ f g M θ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  exact OMA.W235.aux μ f g M θ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
