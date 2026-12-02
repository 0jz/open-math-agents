import OMAStatements.S_mo_125500
import Mathlib

open OMA.S_mo_125500 Real MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_125500.main := by
  intro l hl
  set C : ℝ := 4 * √2 / (l * √π) * (1 / 2)
  have hpi_pos : 0 < π := Real.pi_pos
  have hC_pos : 0 < C := by
    dsimp only [C]
    positivity
  have hf_eq : ∀ x : ℝ,
      f l x = C * (x * exp (-2 * (x - l / 2) ^ 2) - x * exp (-2 * (x + l / 2) ^ 2)) := by
    intro x
    unfold f
    dsimp only [C]
    rw [Real.sinh_eq]
    have h1 : exp (-(1 / 2) * l ^ 2) * exp (2 * l * x) * exp (-2 * x ^ 2) =
        exp (-2 * (x - l / 2) ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    have h2 : exp (-(1 / 2) * l ^ 2) * exp (-(2 * l * x)) * exp (-2 * x ^ 2) =
        exp (-2 * (x + l / 2) ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    calc
      4 * √2 / (l * √π) * exp (-(1 / 2) * l ^ 2) *
          ((exp (2 * l * x) - exp (-(2 * l * x))) / 2) * x * exp (-2 * x ^ 2)
          = 4 * √2 / (l * √π) * (1 / 2) *
            (x * (exp (-(1 / 2) * l ^ 2) * exp (2 * l * x) * exp (-2 * x ^ 2)) -
             x * (exp (-(1 / 2) * l ^ 2) * exp (-(2 * l * x)) * exp (-2 * x ^ 2))) := by ring
      _ = 4 * √2 / (l * √π) * (1 / 2) *
            (x * exp (-2 * (x - l / 2) ^ 2) - x * exp (-2 * (x + l / 2) ^ 2)) := by
            rw [h1, h2]
  have hg_int_base : Integrable (fun y : ℝ => y * exp (-2 * y ^ 2)) volume := by
    simpa [pow_one] using integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (-1 : ℝ) < 1)
  have hexp_int_base : Integrable (fun y : ℝ => exp (-2 * y ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)
  have hshift_int : ∀ c : ℝ, Integrable (fun x : ℝ => x * exp (-2 * (x - c) ^ 2)) volume := by
    intro c
    have h1 : Integrable (fun y : ℝ => (y + c) * exp (-2 * y ^ 2)) volume := by
      have : (fun y : ℝ => (y + c) * exp (-2 * y ^ 2)) =
          fun y => y * exp (-2 * y ^ 2) + c * exp (-2 * y ^ 2) := by ext y; ring
      rw [this]
      exact hg_int_base.add (hexp_int_base.const_mul c)
    have hcomp := h1.comp_sub_right c
    simpa [sub_add_cancel] using hcomp
  have hf_int_all : Integrable (f l) volume := by
    have h1 := hshift_int (l / 2)
    have h2 : Integrable (fun x : ℝ => x * exp (-2 * (x + l / 2) ^ 2)) volume := by
      have := hshift_int (-(l / 2))
      simpa [sub_neg_eq_add] using this
    have hfun : f l = fun x =>
        C * (x * exp (-2 * (x - l / 2) ^ 2) - x * exp (-2 * (x + l / 2) ^ 2)) :=
      funext hf_eq
    rw [hfun]
    exact (h1.sub h2).const_mul C
  refine ⟨?_, hf_int_all.integrableOn, ?_⟩
  · intro x hx
    unfold f
    have hsinh : 0 ≤ sinh (2 * l * x) := Real.sinh_nonneg_iff.mpr (by positivity)
    positivity
  · have h1_int : Integrable (fun x : ℝ => x * exp (-2 * (x - l / 2) ^ 2)) volume :=
      hshift_int (l / 2)
    have h2_int : Integrable (fun x : ℝ => x * exp (-2 * (x + l / 2) ^ 2)) volume := by
      have := hshift_int (-(l / 2))
      simpa [sub_neg_eq_add] using this
    have hfun : f l = fun x =>
        C * (x * exp (-2 * (x - l / 2) ^ 2) - x * exp (-2 * (x + l / 2) ^ 2)) :=
      funext hf_eq
    rw [hfun, integral_const_mul, integral_sub h1_int.integrableOn h2_int.integrableOn]
    have hneg_Ioi : ∫ x in Set.Ioi (0 : ℝ), x * exp (-2 * (x + l / 2) ^ 2) =
        -(∫ u in Set.Iio (0 : ℝ), u * exp (-2 * (u - l / 2) ^ 2)) := by
      have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
      have hpre : Neg.neg ⁻¹' Set.Iio (0 : ℝ) = Set.Ioi (0 : ℝ) := by
        ext x; simp
      have heq := hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
        (fun u : ℝ => u * exp (-2 * (u - l / 2) ^ 2)) (Set.Iio (0 : ℝ))
      rw [hpre] at heq
      have hneg_arg : (fun x : ℝ => (-x) * exp (-2 * (-x - l / 2) ^ 2)) =
          fun x : ℝ => -(x * exp (-2 * (x + l / 2) ^ 2)) := by
        ext x
        have : (-x - l / 2) ^ 2 = (x + l / 2) ^ 2 := by ring
        rw [this]; ring
      change ∫ x in Set.Ioi (0 : ℝ), x * exp (-2 * (x + l / 2) ^ 2) =
        -(∫ u in Set.Iio (0 : ℝ), u * exp (-2 * (u - l / 2) ^ 2))
      rw [← heq]
      rw [hneg_arg, integral_neg, neg_neg]
    rw [hneg_Ioi, sub_neg_eq_add]
    have hunion : (∫ x in Set.Ioi (0 : ℝ), x * exp (-2 * (x - l / 2) ^ 2)) +
        (∫ x in Set.Iio (0 : ℝ), x * exp (-2 * (x - l / 2) ^ 2)) =
        ∫ x : ℝ, x * exp (-2 * (x - l / 2) ^ 2) := by
      rw [← setIntegral_union (Set.disjoint_left.mpr fun x hx1 hx2 => by
            simp only [Set.mem_Ioi, Set.mem_Iio] at hx1 hx2; linarith)
          measurableSet_Iio h1_int.integrableOn h1_int.integrableOn]
      have hae : (Set.Ioi (0 : ℝ) ∪ Set.Iio (0 : ℝ) : Set ℝ) =ᵐ[volume] (Set.univ : Set ℝ) := by
        rw [MeasureTheory.ae_eq_set]
        have h1 : (Set.Ioi (0 : ℝ) ∪ Set.Iio (0 : ℝ)) \ Set.univ = ∅ := by simp
        have h2 : (Set.univ : Set ℝ) \ (Set.Ioi (0 : ℝ) ∪ Set.Iio (0 : ℝ)) = ({0} : Set ℝ) := by
          ext x
          simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_union, Set.mem_Ioi,
            Set.mem_Iio, Set.mem_singleton_iff, not_or, not_lt]
          constructor
          · rintro ⟨h1, h2⟩; linarith
          · rintro rfl; exact ⟨le_rfl, le_rfl⟩
        rw [h1, h2, measure_empty, measure_singleton]
        exact ⟨rfl, rfl⟩
      rw [setIntegral_congr_set hae, Measure.restrict_univ]
    rw [hunion]
    have hshift_eq : ∫ x : ℝ, x * exp (-2 * (x - l / 2) ^ 2) =
        ∫ y : ℝ, (y + l / 2) * exp (-2 * y ^ 2) := by
      have h := integral_sub_right_eq_self (μ := volume)
        (fun y : ℝ => (y + l / 2) * exp (-2 * y ^ 2)) (l / 2)
      simpa [sub_add_cancel] using h
    rw [hshift_eq]
    have hsplit : (fun y : ℝ => (y + l / 2) * exp (-2 * y ^ 2)) =
        fun y => y * exp (-2 * y ^ 2) + (l / 2) * exp (-2 * y ^ 2) := by ext y; ring
    rw [hsplit, integral_add hg_int_base (hexp_int_base.const_mul (l / 2))]
    have hodd : ∫ y : ℝ, y * exp (-2 * y ^ 2) = 0 := by
      have hneg := integral_neg_eq_self (fun y : ℝ => y * exp (-2 * y ^ 2)) (volume : Measure ℝ)
      have hfun_neg : (fun y : ℝ => (-y) * exp (-2 * (-y) ^ 2)) =
          fun y : ℝ => -(y * exp (-2 * y ^ 2)) := by
        ext y; ring_nf
      rw [hfun_neg, integral_neg] at hneg
      linarith
    rw [hodd, zero_add, integral_const_mul, integral_gaussian (2 : ℝ)]
    dsimp only [C]
    rw [Real.sqrt_div hpi_pos.le]
    have hsq2 : √2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsqpi : √π ≠ 0 := (Real.sqrt_pos.mpr hpi_pos).ne'
    field_simp [hl.ne', hsq2, hsqpi]
    ring
