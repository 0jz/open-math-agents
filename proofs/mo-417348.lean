import OMAStatements.S_mo_417348
import Mathlib

open MeasureTheory OMA.S_mo_417348

private lemma integrable_gauss_space :
    Integrable (fun u : Space => Real.exp (-(∑ i : Fin 3, (u i) ^ 2))) volume := by
  have h1 : Integrable (fun x : ℝ => Real.exp (-(1 : ℝ) * x ^ 2)) volume :=
    integrable_exp_neg_mul_sq zero_lt_one
  have hprod : Integrable (fun u : Space => ∏ i : Fin 3, Real.exp (-(1 : ℝ) * (u i) ^ 2))
      (Measure.pi fun _ : Fin 3 => (volume : Measure ℝ)) :=
    MeasureTheory.Integrable.fintype_prod
      (f := fun (_ : Fin 3) (x : ℝ) => Real.exp (-(1 : ℝ) * x ^ 2)) (fun _ => h1)
  have hprod' : Integrable (fun u : Space => ∏ i : Fin 3, Real.exp (-(1 : ℝ) * (u i) ^ 2)) volume :=
    hprod
  refine hprod'.congr (Filter.Eventually.of_forall fun u => ?_)
  simp [← Real.exp_sum, Finset.sum_neg_distrib]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_417348.main) := by
  intro hmain
  let k : Space → Space → ℝ := fun x t => Real.exp (-(∑ i : Fin 3, (x i - t i) ^ 2))
  let v : Space → Space := fun _ => Pi.single 0 1
  have hk_pos : ∀ x t, 0 < k x t := fun x t => Real.exp_pos _
  obtain ⟨F, hF⟩ := hmain k v hk_pos
  let f₁ : Space → ℝ := fun _ => 2
  let f₂ : Space → ℝ := fun u => 2 + Real.arctan (u 0)
  have hf₁_smooth : ContDiff ℝ ⊤ f₁ := contDiff_const
  have hf₂_smooth : ContDiff ℝ ⊤ f₂ :=
    contDiff_const.add (Real.contDiff_arctan.comp (contDiff_apply ℝ ℝ 0))
  have hf₁_pos : ∀ x, 0 < f₁ x := fun _ => by norm_num
  have hf₂_pos : ∀ x, 0 < f₂ x := fun x => by
    have h1 : -(Real.pi / 2) < Real.arctan (x 0) := Real.neg_pi_div_two_lt_arctan (x 0)
    have h2 : Real.pi < 4 := Real.pi_lt_four
    dsimp only [f₂]
    linarith
  have hdir₁ : ∀ x, direction v f₁ x = 0 := fun x => by
    unfold direction f₁
    exact deriv_const 0 2
  have hdir₂ : ∀ x, direction v f₂ x = (1 + (x 0) ^ 2)⁻¹ := fun x => by
    unfold direction f₂ v
    have hlin : HasDerivAt (fun s : ℝ => x 0 + s) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 0)
    have harc : HasDerivAt (fun s : ℝ => 2 + Real.arctan (x 0 + s))
        (1 / (1 + (x 0 + 0) ^ 2) * 1) 0 := by
      exact ((Real.hasDerivAt_arctan (x 0 + 0)).comp 0 hlin).const_add 2
    have hfun : (fun s : ℝ => 2 + Real.arctan ((x + s • (Pi.single 0 1 : Space)) 0)) =
        (fun s : ℝ => 2 + Real.arctan (x 0 + s)) := by
      ext s
      simp
    rw [hfun, harc.deriv]
    simp
  have hsubst : ∀ (g : Space → ℝ) (x : Space),
      Integrable (fun u : Space => Real.exp (-(∑ i : Fin 3, (u i) ^ 2)) * g u) volume →
      Integrable (fun t : Space => k x t * g (x - t)) volume := by
    intro g x hg
    have h1 := hg.comp_sub_left x
    simpa [k, Pi.sub_apply] using h1
  have hgauss : Integrable (fun u : Space => Real.exp (-(∑ i : Fin 3, (u i) ^ 2))) volume :=
    integrable_gauss_space
  have hint_f₁ : ∀ x, Integrable (fun t => k x t * f₁ (x - t)) := fun x =>
    hsubst f₁ x (by simpa [f₁, mul_comm] using hgauss.const_mul 2)
  have hint_f₂ : ∀ x, Integrable (fun t => k x t * f₂ (x - t)) := by
    intro x
    refine hsubst f₂ x ?_
    have hbound : ∀ u : Space, ‖Real.exp (-(∑ i : Fin 3, (u i) ^ 2)) * f₂ u‖ ≤
        4 * Real.exp (-(∑ i : Fin 3, (u i) ^ 2)) := by
      intro u
      have hpos : 0 < f₂ u := hf₂_pos u
      have hle : f₂ u ≤ 4 := by
        have h1 : Real.arctan (u 0) < Real.pi / 2 := Real.arctan_lt_pi_div_two (u 0)
        have h2 : Real.pi < 4 := Real.pi_lt_four
        dsimp only [f₂]
        linarith
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hpos.le)]
      calc Real.exp (-(∑ i : Fin 3, (u i) ^ 2)) * f₂ u
          ≤ Real.exp (-(∑ i : Fin 3, (u i) ^ 2)) * 4 :=
            mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
        _ = 4 * Real.exp (-(∑ i : Fin 3, (u i) ^ 2)) := mul_comm _ _
    have hcont : Continuous (fun u : Space => Real.exp (-(∑ i : Fin 3, (u i) ^ 2)) * f₂ u) := by
      refine Continuous.mul ?_ hf₂_smooth.continuous
      fun_prop
    exact (hgauss.const_mul 4).mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall hbound)
  have hint_d₁ : ∀ x, Integrable (fun t => k x t * direction v f₁ (x - t)) := fun x => by
    simp [hdir₁]
  have hint_d₂ : ∀ x, Integrable (fun t => k x t * direction v f₂ (x - t)) := by
    intro x
    refine hsubst (direction v f₂) x ?_
    have hbound : ∀ u : Space,
        ‖Real.exp (-(∑ i : Fin 3, (u i) ^ 2)) * direction v f₂ u‖ ≤
        Real.exp (-(∑ i : Fin 3, (u i) ^ 2)) := by
      intro u
      rw [hdir₂ u]
      have hpos : 0 < (1 + (u 0) ^ 2)⁻¹ := by positivity
      have hle : (1 + (u 0) ^ 2)⁻¹ ≤ 1 := by
        rw [inv_le_one₀ (by positivity)]
        linarith [sq_nonneg (u 0)]
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hpos.le)]
      calc Real.exp (-(∑ i : Fin 3, (u i) ^ 2)) * (1 + (u 0) ^ 2)⁻¹
          ≤ Real.exp (-(∑ i : Fin 3, (u i) ^ 2)) * 1 :=
            mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
        _ = Real.exp (-(∑ i : Fin 3, (u i) ^ 2)) := mul_one _
    have hcont : Continuous (fun u : Space =>
        Real.exp (-(∑ i : Fin 3, (u i) ^ 2)) * direction v f₂ u) := by
      simp_rw [hdir₂]
      refine Continuous.mul (by fun_prop) ?_
      refine Continuous.inv₀ (by fun_prop) fun u => by positivity
    exact hgauss.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall hbound)
  have htr_eq : transform k f₁ = transform k f₂ := by
    ext x
    unfold transform
    have hsub1 : (∫ t : Space, k x t * f₁ (x - t)) =
        ∫ u : Space, Real.exp (-(∑ i : Fin 3, (u i) ^ 2)) * f₁ u := by
      simpa [k, Pi.sub_apply] using
        (MeasureTheory.integral_sub_left_eq_self
          (fun u : Space => Real.exp (-(∑ i : Fin 3, (u i) ^ 2)) * f₁ u) volume x)
    have hsub2 : (∫ t : Space, k x t * f₂ (x - t)) =
        ∫ u : Space, Real.exp (-(∑ i : Fin 3, (u i) ^ 2)) * f₂ u := by
      simpa [k, Pi.sub_apply] using
        (MeasureTheory.integral_sub_left_eq_self
          (fun u : Space => Real.exp (-(∑ i : Fin 3, (u i) ^ 2)) * f₂ u) volume x)
    rw [hsub1, hsub2]
    have hodd_int : Integrable (fun u : Space =>
        Real.exp (-(∑ i : Fin 3, (u i) ^ 2)) * Real.arctan (u 0)) volume := by
      have hdiff := (hint_f₂ 0).sub (hint_f₁ 0)
      have hsub := hdiff.comp_neg
      refine hsub.congr (Filter.Eventually.of_forall fun u => ?_)
      simp [k, f₁, f₂, mul_add]
    have hodd_zero : (∫ u : Space, Real.exp (-(∑ i : Fin 3, (u i) ^ 2)) * Real.arctan (u 0)) = 0 := by
      have hneg := MeasureTheory.integral_neg_eq_self
        (fun u : Space => Real.exp (-(∑ i : Fin 3, (u i) ^ 2)) * Real.arctan (u 0)) volume
      have hneg' : (∫ u : Space, Real.exp (-(∑ i : Fin 3, ((-u) i) ^ 2)) * Real.arctan ((-u) 0)) =
          -(∫ u : Space, Real.exp (-(∑ i : Fin 3, (u i) ^ 2)) * Real.arctan (u 0)) := by
        simp [Real.arctan_neg, mul_neg, integral_neg]
      linarith
    have hadd : (∫ u : Space, Real.exp (-(∑ i : Fin 3, (u i) ^ 2)) * f₂ u) =
        (∫ u : Space, Real.exp (-(∑ i : Fin 3, (u i) ^ 2)) * f₁ u) +
        (∫ u : Space, Real.exp (-(∑ i : Fin 3, (u i) ^ 2)) * Real.arctan (u 0)) := by
      have h1 : Integrable (fun u : Space => Real.exp (-(∑ i : Fin 3, (u i) ^ 2)) * f₁ u) volume := by
        simpa [f₁, mul_comm] using hgauss.const_mul 2
      rw [← integral_add h1 hodd_int]
      congr 1
      ext u
      simp [f₁, f₂, mul_add]
    linarith
  have h1 := hF f₁ hf₁_smooth hf₁_pos hint_f₁ hint_d₁
  have h2 := hF f₂ hf₂_smooth hf₂_pos hint_f₂ hint_d₂
  have heq : transform k (direction v f₁) 0 = transform k (direction v f₂) 0 := by
    have := congrFun (h1.symm.trans (congrArg F htr_eq) |>.trans h2) 0
    exact this
  have hzero : transform k (direction v f₁) 0 = 0 := by
    unfold transform
    simp [hdir₁]
  have hpos_int : 0 < transform k (direction v f₂) 0 := by
    unfold transform
    have hcont : Continuous (fun t : Space => k 0 t * direction v f₂ (0 - t)) := by
      simp_rw [hdir₂]
      refine Continuous.mul ?_ ?_
      · dsimp only [k]; fun_prop
      · refine Continuous.inv₀ (by fun_prop) fun t => by positivity
    have hnn : ∀ t : Space, 0 ≤ k 0 t * direction v f₂ (0 - t) := fun t => by
      rw [hdir₂]
      exact mul_nonneg (hk_pos 0 t).le (by positivity)
    have hne0 : k 0 0 * direction v f₂ (0 - 0) ≠ 0 := by
      rw [hdir₂]
      exact ne_of_gt (mul_pos (hk_pos 0 0) (by positivity))
    exact MeasureTheory.integral_pos_of_integrable_nonneg_nonzero hcont (hint_d₂ 0) hnn hne0
  linarith
