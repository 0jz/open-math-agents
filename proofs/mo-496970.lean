import OMAStatements.S_mo_496970
import Mathlib

open MeasureTheory

namespace Aux496970

lemma term_le (μ ν : ProbabilityMeasure ℝ) (t : ℝ) :
    ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ / Real.exp (2 * |t|) ≤ 2 := by
  have h1 : ‖charFun (μ : Measure ℝ) t‖ ≤ 1 := norm_charFun_le_one t
  have h2 : ‖charFun (ν : Measure ℝ) t‖ ≤ 1 := norm_charFun_le_one t
  have h3 : ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ ≤ 2 := by
    have := norm_sub_le (charFun (μ : Measure ℝ) t) (charFun (ν : Measure ℝ) t)
    linarith
  have h4 : 1 ≤ Real.exp (2 * |t|) := Real.one_le_exp (by positivity)
  rw [div_le_iff₀ (by positivity)]
  nlinarith [norm_nonneg (charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t)]

lemma bdd (μ ν : ProbabilityMeasure ℝ) :
    BddAbove (Set.range fun t : ℝ =>
      ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ / Real.exp (2 * |t|)) :=
  ⟨2, by
    rintro _ ⟨t, rfl⟩
    exact term_le μ ν t⟩

end Aux496970

theorem OMA.solution : type_of% @OMA.S_mo_496970.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro μ ν
    exact Real.iSup_nonneg (fun t => by positivity)
  · intro μ ν
    constructor
    · intro h
      apply ProbabilityMeasure.toMeasure_injective
      apply Measure.ext_of_charFun
      funext t
      have h1 := le_ciSup (Aux496970.bdd μ ν) t
      have h2 : ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ / Real.exp (2 * |t|) ≤ 0 :=
        h1.trans (le_of_eq h)
      rw [div_le_iff₀ (by positivity), zero_mul] at h2
      exact sub_eq_zero.mp (norm_le_zero_iff.mp h2)
    · intro h
      subst h
      simp [OMA.S_mo_496970.fourierDist]
  · intro μ ν
    unfold OMA.S_mo_496970.fourierDist
    congr 1
    funext t
    rw [norm_sub_rev]
  · intro μ ν ξ
    apply ciSup_le
    intro t
    have h1 := le_ciSup (Aux496970.bdd μ ν) t
    have h2 := le_ciSup (Aux496970.bdd ν ξ) t
    have h3 := norm_sub_le_norm_sub_add_norm_sub (charFun (μ : Measure ℝ) t)
      (charFun (ν : Measure ℝ) t) (charFun (ξ : Measure ℝ) t)
    have h4 : ‖charFun (μ : Measure ℝ) t - charFun (ξ : Measure ℝ) t‖ / Real.exp (2 * |t|) ≤
        ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ / Real.exp (2 * |t|) +
        ‖charFun (ν : Measure ℝ) t - charFun (ξ : Measure ℝ) t‖ / Real.exp (2 * |t|) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right h3 (by positivity)
    unfold OMA.S_mo_496970.fourierDist
    linarith
  · intro n C μ ν hn hC _ _ hT
    apply ciSup_le
    intro t
    have hd : DifferentiableOn ℂ (fun z : ℂ => Complex.exp (t * z * Complex.I))
        (Metric.ball 0 2) := by
      apply Differentiable.differentiableOn
      fun_prop
    have hb : ∀ z ∈ Metric.ball (0 : ℂ) 2,
        ‖(fun z : ℂ => Complex.exp (t * z * Complex.I)) z‖ ≤ Real.exp (2 * |t|) := by
      intro z hz
      have hz2 : ‖z‖ < 2 := by simpa using hz
      have hre : ((t : ℂ) * z * Complex.I).re = -(t * z.im) := by simp
      simp only [Complex.norm_exp, hre]
      apply Real.exp_le_exp.mpr
      have h1 : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
      have h2 : -(t * z.im) ≤ |t * z.im| := neg_le_abs _
      rw [abs_mul] at h2
      nlinarith [abs_nonneg t, abs_nonneg z.im]
    have h := hT _ _ hd hb
    rw [div_le_iff₀ (by positivity), charFun_apply_real, charFun_apply_real]
    exact h
