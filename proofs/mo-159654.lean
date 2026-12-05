import OMAStatements.S_mo_159654
import Mathlib

namespace OMA159654

open MeasureTheory ProbabilityTheory Set

lemma meas_pdf (α β : ℝ) : Measurable (betaPDF α β) :=
  (measurable_betaPDFReal α β).ennreal_ofReal

lemma pdfReal_nonneg {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (x : ℝ) :
    0 ≤ betaPDFReal α β x := by
  unfold betaPDFReal
  split_ifs with h
  · have hb := beta_pos hα hβ
    have h1 : 0 ≤ x ^ (α - 1) := Real.rpow_nonneg h.1.le _
    have h2 : 0 ≤ (1 - x) ^ (β - 1) := Real.rpow_nonneg (by linarith [h.2]) _
    positivity
  · exact le_rfl

lemma integral_beta {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (g : ℝ → ℝ) :
    ∫ x, g x ∂betaMeasure α β = ∫ x, betaPDFReal α β x * g x := by
  unfold betaMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (meas_pdf α β)
    (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [betaPDF, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (pdfReal_nonneg hα hβ x)]

lemma ae_mem (α β : ℝ) : ∀ᵐ x ∂betaMeasure α β, x ∈ Ioo (0 : ℝ) 1 := by
  unfold betaMeasure
  rw [ae_withDensity_iff (meas_pdf α β)]
  refine Filter.Eventually.of_forall fun x hx => ?_
  by_contra h
  apply hx
  rw [betaPDF_eq, if_neg (by simpa [mem_Ioo] using h)]
  simp

lemma moment {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (n : ℕ) :
    ∫ x, (1 - x) ^ (n + 1) ∂betaMeasure α β =
      beta α (β + (n : ℝ) + 1) / beta α β := by
  have hβ' : 0 < β + (n : ℝ) + 1 := by positivity
  have hb := beta_pos hα hβ
  have hb' := beta_pos hα hβ'
  haveI := isProbabilityMeasureBeta hα hβ'
  have h1 : ∫ _x, (1 : ℝ) ∂betaMeasure α (β + (n : ℝ) + 1) = 1 := by simp
  rw [integral_beta hα hβ'] at h1
  rw [integral_beta hα hβ]
  have key : ∀ x : ℝ, betaPDFReal α β x * (1 - x) ^ (n + 1) =
      (beta α (β + (n : ℝ) + 1) / beta α β) *
        (betaPDFReal α (β + (n : ℝ) + 1) x * 1) := by
    intro x
    unfold betaPDFReal
    split_ifs with h
    · have hx : 0 < 1 - x := by linarith [h.2]
      have e : (1 - x) ^ (β + (n : ℝ) + 1 - 1) =
          (1 - x) ^ (β - 1) * (1 - x) ^ (n + 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hx]
        congr 1
        push_cast
        ring
      rw [e]
      field_simp
    · simp
  simp_rw [key]
  rw [integral_const_mul, h1, mul_one]

end OMA159654

open MeasureTheory ProbabilityTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_159654.main := by
  intro α β a hα hβ ha
  haveI := isProbabilityMeasureBeta hα hβ
  have hr0 : (0 : ℝ) ≤ 1 / (a + 1) := by positivity
  have hr1 : 1 / (a + 1) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hpt : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasSum (fun n : ℕ => ((1 - x) * (1 / (a + 1))) ^ (n + 1) / ((n : ℝ) + 1))
        (Real.log (a + 1) - Real.log (x + a)) := by
    intro x hx
    have hy : |(1 - x) * (1 / (a + 1))| < 1 := by
      rw [abs_of_nonneg (mul_nonneg (by linarith [hx.2]) hr0)]
      have : (1 - x) * (1 / (a + 1)) < 1 * 1 := by
        apply mul_lt_mul'' <;> linarith [hx.1, hx.2]
      linarith
    have hs := Real.hasSum_pow_div_log_of_abs_lt_one hy
    have e : 1 - (1 - x) * (1 / (a + 1)) = (x + a) / (a + 1) := by
      field_simp
      ring
    rw [e, Real.log_div (by linarith [hx.1]) (by linarith)] at hs
    convert hs using 1
    ring
  have hsum : HasSum
      (fun n : ℕ => ∫ x, ((1 - x) * (1 / (a + 1))) ^ (n + 1) / ((n : ℝ) + 1)
        ∂betaMeasure α β)
      (∫ x, (Real.log (a + 1) - Real.log (x + a)) ∂betaMeasure α β) := by
    refine hasSum_integral_of_dominated_convergence
      (fun n _ => (1 / (a + 1)) ^ (n + 1)) ?_ ?_ ?_ ?_ ?_
    · intro n
      exact (by fun_prop : Measurable fun x : ℝ =>
        ((1 - x) * (1 / (a + 1))) ^ (n + 1) / ((n : ℝ) + 1)).aestronglyMeasurable
    · intro n
      filter_upwards [OMA159654.ae_mem α β] with x hx
      have h0 : 0 ≤ (1 - x) * (1 / (a + 1)) := mul_nonneg (by linarith [hx.2]) hr0
      have h1 : ((1 - x) * (1 / (a + 1))) ^ (n + 1) ≤ (1 / (a + 1)) ^ (n + 1) := by
        apply pow_le_pow_left₀ h0
        nlinarith [hx.1, hx.2]
      have h2 : (0 : ℝ) ≤ ((1 - x) * (1 / (a + 1))) ^ (n + 1) := by positivity
      have h3 : (1 : ℝ) ≤ (n : ℝ) + 1 := by
        have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc ((1 - x) * (1 / (a + 1))) ^ (n + 1) / ((n : ℝ) + 1)
          ≤ ((1 - x) * (1 / (a + 1))) ^ (n + 1) := div_le_self h2 h3
        _ ≤ (1 / (a + 1)) ^ (n + 1) := h1
    · exact Filter.Eventually.of_forall fun _ =>
        (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one hr0 hr1)
    · exact integrable_const _
    · filter_upwards [OMA159654.ae_mem α β] with x hx using hpt x hx
  have hint : Integrable (fun x => Real.log (x + a)) (betaMeasure α β) := by
    refine Integrable.mono' (integrable_const (|Real.log a| + |Real.log (a + 1)|))
      (by fun_prop : Measurable fun x : ℝ => Real.log (x + a)).aestronglyMeasurable ?_
    filter_upwards [OMA159654.ae_mem α β] with x hx
    rw [Real.norm_eq_abs, abs_le]
    have h1 : Real.log a ≤ Real.log (x + a) := Real.log_le_log ha (by linarith [hx.1])
    have h2 : Real.log (x + a) ≤ Real.log (a + 1) :=
      Real.log_le_log (by linarith [hx.1]) (by linarith [hx.2])
    constructor
    · linarith [neg_abs_le (Real.log a), abs_nonneg (Real.log (a + 1))]
    · linarith [le_abs_self (Real.log (a + 1)), abs_nonneg (Real.log a)]
  rw [integral_sub (integrable_const _) hint] at hsum
  have hc : ∫ _x, Real.log (a + 1) ∂betaMeasure α β = Real.log (a + 1) := by simp
  rw [hc] at hsum
  have hterm : ∀ n : ℕ,
      ∫ x, ((1 - x) * (1 / (a + 1))) ^ (n + 1) / ((n : ℝ) + 1) ∂betaMeasure α β =
        beta α (β + (n : ℝ) + 1) / beta α β / ((n : ℝ) + 1) * (1 / (a + 1)) ^ (n + 1) := by
    intro n
    have e : ∀ x : ℝ, ((1 - x) * (1 / (a + 1))) ^ (n + 1) / ((n : ℝ) + 1) =
        ((1 / (a + 1)) ^ (n + 1) / ((n : ℝ) + 1)) * (1 - x) ^ (n + 1) := by
      intro x
      rw [mul_pow]
      ring
    simp_rw [e]
    rw [integral_const_mul, OMA159654.moment hα hβ n]
    ring
  simp_rw [hterm] at hsum
  rw [hsum.tsum_eq]
  ring
