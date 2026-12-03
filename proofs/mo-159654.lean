import OMAStatements.S_mo_159654
import Mathlib
open MeasureTheory ProbabilityTheory

private lemma bm (s t : ℝ) : Measurable (betaPDF s t) := by
  unfold betaPDF betaPDFReal
  apply Measurable.ennreal_ofReal
  apply Measurable.ite (measurableSet_lt measurable_const measurable_id |>.inter (measurableSet_lt measurable_id measurable_const)) _ measurable_const
  fun_prop

private lemma bs (s t : ℝ) : ∀ᵐ x ∂betaMeasure s t, 0 < x ∧ x < 1 := by
  apply (ae_withDensity_iff (bm s t)).2
  filter_upwards with x hx
  by_contra hh
  simp [betaPDF, betaPDFReal, hh] at hx

private lemma bi (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (f : ℝ → ℝ) :
    (∫ x, f x ∂betaMeasure s t) = ∫ x, betaPDFReal s t x * f x := by
  rw [betaMeasure, integral_withDensity_eq_integral_toReal_smul₀ (bm s t).aemeasurable (Filter.Eventually.of_forall (fun x => ENNReal.ofReal_lt_top))]
  congr 1
  funext x
  have hn : 0 ≤ betaPDFReal s t x := by
    unfold betaPDFReal
    split_ifs with h
    · exact mul_nonneg (mul_nonneg (one_div_nonneg.mpr (beta_pos hs ht).le) (Real.rpow_nonneg h.1.le _)) (Real.rpow_nonneg (by linarith [h.2]) _)
    · rfl
  simp [betaPDF, ENNReal.toReal_ofReal hn]

private lemma moment (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (n : ℕ) :
    (∫ x : ℝ, (1-x)^n ∂betaMeasure s t) = beta s (t+n) / beta s t := by
  have ht' : 0 < t + n := by positivity
  letI := isProbabilityMeasureBeta hs ht'
  have h1 := bi s (t+n) hs ht' (fun _ => 1)
  simp at h1
  rw [bi s t hs ht]
  conv_rhs => rw [← mul_one (beta s (t+n) / beta s t), h1, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  unfold betaPDFReal
  split_ifs with h
  · rw [show t + ↑n - 1 = (t-1) + ↑n by ring, Real.rpow_add (by linarith [h.2]), Real.rpow_natCast]
    field_simp [(beta_pos hs ht).ne', (beta_pos hs ht').ne']
    <;> ring
  · ring

private lemma logInt (s t a : ℝ) (hs : 0 < s) (ht : 0 < t) (ha : 0 < a) :
    Integrable (fun x : ℝ => Real.log (x+a)) (betaMeasure s t) := by
  letI := isProbabilityMeasureBeta hs ht
  have hm : Measurable (fun x : ℝ => Real.log (x+a)) := by
    exact Real.measurable_log.comp (measurable_id.add measurable_const)
  apply (integrable_const (|Real.log a| + |Real.log (a+1)|)).mono' hm.aestronglyMeasurable
  filter_upwards [bs s t] with x hx
  change |Real.log (x+a)| ≤ |Real.log a| + |Real.log (a+1)|
  rw [abs_le]
  have h₁ := Real.log_le_log ha (show a ≤ x+a by linarith [hx.1])
  have h₂ := Real.log_le_log (show 0 < x+a by linarith [hx.1]) (show x+a ≤ a+1 by linarith [hx.2])
  constructor
  · linarith [neg_abs_le (Real.log a), abs_nonneg (Real.log (a+1))]
  · linarith [le_abs_self (Real.log (a+1)), abs_nonneg (Real.log a)]

theorem OMA.solution : type_of% @OMA.S_mo_159654.main := by
  intro s t a hs ht ha
  letI := isProbabilityMeasureBeta hs ht
  let r := 1 / (a+1)
  have hr : 0 < r := by dsimp [r]; positivity
  have hr' : r < 1 := by dsimp [r]; rw [div_lt_one (by positivity)]; linarith
  let F := fun (n : ℕ) (x : ℝ) => ((1-x)*r)^(n+1) / ((n:ℝ)+1)
  let b := fun n : ℕ => r^(n+1) / ((n:ℝ)+1)
  have bound (n : ℕ) : ∀ᵐ x ∂betaMeasure s t, ‖F n x‖ ≤ b n := by
    filter_upwards [bs s t] with x hx
    dsimp [F,b]
    have hpos : 0 < 1-x := by linarith [hx.2]
    have hp : 0 ≤ ((1-x)*r)^(n+1) / ((n:ℝ)+1) := by positivity
    calc
      |((1-x)*r)^(n+1) / ((n:ℝ)+1)| = ((1-x)*r)^(n+1) / ((n:ℝ)+1) := abs_of_nonneg hp
      _ ≤ r^(n+1) / ((n:ℝ)+1) := by
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hpos.le hr.le) (show (1-x)*r ≤ r by nlinarith [mul_pos hx.1 hr]) _) (by positivity)
  have hi (n : ℕ) : Integrable (F n) (betaMeasure s t) :=
    (integrable_const (b n)).mono' (by dsimp [F]; fun_prop) (bound n)
  have hsum : Summable b := (Real.hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_pos hr] : |r| < 1)).summable
  have hS := hasSum_integral_of_summable_integral_norm hi (hsum.of_nonneg_of_le
    (fun n => integral_nonneg (fun _ => norm_nonneg _)) (fun n => by simpa using integral_mono_ae (hi n).norm (integrable_const (b n)) (bound n)))
  have hpoint : (fun x => ∑' n, F n x) =ᵐ[betaMeasure s t] (fun x => Real.log (a+1) - Real.log (x+a)) := by
    filter_upwards [bs s t] with x hx
    have hx' : 0 < (1-x)*r := mul_pos (by linarith [hx.2]) hr
    have hh := (Real.hasSum_pow_div_log_of_abs_lt_one (x := (1-x)*r) (by rw [abs_of_pos hx']; nlinarith [mul_pos hx.1 hr])).tsum_eq
    change (∑' n : ℕ, ((1-x)*r)^(n+1) / ((n:ℝ)+1)) = _
    rw [hh, show 1 - (1-x)*r = (x+a)/(a+1) by dsimp [r]; field_simp; ring, Real.log_div (by linarith [hx.1] : x+a ≠ 0) (by linarith)]
    ring
  have he (n : ℕ) : (∫ x, F n x ∂betaMeasure s t) = beta s (t+n+1) / beta s t / (n+1) * r^(n+1) := by
    simp only [F, mul_pow, integral_div, integral_mul_const, moment s t hs ht, Nat.cast_add, Nat.cast_one]
    ring_nf
  have H := hS.tsum_eq
  rw [integral_congr_ae hpoint, integral_sub (integrable_const _) (logInt s t a hs ht ha), integral_const] at H
  simp only [he, probReal_univ, one_smul] at H
  change _ = _ - ∑' n : ℕ, beta s (t+n+1) / beta s t / (n+1) * r^(n+1)
  linarith
