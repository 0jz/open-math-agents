import OMAStatements.S_arxiv_1907_11633
import Mathlib
open MeasureTheory Set
private lemma derivKernel (x y : ℝ) : HasDerivAt (fun z : ℝ => (1 / x) * (-1 / (1 + z ^ 2))) ((1 / x) * (2 * y / (1 + y ^ 2) ^ 2)) y := by
  have hd := ((hasDerivAt_const y (-1 : ℝ)).div (((hasDerivAt_id y).pow 2).const_add 1) (by change 1 + y ^ 2 ≠ 0; positivity)).const_mul (1 / x)
  simp_all
 theorem OMA.solution : type_of% @OMA.S_arxiv_1907_11633.main := by
  intro ε x hε hx
  have ha : 0 ≤ |x| / ε := le_of_lt (div_pos (abs_pos.mpr hx) hε)
  have hs : {y : ℝ | |x| > ε * y} = Iio (|x| / ε) := by
    ext y; change ε * y < |x| ↔ y < |x| / ε
    rw [lt_div_iff₀ hε, mul_comm]
  rw [hs, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le ha]
  have hi : IntervalIntegrable (fun y : ℝ => (1 / x) * (2 * y / (1 + y ^ 2) ^ 2)) volume 0 (|x| / ε) := by
    apply Continuous.intervalIntegrable
    have hne : ∀ y : ℝ, (1 + y ^ 2) ^ 2 ≠ 0 := by intro y; positivity
    fun_prop (disch := exact hne)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => derivKernel x y) hi]
  simp only [div_pow, sq_abs, zero_pow (by decide : 2 ≠ 0), add_zero, div_one]
  congr 1
  have he : ε ^ 2 + x ^ 2 ≠ 0 := by positivity
  have hd : 1 + x ^ 2 / ε ^ 2 ≠ 0 := by positivity
  field_simp [he, hd, hx, hε.ne'] <;> ring
