import OMAStatements.S_mo_180160
import Mathlib

open MeasureTheory ProbabilityTheory in
theorem OMA.pgf_binom_231 (N : ℕ) (p : unitInterval) (t : ℝ) (ht : 0 ≤ t) :
    ∫⁻ k, ENNReal.ofReal (t ^ k) ∂(binomial N p) =
      ENNReal.ofReal ((1 - (p : ℝ) + (p : ℝ) * t) ^ N) := by
  have hp0 : (0 : ℝ) ≤ p := p.2.1
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  rw [binomial_eq_sum_dirac, lintegral_finsetSum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac]
  rw [← Nat.range_succ_eq_Iic, add_comm (1 - (p : ℝ)), add_pow,
    ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [smul_eq_mul, ← ENNReal.ofReal_mul (by
      have : (0 : ℝ) ≤ 1 - p := by linarith
      positivity)]
    congr 1
    rw [mul_pow]; ring
  · intro k hk
    have : (0 : ℝ) ≤ 1 - p := by linarith
    positivity

open MeasureTheory ProbabilityTheory in
theorem OMA.pgf_iter_231 (n : ℕ) (p : unitInterval) (μ : ℕ → Measure ℕ)
    (h0 : μ 0 = Measure.dirac 1)
    (hs : ∀ i, μ (i + 1) = (μ i).bind (fun k => binomial (n * k) p)) :
    ∀ i : ℕ, ∀ t : ℝ, 0 ≤ t → ∫⁻ k, ENNReal.ofReal (t ^ k) ∂(μ i) =
      ENNReal.ofReal ((OMA.S_mo_180160.offspring n p)^[i] t) := by
  have hp0 : (0 : ℝ) ≤ p := p.2.1
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  intro i
  induction i with
  | zero =>
    intro t ht
    rw [h0, lintegral_dirac]
    simp
  | succ i ih =>
    intro t ht
    rw [hs, Measure.lintegral_bind (measurable_of_countable _).aemeasurable (measurable_of_countable _).aemeasurable]
    have hft : 0 ≤ OMA.S_mo_180160.offspring n p t := by
      unfold OMA.S_mo_180160.offspring
      have : (0 : ℝ) ≤ 1 - p + p * t := by nlinarith
      positivity
    simp only [OMA.pgf_binom_231 _ p t ht]
    rw [Function.iterate_succ_apply, ← ih _ hft]
    congr 1
    funext k
    unfold OMA.S_mo_180160.offspring
    rw [pow_mul]

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_180160.main := by
  intro n p μ h0 hs i m s hs1
  have key := OMA.pgf_iter_231 n p μ h0 hs i s (by linarith)
  rw [← key]
  have hpos : 0 < ENNReal.ofReal (s ^ m) := ENNReal.ofReal_pos.2 (by positivity)
  rw [ENNReal.le_div_iff_mul_le (Or.inl hpos.ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  refine le_trans ?_ (mul_meas_ge_le_lintegral₀ (measurable_of_countable _).aemeasurable (ENNReal.ofReal (s ^ m)))
  refine mul_le_mul_of_nonneg_left (measure_mono fun k hk => ?_) (by positivity)
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hs1.le hk)

