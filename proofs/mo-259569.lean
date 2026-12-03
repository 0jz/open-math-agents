import OMAStatements.S_mo_259569
import Mathlib

theorem OMA.W292.lim :
    Filter.Tendsto (fun n : ℕ => (2 : ℝ) ^ n * Real.sin (Real.pi / 2 ^ n)) Filter.atTop
      (nhds Real.pi) := by
  have hx : Filter.Tendsto (fun n : ℕ => Real.pi / (2 : ℝ) ^ n) Filter.atTop
      (nhdsWithin 0 {0}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall fun n => ?_⟩
    · have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ)) (by norm_num)
        (by norm_num)).const_mul Real.pi
      simp only [mul_zero] at h
      refine h.congr fun n => ?_
      rw [one_div, inv_pow, div_eq_mul_inv]
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact div_ne_zero Real.pi_ne_zero (pow_ne_zero _ (by norm_num))
  have hs := (Real.hasDerivAt_sin 0).tendsto_slope_zero.comp hx
  have h2 := hs.const_mul Real.pi
  simp only [Real.cos_zero, mul_one] at h2
  refine h2.congr fun n => ?_
  simp only [Function.comp, zero_add, Real.sin_zero, sub_zero, smul_eq_mul]
  have h2n : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp

theorem OMA.solution : type_of% @OMA.S_mo_259569.main := by
  have hterm : ∀ n : ℕ, (2 : ℝ) ^ (n + 1) * Real.sin (Real.pi / 2 ^ (n + 1)) *
      (1 - Real.cos (Real.pi / 2 ^ (n + 1)))
      = (2 : ℝ) ^ (n + 1) * Real.sin (Real.pi / 2 ^ (n + 1))
        - (2 : ℝ) ^ n * Real.sin (Real.pi / 2 ^ n) := by
    intro n
    have e : Real.pi / (2 : ℝ) ^ n = 2 * (Real.pi / 2 ^ (n + 1)) := by
      rw [pow_succ]; field_simp
    rw [e, Real.sin_two_mul, pow_succ]; ring
  have hnn : ∀ n : ℕ, 0 ≤ (2 : ℝ) ^ (n + 1) * Real.sin (Real.pi / 2 ^ (n + 1)) *
      (1 - Real.cos (Real.pi / 2 ^ (n + 1))) := by
    intro n
    have hpos : (0 : ℝ) < 2 ^ (n + 1) := by positivity
    have h1 : 0 ≤ Real.pi / (2 : ℝ) ^ (n + 1) := by positivity
    have h2 : Real.pi / (2 : ℝ) ^ (n + 1) ≤ Real.pi :=
      div_le_self Real.pi_pos.le (one_le_pow₀ (by norm_num))
    have h3 := Real.sin_nonneg_of_nonneg_of_le_pi h1 h2
    have h4 := Real.cos_le_one (Real.pi / (2 : ℝ) ^ (n + 1))
    exact mul_nonneg (mul_nonneg hpos.le h3) (by linarith)
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  have hsum : ∀ n : ℕ, ∑ i ∈ Finset.range n, ((2 : ℝ) ^ (i + 1) * Real.sin (Real.pi / 2 ^ (i + 1)) *
      (1 - Real.cos (Real.pi / 2 ^ (i + 1)))) = (2 : ℝ) ^ n * Real.sin (Real.pi / 2 ^ n) := by
    intro n
    rw [Finset.sum_congr rfl (fun i _ => hterm i),
      Finset.sum_range_sub (fun i => (2 : ℝ) ^ i * Real.sin (Real.pi / 2 ^ i))]
    simp
  simp only [hsum]
  exact OMA.W292.lim
