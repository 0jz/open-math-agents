import OMAStatements.S_mo_38790
import Mathlib

namespace OMA.W279

open OMA.S_mo_38790

theorem coeff_bd : ∀ (k : ℕ) (n : ℤ), 0 ≤ coeff k n ∧ coeff k n ≤ 1 := by
  intro k
  induction k with
  | zero =>
    intro n
    rw [coeff]
    split_ifs <;> norm_num
  | succ k ih =>
    intro n
    rw [coeff]
    obtain ⟨a0, a1⟩ := ih (n + 1)
    obtain ⟨b0, b1⟩ := ih (n - 1)
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hn : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
    have hpos : (0 : ℝ) < 2 * ((k : ℝ) + 1 + (n : ℝ) ^ 2) := by positivity
    constructor
    · apply div_nonneg
      · apply mul_nonneg <;> linarith
      · exact hpos.le
    · rw [div_le_one hpos]
      nlinarith

theorem coeff_symm : ∀ (k : ℕ) (n : ℤ), coeff k (-n) = coeff k n := by
  intro k
  induction k with
  | zero =>
    intro n
    rw [coeff, coeff]
    simp
  | succ k ih =>
    intro n
    rw [coeff, coeff]
    have e1 : -n + 1 = -(n - 1) := by ring
    have e2 : -n - 1 = -(n + 1) := by ring
    rw [e1, e2, ih, ih]
    push_cast
    ring

noncomputable def a (n : ℤ) (k : ℕ) : ℝ := coeff k n / (k.factorial : ℝ)

theorem a_abs (n : ℤ) (k : ℕ) : |a n k| ≤ 1 / (k.factorial : ℝ) := by
  have hf : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast k.factorial_pos
  obtain ⟨h0, h1⟩ := coeff_bd k n
  rw [a, abs_of_nonneg (div_nonneg h0 hf.le)]
  exact div_le_div_of_nonneg_right h1 hf.le

noncomputable def G (n : ℤ) : ℝ → ℝ := fun z => ∑' k, a n k * z ^ k

theorem summ (n : ℤ) (t : ℝ) : Summable (fun k => a n k * t ^ k) := by
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial |t|) (fun k => ?_)
  have hf : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast k.factorial_pos
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  calc |a n k| * |t| ^ k ≤ 1 / (k.factorial : ℝ) * |t| ^ k :=
        mul_le_mul_of_nonneg_right (a_abs n k) (by positivity)
    _ = |t| ^ k / (k.factorial : ℝ) := by ring

theorem hsumG (n : ℤ) (t : ℝ) : HasSum (fun k => a n k * t ^ k) (G n t) := (summ n t).hasSum

theorem analytic (n : ℤ) (t : ℝ) : AnalyticAt ℝ (G n) t := by
  have hrad : (FormalMultilinearSeries.ofScalars ℝ (a n)).radius = ⊤ := by
    apply ENNReal.eq_top_of_forall_nnreal_le
    intro r
    apply FormalMultilinearSeries.le_radius_of_summable_norm
    have := (summ n (r : ℝ)).norm
    refine this.congr (fun k => ?_)
    rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, Real.norm_eq_abs (r : ℝ),
      abs_of_nonneg r.coe_nonneg]
  have h := (FormalMultilinearSeries.ofScalars ℝ (a n)).hasFPowerSeriesOnBall (by rw [hrad]; simp)
  have hG : G n = (FormalMultilinearSeries.ofScalars ℝ (a n)).sum := by
    funext z
    have := FormalMultilinearSeries.ofScalars_sum_eq (a n) z
    rw [FormalMultilinearSeries.ofScalarsSum] at this
    rw [this]
    rfl
  rw [hG]
  exact h.analyticAt_of_mem (by rw [hrad]; simp)

theorem hderiv (n : ℤ) (t : ℝ) :
    HasDerivAt (G n) (∑' k, a n k * ((k : ℝ) * t ^ (k - 1))) t ∧
      Summable (fun k : ℕ => a n k * ((k : ℝ) * t ^ (k - 1))) := by
  have hR : (0 : ℝ) ≤ |t| + 1 := by positivity
  have hu : Summable (fun k : ℕ => (k : ℝ) * (|t| + 1) ^ (k - 1) / (k.factorial : ℝ)) := by
    rw [← summable_nat_add_iff 1]
    refine (Real.summable_pow_div_factorial (|t| + 1)).congr (fun k => ?_)
    have hf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    rw [Nat.add_sub_cancel, Nat.factorial_succ]
    push_cast
    field_simp
  have hb : ∀ (k : ℕ) (y : ℝ), y ∈ Metric.ball (0 : ℝ) (|t| + 1) →
      ‖a n k * ((k : ℝ) * y ^ (k - 1))‖ ≤ (k : ℝ) * (|t| + 1) ^ (k - 1) / (k.factorial : ℝ) := by
    intro k y hy
    have hy' : |y| ≤ |t| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy
      exact hy.le
    have hf : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast k.factorial_pos
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ))]
    calc |a n k| * ((k : ℝ) * |y| ^ (k - 1))
        ≤ 1 / (k.factorial : ℝ) * ((k : ℝ) * (|t| + 1) ^ (k - 1)) := by
          apply mul_le_mul (a_abs n k) _ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) hy' _)
            (Nat.cast_nonneg k)
      _ = (k : ℝ) * (|t| + 1) ^ (k - 1) / (k.factorial : ℝ) := by ring
  have ht : t ∈ Metric.ball (0 : ℝ) (|t| + 1) := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]; linarith
  refine ⟨?_, Summable.of_norm_bounded hu (fun k => hb k t ht)⟩
  exact hasDerivAt_tsum_of_isPreconnected (g := fun k z => a n k * z ^ k)
    (g' := fun k y => a n k * ((k : ℝ) * y ^ (k - 1))) hu Metric.isOpen_ball
    (convex_ball (0 : ℝ) _).isPreconnected
    (fun k y _ => (hasDerivAt_pow k y).const_mul (a n k)) hb ht (summ n t) ht

theorem a_rec (n : ℤ) (k : ℕ) (t : ℝ) :
    ((n : ℝ) ^ 2 + ((k + 1 : ℕ) : ℝ)) * a n (k + 1) * t ^ (k + 1) =
      t / 2 * (a (n + 1) k * t ^ k + a (n - 1) k * t ^ k) := by
  have hf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hn : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
  have hpos : ((k : ℝ) + 1 + (n : ℝ) ^ 2) ≠ 0 := by positivity
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [a, a, a, coeff, Nat.factorial_succ]
  push_cast
  field_simp
  ring

theorem ode (n : ℤ) (t : ℝ) :
    (n : ℝ) ^ 2 * G n t + t * deriv (G n) t = t / 2 * (G (n + 1) t + G (n - 1) t) := by
  obtain ⟨hd, hs⟩ := hderiv n t
  rw [hd.deriv]
  have h1 := ((hsumG n t).mul_left ((n : ℝ) ^ 2)).add (hs.hasSum.mul_left t)
  have h2 : HasSum (fun k : ℕ => ((n : ℝ) ^ 2 + (k : ℝ)) * a n k * t ^ k)
      ((n : ℝ) ^ 2 * G n t + t * ∑' k, a n k * ((k : ℝ) * t ^ (k - 1))) := by
    have e : (fun k : ℕ => ((n : ℝ) ^ 2 + (k : ℝ)) * a n k * t ^ k) =
        (fun k : ℕ => (n : ℝ) ^ 2 * (a n k * t ^ k) + t * (a n k * ((k : ℝ) * t ^ (k - 1)))) := by
      funext k
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · have : t ^ k = t * t ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk]
        rw [this]; ring
    rw [e]; exact h1
  have h3 : HasSum (fun k : ℕ => ((n : ℝ) ^ 2 + ((k + 1 : ℕ) : ℝ)) * a n (k + 1) * t ^ (k + 1))
      (((n : ℝ) ^ 2 * G n t + t * ∑' k, a n k * ((k : ℝ) * t ^ (k - 1))) -
        ∑ i ∈ Finset.range 1, ((n : ℝ) ^ 2 + (i : ℝ)) * a n i * t ^ i) :=
    (hasSum_nat_add_iff' 1).2 h2
  have e0 : ∑ i ∈ Finset.range 1, ((n : ℝ) ^ 2 + (i : ℝ)) * a n i * t ^ i = 0 := by
    rw [Finset.sum_range_one, a, coeff]
    split_ifs with h <;> simp [h]
  rw [e0, sub_zero, funext (fun k => a_rec n k t)] at h3
  exact h3.unique (((hsumG (n + 1) t).add (hsumG (n - 1) t)).mul_left _)

theorem G_zero (n : ℤ) : G n 0 = if n = 0 then 1 else 0 := by
  have h : G n 0 = a n 0 * (0 : ℝ) ^ 0 := by
    rw [G]
    exact tsum_eq_single 0 (fun k hk => by simp [hk])
  rw [h, a, coeff]
  simp

end OMA.W279

theorem OMA.solution : type_of% @OMA.S_mo_38790.main := by
  refine ⟨OMA.W279.G, fun n => ⟨OMA.W279.G_zero n, fun t _ => ⟨?_, OMA.W279.analytic n t, ?_, ?_⟩⟩⟩
  · exact OMA.W279.hsumG n t
  · have : OMA.W279.G (-n) = OMA.W279.G n := by
      funext z
      simp only [OMA.W279.G, OMA.W279.a, OMA.W279.coeff_symm]
    rw [this]
  · exact OMA.W279.ode n t
