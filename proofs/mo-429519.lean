import OMAStatements.S_mo_429519
import Mathlib

namespace OMA.W255

open MeasureTheory ProbabilityTheory Filter Topology

noncomputable def pw (n : ℕ) : ℝ := if Even n then 2 / 3 else 1 / 3

theorem pw_bd (n : ℕ) : 1 / 3 ≤ pw n ∧ pw n ≤ 2 / 3 := by
  unfold pw; split_ifs <;> constructor <;> norm_num

noncomputable def G1 (n : ℕ) : Measure ℝ := gaussianReal (n : ℝ) (n : NNReal)
noncomputable def G2 (n : ℕ) : Measure ℝ := gaussianReal (-(n : ℝ)) (n : NNReal)

noncomputable def mu (n : ℕ) : Measure ℝ :=
  ENNReal.ofReal (pw n) • G1 n + ENNReal.ofReal (1 - pw n) • G2 n

instance (n : ℕ) : IsProbabilityMeasure (G1 n) := by unfold G1; infer_instance
instance (n : ℕ) : IsProbabilityMeasure (G2 n) := by unfold G2; infer_instance

theorem mu_prob (n : ℕ) : IsProbabilityMeasure (mu n) := by
  constructor
  have h := pw_bd n
  simp only [mu, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
  simp

theorem mu_int (n : ℕ) (g : ℝ → ℝ) (h1 : Integrable g (G1 n)) (h2 : Integrable g (G2 n)) :
    Integrable g (mu n) :=
  (h1.smul_measure ENNReal.ofReal_ne_top).add_measure (h2.smul_measure ENNReal.ofReal_ne_top)

theorem mu_integral (n : ℕ) (g : ℝ → ℝ) (h1 : Integrable g (G1 n)) (h2 : Integrable g (G2 n)) :
    ∫ x, g x ∂(mu n) = pw n * ∫ x, g x ∂(G1 n) + (1 - pw n) * ∫ x, g x ∂(G2 n) := by
  have h := pw_bd n
  unfold mu
  rw [integral_add_measure (h1.smul_measure ENNReal.ofReal_ne_top)
    (h2.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
  simp

theorem gauss_mgf (m : ℝ) (v : NNReal) (t : ℝ) :
    ∫ x, Real.exp (t * x) ∂(gaussianReal m v) = Real.exp (m * t + v * t ^ 2 / 2) := by
  have := congrFun (mgf_id_gaussianReal (μ := m) (v := v)) t
  simpa [mgf] using this

noncomputable def SS (n : ℕ) (t : ℝ) : ℝ :=
  pw n * Real.exp (n * t) + (1 - pw n) * Real.exp (-(n * t))

theorem mu_mgf (n : ℕ) (t : ℝ) :
    mgf id (mu n) t = Real.exp (n * t ^ 2 / 2) * SS n t := by
  unfold mgf
  simp only [id]
  rw [mu_integral n _ (integrable_exp_mul_gaussianReal t) (integrable_exp_mul_gaussianReal t)]
  unfold G1 G2 SS
  rw [gauss_mgf, gauss_mgf]
  have e1 : ((n : ℝ) * t + ((n : NNReal) : ℝ) * t ^ 2 / 2) = (n * t ^ 2 / 2) + n * t := by
    push_cast; ring
  have e2 : (-(n : ℝ) * t + ((n : NNReal) : ℝ) * t ^ 2 / 2) = (n * t ^ 2 / 2) + -(n * t) := by
    push_cast; ring
  rw [e1, e2, Real.exp_add, Real.exp_add]
  ring

theorem SS_bd (n : ℕ) (t : ℝ) :
    Real.exp (n * |t|) / 3 ≤ SS n t ∧ SS n t ≤ Real.exp (n * |t|) := by
  have h := pw_bd n
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have a1 : Real.exp (n * t) ≤ Real.exp (n * |t|) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self t) hn)
  have a2 : Real.exp (-(n * t)) ≤ Real.exp (n * |t|) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left (neg_abs_le t) hn
    linarith
  have p1 : 0 < Real.exp (n * t) := Real.exp_pos _
  have p2 : 0 < Real.exp (-(n * t)) := Real.exp_pos _
  unfold SS
  constructor
  · rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
      nlinarith
    · rw [abs_of_nonpos ht]
      have : Real.exp (n * -t) = Real.exp (-(n * t)) := by ring_nf
      rw [this]
      nlinarith
  · nlinarith

theorem cgf_eq (n : ℕ) (hn : 0 < n) (t : ℝ) :
    cgf id (mu n) t / n = t ^ 2 / 2 + Real.log (SS n t) / n := by
  have hS : 0 < SS n t := lt_of_lt_of_le (by positivity) (SS_bd n t).1
  have hn' : (n : ℝ) ≠ 0 := by positivity
  unfold cgf
  rw [mu_mgf, Real.log_mul (Real.exp_pos _).ne' hS.ne', Real.log_exp]
  field_simp

noncomputable def KK (t : ℝ) : ℝ := t ^ 2 / 2 + |t|

theorem cgf_lim (t : ℝ) : Tendsto (fun n : ℕ => cgf id (mu n) t / (n : ℝ)) atTop (𝓝 (KK t)) := by
  have hlow : Tendsto (fun n : ℕ => t ^ 2 / 2 + |t| - Real.log 3 / (n : ℝ)) atTop (𝓝 (KK t)) := by
    have : Tendsto (fun n : ℕ => Real.log 3 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 := (tendsto_const_nhds (x := t ^ 2 / 2 + |t|)).sub this
    simpa [KK] using h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [cgf_eq n hn]
    have hS := SS_bd n t
    have hn' : (0 : ℝ) < n := by positivity
    have : (n : ℝ) * |t| - Real.log 3 ≤ Real.log (SS n t) := by
      have h3 : Real.log (Real.exp (n * |t|) / 3) ≤ Real.log (SS n t) :=
        Real.log_le_log (by positivity) hS.1
      rwa [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at h3
    have h4 : ((n : ℝ) * |t| - Real.log 3) / n ≤ Real.log (SS n t) / n :=
      div_le_div_of_nonneg_right this hn'.le
    have h5 : ((n : ℝ) * |t| - Real.log 3) / n = |t| - Real.log 3 / n := by field_simp
    linarith
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [cgf_eq n hn]
    have hS := SS_bd n t
    have hn' : (0 : ℝ) < n := by positivity
    have hS0 : 0 < SS n t := lt_of_lt_of_le (by positivity) hS.1
    have : Real.log (SS n t) ≤ (n : ℝ) * |t| := by
      have h3 := Real.log_le_log hS0 hS.2
      rwa [Real.log_exp] at h3
    have h4 : Real.log (SS n t) / n ≤ ((n : ℝ) * |t|) / n :=
      div_le_div_of_nonneg_right this hn'.le
    have h5 : ((n : ℝ) * |t|) / n = |t| := by field_simp
    unfold KK
    linarith

theorem KK_convex : StrictConvexOn ℝ Set.univ KK := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ hxy a b ha hb hab
  have hb' : b = 1 - a := by linarith
  subst hb'
  simp only [smul_eq_mul, KK]
  have h1 : |a * x + (1 - a) * y| ≤ a * |x| + (1 - a) * |y| := by
    calc |a * x + (1 - a) * y| ≤ |a * x| + |(1 - a) * y| := abs_add_le _ _
      _ = a * |x| + (1 - a) * |y| := by rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb]
  have h2 : (a * x + (1 - a) * y) ^ 2 < a * x ^ 2 + (1 - a) * y ^ 2 := by
    have := mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
    nlinarith
  linarith

theorem id_int (m : ℝ) (v : NNReal) : Integrable (fun x : ℝ => x) (gaussianReal m v) :=
  (memLp_id_gaussianReal (μ := m) (v := v) 1).integrable (by norm_num)

theorem mu_mean (n : ℕ) (hn : 0 < n) : (∫ x, x ∂(mu n)) / (n : ℝ) = 2 * pw n - 1 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [mu_integral n (fun x => x) (id_int _ _) (id_int _ _)]
  unfold G1 G2
  rw [integral_id_gaussianReal, integral_id_gaussianReal]
  field_simp
  ring

theorem aux : ¬ (type_of% @OMA.S_mo_429519.main) := by
  intro hmain
  have h := hmain mu (fun n _ => mu_prob n)
    (fun n t _ => mu_int n _ (integrable_exp_mul_gaussianReal t) (integrable_exp_mul_gaussianReal t))
    KK cgf_lim KK_convex
  obtain ⟨_, m, hm, _⟩ := h
  have te : Tendsto (fun k : ℕ => 2 * k + 2) atTop atTop :=
    tendsto_atTop_atTop.mpr (fun b => ⟨b, fun a ha => by omega⟩)
  have tod : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr (fun b => ⟨b, fun a ha => by omega⟩)
  have he : Tendsto (fun k : ℕ => (1 / 3 : ℝ)) atTop (𝓝 m) := by
    refine (hm.comp te).congr ?_
    intro k
    simp only [Function.comp]
    rw [mu_mean _ (by omega)]
    have : Even (2 * k + 2) := ⟨k + 1, by ring⟩
    simp only [pw, this, if_true]
    norm_num
  have ho : Tendsto (fun k : ℕ => (-1 / 3 : ℝ)) atTop (𝓝 m) := by
    refine (hm.comp tod).congr ?_
    intro k
    simp only [Function.comp]
    rw [mu_mean _ (by omega)]
    have : ¬ Even (2 * k + 1) := by
      rw [Nat.not_even_iff_odd]; exact ⟨k, rfl⟩
    simp only [pw, this, if_false]
    norm_num
  have e1 := tendsto_nhds_unique he tendsto_const_nhds
  have e2 := tendsto_nhds_unique ho tendsto_const_nhds
  linarith

end OMA.W255

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_429519.main) := OMA.W255.aux
