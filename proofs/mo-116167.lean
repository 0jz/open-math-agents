import OMAStatements.S_mo_116167
import Mathlib

namespace OMA.W244

open MeasureTheory Set

noncomputable def ff (t : ℝ) : ℝ := max t (2 * t - 1)

noncomputable def gg (s : ℝ) : ℝ := min s ((s + 1) / 2)

noncomputable def ww (z : ℝ) : ℝ := if z < 0 then 1 else 2

theorem step (p q : ℝ) :
    ∫ z in Metric.ball (0 : ℝ) 1, (if z < 0 then p else q) = p + q := by
  have hb : Metric.ball (0 : ℝ) 1 = Ioo (-1) 0 ∪ Ico 0 1 := by
    rw [Real.ball_eq_Ioo, Ioo_union_Ico_eq_Ioo (by norm_num) (by norm_num)]
    norm_num
  have e1 : EqOn (fun _ : ℝ => p) (fun z : ℝ => if z < 0 then p else q) (Ioo (-1) 0) :=
    fun z hz => (if_pos hz.2).symm
  have e2 : EqOn (fun _ : ℝ => q) (fun z : ℝ => if z < 0 then p else q) (Ico 0 1) :=
    fun z hz => (if_neg (not_lt.2 hz.1)).symm
  have i1 : IntegrableOn (fun z : ℝ => if z < 0 then p else q) (Ioo (-1) 0) :=
    (integrableOn_const (by simp)).congr_fun e1 measurableSet_Ioo
  have i2 : IntegrableOn (fun z : ℝ => if z < 0 then p else q) (Ico 0 1) :=
    (integrableOn_const (by simp)).congr_fun e2 measurableSet_Ico
  rw [hb, setIntegral_union ?_ measurableSet_Ico i1 i2,
    ← setIntegral_congr_fun measurableSet_Ioo e1, ← setIntegral_congr_fun measurableSet_Ico e2,
    setIntegral_const, setIntegral_const]
  · simp [Measure.real]
  · rw [Set.disjoint_left]
    intro z hz hz'
    exact absurd hz.2 (not_lt.2 hz'.1)

theorem ff_val1 : ff 1 = 1 := by unfold ff; norm_num
theorem ff_val2 : ff 2 = 3 := by unfold ff; norm_num
theorem ff_val3 : ff (3 / 2) = 2 := by unfold ff; norm_num
theorem gg_val1 : gg 1 = 1 := by unfold gg; norm_num
theorem gg_val2 : gg (1 / 2) = 1 / 2 := by unfold gg; norm_num
theorem gg_val3 : gg (3 / 2) = 5 / 4 := by unfold gg; norm_num

theorem inner1 :
    ∫ z in Metric.ball (0 : ℝ) 1, |ww z| * (1 / 2 : ℝ) = 3 / 2 := by
  have : (fun z : ℝ => |ww z| * (1 / 2 : ℝ))
      = fun z : ℝ => if z < 0 then (1 / 2 : ℝ) else 1 := by
    funext z
    unfold ww
    by_cases hz : z < 0
    · rw [if_pos hz, if_pos hz]; norm_num
    · rw [if_neg hz, if_neg hz]; norm_num
  rw [this, step]; norm_num

theorem volq : (volume : Measure ℝ).real (Metric.ball (0 : ℝ) (1 / 4)) = 1 / 2 := by
  simp [Measure.real, Real.volume_ball]
  norm_num

theorem inner2 (z : ℝ) :
    gg (∫ x in Metric.ball (0 : ℝ) (1 / 4), ff |(fun _ z : ℝ => ww z) x z|)
        * (fun _ : ℝ => (1 / 2 : ℝ)) z
      = if z < 0 then (1 / 4 : ℝ) else 5 / 8 := by
  rw [setIntegral_const, volq]
  unfold ww
  split_ifs
  · rw [abs_one, ff_val1, smul_eq_mul, mul_one, gg_val2]; norm_num
  · have : |(2 : ℝ)| = 2 := abs_of_pos (by norm_num)
    rw [this, ff_val2, smul_eq_mul, show (1 / 2 : ℝ) * 3 = 3 / 2 by norm_num, gg_val3]
    norm_num

end OMA.W244

open MeasureTheory Set in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_116167.main) := by
  intro h
  have key := h OMA.W244.ff OMA.W244.gg (fun _ => (1 / 2 : ℝ)) (fun _ z => OMA.W244.ww z)
    (1 / 4) 1 (by norm_num) (by norm_num)
    (fun t ht => le_max_of_le_left ht)
    (fun a _ b _ hab => max_le_max hab (by linarith))
    ⟨convex_Ici 0, by
      intro x _ y _ a b ha hb hab
      unfold OMA.W244.ff
      simp only [smul_eq_mul]
      have h1 := mul_le_mul_of_nonneg_left (le_max_left x (2 * x - 1)) ha
      have h2 := mul_le_mul_of_nonneg_left (le_max_right x (2 * x - 1)) ha
      have h3 := mul_le_mul_of_nonneg_left (le_max_left y (2 * y - 1)) hb
      have h4 := mul_le_mul_of_nonneg_left (le_max_right y (2 * y - 1)) hb
      apply max_le
      · linarith
      · nlinarith⟩
    (fun t ht => le_min ht (by linarith))
    (fun a _ b _ hab => min_le_min hab (by linarith))
    ⟨convex_Ici 0, by
      intro x _ y _ a b ha hb hab
      unfold OMA.W244.gg
      simp only [smul_eq_mul]
      have h1 := mul_le_mul_of_nonneg_left (min_le_left x ((x + 1) / 2)) ha
      have h2 := mul_le_mul_of_nonneg_left (min_le_right x ((x + 1) / 2)) ha
      have h3 := mul_le_mul_of_nonneg_left (min_le_left y ((y + 1) / 2)) hb
      have h4 := mul_le_mul_of_nonneg_left (min_le_right y ((y + 1) / 2)) hb
      apply le_min
      · linarith
      · nlinarith⟩
    (by
      intro t _
      unfold OMA.W244.ff OMA.W244.gg
      rcases le_total t 1 with h1 | h1
      · rw [max_eq_left (by linarith), min_eq_left (by linarith)]
      · rw [max_eq_right (by linarith), min_eq_right (by linarith)]; ring)
    (by
      intro t _
      unfold OMA.W244.ff OMA.W244.gg
      rcases le_total t 1 with h1 | h1
      · rw [min_eq_left (by linarith), max_eq_left (by linarith)]
      · rw [min_eq_right (by linarith), max_eq_right (by linarith)]; ring)
    continuous_const (fun _ => by norm_num)
    (by
      rw [setIntegral_const]
      simp [Measure.real, Real.volume_ball])
    (by
      have : (Function.uncurry fun (_ : ℝ) (z : ℝ) => OMA.W244.ww z)
          = fun p : ℝ × ℝ => if p.2 < 0 then (1 : ℝ) else 2 := by
        funext p; rfl
      rw [this]
      exact Measurable.ite (measurableSet_lt measurable_snd measurable_const)
        measurable_const measurable_const)
    ⟨2, fun x z => by
      show |OMA.W244.ww z| ≤ 2
      unfold OMA.W244.ww
      split_ifs <;> norm_num⟩
  simp only [OMA.W244.inner1, OMA.W244.inner2] at key
  rw [setIntegral_const, OMA.W244.volq, OMA.W244.step, OMA.W244.ff_val3] at key
  rw [show ((1 / 2 : ℝ) • (2 : ℝ)) = 1 by norm_num, OMA.W244.gg_val1] at key
  norm_num at key
