import OMAStatements.S_mo_164803

open Filter Asymptotics MeasureTheory Set Topology

namespace OMA.S_mo_164803

lemma log_continuousOn_three {x : ℝ} : ContinuousOn Real.log (Icc 3 x) :=
  Real.continuousOn_log.mono fun t ht => by
    simpa using (show t ≠ 0 by linarith [ht.1])

lemma counterexample_remainder_lower {x : ℝ} (hx : 4 ≤ x) :
    1 / (16 * (1 + Real.log x)) ≤
      I (fun t => Real.log t + 1 + 1 / t) x - claimed 1 1 x := by
  let D (t : ℝ) := t * (1 + Real.log x - Real.log t)
  let R (t : ℝ) := 1 / (t * D t)
  have hx3 : (3 : ℝ) ≤ x := by linarith
  have htpos (t : ℝ) (ht : t ∈ Icc (3 : ℝ) x) : 0 < t := by linarith [ht.1]
  have hfactor (t : ℝ) (ht : t ∈ Icc (3 : ℝ) x) : 0 < 1 + Real.log x - Real.log t := by
    linarith [Real.log_le_log (htpos t ht) ht.2]
  have hDpos (t : ℝ) (ht : t ∈ Icc (3 : ℝ) x) : 0 < D t :=
    mul_pos (htpos t ht) (hfactor t ht)
  have hD : ContinuousOn D (Icc 3 x) :=
    continuousOn_id.mul (continuousOn_const.sub log_continuousOn_three)
  have hR : ContinuousOn R (Icc 3 x) :=
    continuousOn_const.div (continuousOn_id.mul hD)
      fun t ht => (mul_pos (htpos t ht) (hDpos t ht)).ne'
  have hFirst : IntervalIntegrable (fun t : ℝ => (-1 : ℝ) * (1 / t)) volume 3 x :=
    (continuousOn_const.mul (continuousOn_const.div continuousOn_id
      fun t ht => (htpos t ht).ne')).intervalIntegrable_of_Icc hx3
  have hSecond : IntervalIntegrable
      (fun t => (Real.log x + 1 + 1) * (1 / D t)) volume 3 x :=
    (continuousOn_const.mul (continuousOn_const.div hD
      fun t ht => (hDpos t ht).ne')).intervalIntegrable_of_Icc hx3
  have hdecomp : I (fun t => Real.log t + 1 + 1 / t) x =
      -(1 : ℝ) * (∫ t in (3 : ℝ)..x, 1 / t) +
        (Real.log x + 1 + 1) * (∫ t in (3 : ℝ)..x, 1 / D t) +
        ∫ t in (3 : ℝ)..x, R t := by
    unfold I
    calc
      _ = ∫ t in (3 : ℝ)..x, -(1 : ℝ) * (1 / t) +
          (Real.log x + 1 + 1) * (1 / D t) + R t := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hx3]
        intro t ht
        have ht0 := (htpos t ht).ne'
        have hf0 := (hfactor t ht).ne'
        dsimp [R, D]
        field_simp
        ring
      _ = _ := by
        rw [intervalIntegral.integral_add (hFirst.add hSecond)
          (hR.intervalIntegrable_of_Icc hx3), intervalIntegral.integral_add hFirst hSecond]
        simp only [intervalIntegral.integral_const_mul]
  have herror : I (fun t => Real.log t + 1 + 1 / t) x - claimed 1 1 x =
      ∫ t in (3 : ℝ)..x, R t := by
    rw [hdecomp]
    simp only [claimed, one_mul, D, add_sub_cancel_left]
  rw [herror]
  calc
    _ = ∫ _ in (3 : ℝ)..4, 1 / (16 * (1 + Real.log x)) := by
      rw [intervalIntegral.integral_const]
      norm_num
    _ ≤ ∫ t in (3 : ℝ)..4, R t := by
      apply intervalIntegral.integral_mono_on (by norm_num)
        continuousOn_const.intervalIntegrable
        ((hR.mono (Icc_subset_Icc_right hx)).intervalIntegrable_of_Icc (by norm_num))
      intro t ht
      have ht' : t ∈ Icc (3 : ℝ) x := ⟨ht.1, ht.2.trans hx⟩
      have hlogt := Real.log_nonneg (show 1 ≤ t by linarith [ht.1])
      apply one_div_le_one_div_of_le (mul_pos (htpos t ht') (hDpos t ht'))
      calc
        t * D t = t ^ 2 * (1 + Real.log x - Real.log t) := by
          dsimp [D]
          ring
        _ ≤ 16 * (1 + Real.log x) := by
          have hsq := (sq_le_sq₀ (htpos t ht').le (by norm_num : (0 : ℝ) ≤ 4)).mpr ht.2
          norm_num at hsq
          exact mul_le_mul hsq (by linarith) (hfactor t ht').le (by norm_num)
    _ ≤ ∫ t in (3 : ℝ)..x, R t := by
      apply intervalIntegral.integral_mono_interval le_rfl (by norm_num) hx ?_
        (hR.intervalIntegrable_of_Icc hx3)
      exact (ae_restrict_mem measurableSet_Ioc).mono fun t ht =>
        one_div_nonneg.mpr (mul_pos (htpos t (Ioc_subset_Icc_self ht))
          (hDpos t (Ioc_subset_Icc_self ht))).le

end OMA.S_mo_164803

open OMA.S_mo_164803

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_164803.main) := by
  intro h
  let S (t : ℝ) := Real.log t + 1 + 1 / t
  have hS_int (x : ℝ) (hx : 3 ≤ x) : IntervalIntegrable S volume 3 x :=
    ((log_continuousOn_three.add continuousOn_const).add
      (continuousOn_const.div continuousOn_id fun t ht =>
        (show t ≠ 0 by linarith [ht.1]))).intervalIntegrable_of_Icc hx
  have hS_bound : ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t →
      |S t - (1 * Real.log t + 1)| ≤ C * t ^ (-(1 / 4 : ℝ)) := by
    refine ⟨1, fun t ht => ?_⟩
    simp only [S, one_mul, add_sub_cancel_left,
      abs_of_nonneg (one_div_nonneg.mpr (show 0 ≤ t by linarith))]
    simpa only [one_div, Real.rpow_neg_one] using
      Real.rpow_le_rpow_of_exponent_le ht (by norm_num : (-1 : ℝ) ≤ -(1 / 4 : ℝ))
  obtain ⟨C, hC⟩ := isBigO_iff.mp (h 1 1 one_pos one_pos S hS_int hS_bound)
  have hlog : Tendsto (fun x : ℝ => x ^ (-(1 / 4 : ℝ)) * Real.log x) atTop (𝓝 0) := by
    have hratio := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero
    refine hratio.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    simp only [Real.rpow_neg hx, div_eq_mul_inv, mul_comm]
  have hdecay : Tendsto (fun x : ℝ => x ^ (-(1 / 4 : ℝ)) * (1 + Real.log x)) atTop (𝓝 0) := by
    simpa only [mul_add, mul_one, add_zero] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).add hlog
  have hsmall : ∀ᶠ x : ℝ in atTop, C * (x ^ (-(1 / 4 : ℝ)) * (1 + Real.log x)) < 1 / 16 := by
    have hlimit : Tendsto (fun x : ℝ => C * (x ^ (-(1 / 4 : ℝ)) * (1 + Real.log x)))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using hdecay.const_mul C
    exact hlimit.eventually_lt_const (by norm_num)
  have hfalse : ∀ᶠ x : ℝ in atTop, False := by
    filter_upwards [eventually_ge_atTop (4 : ℝ), hC, hsmall] with x hx hbig hsmall
    change ‖I S x - claimed 1 1 x‖ ≤ C * ‖x ^ (-(1 / 4 : ℝ))‖ at hbig
    simp only [Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (show 0 ≤ x by linarith) _)] at hbig
    have hbound : (1 / 16 : ℝ) / (1 + Real.log x) ≤ C * x ^ (-(1 / 4 : ℝ)) := by
      rw [div_div]
      exact (counterexample_remainder_lower hx).trans ((le_abs_self _).trans hbig)
    have hpos : 0 < 1 + Real.log x := by
      linarith [Real.log_nonneg (show 1 ≤ x by linarith)]
    have hlarge := (div_le_iff₀ hpos).mp hbound
    exact (not_lt_of_ge (by simpa only [mul_assoc] using hlarge)) hsmall
  exact hfalse.exists.elim fun _ hx => hx
