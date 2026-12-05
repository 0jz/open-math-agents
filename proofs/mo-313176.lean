import OMAStatements.S_mo_313176

open Filter Set Real
open scoped Topology

namespace OMA

theorem logSqDeriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun y : ℝ => (log y)^2) (2 * log t / t) t := by
  have hp := (Real.hasDerivAt_log ht.ne').pow 2
  change HasDerivAt (fun y : ℝ => (log y)^2) _ t at hp
  convert hp using 1 <;> norm_num [div_eq_mul_inv]

theorem logSqAnti : StrictAntiOn (fun t : ℝ => 2 * log t / t) (Ici (exp 1)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _) ?_ ?_
  · intro t ht
    have ht0 : 0 < t := (exp_pos 1).trans_le ht
    exact (((Real.hasDerivAt_log ht0.ne').const_mul 2).div
      (hasDerivAt_id t) ht0.ne').continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    have ht0 : 0 < t := (exp_pos 1).trans ht
    have hd := ((Real.hasDerivAt_log ht0.ne').const_mul 2).div
      (hasDerivAt_id t) ht0.ne'
    change HasDerivAt (fun y : ℝ => 2 * log y / y) _ t at hd
    rw [hd.deriv]
    apply div_neg_of_neg_of_pos _ (sq_pos_of_pos ht0)
    have hl : 1 < log t := by
      rw [← log_exp 1]
      exact log_lt_log (exp_pos 1) ht
    change 2 * t⁻¹ * t - 2 * log t * 1 < 0
    rw [mul_assoc, inv_mul_cancel₀ ht0.ne', mul_one, mul_one]
    linarith

theorem logSqLimits :
    Tendsto (fun t : ℝ => 2 * log t / t) atTop (𝓝 0) ∧
    Tendsto (fun t : ℝ => t * (2 * log t / t)) atTop atTop := by
  constructor
  · have h0 : Tendsto (fun t : ℝ => log t / t) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h : Tendsto (fun t : ℝ => 2 * (log t / t)) atTop (𝓝 0) := by
      simpa using h0.const_mul (2 : ℝ)
    simpa only [mul_div_assoc] using h
  · have h : Tendsto (fun t : ℝ => 2 * log t) atTop atTop := by
      exact tendsto_atTop_mono' atTop (by
        filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (0 : ℝ)] with t ht
        linarith) Real.tendsto_log_atTop
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    field_simp

theorem logSqComparison {x : ℝ} (hx : 16 < x) :
    exp ((x + 1 / 4)^2) ≤ exp (x^2) * (exp (x + 1 / 8) - exp x) := by
  have h8 : (8 : ℝ) ≤ exp (x / 2 - 1 / 16) := by
    linarith [add_one_le_exp (x / 2 - 1 / 16)]
  have h8' := mul_le_mul_of_nonneg_left h8 (exp_pos (x / 2 + 1 / 16)).le
  rw [← exp_add, show x / 2 + 1 / 16 + (x / 2 - 1 / 16) = x by ring] at h8'
  have h1 : exp (x / 2 + 1 / 16) ≤ (1 / 8 : ℝ) * exp x := by linarith
  have h2 : (1 / 8 : ℝ) * exp x ≤ exp (x + 1 / 8) - exp x := by
    rw [add_comm x, exp_add]
    have hm := mul_le_mul_of_nonneg_right (add_one_le_exp (1 / 8 : ℝ)) (exp_pos x).le
    linarith
  rw [show (x + 1 / 4)^2 = x^2 + (x / 2 + 1 / 16) by ring, exp_add]
  exact mul_le_mul_of_nonneg_left (h1.trans h2) (exp_pos _).le

theorem eventualRightInvOfUpper (g : ℝ → ℝ) (hg : Continuous g)
    (hu : ∀ s : ℝ, ∃ t : ℝ, 0 ≤ t ∧ s ≤ g t) :
    ∀ᶠ s in atTop, g (Function.invFun g s) = s := by
  filter_upwards [eventually_ge_atTop (g 0)] with s hs
  obtain ⟨t, ht, hst⟩ := hu s
  obtain ⟨u, _, hsu⟩ := intermediate_value_Icc ht hg.continuousOn (show s ∈ Icc (g 0) (g t) from ⟨hs, hst⟩)
  exact Function.invFun_eq ⟨u, hsu⟩

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_313176.main) := by
  intro h
  let e := exp 1
  have he0 : 0 < e := exp_pos _
  let p : ℝ → ℝ := fun t => 1 + (2 / e) * (t - e) - (t - e)^2
  let f : ℝ → ℝ := fun t => if t < e then p t else (log t)^2
  have hleft (t : ℝ) (ht : t ≤ e) : f t = p t := by
    rcases ht.lt_or_eq with ht | rfl
    · simp [f, ht]
    · simp [f, p, e]
  have hright (t : ℝ) (ht : e ≤ t) : f t = (log t)^2 := by
    simp [f, not_lt_of_ge ht]
  have hp (t : ℝ) : HasDerivAt p (2 / e - 2 * (t - e)) t := by
    have hd := (hasDerivAt_id t).sub_const e
    have hd' := ((hd.const_mul (2 / e)).const_add 1).sub (hd.pow 2)
    change HasDerivAt p _ t at hd'
    convert hd' using 1 <;> norm_num [id]
  have hdl (t : ℝ) (ht : t ≤ e) : HasDerivAt f (2 / e - 2 * (t - e)) t := by
    rcases ht.lt_or_eq with ht | rfl
    · apply (hp t).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds ht] with y hy
      exact hleft y (le_of_lt hy)
    · have hL : HasDerivWithinAt f (2 / e - 2 * (e - e)) (Iic e) e :=
        (hp e).hasDerivWithinAt.congr (fun y hy => hleft y hy) (hleft e le_rfl)
      have hd := OMA.logSqDeriv he0
      have hR : HasDerivWithinAt f (2 / e - 2 * (e - e)) (Ioi e) e := by
        have hr := hd.hasDerivWithinAt.congr (s := Ioi e)
          (fun y (hy : e < y) => hright y hy.le) (hright e le_rfl)
        simpa [show log e = 1 from log_exp 1] using hr
      simpa only [Iic_union_Ioi, hasDerivWithinAt_univ] using hL.union hR
  have hdr (t : ℝ) (ht : e ≤ t) : HasDerivAt f (2 * log t / t) t := by
    rcases ht.lt_or_eq with ht | ht
    · apply (OMA.logSqDeriv (he0.trans ht)).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds ht] with y hy
      exact hright y (le_of_lt hy)
    · subst t
      simpa [show log e = 1 from log_exp 1] using hdl e le_rfl
  have hdiff : Differentiable ℝ f := by
    intro t
    rcases le_total t e with ht | ht
    · exact (hdl t ht).differentiableAt
    · exact (hdr t ht).differentiableAt
  have hpos (t : ℝ) : 0 < deriv f t := by
    rcases le_total t e with ht | ht
    · rw [(hdl t ht).deriv]
      linarith [div_pos (by norm_num : (0 : ℝ) < 2) he0]
    · rw [(hdr t ht).deriv]
      have ht0 := he0.trans_le ht
      have hl : 1 ≤ log t := (le_log_iff_exp_le ht0).2 ht
      positivity
  have hlanti {x y : ℝ} (hxy : x < y) (hy : y ≤ e) : deriv f y < deriv f x := by
    rw [(hdl y hy).deriv, (hdl x (hxy.le.trans hy)).deriv]
    linarith
  have hranti {x y : ℝ} (hx : e ≤ x) (hxy : x < y) : deriv f y < deriv f x := by
    rw [(hdr y (hx.trans hxy.le)).deriv, (hdr x hx).deriv]
    exact OMA.logSqAnti hx (hx.trans hxy.le) hxy
  have hanti : StrictAnti (deriv f) := by
    intro x y hxy
    by_cases hy : y ≤ e
    · exact hlanti hxy hy
    by_cases hx : e ≤ x
    · exact hranti hx hxy
    exact (hranti le_rfl (lt_of_not_ge hy)).trans (hlanti (lt_of_not_ge hx) le_rfl)
  have hc := StrictAnti.strictConcaveOn_univ_of_deriv hdiff.continuous hanti
  have heq : deriv f =ᶠ[atTop] (fun t : ℝ => 2 * log t / t) := by
    filter_upwards [eventually_ge_atTop e] with t ht
    exact (hdr t ht).deriv
  have h0 := OMA.logSqLimits.1.congr' heq.symm
  have ht : Tendsto (fun t => t * deriv f t) atTop atTop := by
    apply OMA.logSqLimits.2.congr'
    filter_upwards [heq] with t ht
    rw [ht]
  let F : ℝ → ℝ := fun t => exp (f t)
  let H : ℝ → ℝ := fun t => ∫ u in e..t, F u
  have hF : Continuous F := continuous_exp.comp hdiff.continuous
  have hH (t : ℝ) : HasDerivAt H (F t) t :=
    intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable _ _)
      (hF.stronglyMeasurableAtFilter _ _) hF.continuousAt
  have hFm : StrictMono F := Real.exp_strictMono.comp (strictMono_of_deriv_pos hpos)
  have hHm : StrictMono H := strictMono_of_hasDerivAt_pos hH (fun t => exp_pos _)
  have hHcont : Continuous H := continuous_iff_continuousAt.mpr fun t => (hH t).continuousAt
  have hHz : H e = 0 := intervalIntegral.integral_same
  let u : ℝ → ℝ := fun x => exp x
  let v : ℝ → ℝ := fun x => exp (x + 1 / 8)
  let w : ℝ → ℝ := fun x => exp (x + 1 / 4)
  let s : ℝ → ℝ := fun x => F (w x)
  have hs {x : ℝ} (hx : 16 < x) : s x = exp ((x + 1 / 4)^2) := by
    have hw : e ≤ w x := exp_le_exp.mpr (by linarith)
    change exp (f (w x)) = _
    rw [hright _ hw]
    simp [w]
  have hst : Tendsto s atTop atTop := by
    apply tendsto_atTop_mono' atTop _ Real.tendsto_exp_atTop
    filter_upwards [eventually_gt_atTop (16 : ℝ)] with x hx
    rw [hs hx]
    apply exp_le_exp.mpr
    nlinarith [sq_nonneg (x - 1)]
  have hcomp {x : ℝ} (hx : 16 < x) : s x ≤ H (v x) := by
    have hu : e ≤ u x := exp_le_exp.mpr (by linarith)
    have huv : u x < v x := exp_lt_exp.mpr (by linarith)
    obtain ⟨z, hz, hm⟩ := exists_hasDerivAt_eq_slope H F huv hHcont.continuousOn
      (fun t _ => hH t)
    have hsub : F (u x) * (v x - u x) ≤ H (v x) - H (u x) := by
      exact (le_div_iff₀ (sub_pos.mpr huv)).mp (hm ▸ (hFm hz.1).le)
    have hFu : F (u x) = exp (x^2) := by
      change exp (f (u x)) = _
      rw [hright _ hu]
      simp [u]
    calc
      s x ≤ F (u x) * (v x - u x) := by
        rw [hs hx, hFu]
        exact OMA.logSqComparison hx
      _ ≤ H (v x) := by linarith [hHm.monotone hu, hHz]
  have hUpper (b : ℝ) : ∃ x, 16 < x ∧ b ≤ s x :=
    ((eventually_gt_atTop (16 : ℝ)).and (hst.eventually_ge_atTop b)).exists
  have hFi := OMA.eventualRightInvOfUpper F hF (fun b => by
    obtain ⟨x, _, hxb⟩ := hUpper b
    exact ⟨w x, (exp_pos _).le, hxb⟩)
  have hHi := OMA.eventualRightInvOfUpper H hHcont (fun b => by
    obtain ⟨x, hx, hxb⟩ := hUpper b
    exact ⟨v x, (exp_pos _).le, hxb.trans (hcomp hx)⟩)
  have hlim := h f H hc hdiff hpos h0 ht hH (Function.invFun F) (Function.invFun H) hFi hHi
  have hlt : exp (-(1 / 8 : ℝ)) < 1 := by
    rw [← exp_zero, exp_lt_exp]
    norm_num
  have hev : ∀ᶠ y in atTop, exp (-(1 / 8 : ℝ)) < Function.invFun H y / Function.invFun F y :=
    hlim.eventually (Ioi_mem_nhds hlt)
  obtain ⟨x, hx, hinv, hratio⟩ := ((eventually_gt_atTop (16 : ℝ)).and
    ((hst.eventually hHi).and (hst.eventually hev))).exists
  have hv' : Function.invFun H (s x) ≤ v x := by
    by_contra! hn
    exact (hcomp hx).not_gt ((hHm hn).trans_eq hinv)
  have hr : Function.invFun H (s x) / Function.invFun F (s x) ≤ exp (-(1 / 8 : ℝ)) := by
    rw [show Function.invFun F (s x) = w x from Function.leftInverse_invFun hFm.injective (w x)]
    apply (div_le_iff₀ (exp_pos _)).2
    refine hv'.trans ?_
    dsimp only [v, w]
    rw [← exp_add]
    exact exp_le_exp.mpr (by linarith)
  exact hr.not_gt hratio