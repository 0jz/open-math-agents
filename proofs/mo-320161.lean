import OMAStatements.S_mo_320161
import Mathlib
open OMA.S_mo_320161 MeasureTheory Set Real Filter Topology
private noncomputable def Y (k b t : ℝ) := exp (k*t+b*log t)
private lemma dy (k b t : ℝ) (ht : t ≠ 0) : HasDerivAt (Y k b) (Y k b t * (k+b/t)) t := by
  have h := (((hasDerivAt_id t).const_mul k).add ((hasDerivAt_log ht).const_mul b)).exp
  convert h using 1 <;> first | rfl | simp [Y, div_eq_mul_inv] 
private lemma sol (a d k b : ℝ) (hd : d^2=1) (hk : k^2=1/4) (hb : 2*k*(b+1)=d*a) : Sol a d (a^2+a-b*(b+1)) (Y k b) := by
  intro t ht
  have h := dy k b t ht.ne'
  refine ⟨h.differentiableAt, ?_⟩
  have hh := ((((hasDerivAt_id t).pow 2).const_mul k).add ((hasDerivAt_id t).const_mul b)).mul h
  have eqf : (fun u => u^2 * deriv (Y k b) u) =ᶠ[𝓝 t] (fun u => (k*u^2+b*u)*Y k b u) := by
    filter_upwards [eventually_ne_nhds ht.ne'] with u hu
    rw [(dy k b u hu).deriv]
    field_simp
    <;> ring
  apply HasDerivAt.congr_of_eventuallyEq (f := fun u => (k*u^2+b*u)*Y k b u) _ eqf
  convert hh using 1 <;> try rfl
  simp only [id_eq, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
  field_simp [ht.ne']
  ring_nf at *
  grind
private lemma infBad (b c : ℝ) : ¬ IntegrableOn (fun t => Y (1/2) b t ^ 2) (Ioi c) := by
  intro h
  have hl : Tendsto (fun t : ℝ => log t / t) atTop (𝓝 0) := by
    simpa using (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero)
  have hp := ((tendsto_const_nhds (x := b)).mul hl).eventually (lt_mem_nhds (show -(1/2:ℝ) < b*0 by norm_num))
  obtain ⟨M,hM⟩ := eventually_atTop.1 hp
  let R := max c (max M 0)
  have hh := h.mono_set (Ioi_subset_Ioi (show c ≤ R from le_max_left ..))
  have hi : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioi R) := by
    apply hh.mono' aestronglyMeasurable_const
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have ht' : R < t := ht
    have ht0 : 0 < t := lt_of_le_of_lt (le_trans (le_max_right M 0) (le_max_right c _)) ht'
    have htM := hM t (le_trans (le_trans (le_max_left M 0) (le_max_right c _)) ht'.le)
    change -(1/2:ℝ) < b*(log t/t) at htM
    rw [← mul_div_assoc, lt_div_iff₀ ht0] at htM
    have he := Real.add_one_le_exp ((1/2:ℝ)*t+b*log t)
    simp only [norm_one, Y]
    nlinarith [sq_nonneg (exp ((1/2:ℝ)*t+b*log t)-1)]
  simpa [integrableOn_const_iff, Real.volume_Ioi] using hi
private lemma zeroBad (a k c : ℝ) (ha : 0<a) (hc : 0<c) (hk : -1 ≤ k) : ¬ IntegrableOn (fun t => Y k (-a-1) t ^ 2) (Ioo 0 c) := by
  intro h
  let C := min c 1
  have hC : 0<C := lt_min hc zero_lt_one
  have hh := h.mono_set (Ioo_subset_Ioo le_rfl (min_le_left c 1))
  have hi : IntegrableOn (fun t : ℝ => t⁻¹) (Ioo 0 C) := by
    apply (hh.const_mul (exp 2)).mono' (by fun_prop)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    obtain ⟨ht0, htC⟩ := ht
    have ht1 := lt_of_lt_of_le htC (min_le_right c 1)
    have hl := Real.log_nonpos ht0.le ht1.le
    change ‖t⁻¹‖ ≤ exp 2 * Y k (-a-1) t ^ 2
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht0), show t⁻¹ = exp (-log t) by rw [Real.exp_neg, Real.exp_log ht0]]
    simp only [Real.exp_log ht0, Y, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    push_cast
    nlinarith [mul_nonneg (by linarith : 0 ≤ k+1) ht0.le, mul_nonpos_of_nonneg_of_nonpos ha.le hl]
  have hint := (intervalIntegrable_iff_integrableOn_Ioo_of_le hC.le).2 hi
  have hm : (0:ℝ) ∈ uIcc 0 C := left_mem_uIcc
  first | exact (intervalIntegrable_inv_iff.mp hint) hm | exact (intervalIntegrable_inv_iff hC.ne).mp hint hm | exact (intervalIntegral.intervalIntegrable_inv_iff hC.ne).mp hint hm | exact (intervalIntegrable_inv_iff.mp hint).resolve_left hC.ne hm
theorem OMA.solution : type_of% @OMA.S_mo_320161.main := by
  intro a ha d hd
  have hd2 : d^2=1 := by rcases hd with rfl|rfl <;> norm_num
  constructor
  · refine ⟨_,_, sol a d (-d/2) (-a-1) hd2 (by nlinarith) (by ring), ?_⟩
    intro c hc
    apply zeroBad _ _ _ ha hc
    rcases hd with rfl|rfl <;> norm_num
  · refine ⟨_,_, sol a d (1/2) (d*a-1) hd2 (by norm_num) (by ring), ?_⟩
    intro c hc
    exact infBad _ _
