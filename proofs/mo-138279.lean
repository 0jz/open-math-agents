import OMAStatements.S_mo_138279
import Mathlib

namespace OMA.S_mo_138279

theorem solution_aux : type_of% @OMA.S_mo_138279.main := by
  intro X E _ _ _ _ _ s e hstar Z _ f p hf hp hp0
  let b0 : E := (e OnePoint.infty).val
  let d : OnePoint X → ℝ := fun y => ‖(e y).val - b0‖
  have hd_cont : Continuous d :=
    ((continuous_subtype_val.comp e.continuous).sub continuous_const).norm
  have hd_nonneg : ∀ y, 0 ≤ d y := fun y => norm_nonneg _
  have hd_inf : d OnePoint.infty = 0 := by simp [d, b0]
  let h : unitInterval × OnePoint X → E := fun q =>
    if d q.2 = 0 then b0
    else (1 - min (q.1 : ℝ) (d q.2) / d q.2) • ((e q.2).val - b0) + b0
  have hh_mem : ∀ q, h q ∈ s := fun q => by
    dsimp only [h]
    split_ifs with h0
    · exact (e OnePoint.infty).2
    · have hdpos : 0 < d q.2 := lt_of_le_of_ne (hd_nonneg q.2) (Ne.symm h0)
      set a : ℝ := min (q.1 : ℝ) (d q.2) / d q.2
      have ha0 : 0 ≤ a := div_nonneg (le_min q.1.2.1 (hd_nonneg q.2)) (le_of_lt hdpos)
      have ha1 : a ≤ 1 := (div_le_one hdpos).mpr (min_le_right _ _)
      have hb0 : 0 ≤ 1 - a := sub_nonneg.mpr ha1
      have hab : a + (1 - a) = 1 := by ring
      have heq : (1 - a) • ((e q.2).val - b0) + b0 = a • b0 + (1 - a) • (e q.2).val := by
        module
      rw [heq]
      exact hstar (e q.2).2 ha0 hb0 hab
  have hh_cont : Continuous h := by
    rw [continuous_iff_continuousAt]
    intro q0
    by_cases h0 : d q0.2 = 0
    · have hval : h q0 = b0 := by simp [h, h0]
      rw [ContinuousAt, hval, Metric.tendsto_nhds]
      intro ε hε
      have hnhds : {q : unitInterval × OnePoint X | d q.2 < ε} ∈ nhds q0 := by
        have hopen : IsOpen {q : unitInterval × OnePoint X | d q.2 < ε} :=
          isOpen_Iio.preimage (hd_cont.comp continuous_snd)
        exact hopen.mem_nhds (by simp [h0, hε])
      filter_upwards [hnhds] with q hq
      rw [dist_eq_norm]
      dsimp only [h]
      split_ifs with hdq
      · simp [hε]
      · rw [add_sub_cancel_right, norm_smul]
        have hdpos : 0 < d q.2 := lt_of_le_of_ne (hd_nonneg q.2) (Ne.symm hdq)
        have ha0 : 0 ≤ min (q.1 : ℝ) (d q.2) / d q.2 :=
          div_nonneg (le_min q.1.2.1 (hd_nonneg q.2)) (le_of_lt hdpos)
        have ha1 : min (q.1 : ℝ) (d q.2) / d q.2 ≤ 1 :=
          (div_le_one hdpos).mpr (min_le_right _ _)
        have hnorm_le : ‖1 - min (q.1 : ℝ) (d q.2) / d q.2‖ ≤ 1 := by
          rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ha1)]
          linarith
        calc ‖1 - min (q.1 : ℝ) (d q.2) / d q.2‖ * d q.2 ≤ 1 * d q.2 :=
              mul_le_mul_of_nonneg_right hnorm_le (le_of_lt hdpos)
          _ = d q.2 := one_mul _
          _ < ε := hq
    · have hopen : IsOpen {q : unitInterval × OnePoint X | d q.2 ≠ 0} :=
        isOpen_ne.preimage (hd_cont.comp continuous_snd)
      have hc1 : ContinuousAt (fun q : unitInterval × OnePoint X =>
          (1 - min (q.1 : ℝ) (d q.2) / d q.2) • ((e q.2).val - b0) + b0) q0 := by
        have ht : ContinuousAt (fun q : unitInterval × OnePoint X => (q.1 : ℝ)) q0 :=
          (continuous_subtype_val.comp continuous_fst).continuousAt
        have hd : ContinuousAt (fun q : unitInterval × OnePoint X => d q.2) q0 :=
          (hd_cont.comp continuous_snd).continuousAt
        have he : ContinuousAt (fun q : unitInterval × OnePoint X => (e q.2).val - b0) q0 :=
          (((continuous_subtype_val.comp e.continuous).comp continuous_snd).sub continuous_const).continuousAt
        exact ((continuousAt_const.sub ((ht.min hd).div hd h0)).smul he).add continuousAt_const
      refine hc1.congr ?_
      filter_upwards [hopen.mem_nhds h0] with q hq
      simp only [h, if_neg hq]
  have hh_zero : ∀ y, h (0, y) = (e y).val := fun y => by
    dsimp only [h]
    split_ifs with h0
    · have : (e y).val - b0 = 0 := norm_eq_zero.mp h0
      exact (sub_eq_zero.mp this).symm
    · have hmin : min (0 : ℝ) (d y) = 0 := min_eq_left (hd_nonneg y)
      simp [hmin]
  have hh_eq : ∀ q : unitInterval × OnePoint X, (q.1 : ℝ) = d q.2 → h q = b0 := fun q hq => by
    dsimp only [h]
    split_ifs with h0
    · rfl
    · rw [hq, min_self, div_self h0, sub_self, zero_smul, zero_add]
  let hSub : unitInterval × OnePoint X → s := fun q => ⟨h q, hh_mem q⟩
  have hhSub_cont : Continuous hSub := hh_cont.subtype_mk hh_mem
  let tSub : unitInterval × OnePoint X → unitInterval := fun q =>
    ⟨max ((q.1 : ℝ) - d q.2) 0, le_max_right _ _,
      max_le (by linarith [q.1.2.2, hd_nonneg q.2]) zero_le_one⟩
  have htSub_cont : Continuous tSub := by
    refine Continuous.subtype_mk ?_ _
    exact (((continuous_subtype_val.comp continuous_fst).sub
      (hd_cont.comp continuous_snd)).max continuous_const)
  let F1 : unitInterval × OnePoint X → Z := fun q => f (e.symm (hSub q))
  let F2 : unitInterval × OnePoint X → Z := fun q => p (tSub q)
  let F : unitInterval × OnePoint X → Z := fun q => if (q.1 : ℝ) ≤ d q.2 then F1 q else F2 q
  have hF1_cont : Continuous F1 := hf.comp (e.symm.continuous.comp hhSub_cont)
  have hF2_cont : Continuous F2 := hp.comp htSub_cont
  have hF_cont : Continuous F := by
    refine Continuous.if_le hF1_cont hF2_cont
      (continuous_subtype_val.comp continuous_fst) (hd_cont.comp continuous_snd) ?_
    intro q hq
    have hh1 : hSub q = e OnePoint.infty := Subtype.ext (hh_eq q hq)
    have ht1 : tSub q = 0 := by
      apply Subtype.ext
      simp [tSub, hq]
    simp only [F1, F2, hh1, ht1, Homeomorph.symm_apply_apply, hp0]
  refine ⟨F, hF_cont, ?_, ?_⟩
  · intro y
    have hle : ((0 : unitInterval) : ℝ) ≤ d y := hd_nonneg y
    simp only [F, if_pos hle, F1]
    have hh1 : hSub (0, y) = e y := Subtype.ext (hh_zero y)
    rw [hh1, Homeomorph.symm_apply_apply]
  · intro t
    dsimp only [F]
    split_ifs with hle
    · rw [hd_inf] at hle
      have ht0 : t = 0 := Subtype.ext (le_antisymm hle t.2.1)
      subst ht0
      have hh1 : hSub (0, OnePoint.infty) = e OnePoint.infty :=
        Subtype.ext (hh_zero OnePoint.infty)
      simp only [F1, hh1, Homeomorph.symm_apply_apply, hp0]
    · have ht1 : tSub (t, OnePoint.infty) = t := by
        apply Subtype.ext
        simp [tSub, hd_inf, max_eq_left t.2.1]
      simp only [F2, ht1]

end OMA.S_mo_138279

theorem OMA.solution : type_of% @OMA.S_mo_138279.main := OMA.S_mo_138279.solution_aux
