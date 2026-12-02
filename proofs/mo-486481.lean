import OMAStatements.S_mo_486481
import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal
open OMA.S_mo_486481
private def R (f : ℝ → ℝ) : ℝ → ℝ := fun x => f (-x)
private theorem kr (t : ℝ) (f : ℝ → ℝ) (hf : AEStronglyMeasurable f volume) : K t (R f) ≤ K t f := by
  unfold K
  refine le_iInf fun g => le_iInf fun hg => ?_
  have hm : MeasurePreserving (fun x : ℝ => -x) volume volume := Measure.measurePreserving_neg _
  refine (iInf₂_le (R g) (hg.comp_measurePreserving hm)).trans ?_
  have h1 := eLpNorm_comp_measurePreserving hg hm (p := 2)
  have h2 := eLpNorm_comp_measurePreserving (hf.sub hg) hm (p := 4)
  change eLpNorm (g ∘ Neg.neg) 2 volume + _ * eLpNorm ((f-g) ∘ Neg.neg) 4 volume ≤ _
  rw [h1,h2]
private noncomputable def f : ℝ → ℝ := (Ioi 1).indicator (fun x : ℝ => x ^ (-(1/2:ℝ)))
private theorem fm : Measurable f := by unfold f; apply Measurable.indicator _ measurableSet_Ioi; fun_prop
private theorem good : Orlicz f := by
  refine ⟨fm.aestronglyMeasurable, 1, one_pos, ?_⟩
  have h := (integrable_indicator_iff measurableSet_Ioi).2 (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) (c := 1) one_pos)
  apply h.congr
  filter_upwards with x
  symm
  by_cases hx : 1 < x
  · have hx' : 0 < x := by linarith
    simp [A, f, Set.indicator_of_mem, hx, hx', abs_of_nonneg (Real.rpow_nonneg hx'.le _), ← Real.rpow_mul_natCast hx'.le]
    norm_num
  · simp [A, f, Set.indicator, hx, Set.mem_Ioi]
private theorem bad : ¬ Orlicz (R f) := by
  rintro ⟨_, c, hc, hi⟩
  have hm : MeasurePreserving (fun x : ℝ => -x) volume volume := Measure.measurePreserving_neg _
  have hr := (hm.integrable_comp hi.aestronglyMeasurable).2 hi
  have hh := (hr.const_mul (c^2)).integrableOn (s := Ioi (1:ℝ))
  have hd : IntegrableOn (fun x : ℝ => x ^ (-1:ℝ)) (Ioi 1) volume := by
    apply hh.congr_fun _ measurableSet_Ioi
    intro x hx
    change 1 < x at hx
    have hx' : 0 < x := by linarith
    simp [Function.comp_def, R, A, f, Set.indicator, hx, Set.mem_Ioi, not_lt.mpr (neg_nonpos.mpr hx'.le), abs_of_nonneg (Real.rpow_nonneg hx'.le _), div_pow, hc.ne', ← Real.rpow_mul_natCast hx'.le]
    field_simp
  have := (integrableOn_Ioi_rpow_iff one_pos).1 hd
  linarith
theorem OMA.solution : type_of% @OMA.S_mo_486481.main := by
  intro ⟨ρ, _, h⟩
  apply bad
  apply (h _).mp
  obtain ⟨hm, hi⟩ := (h _).mpr good
  refine ⟨hm.comp_measurePreserving (Measure.measurePreserving_neg _), lt_of_le_of_lt (lintegral_mono fun t => ?_) hi⟩
  gcongr
  exact kr _ _ hm
