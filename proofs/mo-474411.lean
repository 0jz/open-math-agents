import OMAStatements.S_mo_474411
import Mathlib

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_474411.main := by
  intro g x hg
  set G : ℝ → ℝ := fun t => ∫ s in (0:ℝ)..t, g s with hGdef
  have hG : ∀ t, HasDerivAt G (g t) t := fun t => (hg.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun t => (hG t).continuousAt
  have hcont : ∀ b : ℝ, Continuous fun s => s * g s + G s + b := fun b => by fun_prop
  have L : ∀ b t : ℝ, ∫ s in (0:ℝ)..t, (s * g s + G s + b) = t * G t + b * t := by
    intro b t
    have hd : ∀ s ∈ uIcc (0:ℝ) t, HasDerivAt (fun s => s * G s + b * s) (s * g s + G s + b) s := by
      intro s _
      have := ((hasDerivAt_id' s).mul (hG s)).add ((hasDerivAt_id' s).const_mul b)
      exact this.congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((hcont b).intervalIntegrable _ _)]
    simp
  constructor
  · rintro ⟨hxc, ⟨M, hM⟩, hx⟩
    set y : ℝ → ℝ := fun t => x t - (t * g t + G t) with hy
    have hxi : ∀ t ∈ Ioc (0:ℝ) 1, IntervalIntegrable x volume 0 t := by
      intro t ht
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le]
      exact IntegrableOn.of_bound measure_Ioc_lt_top
        ((hxc.mono (Ioc_subset_Ioc_right ht.2)).aestronglyMeasurable measurableSet_Ioc) M
        (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => by
          simpa using hM s ⟨hs.1, hs.2.trans ht.2⟩)
    have hyi : ∀ t ∈ Ioc (0:ℝ) 1, IntervalIntegrable y volume 0 t := fun t ht =>
      (hxi t ht).sub ((by fun_prop : Continuous fun s => s * g s + G s).intervalIntegrable _ _)
    have hyc : ContinuousOn y (Ioc 0 1) :=
      hxc.sub ((by fun_prop : Continuous fun t => t * g t + G t).continuousOn)
    have hH : ∀ t ∈ Ioc (0:ℝ) 1, ∫ s in (0:ℝ)..t, y s = t * y t := by
      intro t ht
      have e1 := hx t ht
      have ht0 : t ≠ 0 := ht.1.ne'
      have e2 : ∫ s in (0:ℝ)..t, y s = (∫ s in (0:ℝ)..t, x s) - t * G t := by
        rw [hy, intervalIntegral.integral_sub (hxi t ht) ((by fun_prop : Continuous fun s => s * g s + G s).intervalIntegrable _ _)]
        have := L 0 t
        simp only [add_zero, zero_mul] at this
        rw [this]
      rw [e2]
      have e3 : (∫ s in (0:ℝ)..t, x s) = t * (x t - t * g t) := by
        field_simp at e1 ⊢; linarith
      rw [e3, hy]; ring
    have hderiv : ∀ s ∈ Ioo (0:ℝ) 1,
        HasDerivAt (fun u => (∫ v in (0:ℝ)..u, y v) / u) 0 s := by
      intro s hs
      have hsm : StronglyMeasurableAtFilter y (nhds s) volume :=
        (hyc.mono Ioo_subset_Ioc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs
      have hca : ContinuousAt y s :=
        (hyc.mono Ioo_subset_Ioc_self).continuousAt (isOpen_Ioo.mem_nhds hs)
      have h1 := intervalIntegral.integral_hasDerivAt_right (hyi s ⟨hs.1, hs.2.le⟩) hsm hca
      have h2 := h1.div (hasDerivAt_id' s) hs.1.ne'
      exact h2.congr_deriv (by rw [hH s ⟨hs.1, hs.2.le⟩]; ring)
    have hconst : ∀ t ∈ Ioc (0:ℝ) 1, y 1 = y t := by
      intro t ht
      have := constant_of_has_deriv_right_zero (f := y) (a := t) (b := 1)
        (hyc.mono (Icc_subset_Ioc_iff ht.2 |>.2 ⟨ht.1, le_rfl⟩)) ?_ 1 ⟨ht.2, le_rfl⟩
      · exact this
      · intro s hs
        have hs' : s ∈ Ioo (0:ℝ) 1 := ⟨ht.1.trans_le hs.1, hs.2⟩
        have hev : y =ᶠ[nhds s] fun u => (∫ v in (0:ℝ)..u, y v) / u := by
          filter_upwards [isOpen_Ioo.mem_nhds hs'] with u hu
          rw [hH u ⟨hu.1, hu.2.le⟩]; field_simp [hu.1.ne']
        exact ((hderiv s hs').congr_of_eventuallyEq hev).hasDerivWithinAt
    refine ⟨y 1, fun t ht => ?_⟩
    rw [hconst t ht, hy]; ring
  · rintro ⟨b, hb⟩
    have hc : Continuous fun s => s * g s + G s + b := hcont b
    refine ⟨(hc.continuousOn).congr hb, ?_, ?_⟩
    · obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
        hc.continuousOn
      exact ⟨M, fun t ht => by
        rw [hb t ht]; simpa using hM t ⟨ht.1.le, ht.2⟩⟩
    · intro t ht
      have e : ∫ s in (0:ℝ)..t, x s = ∫ s in (0:ℝ)..t, (s * g s + G s + b) := by
        apply intervalIntegral.integral_congr_ae
        refine Filter.Eventually.of_forall fun s hs => ?_
        rw [uIoc_of_le ht.1.le] at hs
        exact hb s ⟨hs.1, hs.2.trans ht.2⟩
      rw [e, L b t, hb t ht]
      field_simp [ht.1.ne']
      ring

