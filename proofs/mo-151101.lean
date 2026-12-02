import OMAStatements.S_mo_151101
import Mathlib

open OMA.S_mo_151101 MeasureTheory
open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_151101.main := by
  intro C hC_comp hC_conv h0C hvol R hR hCR a b f hf_nn hf_int hf_one
  set A : ℝ := max a 0
  set B : ℝ := max b 0
  have hA_nn : 0 ≤ A := le_max_right _ _
  have hB_nn : 0 ≤ B := le_max_right _ _
  have haA : a ≤ A := le_max_left _ _
  have hbB : b ≤ B := le_max_left _ _
  have hC_meas : MeasurableSet C := hC_comp.isClosed.measurableSet
  have hC_fin : volume C ≠ ⊤ := by rw [hvol]; exact ENNReal.one_ne_top
  have : IsFiniteMeasure (volume.restrict C) := ⟨by simp [hvol]⟩
  have hC_real : volume.real C = 1 := by simp [Measure.real, hvol]
  have hone_int : IntegrableOn (fun _ : Plane => (1 : ℝ)) C := integrableOn_const hC_fin
  have hsqrt_int : IntegrableOn (fun x => Real.sqrt (f x)) C := by
    have hdom : IntegrableOn (fun x => (f x + 1) / 2) C := (hf_int.add hone_int).div_const 2
    refine hdom.mono' (Real.continuous_sqrt.comp_aestronglyMeasurable hf_int.aestronglyMeasurable) ?_
    filter_upwards [hf_nn] with x hx
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hsq : Real.sqrt (f x) ^ 2 = f x := Real.sq_sqrt hx
    nlinarith [sq_nonneg (Real.sqrt (f x) - 1)]
  have hnf_int : IntegrableOn (fun x => ‖x‖ * f x) C := by
    have hdom : IntegrableOn (fun x => R * f x) C := hf_int.const_mul R
    refine hdom.mono' (continuous_norm.aestronglyMeasurable.mul hf_int.aestronglyMeasurable) ?_
    filter_upwards [hf_nn, ae_restrict_mem hC_meas] with x hx hxC
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg x) hx)]
    exact mul_le_mul_of_nonneg_right (hCR x hxC) hx
  have hcomb_int : ∀ c1 c2 : ℝ, IntegrableOn (fun x => c1 * Real.sqrt (f x) + c2 * ‖x‖ * f x) C := by
    intro c1 c2
    have h1 : IntegrableOn (fun x => c1 * Real.sqrt (f x)) C := hsqrt_int.const_mul c1
    have h2 : IntegrableOn (fun x => c2 * ‖x‖ * f x) C := by
      have heq : (fun x => c2 * ‖x‖ * f x) = (fun x => c2 * (‖x‖ * f x)) :=
        funext fun x => mul_assoc _ _ _
      rw [heq]
      exact hnf_int.const_mul c2
    exact h1.add h2
  have hstep1 : (∫ x in C, a * Real.sqrt (f x) + b * ‖x‖ * f x) ≤
      (∫ x in C, A * Real.sqrt (f x) + B * ‖x‖ * f x) := by
    refine integral_mono_ae (hcomb_int a b) (hcomb_int A B) ?_
    filter_upwards [hf_nn] with x hx
    have h1 : a * Real.sqrt (f x) ≤ A * Real.sqrt (f x) :=
      mul_le_mul_of_nonneg_right haA (Real.sqrt_nonneg _)
    have h2 : b * ‖x‖ * f x ≤ B * ‖x‖ * f x := by
      have : b * (‖x‖ * f x) ≤ B * (‖x‖ * f x) :=
        mul_le_mul_of_nonneg_right hbB (mul_nonneg (norm_nonneg x) hx)
      linarith
    linarith
  have hstep2 : (∫ x in C, A * Real.sqrt (f x) + B * ‖x‖ * f x) ≤
      A + B * R - A * (B * R) / (8 * (A + B * R)) := by
    by_cases hA0 : A = 0
    · rw [hA0]
      simp only [zero_mul, zero_add, zero_div, sub_zero]
      have hint1 : IntegrableOn (fun x => B * ‖x‖ * f x) C := by
        have heq : (fun x => B * ‖x‖ * f x) = (fun x => B * (‖x‖ * f x)) :=
          funext fun x => mul_assoc _ _ _
        rw [heq]; exact hnf_int.const_mul B
      have hint2 : IntegrableOn (fun x => B * R * f x) C := hf_int.const_mul (B * R)
      calc (∫ x in C, B * ‖x‖ * f x) ≤ ∫ x in C, B * R * f x := by
            refine integral_mono_ae hint1 hint2 ?_
            filter_upwards [hf_nn, ae_restrict_mem hC_meas] with x hx hxC
            have : ‖x‖ * f x ≤ R * f x := mul_le_mul_of_nonneg_right (hCR x hxC) hx
            nlinarith
        _ = B * R * ∫ x in C, f x := integral_const_mul _ _
        _ = B * R := by rw [hf_one, mul_one]
    · by_cases hBR0 : B * R = 0
      · rw [hBR0]
        simp only [add_zero, mul_zero, zero_div, sub_zero]
        have hBnorm : ∀ x ∈ C, B * ‖x‖ = 0 := fun x hxC => by
          rcases mul_eq_zero.mp hBR0 with hB0 | hR0
          · rw [hB0, zero_mul]
          · have : ‖x‖ = 0 := le_antisymm (hR0 ▸ hCR x hxC) (norm_nonneg x)
            rw [this, mul_zero]
        have hint2 : IntegrableOn (fun x => A * ((f x + 1) / 2)) C :=
          ((hf_int.add hone_int).div_const 2).const_mul A
        calc (∫ x in C, A * Real.sqrt (f x) + B * ‖x‖ * f x)
            ≤ ∫ x in C, A * ((f x + 1) / 2) := by
              refine integral_mono_ae (hcomb_int A B) hint2 ?_
              filter_upwards [hf_nn, ae_restrict_mem hC_meas] with x hx hxC
              rw [hBnorm x hxC, zero_mul, add_zero]
              have hsq : Real.sqrt (f x) ^ 2 = f x := Real.sq_sqrt hx
              have hle : Real.sqrt (f x) ≤ (f x + 1) / 2 := by
                nlinarith [sq_nonneg (Real.sqrt (f x) - 1)]
              exact mul_le_mul_of_nonneg_left hle hA_nn
          _ = A * ∫ x in C, (f x + 1) / 2 := integral_const_mul _ _
          _ = A * ((∫ x in C, f x) / 2 + (∫ _x in C, (1 : ℝ)) / 2) := by
              congr 1
              have hadd : (fun x => (f x + 1) / 2) = (fun x => f x / 2 + (1 : ℝ) / 2) := by
                funext x; ring
              rw [hadd, integral_add (hf_int.div_const 2) (hone_int.div_const 2),
                integral_div, integral_div]
          _ = A := by
              rw [hf_one, setIntegral_const, smul_eq_mul, mul_one, hC_real]; ring
      · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
        have hBR_pos : 0 < B * R := lt_of_le_of_ne (mul_nonneg hB_nn hR) (Ne.symm hBR0)
        let C' : Set Plane := (1 / 2 : ℝ) • C
        have hC'_sub : C' ⊆ C := by
          rintro y ⟨x, hxC, rfl⟩
          have h := hC_conv h0C hxC (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
          simpa using h
        have hC'_comp : IsCompact C' := by
          change IsCompact ((fun x : Plane => (1 / 2 : ℝ) • x) '' C)
          exact hC_comp.image (continuous_const_smul (1 / 2 : ℝ))
        have hC'_meas : MeasurableSet C' := hC'_comp.isClosed.measurableSet
        have hC'_norm : ∀ y ∈ C', ‖y‖ ≤ R / 2 := by
          rintro y ⟨x, hxC, rfl⟩
          rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          linarith [hCR x hxC]
        have hC'_vol : volume C' = ENNReal.ofReal (1 / 4) := by
          change volume ((1 / 2 : ℝ) • C) = ENNReal.ofReal (1 / 4)
          rw [Measure.addHaar_smul, finrank_euclideanSpace_fin, hvol, mul_one]
          norm_num
        have hC'_real : volume.real C' = 1 / 4 := by
          rw [Measure.real, hC'_vol, ENNReal.toReal_ofReal (by norm_num)]
        have hCd_real : volume.real (C \ C') = 3 / 4 := by
          have hdisj : Disjoint C' (C \ C') := disjoint_sdiff_self_right
          have hunion : C' ∪ (C \ C') = C := Set.union_sdiff_cancel hC'_sub
          have hadd := measureReal_union hdisj (hC_meas.diff hC'_meas)
            (by rw [hC'_vol]; exact ENNReal.ofReal_ne_top)
            (ne_top_of_le_ne_top hC_fin (measure_mono Set.sdiff_subset))
          rw [hunion, hC_real, hC'_real] at hadd
          linarith
        let lam : ℝ := B * R + A / 2
        let c1 : ℝ := A ^ 2 / (4 * (lam - B * R / 2))
        let c2 : ℝ := A ^ 2 / (4 * (lam - B * R))
        have hc1_den : 0 < lam - B * R / 2 := by dsimp only [lam]; linarith
        have hc2_den : 0 < lam - B * R := by dsimp only [lam]; linarith
        let g : Plane → ℝ := fun x =>
          lam * f x + Set.indicator C' (fun _ => c1) x + Set.indicator (C \ C') (fun _ => c2) x
        have hg_int : IntegrableOn g C := by
          refine ((hf_int.const_mul lam).add ?_).add ?_
          · exact (integrableOn_const hC_fin).indicator hC'_meas
          · exact (integrableOn_const hC_fin).indicator (hC_meas.diff hC'_meas)
        have hpt : ∀ (u c : ℝ), 0 ≤ u → 0 < c → A * u - c * u ^ 2 ≤ A ^ 2 / (4 * c) := by
          intro u c _ hc
          have hc' : c ≠ 0 := hc.ne'
          have hsq : 0 ≤ c * (u - A / (2 * c)) ^ 2 := mul_nonneg hc.le (sq_nonneg _)
          have hid : A ^ 2 / (4 * c) - (A * u - c * u ^ 2) = c * (u - A / (2 * c)) ^ 2 := by
            field_simp; ring
          linarith
        have hle_ae : ∀ᵐ x ∂volume.restrict C,
            A * Real.sqrt (f x) + B * ‖x‖ * f x ≤ g x := by
          filter_upwards [hf_nn, ae_restrict_mem hC_meas] with x hx hxC
          have hsq : Real.sqrt (f x) ^ 2 = f x := Real.sq_sqrt hx
          by_cases hxC' : x ∈ C'
          · have h1 : Set.indicator C' (fun _ => c1) x = c1 := Set.indicator_of_mem hxC' _
            have h2 : Set.indicator (C \ C') (fun _ => c2) x = 0 :=
              Set.indicator_of_notMem (fun h => h.2 hxC') _
            dsimp only [g]
            rw [h1, h2, add_zero]
            have hnorm_le : B * ‖x‖ ≤ B * R / 2 := by
              have := mul_le_mul_of_nonneg_left (hC'_norm x hxC') hB_nn
              linarith
            have hquad := hpt (Real.sqrt (f x)) (lam - B * R / 2) (Real.sqrt_nonneg _) hc1_den
            rw [hsq] at hquad
            have hmul : B * ‖x‖ * f x ≤ (B * R / 2) * f x := mul_le_mul_of_nonneg_right hnorm_le hx
            dsimp only [c1]
            linarith
          · have hxCd : x ∈ C \ C' := ⟨hxC, hxC'⟩
            have h1 : Set.indicator C' (fun _ => c1) x = 0 := Set.indicator_of_notMem hxC' _
            have h2 : Set.indicator (C \ C') (fun _ => c2) x = c2 := Set.indicator_of_mem hxCd _
            dsimp only [g]
            rw [h1, h2, add_zero]
            have hnorm_le : B * ‖x‖ ≤ B * R := mul_le_mul_of_nonneg_left (hCR x hxC) hB_nn
            have hquad := hpt (Real.sqrt (f x)) (lam - B * R) (Real.sqrt_nonneg _) hc2_den
            rw [hsq] at hquad
            have hmul : B * ‖x‖ * f x ≤ (B * R) * f x := mul_le_mul_of_nonneg_right hnorm_le hx
            dsimp only [c2]
            linarith
        have hint_le : (∫ x in C, A * Real.sqrt (f x) + B * ‖x‖ * f x) ≤ ∫ x in C, g x :=
          integral_mono_ae (hcomb_int A B) hg_int hle_ae
        have hg_val : (∫ x in C, g x) = lam + (1 / 4) * c1 + (3 / 4) * c2 := by
          have h1 : IntegrableOn (fun x => lam * f x + Set.indicator C' (fun _ => c1) x) C :=
            (hf_int.const_mul lam).add ((integrableOn_const hC_fin).indicator hC'_meas)
          have h2 : IntegrableOn (Set.indicator (C \ C') (fun _ => c2)) C :=
            (integrableOn_const hC_fin).indicator (hC_meas.diff hC'_meas)
          dsimp only [g]
          rw [integral_add h1 h2,
            integral_add (hf_int.const_mul lam) ((integrableOn_const hC_fin).indicator hC'_meas),
            integral_const_mul, hf_one, mul_one,
            setIntegral_indicator hC'_meas, setIntegral_indicator (hC_meas.diff hC'_meas),
            Set.inter_eq_right.mpr hC'_sub, Set.inter_eq_right.mpr Set.sdiff_subset,
            setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, hC'_real, hCd_real]
        have halg : lam + (1 / 4) * c1 + (3 / 4) * c2 =
            A + B * R - A * (B * R) / (8 * (A + B * R)) := by
          have hA_ne : A ≠ 0 := hA_pos.ne'
          have hABR_ne : A + B * R ≠ 0 := by linarith
          have hc1' : c1 = A ^ 2 / (2 * (A + B * R)) := by
            dsimp only [c1, lam]; congr 1; ring
          have hc2' : c2 = A ^ 2 / (2 * A) := by
            dsimp only [c2, lam]; congr 1; ring
          rw [hc1', hc2']
          dsimp only [lam]
          field_simp
          ring
        linarith
  linarith
