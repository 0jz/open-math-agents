import OMAStatements.S_mo_151101

open MeasureTheory
open scoped Pointwise

namespace OMA.S_mo_151101

lemma half_region {C : Set Plane} (hC : IsCompact C) (hc : Convex ℝ C)
    (h0 : 0 ∈ C) (hvol : volume C = 1) {R : ℝ}
    (hR : ∀ x ∈ C, ‖x‖ ≤ R) :
    ∃ D : Set Plane, MeasurableSet D ∧ D ⊆ C ∧ volume.real D = 1 / 4 ∧
      ∀ x ∈ D, ‖x‖ ≤ R / 2 := by
  let D := (1 / 2 : ℝ) • C
  have hd : IsCompact D := hC.image (continuous_const_smul (1 / 2 : ℝ))
  refine ⟨D, hd.isClosed.measurableSet, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    have h := hc h0 hx (by norm_num : 0 ≤ (1 / 2 : ℝ))
      (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    simpa using h
  · change (volume ((1 / 2 : ℝ) • C)).toReal = _
    rw [Measure.addHaar_smul_of_nonneg volume (by norm_num : 0 ≤ (1 / 2 : ℝ)),
      finrank_euclideanSpace_fin, hvol, mul_one, ENNReal.toReal_ofReal] <;> norm_num
  · rintro _ ⟨x, hx, rfl⟩
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
    linarith [hR x hx]

lemma sqrt_linear {t : ℝ} (ht : 0 ≤ t) : Real.sqrt t ≤ (t + 1) / 2 := by
  nlinarith only [sq_nonneg (Real.sqrt t - 1), Real.sq_sqrt ht]

lemma inner_bound {A B t : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (ht : 0 ≤ t) :
    A * Real.sqrt t ≤ (A + B) / 2 * t + A / 2 - A * B / (2 * (A + B)) := by
  rcases (add_nonneg hA hB).eq_or_lt with hz | hp
  · have h : A = 0 := by linarith
    simp [h, show B = 0 by linarith]
  · have hd : 0 < 2 * (A + B) := by positivity
    have hcross : A * B ≤ ((A + B) / 2 * t + A / 2 - A * Real.sqrt t) * (2 * (A + B)) := by
      calc
        A * B ≤ A * B + ((A + B) * Real.sqrt t - A) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
        _ = _ := by
          calc
            _ = A * B + (A + B)^2 * (Real.sqrt t)^2 - 2*A*(A+B)*Real.sqrt t + A^2 := by ring
            _ = _ := by rw [Real.sq_sqrt ht]; ring
    have hdiv := (div_le_iff₀ hd).2 hcross
    linarith only [hdiv]

end OMA.S_mo_151101

open OMA.S_mo_151101

theorem OMA.solution : type_of% @OMA.S_mo_151101.main := by
  intro C hC hc h0 hvol R hR hbound a b f hfn hf hfi
  obtain ⟨D, hD, hDC, hDvol, hhalf⟩ := half_region hC hc h0 hvol hbound
  let ν : Measure Plane := volume.restrict C
  change Integrable f ν at hf
  change (∫ x, f x ∂ν) = 1 at hfi
  have hν : ν Set.univ = 1 := by rw [show ν = volume.restrict C from rfl, Measure.restrict_apply_univ, hvol]
  let : IsFiniteMeasure ν := ⟨by simp [hν]⟩
  have hmem : ∀ᵐ x ∂ν, x ∈ C := ae_restrict_mem hC.isClosed.measurableSet
  have hmass : ν.real D = 1 / 4 := by
    change ((volume.restrict C) D).toReal = _
    rw [Measure.restrict_apply hD, Set.inter_eq_left.mpr hDC]
    exact hDvol
  have hs : Integrable (fun x => Real.sqrt (f x)) ν := by
    have hmajor : Integrable (fun x => (1 / 2 : ℝ) * f x + 1 / 2) ν :=
      (hf.const_mul _).add (integrable_const _)
    apply hmajor.mono' (Real.continuous_sqrt.measurable.comp_aemeasurable hf.aemeasurable).aestronglyMeasurable
    filter_upwards [hfn] with x hx
    change ‖Real.sqrt (f x)‖ ≤ 1 / 2 * f x + 1 / 2
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    linarith only [sqrt_linear hx]
  have hn : Integrable (fun x => ‖x‖ * f x) ν := by
    have hm : AEMeasurable (fun x : Plane => ‖x‖) ν := continuous_norm.measurable.aemeasurable
    apply (hf.const_mul R).mono' (hm.mul hf.aemeasurable).aestronglyMeasurable
    filter_upwards [hfn, hmem] with x hx hxc
    change ‖‖x‖ * f x‖ ≤ R * f x
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg x) hx)]
    exact mul_le_mul_of_nonneg_right (hbound x hxc) hx
  let A := max a 0
  let d := max b 0
  let B := d * R
  let δ := A * B / (2 * (A + B))
  have hA : 0 ≤ A := le_max_right _ _
  have hd : 0 ≤ d := le_max_right _ _
  have hB : 0 ≤ B := mul_nonneg hd hR
  let g : Plane → ℝ := fun x => a * Real.sqrt (f x) + b * ‖x‖ * f x
  have hg : Integrable g ν := by
    have h : Integrable (fun x => a * Real.sqrt (f x) + b * (‖x‖ * f x)) ν :=
      (hs.const_mul a).add (hn.const_mul b)
    simpa only [g, mul_assoc] using h
  let j : Plane → ℝ := fun x => (B + A / 2) * f x + A / 2
  let s : Plane → ℝ := D.indicator (fun _ => δ)
  have hj : Integrable j ν := (hf.const_mul _).add (integrable_const _)
  have hsi : Integrable s ν := (integrable_const δ).indicator hD
  have hpoint : g ≤ᵐ[ν] (fun x => j x - s x) := by
    filter_upwards [hfn, hmem] with x ht hx
    have hupper : g x ≤ A * Real.sqrt (f x) + d * ‖x‖ * f x :=
      add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_max_left _ _) (norm_nonneg x)) ht)
    change g x ≤ (B + A / 2) * f x + A / 2 - D.indicator (fun _ => δ) x
    by_cases hxD : x ∈ D
    · rw [Set.indicator_of_mem hxD]
      have hr : d * ‖x‖ * f x ≤ B / 2 * f x := by
        apply mul_le_mul_of_nonneg_right _ ht
        simpa only [B, mul_div_assoc] using mul_le_mul_of_nonneg_left (hhalf x hxD) hd
      have hi := inner_bound hA hB ht
      change A * Real.sqrt (f x) ≤ (A + B) / 2 * f x + A / 2 - δ at hi
      nlinarith only [hupper, hr, hi]
    · rw [Set.indicator_of_notMem hxD, sub_zero]
      have hr := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hbound x hx) hd) ht
      change d * ‖x‖ * f x ≤ B * f x at hr
      have hs' := mul_le_mul_of_nonneg_left (sqrt_linear ht) hA
      nlinarith only [hupper, hr, hs']
  have hcst : (∫ _ : Plane, A / 2 ∂ν) = A / 2 := by
    simp [integral_const, measureReal_def, hν]
  have hjval : (∫ x, j x ∂ν) = A + B := by
    dsimp only [j]
    rw [integral_add (hf.const_mul _) (integrable_const _), integral_const_mul, hfi, hcst]
    ring
  have hsval : (∫ x, s x ∂ν) = (1 / 4) * δ := by
    rw [show s = D.indicator (fun _ => δ) from rfl, integral_indicator hD, setIntegral_const,
      hmass, smul_eq_mul]
  change (∫ x, g x ∂ν) ≤ A + B - A * B / (8 * (A + B))
  calc
    _ ≤ ∫ x, j x - s x ∂ν := integral_mono_ae hg (hj.sub hsi) hpoint
    _ = _ := by
      rw [integral_sub hj hsi, hjval, hsval]
      congr 1
      dsimp only [δ]
      by_cases hz : A + B = 0
      · simp [hz]
      · field_simp [hz]
        <;> ring
