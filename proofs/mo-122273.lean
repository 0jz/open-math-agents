import OMAStatements.S_mo_122273
import Mathlib

open MeasureTheory OMA.S_mo_122273

private lemma integral_unit_triangle_poly (A B C : ℝ) :
    ∫ p in {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1},
      (A * p.1 ^ 2 + B * (p.1 * p.2) + C * p.2 ^ 2) =
      A / 12 + B / 24 + C / 12 := by
  let Δ : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}
  let g : ℝ × ℝ → ℝ := fun p => A * p.1 ^ 2 + B * (p.1 * p.2) + C * p.2 ^ 2
  have hΔ_meas : MeasurableSet Δ := by
    have h1 : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.1} :=
      (isClosed_le continuous_const continuous_fst).measurableSet
    have h2 : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.2} :=
      (isClosed_le continuous_const continuous_snd).measurableSet
    have h3 : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 ≤ 1} :=
      (isClosed_le (continuous_fst.add continuous_snd) continuous_const).measurableSet
    exact h1.inter (h2.inter h3)
  have hΔ_comp : IsCompact Δ := by
    have hsub : Δ ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
      rintro ⟨s, t⟩ ⟨hs, ht, hst⟩
      exact ⟨⟨hs, by linarith⟩, ⟨ht, by linarith⟩⟩
    have hcl : IsClosed Δ := by
      have h1 : IsClosed {p : ℝ × ℝ | 0 ≤ p.1} := isClosed_le continuous_const continuous_fst
      have h2 : IsClosed {p : ℝ × ℝ | 0 ≤ p.2} := isClosed_le continuous_const continuous_snd
      have h3 : IsClosed {p : ℝ × ℝ | p.1 + p.2 ≤ 1} :=
        isClosed_le (continuous_fst.add continuous_snd) continuous_const
      exact h1.inter (h2.inter h3)
    exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hcl hsub
  have hg_cont : Continuous g := by fun_prop
  have hint : Integrable (Δ.indicator g) (volume.prod volume) := by
    have h1 : IntegrableOn g Δ volume := hg_cont.continuousOn.integrableOn_compact hΔ_comp
    exact (integrable_indicator_iff hΔ_meas).mpr h1
  rw [← integral_indicator hΔ_meas]
  change ∫ p, Δ.indicator g p ∂(volume.prod volume) = A / 12 + B / 24 + C / 12
  rw [MeasureTheory.integral_prod _ hint]
  have hinner : ∀ s : ℝ, (∫ t : ℝ, Δ.indicator g (s, t)) =
      (Set.Icc (0 : ℝ) 1).indicator
        (fun s => A * s ^ 2 * (1 - s) + B * s * (1 - s) ^ 2 / 2 + C * (1 - s) ^ 3 / 3) s := by
    intro s
    by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hs]
      have h0 : (0 : ℝ) ≤ 1 - s := by linarith [hs.2]
      have hfun : (fun t : ℝ => Δ.indicator g (s, t)) =
          (Set.Icc (0 : ℝ) (1 - s)).indicator (fun t => g (s, t)) := by
        ext t
        by_cases ht : t ∈ Set.Icc (0 : ℝ) (1 - s)
        · have hmem : (s, t) ∈ Δ := ⟨hs.1, ht.1, by linarith [ht.2]⟩
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem ht]
        · have hnmem : (s, t) ∉ Δ := fun ⟨_, ht0, hst⟩ => ht ⟨ht0, by linarith⟩
          rw [Set.indicator_of_notMem hnmem, Set.indicator_of_notMem ht]
      rw [hfun, integral_indicator measurableSet_Icc,
        MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le h0]
      have hF : ∀ t ∈ Set.uIcc (0 : ℝ) (1 - s),
          HasDerivAt (fun u : ℝ => A * s ^ 2 * u + B * s * u ^ 2 / 2 + C * u ^ 3 / 3)
            (g (s, t)) t := by
        intro t _
        have h1 : HasDerivAt (fun u : ℝ => A * s ^ 2 * u) (A * s ^ 2 * 1) t :=
          (hasDerivAt_id t).const_mul (A * s ^ 2)
        have h2 : HasDerivAt (fun u : ℝ => B * s * u ^ 2 / 2)
            (B * s * ((2 : ℕ) * t ^ (2 - 1)) / 2) t :=
          ((hasDerivAt_pow 2 t).const_mul (B * s)).div_const 2
        have h3 : HasDerivAt (fun u : ℝ => C * u ^ 3 / 3)
            (C * ((3 : ℕ) * t ^ (3 - 1)) / 3) t :=
          ((hasDerivAt_pow 3 t).const_mul C).div_const 3
        refine ((h1.add h2).add h3).congr_deriv ?_
        dsimp only [g]
        norm_num
        ring
      have hci : IntervalIntegrable (fun t => g (s, t)) volume 0 (1 - s) :=
        (hg_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (1 - s)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hci]
      ring
    · rw [Set.indicator_of_notMem hs]
      have hzero : ∀ t : ℝ, Δ.indicator g (s, t) = 0 := fun t => by
        have hnmem : (s, t) ∉ Δ := fun ⟨hs0, ht0, hst⟩ => hs ⟨hs0, by linarith⟩
        exact Set.indicator_of_notMem hnmem g
      simp_rw [hzero]
      exact integral_zero ℝ ℝ
  simp_rw [hinner]
  rw [integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hF2 : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ =>
          A * (u ^ 3 / 3 - u ^ 4 / 4) +
          B / 2 * (u ^ 2 / 2 - 2 * u ^ 3 / 3 + u ^ 4 / 4) -
          C / 12 * (1 - u) ^ 4)
        (A * s ^ 2 * (1 - s) + B * s * (1 - s) ^ 2 / 2 + C * (1 - s) ^ 3 / 3) s := by
    intro s _
    have h1 := (((hasDerivAt_pow 3 s).div_const 3).sub
      ((hasDerivAt_pow 4 s).div_const 4)).const_mul A
    have h2 := ((((hasDerivAt_pow 2 s).div_const 2).sub
      (((hasDerivAt_pow 3 s).const_mul 2).div_const 3)).add
      ((hasDerivAt_pow 4 s).div_const 4)).const_mul (B / 2)
    have hlin : HasDerivAt (fun u : ℝ => 1 - u) (-1) s := (hasDerivAt_id s).const_sub 1
    have h3 := ((hasDerivAt_pow 4 (1 - s)).comp s hlin).const_mul (C / 12)
    refine ((h1.add h2).sub h3).congr_deriv ?_
    norm_num
    ring
  have hci2 : IntervalIntegrable
      (fun s : ℝ => A * s ^ 2 * (1 - s) + B * s * (1 - s) ^ 2 / 2 + C * (1 - s) ^ 3 / 3)
      volume 0 1 := by
    have hc : Continuous (fun s : ℝ =>
        A * s ^ 2 * (1 - s) + B * s * (1 - s) ^ 2 / 2 + C * (1 - s) ^ 3 / 3) := by fun_prop
    exact hc.intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF2 hci2]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_122273.main := by
  intro P₁ P₂
  let Δ : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}
  let L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ := {
    toFun := fun p => p.1 • P₁ + p.2 • P₂
    map_add' := fun p q => by
      ext <;> simp <;> ring
    map_smul' := fun r p => by
      ext <;> simp <;> ring
  }
  have htri_eq : triangle P₁ P₂ = L '' Δ := by
    ext x
    simp only [triangle, Set.mem_ofPred_eq, Set.mem_image, Δ, L, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · rintro ⟨s, t, hs, ht, hst, rfl⟩
      exact ⟨(s, t), ⟨hs, ht, hst⟩, rfl⟩
    · rintro ⟨⟨s, t⟩, ⟨hs, ht, hst⟩, rfl⟩
      exact ⟨s, t, hs, ht, hst, rfl⟩
  have hdet : LinearMap.det L = P₁.1 * P₂.2 - P₁.2 * P₂.1 := by
    let b : Module.Basis (Fin 2) ℝ (ℝ × ℝ) :=
      Module.Basis.ofEquivFun (LinearEquiv.finTwoArrow ℝ ℝ).symm
    rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
    have h00 : LinearMap.toMatrix b b L 0 0 = P₁.1 := by
      simp [LinearMap.toMatrix_apply, b, L]
    have h10 : LinearMap.toMatrix b b L 1 0 = P₁.2 := by
      simp [LinearMap.toMatrix_apply, b, L]
    have h01 : LinearMap.toMatrix b b L 0 1 = P₂.1 := by
      simp [LinearMap.toMatrix_apply, b, L]
    have h11 : LinearMap.toMatrix b b L 1 1 = P₂.2 := by
      simp [LinearMap.toMatrix_apply, b, L]
    rw [h00, h10, h01, h11]
    ring
  by_cases hD : P₁.1 * P₂.2 - P₁.2 * P₂.1 = 0
  · rw [hD, abs_zero, zero_div, zero_mul]
    have hsub : triangle P₁ P₂ ⊆ (LinearMap.range L : Set (ℝ × ℝ)) := by
      rw [htri_eq]
      rintro _ ⟨p, _, rfl⟩
      exact ⟨p, rfl⟩
    have hdet0 : LinearMap.det L = 0 := hdet.trans hD
    have hvol0 : volume (LinearMap.range L : Set (ℝ × ℝ)) = 0 :=
      Measure.addHaar_submodule volume _ (LinearMap.range_lt_top_of_det_eq_zero hdet0).ne
    have htri0 : volume (triangle P₁ P₂) = 0 := measure_mono_null hsub hvol0
    rw [Measure.restrict_eq_zero.mpr htri0, integral_zero_measure]
  · let Lc : ℝ × ℝ →L[ℝ] ℝ × ℝ := L.toContinuousLinearMap
    have hΔ_meas : MeasurableSet Δ := by
      have h1 : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.1} :=
        (isClosed_le continuous_const continuous_fst).measurableSet
      have h2 : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.2} :=
        (isClosed_le continuous_const continuous_snd).measurableSet
      have h3 : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 ≤ 1} :=
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const).measurableSet
      exact h1.inter (h2.inter h3)
    have hinj : Function.Injective L := by
      intro p q hpq
      have h1 : p.1 * P₁.1 + p.2 * P₂.1 = q.1 * P₁.1 + q.2 * P₂.1 := by
        simpa [L] using congrArg Prod.fst hpq
      have h2 : p.1 * P₁.2 + p.2 * P₂.2 = q.1 * P₁.2 + q.2 * P₂.2 := by
        simpa [L] using congrArg Prod.snd hpq
      have hd1 : (p.1 - q.1) * (P₁.1 * P₂.2 - P₁.2 * P₂.1) = 0 := by
        linear_combination P₂.2 * h1 - P₂.1 * h2
      have hd2 : (p.2 - q.2) * (P₁.1 * P₂.2 - P₁.2 * P₂.1) = 0 := by
        linear_combination P₁.1 * h2 - P₁.2 * h1
      have hp1 : p.1 = q.1 := sub_eq_zero.mp ((mul_eq_zero.mp hd1).resolve_right hD)
      have hp2 : p.2 = q.2 := sub_eq_zero.mp ((mul_eq_zero.mp hd2).resolve_right hD)
      exact Prod.ext hp1 hp2
    have hderiv : ∀ x ∈ Δ, HasFDerivWithinAt (fun p : ℝ × ℝ => L p) Lc Δ x := fun x _ =>
      Lc.hasFDerivAt.hasFDerivWithinAt
    rw [htri_eq, MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hΔ_meas
      hderiv hinj.injOn]
    have hdet_eq : Lc.det = P₁.1 * P₂.2 - P₁.2 * P₂.1 := hdet
    simp_rw [hdet_eq, smul_eq_mul, integral_const_mul]
    have hexp : ∀ p : ℝ × ℝ, ((L p).1 ^ 2 + (L p).2 ^ 2) =
        (P₁.1 ^ 2 + P₁.2 ^ 2) * p.1 ^ 2 +
        (2 * (P₁.1 * P₂.1 + P₁.2 * P₂.2)) * (p.1 * p.2) +
        (P₂.1 ^ 2 + P₂.2 ^ 2) * p.2 ^ 2 := fun p => by
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    simp_rw [hexp]
    rw [integral_unit_triangle_poly]
    ring
