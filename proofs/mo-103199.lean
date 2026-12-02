import OMAStatements.S_mo_103199
import Mathlib

namespace OMA.W243

open MeasureTheory Set

theorem ind_int (a c : ℝ) (ha : 0 < a) :
    (∫ x in Ioi (0 : ℝ), (Ioc (0:ℝ) a).indicator (fun _ => c) x) = a * c := by
  rw [setIntegral_indicator measurableSet_Ioc]
  have : Ioi (0:ℝ) ∩ Ioc 0 a = Ioc 0 a := by
    ext x; simp only [mem_inter_iff, mem_Ioi, mem_Ioc]; tauto
  rw [this, setIntegral_const]
  simp [Real.volume_real_Ioc, ha.le]

noncomputable def dens (a : ℝ) (ha : 0 < a) : OMA.S_mo_103199.Density :=
  ⟨(Ioc (0:ℝ) a).indicator (fun _ => 1 / a), by
    refine ⟨?_, ?_, ?_⟩
    · rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioc]
      have : IntegrableOn (fun _ : ℝ => 1 / a) (Ioc 0 a) volume :=
        (continuousOn_const.integrableOn_Icc).mono_set Ioc_subset_Icc_self
      exact this.mono_measure Measure.restrict_le_self
    · refine Filter.Eventually.of_forall fun x => ?_
      apply Set.indicator_nonneg
      intro _ _; positivity
    · rw [ind_int a _ ha]; field_simp⟩

theorem aux : type_of% @OMA.S_mo_103199.main := by
  intro τ hτ
  have hint : ∀ f : OMA.S_mo_103199.Density, Integrable f.val (volume.restrict (Ioi τ)) :=
    fun f => f.property.1.mono_set (Ioi_subset_Ioi hτ.le)
  refine ⟨⟨fun f => (hint f).toL1 f.val, fun f => (hint f).coeFn_toL1, ?_⟩, ?_⟩
  · intro f g
    change _ = ∫ x in Ioi τ, |f.val x - g.val x|
    rw [dist_eq_norm, ← Integrable.toL1_sub, L1.norm_eq_integral_norm]
    apply integral_congr_ae
    filter_upwards [((hint f).sub (hint g)).coeFn_toL1] with x hx
    rw [hx]; simp [Real.norm_eq_abs]
  · refine ⟨dens τ hτ, dens (τ / 2) (by positivity), ?_, ?_⟩
    · intro h
      have h1 : (volume.restrict (Ioi (0:ℝ))) (Ioc (τ / 2) τ) = 0 := by
        refine measure_mono_null ?_ (ae_iff.mp h)
        intro x hx
        simp only [mem_Ioc] at hx
        change ¬ ((dens τ hτ).val x = (dens (τ / 2) _).val x)
        simp only [dens]
        rw [Set.indicator_of_mem (by simp only [mem_Ioc]; constructor <;> linarith),
          Set.indicator_of_notMem (by simp only [mem_Ioc]; intro h; linarith)]
        positivity
      rw [Measure.restrict_apply measurableSet_Ioc] at h1
      have : Ioc (τ / 2) τ ∩ Ioi 0 = Ioc (τ / 2) τ := by
        ext x; simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
        constructor
        · tauto
        · intro h; exact ⟨h, by linarith⟩
      rw [this, Real.volume_Ioc] at h1
      simp at h1
      linarith
    · change (∫ x in Ioi τ, |(dens τ hτ).val x - (dens (τ / 2) _).val x|) = 0
      rw [setIntegral_congr_fun (g := fun _ => (0:ℝ)) measurableSet_Ioi]
      · simp
      · intro x hx
        simp only [mem_Ioi] at hx
        simp only [dens]
        rw [Set.indicator_of_notMem (by simp only [mem_Ioc]; intro h; linarith),
          Set.indicator_of_notMem (by simp only [mem_Ioc]; intro h; linarith)]
        simp

end OMA.W243

theorem OMA.solution : type_of% @OMA.S_mo_103199.main := OMA.W243.aux
