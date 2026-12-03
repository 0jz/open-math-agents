import OMAStatements.S_mo_365763
import Mathlib

namespace OMA.W270

open MeasureTheory Set OMA.S_mo_365763
open scoped NNReal

theorem supNorm_nonneg {F : Type} [NormedAddCommGroup F] (f : ℝ → F) (S : Set ℝ) :
    0 ≤ supNorm f S := ENNReal.toReal_nonneg

theorem ae_norm_le_supNorm {F : Type} [NormedAddCommGroup F] (f : ℝ → F) (S : Set ℝ)
    (h : eLpNorm f ⊤ (volume.restrict S) ≠ ⊤) :
    ∀ᵐ r ∂volume.restrict S, ‖f r‖ ≤ supNorm f S := by
  have h1 := ae_le_eLpNormEssSup (f := f) (μ := volume.restrict S)
  rw [eLpNorm_exponent_top] at h
  filter_upwards [h1] with r hr
  unfold supNorm
  rw [eLpNorm_exponent_top]
  have h2 := ENNReal.toReal_mono h hr
  simpa using h2

theorem X_fin {d : ℕ} (X : ℝ → V d) (hX : ContinuousOn X (Icc 0 1)) :
    eLpNorm X ⊤ (volume.restrict (Icc (0 : ℝ) 1)) ≠ ⊤ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hX
  rw [eLpNorm_exponent_top]
  refine ne_of_lt (lt_of_le_of_lt (eLpNormEssSup_le_of_ae_bound (C := C) ?_) ENNReal.ofReal_lt_top)
  exact (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall hC)

theorem X_fin' {d : ℕ} (X : ℝ → V d) (hX : ContinuousOn X (Icc 0 1)) (s : ℝ) (hs : s ≤ 1) :
    eLpNorm X ⊤ (volume.restrict (Icc (0 : ℝ) s)) ≠ ⊤ := by
  refine ne_of_lt (lt_of_le_of_lt (eLpNorm_mono_measure X
    (Measure.restrict_mono (Icc_subset_Icc_right hs) le_rfl)) (lt_top_iff_ne_top.2 (X_fin X hX)))

theorem supNorm_X_le {d : ℕ} (X : ℝ → V d) (hX : ContinuousOn X (Icc 0 1)) (s : ℝ) (hs : s ≤ 1) :
    supNorm X (Icc 0 s) ≤ supNorm X (Icc 0 1) :=
  ENNReal.toReal_mono (X_fin X hX) (eLpNorm_mono_measure X
    (Measure.restrict_mono (Icc_subset_Icc_right hs) le_rfl))

theorem key {d : ℕ} (L : ℝ≥0) (σ : V d → V d) (K : ℝ → V d →L[ℝ] V d) (b X : ℝ → V d)
    (hyp : Hyp d L σ K b X) (hσ : σ 0 = 0) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖∫ r in (0 : ℝ)..s, derivWithin X (Icc 0 1) r‖ ≤
      L * s * supNorm X (Icc 0 s) * supNorm K (Icc 0 1) + L * s * supNorm b (Icc 0 1) := by
  obtain ⟨hlip, hK, hb, hX⟩ := hyp
  have hcont : ContinuousOn X (Icc 0 1) := fun t ht => (hX t ht).continuousWithinAt
  have hsub : Icc (0 : ℝ) s ⊆ Icc 0 1 := Icc_subset_Icc_right hs.2
  have hderiv : ∀ r ∈ Icc (0 : ℝ) 1, derivWithin X (Icc 0 1) r = σ (K r (X r) + b r) :=
    fun r hr => (hX r hr).derivWithin (uniqueDiffOn_Icc_zero_one r hr)
  have aK := ae_restrict_of_ae_restrict_of_subset hsub (ae_norm_le_supNorm K _ hK.2.ne)
  have ab := ae_restrict_of_ae_restrict_of_subset hsub (ae_norm_le_supNorm b _ hb.2.ne)
  have aX := ae_norm_le_supNorm X (Icc 0 s) (X_fin' X hcont s hs.2)
  have hMK := supNorm_nonneg K (Icc 0 1)
  have hmain : ∀ᵐ r ∂volume, r ∈ Set.uIoc 0 s → ‖derivWithin X (Icc 0 1) r‖ ≤
      L * (supNorm K (Icc 0 1) * supNorm X (Icc 0 s) + supNorm b (Icc 0 1)) := by
    rw [Set.uIoc_of_le hs.1]
    have h3 := (ae_restrict_iff' measurableSet_Icc).1 (aK.and (ab.and aX))
    filter_upwards [h3] with r hr hmem
    obtain ⟨h1, h2, h3⟩ := hr (Ioc_subset_Icc_self hmem)
    rw [hderiv r (hsub (Ioc_subset_Icc_self hmem))]
    have h4 := hlip.dist_le_mul (K r (X r) + b r) 0
    rw [hσ, dist_zero_right, dist_zero_right] at h4
    have h5 : ‖K r (X r) + b r‖ ≤
        supNorm K (Icc 0 1) * supNorm X (Icc 0 s) + supNorm b (Icc 0 1) := by
      calc ‖K r (X r) + b r‖ ≤ ‖K r (X r)‖ + ‖b r‖ := norm_add_le _ _
        _ ≤ ‖K r‖ * ‖X r‖ + ‖b r‖ := by gcongr; exact (K r).le_opNorm _
        _ ≤ supNorm K (Icc 0 1) * supNorm X (Icc 0 s) + supNorm b (Icc 0 1) := by gcongr
    exact h4.trans (mul_le_mul_of_nonneg_left h5 L.coe_nonneg)
  have h6 := intervalIntegral.norm_integral_le_of_norm_le_const_ae hmain
  rw [sub_zero, abs_of_nonneg hs.1] at h6
  calc _ ≤ _ := h6
    _ = _ := by ring

theorem part1 (d : ℕ) (L : ℝ≥0) (σ : V d → V d) (K : ℝ → V d →L[ℝ] V d) (b X : ℝ → V d)
    (hyp : Hyp d L σ K b X) (hσ : σ 0 = 0) (x : V d) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    lhs X x t ≤ rhsSharp L K b X x t ∧ rhsSharp L K b X x t ≤ rhsPaper L K b X x t := by
  have hcont : ContinuousOn X (Icc 0 1) := fun t ht => (hyp.2.2.2 t ht).continuousWithinAt
  have hne : (Icc (0 : ℝ) t).Nonempty := ⟨0, le_rfl, ht.1⟩
  have hMK := supNorm_nonneg K (Icc 0 1)
  have hMb := supNorm_nonneg b (Icc 0 1)
  have hL : (0 : ℝ) ≤ L := L.coe_nonneg
  have hf : ∀ s ∈ Icc (0 : ℝ) t, L * s * supNorm X (Icc 0 s) * supNorm K (Icc 0 1) ≤
      L * 1 * supNorm X (Icc 0 1) * supNorm K (Icc 0 1) := by
    intro s hs
    have h1 := supNorm_X_le X hcont s (hs.2.trans ht.2)
    have h2 := supNorm_nonneg X (Icc 0 s)
    have h3 : s ≤ 1 := hs.2.trans ht.2
    have h4 := hs.1
    gcongr
  have hbf : BddAbove ((fun s : ℝ => L * s * supNorm X (Icc 0 s) * supNorm K (Icc 0 1)) ''
      Icc 0 t) := by
    refine ⟨L * 1 * supNorm X (Icc 0 1) * supNorm K (Icc 0 1), ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact hf s hs
  have hbg : BddAbove ((fun s : ℝ => L * s * supNorm X (Icc 0 s) * supNorm K (Icc 0 1)
      + L * s * supNorm b (Icc 0 1)) '' Icc 0 t) := by
    refine ⟨L * 1 * supNorm X (Icc 0 1) * supNorm K (Icc 0 1) + L * 1 * supNorm b (Icc 0 1), ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    have h3 : s ≤ 1 := hs.2.trans ht.2
    have h4 := hs.1
    have h5 := hf s hs
    show _ + _ ≤ _ + _
    gcongr
  constructor
  · unfold lhs rhsSharp
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨s, hs, rfl⟩
    have h1 := key L σ K b X hyp hσ s ⟨hs.1, hs.2.trans ht.2⟩
    have h2 := le_csSup hbg (mem_image_of_mem _ hs)
    calc ‖(∫ r in (0 : ℝ)..s, derivWithin X (Icc 0 1) r) + x‖
        ≤ ‖∫ r in (0 : ℝ)..s, derivWithin X (Icc 0 1) r‖ + ‖x‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  · unfold rhsSharp rhsPaper
    have h0 : sSup ((fun s : ℝ => L * s * supNorm X (Icc 0 s) * supNorm K (Icc 0 1)
      + L * s * supNorm b (Icc 0 1)) '' Icc 0 t) ≤
      sSup ((fun s : ℝ => L * s * supNorm X (Icc 0 s) * supNorm K (Icc 0 1)) '' Icc 0 t)
        + L * supNorm b (Icc 0 1) := by
      refine csSup_le (hne.image _) ?_
      rintro _ ⟨s, hs, rfl⟩
      have h2 : L * s * supNorm X (Icc 0 s) * supNorm K (Icc 0 1) ≤
          sSup ((fun s : ℝ => L * s * supNorm X (Icc 0 s) * supNorm K (Icc 0 1)) '' Icc 0 t) :=
        le_csSup hbf (mem_image_of_mem
          (fun s : ℝ => L * s * supNorm X (Icc 0 s) * supNorm K (Icc 0 1)) hs)
      have h3 : s ≤ 1 := hs.2.trans ht.2
      have h4 : (L : ℝ) * s * supNorm b (Icc 0 1) ≤ L * 1 * supNorm b (Icc 0 1) := by gcongr
      show _ + _ ≤ _
      linarith
    linarith

theorem part2 (L : ℝ≥0) : ∃ (σ : V 1 → V 1) (K : ℝ → V 1 →L[ℝ] V 1) (b X : ℝ → V 1),
      Hyp 1 L σ K b X ∧ rhsPaper L K b X 0 1 < lhs X 0 1 := by
  let c : V 1 := EuclideanSpace.single 0 1
  have hc : ‖c‖ = 1 := by simp [c]
  have hd : ∀ t : ℝ, HasDerivWithinAt (fun t : ℝ => t • c) c (Icc 0 1) t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const c).hasDerivWithinAt
  refine ⟨fun _ => c, fun _ => 0, fun _ => 0, fun t => t • c, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact LipschitzWith.const' c
  · exact memLp_top_const _
  · exact memLp_top_const _
  · intro t _
    exact hd t
  · have hr : rhsPaper L (fun _ => (0 : V 1 →L[ℝ] V 1)) (fun _ => (0 : V 1)) (fun t => t • c) 0 1
        = 0 := by
      have hz1 : supNorm (fun _ : ℝ => (0 : V 1 →L[ℝ] V 1)) (Icc 0 1) = 0 := by
        have h : eLpNorm (fun _ : ℝ => (0 : V 1 →L[ℝ] V 1)) ⊤ (volume.restrict (Icc 0 1))
            ≤ ENNReal.ofReal 0 := by
          rw [eLpNorm_exponent_top]
          exact eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall (fun _ => by simp))
        rw [ENNReal.ofReal_zero, nonpos_iff_eq_zero] at h
        unfold supNorm
        rw [h]; rfl
      have hz2 : supNorm (fun _ : ℝ => (0 : V 1)) (Icc 0 1) = 0 := by
        show (eLpNorm (0 : ℝ → V 1) ⊤ _).toReal = 0
        rw [eLpNorm_zero]; rfl
      unfold rhsPaper
      rw [hz1, hz2]
      simp
    have hl : lhs (fun t : ℝ => t • c) 0 1 = 1 := by
      unfold lhs
      have himg : (fun s : ℝ => ‖(∫ r in (0 : ℝ)..s,
          derivWithin (fun t : ℝ => t • c) (Icc 0 1) r) + 0‖) '' Icc 0 1 = Icc 0 1 := by
        have : ∀ s ∈ Icc (0 : ℝ) 1, (fun s : ℝ => ‖(∫ r in (0 : ℝ)..s,
          derivWithin (fun t : ℝ => t • c) (Icc 0 1) r) + 0‖) s = id s := by
          intro s hs
          have e : ∫ r in (0 : ℝ)..s, derivWithin (fun t : ℝ => t • c) (Icc 0 1) r
              = ∫ r in (0 : ℝ)..s, c := by
            refine intervalIntegral.integral_congr ?_
            intro r hr
            rw [Set.uIcc_of_le hs.1] at hr
            exact (hd r).derivWithin (uniqueDiffOn_Icc_zero_one r ⟨hr.1, hr.2.trans hs.2⟩)
          simp only [e, add_zero, id]
          rw [intervalIntegral.integral_const, sub_zero, norm_smul, hc, mul_one,
            Real.norm_of_nonneg hs.1]
        rw [Set.image_congr this]
        simp
      rw [himg]
      exact csSup_Icc zero_le_one
    rw [hr, hl]
    exact zero_lt_one

end OMA.W270

theorem OMA.solution : type_of% @OMA.S_mo_365763.main :=
  ⟨OMA.W270.part1, OMA.W270.part2⟩
