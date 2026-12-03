import OMAStatements.S_arxiv_2201_04832

open MeasureTheory Set OMA.S_arxiv_2201_04832

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_04832.main := by
  intro f b y α₀ hy hα₀ hf_pos hf_mono hb_nonneg hint
  have hratio : ∀ x ∈ Ioo (0 : ℝ) y, 0 < f x / f y ∧ f x / f y ≤ 1 := by
    intro x hx
    have hfx : 0 < f x := hf_pos x hx.1
    have hfy : 0 < f y := hf_pos y hy
    have hle : f x ≤ f y := hf_mono hx.1 hy (le_of_lt hx.2)
    exact ⟨div_pos hfx hfy, (div_le_one hfy).mpr hle⟩
  constructor
  · intro α₁ hα₁ α₂ hα₂ hα
    unfold normalizedMoment
    refine setIntegral_mono_on (hint α₂ hα₂) (hint α₁ hα₁) measurableSet_Ioo fun x hx => ?_
    unfold momentDensity
    obtain ⟨hr_pos, hr_le⟩ := hratio x hx
    have hrpow : (f x / f y) ^ α₂ ≤ (f x / f y) ^ α₁ :=
      Real.rpow_le_rpow_of_exponent_ge hr_pos hr_le hα
    exact mul_le_mul_of_nonneg_right hrpow (hb_nonneg x hx)
  · refine ⟨convex_Ioi α₀, ?_⟩
    intro α₁ hα₁ α₂ hα₂ u v hu hv huv
    have hcomb_mem : u • α₁ + v • α₂ ∈ Ioi α₀ := convex_Ioi α₀ hα₁ hα₂ hu hv huv
    have hpt : ∀ x ∈ Ioo (0 : ℝ) y,
        momentDensity f b y (u • α₁ + v • α₂) x ≤
          u * momentDensity f b y α₁ x + v * momentDensity f b y α₂ x := by
      intro x hx
      obtain ⟨hr_pos, _⟩ := hratio x hx
      unfold momentDensity
      have hconv : (f x / f y) ^ (u * α₁ + v * α₂) ≤
          u * (f x / f y) ^ α₁ + v * (f x / f y) ^ α₂ := by
        rw [Real.rpow_def_of_pos hr_pos, Real.rpow_def_of_pos hr_pos, Real.rpow_def_of_pos hr_pos]
        have heq : Real.log (f x / f y) * (u * α₁ + v * α₂) =
            u • (Real.log (f x / f y) * α₁) + v • (Real.log (f x / f y) * α₂) := by
          simp only [smul_eq_mul]
          ring
        rw [heq]
        simpa only [smul_eq_mul] using
          convexOn_exp.2 (Set.mem_univ (Real.log (f x / f y) * α₁))
            (Set.mem_univ (Real.log (f x / f y) * α₂)) hu hv huv
      have hmul : (f x / f y) ^ (u * α₁ + v * α₂) * b x ≤
          (u * (f x / f y) ^ α₁ + v * (f x / f y) ^ α₂) * b x :=
        mul_le_mul_of_nonneg_right hconv (hb_nonneg x hx)
      simpa only [smul_eq_mul, add_mul, mul_assoc] using hmul
    have hint_rhs : IntegrableOn
        (fun x => u * momentDensity f b y α₁ x + v * momentDensity f b y α₂ x) (Ioo 0 y) :=
      ((hint α₁ hα₁).const_mul u).add ((hint α₂ hα₂).const_mul v)
    unfold normalizedMoment
    have hmono := setIntegral_mono_on (hint (u • α₁ + v • α₂) hcomb_mem) hint_rhs measurableSet_Ioo hpt
    have hlin : (∫ x in Ioo 0 y, (u * momentDensity f b y α₁ x + v * momentDensity f b y α₂ x)) =
        u • (∫ x in Ioo 0 y, momentDensity f b y α₁ x) +
        v • (∫ x in Ioo 0 y, momentDensity f b y α₂ x) := by
      rw [integral_add ((hint α₁ hα₁).const_mul u) ((hint α₂ hα₂).const_mul v),
          integral_const_mul, integral_const_mul]
      simp only [smul_eq_mul]
    rw [hlin] at hmono
    exact hmono
