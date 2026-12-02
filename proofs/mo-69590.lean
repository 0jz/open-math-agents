import OMAStatements.S_mo_69590

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_69590.main := by
  refine ⟨Measure.dirac (0 : ℝ), inferInstance, ?_⟩
  rintro ⟨f, ν, hf, hν, hmap⟩
  have hzero : ((volume : Measure ℝ).comap Subtype.val) {f 0} = 0 := by
    rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun s hs => measurableSet_Icc.subtype_image hs) _ (measurableSet_singleton (f 0))]
    simp [Set.image_singleton, Real.volume_singleton]
  have hnu0 : ν {f 0} = 0 := hν hzero
  have h1 : (Measure.dirac (0 : ℝ)).map f {f 0} = 1 := by
    rw [Measure.map_apply_of_aemeasurable hf (measurableSet_singleton (f 0))]
    simp
  rw [hmap, hnu0] at h1
  exact zero_ne_one h1
