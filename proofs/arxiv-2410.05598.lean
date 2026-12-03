import OMAStatements.S_arxiv_2410_05598

open OMA.S_arxiv_2410_05598

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_05598.main := by
  intro A B _ _ M unit hinj hstable x y hxy
  induction x, y using AddLocalization.induction_on₂ with
  | H x y =>
    rcases x with ⟨a₁, s₁⟩
    rcases y with ⟨a₂, s₂⟩
    have hmap1 : completionMap M (AddLocalization.mk a₁ s₁) =
        AddLocalization.mk (M a₁) ⟨M s₁.1, AddSubmonoid.mem_top _⟩ := by
      rw [AddLocalization.mk_eq_addMonoidOf_mk'_apply, completionMap,
        AddSubmonoid.LocalizationMap.map_mk', ← AddLocalization.mk_eq_addMonoidOf_mk'_apply]
    have hmap2 : completionMap M (AddLocalization.mk a₂ s₂) =
        AddLocalization.mk (M a₂) ⟨M s₂.1, AddSubmonoid.mem_top _⟩ := by
      rw [AddLocalization.mk_eq_addMonoidOf_mk'_apply, completionMap,
        AddSubmonoid.LocalizationMap.map_mk', ← AddLocalization.mk_eq_addMonoidOf_mk'_apply]
    rw [hmap1, hmap2, AddLocalization.mk_eq_mk_iff, AddLocalization.r_iff_exists] at hxy
    rcases hxy with ⟨⟨t, _⟩, ht⟩
    dsimp only at ht
    have hpre : M (a₁ + s₂.1) + t = M (a₂ + s₁.1) + t := by
      rw [map_add, map_add]
      abel_nf at ht ⊢
      exact ht
    obtain ⟨n, hn⟩ := hstable (a₁ + s₂.1) (a₂ + s₁.1) ⟨t, hpre⟩
    have hMeq : M (a₁ + s₂.1 + n • unit) = M (a₂ + s₁.1 + n • unit) := by
      simp only [map_add, map_nsmul]
      simpa only [map_add] using hn
    have hAeq : a₁ + s₂.1 + n • unit = a₂ + s₁.1 + n • unit := hinj hMeq
    rw [AddLocalization.mk_eq_mk_iff, AddLocalization.r_iff_exists]
    refine ⟨⟨n • unit, AddSubmonoid.mem_top _⟩, ?_⟩
    dsimp only
    abel_nf at hAeq ⊢
    exact hAeq
