import OMAStatements.S_mo_235103

theorem OMA.solution : type_of% @OMA.S_mo_235103.main := by
  intro f a b _ hf ha
  constructor
  · intro hzero t ht
    by_contra! hft
    have hsub : Set.Icc a t ⊆ Set.Icc a b := fun _ hx =>
      ⟨hx.1, hx.2.trans ht.2⟩
    obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc' ht.1 (hf.mono hsub)
      (show (0 : ℝ) ∈ Set.Icc (f t) (f a) from ⟨hft, ha.le⟩)
    exact hzero s (hsub hs) hfs
  · intro hpos t ht
    exact (hpos t ht).ne'
