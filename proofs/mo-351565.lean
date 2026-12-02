import OMAStatements.S_mo_351565
import Mathlib

open MeasureTheory Set in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_351565.main) := by
  intro h
  obtain ⟨U, hQU, hUo, hUm⟩ := (Set.range ((↑) : ℚ → ℝ)).exists_isOpen_lt_of_lt (μ := (volume : Measure ℝ)) (1 / 2 : ENNReal)
    (by rw [(Set.countable_range _).measure_zero]; simp)
  have hf : Measurable (Uᶜ.indicator (fun _ : ℝ => (1 : ℝ))) :=
    measurable_const.indicator hUo.measurableSet.compl
  obtain ⟨A, hA, hcont⟩ := h 1 one_pos _ hf
  have hex : ∃ t ∈ Set.Ioc (0 : ℝ) 1, t ∉ U ∧ t ∉ A := by
    by_contra hne
    push Not at hne
    have hsub : Set.Icc (0 : ℝ) 1 ⊆ U ∪ (A ∩ Set.Icc 0 1) ∪ {0} := by
      intro t ht
      by_cases h0 : t = 0
      · right; exact h0
      · left
        have ht' : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_of_le_of_ne ht.1 (Ne.symm h0), ht.2⟩
        by_cases htU : t ∈ U
        · left; exact htU
        · right; exact ⟨hne t ht' htU, ht⟩
    have h1 : (volume : Measure ℝ) (Set.Icc (0 : ℝ) 1) ≤ volume U + 0 + 0 := by
      calc (volume : Measure ℝ) (Set.Icc (0 : ℝ) 1) ≤ volume (U ∪ (A ∩ Set.Icc 0 1) ∪ {0}) := measure_mono hsub
        _ ≤ volume (U ∪ (A ∩ Set.Icc 0 1)) + volume ({0} : Set ℝ) := measure_union_le _ _
        _ ≤ volume U + volume (A ∩ Set.Icc 0 1) + volume ({0} : Set ℝ) := by
            gcongr; exact measure_union_le _ _
        _ = volume U + 0 + 0 := by rw [hA]; simp
    rw [Real.volume_Icc] at h1
    simp only [add_zero, sub_zero, ENNReal.ofReal_one] at h1
    have : (1 : ENNReal) < 1 / 2 := lt_of_le_of_lt h1 hUm
    have h2 : (1 / 2 : ENNReal) ≤ 1 := by simp
    exact absurd (lt_of_lt_of_le this h2) (lt_irrefl _)
  obtain ⟨t, ht, htU, htA⟩ := hex
  obtain ⟨δ, hδ, N, hN, hs⟩ := hcont t ⟨ht.1.le, ht.2⟩ htA 1 one_pos
  have hlt : max (t - δ) 0 < t := max_lt (by linarith) ht.1
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
  have hWo : IsOpen (U ∩ Set.Ioo (max (t - δ) 0) t) := hUo.inter isOpen_Ioo
  have hWne : (U ∩ Set.Ioo (max (t - δ) 0) t).Nonempty := ⟨q, hQU ⟨q, rfl⟩, hq1, hq2⟩
  have hpos := hWo.measure_pos (volume : Measure ℝ) hWne
  have hsub : U ∩ Set.Ioo (max (t - δ) 0) t ⊆ N ∩ Set.Icc 0 1 := by
    rintro s ⟨hsU, hs1, hs2⟩
    have hs0 : 0 < s := lt_of_le_of_lt (le_max_right _ _) hs1
    have hsd : t - δ < s := lt_of_le_of_lt (le_max_left _ _) hs1
    have hsI : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs0.le, by linarith [ht.2]⟩
    refine ⟨?_, hsI⟩
    by_contra hsN
    have := hs s hsI hsd hs2.le hsN
    rw [Set.indicator_of_mem (by exact htU : t ∈ Uᶜ), Set.indicator_of_notMem (by simpa using hsU)] at this
    norm_num at this
  have := measure_mono (μ := (volume : Measure ℝ)) hsub
  rw [hN] at this
  exact absurd hpos (not_lt.2 this)
