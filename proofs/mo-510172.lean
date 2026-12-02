import OMAStatements.S_mo_510172
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_510172.main := by
  intro G _ _ _ _ t _ _ _ _ _
  have hw : WeaklyLocallyCompactSpace G := by
    refine ⟨fun x => ?_⟩
    by_cases h : ∃ a : G, 0 < a
    · obtain ⟨a, ha⟩ := h
      refine ⟨Set.Icc (x - a) (x + a), isCompact_Icc, Icc_mem_nhds ?_ ?_⟩
      · exact sub_lt_self x ha
      · exact lt_add_of_pos_right x ha
    · push Not at h
      have hs : ∀ y : G, y = 0 := by
        intro y
        rcases lt_trichotomy y 0 with hy | hy | hy
        · exact absurd (h (-y)) (not_le.mpr (neg_pos.mpr hy))
        · exact hy
        · exact absurd (h y) (not_le.mpr hy)
      refine ⟨Set.univ, ?_, Filter.univ_mem⟩
      have : (Set.univ : Set G) = {0} := by
        ext y; simp [hs y]
      rw [this]; exact isCompact_singleton
  exact ⟨t, inferInstance, inferInstance, inferInstance⟩

