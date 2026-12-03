import OMAStatements.S_mo_466066
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_466066.main := by
  intro d ι _ _ c e
  intro s
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_iUnion]
  have hne : (s x).Nonempty := Finset.univ_nonempty.image _
  constructor
  · intro h
    have hmem := Finset.max'_mem (s x) hne
    rw [h] at hmem
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hmem
    refine ⟨i, fun j => ?_, hi⟩
    have := Finset.le_max' (s x) (OMA.S_mo_466066.term c e x j)
      (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    rw [h] at this
    exact this
  · rintro ⟨i, hle, hi⟩
    apply le_antisymm
    · apply Finset.max'_le
      intro y hy
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
      exact hle j
    · apply Finset.le_max'
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩
