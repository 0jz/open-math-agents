import OMAStatements.S_mo_298194
import Mathlib

open MeasureTheory in
theorem OMA.W279.aux.{u} : ∀ {L : Type u} [CompleteLattice L] [MeasurableSpace L] (μ : Measure L) [IsProbabilityMeasure μ] (J : Set L) [Countable J] (_ : sSup J = ⊤) (_ : μ ({⊤} : Set L) = 0) (_ : ∀ a ∈ J, MeasurableSet (Set.Ici a)),
    ∃ a ∈ J, μ (Set.Ici a) < 1 := by
  intro L _ _ μ _ J _ hSup hTop hm
  by_contra hcon
  simp only [not_exists, not_and, not_lt] at hcon
  have h1 : ∀ a ∈ J, μ (Set.Ici a)ᶜ = 0 := by
    intro a ha
    rw [prob_compl_eq_zero_iff (hm a ha)]
    exact le_antisymm prob_le_one (hcon a ha)
  have hJ : J.Countable := Set.countable_coe_iff.mp inferInstance
  have h2 : μ (⋃ a ∈ J, (Set.Ici a)ᶜ) = 0 := (measure_biUnion_null_iff hJ).mpr h1
  have h3 : (Set.univ : Set L) ⊆ {⊤} ∪ ⋃ a ∈ J, (Set.Ici a)ᶜ := by
    intro x _
    by_cases hx : x = ⊤
    · left; exact hx
    · right
      by_contra hc
      simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_Ici, exists_prop, not_exists, not_and, not_not] at hc
      apply hx
      rw [eq_top_iff, ← hSup]
      exact sSup_le hc
  have h4 : μ Set.univ ≤ 0 := by
    calc μ Set.univ ≤ μ ({⊤} ∪ ⋃ a ∈ J, (Set.Ici a)ᶜ) := measure_mono h3
      _ ≤ μ {⊤} + μ (⋃ a ∈ J, (Set.Ici a)ᶜ) := measure_union_le _ _
      _ = 0 := by rw [hTop, h2, add_zero]
  simp at h4

theorem OMA.solution : type_of% @OMA.S_mo_298194.main := OMA.W279.aux
