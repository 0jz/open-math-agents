import OMAStatements.S_mo_467094
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_467094.main := by
  intro G _ _ _
  constructor
  · intro hs g hg
    have e : {x : G | IsConj g x} = Group.conjugatesOfSet {g} := by
      ext x; simp only [Group.conjugatesOfSet, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop, exists_eq_left]; rfl
    rw [e, ← Subgroup.normalClosure]
    rcases hs.eq_bot_or_eq_top_of_normal _ (Subgroup.normalClosure_normal (s := ({g} : Set G))) with h | h
    · exfalso
      have : g ∈ Subgroup.normalClosure ({g} : Set G) := Subgroup.subset_normalClosure rfl
      rw [h, Subgroup.mem_bot] at this
      exact hg this
    · exact h
  · intro h
    refine ⟨?_⟩
    intro N hN
    rcases N.bot_or_exists_ne_one with hb | ⟨g, hgN, hg⟩
    · exact Or.inl hb
    · right
      rw [eq_top_iff, ← h g hg, Subgroup.closure_le]
      intro x hx
      obtain ⟨c, rfl⟩ := isConj_iff.mp hx
      exact hN.conj_mem g hgN c

