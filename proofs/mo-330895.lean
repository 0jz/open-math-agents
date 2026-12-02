import OMAStatements.S_mo_330895
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_330895.main := by
  intro ε hε
  refine ⟨4, by decide, by decide, {1}, by decide, ?_, ?_⟩
  · intro a ha b hb c hc d hd _
    simp only [Finset.mem_singleton] at ha hb hc hd
    subst ha hb hc hd
    exact Or.inl ⟨rfl, rfl⟩
  · have h : OMA.S_mo_330895.g 4 = 1 := by decide
    rw [h]
    simp
    exact hε
