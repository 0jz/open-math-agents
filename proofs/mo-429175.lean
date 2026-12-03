import OMAStatements.S_mo_429175
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_429175.main := by
  intro A B
  suffices h : ∃ u v : ℤ, (u ≠ 0 ∨ v ≠ 0) ∧ u * A 0 0 - v * B 0 0 = 0 by
    obtain ⟨u,v,hn,he⟩ := h
    refine ⟨u,v,hn,fun i => if i = 0 then 1 else 0, ?_, ?_⟩
    · intro hz
      have := congrFun hz 0
      simpa using this
    · simp only [Fin.sum_univ_three]
      simpa using (show (u : ℚ) * (A 0 0 : ℚ) - (v : ℚ) * (B 0 0 : ℚ) = 0 by exact_mod_cast he)
  by_cases ha : A 0 0 = 0
  · exact ⟨1,0,Or.inl one_ne_zero,by simp [ha]⟩
  · exact ⟨B 0 0,A 0 0,Or.inr ha,by ring⟩
