import OMAStatements.S_mo_391652
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_391652.main := by
  intro X _ _ _ K f hf
  refine ⟨ContractingWith.fixedPoint f hf, ContractingWith.fixedPoint_isFixedPt hf, ?_⟩
  intro y hy
  exact ContractingWith.fixedPoint_unique' hf hy (ContractingWith.fixedPoint_isFixedPt hf)
