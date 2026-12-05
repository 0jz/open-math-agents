import OMAStatements.S_mo_90655
import Mathlib

open CategoryTheory Rep

theorem OMA.solution : type_of% @OMA.S_mo_90655.main := by
  intro k H _ _ _ S
  classical
  refine ⟨⟨indResAdjunction k S.subtype⟩, ⟨resIndAdjunction k S⟩, ⟨indCoindNatIso k S⟩, ?_⟩
  intro A hA
  have h2 : FiniteDimensional k (coind S.subtype A).V := by
    show FiniteDimensional k (Representation.coindV S.subtype A.ρ)
    infer_instance
  refine ⟨?_, h2⟩
  exact Module.Finite.equiv (LinearEquiv.ofLinear (coindToInd A) (indToCoind A)
    (indToCoind_coindToInd A) (coindToInd_indToCoind A))
