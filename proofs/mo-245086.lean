import OMAStatements.S_mo_245086
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_245086.main := by
  intro A K L _ _ _ _ _ _ _ _ _ _ _ _
  haveI : Module.IsTorsionFree A L := Module.IsTorsionFree.trans_faithfulSMul A K L
  haveI : Module.IsTorsionFree A (integralClosure A L) := IsIntegralClosure.isTorsionFree A L
  haveI : Module.Free A (integralClosure A L) := inferInstance
  haveI : IsLocalization (Algebra.algebraMapSubmonoid (integralClosure A L) (nonZeroDivisors A)) L :=
    IsIntegralClosure.isLocalization A K L (integralClosure A L)
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex A (integralClosure A L))
      = Module.finrank K L :=
    (Module.finrank_eq_card_basis (Module.Basis.localizationLocalization K (nonZeroDivisors A) L
      (Module.Free.chooseBasis A (integralClosure A L)))).symm
  exact ⟨(Module.Free.chooseBasis A (integralClosure A L)).reindex
    (Fintype.equivFinOfCardEq hcard)⟩
