import OMAStatements.S_mo_372590
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_372590.main := by
  intro R M _ _ _ _
  constructor
  · -- a perfect pairing identifies M with its dual, and Dual M ⊗ M ≃ R for invertible M
    rintro ⟨B, -, hB⟩
    exact ⟨(TensorProduct.congr (LinearEquiv.ofBijective B hB) (LinearEquiv.refl R M)) ≪≫ₗ
      Module.Invertible.linearEquiv R M⟩
  · -- curry the trivialisation; symmetry holds since the swap is trivial on M ⊗ M
    rintro ⟨e⟩
    refine ⟨TensorProduct.curry e.toLinearMap, ?_, Module.Invertible.bijective_curry e⟩
    intro x y
    simp only [TensorProduct.curry_apply, LinearEquiv.coe_coe]
    exact congrArg e Module.Invertible.tmul_comm
