import OMAStatements.S_mo_194567
import Mathlib

open CategoryTheory CategoryTheory.Limits Polynomial Matrix MvPolynomial
open scoped BigOperators TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_194567.main := by
  intro V _ _ G _ h v
  constructor
  · rw [G.card_neighborSet_eq_degree]
    exact h.regular v
  · intro w
    rw [← SimpleGraph.card_neighborSet_eq_degree, ← h.of_adj v w w.property]
    apply Fintype.card_congr
    exact { toFun := fun x => ⟨x.val.val, x.val.property, x.property⟩
            invFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩
            left_inv := fun x => rfl
            right_inv := fun x => rfl }
