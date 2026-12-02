import OMAStatements.S_mo_378857
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_378857.main := by
  refine ⟨?_, ?_⟩
  · intro ι R _ _ _ U
    classical
    rw [Matrix.permanent]
    unfold OMA.S_mo_378857.matchings
    symm
    convert Finset.sum_filter_of_ne (s := Finset.univ) (f := fun σ : Equiv.Perm ι => ∏ j, U (σ j) j)
      (p := fun σ => ∀ j, U (σ j) j ≠ 0) ?_
    intro σ _ hσ j hj
    exact hσ (Finset.prod_eq_zero (Finset.mem_univ j) hj)
  · refine ⟨!![2, 2; 2, 5], ?_, ?_, ?_⟩
    · decide
    · have : OMA.S_mo_378857.matchings (!![2, 2; 2, 5] : Matrix (Fin 2) (Fin 2) (ZMod 7)) = Finset.univ := by
        unfold OMA.S_mo_378857.matchings
        ext σ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        revert σ
        decide
      rw [this]
      rfl
    · decide
