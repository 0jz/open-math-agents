import OMAStatements.S_mo_209190

open OMA.S_mo_209190

theorem OMA.solution : type_of% @OMA.S_mo_209190.main := by
  intro K V ι _ _ _ _ _ _ W
  let S (A : Finset ι) : Submodule K V := ⨆ i ∈ A, W i
  have hm {A B : Finset ι} (h : A ⊆ B) : S A ≤ S B := by
    apply iSup_le
    intro i
    apply iSup_le
    intro hi
    exact le_iSup_of_le i (le_iSup_of_le (h hi) le_rfl)
  constructor
  · simp [rk]
  constructor
  · intro A B h
    change (Module.finrank K (S A) : ℤ) ≤ (Module.finrank K (S B) : ℤ)
    exact_mod_cast Submodule.finrank_mono (hm h)
  · intro A B
    have hu : S (A ∪ B) = S A ⊔ S B := by
      dsimp [S]
      exact Finset.iSup_union
    have hi : S (A ∩ B) ≤ S A ⊓ S B :=
      le_inf (hm Finset.inter_subset_left) (hm Finset.inter_subset_right)
    have hle := Submodule.finrank_mono hi
    have heq := Submodule.finrank_sup_add_finrank_inf_eq (S A) (S B)
    change (Module.finrank K (S (A ∪ B)) : ℤ) + (Module.finrank K (S (A ∩ B)) : ℤ) ≤
      (Module.finrank K (S A) : ℤ) + (Module.finrank K (S B) : ℤ)
    rw [hu]
    exact_mod_cast (show Module.finrank K ↥(S A ⊔ S B) + Module.finrank K (S (A ∩ B)) ≤
      Module.finrank K (S A) + Module.finrank K (S B) by omega)
