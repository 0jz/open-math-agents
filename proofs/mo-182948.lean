import OMAStatements.S_mo_182948

lemma oma_eq_of_no_change (f : ℕ → Bool) (n : ℕ)
    (h : ∀ k < n, f k = f (k + 1)) (i : ℕ) (hi : i ≤ n) : f i = f 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    exact (h i (by omega)).symm.trans (ih (by omega))

theorem OMA.solution : type_of% @OMA.S_mo_182948.main := by
  intro n f ht hf
  obtain ⟨i, hi, hti⟩ := ht
  obtain ⟨j, hj, hfj⟩ := hf
  by_contra hn
  have h : ∀ k < n, f k = f (k + 1) := by
    intro k hk
    by_contra hne
    exact hn ⟨k, hk, hne⟩
  have he := (oma_eq_of_no_change f n h i hi).trans (oma_eq_of_no_change f n h j hj).symm
  rw [hti, hfj] at he
  cases he
