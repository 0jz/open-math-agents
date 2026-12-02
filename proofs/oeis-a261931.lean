import OMAStatements.S_oeis_a261931

theorem OMA.solution : type_of% @OMA.S_oeis_a261931.main := by
  have hlen : ∀ k : ℕ, (OMA.S_oeis_a261931.build k).length = 2 * k + 2 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      simp [OMA.S_oeis_a261931.build, OMA.S_oeis_a261931.step, ih]
      omega
  have hget : ∀ (l : List ℕ) (x y : ℕ), ((l ++ [x]) ++ [y]).getD l.length 0 = x := by
    intro l x y
    induction l with
    | nil => rfl
    | cons _ t ih => simpa using ih
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  unfold OMA.S_oeis_a261931.a261931
  have hdiv : 2 * (k + 1) / 2 = k + 1 := by omega
  rw [hdiv]
  dsimp only [OMA.S_oeis_a261931.build, OMA.S_oeis_a261931.step]
  have hidx : 2 * (k + 1) = (OMA.S_oeis_a261931.build k).length := by
    rw [hlen k]
    omega
  rw [hidx]
  exact hget _ _ _
