import OMAStatements.S_mo_26365

open Filter Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_26365.main) := by
  intro h
  let A : Matrix (Fin 3) (Fin 3) ℝ := !![1, -2, -2; -2, 1, 0; 2, 0, 1]
  have hJ : ∀ v : Fin 3 → ℝ, OMA.S_mo_26365.jacobi A 0 v =
      ![2 * v 1 + 2 * v 2, 2 * v 0, -2 * v 0] := by
    intro v; funext i
    fin_cases i <;>
      simp [OMA.S_mo_26365.jacobi, Finset.sum_erase_eq_sub, Fin.sum_univ_three, A] <;> ring
  have hdiag : ∀ i, A i i ≠ 0 := by intro i; fin_cases i <;> simp [A]
  have h3 : ∀ v, (OMA.S_mo_26365.jacobi A 0)^[3] v = 0 := by
    intro v
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, hJ]
    funext i; fin_cases i <;> simp <;> ring
  have hfix : OMA.S_mo_26365.jacobi A 0 0 = 0 := by
    rw [hJ]; funext i; fin_cases i <;> simp
  have hconv : ∀ x, OMA.S_mo_26365.convergesFrom (OMA.S_mo_26365.jacobi A 0) x := by
    intro x
    refine ⟨0, tendsto_const_nhds.congr' ?_⟩
    rw [EventuallyEq, eventually_atTop]
    refine ⟨3, fun k hk => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [add_comm, Function.iterate_add_apply, h3]
    exact (Function.iterate_fixed hfix m).symm
  have hit : ∀ k : ℕ, (OMA.S_mo_26365.projection ∘ OMA.S_mo_26365.jacobi A 0)^[k] ![1, 1, 0]
      = ![(2:ℝ) ^ k, 2 ^ k, 0] := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, Function.comp_apply, hJ]
      funext i
      fin_cases i
      · show max (2 * (2:ℝ) ^ k + 2 * 0) 0 = 2 ^ (k + 1)
        rw [max_eq_left (by positivity)]; ring
      · show max (2 * (2:ℝ) ^ k) 0 = 2 ^ (k + 1)
        rw [max_eq_left (by positivity)]; ring
      · show max (-2 * (2:ℝ) ^ k) 0 = 0
        rw [max_eq_right (by nlinarith [pow_pos (two_pos : (0:ℝ) < 2) k])]
  obtain ⟨y, hy⟩ := h 3 A 0 hdiag hconv ![1, 1, 0] (by intro i; fin_cases i <;> simp)
  have h0 := ((continuous_apply (0 : Fin 3)).tendsto y).comp hy
  have hT : Tendsto (fun k : ℕ => (2:ℝ) ^ k) atTop (𝓝 (y 0)) := by
    refine h0.congr ?_
    intro k
    show ((OMA.S_mo_26365.projection ∘ OMA.S_mo_26365.jacobi A 0)^[k] ![1, 1, 0]) 0 = 2 ^ k
    rw [hit]; rfl
  exact not_tendsto_nhds_of_tendsto_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two) _ hT
