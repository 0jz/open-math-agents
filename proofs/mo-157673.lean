import OMAStatements.S_mo_157673

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_157673.main) := by
  intro h
  obtain ⟨c, C, X₀, hc, hC, hX⟩ :=
    h 1 (MvPolynomial.X 0) 1 one_pos (by simp) one_pos
  let S : Set (Fin 1 → ℤ) := { x | ∀ i, |(x i : ℝ)| ≤ 2 * 1 }
  have hS_sub : S ⊆ (fun k : ℤ => fun (_ : Fin 1) => k) '' Set.Icc (-2 : ℤ) 2 := by
    intro x hx
    have hi : |(x 0 : ℝ)| ≤ 2 := by simpa using hx 0
    rw [abs_le] at hi
    refine ⟨x 0, ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩, ?_⟩
    ext i
    fin_cases i
    rfl
  have hS_fin : S.Finite :=
    ((Set.finite_Icc (-2 : ℤ) 2).image _).subset hS_sub
  let M : ℕ := S.ncard
  let X : ℝ := max (max X₀ 1) (((M : ℝ) + 1) / c)
  have hX_ge : X ≥ X₀ := le_trans (le_max_left X₀ 1) (le_max_left _ _)
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right X₀ 1) (le_max_left _ _))
  have h_bound := (hX X hX_ge).1
  have hdeg : (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℤ).totalDegree = 1 := by simp
  rw [hdeg] at h_bound
  simp only [Nat.cast_one, div_one, Real.rpow_one] at h_bound
  have h_count_le : OMA.S_mo_157673.count (MvPolynomial.X (0 : Fin 1)) X 1 ≤ M :=
    Set.ncard_le_ncard (fun x hx => hx.2.2.2) hS_fin
  have h_cX : (M : ℝ) + 1 ≤ c * X := by
    have h1 : ((M : ℝ) + 1) / c ≤ X := le_max_right _ _
    have h2 : ((M : ℝ) + 1) / c * c ≤ X * c := mul_le_mul_of_nonneg_right h1 hc.le
    rw [div_mul_cancel₀ _ hc.ne', mul_comm] at h2
    exact h2
  have h_cast : (OMA.S_mo_157673.count (MvPolynomial.X (0 : Fin 1)) X 1 : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast h_count_le
  linarith
