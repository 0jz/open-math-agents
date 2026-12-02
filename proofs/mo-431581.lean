import OMAStatements.S_mo_431581

open OMA.S_mo_431581 Matrix BigOperators

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_431581.main) := by
  intro h
  let u : Fin 3 → Fin 3 → ℝ := fun k => Pi.single k (1 : ℝ)
  have hu : ∀ k : Fin 3, dotProduct (u k) (u k) = 1 := by
    intro k
    fin_cases k <;> simp [u, dotProduct, Fin.sum_univ_three]
  obtain ⟨R, θ, _, _, hRne, _, hobj⟩ := h u u hu
  have hrot : ∀ k : Fin 3, axisRotate (u k) (θ k) (u k) = u k := by
    intro k
    funext i
    simp only [axisRotate, cross_self, Pi.zero_apply, mul_zero, add_zero, hu k]
    ring
  simp only [objective, hrot] at hobj
  have hzero : ∀ k : Fin 3, ∀ i : Fin 3, (u k i - R.mulVec (u k) i) ^ 2 = 0 := by
    have hk : ∀ k ∈ (Finset.univ : Finset (Fin 3)),
        ∑ i : Fin 3, (u k i - R.mulVec (u k) i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
        Finset.sum_nonneg (fun i _ => sq_nonneg _))).mp hobj
    intro k i
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp (hk k (Finset.mem_univ k))
      i (Finset.mem_univ i)
  apply hRne
  ext i k
  have hsq := sq_eq_zero_iff.mp (hzero k i)
  have hmv : R.mulVec (u k) i = R i k := by
    simp [u, Matrix.mulVec_single]
  have h1 : (1 : Matrix (Fin 3) (Fin 3) ℝ) i k = u k i := by
    simp [u, Matrix.one_apply, Pi.single_apply, eq_comm]
  linarith
