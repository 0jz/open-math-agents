import OMAStatements.S_mo_261287

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_261287.main := by
  intro m d _ c roots weights _ hweights hroots hrec hinit
  have hm : ∀ k : ℕ, m k = ∑ i : Fin d, weights i * roots i ^ k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hk : k < d
      · exact hinit ⟨k, hk⟩
      · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp hk)
        rw [hrec k']
        have hih : ∀ j : Fin d, m (k' + (j : ℕ)) = ∑ i : Fin d, weights i * roots i ^ (k' + (j : ℕ)) :=
          fun j => ih (k' + (j : ℕ)) (by omega)
        simp_rw [hih, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        calc ∑ j : Fin d, c j * (weights i * roots i ^ (k' + (j : ℕ)))
            = (weights i * roots i ^ k') * ∑ j : Fin d, c j * roots i ^ (j : ℕ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [pow_add]
              ring
          _ = (weights i * roots i ^ k') * roots i ^ d := by rw [← hroots i]
          _ = weights i * roots i ^ (k' + d) := by rw [pow_add]; ring
  refine ⟨∑ i : Fin d, ENNReal.ofReal (weights i) • Measure.dirac (roots i), ?_, ?_⟩
  · exact ⟨by simp⟩
  · intro k
    have hint : ∀ i ∈ (Finset.univ : Finset (Fin d)),
        Integrable (fun x : ℝ => x ^ k) (ENNReal.ofReal (weights i) • Measure.dirac (roots i)) :=
      fun i _ => (integrable_dirac (f := fun x : ℝ => x ^ k) (a := roots i) (by simp)).smul_measure
        ENNReal.ofReal_ne_top
    refine ⟨integrable_finsetSum_measure.mpr hint, ?_⟩
    rw [integral_finsetSum_measure hint]
    simp_rw [integral_smul_measure, integral_dirac, smul_eq_mul]
    rw [hm k]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.toReal_ofReal (hweights i)]
