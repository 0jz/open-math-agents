import OMAStatements.S_mo_344658

open Finset Set OMA.S_mo_344658

theorem OMA.solution : type_of% @OMA.S_mo_344658.main := by
  intro ι _ _ ε hε
  have h_eq : ∀ y : ι → ℝ, entropyConjugate ε y = ε * Real.log (∑ i, Real.exp (y i / ε)) := by
    intro y
    let Z : ℝ := ∑ i, Real.exp (y i / ε)
    have hZ_pos : 0 < Z :=
      Finset.sum_pos (fun i _ => Real.exp_pos (y i / ε)) Finset.univ_nonempty
    let q : ι → ℝ := fun i => Real.exp (y i / ε) / Z
    have hq_pos : ∀ i, 0 < q i := fun i => div_pos (Real.exp_pos _) hZ_pos
    have hq_sum : ∑ i, q i = 1 := by
      dsimp [q]
      rw [← Finset.sum_div, div_self hZ_pos.ne']
    have hq_mem : q ∈ stdSimplex ℝ ι := ⟨fun i => (hq_pos i).le, hq_sum⟩
    have hq_val : entropyValue ε y q = ε * Real.log Z := by
      dsimp [entropyValue]
      have h_term : ∀ i, q i * y i - ε * (q i * Real.log (q i)) = ε * Real.log Z * q i := by
        intro i
        have hlog : Real.log (q i) = y i / ε - Real.log Z := by
          dsimp [q]
          rw [Real.log_div (Real.exp_pos _).ne' hZ_pos.ne', Real.log_exp]
        rw [hlog]
        field_simp [hε.ne']
        ring
      simp_rw [h_term, ← Finset.mul_sum, hq_sum, mul_one]
    have h_ub : ∀ p ∈ stdSimplex ℝ ι, entropyValue ε y p ≤ ε * Real.log Z := by
      intro p hp
      have hp_nonneg : ∀ i, 0 ≤ p i := hp.1
      have hp_sum : ∑ i, p i = 1 := hp.2
      have h_pt : ∀ i, p i * y i - ε * (p i * Real.log (p i)) ≤
          ε * Real.log Z * p i + ε * (q i - p i) := by
        intro i
        by_cases hpi0 : p i = 0
        · rw [hpi0]
          simp only [zero_mul, mul_zero, sub_zero, zero_add]
          exact mul_nonneg hε.le (hq_pos i).le
        · have hpi_pos : 0 < p i := lt_of_le_of_ne (hp_nonneg i) (Ne.symm hpi0)
          have hlog_ineq : Real.log (q i / p i) ≤ q i / p i - 1 :=
            Real.log_le_sub_one_of_pos (div_pos (hq_pos i) hpi_pos)
          have hlog_q : Real.log (q i) = y i / ε - Real.log Z := by
            dsimp [q]
            rw [Real.log_div (Real.exp_pos _).ne' hZ_pos.ne', Real.log_exp]
          have hlog_div : Real.log (q i / p i) = Real.log (q i) - Real.log (p i) :=
            Real.log_div (hq_pos i).ne' hpi_pos.ne'
          rw [hlog_div, hlog_q] at hlog_ineq
          have h_mul := mul_le_mul_of_nonneg_left hlog_ineq (mul_pos hε hpi_pos).le
          have h_lhs : ε * p i * (y i / ε - Real.log Z - Real.log (p i)) =
              p i * y i - ε * (p i * Real.log (p i)) - ε * Real.log Z * p i := by
            field_simp [hε.ne']
            ring
          have h_rhs : ε * p i * (q i / p i - 1) = ε * (q i - p i) := by
            field_simp [hpi_pos.ne']
          linarith
      calc entropyValue ε y p
          = ∑ i, (p i * y i - ε * (p i * Real.log (p i))) := rfl
        _ ≤ ∑ i, (ε * Real.log Z * p i + ε * (q i - p i)) :=
            Finset.sum_le_sum fun i _ => h_pt i
        _ = (∑ i, ε * Real.log Z * p i) + ∑ i, ε * (q i - p i) := Finset.sum_add_distrib
        _ = ε * Real.log Z * (∑ i, p i) + ε * ((∑ i, q i) - (∑ i, p i)) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib]
        _ = ε * Real.log Z := by rw [hp_sum, hq_sum, sub_self, mul_zero, add_zero, mul_one]
    dsimp [entropyConjugate]
    apply le_antisymm
    · refine csSup_le ⟨entropyValue ε y q, q, hq_mem, rfl⟩ ?_
      rintro _ ⟨p, hp, rfl⟩
      exact h_ub p hp
    · refine le_csSup ⟨ε * Real.log Z, ?_⟩ ⟨q, hq_mem, hq_val⟩
      rintro _ ⟨p, hp, rfl⟩
      exact h_ub p hp
  refine ⟨h_eq, ?_⟩
  have h_fun : entropyConjugate (ι := ι) ε = fun y => ε * Real.log (∑ i, Real.exp (y i / ε)) :=
    funext h_eq
  rw [h_fun]
  refine contDiff_const.mul (ContDiff.log ?_ ?_)
  · exact ContDiff.sum fun i _ => ((contDiff_apply ℝ ℝ i).div_const ε).exp
  · intro y
    exact (Finset.sum_pos (fun i _ => Real.exp_pos (y i / ε)) Finset.univ_nonempty).ne'
