import OMAStatements.S_mo_124111

open Polynomial Polynomial.Chebyshev Set

lemma OMA.monic_interval_bound {n : ℕ} {p : Polynomial ℝ} (hp : p.Monic)
    (hd : p.natDegree = n) :
    ∃ x ∈ Icc (-1 : ℝ) 1, (1 / 2 : ℝ) ^ (n - 1) ≤ |p.eval x| := by
  obtain ⟨x, hx, hmax⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num)) p.continuous.abs.continuousOn
  refine ⟨x, hx, ?_⟩
  by_contra! hlt
  let a : ℝ := (1 / 2 : ℝ) ^ (n - 1)
  let t : ℝ := (|p.eval x| + a) / 2
  have ht : 0 < t := by dsimp [t, a]; positivity
  have hxt : |p.eval x| ≤ t := by dsimp [t, a]; linarith
  have hta : t < a := by dsimp [t, a]; linarith
  let q : Polynomial ℝ := C t⁻¹ * p
  have hqdeg : q.degree ≤ n := by
    rw [show q = C t⁻¹ * p from rfl, degree_C_mul (inv_ne_zero ht.ne'),
      degree_eq_natDegree hp.ne_zero, hd]
  have hqbnd (y : ℝ) (hy : y ∈ Icc (-1 : ℝ) 1) : |q.eval y| ≤ 1 := by
    simp only [q, eval_mul, eval_C, abs_mul, abs_of_pos (inv_pos.mpr ht)]
    calc
      t⁻¹ * |p.eval y| ≤ t⁻¹ * t :=
        mul_le_mul_of_nonneg_left (le_trans (hmax hy) hxt) (inv_nonneg.mpr ht.le)
      _ = 1 := inv_mul_cancel₀ ht.ne'
  have hlead := leadingCoeff_le_of_forall_abs_le_one hqdeg hqbnd
  rw [show q = C t⁻¹ * p from rfl, leadingCoeff_mul, leadingCoeff_C, hp.leadingCoeff,
    mul_one] at hlead
  have h := mul_le_mul_of_nonneg_right hlead ht.le
  rw [inv_mul_cancel₀ ht.ne'] at h
  have hab : (2 : ℝ) ^ (n - 1) * a = 1 := by
    dsimp [a]
    rw [← mul_pow]
    norm_num
  have h' := mul_lt_mul_of_pos_left hta (show 0 < (2 : ℝ) ^ (n - 1) by positivity)
  rw [hab] at h'
  exact (not_lt_of_ge h) h'

theorem OMA.solution : type_of% @OMA.S_mo_124111.main := by
  intro n _ p hp hd
  exact OMA.monic_interval_bound hp hd
