import OMAStatements.S_mo_411905
import Mathlib

theorem OMA.S_mo_411905.aux_part1 (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (w : Fin n → ℝ) (hw : OMA.S_mo_411905.weightedDominance A w) (μ : ℂ)
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (A.map Complex.ofReal)) μ) : 0 < μ.re := by
  obtain ⟨hwpos, hdom⟩ := hw
  cases isEmpty_or_nonempty (Fin n) with
  | inl h => exact absurd Submodule.eq_bot_of_subsingleton hμ
  | inr h =>
  obtain ⟨v, h_eg, h_nz⟩ := hμ.exists_hasEigenvector
  obtain ⟨i, -, h_i⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => ‖v i‖ / w i)
  have hle : ∀ j, ‖v j‖ / w j ≤ ‖v i‖ / w i := fun j =>
    h_i ▸ Finset.le_sup' (fun i => ‖v i‖ / w i) (Finset.mem_univ j)
  have h_nz : v i ≠ 0 := by
    contrapose h_nz
    ext j
    have := hle j
    rw [h_nz, norm_zero, zero_div, div_le_iff₀ (hwpos j), zero_mul] at this
    simpa using le_antisymm this (norm_nonneg _)
  have hvi : 0 < ‖v i‖ := norm_pos_iff.mpr h_nz
  have heq : μ * v i = ∑ x, (A.map Complex.ofReal) i x * v x := by
    rw [← dotProduct, ← Matrix.mulVec]
    exact (congrFun (Module.End.mem_eigenspace_iff.mp h_eg) i).symm
  have key : (μ - A i i) * v i = ∑ j ∈ Finset.univ.erase i, (A i j : ℂ) * v j := by
    rw [sub_mul, heq, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    simp [Matrix.map_apply]
  have hb : ‖μ - A i i‖ * ‖v i‖ < A i i * ‖v i‖ := by
    rw [← norm_mul, key]
    calc ‖∑ j ∈ Finset.univ.erase i, (A i j : ℂ) * v j‖
        ≤ ∑ j ∈ Finset.univ.erase i, |A i j| * ‖v j‖ := by
          refine (norm_sum_le _ _).trans (le_of_eq ?_)
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ∑ j ∈ Finset.univ.erase i, |A i j| * w j * (‖v i‖ / w i) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have := hle j
          rw [div_le_iff₀ (hwpos j)] at this
          linarith
      _ = (∑ j ∈ Finset.univ.erase i, |A i j| * w j) * (‖v i‖ / w i) := by
          rw [Finset.sum_mul]
      _ < (A i i * w i) * (‖v i‖ / w i) :=
          mul_lt_mul_of_pos_right (hdom i) (div_pos hvi (hwpos i))
      _ = A i i * ‖v i‖ := by field_simp [(hwpos i).ne']
  have hb' : ‖μ - A i i‖ < A i i := lt_of_mul_lt_mul_right hb hvi.le
  have hre : |(μ - A i i).re| ≤ ‖μ - A i i‖ := Complex.abs_re_le_norm _
  simp only [Complex.sub_re, Complex.ofReal_re] at hre
  have := neg_abs_le (μ.re - A i i)
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_411905.main := by
  refine ⟨fun n A _ ⟨w, hw⟩ μ hμ => OMA.S_mo_411905.aux_part1 n A w hw μ hμ, ?_⟩
  refine ⟨!![1, 2; 2, 5], ?_, ?_, ⟨0, ?_⟩, ![9, 4], ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · intro i; fin_cases i <;> norm_num
  · simp [OMA.S_mo_411905.rowRadius, Finset.sum_erase_eq_sub, Fin.sum_univ_two]
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> simp [Finset.sum_erase_eq_sub, Fin.sum_univ_two] <;> norm_num

