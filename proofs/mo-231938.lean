import OMAStatements.S_mo_231938
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_231938.main := by
  intro n A
  constructor
  · intro h
    have off : ∀ i l : Fin n, i ≠ l → A i l = 0 := by
      intro i l hil
      let d : Fin n → ℂ := fun k => if k = i then -1 else 1
      have hU : Matrix.diagonal d ∈ Matrix.unitaryGroup (Fin n) ℂ := by
        rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
          Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        congr 1
        funext k
        simp only [d, Pi.star_apply]
        split_ifs <;> simp
      have e := congrFun (congrFun (h _ hU) i) l
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at e
      simp only [d, if_pos rfl, if_neg (Ne.symm hil)] at e
      linear_combination e / 2
    have dg : ∀ i j : Fin n, A i i = A j j := by
      intro i j
      by_cases hij : i = j
      · rw [hij]
      have hU : (Equiv.swap i j).toPEquiv.toMatrix ∈ Matrix.unitaryGroup (Fin n) ℂ := by
        rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
        have h1 := Matrix.conjTranspose_permMatrix (R := ℂ) (Equiv.swap i j)
        have h2 := Matrix.permMatrix_mul (R := ℂ) (Equiv.swap i j)⁻¹ (Equiv.swap i j)
        simp only [Equiv.Perm.permMatrix] at h1 h2
        rw [h1, ← h2]
        simp
      have e := congrFun (congrFun (h _ hU) i) j
      rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv] at e
      simpa [Equiv.swap_apply_left, Equiv.swap_apply_right] using e
    rcases isEmpty_or_nonempty (Fin n) with hn | hn
    · exact ⟨0, Matrix.ext fun k => isEmptyElim k⟩
    · obtain ⟨i0⟩ := hn
      refine ⟨A i0 i0, ?_⟩
      ext k l
      rw [Matrix.scalar_apply, Matrix.diagonal_apply]
      split_ifs with hkl
      · rw [hkl, dg l i0]
      · exact off k l hkl
  · rintro ⟨c, rfl⟩ U _
    exact (Matrix.scalar_commute c (fun _ => mul_comm _ _) U).eq
