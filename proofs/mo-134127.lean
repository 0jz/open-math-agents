import OMAStatements.S_mo_134127

open OMA.S_mo_134127

namespace OMA

lemma mo134127_shift (x : V) : J.mulVec x = ![x 1, x 2, 0] := by
  funext i
  fin_cases i <;> simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

lemma mo134127_eigen (x : V) : (∃ c : ℂ, J.mulVec x = c • x) ↔ x ∈ axis := by
  change (∃ c : ℂ, J.mulVec x = c • x) ↔ x 1 = 0 ∧ x 2 = 0
  rw [mo134127_shift]
  constructor
  · rintro ⟨c, h⟩
    have h0 : x 1 = c * x 0 := by simpa using congrFun h 0
    have h1 : x 2 = c * x 1 := by simpa using congrFun h 1
    have h2 : 0 = c * x 2 := by simpa using congrFun h 2
    by_cases hc : c = 0
    · simp [hc] at h0 h1
      exact ⟨h0, h1⟩
    · have hx2 := (mul_eq_zero.mp h2.symm).resolve_left hc
      have hx1 := (mul_eq_zero.mp (h1.symm.trans hx2)).resolve_left hc
      exact ⟨hx1, hx2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨0, ?_⟩
    funext i
    fin_cases i <;> simp [h1, h2]

lemma mo134127_comm (T : M) (h : T * J = J * T)
    (g : T * J.conjTranspose = J.conjTranspose * T) : ∃ c : ℂ, T = c • (1 : M) := by
  have hj (i j : Fin 3) := congrArg (fun A : M => A i j) h
  have hg (i j : Fin 3) := congrArg (fun A : M => A i j) g
  have h10 : T 1 0 = 0 := by
    simpa [Matrix.mul_apply, J, Fin.sum_univ_three, eq_comm] using hj 0 0
  have h20 : T 2 0 = 0 := by
    simpa [Matrix.mul_apply, J, Fin.sum_univ_three, eq_comm] using hj 1 0
  have h21 : T 2 1 = 0 := by
    simpa [Matrix.mul_apply, J, Fin.sum_univ_three] using hj 2 2
  have h11 : T 1 1 = T 0 0 := by
    simpa [Matrix.mul_apply, J, Fin.sum_univ_three] using (hj 0 1).symm
  have h22 : T 2 2 = T 1 1 := by
    simpa [Matrix.mul_apply, J, Fin.sum_univ_three] using (hj 1 2).symm
  have h01 : T 0 1 = 0 := by
    simpa [Matrix.mul_apply, J, Fin.sum_univ_three] using hg 0 0
  have h02 : T 0 2 = 0 := by
    simpa [Matrix.mul_apply, J, Fin.sum_univ_three] using hg 0 1
  have h12 : T 1 2 = 0 := by
    simpa [Matrix.mul_apply, J, Fin.sum_univ_three] using (hg 2 2).symm
  refine ⟨T 0 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.one_apply, h10, h20, h21, h11, h22, h01, h02, h12]
  all_goals first | assumption | exact h22.trans h11

lemma mo134127_plane : ∃ W : Submodule ℂ V, axis ⊂ (W : Set V) ∧ (W : Set V) ⊂ Set.univ ∧
    ∀ x ∈ W, J.mulVec x ∈ W := by
  let W : Submodule ℂ V :=
    { carrier := {x | x 2 = 0}
      zero_mem' := rfl
      add_mem' := by
        intro a b ha hb
        change a 2 = 0 at ha
        change b 2 = 0 at hb
        change a 2 + b 2 = 0
        simp [ha, hb]
      smul_mem' := by
        intro c a ha
        change a 2 = 0 at ha
        change c * a 2 = 0
        simp [ha] }
  refine ⟨W, ?_, ?_, ?_⟩
  · refine ⟨fun x hx => hx.2, ?_⟩
    intro h
    have hh : (![0, 1, 0] : V) ∈ axis := h (show (![0, 1, 0] : V) ∈ (W : Set V) from rfl)
    have hz : (1 : ℂ) = 0 := hh.1
    exact one_ne_zero hz
  · refine ⟨Set.subset_univ _, ?_⟩
    intro h
    have hh : (![0, 0, 1] : V) ∈ (W : Set V) := h (Set.mem_univ _)
    have hz : (1 : ℂ) = 0 := hh
    exact one_ne_zero hz
  · intro x _
    change (J.mulVec x) 2 = 0
    rw [mo134127_shift]
    rfl

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_134127.main := by
  exact ⟨OMA.mo134127_eigen, OMA.mo134127_comm, OMA.mo134127_plane⟩
