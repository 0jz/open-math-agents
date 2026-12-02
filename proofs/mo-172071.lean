import OMAStatements.S_mo_172071
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_172071.main := by
  have hP : OMA.S_mo_172071.P.degree = 2 := by
    unfold OMA.S_mo_172071.P; compute_degree!
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [OMA.S_mo_172071.P]
  · simp [OMA.S_mo_172071.P]
  · unfold OMA.S_mo_172071.Q; monicity!
  · simp [OMA.S_mo_172071.Q]
  · simp [OMA.S_mo_172071.Q]
  · rw [Polynomial.discr_of_degree_eq_two hP]
    simp [OMA.S_mo_172071.P, Polynomial.coeff_X, Polynomial.coeff_X_pow]

