import OMAStatements.S_mo_106256
import Mathlib

open OMA.S_mo_106256

private lemma det_eq_of_mem_orbit {M N : Matrix (Fin 2) (Fin 2) ℂ}
    (h : N ∈ orbit M) : N.det = M.det := by
  obtain ⟨g, rfl⟩ := h
  rw [Matrix.det_mul, Matrix.det_mul, g.prop, g⁻¹.prop, one_mul, mul_one]

theorem OMA.solution : type_of% @OMA.S_mo_106256.main := by
  constructor
  · intro heq
    have hclosed : IsClosed {N : Matrix (Fin 2) (Fin 2) ℂ | N.det = 0} :=
      isClosed_eq continuous_id.matrix_det continuous_const
    have hsub : orbit !![(0 : ℂ), 0; 1, 0] ⊆ {N : Matrix (Fin 2) (Fin 2) ℂ | N.det = 0} := by
      intro N hN
      rw [Set.mem_ofPred_eq, det_eq_of_mem_orbit hN]
      simp [Matrix.det_fin_two]
    have hclos : closure (orbit !![(0 : ℂ), 0; 1, 0]) ⊆
        {N : Matrix (Fin 2) (Fin 2) ℂ | N.det = 0} :=
      closure_minimal hsub hclosed
    have hmem : !![(1 : ℂ), 0; 0, -1] ∈ sl2 := by
      simp [sl2, Matrix.trace_fin_two]
    rw [← heq] at hmem
    have hdet0 : (!![(1 : ℂ), 0; 0, -1]).det = 0 := hclos hmem
    simp [Matrix.det_fin_two] at hdet0
  · intro heq
    have h0mem : (0 : Matrix (Fin 2) (Fin 2) ℂ) ∈
        {N | ∃ c : ℂ, N = c • !![(1 : ℂ), 0; 0, -1]} :=
      ⟨0, by simp⟩
    rw [← heq] at h0mem
    have hdet := det_eq_of_mem_orbit h0mem
    simp [Matrix.det_fin_two] at hdet
