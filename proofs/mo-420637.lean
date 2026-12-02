import OMAStatements.S_mo_420637
import Mathlib

open OMA.S_mo_420637 in
theorem OMA.solution : type_of% @OMA.S_mo_420637.main := by
  -- the Zariski closure of the orbit of 1 is everything
  have hall : ∀ v : Mat, v ∈ zariskiClosure (orbit 1) := by
    intro v f hf
    let D : MvPolynomial (Fin 2 × Fin 2) ℂ :=
      MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) - MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0)
    have hD : ∀ w : Mat, MvPolynomial.eval (fun ij => w ij.1 ij.2) D = w.det := by
      intro w
      simp [D, Matrix.det_fin_two]
    have hprod : f * D = 0 := by
      apply MvPolynomial.funext
      intro x
      let w : Mat := Matrix.of fun i j => x (i, j)
      have hx : x = fun ij => w ij.1 ij.2 := by funext ij; simp [w]
      rw [hx, map_mul, map_zero, hD]
      by_cases hw : w.det = 0
      · rw [hw, mul_zero]
      · have hu : IsUnit w := (Matrix.isUnit_iff_isUnit_det w).mpr (Ne.isUnit hw)
        have : w ∈ orbit 1 := ⟨hu.unit, by simp⟩
        rw [hf w this, zero_mul]
    have hD0 : D ≠ 0 := by
      intro h0
      have := hD 1
      rw [h0, map_zero, Matrix.det_one] at this
      exact zero_ne_one this
    have hf0 : f = 0 := by
      rcases mul_eq_zero.mp hprod with h | h
      · exact h
      · exact absurd h hD0
    rw [hf0, map_zero]
  refine ⟨hall 0, fun t => !![(t : ℂ), -1; 0, 0], fun t => hall _, ?_⟩
  rintro s t ⟨g, hg⟩
  have h00 := congrFun (congrFun hg 0) 0
  have h01 := congrFun (congrFun hg 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01
  rw [h01] at h00
  simpa using h00
