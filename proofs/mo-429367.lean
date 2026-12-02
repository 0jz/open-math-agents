import OMAStatements.S_mo_429367
import Mathlib

namespace OMA.W221B

open Polynomial in
theorem key {n : ℕ} (M : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (x : ℝ)
    (h : ∀ i j, HasDerivAt (fun s => M s i j) (B i j) x) :
    HasDerivAt (fun s => (M s).det)
      (∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∑ i, (∏ j ∈ Finset.univ.erase i, M x (σ j) j) • B (σ i) i) x := by
  simp_rw [Matrix.det_apply']
  apply HasDerivAt.fun_sum
  intro σ _
  apply HasDerivAt.const_mul
  have := HasDerivAt.finsetProd (u := Finset.univ) (f := fun i s => M s (σ i) i) (x := x)
    (fun i _ => h (σ i) i)
  convert this using 1
  ext s
  simp [Finset.prod_apply]

end OMA.W221B

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_429367.main := by
  intro n A B t hA
  refine ⟨Matrix.det ((X : ℝ[X]) • B.map C + (A t).map C), ?_, ?_, ?_, ?_⟩
  · intro u
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp [Matrix.add_apply]
    ring
  · exact coeff_det_X_add_C_zero _ _
  · have hev : ∀ u : ℝ, (Matrix.det ((X : ℝ[X]) • B.map C + (A t).map C)).eval u
        = (A t + u • B).det := by
      intro u
      rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
      congr 1
      ext i j
      simp [Matrix.add_apply]
      ring
    have h1 : (Matrix.det ((X : ℝ[X]) • B.map C + (A t).map C)).coeff 1
        = deriv (fun u : ℝ => (A t + u • B).det) 0 := by
      rw [← funext hev, Polynomial.deriv, ← Polynomial.coeff_zero_eq_eval_zero,
        Polynomial.coeff_derivative]
      simp
    rw [h1]
    have k1 := OMA.W221B.key A B t hA
    have k2 := OMA.W221B.key (fun u : ℝ => A t + u • B) B 0 (fun i j => by
      have := ((hasDerivAt_id (0:ℝ)).mul_const (B i j)).const_add (A t i j)
      simpa [Matrix.add_apply] using this)
    rw [k1.deriv, k2.deriv]
    simp
  · have := coeff_det_X_add_C_card B (A t)
    simpa using this

