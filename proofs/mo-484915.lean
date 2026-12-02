import OMAStatements.S_mo_484915
import Mathlib

namespace OMA.W254a

def adjS : Matrix (Fin 2) (Fin 2) ℂ ≃+* (Matrix (Fin 2) (Fin 2) ℂ)ᵐᵒᵖ where
  toFun a := MulOpposite.op a.adjugate
  invFun a := (MulOpposite.unop a).adjugate
  left_inv a := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]
  right_inv a := by
    apply MulOpposite.unop_injective
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]
  map_mul' a b := by
    apply MulOpposite.unop_injective; simp [Matrix.adjugate_mul_distrib]
  map_add' a b := by
    apply MulOpposite.unop_injective
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two, add_comm]

def q : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]

end OMA.W254a

open OMA.W254a in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_484915.main) := by
  intro h
  have hz : ∃ z : ℂ, (∀ d : ℂ, z * d = d * z) ∧ z ∉ Set.range (algebraMap ℝ ℂ) := by
    refine ⟨Complex.I, fun d => mul_comm _ _, ?_⟩
    rintro ⟨r, hr⟩
    have := congrArg Complex.im hr
    simp at this
  have hinv : Function.Involutive (fun a => MulOpposite.unop (adjS a)) := by
    intro a
    ext i j; fin_cases i <;> fin_cases j <;> simp [adjS, Matrix.adjugate_fin_two]
  have hk : ∀ k : ℝ, MulOpposite.unop (adjS (algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℂ) k)) =
      algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℂ) ((RingEquiv.refl ℝ) k) := by
    intro k
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [adjS, Matrix.adjugate_fin_two, Matrix.algebraMap_matrix_apply]
  obtain ⟨t, e, -, -, he⟩ := h ℝ ℂ (RingEquiv.refl ℝ) (fun x => rfl) hz 2 (by norm_num) adjS hinv hk
  have hp : e (e.symm q) = q := e.apply_symm_apply q
  have h1 : e (MulOpposite.unop (adjS (e.symm q))) = q := by
    ext i j
    rw [he, hp]
    fin_cases i <;> fin_cases j <;> simp [q]
  have h2 : (e.symm q).adjugate = e.symm q := by
    apply e.injective
    rw [hp]
    exact h1
  have hqq : q * q = q := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [q, Matrix.mul_apply, Fin.sum_univ_two]
  have h3 : e.symm q * e.symm q = e.symm q := by
    rw [← map_mul, hqq]
  have h4 : e.symm q = (e.symm q).det • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have := Matrix.mul_adjugate (e.symm q)
    rw [h2, h3] at this
    exact this
  set d := (e.symm q).det with hd
  have h5 : d * d = d := by
    have := congrFun (congrFun h3 0) 0
    rw [h4] at this
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have h6 : d = 0 ∨ d = 1 := by
    have : d * (d - 1) = 0 := by ring_nf; ring_nf at h5; rw [h5]; ring
    rcases mul_eq_zero.mp this with h | h
    · left; exact h
    · right; exact sub_eq_zero.mp h
  rcases h6 with h | h
  · rw [h, zero_smul] at h4
    have : q = 0 := by rw [← hp, h4, map_zero]
    have := congrFun (congrFun this 0) 0
    simp [q] at this
  · rw [h, one_smul] at h4
    have : q = 1 := by rw [← hp, h4, map_one]
    have := congrFun (congrFun this 1) 1
    simp [q] at this
