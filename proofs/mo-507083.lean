import OMAStatements.S_mo_507083
import Mathlib

open MvPolynomial

private lemma posquart (s : ℝ) : 0 < (6+s)*(3+s)*(6+s)*(2+s) + (6-s)*(3-s)*(6-s)*(2-s) := by
  nlinarith [sq_nonneg s, sq_nonneg (s^2)]

theorem OMA.solution : type_of% @OMA.S_mo_507083.main := by
  intro x y t L
  let F := (∏ i, (L i + t)) + ∏ i, (L i - t)
  refine ⟨F, ?_, ?_, ?_⟩
  · intro a b
    simp [F, t, two_mul]
  · intro z i
    simp only [F, map_add, map_prod, map_sub]
    constructor <;> intro h
    · have hp : ∏ j, ((eval z) (L j) + (eval z) t) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) h
      rw [hp, zero_add]
    · have hp : ∏ j, ((eval z) (L j) - (eval z) t) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) h
      rw [hp, add_zero]
  · rintro ⟨c, a, b, d, he⟩
    have val (u v s : ℝ) := congrArg (eval ![u,v,s]) he
    have h0 := val 0 0 1
    simp [F, L, x, y, t, Fin.prod_univ_succ] at h0
    have hd : d 0 ≠ 0 := by
      intro h
      simp [h] at h0
    let s := -(a 0 * 2 + b 0) / d 0
    have hz : a 0 * 2 + b 0 + d 0 * s = 0 := by
      dsimp [s]
      field_simp
      ring
    have h := val 2 1 s
    have hz' : eval ![(2:ℝ),1,s] (C (a 0) * x + C (b 0) * y + C (d 0) * t) = 0 := by
      simpa [x, y, t] using hz
    have hprod : eval ![(2:ℝ),1,s]
        (∏ i, (C (a i) * x + C (b i) * y + C (d i) * t)) = 0 := by
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ 0) hz'
    have hright : eval ![(2:ℝ),1,s]
        (C c * ∏ i, (C (a i) * x + C (b i) * y + C (d i) * t)) = 0 := by
      rw [map_mul, hprod, mul_zero]
    rw [hright] at h
    simp [F, L, x, y, t, Fin.prod_univ_succ] at h
    linarith only [posquart s, h]
