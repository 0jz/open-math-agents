import OMAStatements.S_mo_135105
import Mathlib

open Polynomial

 theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_135105.main) := by
  intro h
  let P : ℂ[X] := 0
  let Q : ℂ[X] := 1
  let A : ℂ[X] := 0
  let B : ℂ[X] := 1
  have hcPQ : IsCoprime P Q := by
    exact ⟨0, 1, by simp [Q]⟩
  have hQ : Q ≠ 0 := by simp [Q]
  have hcAB : IsCoprime A B := by
    simp [A, B]
    assumption
  have hB : B ≠ 0 := by simp [B]
  have hrel : A * Q ^ 2 = (derivative P * Q - P * derivative Q) * B := by
    simp [P, Q, A, B]
  let z : Fin (A.natDegree + 1) → ℂ := fun _ => 0
  have hz : Function.Injective z := by
    intro i j hij
    exact Fin.eq_zero i |>.trans (Fin.eq_zero j).symm
  have hzq : ∀ i, Q.eval (z i) ≠ 0 := by simp [Q]
  obtain ⟨δ, hδ, hsolve⟩ := h P Q A B hcPQ hQ hcAB hB hrel z hz hzq 1 (by norm_num)
  let a : Fin (A.natDegree + 1) → ℂ := fun _ => (δ / 2 : ℝ)
  have ha : ∑ i, ‖a i - (derivative P * Q - P * derivative Q).eval (z i) / (Q.eval (z i)) ^ 2‖ < δ := by
    simp [a, P, Q, A, z]
    norm_num
    change ((Finset.univ : Finset (Fin 1)).card : ℝ) * (|δ| / 2) < δ
    rw [show (Finset.univ : Finset (Fin 1)).card = 1 by decide, abs_of_pos hδ]
    simpa using half_lt_self hδ
  obtain ⟨P₁, Q₁, hQ1, hdegP, hdegQ, _, _, hi⟩ := hsolve a ha
  have hPconst : P₁ = C (P₁.coeff 0) := eq_C_of_natDegree_eq_zero (by simpa [P] using hdegP)
  have hQconst : Q₁ = C (Q₁.coeff 0) := eq_C_of_natDegree_eq_zero (by simpa [Q] using hdegQ)
  have hder : derivative P₁ * Q₁ - P₁ * derivative Q₁ = 0 := by
    rw [hPconst, hQconst]
    simp
  have he := hi 0
  have hh := he.2
  rw [hder] at hh
  have hn : a 0 ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity : δ / 2 ≠ 0)
  exact hn (by simpa using hh.symm)
