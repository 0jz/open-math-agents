import OMAStatements.S_mo_230335
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_230335.main := by
  intro P Q A B m hA hB hP hQ
  rw [coeff_mul]
  let s := Finset.HasAntidiagonal.antidiagonal m
  have hterm : ∀ x ∈ s, |P.coeff x.1 * Q.coeff x.2| ≤ A * B := by
    intro x hx
    rw [abs_mul]
    exact mul_le_mul (hP _) (hQ _) (abs_nonneg _) hA
  have habs : |∑ x ∈ s, P.coeff x.1 * Q.coeff x.2| ≤ ∑ x ∈ s, |P.coeff x.1 * Q.coeff x.2| :=
    Finset.abs_sum_le_sum_abs _ _
  have hsum : (∑ x ∈ s, |P.coeff x.1 * Q.coeff x.2|) ≤ ∑ _x ∈ s, A * B :=
    Finset.sum_le_sum (fun x hx => hterm x hx)
  calc
    |∑ x ∈ s, P.coeff x.1 * Q.coeff x.2| ≤ ∑ x ∈ s, |P.coeff x.1 * Q.coeff x.2| := habs
    _ ≤ ∑ _x ∈ s, A * B := hsum
    _ = ((m+1 : ℕ) : ℤ)*A*B := by
      simp [s, Finset.sum_const, mul_assoc]
