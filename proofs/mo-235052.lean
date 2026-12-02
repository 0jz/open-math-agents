import OMAStatements.S_mo_235052
import Mathlib

namespace OMA.W239

open OMA.S_mo_235052

theorem filt : (Finset.univ.filter (fun s : Fin 3 → Fin 3 × Fin 3 => IsChain s)) =
    {![(0,1),(0,2),(1,2)], ![(0,1),(1,2),(0,1)], ![(1,2),(0,1),(1,2)], ![(1,2),(0,2),(0,1)]} := by
  decide +kernel

theorem alpha_eq (A : Matrix (Fin 3) (Fin 3) ℤ) : alpha 3 A =
    (A 0 0 - A 0 1) * (A 1 0 - A 1 2) * (A 2 1 - A 2 2)
    + (A 0 0 - A 0 1) * (A 1 1 - A 1 2) * (A 2 0 - A 2 1)
    + (A 0 1 - A 0 2) * (A 1 0 - A 1 1) * (A 2 1 - A 2 2)
    + (A 0 1 - A 0 2) * (A 1 0 - A 1 2) * (A 2 0 - A 2 1) := by
  have h : alpha 3 A = ∑ s ∈ Finset.univ.filter (fun s : Fin 3 → Fin 3 × Fin 3 => IsChain s),
    ∏ k : Fin 3, (A k (s k).1 - A k (s k).2) := rfl
  rw [h, filt]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp only [Fin.prod_univ_three]
  simp
  ring

end OMA.W239

theorem OMA.solution : type_of% @OMA.S_mo_235052.main := by
  intro A
  have hA : ∀ B : Matrix (Fin 3) (Fin 3) ℤ, OMA.S_mo_235052.alpha 3 B = _ := OMA.W239.alpha_eq
  constructor
  · intro k l
    change OMA.S_mo_235052.alpha 3 ((Matrix.of A : Matrix (Fin 3) (Fin 3) ℤ).submatrix (Equiv.swap (k : Fin 3) (l : Fin 3)) id) = OMA.S_mo_235052.alpha 3 (Matrix.of A : Matrix (Fin 3) (Fin 3) ℤ)
    rw [hA, hA]
    revert k l
    intro k l
    fin_cases k <;> fin_cases l <;> simp [Equiv.swap_apply_def] <;> ring
  · intro i j hij
    change OMA.S_mo_235052.alpha 3 ((Matrix.of A : Matrix (Fin 3) (Fin 3) ℤ).submatrix id (Equiv.swap i j)) = - OMA.S_mo_235052.alpha 3 (Matrix.of A : Matrix (Fin 3) (Fin 3) ℤ)
    rw [hA, hA]
    fin_cases i <;> fin_cases j <;> simp [Equiv.swap_apply_def] at hij ⊢ <;> ring
