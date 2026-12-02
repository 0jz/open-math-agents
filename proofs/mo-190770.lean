import OMAStatements.S_mo_190770
import Mathlib

namespace OMA.S_mo_190770

private lemma sign_comm_eq_one (g h : Equiv.Perm (Fin 3)) :
    Equiv.Perm.sign (g * h * g⁻¹ * h⁻¹) = 1 := by
  simp only [map_mul, map_inv]
  have hg := Int.units_eq_one_or (Equiv.Perm.sign g)
  have hh := Int.units_eq_one_or (Equiv.Perm.sign h)
  rcases hg with hg | hg <;> rcases hh with hh | hh <;> simp [hg, hh]

private lemma solution_aux :
    (∀ g h : Equiv.Perm (Fin 3), orderOf (g * h * g⁻¹ * h⁻¹) ≠ 2) ∧
    ∀ σ : Equiv.Perm (Fin 3),
      (∃ g h : Equiv.Perm (Fin 3), σ = g * h * g⁻¹ * h⁻¹) ↔ Equiv.Perm.sign σ = 1 := by
  have hpart2 : ∀ σ : Equiv.Perm (Fin 3),
      (∃ g h : Equiv.Perm (Fin 3), σ = g * h * g⁻¹ * h⁻¹) ↔ Equiv.Perm.sign σ = 1 := by
    intro σ
    constructor
    · rintro ⟨g, h, rfl⟩
      exact sign_comm_eq_one g h
    · intro hsign
      have hcases : σ = 1 ∨ σ = Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ∨
          σ = Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 := by
        revert σ hsign
        decide
      rcases hcases with rfl | rfl | rfl
      · exact ⟨1, 1, by simp⟩
      · exact ⟨Equiv.swap 0 1, Equiv.swap 0 2, by decide⟩
      · exact ⟨Equiv.swap 0 2, Equiv.swap 0 1, by decide⟩
  refine ⟨?_, hpart2⟩
  intro g h hord
  have hsign : Equiv.Perm.sign (g * h * g⁻¹ * h⁻¹) = 1 := sign_comm_eq_one g h
  have hcases : g * h * g⁻¹ * h⁻¹ = 1 ∨
      g * h * g⁻¹ * h⁻¹ = Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ∨
      g * h * g⁻¹ * h⁻¹ = Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 := by
    generalize g * h * g⁻¹ * h⁻¹ = σ at hsign ⊢
    revert σ hsign
    decide
  rcases hcases with heq | heq | heq
  · rw [heq, orderOf_one] at hord; norm_num at hord
  · have h3 : (g * h * g⁻¹ * h⁻¹) ^ 3 = 1 := by rw [heq]; decide
    have hdvd : orderOf (g * h * g⁻¹ * h⁻¹) ∣ 3 := orderOf_dvd_of_pow_eq_one h3
    rw [hord] at hdvd; norm_num at hdvd
  · have h3 : (g * h * g⁻¹ * h⁻¹) ^ 3 = 1 := by rw [heq]; decide
    have hdvd : orderOf (g * h * g⁻¹ * h⁻¹) ∣ 3 := orderOf_dvd_of_pow_eq_one h3
    rw [hord] at hdvd; norm_num at hdvd

end OMA.S_mo_190770

theorem OMA.solution : type_of% @OMA.S_mo_190770.main := OMA.S_mo_190770.solution_aux
