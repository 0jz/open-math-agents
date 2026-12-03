import OMAStatements.S_mo_225648
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_225648.main := by
  refine ⟨![![1/2, 1/2, 0], ![0, 0, 1]], ![1/2, 0, 1/2], ?_, ?_, ?_, ?_⟩
  · intro x
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases x <;> fin_cases i <;> norm_num
    · fin_cases x <;> (simp [Fin.sum_univ_succ] <;> norm_num)
  · refine ⟨?_, ?_⟩
    · intro i
      fin_cases i <;> norm_num
    · (simp [Fin.sum_univ_succ] <;> norm_num)
  · have key : ∀ E : Finset (Fin 3),
        (∃ x : Fin 2, (∑ j ∈ E, (![![1/2, 1/2, 0], ![0, 0, 1]] : Fin 2 → Fin 3 → ℚ) x j)
            ≤ ∑ j ∈ E, (![1/2, 0, 1/2] : Fin 3 → ℚ) j) ∧
        (∃ x : Fin 2, (∑ j ∈ E, (![1/2, 0, 1/2] : Fin 3 → ℚ) j)
            ≤ ∑ j ∈ E, (![![1/2, 1/2, 0], ![0, 0, 1]] : Fin 2 → Fin 3 → ℚ) x j) := by
      decide +kernel
    have hk : ∀ (x : Fin 2) (j : Fin 3), (![![1/2, 1/2, 0], ![0, 0, 1]] : Fin 2 → Fin 3 → ℝ) x j
        = (((![![1/2, 1/2, 0], ![0, 0, 1]] : Fin 2 → Fin 3 → ℚ) x j : ℚ) : ℝ) := by
      intro x j
      fin_cases x <;> fin_cases j <;> simp
    have hv : ∀ (j : Fin 3), (![1/2, 0, 1/2] : Fin 3 → ℝ) j
        = (((![1/2, 0, 1/2] : Fin 3 → ℚ) j : ℚ) : ℝ) := by
      intro j
      fin_cases j <;> simp
    intro E
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := key E
    refine ⟨⟨x, ?_⟩, ⟨y, ?_⟩⟩
    · have := (Rat.cast_le (K := ℝ)).mpr hx
      push_cast at this
      rw [Finset.sum_congr rfl (fun j _ => hk x j), Finset.sum_congr rfl (fun j _ => hv j)]
      exact this
    · have := (Rat.cast_le (K := ℝ)).mpr hy
      push_cast at this
      rw [Finset.sum_congr rfl (fun j _ => hk y j), Finset.sum_congr rfl (fun j _ => hv j)]
      exact this
  · rintro ⟨μ, ⟨hμ0, hμ1⟩, hμ⟩
    have e0 := hμ 0
    have e1 := hμ 1
    simp [Fin.sum_univ_two] at e0 e1
    rw [Fin.sum_univ_two] at hμ1
    have := hμ0 1
    linarith
