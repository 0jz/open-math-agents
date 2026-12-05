import OMAStatements.S_mo_206451
import Mathlib

open MvPolynomial

theorem OMA.aux_irred (m : ℕ) :
    Irreducible (X 0 - X 1 * X 2 ^ m : MvPolynomial (Fin 3) ℂ) := by
  have h : finSuccEquiv ℂ 2 (X 0 - X 1 * X 2 ^ m) =
      Polynomial.X - Polynomial.C (X 0 * X 1 ^ m) := by
    have h1 : (1 : Fin 3) = Fin.succ 0 := rfl
    have h2 : (2 : Fin 3) = Fin.succ 1 := rfl
    rw [h1, h2]
    simp only [map_sub, map_mul, map_pow, finSuccEquiv_X_zero, finSuccEquiv_X_succ]
  have h3 := Polynomial.irreducible_X_sub_C (X 0 * X 1 ^ m : MvPolynomial (Fin 2) ℂ)
  rw [← h] at h3
  exact (MulEquiv.irreducible_iff (finSuccEquiv ℂ 2)).mp h3

theorem OMA.aux_deg (m : ℕ) (hm : 2 ≤ m) :
    (X 0 - X 1 * X 2 ^ m : MvPolynomial (Fin 3) ℂ).totalDegree = m + 1 := by
  have hd : (X 1 * X 2 ^ m : MvPolynomial (Fin 3) ℂ).totalDegree = m + 1 := by
    rw [totalDegree_mul_of_isDomain (X_ne_zero _) (pow_ne_zero _ (X_ne_zero _)),
      totalDegree_X, totalDegree_X_pow]
    omega
  rw [sub_eq_add_neg, totalDegree_add_eq_right_of_totalDegree_lt]
  · rw [totalDegree_neg, hd]
  · rw [totalDegree_neg, hd, totalDegree_X]
    omega

theorem OMA.solution : type_of% @OMA.S_mo_206451.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨X 0 - X 1 * X 2 ^ m,
    Set.range (fun t : ℂ => (0 : Fin 3 → ℂ) + t • ![0, 0, 1]),
    fun a => Set.range (fun t : ℂ => ![0, 0, a] + t • ![a ^ m, 1, 0]),
    OMA.aux_deg m (by omega), OMA.aux_irred m, ?_, ?_, ?_, ?_, ?_⟩
  · intro p _
    refine ⟨0, ?_⟩
    have h10 : pderiv (0 : Fin 3) (X 1 : MvPolynomial (Fin 3) ℂ) = 0 :=
      pderiv_X_of_ne (by decide)
    have h20 : pderiv (0 : Fin 3) (X 2 : MvPolynomial (Fin 3) ℂ) = 0 :=
      pderiv_X_of_ne (by decide)
    simp [pderiv_X_self, h10, h20, Derivation.leibniz, Derivation.leibniz_pow]
  · refine ⟨0, ![0, 0, 1], ?_, rfl⟩
    intro h
    have h2 := congrFun h 2
    simp at h2
  · rintro _ ⟨t, rfl⟩
    simp
  · intro a b hab
    have hab' : Set.range (fun t : ℂ => ![0, 0, a] + t • ![a ^ m, 1, 0]) =
        Set.range (fun t : ℂ => ![0, 0, b] + t • ![b ^ m, 1, 0]) := hab
    have hmem : (![0, 0, a] : Fin 3 → ℂ) ∈
        Set.range (fun t : ℂ => ![0, 0, b] + t • ![b ^ m, 1, 0]) := by
      rw [← hab']
      exact ⟨0, by simp⟩
    obtain ⟨t, ht⟩ := hmem
    have h1 := congrFun ht 1
    have h2 := congrFun ht 2
    simp at h1 h2
    exact h2.symm
  · intro a
    refine ⟨⟨![0, 0, a], ![a ^ m, 1, 0], ?_, rfl⟩, ?_, ?_, ?_⟩
    · intro h
      have h1 := congrFun h 1
      simp at h1
    · intro h
      have hmem : (![0, 0, a] + (1 : ℂ) • ![a ^ m, 1, 0] : Fin 3 → ℂ) ∈
          Set.range (fun t : ℂ => (0 : Fin 3 → ℂ) + t • ![0, 0, 1]) := by
        rw [← h]
        exact ⟨1, rfl⟩
      obtain ⟨t, ht⟩ := hmem
      have h1 := congrFun ht 1
      simp at h1
    · rintro _ ⟨t, rfl⟩
      simp
    · refine ⟨![0, 0, a], ⟨0, by simp⟩, ⟨a, ?_⟩⟩
      ext i
      fin_cases i <;> simp
