import OMAStatements.S_arxiv_2302_04976
import Mathlib

open Classical in
theorem OMA.solution : type_of% @OMA.S_arxiv_2302_04976.main := by
  intro n R P hR hP hanti htot hRP
  obtain ⟨hRirr, hRtr⟩ := hR
  obtain ⟨hPirr, hPtr⟩ := hP
  have hA : ∃ a : Fin n → ℕ, (∀ i j, P i j → a i ≤ a j) ∧
      (∀ i j, a i ≤ a j → i ≠ j → P i j) := by
    have hsub : ∀ i j, P i j → (Finset.univ.filter (fun k => k = i ∨ P k i)) ⊆
        (Finset.univ.filter (fun k => k = j ∨ P k j)) := by
      intro i j hij k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      rcases hk with rfl | hk
      · exact Or.inr hij
      · by_cases hkj : k = j
        · exact Or.inl hkj
        · exact Or.inr (hPtr hkj hk hij)
    refine ⟨fun i => (Finset.univ.filter (fun k => k = i ∨ P k i)).card, ?_, ?_⟩
    · intro i j hij
      exact Finset.card_le_card (hsub i j hij)
    · intro i j hle hne
      by_contra hnP
      have hji : P j i := (htot hne).resolve_left hnP
      have hlt : (Finset.univ.filter (fun k => k = j ∨ P k j)).card <
          (Finset.univ.filter (fun k => k = i ∨ P k i)).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset (hsub j i hji)]
        refine ⟨i, by simp, ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or]
        exact ⟨hne, hnP⟩
      exact absurd hle (not_le.mpr hlt)
  have hB : ∃ b : Fin n → ℕ, ∀ i j, R i j → b i < b j := by
    refine ⟨fun i => (Finset.univ.filter (fun k => R k i)).card, ?_⟩
    intro i j hij
    apply Finset.card_lt_card
    have hsub : (Finset.univ.filter (fun k => R k i)) ⊆ (Finset.univ.filter (fun k => R k j)) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      have hkj : k ≠ j := by rintro rfl; exact hanti hij hk
      exact hRtr hkj hk hij
    rw [Finset.ssubset_iff_of_subset hsub]
    refine ⟨i, by simpa using hij, ?_⟩
    simpa using hRirr i
  obtain ⟨a, ha1, ha2⟩ := hA
  obtain ⟨b, hb⟩ := hB
  have hmono : Monotone ((fun i => toLex (a i, b i) : Fin n → ℕ ×ₗ ℕ) ∘
      Tuple.sort (fun i => toLex (a i, b i) : Fin n → ℕ ×ₗ ℕ)) := Tuple.monotone_sort _
  refine ⟨(Tuple.sort (fun i => toLex (a i, b i) : Fin n → ℕ ×ₗ ℕ))⁻¹, ?_, ?_⟩
  · intro i j hij
    by_contra hnot
    have h0 := hmono (not_lt.mp hnot)
    simp only [Function.comp, Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h0
    rw [Prod.Lex.toLex_le_toLex] at h0
    have h1 := ha1 i j (hRP hij)
    have h2 := hb i j hij
    simp only at h0
    omega
  · intro i j hij
    have h0 := hmono hij.le
    simp only [Function.comp, Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h0
    rw [Prod.Lex.toLex_le_toLex] at h0
    have hne : i ≠ j := by rintro rfl; exact lt_irrefl _ hij
    apply ha2 i j _ hne
    simp only at h0
    omega
