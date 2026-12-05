import OMAStatements.S_arxiv_2011_14851
import Mathlib

open MeasureTheory OMA.S_arxiv_2011_14851 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2011_14851.main := by
  intro n a x₀ t
  have hnull : ∀ i j : Fin (n+1), i ≠ j → volume {x : Fin (n+1) → ℝ | x i = x j} = 0 := by
    intro i j hij
    have h0 := MeasureTheory.Measure.addHaar_submodule (volume : Measure (Fin (n+1) → ℝ))
      (LinearMap.ker ((LinearMap.proj i : (Fin (n+1) → ℝ) →ₗ[ℝ] ℝ) - LinearMap.proj j)) (by
        intro htop
        have hmem : (Pi.single i (1:ℝ) : Fin (n+1) → ℝ) ∈
            LinearMap.ker ((LinearMap.proj i : (Fin (n+1) → ℝ) →ₗ[ℝ] ℝ) - LinearMap.proj j) := by
          rw [htop]; trivial
        simp [LinearMap.mem_ker, Pi.single_apply, hij.symm] at hmem)
    convert h0 using 2
    ext x
    simp [LinearMap.mem_ker, sub_eq_zero]
  have hinj : ∀ᵐ times : Fin (n+1) → ℝ ∂volume, Function.Injective times := by
    have h1 : ∀ᵐ times : Fin (n+1) → ℝ ∂volume,
        ∀ i j : Fin (n+1), i ≠ j → times i ≠ times j := by
      rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
      by_cases hij : i = j
      · simp [hij]
      · simp only [ne_eq, hij, not_false_eq_true, forall_const]
        rw [ae_iff]; simpa using hnull i j hij
    filter_upwards [h1] with times h i j hij
    by_contra hne
    exact h i j hne hij
  apply ae_restrict_of_ae
  filter_upwards [hinj] with times htimes
  have hmono : ∀ σ, orderedTerm a x₀ t times σ ≠ 0 → Monotone (times ∘ σ) := by
    intro σ h
    unfold orderedTerm at h
    split_ifs at h with hc
    · exact hc.1
    · exact absurd rfl h
  have huniq : ∀ σ τ, orderedTerm a x₀ t times σ ≠ 0 → orderedTerm a x₀ t times τ ≠ 0 →
      σ = τ := by
    intro σ τ hσ hτ
    have h1 : StrictMono (times ∘ σ) :=
      (hmono σ hσ).strictMono_of_injective (htimes.comp σ.injective)
    have h2 : StrictMono (times ∘ τ) :=
      (hmono τ hτ).strictMono_of_injective (htimes.comp τ.injective)
    have h3 : times ∘ σ = times ∘ τ := by
      apply (StrictMono.range_inj h1 h2).mp
      rw [Set.range_comp, Set.range_comp, σ.range_eq_univ, τ.range_eq_univ]
    exact Equiv.ext (fun i => htimes (congrFun h3 i))
  by_cases h : ∃ σ, orderedTerm a x₀ t times σ ≠ 0
  · obtain ⟨σ, hσ⟩ := h
    have e1 : ∑ τ, orderedTerm a x₀ t times τ = orderedTerm a x₀ t times σ :=
      Finset.sum_eq_single σ (fun τ _ hne => by
        by_contra h'; exact hne (huniq τ σ h' hσ)) (by simp)
    have e2 : ∑ τ, (orderedTerm a x₀ t times τ) ^ 2 = (orderedTerm a x₀ t times σ) ^ 2 :=
      Finset.sum_eq_single σ (fun τ _ hne => by
        by_contra h'
        exact hne (huniq τ σ (fun h0 => h' (by rw [h0]; ring)) hσ)) (by simp)
    rw [e1, e2]
  · push_neg at h
    simp [h]
