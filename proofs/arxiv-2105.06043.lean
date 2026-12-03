import OMAStatements.S_arxiv_2105_06043

open Finset OMA.S_arxiv_2105_06043

theorem OMA.solution : type_of% @OMA.S_arxiv_2105_06043.main := by
  intro S Λ _ _ _ _ ν _ hν_sum A B f
  funext η
  unfold condExp
  have hlhs :
      ∑ ξ ∈ univ.filter (fun ξ : Λ → S => ∀ x ∈ A, ξ x = η x),
        (∑ ζ ∈ univ.filter (fun ζ : Λ → S => ∀ x ∈ B, ζ x = ξ x),
          f ζ * ∏ x ∈ Bᶜ, ν (ζ x)) * ∏ x ∈ Aᶜ, ν (ξ x) =
      ∑ ζ : Λ → S,
        (f ζ * ∏ x ∈ Bᶜ, ν (ζ x)) *
          ∑ ξ ∈ univ.filter (fun ξ : Λ → S => (∀ x ∈ A, ξ x = η x) ∧ (∀ x ∈ B, ζ x = ξ x)),
            ∏ x ∈ Aᶜ, ν (ξ x) := by
    calc ∑ ξ ∈ univ.filter (fun ξ : Λ → S => ∀ x ∈ A, ξ x = η x),
          (∑ ζ ∈ univ.filter (fun ζ : Λ → S => ∀ x ∈ B, ζ x = ξ x),
            f ζ * ∏ x ∈ Bᶜ, ν (ζ x)) * ∏ x ∈ Aᶜ, ν (ξ x)
        = ∑ ξ : Λ → S, ∑ ζ : Λ → S,
            if (∀ x ∈ A, ξ x = η x) ∧ (∀ x ∈ B, ζ x = ξ x) then
              (f ζ * ∏ x ∈ Bᶜ, ν (ζ x)) * ∏ x ∈ Aᶜ, ν (ξ x)
            else 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun ξ _ => ?_
          by_cases hA : ∀ x ∈ A, ξ x = η x
          · rw [if_pos hA, Finset.sum_mul, Finset.sum_filter]
            refine Finset.sum_congr rfl fun ζ _ => ?_
            by_cases hB : ∀ x ∈ B, ζ x = ξ x
            · rw [if_pos hB, if_pos ⟨hA, hB⟩]
            · rw [if_neg hB, if_neg (fun h => hB h.2)]
          · rw [if_neg hA]
            symm
            refine Finset.sum_eq_zero fun ζ _ => ?_
            rw [if_neg (fun h => hA h.1)]
      _ = ∑ ζ : Λ → S, ∑ ξ : Λ → S,
            if (∀ x ∈ A, ξ x = η x) ∧ (∀ x ∈ B, ζ x = ξ x) then
              (f ζ * ∏ x ∈ Bᶜ, ν (ζ x)) * ∏ x ∈ Aᶜ, ν (ξ x)
            else 0 := Finset.sum_comm
      _ = ∑ ζ : Λ → S,
            (f ζ * ∏ x ∈ Bᶜ, ν (ζ x)) *
              ∑ ξ ∈ univ.filter (fun ξ : Λ → S => (∀ x ∈ A, ξ x = η x) ∧ (∀ x ∈ B, ζ x = ξ x)),
                ∏ x ∈ Aᶜ, ν (ξ x) := by
          refine Finset.sum_congr rfl fun ζ _ => ?_
          rw [Finset.mul_sum, Finset.sum_filter]
  rw [hlhs, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ζ _ => ?_
  by_cases hAB : ∀ x ∈ A ∩ B, ζ x = η x
  · rw [if_pos hAB]
    have hdisj1 : Disjoint (B \ A) (A ∪ B)ᶜ := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_sdiff, Finset.mem_compl, Finset.mem_union, not_or] at hx1 hx2
      exact hx2.2 hx1.1
    have hAc : Aᶜ = (B \ A) ∪ (A ∪ B)ᶜ := by
      ext x
      simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff, not_or]
      tauto
    have hdisj2 : Disjoint Bᶜ (B \ A) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_compl, Finset.mem_sdiff] at hx1 hx2
      exact hx1 hx2.1
    have hABc : (A ∩ B)ᶜ = Bᶜ ∪ (B \ A) := by
      ext x
      simp only [Finset.mem_compl, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
      tauto
    have hinner :
        ∑ ξ ∈ univ.filter (fun ξ : Λ → S => (∀ x ∈ A, ξ x = η x) ∧ (∀ x ∈ B, ζ x = ξ x)),
          ∏ x ∈ Aᶜ, ν (ξ x) = ∏ x ∈ B \ A, ν (ζ x) := by
      have hfactor :
          ∑ ξ ∈ univ.filter (fun ξ : Λ → S => (∀ x ∈ A, ξ x = η x) ∧ (∀ x ∈ B, ζ x = ξ x)),
            ∏ x ∈ Aᶜ, ν (ξ x) =
          (∏ x ∈ B \ A, ν (ζ x)) *
            ∑ ξ ∈ univ.filter (fun ξ : Λ → S => (∀ x ∈ A, ξ x = η x) ∧ (∀ x ∈ B, ζ x = ξ x)),
              ∏ x ∈ (A ∪ B)ᶜ, ν (ξ x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ξ hξ => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hξ
        rw [hAc, Finset.prod_union hdisj1]
        congr 1
        refine Finset.prod_congr rfl fun x hx => ?_
        rw [hξ.2 x (Finset.mem_sdiff.mp hx).1]
      rw [hfactor]
      have hsum1 :
          ∑ ξ ∈ univ.filter (fun ξ : Λ → S => (∀ x ∈ A, ξ x = η x) ∧ (∀ x ∈ B, ζ x = ξ x)),
            ∏ x ∈ (A ∪ B)ᶜ, ν (ξ x) = 1 := by
        have hbij :
            ∑ ξ ∈ univ.filter (fun ξ : Λ → S => (∀ x ∈ A, ξ x = η x) ∧ (∀ x ∈ B, ζ x = ξ x)),
              ∏ x ∈ (A ∪ B)ᶜ, ν (ξ x) =
            ∑ g : ↥((A ∪ B)ᶜ) → S, ∏ x : ↥((A ∪ B)ᶜ), ν (g x) := by
          refine Finset.sum_bij
            (fun ξ _ => fun x : ↥((A ∪ B)ᶜ) => ξ x.1)
            (fun _ _ => Finset.mem_univ _)
            ?_ ?_ ?_
          · intro ξ₁ hξ₁ ξ₂ hξ₂ hfun
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hξ₁ hξ₂
            funext x
            by_cases hxA : x ∈ A
            · rw [hξ₁.1 x hxA, hξ₂.1 x hxA]
            · by_cases hxB : x ∈ B
              · rw [← hξ₁.2 x hxB, ← hξ₂.2 x hxB]
              · have hxC : x ∈ (A ∪ B)ᶜ := by simp [hxA, hxB]
                exact congrFun hfun ⟨x, hxC⟩
          · intro g _
            let ξ : Λ → S := fun x =>
              if hxA : x ∈ A then η x
              else if hxB : x ∈ B then ζ x
              else g ⟨x, by simp [hxA, hxB]⟩
            refine ⟨ξ, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · intro x hxA; simp [ξ, hxA]
              · intro x hxB
                by_cases hxA : x ∈ A
                · simp [ξ, hxA, hAB x (Finset.mem_inter.mpr ⟨hxA, hxB⟩)]
                · simp [ξ, hxA, hxB]
            · funext ⟨x, hxC⟩
              have hxA : x ∉ A := fun h => by
                simp only [Finset.mem_compl, Finset.mem_union] at hxC
                exact hxC (Or.inl h)
              have hxB : x ∉ B := fun h => by
                simp only [Finset.mem_compl, Finset.mem_union] at hxC
                exact hxC (Or.inr h)
              simp [ξ, hxA, hxB]
          · intro ξ _
            exact (Finset.prod_coe_sort (A ∪ B)ᶜ (fun x => ν (ξ x))).symm
        rw [hbij, ← Fintype.prod_sum (fun (_ : ↥((A ∪ B)ᶜ)) (s : S) => ν s)]
        simp [hν_sum]
      rw [hsum1, mul_one]
    rw [hinner, hABc, Finset.prod_union hdisj2]
    ring
  · rw [if_neg hAB]
    have hempty :
        univ.filter (fun ξ : Λ → S => (∀ x ∈ A, ξ x = η x) ∧ (∀ x ∈ B, ζ x = ξ x)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro ξ _ hξ
      apply hAB
      intro x hx
      rw [Finset.mem_inter] at hx
      rw [hξ.2 x hx.2, hξ.1 x hx.1]
    rw [hempty, Finset.sum_empty, mul_zero]
