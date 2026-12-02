import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H2_R1_H2_R2

theorem OMA.aux_main : ∀ (N : ℕ) (A : Finset ℕ), 6 ≤ N → A ⊆ Finset.range N →
    (∀ r < 3, r + (N / 3 - 1) * 3 < N) ∧
    A.card ≤ (∑ r ∈ Finset.range 3,
      ((Finset.range (N / 3)).filter (fun i => r + i * 3 ∈ A)).card) + 2 := by
  intro N A hN hA
  refine ⟨fun r hr => by omega, ?_⟩
  have hsub : A ⊆ ((Finset.range 3).biUnion (fun r =>
      ((Finset.range (N / 3)).filter (fun i => r + i * 3 ∈ A)).image (fun i => r + i * 3))) ∪
      Finset.Ico (3 * (N / 3)) N := by
    intro x hx
    have hxN : x < N := Finset.mem_range.mp (hA hx)
    rw [Finset.mem_union]
    rcases Nat.lt_or_ge x (3 * (N / 3)) with hlt | hge
    · left
      rw [Finset.mem_biUnion]
      refine ⟨x % 3, Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num)), ?_⟩
      rw [Finset.mem_image]
      have e : x % 3 + x / 3 * 3 = x := by omega
      refine ⟨x / 3, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, e⟩
      rw [e]; exact hx
    · right
      exact Finset.mem_Ico.mpr ⟨hge, hxN⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le ((Finset.range 3).biUnion (fun r =>
      ((Finset.range (N / 3)).filter (fun i => r + i * 3 ∈ A)).image (fun i => r + i * 3)))
      (Finset.Ico (3 * (N / 3)) N)
  have h3 := Finset.card_biUnion_le (s := Finset.range 3) (t := fun r =>
      ((Finset.range (N / 3)).filter (fun i => r + i * 3 ∈ A)).image (fun i => r + i * 3))
  have h4 : ∑ r ∈ Finset.range 3, (((Finset.range (N / 3)).filter
      (fun i => r + i * 3 ∈ A)).image (fun i => r + i * 3)).card ≤
      ∑ r ∈ Finset.range 3, ((Finset.range (N / 3)).filter (fun i => r + i * 3 ∈ A)).card :=
    Finset.sum_le_sum (fun r _ => Finset.card_image_le)
  have h5 : (Finset.Ico (3 * (N / 3)) N).card ≤ 2 := by
    rw [Nat.card_Ico]; omega
  omega

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H2_R1_H2_R2.H2 := OMA.aux_main
