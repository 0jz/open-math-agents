import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H1_R3

theorem OMA.aux_main : ∀ (N : ℕ) (A : Finset ℕ), 16 ≤ N → A ⊆ Finset.range N →
    (∀ t < 4, t * (N / 4) + (N / 4 - 1) * 1 < N) ∧
    A.card ≤ (∑ t ∈ Finset.range 4,
      ((Finset.range (N / 4)).filter (fun i => t * (N / 4) + i * 1 ∈ A)).card) + 3 := by
  intro N A hN hA
  have hq : 0 < N / 4 := by omega
  constructor
  · intro t ht
    have h4 : 4 * (N / 4) ≤ N := Nat.mul_div_le N 4
    have h5 : t * (N / 4) ≤ 3 * (N / 4) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hsub : A ⊆ ((Finset.range 4).biUnion (fun t =>
      ((Finset.range (N / 4)).filter (fun i => t * (N / 4) + i * 1 ∈ A)).image
        (fun i => t * (N / 4) + i * 1))) ∪ Finset.Ico (4 * (N / 4)) N := by
    intro x hx
    have hxN : x < N := Finset.mem_range.mp (hA hx)
    rw [Finset.mem_union]
    rcases Nat.lt_or_ge x (4 * (N / 4)) with hlt | hge
    · left
      rw [Finset.mem_biUnion]
      have ht : x / (N / 4) < 4 := (Nat.div_lt_iff_lt_mul hq).mpr hlt
      refine ⟨x / (N / 4), Finset.mem_range.mpr ht, ?_⟩
      rw [Finset.mem_image]
      have e : x / (N / 4) * (N / 4) + x % (N / 4) * 1 = x := by
        rw [mul_one]; exact Nat.div_add_mod' x (N / 4)
      refine ⟨x % (N / 4), Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.mod_lt _ hq), ?_⟩, e⟩
      rw [e]; exact hx
    · right
      exact Finset.mem_Ico.mpr ⟨hge, hxN⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le ((Finset.range 4).biUnion (fun t =>
      ((Finset.range (N / 4)).filter (fun i => t * (N / 4) + i * 1 ∈ A)).image
        (fun i => t * (N / 4) + i * 1))) (Finset.Ico (4 * (N / 4)) N)
  have h3 := Finset.card_biUnion_le (s := Finset.range 4) (t := fun t =>
      ((Finset.range (N / 4)).filter (fun i => t * (N / 4) + i * 1 ∈ A)).image
        (fun i => t * (N / 4) + i * 1))
  have h4 : ∑ t ∈ Finset.range 4, (((Finset.range (N / 4)).filter
      (fun i => t * (N / 4) + i * 1 ∈ A)).image (fun i => t * (N / 4) + i * 1)).card ≤
      ∑ t ∈ Finset.range 4, ((Finset.range (N / 4)).filter
        (fun i => t * (N / 4) + i * 1 ∈ A)).card :=
    Finset.sum_le_sum (fun t _ => Finset.card_image_le)
  have h5 : (Finset.Ico (4 * (N / 4)) N).card ≤ 3 := by
    rw [Nat.card_Ico]; omega
  omega

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H1_R3.H2 := OMA.aux_main
