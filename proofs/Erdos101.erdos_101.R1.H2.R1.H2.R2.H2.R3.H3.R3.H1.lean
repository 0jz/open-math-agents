import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R3_H3_R3

-- Step Erdos101.erdos_101.R1.H2.R1.H2.R2.H2.R3.H3.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H2.R1.H2.R2.H2.R3.H3.R3
-- Credit: @0jz

open EuclideanGeometry

/-- A line through two distinct points of it is the line they span. -/
lemma oma_line_eq_of_mem {L : AffineSubspace ℝ ℝ²} {a b p q : ℝ²} (hL : line[ℝ, a, b] = L)
    (hp : p ∈ L) (hq : q ∈ L) (hpq : p ≠ q) : L = line[ℝ, p, q] := by
  have hc : Collinear ℝ (L : Set ℝ²) := by
    subst hL
    have h := collinear_pair ℝ a b
    rwa [Collinear, ← direction_affineSpan] at h
  rw [hc.affineSpan_eq_of_ne hp hq hpq, AffineSubspace.affineSpan_coe]

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R3_H3_R3.H1 := by
  intro S _ A hA p hp
  set T := A.filter (fun L => p ∈ L)
  let f : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => (S.filter (fun x => x ∈ L)).erase p
  have hcard : ∀ L ∈ T, (f L).card = 3 := by
    intro L hL
    obtain ⟨hLA, hpL⟩ := Finset.mem_filter.1 hL
    obtain ⟨⟨a, -, b, -, -, -⟩, h4⟩ := hA L hLA
    have : (S.filter (fun x => x ∈ L)).card = 4 := by
      rw [← h4, ← Set.ncard_coe_finset]; congr 1; ext x; simp [and_comm]
    rw [Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨hp, hpL⟩), this]
  have hdisj : (T : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint f := by
    intro L1 h1 L2 h2 hne
    refine Finset.disjoint_left.2 fun x hx1 hx2 => hne ?_
    simp only [f, Finset.mem_erase, Finset.mem_filter] at hx1 hx2
    obtain ⟨⟨a1, -, b1, -, -, e1⟩, -⟩ := hA L1 (Finset.mem_filter.1 h1).1
    obtain ⟨⟨a2, -, b2, -, -, e2⟩, -⟩ := hA L2 (Finset.mem_filter.1 h2).1
    rw [oma_line_eq_of_mem e1 (Finset.mem_filter.1 h1).2 hx1.2.2 (Ne.symm hx1.1),
      oma_line_eq_of_mem e2 (Finset.mem_filter.1 h2).2 hx2.2.2 (Ne.symm hx2.1)]
  have hsub : T.biUnion f ⊆ S.erase p := by
    intro x hx
    obtain ⟨L, -, hx⟩ := Finset.mem_biUnion.1 hx
    simp only [f, Finset.mem_erase, Finset.mem_filter] at hx
    exact Finset.mem_erase.2 ⟨hx.1, hx.2.1⟩
  have h := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj, Finset.sum_const_nat hcard, Finset.card_erase_of_mem hp] at h
  have : 1 ≤ S.card := Finset.card_pos.2 ⟨p, hp⟩
  omega
