import OMAReductions.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R2

-- Reduction Erdos723.erdos_723.variants.eq_12.R1.H1.R1.H1.R1.H1.R2.H2.R1 of step Erdos723.erdos_723.variants.eq_12.R1.H1.R1.H1.R1.H1.R2.H2
-- Credit: @TeranUpchurch (with Claude Code, claude-opus-5-5)

/-!
# Free light triangles give the missing line

Call a point light when it lies on exactly eleven of the old lines. If three light points are
pairwise unjoined and no point is unjoined to all three of them, then the two common unjoined
points of any two of them other than the third, together with those two, form a new line:

* a light point `u` has exactly 24 unjoined points, and every old line missing `u` contains
  exactly two of them;
* two unjoined light points have exactly 12 common unjoined points;
* hence the unjoined points of each corner split into the other two corners and two disjoint
  blocks of eleven, one for each other corner;
* an old line missing all three corners therefore meets the three pairwise blocks in
  `a, b, c` points with `a + b = a + c = b + c = 2`, so `a = 1`; the other lines are immediate.

This is elementary counting. It needs neither the residual Gram representation nor the
classification of graphs with least eigenvalue at least minus two. In a completed plane a free
light triangle is three missing lines meeting pairwise in points of deficit two. The two
hypotheses below are the remaining cases, at 138 and at 137 old lines, in which every pairwise
unjoined light triple has a common unjoined point.
-/

namespace OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R2_H2_R1

open Finset

/-- The residual case at 138 lines: no free light triangle. -/
def H1 : Prop :=
  ∀ S : Finset (Finset (Fin 157)), S.card = 138 →
    ((∀ b ∈ S, b.card = 13) ∧ ∀ b ∈ S, ∀ c ∈ S, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c) →
    (∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12) →
    (∀ x y p : Fin 157, (S.filter (x ∈ ·)).card = 11 → (S.filter (y ∈ ·)).card = 11 →
      (S.filter (p ∈ ·)).card = 11 → (∀ b ∈ S, x ∈ b → y ∉ b) → (∀ b ∈ S, x ∈ b → p ∉ b) →
      (∀ b ∈ S, y ∈ b → p ∉ b) →
      ∃ z : Fin 157, (∀ b ∈ S, x ∈ b → z ∉ b) ∧ (∀ b ∈ S, y ∈ b → z ∉ b) ∧
        ∀ b ∈ S, p ∈ b → z ∉ b) →
    ∃ T : Finset (Finset (Fin 157)), S ⊆ T ∧ T.card = S.card + 1 ∧
      ((∀ b ∈ T, b.card = 13) ∧ ∀ b ∈ T, ∀ c ∈ T, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c)

/-- The residual case at 137 lines: no free light triangle. -/
def H2 : Prop :=
  ∀ S : Finset (Finset (Fin 157)), S.card = 137 →
    ((∀ b ∈ S, b.card = 13) ∧ ∀ b ∈ S, ∀ c ∈ S, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c) →
    (∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12) →
    (∀ x y p : Fin 157, (S.filter (x ∈ ·)).card = 11 → (S.filter (y ∈ ·)).card = 11 →
      (S.filter (p ∈ ·)).card = 11 → (∀ b ∈ S, x ∈ b → y ∉ b) → (∀ b ∈ S, x ∈ b → p ∉ b) →
      (∀ b ∈ S, y ∈ b → p ∉ b) →
      ∃ z : Fin 157, (∀ b ∈ S, x ∈ b → z ∉ b) ∧ (∀ b ∈ S, y ∈ b → z ∉ b) ∧
        ∀ b ∈ S, p ∈ b → z ∉ b) →
    ∃ T : Finset (Finset (Fin 157)), S ⊆ T ∧ T.card = S.card + 1 ∧
      ((∀ b ∈ T, b.card = 13) ∧ ∀ b ∈ T, ∀ c ∈ T, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c)

variable {S : Finset (Finset (Fin 157))}
theorem meet_card (hax : (∀ b ∈ S, b.card = 13) ∧ ∀ b ∈ S, ∀ c ∈ S, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c)
    {b c : Finset (Fin 157)} (hb : b ∈ S) (hc : c ∈ S) (hbc : b ≠ c) : (b ∩ c).card = 1 := by
  obtain ⟨x, hx, hu⟩ := hax.2 b hb c hc hbc
  rw [Finset.card_eq_one]
  refine ⟨x, ?_⟩
  ext y
  simp only [mem_inter, mem_singleton]
  exact ⟨fun h => hu y h, fun h => h ▸ hx⟩

theorem eq_of_mem_two (hax : (∀ b ∈ S, b.card = 13) ∧ ∀ b ∈ S, ∀ c ∈ S, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c)
    {c d : Finset (Fin 157)} (hc : c ∈ S) (hd : d ∈ S) (hcd : c ≠ d)
    {u z : Fin 157} (huc : u ∈ c) (hud : u ∈ d) (hzc : z ∈ c) (hzd : z ∈ d) : z = u := by
  obtain ⟨x, _, hu⟩ := hax.2 c hc d hd hcd
  rw [hu z ⟨hzc, hzd⟩, hu u ⟨huc, hud⟩]

theorem unique_of_card {b c : Finset (Fin 157)} (h : (b ∩ c).card = 1) : ∃! x, x ∈ b ∧ x ∈ c := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h
  have hmem : ∀ y, y ∈ b ∧ y ∈ c ↔ y = a := by
    intro y
    rw [← mem_inter, ha, mem_singleton]
  exact ⟨a, (hmem a).2 rfl, fun y hy => (hmem y).1 hy⟩

/-- A line missing a point on eleven lines meets its unjoined points twice. -/
theorem line_meets_nbr (hax : (∀ b ∈ S, b.card = 13) ∧ ∀ b ∈ S, ∀ c ∈ S, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c)
    {u : Fin 157} (hu : (S.filter (u ∈ ·)).card = 11)
    {b : Finset (Fin 157)} (hb : b ∈ S) (hub : u ∉ b) :
    (b.filter fun z => ∀ c ∈ S, u ∈ c → z ∉ c).card = 2 := by
  have hcov : ((S.filter (u ∈ ·)).biUnion fun c => b ∩ c).card = 11 := by
    rw [card_biUnion]
    · have hone : ∀ c ∈ S.filter (u ∈ ·), (b ∩ c).card = 1 := by
        intro c hc
        rw [mem_filter] at hc
        exact meet_card hax hb hc.1 (fun h => hub (h ▸ hc.2))
      rw [sum_congr rfl hone, sum_const, hu]
      rfl
    · intro c hc d hd hcd
      simp only [Function.onFun]
      rw [disjoint_left]
      intro z hz hz'
      rw [mem_coe, mem_filter] at hc hd
      rw [mem_inter] at hz hz'
      have := eq_of_mem_two hax hc.1 hd.1 hcd hc.2 hd.2 hz.2 hz'.2
      exact hub (this ▸ hz.1)
  have hsub : ((S.filter (u ∈ ·)).biUnion fun c => b ∩ c) ⊆ b := by
    intro z hz
    rw [mem_biUnion] at hz
    obtain ⟨c, _, hz⟩ := hz
    exact (mem_inter.1 hz).1
  have heq : (b.filter fun z => ∀ c ∈ S, u ∈ c → z ∉ c) =
      b \ ((S.filter (u ∈ ·)).biUnion fun c => b ∩ c) := by
    ext z
    simp only [mem_filter, mem_sdiff, mem_biUnion, mem_inter]
    constructor
    · rintro ⟨hzb, h⟩
      refine ⟨hzb, ?_⟩
      rintro ⟨c, ⟨hc, huc⟩, -, hzc⟩
      exact h c hc huc hzc
    · rintro ⟨hzb, h⟩
      exact ⟨hzb, fun c hc huc hzc => h ⟨c, ⟨hc, huc⟩, hzb, hzc⟩⟩
  rw [heq, card_sdiff_of_subset hsub, hax.1 b hb, hcov]

/-- A point on eleven lines has 24 unjoined points. -/
theorem nbr_card (hax : (∀ b ∈ S, b.card = 13) ∧ ∀ b ∈ S, ∀ c ∈ S, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c)
    {u : Fin 157} (hu : (S.filter (u ∈ ·)).card = 11) :
    (univ.filter fun z => ∀ c ∈ S, u ∈ c → z ∉ c).card = 24 := by
  have hpen : ((S.filter (u ∈ ·)).biUnion fun c => c.erase u).card = 132 := by
    rw [card_biUnion]
    · have h12 : ∀ c ∈ S.filter (u ∈ ·), (c.erase u).card = 12 := by
        intro c hc
        rw [mem_filter] at hc
        rw [card_erase_of_mem hc.2, hax.1 c hc.1]
      rw [sum_congr rfl h12, sum_const, hu]
      rfl
    · intro c hc d hd hcd
      simp only [Function.onFun]
      rw [disjoint_left]
      intro z hz hz'
      rw [mem_coe, mem_filter] at hc hd
      rw [mem_erase] at hz hz'
      exact hz.1 (eq_of_mem_two hax hc.1 hd.1 hcd hc.2 hd.2 hz.2 hz'.2)
  have hu_not : u ∉ ((S.filter (u ∈ ·)).biUnion fun c => c.erase u) := by
    simp [mem_biUnion]
  have hcov : (insert u ((S.filter (u ∈ ·)).biUnion fun c => c.erase u)).card = 133 := by
    rw [card_insert_of_notMem hu_not, hpen]
  have hne : (S.filter (u ∈ ·)).Nonempty := by
    rw [← card_pos, hu]
    norm_num
  have heq : (univ.filter fun z => ∀ c ∈ S, u ∈ c → z ∉ c) =
      univ \ insert u ((S.filter (u ∈ ·)).biUnion fun c => c.erase u) := by
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_sdiff, mem_insert, mem_biUnion, mem_erase]
    constructor
    · intro h
      rintro (rfl | ⟨c, ⟨hc, huc⟩, -, hzc⟩)
      · obtain ⟨c, hc⟩ := hne
        rw [mem_filter] at hc
        exact h c hc.1 hc.2 hc.2
      · exact h c hc huc hzc
    · intro h c hc huc hzc
      apply h
      by_cases hzu : z = u
      · exact Or.inl hzu
      · exact Or.inr ⟨c, ⟨hc, huc⟩, hzu, hzc⟩
  rw [heq, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hcov]

/-- Two unjoined points on eleven lines each have 12 common unjoined points. -/
theorem common_nbr_card (hax : (∀ b ∈ S, b.card = 13) ∧ ∀ b ∈ S, ∀ c ∈ S, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c)
    {u w : Fin 157} (hu : (S.filter (u ∈ ·)).card = 11) (hw : (S.filter (w ∈ ·)).card = 11)
    (huw : ∀ c ∈ S, u ∈ c → w ∉ c) :
    (univ.filter fun z => (∀ c ∈ S, u ∈ c → z ∉ c) ∧ ∀ c ∈ S, w ∈ c → z ∉ c).card = 12 := by
  -- the points of N(u), other than w, joined to w
  have hJ : ((S.filter (w ∈ ·)).biUnion fun c =>
      (c.filter fun z => ∀ d ∈ S, u ∈ d → z ∉ d).erase w).card = 11 := by
    rw [card_biUnion]
    · have h1 : ∀ c ∈ S.filter (w ∈ ·), ((c.filter fun z => ∀ d ∈ S, u ∈ d → z ∉ d).erase w).card = 1 := by
        intro c hc
        rw [mem_filter] at hc
        have huc : u ∉ c := fun h => huw c hc.1 h hc.2
        have hwmem : w ∈ c.filter fun z => ∀ d ∈ S, u ∈ d → z ∉ d := by
          rw [mem_filter]
          exact ⟨hc.2, huw⟩
        rw [card_erase_of_mem hwmem, line_meets_nbr hax hu hc.1 huc]
      rw [sum_congr rfl h1, sum_const, hw]
      rfl
    · intro c hc d hd hcd
      simp only [Function.onFun]
      rw [disjoint_left]
      intro z hz hz'
      rw [mem_coe, mem_filter] at hc hd
      rw [mem_erase, mem_filter] at hz hz'
      exact hz.1 (eq_of_mem_two hax hc.1 hd.1 hcd hc.2 hd.2 hz.2.1 hz'.2.1)
  have hwlines : (S.filter (w ∈ ·)).Nonempty := by
    rw [← card_pos, hw]
    norm_num
  set Nu := univ.filter fun z => ∀ c ∈ S, u ∈ c → z ∉ c with hNu
  set J := (S.filter (w ∈ ·)).biUnion fun c =>
      (c.filter fun z => ∀ d ∈ S, u ∈ d → z ∉ d).erase w with hJdef
  set X := univ.filter fun z => (∀ c ∈ S, u ∈ c → z ∉ c) ∧ ∀ c ∈ S, w ∈ c → z ∉ c with hX
  have hwJ : w ∉ J := by
    rw [hJdef]
    simp [mem_biUnion]
  have hwX : w ∉ X := by
    rw [hX, mem_filter]
    rintro ⟨-, -, h⟩
    obtain ⟨c, hc⟩ := hwlines
    rw [mem_filter] at hc
    exact h c hc.1 hc.2 hc.2
  have hJX : Disjoint J X := by
    rw [disjoint_left]
    intro z hz hzX
    rw [hJdef, mem_biUnion] at hz
    obtain ⟨c, hc, hz⟩ := hz
    rw [mem_erase, mem_filter] at hz
    rw [mem_filter] at hc
    rw [hX, mem_filter] at hzX
    exact hzX.2.2 c hc.1 hc.2 hz.2.1
  have hsplit : Nu = insert w (J ∪ X) := by
    ext z
    simp only [hNu, hJdef, hX, mem_filter, mem_univ, true_and, mem_insert, mem_union, mem_biUnion,
      mem_erase]
    constructor
    · intro hz
      by_cases hzw : z = w
      · exact Or.inl hzw
      · right
        by_cases hj : ∃ c ∈ S, w ∈ c ∧ z ∈ c
        · obtain ⟨c, hc, hwc, hzc⟩ := hj
          exact Or.inl ⟨c, ⟨hc, hwc⟩, hzw, hzc, hz⟩
        · exact Or.inr ⟨hz, fun c hc hwc hzc => hj ⟨c, hc, hwc, hzc⟩⟩
    · rintro (rfl | ⟨c, -, -, -, hz⟩ | ⟨hz, -⟩)
      · exact huw
      · exact hz
      · exact hz
  have hcard := nbr_card hax hu
  rw [← hNu, hsplit, card_insert_of_notMem (by rw [mem_union]; tauto),
    card_union_of_disjoint hJX, hJ] at hcard
  omega

/-- Around a light point of a free triangle, every unjoined point is unjoined to one of the
other two corners. -/
theorem split_nbr (hax : (∀ b ∈ S, b.card = 13) ∧ ∀ b ∈ S, ∀ c ∈ S, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c)
    {a v w : Fin 157} (ha : (S.filter (a ∈ ·)).card = 11) (hv : (S.filter (v ∈ ·)).card = 11)
    (hw : (S.filter (w ∈ ·)).card = 11)
    (hav : ∀ c ∈ S, a ∈ c → v ∉ c) (haw : ∀ c ∈ S, a ∈ c → w ∉ c) (hvw : ∀ c ∈ S, v ∈ c → w ∉ c)
    (hfree : ∀ z, (∀ c ∈ S, a ∈ c → z ∉ c) → (∀ c ∈ S, v ∈ c → z ∉ c) →
      (∀ c ∈ S, w ∈ c → z ∉ c) → False)
    (z : Fin 157) (hz : ∀ c ∈ S, a ∈ c → z ∉ c) (hzv : z ≠ v) (hzw : z ≠ w) :
    (∀ c ∈ S, v ∈ c → z ∉ c) ∨ (∀ c ∈ S, w ∈ c → z ∉ c) := by
  have lines_ne : ∀ {q : Fin 157}, (S.filter (q ∈ ·)).card = 11 → ∃ c ∈ S, q ∈ c := by
    intro q hq
    have : (S.filter (q ∈ ·)).Nonempty := by
      rw [← card_pos, hq]
      norm_num
    obtain ⟨c, hc⟩ := this
    rw [mem_filter] at hc
    exact ⟨c, hc.1, hc.2⟩
  set Na := univ.filter fun y => ∀ c ∈ S, a ∈ c → y ∉ c with hNa
  set X1 := (univ.filter fun y => (∀ c ∈ S, a ∈ c → y ∉ c) ∧ ∀ c ∈ S, v ∈ c → y ∉ c).erase w
    with hX1
  set X2 := (univ.filter fun y => (∀ c ∈ S, a ∈ c → y ∉ c) ∧ ∀ c ∈ S, w ∈ c → y ∉ c).erase v
    with hX2
  have hwv : w ≠ v := by
    intro h
    obtain ⟨c, hc, hvc⟩ := lines_ne hv
    exact hvw c hc hvc (h ▸ hvc)
  have hc1 : X1.card = 11 := by
    rw [hX1, card_erase_of_mem, common_nbr_card hax ha hv hav]
    rw [mem_filter]
    exact ⟨mem_univ _, haw, hvw⟩
  have hc2 : X2.card = 11 := by
    rw [hX2, card_erase_of_mem, common_nbr_card hax ha hw haw]
    rw [mem_filter]
    exact ⟨mem_univ _, hav, fun c hc hwc hvc => hvw c hc hvc hwc⟩
  have hdis : Disjoint X1 X2 := by
    rw [disjoint_left]
    intro y hy hy'
    rw [hX1, mem_erase, mem_filter] at hy
    rw [hX2, mem_erase, mem_filter] at hy'
    exact hfree y hy.2.2.1 hy.2.2.2 hy'.2.2.2
  have hvX : v ∉ X1 ∪ X2 := by
    rw [mem_union, hX1, hX2, mem_erase, mem_erase, mem_filter, mem_filter]
    rintro (⟨-, -, -, h⟩ | ⟨h, -⟩)
    · obtain ⟨c, hc, hvc⟩ := lines_ne hv
      exact h c hc hvc hvc
    · exact h rfl
  have hwX : w ∉ insert v (X1 ∪ X2) := by
    rw [mem_insert, mem_union, hX1, hX2, mem_erase, mem_erase, mem_filter, mem_filter]
    rintro (h | ⟨h, -⟩ | ⟨-, -, -, h⟩)
    · exact hwv h
    · exact h rfl
    · obtain ⟨c, hc, hwc⟩ := lines_ne hw
      exact h c hc hwc hwc
  have hU : (insert w (insert v (X1 ∪ X2))).card = 24 := by
    rw [card_insert_of_notMem hwX, card_insert_of_notMem hvX, card_union_of_disjoint hdis, hc1, hc2]
  have hsub : insert w (insert v (X1 ∪ X2)) ⊆ Na := by
    intro y hy
    rw [hNa, mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rw [mem_insert, mem_insert, mem_union, hX1, hX2, mem_erase, mem_erase, mem_filter,
      mem_filter] at hy
    rcases hy with rfl | rfl | ⟨-, -, h, -⟩ | ⟨-, -, h, -⟩
    · exact haw
    · exact hav
    · exact h
    · exact h
  have heq : insert w (insert v (X1 ∪ X2)) = Na :=
    eq_of_subset_of_card_le hsub (by rw [hU, hNa, nbr_card hax ha])
  have hzNa : z ∈ Na := by
    rw [hNa, mem_filter]
    exact ⟨mem_univ _, hz⟩
  rw [← heq, mem_insert, mem_insert, mem_union, hX1, hX2, mem_erase, mem_erase, mem_filter,
    mem_filter] at hzNa
  rcases hzNa with h | h | ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩
  · exact absurd h hzw
  · exact absurd h hzv
  · exact Or.inl h
  · exact Or.inr h

/-- Three points on eleven lines each, pairwise unjoined, with no point unjoined to all three,
give a new 13-point line meeting every old line exactly once. -/
theorem extend_of_free_triangle
    (hax : (∀ b ∈ S, b.card = 13) ∧ ∀ b ∈ S, ∀ c ∈ S, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c)
    {x y p : Fin 157} (hx : (S.filter (x ∈ ·)).card = 11) (hy : (S.filter (y ∈ ·)).card = 11)
    (hp : (S.filter (p ∈ ·)).card = 11)
    (hxy : ∀ b ∈ S, x ∈ b → y ∉ b) (hxp : ∀ b ∈ S, x ∈ b → p ∉ b) (hyp : ∀ b ∈ S, y ∈ b → p ∉ b)
    (hfree : ∀ z, (∀ b ∈ S, x ∈ b → z ∉ b) → (∀ b ∈ S, y ∈ b → z ∉ b) →
      (∀ b ∈ S, p ∈ b → z ∉ b) → False) :
    ∃ T : Finset (Finset (Fin 157)), S ⊆ T ∧ T.card = S.card + 1 ∧
      ((∀ b ∈ T, b.card = 13) ∧ ∀ b ∈ T, ∀ c ∈ T, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c) := by
  have sym : ∀ {u v : Fin 157}, (∀ b ∈ S, u ∈ b → v ∉ b) → ∀ b ∈ S, v ∈ b → u ∉ b :=
    fun h b hb hv hu => h b hb hu hv
  have on_line : ∀ {q : Fin 157}, (S.filter (q ∈ ·)).card = 11 → ∃ c ∈ S, q ∈ c := by
    intro q hq
    have : (S.filter (q ∈ ·)).Nonempty := by
      rw [← card_pos, hq]
      norm_num
    obtain ⟨c, hc⟩ := this
    rw [mem_filter] at hc
    exact ⟨c, hc.1, hc.2⟩
  -- the three neighbourhood splittings
  have Dx := split_nbr hax hx hy hp hxy hxp hyp hfree
  have Dy := split_nbr hax hy hx hp (sym hxy) hyp hxp
    (fun z h1 h2 h3 => hfree z h2 h1 h3)
  have Dp := split_nbr hax hp hx hy (sym hxp) (sym hyp) hxy
    (fun z h1 h2 h3 => hfree z h2 h3 h1)
  have free' : ∀ z, (∀ b ∈ S, x ∈ b → z ∉ b) → (∀ b ∈ S, y ∈ b → z ∉ b) →
      (∀ b ∈ S, p ∈ b → z ∉ b) → False := hfree
  -- the new line
  set C := (univ.filter fun z => (∀ b ∈ S, x ∈ b → z ∉ b) ∧ ∀ b ∈ S, y ∈ b → z ∉ b).erase p
    with hC
  have hCcard : C.card = 11 := by
    rw [hC, card_erase_of_mem, common_nbr_card hax hx hy hxy]
    rw [mem_filter]
    exact ⟨mem_univ _, hxp, hyp⟩
  have hxC : x ∉ C := by
    rw [hC, mem_erase, mem_filter]
    rintro ⟨-, -, h, -⟩
    obtain ⟨c, hc, hxc⟩ := on_line hx
    exact h c hc hxc hxc
  have hyC : y ∉ C := by
    rw [hC, mem_erase, mem_filter]
    rintro ⟨-, -, -, h⟩
    obtain ⟨c, hc, hyc⟩ := on_line hy
    exact h c hc hyc hyc
  have hxy' : x ≠ y := by
    intro h
    obtain ⟨c, hc, hxc⟩ := on_line hx
    exact hxy c hc hxc (h ▸ hxc)
  set L := insert x (insert y C) with hL
  have hLcard : L.card = 13 := by
    rw [hL, card_insert_of_notMem, card_insert_of_notMem hyC, hCcard]
    rw [mem_insert]
    rintro (h | h)
    · exact hxy' h
    · exact hxC h
  have memC : ∀ z, z ∈ C ↔ (∀ b ∈ S, x ∈ b → z ∉ b) ∧ (∀ b ∈ S, y ∈ b → z ∉ b) ∧ z ≠ p := by
    intro z
    rw [hC, mem_erase, mem_filter]
    constructor
    · rintro ⟨h1, -, h2, h3⟩
      exact ⟨h2, h3, h1⟩
    · rintro ⟨h2, h3, h1⟩
      exact ⟨h1, mem_univ _, h2, h3⟩
  -- every old line meets the new line exactly once
  have hmeet : ∀ b ∈ S, (b ∩ L).card = 1 := by
    intro b hb
    rw [Finset.card_eq_one]
    by_cases hxb : x ∈ b
    · refine ⟨x, ?_⟩
      ext z
      rw [mem_inter, hL, mem_insert, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hzb, h | h | h⟩
        · exact h
        · exact absurd (h ▸ hzb) (hxy b hb hxb)
        · exact absurd hzb (((memC z).1 h).1 b hb hxb)
      · rintro rfl
        exact ⟨hxb, Or.inl rfl⟩
    by_cases hyb : y ∈ b
    · refine ⟨y, ?_⟩
      ext z
      rw [mem_inter, hL, mem_insert, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hzb, h | h | h⟩
        · exact absurd (h ▸ hzb) hxb
        · exact h
        · exact absurd hzb (((memC z).1 h).2.1 b hb hyb)
      · rintro rfl
        exact ⟨hyb, Or.inr (Or.inl rfl)⟩
    have hbL : b ∩ L = b.filter fun z => z ∈ C := by
      ext z
      rw [mem_inter, mem_filter, hL, mem_insert, mem_insert]
      constructor
      · rintro ⟨hzb, h | h | h⟩
        · exact absurd (h ▸ hzb) hxb
        · exact absurd (h ▸ hzb) hyb
        · exact ⟨hzb, h⟩
      · rintro ⟨hzb, h⟩
        exact ⟨hzb, Or.inr (Or.inr h)⟩
    rw [← Finset.card_eq_one, hbL]
    have h2x := line_meets_nbr hax hx hb hxb
    have h2y := line_meets_nbr hax hy hb hyb
    by_cases hpb : p ∈ b
    · -- b passes through p: its two points unjoined to x are p and one point of C
      have hpX : p ∈ b.filter fun z => ∀ c ∈ S, x ∈ c → z ∉ c := by
        rw [mem_filter]
        exact ⟨hpb, hxp⟩
      have heq : (b.filter fun z => z ∈ C) = (b.filter fun z => ∀ c ∈ S, x ∈ c → z ∉ c).erase p := by
        ext z
        rw [mem_filter, memC, mem_erase, mem_filter]
        constructor
        · rintro ⟨hzb, h1, -, h3⟩
          exact ⟨h3, hzb, h1⟩
        · rintro ⟨h3, hzb, h1⟩
          refine ⟨hzb, h1, ?_, h3⟩
          have hzy : z ≠ y := fun h => hyb (h ▸ hzb)
          rcases Dx z h1 hzy h3 with h | h
          · exact h
          · exact absurd hzb (h b hb hpb)
      rw [heq, card_erase_of_mem hpX, h2x]
    · -- b misses x, y and p: count its points unjoined to two of them
      have h2p := line_meets_nbr hax hp hb hpb
      have hzne : ∀ z ∈ b, z ≠ x ∧ z ≠ y ∧ z ≠ p := fun z hz =>
        ⟨fun h => hxb (h ▸ hz), fun h => hyb (h ▸ hz), fun h => hpb (h ▸ hz)⟩
      set XY := b.filter fun z => (∀ c ∈ S, x ∈ c → z ∉ c) ∧ ∀ c ∈ S, y ∈ c → z ∉ c with hXY
      set XP := b.filter fun z => (∀ c ∈ S, x ∈ c → z ∉ c) ∧ ∀ c ∈ S, p ∈ c → z ∉ c with hXP
      set YP := b.filter fun z => (∀ c ∈ S, y ∈ c → z ∉ c) ∧ ∀ c ∈ S, p ∈ c → z ∉ c with hYP
      have ex : (b.filter fun z => ∀ c ∈ S, x ∈ c → z ∉ c) = XY ∪ XP := by
        ext z
        rw [mem_union, hXY, hXP, mem_filter, mem_filter, mem_filter]
        constructor
        · rintro ⟨hzb, h⟩
          obtain ⟨-, hzy, hzp⟩ := hzne z hzb
          rcases Dx z h hzy hzp with h' | h'
          · exact Or.inl ⟨hzb, h, h'⟩
          · exact Or.inr ⟨hzb, h, h'⟩
        · rintro (⟨hzb, h, -⟩ | ⟨hzb, h, -⟩) <;> exact ⟨hzb, h⟩
      have ey : (b.filter fun z => ∀ c ∈ S, y ∈ c → z ∉ c) = XY ∪ YP := by
        ext z
        rw [mem_union, hXY, hYP, mem_filter, mem_filter, mem_filter]
        constructor
        · rintro ⟨hzb, h⟩
          obtain ⟨hzx, -, hzp⟩ := hzne z hzb
          rcases Dy z h hzx hzp with h' | h'
          · exact Or.inl ⟨hzb, h', h⟩
          · exact Or.inr ⟨hzb, h, h'⟩
        · rintro (⟨hzb, -, h⟩ | ⟨hzb, h, -⟩) <;> exact ⟨hzb, h⟩
      have ep : (b.filter fun z => ∀ c ∈ S, p ∈ c → z ∉ c) = XP ∪ YP := by
        ext z
        rw [mem_union, hXP, hYP, mem_filter, mem_filter, mem_filter]
        constructor
        · rintro ⟨hzb, h⟩
          obtain ⟨hzx, hzy, -⟩ := hzne z hzb
          rcases Dp z h hzx hzy with h' | h'
          · exact Or.inl ⟨hzb, h', h⟩
          · exact Or.inr ⟨hzb, h', h⟩
        · rintro (⟨hzb, -, h⟩ | ⟨hzb, -, h⟩) <;> exact ⟨hzb, h⟩
      have dxy : Disjoint XY XP := by
        rw [disjoint_left]
        intro z h h'
        rw [hXY, mem_filter] at h
        rw [hXP, mem_filter] at h'
        exact free' z h.2.1 h.2.2 h'.2.2
      have dyp : Disjoint XY YP := by
        rw [disjoint_left]
        intro z h h'
        rw [hXY, mem_filter] at h
        rw [hYP, mem_filter] at h'
        exact free' z h.2.1 h.2.2 h'.2.2
      have dpp : Disjoint XP YP := by
        rw [disjoint_left]
        intro z h h'
        rw [hXP, mem_filter] at h
        rw [hYP, mem_filter] at h'
        exact free' z h.2.1 h'.2.1 h.2.2
      rw [ex, card_union_of_disjoint dxy] at h2x
      rw [ey, card_union_of_disjoint dyp] at h2y
      rw [ep, card_union_of_disjoint dpp] at h2p
      have hfC : (b.filter fun z => z ∈ C) = XY := by
        ext z
        rw [mem_filter, memC, hXY, mem_filter]
        constructor
        · rintro ⟨hzb, h1, h2, -⟩
          exact ⟨hzb, h1, h2⟩
        · rintro ⟨hzb, h1, h2⟩
          exact ⟨hzb, h1, h2, (hzne z hzb).2.2⟩
      rw [hfC]
      omega
  -- the extended family
  have hLS : L ∉ S := by
    intro h
    have := hmeet L h
    rw [inter_self, hLcard] at this
    exact absurd this (by norm_num)
  refine ⟨insert L S, subset_insert _ _, card_insert_of_notMem hLS, ?_, ?_⟩
  · intro b hb
    rw [mem_insert] at hb
    rcases hb with rfl | hb
    · exact hLcard
    · exact hax.1 b hb
  · intro b hb c hc hbc
    rw [mem_insert] at hb hc
    rcases hb with rfl | hb <;> rcases hc with rfl | hc
    · exact absurd rfl hbc
    · apply unique_of_card
      rw [inter_comm]
      exact hmeet c hc
    · exact unique_of_card (hmeet b hb)
    · exact hax.2 b hb c hc hbc

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R2.H2 := by
  intro h1 h2 S hcard hax hno
  by_cases hQ : ∀ x y p : Fin 157, (S.filter (x ∈ ·)).card = 11 → (S.filter (y ∈ ·)).card = 11 →
      (S.filter (p ∈ ·)).card = 11 → (∀ b ∈ S, x ∈ b → y ∉ b) → (∀ b ∈ S, x ∈ b → p ∉ b) →
      (∀ b ∈ S, y ∈ b → p ∉ b) →
      ∃ z : Fin 157, (∀ b ∈ S, x ∈ b → z ∉ b) ∧ (∀ b ∈ S, y ∈ b → z ∉ b) ∧
        ∀ b ∈ S, p ∈ b → z ∉ b
  · rcases hcard with h | h
    · exact h2 S h hax hno hQ
    · exact h1 S h hax hno hQ
  · obtain ⟨x, y, p, hx, hy, hp, hxy, hxp, hyp, hfree⟩ : ∃ x y p : Fin 157,
        (S.filter (x ∈ ·)).card = 11 ∧ (S.filter (y ∈ ·)).card = 11 ∧
        (S.filter (p ∈ ·)).card = 11 ∧ (∀ b ∈ S, x ∈ b → y ∉ b) ∧ (∀ b ∈ S, x ∈ b → p ∉ b) ∧
        (∀ b ∈ S, y ∈ b → p ∉ b) ∧
        ∀ z, (∀ b ∈ S, x ∈ b → z ∉ b) → (∀ b ∈ S, y ∈ b → z ∉ b) →
          (∀ b ∈ S, p ∈ b → z ∉ b) → False := by
      by_contra hne
      apply hQ
      intro x y p hx hy hp hxy hxp hyp
      by_contra hz
      exact hne ⟨x, y, p, hx, hy, hp, hxy, hxp, hyp, fun z h1 h2 h3 => hz ⟨z, h1, h2, h3⟩⟩
    exact extend_of_free_triangle hax hx hy hp hxy hxp hyp hfree

end OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R2_H2_R1
