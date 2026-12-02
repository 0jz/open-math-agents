import OMAStatements.S_mo_143909

namespace OMA

section
variable {G I : Type*} [Group G]

lemma finite_cover (K : I → Subgroup G) (i₀ : I)
    (step : ∀ (a : G) (i : I), ∃ j, a ∈ K j ∧ K i ≤ K j)
    (s : Finset G) : ∃ i, (s : Set G) ⊆ (K i : Set G) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨i₀, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨i, hi⟩ := ih
    obtain ⟨j, ha, hij⟩ := step a i
    refine ⟨j, ?_⟩
    rw [Finset.coe_insert, Set.insert_subset_iff]
    exact ⟨ha, fun _ hx => hij (hi hx)⟩

lemma cyclic_of_pairs
    (h : ∀ a b : G, ∃ c : G, ∃ n m : ℤ, a = c ^ n ∧ b = c ^ m)
    (H : Subgroup G) (hH : H.FG) : IsCyclic ↥H := by
  obtain ⟨s, rfl, hs⟩ := (Subgroup.fg_iff H).mp hH
  obtain ⟨c, hc⟩ := finite_cover Subgroup.zpowers (1 : G) (by
    intro a b
    obtain ⟨c, n, m, ha, hb⟩ := h a b
    refine ⟨c, ⟨n, ha.symm⟩, ?_⟩
    have hb' : b ∈ Subgroup.zpowers c := ⟨m, hb.symm⟩
    intro x hx
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    exact (Subgroup.zpowers c).zpow_mem hb' k) hs.toFinset
  rw [hs.coe_toFinset] at hc
  have hle : Subgroup.closure s ≤ Subgroup.zpowers c := by
    simpa only [Subgroup.closure_le] using hc
  exact Subgroup.isCyclic_of_le hle

lemma powers_of_fg_cyclic
    (h : ∀ H : Subgroup G, H.FG → IsCyclic ↥H) (a b : G) :
    ∃ c : G, ∃ n m : ℤ, a = c ^ n ∧ b = c ^ m := by
  let H := Subgroup.closure ({a, b} : Set G)
  have hcyc : IsCyclic ↥H := h H ((Subgroup.fg_iff H).mpr
    ⟨{a, b}, rfl, (Set.finite_singleton b).insert a⟩)
  obtain ⟨g, hg⟩ := exists_zpow_surjective ↥H
  obtain ⟨n, hn⟩ := hg ⟨a, Subgroup.subset_closure (by simp)⟩
  obtain ⟨m, hm⟩ := hg ⟨b, Subgroup.subset_closure (by simp)⟩
  exact ⟨g, n, m, (congrArg Subtype.val hn).symm, (congrArg Subtype.val hm).symm⟩

lemma finite_of_triples
    (h : ∀ a b c : G, ∃ x y : G,
        a ∈ Subgroup.closure ({x, y} : Set G) ∧
        b ∈ Subgroup.closure ({x, y} : Set G) ∧
        c ∈ Subgroup.closure ({x, y} : Set G))
    (s : Finset G) : ∃ x y : G,
      (s : Set G) ⊆ (Subgroup.closure ({x, y} : Set G) : Set G) := by
  obtain ⟨⟨x, y⟩, hs⟩ := finite_cover
    (fun p : G × G => Subgroup.closure ({p.1, p.2} : Set G)) (1, 1) (by
      rintro a ⟨b, c⟩
      obtain ⟨x, y, ha, hb, hc⟩ := h a b c
      refine ⟨(x, y), ha, ?_⟩
      change Subgroup.closure ({b, c} : Set G) ≤ Subgroup.closure ({x, y} : Set G)
      simpa only [Subgroup.closure_le, Set.insert_subset_iff, Set.singleton_subset_iff,
        SetLike.mem_coe] using And.intro hb hc) s
  exact ⟨x, y, hs⟩

end

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_143909.main := by
  intro G inst
  refine ⟨⟨OMA.cyclic_of_pairs, OMA.powers_of_fg_cyclic⟩, ?_, ⟨OMA.finite_of_triples, ?_⟩⟩
  · intro h
    constructor
    constructor
    intro a b
    obtain ⟨c, n, m, rfl, rfl⟩ := h a b
    rw [← zpow_add, ← zpow_add, add_comm n m]
  · classical
    intro h a b c
    obtain ⟨x, y, hxy⟩ := h {a, b, c}
    exact ⟨x, y, hxy (by simp), hxy (by simp), hxy (by simp)⟩
