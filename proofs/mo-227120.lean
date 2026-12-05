import OMAStatements.S_mo_227120
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_227120.main := by
  intro A B _ _ points partition
  have hmem : ∀ family : Finset (Finset (A × B)),
      (∀ r ∈ family, r.Nonempty ∧ ∃ a : Finset A, ∃ b : Finset B, r = a ×ˢ b) →
      OMA.S_mo_227120.feasible points partition family →
      family ⊆ OMA.S_mo_227120.rectangles points ∧
        family.card ∈ OMA.S_mo_227120.sizes points partition := by
    intro family hfam hfeas
    have hsubr : family ⊆ OMA.S_mo_227120.rectangles points := by
      intro r hr
      obtain ⟨hne, a, b, rfl⟩ := hfam r hr
      have hsub : a ×ˢ b ⊆ points := by
        intro p hp
        rw [← hfeas.1]
        exact Finset.mem_biUnion.mpr ⟨a ×ˢ b, hr, hp⟩
      unfold OMA.S_mo_227120.rectangles
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(a, b), ?_, rfl⟩, hne, hsub⟩
      obtain ⟨⟨x, y⟩, hxy⟩ := hne
      rw [Finset.mem_product] at hxy
      refine Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr ?_, Finset.mem_powerset.mpr ?_⟩
      · intro x' hx'
        exact Finset.mem_image.mpr ⟨(x', y), hsub (Finset.mem_product.mpr ⟨hx', hxy.2⟩), rfl⟩
      · intro y' hy'
        exact Finset.mem_image.mpr ⟨(x, y'), hsub (Finset.mem_product.mpr ⟨hxy.1, hy'⟩), rfl⟩
    refine ⟨hsubr, ?_⟩
    unfold OMA.S_mo_227120.sizes
    exact Finset.mem_image.mpr ⟨family,
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsubr, hfeas⟩, rfl⟩
  have hsing : (points.image (fun p => ({p} : Finset (A × B)))).card ∈
      OMA.S_mo_227120.sizes points partition := by
    refine (hmem _ ?_ ?_).2
    · intro r hr
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
      refine ⟨Finset.singleton_nonempty p, {p.1}, {p.2}, ?_⟩
      rw [Finset.singleton_product_singleton]
    · refine ⟨?_, ?_⟩
      · ext q
        constructor
        · intro hq
          obtain ⟨r, hr, hqr⟩ := Finset.mem_biUnion.mp hq
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
          have hqp : q = p := Finset.mem_singleton.mp hqr
          rw [hqp]
          exact hp
        · intro hq
          exact Finset.mem_biUnion.mpr
            ⟨{q}, Finset.mem_image.mpr ⟨q, hq, rfl⟩, Finset.mem_singleton_self q⟩
      · intro _ r hr s hs hrs
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hs
        rw [Finset.disjoint_singleton]
        intro h
        exact hrs (by rw [h])
  have hne : (OMA.S_mo_227120.sizes points partition).Nonempty := ⟨_, hsing⟩
  have hmin : OMA.S_mo_227120.minimum points partition =
      (OMA.S_mo_227120.sizes points partition).min' hne := by
    unfold OMA.S_mo_227120.minimum
    rw [dif_pos hne]
  refine ⟨?_, ?_⟩
  · have hm := Finset.min'_mem _ hne
    rw [← hmin] at hm
    unfold OMA.S_mo_227120.sizes at hm
    obtain ⟨family, hf, hcard⟩ := Finset.mem_image.mp hm
    rw [Finset.mem_filter, Finset.mem_powerset] at hf
    exact ⟨family, hf.1, hf.2, hcard⟩
  · intro family hfam hfeas
    rw [hmin]
    exact Finset.min'_le _ _ (hmem family hfam hfeas).2
