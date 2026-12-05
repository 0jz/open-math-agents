import OMAStatements.S_mo_257153
import Mathlib

open OMA.S_mo_257153

theorem aux_cover_iff_257153 (s : BinString) (U : Set BinString) :
    Cover s U ↔ DenseCover s U := by
  constructor
  · intro h
    induction h with
    | mem hs =>
      intro t hst
      exact ⟨t, List.prefix_refl t, _, hs, hst⟩
    | down hst _ ih =>
      intro t' ht'
      exact ih t' (hst.trans ht')
    | ax f _ ih =>
      intro t hst
      obtain ⟨w, hw, u, hu, huw⟩ := ih t hst (f.val t) (List.prefix_refl _)
      exact ⟨w, (f.property t hst).trans hw, u, hu, huw⟩
  · intro h
    classical
    have h' : ∀ t, ∃ w, s <+: t → (t <+: w ∧ ∃ u ∈ U, u <+: w) := by
      intro t
      by_cases hst : s <+: t
      · obtain ⟨w, hw, hu⟩ := h t hst
        exact ⟨w, fun _ => ⟨hw, hu⟩⟩
      · exact ⟨t, fun hh => absurd hh hst⟩
    choose g hg using h'
    refine Cover.ax ⟨g, fun t ht => (hg t ht).1⟩ ?_
    intro t ht
    obtain ⟨u, hu, huw⟩ := (hg t ht).2
    exact Cover.down huw (Cover.mem hu)

theorem OMA.solution : type_of% @OMA.S_mo_257153.main := by
  have key := aux_cover_iff_257153
  refine ⟨key, ?_, ?_, ?_, ?_, ?_⟩
  · intro s U V hsU hUV
    rw [key] at hsU ⊢
    intro t hst
    obtain ⟨w, htw, u, hu, huw⟩ := hsU t hst
    obtain ⟨w', hww', v, hv, hvw'⟩ := (key u V).1 (hUV u hu) w huw
    exact ⟨w', htw.trans hww', v, hv, hvw'⟩
  · intro s t U hts htU
    rw [key] at htU ⊢
    intro t' hst'
    obtain ⟨w, htw, u, hu, huw⟩ := htU t' (hts.trans hst')
    exact ⟨w, htw, w, ⟨u, hu, hst'.trans htw, huw⟩, List.prefix_refl w⟩
  · intro s hs
    rw [key] at hs
    obtain ⟨w, _, u, hu, _⟩ := hs s (List.prefix_refl s)
    simp at hu
  · intro s _
    exact Set.mem_univ s
  · rintro ⟨P, h0, hdir, hpt⟩
    have hd : DenseCover [] (Pᶜ) := by
      intro t _
      by_cases ht : t ∈ P
      · by_cases h1 : t ++ [true] ∈ P
        · have h2 : t ++ [false] ∉ P := by
            intro h2
            obtain ⟨w, _, hw1, hw2⟩ := hdir _ _ h1 h2
            obtain ⟨a, rfl⟩ := hw1
            rw [List.append_assoc, List.prefix_append_right_inj] at hw2
            simp at hw2
          exact ⟨t ++ [false], List.prefix_append t _, t ++ [false], h2, List.prefix_refl _⟩
        · exact ⟨t ++ [true], List.prefix_append t _, t ++ [true], h1, List.prefix_refl _⟩
      · exact ⟨t, List.prefix_refl t, t, ht, List.prefix_refl t⟩
    obtain ⟨u, hu, hu'⟩ := hpt [] Pᶜ h0 ((key _ _).2 hd)
    exact hu' hu
