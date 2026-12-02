import OMAStatements.S_mo_318863

open Finset OMA.S_mo_318863

theorem OMA.solution : type_of% @OMA.S_mo_318863.main := by
  intro n A hA
  by_cases hA0 : A = ∅
  · subst hA0
    refine le_trans (le_of_eq ?_) zero_le_one
    refine Finset.sum_eq_zero fun s _ => ?_
    unfold weight
    split_ifs with h1 h2
    · simp at h1
    · obtain ⟨_, t, ht, _⟩ := h2
      simp at ht
    · rfl
  by_cases he : ∅ ∈ A
  · have hAeq : ∀ s ∈ A, s = ∅ := fun s hs => (hA.eq he hs (empty_subset s)).symm
    rw [Finset.sum_eq_single (∅ : Finset (Fin n))]
    · unfold weight
      rw [if_pos he]
      simp
    · intro b _ hb
      unfold weight
      have hbA : b ∉ A := fun h => hb (hAeq b h)
      rw [if_neg hbA]
      split_ifs with h2
      · obtain ⟨_, t, ht, _, hcard, _⟩ := h2
        rw [hAeq t ht, card_empty] at hcard
        rw [← hcard]
        simp
      · rfl
    · intro h; exact absurd (mem_univ _) h
  · have hpt : ∀ s : Finset (Fin n), weight A s ≤
        (#(truncatedInf A s) : ℚ) / (#s * (Fintype.card (Fin n)).choose #s) := by
      intro s
      rw [Fintype.card_fin]
      unfold weight
      split_ifs with h1 h2
      · rw [truncatedInf_of_isAntichain hA h1]
        have hne : (#s : ℚ) ≠ 0 := by
          have : s ≠ ∅ := fun h => he (h ▸ h1)
          exact_mod_cast (nonempty_iff_ne_empty.mpr this).card_pos.ne'
        rw [div_mul_cancel_left₀ hne]
      · obtain ⟨_, t, ht, hts, hcard, huniq⟩ := h2
        have hmem : s ∈ upperClosure (A : Set (Finset (Fin n))) := mem_upperClosure.mpr ⟨t, ht, hts⟩
        have htr : truncatedInf A s = t := by
          rw [truncatedInf_of_mem hmem]
          exact le_antisymm (Finset.inf'_le id (mem_filter.mpr ⟨ht, hts⟩))
            (Finset.le_inf' _ _ fun b hb => by
              rw [mem_filter] at hb
              rw [huniq b hb.1 hb.2]
              exact le_refl _)
        have hc : s.card - 1 = t.card := by omega
        rw [htr, hc]
      · positivity
    haveI : Nonempty (Fin n) := by
      obtain ⟨s, hs⟩ := nonempty_iff_ne_empty.mpr hA0
      obtain ⟨x, _⟩ := nonempty_iff_ne_empty.mpr (fun h : s = ∅ => he (h ▸ hs))
      exact ⟨x⟩
    calc ∑ s, weight A s
        ≤ ∑ s : Finset (Fin n), (#(truncatedInf A s) : ℚ) /
            (#s * (Fintype.card (Fin n)).choose #s) := Finset.sum_le_sum fun s _ => hpt s
      _ = AhlswedeZhang.infSum A := rfl
      _ = 1 := AhlswedeZhang.infSum_eq_one (nonempty_iff_ne_empty.mpr hA0) he
      _ ≤ 1 := le_refl _
