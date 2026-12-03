import OMAReductions.R_wp_is_every_finitely_presented_periodic_group_finite_R1

namespace OMA.FPH1

lemma finite_of_closure_top {G : Type} [Group G] (g : G) (hg : IsOfFinOrder g)
    (htop : Subgroup.closure {g} = ⊤) : Finite G := by
  have hf : (Subgroup.zpowers g : Set G).Finite := hg.finite_zpowers
  rw [Subgroup.zpowers_eq_closure, htop, Subgroup.coe_top] at hf
  exact Set.finite_univ_iff.mp hf

lemma not_torsion_empty (n : ℕ) (hn : 1 ≤ n) :
    ¬ IsMulTorsion (PresentedGroup (∅ : Set (FreeGroup (Fin n)))) := by
  intro ht
  let f : Fin n → Multiplicative ℤ := fun _ => Multiplicative.ofAdd 1
  have hrel : ∀ r ∈ (∅ : Set (FreeGroup (Fin n))), FreeGroup.lift f r = 1 := by
    intro r hr; exact absurd hr (Set.notMem_empty r)
  let φ := PresentedGroup.toGroup hrel
  obtain ⟨k, hk, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp (ht (PresentedGroup.of ⟨0, hn⟩))
  have h1 := congrArg φ hpow
  rw [map_pow, map_one, PresentedGroup.toGroup.of] at h1
  have h2 : (k : ℤ) = 0 := by
    have := congrArg Multiplicative.toAdd h1
    simpa [f] using this
  omega

end OMA.FPH1

theorem OMA.solution : OMA.R_wp_is_every_finitely_presented_periodic_group_finite_R1.H1 := by
  intro h n s hs ht
  have hcl := PresentedGroup.closure_range_of s
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · have hr : Set.range (PresentedGroup.of (rels := s)) = ∅ := Set.range_eq_empty _
      rw [hr, Subgroup.closure_empty] at hcl
      have : Subsingleton (PresentedGroup s) := by
        constructor
        intro a b
        have ha : a ∈ (⊥ : Subgroup (PresentedGroup s)) := hcl ▸ Subgroup.mem_top a
        have hb : b ∈ (⊥ : Subgroup (PresentedGroup s)) := hcl ▸ Subgroup.mem_top b
        rw [Subgroup.mem_bot] at ha hb
        rw [ha, hb]
      infer_instance
    · have hr : Set.range (PresentedGroup.of (rels := s)) = {PresentedGroup.of 0} := by
        ext x
        simp only [Set.mem_range, Set.mem_singleton_iff]
        constructor
        · rintro ⟨i, rfl⟩; rw [Subsingleton.elim i 0]
        · rintro rfl; exact ⟨0, rfl⟩
      rw [hr] at hcl
      exact OMA.FPH1.finite_of_closure_top _ (ht _) hcl
  · rcases s.eq_empty_or_nonempty with hse | hsne
    · subst hse
      exact absurd ht (OMA.FPH1.not_torsion_empty n (by omega))
    · have hcoe : ((hs.toFinset : Finset (FreeGroup (Fin n))) : Set (FreeGroup (Fin n))) = s :=
        Set.Finite.coe_toFinset hs
      have := h n hs.toFinset hn (by rw [← Finset.coe_nonempty, hcoe]; exact hsne)
        (by rw [hcoe]; exact ht)
      rwa [hcoe] at this
