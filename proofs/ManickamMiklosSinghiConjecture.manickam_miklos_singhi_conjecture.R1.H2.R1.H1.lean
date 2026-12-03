import OMAReductions.R_ManickamMiklosSinghiConjecture_manickam_miklos_singhi_conjecture_R1_H2_R1

open Finset ManickamMiklosSinghiConjecture

namespace OMA.MMSH1

theorem count_perm (n k : ℕ) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    nonnegSubsetCount n k (fun v => x (σ v)) = nonnegSubsetCount n k x := by
  unfold nonnegSubsetCount
  refine Finset.card_nbij' (fun S => S.map σ.toEmbedding) (fun S => S.map σ.symm.toEmbedding)
    ?_ ?_ ?_ ?_
  · intro S hS
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_powersetCard] at hS ⊢
    refine ⟨⟨Finset.subset_univ _, by rw [Finset.card_map]; exact hS.1.2⟩, ?_⟩
    rw [Finset.sum_map]; exact hS.2
  · intro S hS
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_powersetCard] at hS ⊢
    refine ⟨⟨Finset.subset_univ _, by rw [Finset.card_map]; exact hS.1.2⟩, ?_⟩
    rw [Finset.sum_map]; simpa using hS.2
  · intro S _; ext v; simp
  · intro S _; ext v; simp

theorem count_scale (n k : ℕ) (x : Fin n → ℝ) (c : ℝ) (hc : 0 < c) :
    nonnegSubsetCount n k (fun v => x v / c) = nonnegSubsetCount n k x := by
  unfold nonnegSubsetCount
  congr 1
  refine Finset.filter_congr fun S _ => ?_
  rw [← Finset.sum_div]
  exact div_nonneg_iff.trans ⟨fun h => h.elim (fun h => h.1) (fun h => absurd h.2 (not_le.mpr hc)),
    fun h => Or.inl ⟨h, hc.le⟩⟩

end OMA.MMSH1

theorem OMA.solution :
    OMA.R_ManickamMiklosSinghiConjecture_manickam_miklos_singhi_conjecture_R1_H2_R1.H1 := by
  intro h n k hk hkn hn8 hndiv x hsum
  set s := ∑ v, |x v| with hs
  rcases (Finset.sum_nonneg (fun v _ => abs_nonneg (x v)) : 0 ≤ s).eq_or_lt with hs0 | hspos
  · have hx0 : ∀ v, x v = 0 := by
      intro v
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => abs_nonneg (x v))).mp hs0.symm v
        (Finset.mem_univ v)
      exact abs_eq_zero.mp this
    have hall : nonnegSubsetCount n k x = n.choose k := by
      unfold nonnegSubsetCount
      rw [Finset.filter_true_of_mem (fun S _ => by simp [hx0]), Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin]
    rw [hall]
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [Nat.choose_succ_succ]
    simp
  · set σ := Tuple.sort x
    have hmono : Monotone (x ∘ σ) := Tuple.monotone_sort x
    have key := h n k hk hkn hn8 hndiv (fun v => x (σ v) / s) ?_ ?_ ?_
    · rwa [OMA.MMSH1.count_scale n k _ s hspos, OMA.MMSH1.count_perm] at key
    · intro a b hab
      exact div_le_div_of_nonneg_right (hmono hab) hspos.le
    · rw [← Finset.sum_div, Equiv.sum_comp σ x, hsum, zero_div]
    · have habs : ∀ v, |x (σ v) / s| = |x (σ v)| / s := fun v => by
        rw [abs_div, abs_of_pos hspos]
      show ∑ v, |x (σ v) / s| = 1
      rw [Finset.sum_congr rfl (fun v _ => habs v), ← Finset.sum_div, Equiv.sum_comp σ (fun v => |x v|), ← hs, div_self hspos.ne']
