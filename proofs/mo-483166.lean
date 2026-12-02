import OMAStatements.S_mo_483166
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_483166.main := by
  intro μ₀ hadd huniv hfin h01 A hA
  unfold OMA.S_mo_483166.mu at hA
  set f : ℕ → ℝ := fun n => A.indicator (fun m => (1 / 2 : ℝ) ^ (m + 1)) (n + 1) with hf
  set g : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ (n + 2) with hg
  have hgs : HasSum g (1 / 2) := by
    have h := (hasSum_geometric_two).mul_left (1 / 4 : ℝ)
    have e1 : g = fun i => 1 / 4 * (1 / 2 : ℝ) ^ i := by
      funext n; simp only [hg]; ring
    have e2 : (1 / 2 : ℝ) = 1 / 4 * 2 := by norm_num
    rw [e1]; exact e2 ▸ h
  have hfg : ∀ n, f n ≤ g n := by
    intro n; simp only [hf, hg, Set.indicator]; split_ifs
    · exact le_refl _
    · positivity
  have hf0 : ∀ n, 0 ≤ f n := by
    intro n; simp only [hf, Set.indicator]; split_ifs <;> positivity
  have hfs : Summable f := Summable.of_nonneg_of_le hf0 hfg hgs.summable
  rcases h01 A with h0 | h1
  · -- sum of f is 1/2 = sum of g, so f = g
    rw [h0] at hA
    have hsum : ∑' n, f n = 1 / 2 := by linarith
    have hall : ∀ n, n + 1 ∈ A := by
      by_contra hne
      obtain ⟨n, hn⟩ := not_forall.1 hne
      have hlt : ∑' n, f n < ∑' n, g n := by
        refine Summable.tsum_lt_tsum (i := n) hfg ?_ hfs hgs.summable
        · show f n < g n
          simp only [hf, hg, Set.indicator, if_neg hn]; positivity
      rw [hgs.tsum_eq] at hlt
      linarith
    have hc : (Aᶜ).Finite := by
      refine (Set.finite_singleton 0).subset ?_
      intro k hk
      rcases Nat.eq_zero_or_pos k with h | h
      · exact h
      · exfalso; apply hk
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 h)
        exact hall m
    have h2 := hadd A Aᶜ disjoint_compl_right
    rw [Set.union_compl_self, huniv, h0, hfin _ hc] at h2
    norm_num at h2
  · rw [h1] at hA
    have hsum : ∑' n, f n = 0 := by linarith
    have hz : ∀ n, f n = 0 := by
      intro n
      by_contra hne
      have hpos : 0 < f n := lt_of_le_of_ne (hf0 n) (Ne.symm hne)
      have : f n ≤ ∑' n, f n := hfs.le_tsum n (fun j _ => hf0 j)
      linarith
    have hA0 : A ⊆ {0} := by
      intro k hk
      rcases Nat.eq_zero_or_pos k with h | h
      · exact h
      · exfalso
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 h)
        have := hz m
        simp only [hf, Set.indicator, if_pos hk] at this
        have h3 : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 1 + 1) := by positivity
        linarith
    have := hfin A ((Set.finite_singleton 0).subset hA0)
    linarith
