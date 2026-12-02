import OMAStatements.S_arxiv_2402_15311
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_15311.main := by
  intro V _ N a u v du dv ha hu hv hineq h0
  by_contra hcon
  push Not at hcon
  obtain ⟨t0, ht0, i0, hi0⟩ := hcon
  set w : ℝ → V → ℝ := fun s i => u s i - v s i with hwdef
  have hw : ∀ t : ℝ, 0 ≤ t → ∀ i : V,
      HasDerivWithinAt (fun s : ℝ => w s i) (du t i - dv t i) (Set.Ici 0) t :=
    fun t ht i => (hu t ht i).sub (hv t ht i)
  have key : ∀ t : ℝ, 0 ≤ t → ∀ i : V, (∀ j, 0 ≤ w t j) → w t i = 0 →
      0 < du t i - dv t i := by
    intro t ht i hj hi
    have h1 := hineq t ht i
    have h2 : 0 ≤ ∑ j ∈ N i, a t i j * (w t j - w t i) := by
      apply Finset.sum_nonneg
      intro j hjN
      rw [hi, sub_zero]
      exact mul_nonneg (ha t ht i j hjN) (hj j)
    have h3 : ∑ j ∈ N i, a t i j * (w t j - w t i) =
        ∑ j ∈ N i, a t i j * (u t j - u t i) - ∑ j ∈ N i, a t i j * (v t j - v t i) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      simp only [hwdef]
      ring
    linarith
  set Bad : Set ℝ := {t | 0 ≤ t ∧ ∃ i, w t i < 0} with hBad
  have hne : Bad.Nonempty := ⟨t0, ht0, i0, by simp only [hwdef]; linarith⟩
  have hbdd : BddBelow Bad := ⟨0, fun t ht => ht.1⟩
  set s := sInf Bad with hs
  have hs0 : 0 ≤ s := le_csInf hne (fun t ht => ht.1)
  have H1 : ∀ t, 0 ≤ t → t < s → ∀ i, 0 ≤ w t i := by
    intro t ht hts i
    by_contra hc
    push Not at hc
    have : s ≤ t := csInf_le hbdd ⟨ht, i, hc⟩
    linarith
  have H2 : ∀ i, 0 ≤ w s i := by
    intro i
    rcases eq_or_lt_of_le hs0 with h | h
    · rw [← h]
      simp only [hwdef]
      linarith [h0 i]
    · have hc : ContinuousWithinAt (fun r => w r i) (Set.Ico 0 s) s :=
        (hw s hs0 i).continuousWithinAt.mono Set.Ico_subset_Ici_self
      have hmem : s ∈ closure (Set.Ico 0 s) := by
        rw [closure_Ico (ne_of_lt h)]
        exact ⟨hs0, le_refl s⟩
      exact ContinuousWithinAt.closure_le (f := fun _ : ℝ => (0:ℝ)) (g := fun r : ℝ => w r i) hmem continuousWithinAt_const hc
        (fun y hy => H1 y hy.1 hy.2 i)
  have H3 : ∀ i, ∀ᶠ t in nhdsWithin s (Set.Ioi s), 0 ≤ w t i := by
    intro i
    rcases eq_or_lt_of_le (H2 i) with h | h
    · have hd := key s hs0 i H2 h.symm
      have hder : HasDerivWithinAt (fun r => w r i) (du s i - dv s i) (Set.Ioi s) s :=
        (hw s hs0 i).mono (fun r hr => le_trans hs0 (le_of_lt hr))
      have ht := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl s)).mp hder
      filter_upwards [ht.eventually (lt_mem_nhds hd), self_mem_nhdsWithin] with t h1 h2
      rw [slope_def_field, ← h] at h1
      have h2' : (0:ℝ) < t - s := sub_pos.mpr (show s < t from h2)
      have h3 := (div_pos_iff_of_pos_right h2').mp h1
      linarith
    · have hc : ContinuousWithinAt (fun r => w r i) (Set.Ioi s) s :=
        (hw s hs0 i).continuousWithinAt.mono (fun r hr => le_trans hs0 (le_of_lt hr))
      filter_upwards [hc.eventually (lt_mem_nhds h)] with t ht
      exact le_of_lt ht
  have H4 : ∀ᶠ t in nhdsWithin s (Set.Ioi s), ∀ i, 0 ≤ w t i :=
    Filter.eventually_all.mpr H3
  obtain ⟨b, hb, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp H4
  have hlb : b ≤ s := by
    apply le_csInf hne
    intro t ht
    obtain ⟨ht0', j, hj⟩ := ht
    by_contra hc
    push Not at hc
    rcases lt_trichotomy t s with h | h | h
    · linarith [H1 t ht0' h j]
    · rw [h] at hj; linarith [H2 j]
    · linarith [hsub ⟨h, hc⟩ j]
  exact absurd hb (not_lt.mpr hlb)
