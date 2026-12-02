import OMAStatements.S_mo_424956
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_424956.main := by
  intro ε hε hε2 n l u hlu H
  let F : ℕ → ℝ → ℝ := fun t x => if (t:ℝ) ≤ x then 1 else 0
  have hF : ∀ t : ℕ, ∃ k, ∀ x, l k x ≤ F t x ∧ F t x ≤ u k x := by
    intro t
    apply H (F t)
    · intro a b hab
      simp only [F]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact absurd (le_trans h1 hab) h2
      · norm_num
      · exact le_rfl
    · intro x
      by_cases h : (t:ℝ) ≤ x
      · refine (continuousWithinAt_const (b := (1:ℝ))).congr ?_ ?_
        · intro y hy
          have : (t:ℝ) ≤ y := le_trans h hy
          simp [F, this]
        · simp [F, h]
      · replace h := not_le.mp h
        refine (continuousWithinAt_const (b := (0:ℝ))).congr_of_eventuallyEq ?_ ?_
        · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds h)] with y hy
          have : ¬ (t:ℝ) ≤ y := not_le.mpr hy
          simp [F, this]
        · simp [F, not_le.mpr h]
    · apply tendsto_const_nhds.congr'
      filter_upwards [Filter.eventually_lt_atBot (t:ℝ)] with y hy
      simp [F, not_le.mpr hy]
    · apply tendsto_const_nhds.congr'
      filter_upwards [Filter.eventually_ge_atTop (t:ℝ)] with y hy
      simp [F, hy]
  choose g hg using hF
  have key : ∀ s t : ℕ, s < t → g s = g t → False := by
    intro s t hst he
    have h1 := (hg s (s:ℝ)).2
    have h2 := (hg t (s:ℝ)).1
    have hs : F s (s:ℝ) = 1 := by simp [F]
    have ht : F t (s:ℝ) = 0 := by
      have : ¬ ((t:ℝ) ≤ (s:ℝ)) := by exact_mod_cast not_le.mpr hst
      simp [F, this]
    rw [hs] at h1
    rw [ht, ← he] at h2
    have := hlu (g s) (s:ℝ)
    have := le_abs_self (u (g s) (s:ℝ) - l (g s) (s:ℝ))
    linarith
  obtain ⟨s, t, hst, heq⟩ := Finite.exists_ne_map_eq_of_infinite g
  rcases lt_or_gt_of_ne hst with h | h
  · exact key s t h heq
  · exact key t s h heq.symm
