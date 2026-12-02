import OMAStatements.S_mo_81933
import Mathlib

open OMA.S_mo_81933 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_81933.main) := by
  classical
  intro h
  obtain ⟨U, hfd, -, -, hdense, -⟩ := h 1 one_pos
  have hsep : TopologicalSpace.IsSeparable (⋃ n, (U n : Set BoundedFuncs)) := by
    refine TopologicalSpace.IsSeparable.iUnion fun n => ?_
    have : FiniteDimensional ℝ (U n) := hfd n
    have h2 : TopologicalSpace.IsSeparable (Set.range (Subtype.val : U n → BoundedFuncs)) :=
      TopologicalSpace.isSeparable_range continuous_subtype_val
    simpa using h2
  have huniv : TopologicalSpace.IsSeparable (Set.univ : Set BoundedFuncs) := by
    have h3 := hsep.closure
    rwa [hdense.closure_eq] at h3
  obtain ⟨D, hDc, hD⟩ := huniv
  have hex : ∀ t : Interval, ∃ d ∈ D, dist (lp.single ⊤ t (1 : ℝ) : BoundedFuncs) d < 1 / 2 := by
    intro t
    exact Metric.mem_closure_iff.1 (hD (Set.mem_univ _)) (1 / 2) (by norm_num)
  choose g hgD hg using hex
  have hinj : Function.Injective (fun t : Interval => (⟨g t, hgD t⟩ : D)) := by
    intro s t hst
    have hst' : g s = g t := congrArg Subtype.val hst
    by_contra hne
    have h1 : dist (lp.single ⊤ s (1 : ℝ) : BoundedFuncs) (lp.single ⊤ t (1 : ℝ)) < 1 := by
      calc dist (lp.single ⊤ s (1 : ℝ) : BoundedFuncs) (lp.single ⊤ t (1 : ℝ))
          ≤ dist (lp.single ⊤ s (1 : ℝ) : BoundedFuncs) (g s)
            + dist (g s) (lp.single ⊤ t (1 : ℝ)) := dist_triangle _ _ _
        _ < 1 / 2 + 1 / 2 := by
            refine add_lt_add (hg s) ?_
            rw [hst', dist_comm]; exact hg t
        _ = 1 := by norm_num
    have h2 := lp.norm_apply_le_norm (p := ⊤) (E := fun _ : Interval => ℝ) ENNReal.top_ne_zero
      ((lp.single ⊤ s (1 : ℝ) : BoundedFuncs) - lp.single ⊤ t (1 : ℝ)) s
    rw [dist_eq_norm] at h1
    have hts : ¬ t = s := fun e => hne e.symm
    simp [lp.single_apply, hne, hts] at h2
    linarith
  have : Countable D := hDc.to_subtype
  have hc : Countable Interval := hinj.countable
  have h4 : Cardinal.mk Interval ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0_iff.2 hc
  have h5 : Cardinal.mk (Set.Icc (-1 : ℝ) 1) = Cardinal.continuum :=
    Cardinal.mk_Icc_real (by norm_num)
  rw [h5] at h4
  exact absurd h4 (not_le.2 Cardinal.aleph0_lt_continuum)
