import OMAStatements.S_mo_355738
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_355738.main) := by
  intro h
  have hconv : ConvexOn ℝ Set.univ (fun p : ℝ × ℝ => p.1 + |p.2|) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have h1 : |a * x.2 + b * y.2| ≤ a * |x.2| + b * |y.2| := by
      calc |a * x.2 + b * y.2| ≤ |a * x.2| + |b * y.2| := abs_add_le _ _
        _ = a * |x.2| + b * |y.2| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    linarith
  have hsub : ∀ p : ℝ × ℝ, ∃ a b : ℝ, ∀ q : ℝ × ℝ,
      (fun p : ℝ × ℝ => p.1 + |p.2|) p + a * (q.1 - p.1) + b * (q.2 - p.2) ≤
        (fun p : ℝ × ℝ => p.1 + |p.2|) q := by
    intro p
    by_cases hp : 0 ≤ p.2
    · refine ⟨1, 1, fun q => ?_⟩
      have h1 := le_abs_self q.2
      simp only [abs_of_nonneg hp]
      linarith
    · rw [not_le] at hp
      refine ⟨1, -1, fun q => ?_⟩
      have h1 := neg_le_abs q.2
      simp only [abs_of_neg hp]
      linarith
  have hzero : (fun p : ℝ × ℝ => p.1 + |p.2|) (0, 0) = 0 := by simp
  have hderiv : HasDerivAt (fun x : ℝ => (fun p : ℝ × ℝ => p.1 + |p.2|) (x, 0)) 1 0 := by
    have e : (fun x : ℝ => (fun p : ℝ × ℝ => p.1 + |p.2|) (x, 0)) = id := by
      funext x
      simp
    rw [e]
    exact hasDerivAt_id 0
  have huniq : ∀ y : ℝ, ∃! x : ℝ, (fun p : ℝ × ℝ => p.1 + |p.2|) (x, y) = 0 := by
    intro y
    refine ⟨-|y|, by simp, fun x hx => ?_⟩
    simp only at hx
    linarith
  obtain ⟨g, hg, hg'⟩ := h (fun p => p.1 + |p.2|) hconv hsub hzero hderiv huniq
  have hg0 : ∀ᶠ y in nhds (0 : ℝ), g y = -|y| := by
    filter_upwards [hg] with y hy
    linarith
  have hg00 : g 0 = 0 := by
    have h0 := hg0.self_of_nhds
    simpa using h0
  rcases hg' with hd | ⟨s, hs⟩
  · have hd' : DifferentiableAt ℝ (fun y : ℝ => -|y|) 0 :=
      hd.congr_of_eventuallyEq (hg0.mono (fun y hy => hy.symm))
    have hd2 : DifferentiableAt ℝ (fun y : ℝ => |y|) 0 := by
      have h3 := hd'.neg
      simpa using h3
    exact not_differentiableAt_abs_zero hd2
  · have hboth := hs.and hg0
    rw [Metric.eventually_nhds_iff] at hboth
    obtain ⟨ε, hε, hball⟩ := hboth
    have h1 := @hball (ε / 2) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
      linarith)
    have h2 := @hball (-(ε / 2)) (by
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by linarith)]
      linarith)
    rw [hg00] at h1 h2
    obtain ⟨h1a, h1b⟩ := h1
    obtain ⟨h2a, h2b⟩ := h2
    rw [h1b, abs_of_pos (by linarith)] at h1a
    rw [h2b, abs_neg, abs_of_pos (by linarith)] at h2a
    nlinarith
