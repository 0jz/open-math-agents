import OMAStatements.S_mo_338461
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_338461.main := by
  intro ι 𝕜 E _ _ _ _ _ _ α lam
  have hnorm : ∀ y, y ∈ OMA.S_mo_338461.X (𝕜 := 𝕜) α lam →
      ‖y + OMA.S_mo_338461.rho (𝕜 := 𝕜) α‖ = ‖lam + OMA.S_mo_338461.rho (𝕜 := 𝕜) α‖ := by
    intro y hy
    induction hy with
    | refl => rfl
    | tail _ hstep ih =>
      obtain ⟨⟨i, rfl⟩, -, -⟩ := hstep
      rw [← ih]
      unfold OMA.S_mo_338461.dot
      rw [sub_add_cancel]
      exact LinearIsometryEquiv.norm_map _ _
  have hsph : OMA.S_mo_338461.X (𝕜 := 𝕜) α lam ⊆
      Metric.sphere (-OMA.S_mo_338461.rho (𝕜 := 𝕜) α) ‖lam + OMA.S_mo_338461.rho (𝕜 := 𝕜) α‖ := by
    intro y hy
    rw [mem_sphere_iff_norm, sub_neg_eq_add]
    exact hnorm y hy
  refine ⟨hsph, Set.Subset.antisymm extremePoints_convexHull_subset ?_⟩
  intro x hx
  have hball : convexHull ℝ (OMA.S_mo_338461.X (𝕜 := 𝕜) α lam) ⊆
      Metric.closedBall (-OMA.S_mo_338461.rho (𝕜 := 𝕜) α)
        ‖lam + OMA.S_mo_338461.rho (𝕜 := 𝕜) α‖ :=
    convexHull_min (hsph.trans Metric.sphere_subset_closedBall) (convex_closedBall _ _)
  rw [mem_extremePoints]
  refine ⟨subset_convexHull ℝ _ hx, ?_⟩
  intro x₁ hx₁ x₂ hx₂ hseg
  by_cases hne : x₁ = x₂
  · subst hne
    rw [openSegment_same] at hseg
    have := Set.mem_singleton_iff.mp hseg
    exact ⟨this.symm, this.symm⟩
  · have hb := openSegment_subset_ball_of_ne (hball hx₁) (hball hx₂) hne hseg
    have hs := hsph hx
    rw [Metric.mem_ball] at hb
    rw [Metric.mem_sphere] at hs
    exact absurd hs (ne_of_lt hb)
