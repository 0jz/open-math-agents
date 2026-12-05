import OMAStatements.S_mo_232546
import Mathlib

open Set Metric

open OMA.S_mo_232546 in
theorem OMA.ball_convex {M : Type*} [MetricSpace M] (h : CATZero (M := M)) (c : M) (D : ℝ) :
    GeodesicallyConvex (closedBall c D) := by
  intro x y z hx hy hz
  rw [mem_closedBall] at hx hy ⊢
  have hxz0 : 0 ≤ dist x z := dist_nonneg
  have hzy0 : 0 ≤ dist z y := dist_nonneg
  rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with h0 | hpos
  · have hz0 : dist x z = 0 := by linarith
    rw [← dist_eq_zero.1 hz0]
    exact hx
  · have hne : dist x y ≠ 0 := ne_of_gt hpos
    have hxz : dist x z = dist x z / dist x y * dist x y := by field_simp
    have hzy : dist z y = (1 - dist x z / dist x y) * dist x y := by
      field_simp
      linarith
    have ht0 : 0 ≤ dist x z / dist x y := div_nonneg dist_nonneg dist_nonneg
    have ht1 : dist x z / dist x y ≤ 1 := by
      rw [div_le_one hpos]
      linarith
    have hin := h.2 x y z c _ ht0 ht1 hxz hzy
    have hD : 0 ≤ D := le_trans dist_nonneg hx
    have h1 : dist x c ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ dist_nonneg hx 2
    have h2 : dist y c ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ dist_nonneg hy 2
    have h3 : dist z c ^ 2 ≤ D ^ 2 := by
      have a1 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 ht1)
      have a2 := mul_le_mul_of_nonneg_left h2 ht0
      have a3 := mul_nonneg (mul_nonneg ht0 (sub_nonneg.2 ht1)) (sq_nonneg (dist x y))
      linarith
    by_contra hlt
    rw [not_le] at hlt
    have hzc : 0 ≤ dist z c := dist_nonneg
    nlinarith

open OMA.S_mo_232546 in
theorem OMA.solution : type_of% @OMA.S_mo_232546.main := by
  intro M _ _ hcat S
  have hsub : S ⊆ geodesicHull S := by
    intro x hx K hK
    exact hK.1 hx
  apply le_antisymm _ (ediam_mono hsub)
  by_cases htop : ediam S = ⊤
  · rw [htop]
    exact le_top
  · have hhull : ∀ c : M, S ⊆ closedBall c (diam S) →
        geodesicHull S ⊆ closedBall c (diam S) := by
      intro c hc x hx
      exact Set.mem_sInter.1 hx _ ⟨hc, OMA.ball_convex hcat c _⟩
    have h1 : ∀ s ∈ S, ∀ x ∈ geodesicHull S, dist x s ≤ diam S := by
      intro s hs x hx
      exact mem_closedBall.1
        (hhull s (fun y hy => mem_closedBall.2 (dist_le_diam_of_mem' htop hy hs)) hx)
    have h2 : ∀ x ∈ geodesicHull S, ∀ y ∈ geodesicHull S, dist y x ≤ diam S := by
      intro x hx y hy
      exact mem_closedBall.1
        (hhull x (fun s hs => mem_closedBall.2 (by rw [dist_comm]; exact h1 s hs x hx)) hy)
    apply ediam_le
    intro x hx y hy
    rw [edist_dist]
    calc ENNReal.ofReal (dist x y) ≤ ENNReal.ofReal (diam S) :=
          ENNReal.ofReal_le_ofReal (h2 y hy x hx)
      _ = ediam S := by rw [diam, ENNReal.ofReal_toReal htop]
