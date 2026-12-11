import OMAStatements.S_mo_130998
import Mathlib

open Metric Set Filter Topology in
theorem OMA.aux130998_bound (z0 : ℂ) (r : ℝ) (hr : 0 < r)
    (hsub : closedBall z0 r ⊆ ball (0 : ℂ) 1)
    (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g (ball 0 1)) (hgm : MapsTo g (ball 0 1) (ball 0 1))
    (u v : ℂ) (hu : u ∈ ball z0 (r / 2)) (hv : v ∈ ball z0 (r / 2)) :
    ‖dslope g z0 u - dslope g z0 v‖ ≤ 8 / r ^ 2 * ‖u - v‖ := by
  have hz0 : z0 ∈ ball (0 : ℂ) 1 := hsub (mem_closedBall_self hr.le)
  have hopen : ball (0 : ℂ) 1 ∈ 𝓝 z0 := isOpen_ball.mem_nhds hz0
  set h := dslope g z0 with hh
  have hdh : DifferentiableOn ℂ h (ball 0 1) := (Complex.differentiableOn_dslope hopen).2 hg
  have hfront : frontier (ball z0 r) = sphere z0 r := frontier_ball z0 hr.ne'
  have hclos : closure (ball z0 r) = closedBall z0 r := closure_ball z0 hr.ne'
  have hgb : ∀ w ∈ ball (0 : ℂ) 1, ‖g w‖ < 1 := fun w hw => by
    simpa using hgm hw
  -- Step 1: bound on h
  have h1 : ∀ w ∈ closedBall z0 r, ‖h w‖ ≤ 2 / r := by
    intro w hw
    have hdc : DiffContOnCl ℂ h (ball z0 r) := by
      apply DifferentiableOn.diffContOnCl
      rw [hclos]; exact hdh.mono hsub
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdc ?_ (by rw [hclos]; exact hw)
    intro y hy
    rw [hfront] at hy
    have hyz : y ≠ z0 := by
      intro e; rw [e, mem_sphere, dist_self] at hy; exact hr.ne' hy.symm
    have hyd : ‖y - z0‖ = r := by rw [← dist_eq_norm]; exact hy
    rw [hh, dslope_of_ne _ hyz, slope_def_module, norm_smul, norm_inv, hyd]
    have hy1 : y ∈ ball (0 : ℂ) 1 := hsub (sphere_subset_closedBall hy)
    have : ‖g y - g z0‖ ≤ 2 := by
      calc ‖g y - g z0‖ ≤ ‖g y‖ + ‖g z0‖ := norm_sub_le _ _
        _ ≤ 2 := by linarith [hgb y hy1, hgb z0 hz0]
    rw [inv_mul_eq_div]
    exact div_le_div_of_nonneg_right this hr.le
  -- Step 2
  have hv1 : v ∈ ball (0 : ℂ) 1 := hsub (ball_subset_closedBall (ball_subset_ball (by linarith) hv))
  have hopen2 : ball (0 : ℂ) 1 ∈ 𝓝 v := isOpen_ball.mem_nhds hv1
  set k := dslope h v with hk
  have hdk : DifferentiableOn ℂ k (ball 0 1) := (Complex.differentiableOn_dslope hopen2).2 hdh
  have hvr : v ∈ closedBall z0 r := ball_subset_closedBall (ball_subset_ball (by linarith) hv)
  have hur : u ∈ closedBall z0 r := ball_subset_closedBall (ball_subset_ball (by linarith) hu)
  have h2 : ‖k u‖ ≤ 8 / r ^ 2 := by
    have hdc : DiffContOnCl ℂ k (ball z0 r) := by
      apply DifferentiableOn.diffContOnCl
      rw [hclos]; exact hdk.mono hsub
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdc ?_ (by rw [hclos]; exact hur)
    intro y hy
    rw [hfront] at hy
    have hyd : dist y z0 = r := hy
    have hvd : dist v z0 < r / 2 := hv
    have hyv : r / 2 ≤ ‖y - v‖ := by
      rw [← dist_eq_norm]
      have := dist_triangle y v z0
      linarith
    have hyv' : y ≠ v := by
      intro e; rw [e, sub_self, norm_zero] at hyv; linarith
    rw [hk, dslope_of_ne _ hyv', slope_def_module, norm_smul, norm_inv]
    have hb : ‖h y - h v‖ ≤ 4 / r := by
      calc ‖h y - h v‖ ≤ ‖h y‖ + ‖h v‖ := norm_sub_le _ _
        _ ≤ 2 / r + 2 / r := add_le_add (h1 y (sphere_subset_closedBall hy)) (h1 v hvr)
        _ = 4 / r := by ring
    have hpos : 0 < ‖y - v‖ := by linarith
    rw [inv_mul_eq_div, div_le_iff₀ hpos]
    calc ‖h y - h v‖ ≤ 4 / r := hb
      _ = 8 / r ^ 2 * (r / 2) := by field_simp; ring
      _ ≤ 8 / r ^ 2 * ‖y - v‖ := by gcongr
  have hdiff : h u - h v = (u - v) • k u := by
    rw [hk, sub_smul_dslope]
  rw [hdiff, norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)

open Metric Set Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_130998.main := by
  intro F hFm hF z0 hz0
  have hz0' : ‖z0‖ < 1 := by simpa using hz0
  set r := (1 - ‖z0‖) / 2 with hrdef
  have hr : 0 < r := by rw [hrdef]; linarith
  have hsub : closedBall z0 r ⊆ ball (0 : ℂ) 1 := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    rw [mem_ball, dist_zero_right]
    calc ‖w‖ = ‖(w - z0) + z0‖ := by ring_nf
      _ ≤ ‖w - z0‖ + ‖z0‖ := norm_add_le _ _
      _ < 1 := by rw [hrdef] at hw; linarith
  set C := 8 / r ^ 2 with hC
  have hC0 : 0 ≤ C := by positivity
  have key : ∀ u ∈ ball z0 (r / 2), ∀ v ∈ ball z0 (r / 2), u ≠ z0 → v ≠ z0 →
      ‖slope F z0 u - slope F z0 v‖ ≤ C * ‖u - v‖ := by
    intro u hu v hv hu0 hv0
    have hu1 : u ∈ ball (0 : ℂ) 1 :=
      hsub (ball_subset_closedBall (ball_subset_ball (by linarith) hu))
    have hv1 : v ∈ ball (0 : ℂ) 1 :=
      hsub (ball_subset_closedBall (ball_subset_ball (by linarith) hv))
    obtain ⟨g, hg, hgm, e0, eu, ev⟩ := hF z0 hz0 u hu1 v hv1
    have su : slope F z0 u = dslope g z0 u := by
      rw [dslope_of_ne _ hu0, slope_def_module, slope_def_module, e0, eu]
    have sv : slope F z0 v = dslope g z0 v := by
      rw [dslope_of_ne _ hv0, slope_def_module, slope_def_module, e0, ev]
    rw [su, sv]
    exact OMA.aux130998_bound z0 r hr hsub g hg hgm u v hu hv
  have hcau : Cauchy (map (slope F z0) (𝓝[≠] z0)) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, ?_⟩
    intro ε hε
    set δ := min (r / 2) (ε / (2 * C + 1)) with hδ
    have hδpos : 0 < δ := lt_min (by linarith) (by positivity)
    refine ⟨slope F z0 '' (ball z0 δ \ {z0}), image_mem_map
      (sdiff_mem_nhdsWithin_compl (ball_mem_nhds z0 hδpos) {z0}), ?_⟩
    rintro _ ⟨u, ⟨hu, hu0⟩, rfl⟩ _ ⟨v, ⟨hv, hv0⟩, rfl⟩
    have hu' : u ∈ ball z0 (r / 2) := ball_subset_ball (min_le_left _ _) hu
    have hv' : v ∈ ball z0 (r / 2) := ball_subset_ball (min_le_left _ _) hv
    rw [dist_eq_norm]
    have h := key u hu' v hv' hu0 hv0
    have huv : ‖u - v‖ < 2 * δ := by
      rw [← dist_eq_norm]
      have := dist_triangle_right u v z0
      have a1 : dist u z0 < δ := hu
      have a2 : dist v z0 < δ := hv
      linarith
    have hδε : δ ≤ ε / (2 * C + 1) := min_le_right _ _
    have : C * ‖u - v‖ ≤ C * (2 * δ) := mul_le_mul_of_nonneg_left huv.le hC0
    have h3 : C * (2 * δ) ≤ C * 2 * (ε / (2 * C + 1)) := by nlinarith
    have h4 : C * 2 * (ε / (2 * C + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  obtain ⟨L, hL⟩ := cauchy_map_iff_exists_tendsto.1 hcau
  have hd : HasDerivAt F L z0 := hasDerivAt_iff_tendsto_slope.2 hL
  exact hd.differentiableAt.differentiableWithinAt
