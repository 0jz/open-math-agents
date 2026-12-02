import OMAStatements.S_mo_130998
import Mathlib
open Metric Set Filter
open scoped Topology
private lemma dsDiff {g : ℂ → ℂ} {s : Set ℂ} (hs : IsOpen s) (hg : DifferentiableOn ℂ g s) (z : ℂ) (hz : z ∈ s) : DifferentiableOn ℂ (dslope g z) s := by
  exact (Complex.differentiableOn_dslope (hs.mem_nhds hz)).2 hg
private lemma boundQ {g : ℂ → ℂ} {z : ℂ} {r M : ℝ} (hr : 0 < r) (hg : DifferentiableOn ℂ (dslope g z) (closedBall z r)) (hb : ∀ w ∈ closedBall z r, ‖g w‖ ≤ M) {w : ℂ} (hw : w ∈ closedBall z r) : ‖dslope g z w‖ ≤ (M+M)/r := by
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (Metric.isBounded_ball (x := z) (r := r))
  · apply DifferentiableOn.diffContOnCl
    rwa [closure_ball z hr.ne']
  · rw [frontier_ball z hr.ne']
    intro x hx
    have he := Metric.mem_sphere.mp hx
    have hn : x ≠ z := by intro h; simp [h] at he; linarith
    rw [dslope_of_ne _ hn, slope_def_field, norm_div, ← dist_eq_norm x z, he]
    exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add (hb x (mem_closedBall.mpr he.le)) (hb z (mem_closedBall_self hr.le)))) hr.le
  · rwa [closure_ball z hr.ne']
theorem OMA.solution : type_of% @OMA.S_mo_130998.main := by
  intro F hf h z hz
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_ball.mem_nhds hz)
  let K := ((1:ℝ)+1)/r
  let L := (K+K)/r
  have hL : 0 < L := by dsimp [L,K]; positivity
  suffices hc : Cauchy (map (slope F z) (𝓝[≠] z)) by
    obtain ⟨d, hd⟩ := cauchy_map_iff_exists_tendsto.mp hc
    exact (hasDerivAt_iff_tendsto_slope.mpr hd).differentiableAt.differentiableWithinAt
  rw [Metric.cauchy_iff]
  refine ⟨inferInstance, ?_⟩
  intro e he
  let t := ball z (min r (e/(2*L))) ∩ ({z}ᶜ : Set ℂ)
  have ht : t ∈ 𝓝[≠] z := inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (lt_min hr (by positivity)))) self_mem_nhdsWithin
  refine ⟨slope F z '' t, image_mem_map ht, ?_⟩
  rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
  have aux : ∀ x ∈ t, x ∈ closedBall z r ∧ x ≠ z ∧ dist x z * L < e/2 := by
    intro x hx
    obtain ⟨a,b⟩ := hx
    obtain ⟨c,d⟩ := lt_min_iff.mp (mem_ball.mp a)
    exact ⟨mem_closedBall.mpr c.le,b, by apply (lt_div_iff₀ hL).mp; convert d using 1 <;> ring⟩
  obtain ⟨cu,nu,du⟩ := aux u hu
  obtain ⟨cv,nv,dv⟩ := aux v hv
  obtain ⟨g,hg,hb,gz,gu,gv⟩ := h z hz u (hsub cu) v (hsub cv)
  have d1 := dsDiff isOpen_ball hg z hz
  have d2 := dsDiff isOpen_ball d1 z hz
  have b1 : ∀ x ∈ closedBall z r, ‖dslope g z x‖ ≤ K := fun x hx => boundQ hr (d1.mono hsub) (fun y hy => (mem_ball_zero_iff.mp (hb (hsub hy))).le) hx
  have est : ∀ x ∈ closedBall z r, x ≠ z → dist (slope g z x) (dslope g z z) ≤ dist x z * L := by
    intro x hx hn
    have B := boundQ hr (d2.mono hsub) b1 hx
    rw [dslope_of_ne _ hn, slope_def_field, norm_div, div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hn)), dslope_of_ne _ hn] at B
    simpa [dist_eq_norm,mul_comm,L] using B
  have E := dist_triangle_right (slope g z u) (slope g z v) (dslope g z z)
  have A := est u cu nu
  have B := est v cv nv
  have C : dist (slope g z u) (slope g z v) < e := by linarith
  simpa [slope_def_field,gz,gu,gv] using C
