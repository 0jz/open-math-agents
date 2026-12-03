import OMAStatements.S_arxiv_2206_01726
import Mathlib

open scoped RealInnerProductSpace
open Metric
open scoped InnerProductSpace
open FiniteDimensional

private lemma area {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x y : E) (t : ℝ) (hx : x ≠ 0) :
    ∃ s : ℝ, ‖x‖ * ‖y - s • x‖ ≤ ‖x - t • y‖ * ‖y‖ := by
  let s := ⟪x, y⟫_ℝ / ‖x‖ ^ 2
  refine ⟨s, ?_⟩
  have hs : s * ‖x‖ ^ 2 = ⟪x,y⟫_ℝ := div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))
  have hnorm (a b : E) (c : ℝ) : ‖a - c • b‖ ^ 2 = ‖a‖ ^ 2 - 2*c*⟪a,b⟫_ℝ + c^2*‖b‖^2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have he : ‖x‖ ^ 2 * ‖y - s • x‖ ^ 2 = ‖x‖^2 * ‖y‖^2 - ⟪x,y⟫_ℝ^2 := by
    rw [hnorm, real_inner_comm x y]
    dsimp [s] at hs ⊢
    field_simp [norm_ne_zero_iff.mpr hx]
    ring
  have hh : (‖x‖ * ‖y - s • x‖)^2 ≤ (‖x - t • y‖ * ‖y‖)^2 := by
    rw [mul_pow, mul_pow, he, hnorm]
    nlinarith [sq_nonneg (t * ‖y‖^2 - ⟪x,y⟫_ℝ)]
  nlinarith [mul_nonneg (norm_nonneg (x-t • y)) (norm_nonneg y)]

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_01726.main := by
  intro k F u v h
  let A := F ⊔ ℝ ∙ u
  let B := F ⊔ ℝ ∙ v
  have hv : v ∉ A := by
    intro hv
    have he : F ⊔ Submodule.span ℝ {u,v} = A := by
      simp only [Submodule.span_insert]
      change F ⊔ (ℝ ∙ u ⊔ ℝ ∙ v) = A
      rw [← sup_assoc]
      exact sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem v A).mpr hv)
    rw [he] at h
    have hd := Submodule.finrank_sup_add_finrank_inf_eq F (ℝ ∙ u)
    have hl := finrank_span_le_card (R := ℝ) ({u} : Set _)
    simp at hl
    dsimp [A] at h
    omega
  have hp : 0 < infDist v (A : Set _) := by
    apply lt_of_le_of_ne infDist_nonneg
    intro hz
    exact hv ((A.closed_of_finiteDimensional.mem_iff_infDist_zero A.nonempty).mpr hz.symm)
  apply (le_div_iff₀ hp).mpr
  change infDist u (F : Set _) * infDist v (A : Set _) ≤ infDist u (B : Set _) * ‖v‖
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr (fun he => hv (he ▸ A.zero_mem))
  apply (div_le_iff₀ hn).mp
  conv_rhs => rw [Metric.infDist_eq_iInf]
  apply le_ciInf
  intro z
  obtain ⟨w, hw, b, hb, hz⟩ := Submodule.mem_sup.mp z.property
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hb
  rw [dist_eq_norm, ← hz, div_le_iff₀ hn]
  have hwu : infDist u (F : Set _) ≤ ‖u-w‖ := by simpa [dist_eq_norm] using infDist_le_dist_of_mem (x := u) hw
  by_cases hx : u-w = 0
  · rw [hx, norm_zero] at hwu
    exact (mul_nonpos_of_nonpos_of_nonneg hwu hp.le).trans (by positivity)
  obtain ⟨s, hs⟩ := area (u-w) v t hx
  have huA : u ∈ A := (show ℝ ∙ u ≤ A from le_sup_right) (Submodule.mem_span_singleton_self u)
  have hwA : w ∈ A := (show F ≤ A from le_sup_left) hw
  have hm : s • (u-w) ∈ A := A.smul_mem _ (A.sub_mem huA hwA)
  have hh : infDist v (A : Set _) ≤ ‖v-s • (u-w)‖ := by simpa [dist_eq_norm] using infDist_le_dist_of_mem (x := v) hm
  rw [← sub_sub]
  exact (mul_le_mul hwu hh hp.le (norm_nonneg _)).trans hs
