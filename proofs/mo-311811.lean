import OMAStatements.S_mo_311811
import Mathlib

namespace OMA.W270

open MeasureTheory OMA.S_mo_311811
open scoped RealInnerProductSpace

theorem aux311 (n : ℕ) (u v : SobolevFunction n) (hv : IsWeaklyHarmonic v)
    (hb : HasBoundaryData v u) :
    (∫ x, ‖v.weakGrad x‖ ^ 2 ∂ballMeasure n) ≤
      (∫ x, ‖u.weakGrad x - meanGrad u‖ ^ 2 ∂ballMeasure n) := by
  have hcl : ∀ p ∈ closure (testPairs n), (inner ℝ v.weakGrad p.2) = 0 := by
    have hclosed : IsClosed {p : Lp ℝ 2 (ballMeasure n) × Lp (Ambient n) 2 (ballMeasure n) |
        inner ℝ v.weakGrad p.2 = 0} :=
      isClosed_eq (continuous_const.inner continuous_snd) continuous_const
    intro p hp
    refine closure_minimal ?_ hclosed hp
    rintro p ⟨φ, hφ, -, h2⟩
    show inner ℝ v.weakGrad p.2 = 0
    rw [L2.inner_def, ← hv φ hφ]
    refine integral_congr_ae ?_
    filter_upwards [h2] with x hx
    rw [hx]
  have h0 := hcl _ hb
  simp only at h0
  set w := u.weakGrad - affineGrad u with hw
  have hnorm : ‖v.weakGrad‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    have : ‖w‖ ^ 2 = ‖v.weakGrad‖ ^ 2 + ‖w - v.weakGrad‖ ^ 2 := by
      have e : w = v.weakGrad + (w - v.weakGrad) := by abel
      conv_lhs => rw [e]
      rw [norm_add_sq_real, h0]; ring
    nlinarith [sq_nonneg ‖w - v.weakGrad‖]
  have e1 : ∫ x, ‖v.weakGrad x‖ ^ 2 ∂ballMeasure n = ‖v.weakGrad‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp [real_inner_self_eq_norm_sq]
  have e2 : ∫ x, ‖u.weakGrad x - meanGrad u‖ ^ 2 ∂ballMeasure n = ‖w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub u.weakGrad (affineGrad u),
      MemLp.coeFn_toLp (memLp_const (μ := ballMeasure n) (p := 2) (meanGrad u))] with x h1 h2
    rw [real_inner_self_eq_norm_sq, hw, h1]
    simp only [Pi.sub_apply, affineGrad]
    rw [h2]
  rw [e1, e2]; exact hnorm

end OMA.W270

theorem OMA.solution : type_of% @OMA.S_mo_311811.main :=
  fun n u v hv hb => OMA.W270.aux311 n u v hv hb
