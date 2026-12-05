import OMAStatements.S_mo_258539
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_258539.main := by
  intro M _ μ K hK x n c hc V A hV hA
  have key : ∀ i, inner ℝ (V i 0) (V i 0) + inner ℝ (K x) (A i) = 0 := by
    intro i
    have hnorm : ∀ r, ‖K (c i r)‖ = ‖K x‖ := by
      intro r
      obtain ⟨s, h, e⟩ := hK x (c i r)
      rw [e, Lp.norm_compMeasurePreserving]
    have hzero : ∀ t, inner ℝ (K (c i t)) (V i t) = 0 := by
      intro t
      have h1 : HasDerivAt (fun r => inner ℝ (K (c i r)) (K (c i r)))
          (inner ℝ (K (c i t)) (V i t) + inner ℝ (V i t) (K (c i t))) t :=
        (hV i t).inner ℝ (hV i t)
      have h2 : (fun r => inner ℝ (K (c i r)) (K (c i r))) = fun _ => ‖K x‖ ^ 2 := by
        funext r
        rw [real_inner_self_eq_norm_sq, hnorm]
      rw [h2] at h1
      have h3 := h1.unique (hasDerivAt_const t _)
      rw [real_inner_comm (K (c i t)) (V i t)] at h3
      linarith
    have h4 : HasDerivAt (fun r => inner ℝ (K (c i r)) (V i r))
        (inner ℝ (K (c i 0)) (A i) + inner ℝ (V i 0) (V i 0)) 0 :=
      (hV i 0).inner ℝ (hA i)
    have h5 : (fun r => inner ℝ (K (c i r)) (V i r)) = fun _ => (0 : ℝ) := funext hzero
    rw [h5] at h4
    have h6 := h4.unique (hasDerivAt_const 0 _)
    rw [hc i] at h6
    linarith
  have hint1 : ∀ i, Integrable (fun y => (V i 0 y) ^ 2) μ := by
    intro i
    have h := L2.integrable_inner (𝕜 := ℝ) (V i 0) (V i 0)
    refine h.congr (Filter.Eventually.of_forall fun y => ?_)
    simp [sq]
  have hint2 : ∀ i, Integrable (fun y => K x y * A i y) μ := by
    intro i
    have h := L2.integrable_inner (𝕜 := ℝ) (K x) (A i)
    refine h.congr (Filter.Eventually.of_forall fun y => ?_)
    simp [mul_comm]
  have e1 : ∀ i, ∫ y, (V i 0 y) ^ 2 ∂μ = inner ℝ (V i 0) (V i 0) := by
    intro i
    rw [L2.inner_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp [sq]
  have e2 : ∀ i, ∫ y, K x y * A i y ∂μ = inner ℝ (K x) (A i) := by
    intro i
    rw [L2.inner_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp [mul_comm]
  rw [integral_finsetSum _ (fun i _ => hint1 i)]
  have e3 : (fun y => K x y * (-(∑ i, A i y))) = fun y => ∑ i, -(K x y * A i y) := by
    funext y
    rw [mul_neg, Finset.mul_sum, Finset.sum_neg_distrib]
  have hint3 : ∀ i, Integrable (fun y => -(K x y * A i y)) μ := fun i => (hint2 i).neg
  rw [e3, integral_finsetSum _ (fun i _ => hint3 i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_neg, e1, e2]
  linarith [key i]
