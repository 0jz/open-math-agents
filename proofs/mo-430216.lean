import OMAStatements.S_mo_430216
import Mathlib

open scoped InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_430216.main := by
  intro E _ _ _ R k r hsym hk hsec U V Vpp hU hV hVpp
  refine ⟨by rw [hVpp, norm_neg], ?_⟩
  have hB : ∀ a b : E, ⟪R a U U, b⟫_ℝ = ⟪R b U U, a⟫_ℝ := by
    intro a b
    rw [hsym.2.2.1 a U U b, hsym.1 U b a, inner_neg_left,
      hsym.2.1 b U a U, neg_neg]
  have hup : ∀ a : E, ⟪R a U U, a⟫_ℝ ≤ k * ‖U‖ ^ 2 * ‖a‖ ^ 2 := by
    intro a
    have h1 := (hsec a U).2
    have h2 : 0 ≤ k * ⟪a, U⟫_ℝ ^ 2 := mul_nonneg hk (sq_nonneg _)
    nlinarith
  have hpos : ∀ a : E, 0 ≤ ⟪R a U U, a⟫_ℝ := fun a => (hsec a U).1
  set w := R V U U with hw
  have hr : 0 < r := lt_of_le_of_lt (norm_nonneg _) hU
  by_cases hw0 : w = 0
  · rw [hw0, norm_zero]; positivity
  by_cases hV0 : V = 0
  · exfalso; apply hw0; rw [hw, hV0]; simp
  have hwp : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hVp : 0 < ‖V‖ := norm_pos_iff.mpr hV0
  have hlin : ∀ (c d : ℝ) (a b : E), R (c • a - d • b) U U = c • R a U U - d • R b U U := by
    intro c d a b
    simp [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply]
  have key := hpos (‖w‖ • V - ‖V‖ • w)
  rw [hlin] at key
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real] at key
  have e1 : ⟪R w U U, V⟫_ℝ = ⟪w, w⟫_ℝ := by rw [← hB V w]
  have e2 : ⟪w, w⟫_ℝ = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w
  rw [e1, e2] at key
  have uV := hup V
  have uw := hup w
  have hUr : ‖U‖ ^ 2 ≤ r ^ 2 := by
    have := norm_nonneg U
    nlinarith
  -- key: 0 ≤ |w|^2 B(V,V) - 2 |w||V||w|^2 + |V|^2 B(w,w)
  have main1 : ‖w‖ * ‖V‖ * (2 * ‖w‖ ^ 2) ≤ ‖w‖ * ‖V‖ * (2 * (k * ‖U‖ ^ 2 * ‖V‖ * ‖w‖)) := by
    have a1 : ‖w‖ * (‖w‖ * ⟪R V U U, V⟫_ℝ) ≤ ‖w‖ * (‖w‖ * (k * ‖U‖ ^ 2 * ‖V‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left uV hwp.le) hwp.le
    have a2 : ‖V‖ * (‖V‖ * ⟪R w U U, w⟫_ℝ) ≤ ‖V‖ * (‖V‖ * (k * ‖U‖ ^ 2 * ‖w‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left uw hVp.le) hVp.le
    nlinarith
  have main2 : ‖w‖ ≤ k * ‖U‖ ^ 2 * ‖V‖ := by
    have h := le_of_mul_le_mul_left main1 (mul_pos hwp hVp)
    nlinarith
  have hk2 : 0 ≤ k * ‖U‖ ^ 2 := by positivity
  calc ‖w‖ ≤ k * ‖U‖ ^ 2 * ‖V‖ := main2
    _ ≤ k * ‖U‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left hV.le hk2
    _ ≤ k * r ^ 2 := by nlinarith
