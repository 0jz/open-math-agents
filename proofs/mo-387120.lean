import OMAStatements.S_mo_387120
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_387120.main := by
  intro E F _ _ _ _ _ _ D A C L M hM a b c K κ hK hκ h1 h2
  have hΛpos : 0 < 1 / κ + |a| * ‖M‖ ^ 2 + |b| + |c| * ‖M‖ ^ 2 := by positivity
  refine ⟨K / (1 / κ + |a| * ‖M‖ ^ 2 + |b| + |c| * ‖M‖ ^ 2), div_pos hK hΛpos, fun h hh => ?_⟩
  have hE := h1 h hh
  have hκE : κ * ‖h‖ ^ 2 ≤ ‖A h‖ ^ 2 + ‖M (M (C h))‖ ^ 2 := h2 h hh
  have e1 : inner ℝ (M (M (A h))) (C h) = inner ℝ (A h) (M (M (C h))) :=
    (hM (M (A h)) (C h)).trans (hM (A h) (M (C h)))
  have e2 : ‖M (A h)‖ ≤ ‖M‖ * ‖A h‖ := M.le_opNorm _
  have e3 : ‖M (M (M (C h)))‖ ≤ ‖M‖ * ‖M (M (C h))‖ := M.le_opNorm _
  have e4 : |inner ℝ (A h) (M (M (C h)))| ≤ ‖A h‖ * ‖M (M (C h))‖ :=
    abs_real_inner_le_norm _ _
  have hp : 0 ≤ ‖M (A h)‖ := norm_nonneg _
  have hq : 0 ≤ ‖M (M (M (C h)))‖ := norm_nonneg _
  have hx : 0 ≤ ‖A h‖ := norm_nonneg _
  have hy : 0 ≤ ‖M (M (C h))‖ := norm_nonneg _
  have hm : 0 ≤ ‖M‖ := norm_nonneg _
  have key : OMA.S_mo_387120.modifiedInner A C M a b c h h ≤
      (1 / κ + |a| * ‖M‖ ^ 2 + |b| + |c| * ‖M‖ ^ 2) * OMA.S_mo_387120.energy A C M h := by
    unfold OMA.S_mo_387120.modifiedInner OMA.S_mo_387120.energy
    rw [e1]
    simp only [real_inner_self_eq_norm_sq]
    generalize inner ℝ (A h) (M (M (C h))) = t at e4 ⊢
    generalize ‖M (A h)‖ = p at e2 hp ⊢
    generalize ‖M (M (M (C h)))‖ = q at e3 hq ⊢
    generalize ‖M (M (C h))‖ = y at e3 e4 hy hκE ⊢
    generalize ‖A h‖ = x at e2 e4 hx hκE ⊢
    generalize ‖M‖ = m at e2 e3 hm ⊢
    generalize ‖h‖ = n at hκE ⊢
    have s1 : n ^ 2 ≤ 1 / κ * (x ^ 2 + y ^ 2) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hκ]
      linarith
    have s2 : a * p ^ 2 ≤ |a| * m ^ 2 * x ^ 2 := by
      have i1 : p ^ 2 ≤ (m * x) ^ 2 := pow_le_pow_left₀ hp e2 2
      have i2 : a * p ^ 2 ≤ |a| * p ^ 2 :=
        mul_le_mul_of_nonneg_right (le_abs_self a) (sq_nonneg p)
      have i3 : |a| * p ^ 2 ≤ |a| * (m * x) ^ 2 :=
        mul_le_mul_of_nonneg_left i1 (abs_nonneg a)
      rw [mul_pow] at i3
      linarith
    have s3 : c * q ^ 2 ≤ |c| * m ^ 2 * y ^ 2 := by
      have i1 : q ^ 2 ≤ (m * y) ^ 2 := pow_le_pow_left₀ hq e3 2
      have i2 : c * q ^ 2 ≤ |c| * q ^ 2 :=
        mul_le_mul_of_nonneg_right (le_abs_self c) (sq_nonneg q)
      have i3 : |c| * q ^ 2 ≤ |c| * (m * y) ^ 2 :=
        mul_le_mul_of_nonneg_left i1 (abs_nonneg c)
      rw [mul_pow] at i3
      linarith
    have s4 : -(b * (t + t)) ≤ |b| * (x ^ 2 + y ^ 2) := by
      have hxy : 2 * (x * y) ≤ x ^ 2 + y ^ 2 := by nlinarith [sq_nonneg (x - y)]
      have i1 : -(b * (t + t)) ≤ |b| * (2 * |t|) := by
        have i0 := neg_le_abs (b * (2 * t))
        rw [abs_mul, abs_mul, abs_two] at i0
        linarith
      have i2 : |b| * (2 * |t|) ≤ |b| * (x ^ 2 + y ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg b)
      linarith
    have n1 : 0 ≤ |a| * m ^ 2 * y ^ 2 := by positivity
    have n2 : 0 ≤ |c| * m ^ 2 * x ^ 2 := by positivity
    have expand : (1 / κ + |a| * m ^ 2 + |b| + |c| * m ^ 2) * (x ^ 2 + y ^ 2) =
        1 / κ * (x ^ 2 + y ^ 2) + |a| * m ^ 2 * x ^ 2 + |a| * m ^ 2 * y ^ 2 +
          |b| * (x ^ 2 + y ^ 2) + |c| * m ^ 2 * x ^ 2 + |c| * m ^ 2 * y ^ 2 := by ring
    rw [expand]
    linarith
  calc K / (1 / κ + |a| * ‖M‖ ^ 2 + |b| + |c| * ‖M‖ ^ 2) *
        OMA.S_mo_387120.modifiedInner A C M a b c h h
      ≤ K / (1 / κ + |a| * ‖M‖ ^ 2 + |b| + |c| * ‖M‖ ^ 2) *
        ((1 / κ + |a| * ‖M‖ ^ 2 + |b| + |c| * ‖M‖ ^ 2) * OMA.S_mo_387120.energy A C M h) :=
        mul_le_mul_of_nonneg_left key (div_pos hK hΛpos).le
    _ = K * OMA.S_mo_387120.energy A C M h := by
        rw [← mul_assoc, div_mul_cancel₀ K hΛpos.ne']
    _ ≤ _ := hE
