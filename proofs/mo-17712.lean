import OMAStatements.S_mo_17712
import Mathlib

namespace OMA.S_mo_17712

lemma quartic_smul {N : ℕ} (A : Coeff N) (c : ℝ) (x : Fin N → ℝ) :
    quartic A (fun i => c * x i) = c ^ 4 * quartic A x := by
  unfold quartic
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

lemma quartic_eq_sum {N : ℕ} (A : Coeff N) (x : Fin N → ℝ) :
    quartic A x = ∑ i, x i * ∑ j, ∑ k, ∑ l, A i j k l * x j * x k * x l := by
  unfold quartic
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

/-- Homogeneity: a lower bound on the unit sphere gives a global lower bound. -/
lemma quartic_lower {N : ℕ} (A : Coeff N) (m : ℝ)
    (hm : ∀ y : Fin N → ℝ, (∑ i, y i ^ 2) = 1 → m ≤ quartic A y) (x : Fin N → ℝ) :
    m * (∑ i, x i ^ 2) ^ 2 ≤ quartic A x := by
  have hs0 : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rcases hs0.eq_or_lt with h0 | hpos
  · have hx : ∀ i, x i = 0 := by
      intro i
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (x i))).1 h0.symm i
        (Finset.mem_univ i)
      exact pow_eq_zero_iff (two_ne_zero) |>.1 h1
    have hq : quartic A x = 0 := by
      unfold quartic
      simp [hx]
    rw [hq, ← h0]
    simp
  · have hsq : Real.sqrt (∑ i, x i ^ 2) ^ 2 = ∑ i, x i ^ 2 := Real.sq_sqrt hs0
    have hsqpos : 0 < Real.sqrt (∑ i, x i ^ 2) := Real.sqrt_pos.2 hpos
    have hc2 : ((Real.sqrt (∑ i, x i ^ 2))⁻¹) ^ 2 * (∑ i, x i ^ 2) = 1 := by
      rw [inv_pow, hsq]
      field_simp
    have h1 : (∑ i, ((Real.sqrt (∑ i, x i ^ 2))⁻¹ * x i) ^ 2) = 1 := by
      have h1' : (∑ i, ((Real.sqrt (∑ i, x i ^ 2))⁻¹ * x i) ^ 2)
          = ((Real.sqrt (∑ i, x i ^ 2))⁻¹) ^ 2 * (∑ i, x i ^ 2) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [h1', hc2]
    have h2 := hm (fun i => (Real.sqrt (∑ i, x i ^ 2))⁻¹ * x i) h1
    rw [quartic_smul] at h2
    have h3 : m * (∑ i, x i ^ 2) ^ 2
        ≤ ((Real.sqrt (∑ i, x i ^ 2))⁻¹) ^ 4 * quartic A x * (∑ i, x i ^ 2) ^ 2 :=
      mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    have e : ((Real.sqrt (∑ i, x i ^ 2))⁻¹) ^ 4 * quartic A x * (∑ i, x i ^ 2) ^ 2
        = quartic A x * (((Real.sqrt (∑ i, x i ^ 2))⁻¹) ^ 2 * (∑ i, x i ^ 2)) ^ 2 := by ring
    rw [e, hc2] at h3
    simpa using h3

lemma hasDerivAt_lin (u v : ℝ) : HasDerivAt (fun t : ℝ => u + t * v) v 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v).const_add u

lemma hasDerivAt_term (a xi xj xk xl hi hj hk hl : ℝ) :
    HasDerivAt
      (fun t : ℝ => a * (xi + t * hi) * (xj + t * hj) * (xk + t * hk) * (xl + t * hl))
      (a * (hi * xj * xk * xl + xi * hj * xk * xl + xi * xj * hk * xl + xi * xj * xk * hl))
      0 := by
  have h := ((((hasDerivAt_lin xi hi).const_mul a).fun_mul (hasDerivAt_lin xj hj)).fun_mul
    (hasDerivAt_lin xk hk)).fun_mul (hasDerivAt_lin xl hl)
  refine h.congr_deriv ?_
  ring

lemma hasDerivAt_quartic {N : ℕ} (A : Coeff N) (x h : Fin N → ℝ) :
    HasDerivAt (fun t : ℝ => quartic A (fun i => x i + t * h i))
      (∑ i, ∑ j, ∑ k, ∑ l, A i j k l * (h i * x j * x k * x l + x i * h j * x k * x l
        + x i * x j * h k * x l + x i * x j * x k * h l)) 0 := by
  unfold quartic
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
    HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun l _ => ?_
  exact hasDerivAt_term _ _ _ _ _ _ _ _ _

lemma polar_sum {N : ℕ} (A : Coeff N) (hA : TotallySymmetric A) (x h : Fin N → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, A i j k l * (h i * x j * x k * x l + x i * h j * x k * x l
        + x i * x j * h k * x l + x i * x j * x k * h l))
      = 4 * ∑ i, h i * ∑ j, ∑ k, ∑ l, A i j k l * x j * x k * x l := by
  have e1 : (∑ i, ∑ j, ∑ k, ∑ l, A i j k l * (h i * x j * x k * x l))
      = ∑ i, h i * ∑ j, ∑ k, ∑ l, A i j k l * x j * x k * x l := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  have e2 : (∑ i, ∑ j, ∑ k, ∑ l, A i j k l * (x i * h j * x k * x l))
      = ∑ i, h i * ∑ j, ∑ k, ∑ l, A i j k l * x j * x k * x l := by
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [(hA j i k l).1]
    ring
  have e3 : (∑ i, ∑ j, ∑ k, ∑ l, A i j k l * (x i * x j * h k * x l))
      = ∑ i, h i * ∑ j, ∑ k, ∑ l, A i j k l * x j * x k * x l := by
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [(hA j k i l).2.1, (hA j i k l).1]
    ring
  have e4 : (∑ i, ∑ j, ∑ k, ∑ l, A i j k l * (x i * x j * x k * h l))
      = ∑ i, h i * ∑ j, ∑ k, ∑ l, A i j k l * x j * x k * x l := by
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm,
      Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [(hA j k l i).2.2, (hA j k i l).2.1, (hA j i k l).1]
    ring
  simp only [mul_add, Finset.sum_add_distrib]
  rw [e1, e2, e3, e4]
  ring

/-- First-order condition at a global minimiser of `quartic A y - m * |y|^4`. -/
lemma first_order {N : ℕ} (A : Coeff N) (hA : TotallySymmetric A) (m : ℝ) (x : Fin N → ℝ)
    (hx : (∑ i, x i ^ 2) = 1) (hq : quartic A x = m)
    (hlow : ∀ y : Fin N → ℝ, m * (∑ i, y i ^ 2) ^ 2 ≤ quartic A y) (h : Fin N → ℝ) :
    (∑ i, h i * ∑ j, ∑ k, ∑ l, A i j k l * x j * x k * x l) = m * ∑ i, h i * x i := by
  have hmin : IsLocalMin
      (fun t : ℝ => quartic A (fun i => x i + t * h i) - m * (∑ i, (x i + t * h i) ^ 2) ^ 2)
      0 := by
    apply Filter.Eventually.of_forall
    intro t
    have h1 := hlow (fun i => x i + t * h i)
    simp only [zero_mul, add_zero, hx, hq]
    linarith
  have hd2 : HasDerivAt (fun t : ℝ => ∑ i, (x i + t * h i) ^ 2) (∑ i, 2 * (x i * h i)) 0 := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    have h1 := (hasDerivAt_lin (x i) (h i)).fun_pow 2
    refine h1.congr_deriv ?_
    push_cast
    ring
  have hd3 : HasDerivAt (fun t : ℝ => m * (∑ i, (x i + t * h i) ^ 2) ^ 2)
      (m * (2 * (∑ i, 2 * (x i * h i)))) 0 := by
    have h1 := (hd2.fun_pow 2).const_mul m
    refine h1.congr_deriv ?_
    simp [hx]
  have h0 := hmin.hasDerivAt_eq_zero ((hasDerivAt_quartic A x h).sub hd3)
  rw [polar_sum A hA] at h0
  have e : (∑ i, 2 * (x i * h i)) = 2 * ∑ i, h i * x i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e] at h0
  linarith

lemma eigen_of_min {N : ℕ} (A : Coeff N) (hA : TotallySymmetric A) (m : ℝ) (x : Fin N → ℝ)
    (hx : (∑ i, x i ^ 2) = 1) (hq : quartic A x = m)
    (hlow : ∀ y : Fin N → ℝ, m * (∑ i, y i ^ 2) ^ 2 ≤ quartic A y) :
    ∀ i, (∑ j, ∑ k, ∑ l, A i j k l * x j * x k * x l) = m * x i := by
  have h1 := first_order A hA m x hx hq hlow
    (fun i => (∑ j, ∑ k, ∑ l, A i j k l * x j * x k * x l) - m * x i)
  have hs : (∑ i, ((∑ j, ∑ k, ∑ l, A i j k l * x j * x k * x l) - m * x i)
      * ((∑ j, ∑ k, ∑ l, A i j k l * x j * x k * x l) - m * x i)) = 0 := by
    have h2 : (∑ i, ((∑ j, ∑ k, ∑ l, A i j k l * x j * x k * x l) - m * x i)
        * ((∑ j, ∑ k, ∑ l, A i j k l * x j * x k * x l) - m * x i))
        = (∑ i, ((∑ j, ∑ k, ∑ l, A i j k l * x j * x k * x l) - m * x i)
            * ∑ j, ∑ k, ∑ l, A i j k l * x j * x k * x l)
          - m * ∑ i, ((∑ j, ∑ k, ∑ l, A i j k l * x j * x k * x l) - m * x i) * x i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h2]
    linarith
  intro i
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg
    ((∑ j, ∑ k, ∑ l, A i j k l * x j * x k * x l) - m * x i))).1 hs i (Finset.mem_univ i)
  have h4 := mul_self_eq_zero.1 h3
  linarith

end OMA.S_mo_17712

open OMA.S_mo_17712 in
theorem OMA.solution : type_of% @OMA.S_mo_17712.main := by
  intro N A hA
  constructor
  · rintro ⟨b, hb⟩ r ⟨x, hx, he⟩
    have hq : quartic A x = r := by
      rw [quartic_eq_sum]
      simp only [he]
      have h1 : ∑ i, x i * (r * x i) = r * ∑ i, x i ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [h1, hx, mul_one]
    by_contra hr
    have hnr : 0 < -r := by linarith [not_le.1 hr]
    have hfrac : 0 ≤ (|b| + 1) / (-r) := by positivity
    have ht1 : (1 : ℝ) ≤ 1 + (|b| + 1) / (-r) := by linarith
    have ht4 : 1 + (|b| + 1) / (-r) ≤ (1 + (|b| + 1) / (-r)) ^ 4 :=
      le_self_pow₀ ht1 (by norm_num)
    have h1 := hb (fun i => (1 + (|b| + 1) / (-r)) * x i)
    rw [quartic_smul, hq] at h1
    have hr0 : r ≠ 0 := by linarith
    have h2 : (1 + (|b| + 1) / (-r)) * (-r) = -r + (|b| + 1) := by
      field_simp
      ring
    have h3 : (1 + (|b| + 1) / (-r)) * (-r) ≤ (1 + (|b| + 1) / (-r)) ^ 4 * (-r) :=
      mul_le_mul_of_nonneg_right ht4 hnr.le
    have h4 := neg_abs_le b
    linarith
  · intro h
    refine ⟨0, fun x => ?_⟩
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      simp [quartic]
    · have hKc : IsCompact {y : Fin N → ℝ | (∑ i, y i ^ 2) = 1} := by
        have hcl : IsClosed {y : Fin N → ℝ | (∑ i, y i ^ 2) = 1} :=
          isClosed_eq (by fun_prop) continuous_const
        have hsub : {y : Fin N → ℝ | (∑ i, y i ^ 2) = 1} ⊆ Metric.closedBall 0 1 := by
          intro y hy
          have hy' : (∑ i, y i ^ 2) = 1 := hy
          rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
          intro i
          have h1 : y i ^ 2 ≤ 1 := by
            rw [← hy']
            exact Finset.single_le_sum (f := fun i => y i ^ 2) (fun j _ => sq_nonneg (y j))
              (Finset.mem_univ i)
          rw [Real.norm_eq_abs]
          exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
        exact (isCompact_closedBall 0 1).of_isClosed_subset hcl hsub
      have hKne : {y : Fin N → ℝ | (∑ i, y i ^ 2) = 1}.Nonempty := by
        refine ⟨fun i => if i = (⟨0, hN⟩ : Fin N) then 1 else 0, ?_⟩
        show (∑ i : Fin N, (if i = (⟨0, hN⟩ : Fin N) then (1 : ℝ) else 0) ^ 2) = 1
        simp
      have hcont : ContinuousOn (quartic A) {y : Fin N → ℝ | (∑ i, y i ^ 2) = 1} := by
        apply Continuous.continuousOn
        unfold quartic
        fun_prop
      obtain ⟨x0, hx0, hmin⟩ := hKc.exists_isMinOn hKne hcont
      have hx0' : (∑ i, x0 i ^ 2) = 1 := hx0
      have hlow := quartic_lower A (quartic A x0) (fun y hy => hmin hy)
      have heig := eigen_of_min A hA (quartic A x0) x0 hx0' rfl hlow
      have hm : 0 ≤ quartic A x0 := h _ ⟨x0, hx0', heig⟩
      have h1 := hlow x
      have h2 : 0 ≤ quartic A x0 * (∑ i, x i ^ 2) ^ 2 := by positivity
      linarith
