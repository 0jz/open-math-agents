import OMAStatements.S_mo_17712

open scoped BigOperators
open OMA.S_mo_17712

namespace OMA.QuarticProof

variable {N : ℕ}

noncomputable def lengthSq (x : Fin N → ℝ) : ℝ := ∑ i, (x i)^2

lemma lengthSq_nonneg (x : Fin N → ℝ) : 0 ≤ lengthSq x :=
  Finset.sum_nonneg fun i _ => sq_nonneg (x i)

lemma lengthSq_zero {x : Fin N → ℝ} (hx : lengthSq x = 0) : x = 0 := by
  funext i
  have h : (x i)^2 ≤ lengthSq x :=
    Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
  rw [hx] at h
  change x i = 0
  by_contra hn
  exact (not_lt_of_ge h) (sq_pos_of_ne_zero hn)

lemma scale_lengthSq (a : ℝ) (x : Fin N → ℝ) :
    lengthSq (fun i => a * x i) = a^2 * lengthSq x := by
  simp only [lengthSq, Finset.mul_sum, mul_pow]

lemma scale_quartic (Q : Coeff N) (a : ℝ) (x : Fin N → ℝ) :
    quartic Q (fun i => a * x i) = a^4 * quartic Q x := by
  simp only [quartic, Finset.mul_sum]
  iterate 4 (apply Finset.sum_congr rfl; intro _ _)
  ring

lemma compact_unit : IsCompact {x : Fin N → ℝ | lengthSq x = 1} := by
  have hc : Continuous (lengthSq (N := N)) := by
    unfold lengthSq
    fun_prop
  refine (isCompact_closedBall (0 : Fin N → ℝ) 1).of_isClosed_subset
    (isClosed_eq hc continuous_const) ?_
  intro x hx
  change lengthSq x = 1 at hx
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs]
  have h : (x i)^2 ≤ lengthSq x :=
    Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
  rw [hx] at h
  exact (sq_le_one_iff_abs_le_one _).mp h

lemma normalized (x : Fin N → ℝ) (hx : 0 < lengthSq x) :
    lengthSq (fun i => (Real.sqrt (lengthSq x))⁻¹ * x i) = 1 := by
  rw [scale_lengthSq, inv_pow, Real.sq_sqrt hx.le, inv_mul_cancel₀ hx.ne']

lemma global_min (Q : Coeff N) {m : Fin N → ℝ}
    (hm : IsMinOn (quartic Q) {x | lengthSq x = 1} m) (x : Fin N → ℝ) :
    quartic Q m * lengthSq x ^ 2 ≤ quartic Q x := by
  rcases (lengthSq_nonneg x).eq_or_lt with hz | hp
  · rw [lengthSq_zero hz.symm]
    simp [lengthSq, quartic]
  · let r := Real.sqrt (lengthSq x)
    have hr : r ^ 2 = lengthSq x := Real.sq_sqrt hp.le
    have hr4 : r ^ 4 = lengthSq x ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hr]
    have hn : lengthSq (fun i => r⁻¹ * x i) = 1 := normalized x hp
    have h := hm (show (fun i => r⁻¹ * x i) ∈ {x | lengthSq x = 1} from hn)
    change quartic Q m ≤ quartic Q (fun i => r⁻¹ * x i) at h
    rw [scale_quartic, inv_pow, hr4, ← div_eq_inv_mul, le_div_iff₀ (sq_pos_of_pos hp)] at h
    exact h

lemma bounded_nonneg (Q : Coeff N)
    (h : ∃ b : ℝ, ∀ x, b ≤ quartic Q x) (x : Fin N → ℝ) : 0 ≤ quartic Q x := by
  obtain ⟨b, hb⟩ := h
  by_contra! hx
  let u := |b / quartic Q x| + 1
  let a := Real.sqrt (Real.sqrt u)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have ha : a ^ 4 = u := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg u), Real.sq_sqrt hu]
  have hl : b / quartic Q x < u := by
    dsimp [u]
    linarith [le_abs_self (b / quartic Q x)]
  have hh := hb (fun i => a * x i)
  rw [scale_quartic, ha] at hh
  exact (not_lt_of_ge hh) ((div_lt_iff_of_neg hx).mp hl)

noncomputable def four (Q : Coeff N) (a b c d : Fin N → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, Q i j k l * a i * b j * c k * d l

lemma four_rotate (Q : Coeff N) (hQ : TotallySymmetric Q)
    (a b c d : Fin N → ℝ) : four Q a b c d = four Q b c d a := by
  unfold four
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro i _
  have h : Q i j k l = Q j k l i :=
    (hQ i j k l).1.trans ((hQ j i k l).2.1.trans (hQ j k i l).2.2)
  rw [h]
  ring

lemma affine_deriv (m e : ℝ) : HasDerivAt (fun t => m + t * e) e 0 := by
  simpa only [id_eq, one_mul] using (((hasDerivAt_id (0 : ℝ)).mul_const e).const_add m)

lemma length_deriv (m e : Fin N → ℝ) :
    HasDerivAt (fun t => lengthSq (fun j => m j + t * e j)) (∑ j, 2 * m j * e j) 0 := by
  unfold lengthSq
  apply HasDerivAt.fun_sum
  intro j _
  refine ((affine_deriv (m j) (e j)).pow 2).congr_deriv ?_
  simp only [zero_mul, add_zero]
  ring

lemma quartic_deriv (Q : Coeff N) (hQ : TotallySymmetric Q)
    (m e : Fin N → ℝ) :
    HasDerivAt (fun t => quartic Q (fun j => m j + t * e j)) (4 * four Q e m m m) 0 := by
  have h : HasDerivAt (fun t => quartic Q (fun j => m j + t * e j))
      (∑ i, ∑ j, ∑ k, ∑ l, (Q i j k l * e i * m j * m k * m l +
        Q i j k l * m i * e j * m k * m l + Q i j k l * m i * m j * e k * m l +
        Q i j k l * m i * m j * m k * e l)) 0 := by
    unfold quartic
    iterate 4 (apply HasDerivAt.fun_sum; intro _ _)
    rename_i i hi j hj k hk l hl
    refine (((((hasDerivAt_const (0 : ℝ) (Q i j k l)).mul
      (affine_deriv (m i) (e i))).mul (affine_deriv (m j) (e j))).mul
      (affine_deriv (m k) (e k))).mul (affine_deriv (m l) (e l))).congr_deriv ?_
    simp only [Pi.mul_apply, zero_mul, add_zero]
    ring
  refine h.congr_deriv ?_
  simp only [Finset.sum_add_distrib]
  change four Q e m m m + four Q m e m m + four Q m m e m + four Q m m m e = _
  rw [← four_rotate Q hQ m m e m, ← four_rotate Q hQ m m m e,
    ← four_rotate Q hQ e m m m]
  ring

lemma stationary (Q : Coeff N) (hQ : TotallySymmetric Q)
    {m : Fin N → ℝ} (hm : lengthSq m = 1)
    (hmin : ∀ x, quartic Q m * lengthSq x ^ 2 ≤ quartic Q x) (i : Fin N) :
    (∑ j, ∑ k, ∑ l, Q i j k l * m j * m k * m l) = quartic Q m * m i := by
  let e : Fin N → ℝ := fun j => if j = i then 1 else 0
  let v (t : ℝ) : Fin N → ℝ := fun j => m j + t * e j
  have hv : v 0 = m := by funext j; simp [v]
  have hloc : IsLocalMin (fun t => quartic Q (v t) - quartic Q m * lengthSq (v t)^2) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    change quartic Q (v 0) - quartic Q m * lengthSq (v 0)^2 ≤
      quartic Q (v t) - quartic Q m * lengthSq (v t)^2
    rw [hv, hm]
    simpa using sub_nonneg.mpr (hmin (v t))
  have hd := hloc.hasDerivAt_eq_zero ((quartic_deriv Q hQ m e).sub
    (((length_deriv m e).pow 2).const_mul (quartic Q m)))
  change 4 * four Q e m m m - quartic Q m *
    ((2 : ℕ) * lengthSq (v 0) ^ (2 - 1 : ℕ) * (∑ j, 2 * m j * e j)) = 0 at hd
  have h1 : four Q e m m m = ∑ j, ∑ k, ∑ l, Q i j k l * m j * m k * m l := by
    simp [four, e, mul_ite]
  have h2 : (∑ j, 2 * m j * e j) = 2 * m i := by simp [e, mul_ite]
  rw [hv, hm, h1, h2] at hd
  norm_num at hd
  linarith

end OMA.QuarticProof

open OMA.QuarticProof

theorem OMA.solution : type_of% @OMA.S_mo_17712.main := by
  intro N Q hQ
  constructor
  · intro hb r he
    rcases he with ⟨x, hx, he⟩
    have hval : quartic Q x = r := by
      calc
        quartic Q x = ∑ i, x i * (∑ j, ∑ k, ∑ l, Q i j k l * x j * x k * x l) := by
          simp only [quartic, Finset.mul_sum]
          iterate 4 (apply Finset.sum_congr rfl; intro _ _)
          ring
        _ = ∑ i, r * (x i)^2 := by
          apply Finset.sum_congr rfl
          intro i _
          rw [he i]
          ring
        _ = r := by rw [← Finset.mul_sum, hx, mul_one]
    exact hval ▸ bounded_nonneg Q hb x
  · intro he
    refine ⟨0, ?_⟩
    intro x
    by_contra! hx
    have hp : 0 < lengthSq x := by
      rcases (lengthSq_nonneg x).eq_or_lt with hz | h
      · rw [lengthSq_zero hz.symm] at hx
        simp [quartic] at hx
      · exact h
    let r := Real.sqrt (lengthSq x)
    have hn : lengthSq (fun i => r⁻¹ * x i) = 1 := normalized x hp
    have hneg : quartic Q (fun i => r⁻¹ * x i) < 0 := by
      rw [scale_quartic]
      exact mul_neg_of_pos_of_neg (pow_pos (inv_pos.mpr (Real.sqrt_pos.2 hp)) _) hx
    have hc : Continuous (quartic Q) := by
      unfold quartic
      fun_prop
    obtain ⟨m, hm, hmin⟩ := compact_unit.exists_isMinOn ⟨_, hn⟩ hc.continuousOn
    have heig : IsRealUnitEigenvalue Q (quartic Q m) :=
      ⟨m, hm, stationary Q hQ hm (global_min Q hmin)⟩
    exact (not_lt_of_ge (he _ heig))
      ((hmin (show (fun i => r⁻¹ * x i) ∈ {y | lengthSq y = 1} from hn)).trans_lt hneg)
