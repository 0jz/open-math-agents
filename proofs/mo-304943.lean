import OMAStatements.S_mo_304943
import Mathlib

namespace OMA.W265

theorem sqrt_sub_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  apply Real.abs_le_sqrt
  have hs := Real.sqrt_nonneg a
  have ht := Real.sqrt_nonneg b
  have h1 : a = Real.sqrt a ^ 2 := (Real.sq_sqrt ha).symm
  have h2 : b = Real.sqrt b ^ 2 := (Real.sq_sqrt hb).symm
  rcases le_total (Real.sqrt b) (Real.sqrt a) with h | h
  · have : (Real.sqrt a - Real.sqrt b) ^ 2 ≤ a - b := by nlinarith
    exact this.trans (le_abs_self _)
  · have : (Real.sqrt a - Real.sqrt b) ^ 2 ≤ -(a - b) := by nlinarith
    exact this.trans (neg_le_abs _)

noncomputable def f0 (x : ℝ) : ℝ := Real.sqrt (min |x| 1)

theorem f0_holder (x y : ℝ) : |f0 x - f0 y| ≤ Real.sqrt |x - y| := by
  unfold f0
  refine (sqrt_sub_le _ _ (le_min (abs_nonneg _) zero_le_one) (le_min (abs_nonneg _) zero_le_one)).trans ?_
  apply Real.sqrt_le_sqrt
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  simp only [sub_self, abs_zero]
  exact max_le (abs_abs_sub_abs_le_abs_sub x y) (abs_nonneg _)

theorem f0_cont : Continuous f0 := by
  unfold f0
  fun_prop

theorem zero_diff {s : Set ℝ} (f : ℝ → ℝ) (x y : ℝ) :
    ‖iteratedFDerivWithin ℝ 0 f s x - iteratedFDerivWithin ℝ 0 f s y‖ = ‖f x - f y‖ := by
  rw [iteratedFDerivWithin_zero_eq_comp]
  simp only [Function.comp]
  rw [← map_sub, LinearIsometryEquiv.norm_map]

theorem zero_diff2 {s : Set ℝ} (f g : ℝ → ℝ) (x y : ℝ) :
    ‖(iteratedFDerivWithin ℝ 0 f s x - iteratedFDerivWithin ℝ 0 g s x) -
      (iteratedFDerivWithin ℝ 0 f s y - iteratedFDerivWithin ℝ 0 g s y)‖
      = ‖(f x - g x) - (f y - g y)‖ := by
  rw [iteratedFDerivWithin_zero_eq_comp, iteratedFDerivWithin_zero_eq_comp]
  simp only [Function.comp]
  rw [← map_sub, ← map_sub, ← map_sub, LinearIsometryEquiv.norm_map]

end OMA.W265

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_304943.main) := by
  intro h
  have reg : OMA.S_mo_304943.RegularDomain (0 + 1) (1 / 2 : ℝ) (Set.univ : Set ℝ) := by
    refine ⟨isOpen_univ, isConnected_univ, ?_⟩
    intro x hx
    rw [frontier_univ] at hx
    exact absurd hx (Set.notMem_empty x)
  have bz : OMA.S_mo_304943.BoundaryZeroHolder 0 (1 / 2 : ℝ) (Set.univ : Set ℝ) OMA.W265.f0 := by
    refine ⟨?_, ⟨1, zero_le_one, ?_⟩, ⟨1, zero_le_one, ?_⟩, ?_⟩
    · exact (contDiff_zero.2 OMA.W265.f0_cont).contDiffOn
    · intro j hj x _
      obtain rfl : j = 0 := Nat.le_zero.1 hj
      rw [norm_iteratedFDerivWithin_zero]
      unfold OMA.W265.f0
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      calc Real.sqrt (min |x| 1) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (min_le_right _ _)
        _ = 1 := Real.sqrt_one
    · intro x _ y _
      rw [OMA.W265.zero_diff, Real.norm_eq_abs, one_mul, ← Real.sqrt_eq_rpow, Real.dist_eq]
      exact OMA.W265.f0_holder x y
    · intro x hx
      rw [frontier_univ] at hx
      exact absurd hx (Set.notMem_empty x)
  obtain ⟨g, hg, hc⟩ := h ℝ 0 (1 / 2) Set.univ (by norm_num) (by norm_num) reg OMA.W265.f0 bz
    (1 / 2) (by norm_num)
  have hg1 : ContDiffOn ℝ ((0 + 1 : ℕ) : WithTop ℕ∞) g (closure Set.univ) := hg.1
  rw [closure_univ, contDiffOn_univ] at hg1
  have hd : DifferentiableAt ℝ g 0 := (hg1.differentiable (by norm_num)).differentiableAt
  have hO := hd.hasDerivAt.isBigO_sub
  obtain ⟨c, hc'⟩ := hO.bound
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hc'
  set s : ℝ := min (1 / 2) (min ε (1 / (2 * |c| + 2))) with hs
  have hcpos : (0 : ℝ) < 2 * |c| + 2 := by positivity
  have hs0 : 0 < s := lt_min (by norm_num) (lt_min hε (by positivity))
  have hs1 : s ≤ 1 / 2 := min_le_left _ _
  have hs2 : s ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  have hs3 : s ≤ 1 / (2 * |c| + 2) := (min_le_right _ _).trans (min_le_right _ _)
  have hx : dist (s ^ 2) (0 : ℝ) < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg s)]
    nlinarith
  have hb := hball hx
  have hcl := hc.2 (s ^ 2) (by simp) 0 (by simp)
  rw [OMA.W265.zero_diff2, Real.norm_eq_abs, ← Real.sqrt_eq_rpow, Real.dist_eq, sub_zero,
    abs_of_nonneg (sq_nonneg s), Real.sqrt_sq hs0.le] at hcl
  have hf0 : OMA.W265.f0 0 = 0 := by simp [OMA.W265.f0]
  have hfs : OMA.W265.f0 (s ^ 2) = s := by
    unfold OMA.W265.f0
    rw [abs_of_nonneg (sq_nonneg s), min_eq_left (by nlinarith), Real.sqrt_sq hs0.le]
  rw [hf0, hfs] at hcl
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg (sq_nonneg s)] at hb
  have h1 := (abs_le.1 hcl).2
  have h2 := (abs_le.1 hb).2
  have h3 : c ≤ |c| := le_abs_self c
  have h4 : s * (2 * |c| + 2) ≤ 1 := by
    rw [le_div_iff₀ hcpos] at hs3
    exact hs3
  have h5 : s ≤ 2 * (c * s ^ 2) := by linarith
  have h6 : c * s ^ 2 ≤ |c| * s ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg s)
  nlinarith [mul_pos hs0 hs0, abs_nonneg c]
