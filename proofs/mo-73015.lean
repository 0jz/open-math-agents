import OMAStatements.S_mo_73015
import Mathlib

namespace OMA.S_mo_73015_Proof

open MeasureTheory Set

private lemma taylorWithinEval_two_eq {g : ℝ → ℝ} (hg : ContDiff ℝ ⊤ g) {m x : ℝ} (hmx : m ≠ x) :
    taylorWithinEval g 2 (uIcc m x) m x = OMA.S_mo_73015.quadraticTaylor g m x := by
  have hu : UniqueDiffOn ℝ (uIcc m x) := uniqueDiffOn_uIcc hmx
  have hm : m ∈ uIcc m x := left_mem_uIcc
  have hiter : ∀ k : ℕ, iteratedDerivWithin k g (uIcc m x) m = iteratedDeriv k g m := by
    intro k
    rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedFDerivWithin_eq_iteratedFDeriv hu (hg.contDiffAt.of_le le_top) hm]
  rw [taylor_within_apply]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    hiter, iteratedDeriv_zero, iteratedDeriv_one, Nat.factorial, Nat.cast_one,
    Nat.cast_mul, smul_eq_mul, pow_zero, pow_one, inv_one, one_mul,
    OMA.S_mo_73015.quadraticTaylor]
  ring

private lemma pointwise_taylor_bound {g : ℝ → ℝ} (hg : ContDiff ℝ ⊤ g) {m x M : ℝ}
    (hM : ∀ t ∈ uIcc m x, |iteratedDeriv 3 g t| ≤ M) :
    |g x - OMA.S_mo_73015.quadraticTaylor g m x| ≤ M / 6 * |x - m| ^ 3 := by
  by_cases hmx : m = x
  · subst hmx
    simp [OMA.S_mo_73015.quadraticTaylor]
  · have hg3 : ContDiffOn ℝ ((2 : ℕ) + 1 : ℕ) g (uIcc m x) :=
      (hg.of_le le_top).contDiffOn
    obtain ⟨ξ, hξ_mem, hrem⟩ :=
      taylor_mean_remainder_lagrange_iteratedDeriv hmx hg3
    rw [taylorWithinEval_two_eq hg hmx] at hrem
    rw [hrem]
    have hξ_uIcc : ξ ∈ uIcc m x := Ioo_subset_Icc_self hξ_mem
    have hξ_bound : |iteratedDeriv 3 g ξ| ≤ M := hM ξ hξ_uIcc
    have hfact : (((2 + 1 : ℕ).factorial : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [hfact, abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    have hmul : |iteratedDeriv 3 g ξ| * |x - m| ^ 3 ≤ M * |x - m| ^ 3 :=
      mul_le_mul_of_nonneg_right hξ_bound (pow_nonneg (abs_nonneg _) 3)
    linarith

private lemma memLp_sub_const_three {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 3 μ) (m : ℝ) :
    MemLp (fun ω => X ω - m) 3 μ :=
  hX.sub (memLp_const m)

private lemma integrable_abs_cube {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 3 μ) (m : ℝ) :
    Integrable (fun ω => |X ω - m| ^ 3) μ := by
  have hY : MemLp (fun ω => X ω - m) 3 μ := memLp_sub_const_three μ hX m
  have hnorm : Integrable (fun ω => ‖X ω - m‖ ^ (3 : ℝ)) μ :=
    hY.integrable_norm_rpow (by norm_num) (by norm_num)
  simpa [Real.norm_eq_abs, Real.rpow_natCast] using hnorm

private lemma integrable_quadraticTaylor {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 3 μ) (g : ℝ → ℝ) (m : ℝ) :
    Integrable (fun ω => OMA.S_mo_73015.quadraticTaylor g m (X ω)) μ := by
  have hY3 : MemLp (fun ω => X ω - m) 3 μ := memLp_sub_const_three μ hX m
  have hY1 : Integrable (fun ω => X ω - m) μ :=
    (hY3.mono_exponent (by norm_num : (1 : ENNReal) ≤ 3)).integrable le_rfl
  have hY2 : MemLp (fun ω => X ω - m) 2 μ :=
    hY3.mono_exponent (by norm_num : (2 : ENNReal) ≤ 3)
  have hsq : Integrable (fun ω => (X ω - m) ^ 2) μ := by
    have hnorm : Integrable (fun ω => ‖X ω - m‖ ^ (2 : ℝ)) μ :=
      hY2.integrable_norm_rpow (by norm_num) (by norm_num)
    simpa [Real.norm_eq_abs, Real.rpow_natCast, sq_abs] using hnorm
  unfold OMA.S_mo_73015.quadraticTaylor
  exact ((integrable_const (g m)).add (hY1.const_mul (deriv g m))).add
    (hsq.const_mul (iteratedDeriv 2 g m / 2))

end OMA.S_mo_73015_Proof

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_73015.main := by
  intro Ω _ μ _ X hX g hg M hM
  dsimp only
  set m : ℝ := ∫ z, X z ∂μ
  have hbound_ae : ∀ᵐ ω ∂μ,
      |g (X ω) - OMA.S_mo_73015.quadraticTaylor g m (X ω)| ≤ M / 6 * |X ω - m| ^ 3 :=
    hM.mono fun ω hω => OMA.S_mo_73015_Proof.pointwise_taylor_bound hg hω
  have hcube : Integrable (fun ω => |X ω - m| ^ 3) μ :=
    OMA.S_mo_73015_Proof.integrable_abs_cube μ hX m
  have hquad : Integrable (fun ω => OMA.S_mo_73015.quadraticTaylor g m (X ω)) μ :=
    OMA.S_mo_73015_Proof.integrable_quadraticTaylor μ hX g m
  have hgX_meas : AEStronglyMeasurable (fun ω => g (X ω)) μ :=
    hg.continuous.comp_aestronglyMeasurable hX.aestronglyMeasurable
  have hdiff_int : Integrable (fun ω => g (X ω) - OMA.S_mo_73015.quadraticTaylor g m (X ω)) μ :=
    (hcube.const_mul (M / 6)).mono' (hgX_meas.sub hquad.aestronglyMeasurable) (by
      filter_upwards [hbound_ae] with ω hω
      simpa [Real.norm_eq_abs] using hω)
  have hgX_int : Integrable (fun ω => g (X ω)) μ := by
    have hEq : (fun ω => g (X ω)) =
        fun ω => (g (X ω) - OMA.S_mo_73015.quadraticTaylor g m (X ω)) +
          OMA.S_mo_73015.quadraticTaylor g m (X ω) := by
      ext ω; ring
    rw [hEq]
    exact hdiff_int.add hquad
  rw [← integral_sub hgX_int hquad]
  calc |∫ ω, (g (X ω) - OMA.S_mo_73015.quadraticTaylor g m (X ω)) ∂μ|
      ≤ ∫ ω, |g (X ω) - OMA.S_mo_73015.quadraticTaylor g m (X ω)| ∂μ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ ω, M / 6 * |X ω - m| ^ 3 ∂μ :=
        integral_mono_ae hdiff_int.abs (hcube.const_mul (M / 6)) hbound_ae
    _ = M / 6 * ∫ ω, |X ω - m| ^ 3 ∂μ :=
        integral_const_mul (M / 6) _
