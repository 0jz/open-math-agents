import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2
import Mathlib

/-!
# Rapid Decay of Theta-Series Remainder via Dyadic Exponential Decay and Shell Domination

Reduces `WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2` (existence of a finite
Mellin principal part `∑ j, b j • (Ioc 0 1).indicator (t ↦ t ^ a j)` with `-(3/2) ≤ (a j).re`
whose remainder from the Mellin theta series `θ` is `O(x ^ r)` as `x → 0⁺` for every `r : ℝ`)
to two canonical analytic hypotheses:

- `H1` (Dyadic grid exponential decay): there exist `(k, b, a)` with `-(3/2) ≤ (a j).re`
  and constants `c > 0`, `C ≥ 0` such that the remainder `R = θ - ∑ j, ...` satisfies
  `‖R (2⁻¹ ^ m)‖ ≤ C * Real.exp (-c * (2 : ℝ) ^ m)` for all `m : ℕ`.
- `H2` (Dyadic shell domination): whenever `R` satisfies the dyadic exponential bound
  from `H1`, there exists `D ≥ 0` such that on every dyadic shell
  `t ∈ [2⁻¹ ^ (m + 1), 2⁻¹ ^ m]`, `‖R t‖ ≤ D * Real.exp (-(c / 2) * (2 : ℝ) ^ m)`.

In `main`, for any `t ∈ (0, 1]` and any `r : ℝ`, we locate the dyadic shell
`2⁻¹ ^ (m + 1) ≤ t ≤ 2⁻¹ ^ m`, deduce `‖R t‖ ≤ D * Real.exp (-(c / 2) / t)`, and bound
`Real.exp (-(c / 2) / t) ≤ (N! / (c / 2) ^ N) * t ^ r` using the Taylor lower bound
`Real.pow_div_factorial_le_exp` for `N = Nat.ceil (max r 0)`.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R3

open Set Filter Topology Asymptotics

private lemma exists_dyadic_shell {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∃ m : ℕ, (2 : ℝ)⁻¹ ^ (m + 1) ≤ t ∧ t ≤ (2 : ℝ)⁻¹ ^ m := by
  have hlog_nonneg : 0 ≤ -Real.logb 2 t := by
    have hle : Real.logb 2 t ≤ 0 := Real.logb_nonpos (by norm_num) (le_of_lt ht0) ht1
    linarith
  let m : ℕ := Nat.floor (-Real.logb 2 t)
  refine ⟨m, ?_, ?_⟩
  · have hlt : -Real.logb 2 t < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hlog : -((m : ℝ) + 1) < Real.logb 2 t := by linarith
    have h2 : (2 : ℝ) ^ (-((m : ℝ) + 1)) ≤ (2 : ℝ) ^ (Real.logb 2 t) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_of_lt hlog)
    rw [Real.rpow_logb (by norm_num) (by norm_num) ht0] at h2
    have heq : (2 : ℝ)⁻¹ ^ (m + 1) = (2 : ℝ) ^ (-((m : ℝ) + 1)) := by
      rw [inv_pow, Real.rpow_neg (by norm_num)]
      norm_cast
    linarith
  · have hle : (m : ℝ) ≤ -Real.logb 2 t := Nat.floor_le hlog_nonneg
    have hlog : Real.logb 2 t ≤ -(m : ℝ) := by linarith
    have h2 : (2 : ℝ) ^ (Real.logb 2 t) ≤ (2 : ℝ) ^ (-(m : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog
    rw [Real.rpow_logb (by norm_num) (by norm_num) ht0] at h2
    have heq : (2 : ℝ)⁻¹ ^ m = (2 : ℝ) ^ (-(m : ℝ)) := by
      rw [inv_pow, Real.rpow_neg (by norm_num), Real.rpow_natCast]
    linarith

private lemma exp_neg_div_le_rpow {α t r : ℝ} (hα : 0 < α) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    let N : ℕ := Nat.ceil (max r 0)
    Real.exp (-α / t) ≤ ((N.factorial : ℝ) / α ^ N) * t ^ r := by
  intro N
  have hN_ge : r ≤ (N : ℝ) := le_trans (le_max_left r 0) (Nat.le_ceil _)
  have hu : 0 ≤ α / t := div_nonneg (le_of_lt hα) (le_of_lt ht0)
  have htaylor : (α / t) ^ N / (N.factorial : ℝ) ≤ Real.exp (α / t) :=
    Real.pow_div_factorial_le_exp (α / t) hu N
  have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
  have hαN_pos : (0 : ℝ) < α ^ N := pow_pos hα N
  have htN_pos : (0 : ℝ) < t ^ N := pow_pos ht0 N
  have hexp_pos : 0 < Real.exp (α / t) := Real.exp_pos _
  have h1 : Real.exp (-α / t) ≤ ((N.factorial : ℝ) / α ^ N) * t ^ N := by
    rw [neg_div, Real.exp_neg]
    have hmul : (α ^ N / t ^ N) / (N.factorial : ℝ) ≤ Real.exp (α / t) := by
      rwa [div_pow] at htaylor
    have hinv : (Real.exp (α / t))⁻¹ ≤ ((α ^ N / t ^ N) / (N.factorial : ℝ))⁻¹ :=
      inv_anti₀ (div_pos (div_pos hαN_pos htN_pos) hfac_pos) hmul
    have hsimp : ((α ^ N / t ^ N) / (N.factorial : ℝ))⁻¹ = ((N.factorial : ℝ) / α ^ N) * t ^ N := by
      field_simp
    linarith
  have hrpow : t ^ N ≤ t ^ r := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 hN_ge
  have hcoeff_nonneg : 0 ≤ (N.factorial : ℝ) / α ^ N := div_nonneg (le_of_lt hfac_pos) (le_of_lt hαN_pos)
  exact le_trans h1 (mul_le_mul_of_nonneg_left hrpow hcoeff_nonneg)

/-- Exponential decay of the Mellin theta-series remainder along the dyadic grid `2⁻¹ ^ m`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    let d := Module.finrank ℚ K
    let W := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
      Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    let θ := fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n * x) : ℂ)
    ∃ (k : ℕ) (b a : Fin k → ℂ) (c C : ℝ),
      (∀ j, -(3 / 2 : ℝ) ≤ (a j).re) ∧ 0 < c ∧ 0 ≤ C ∧
      ∀ m : ℕ,
        ‖(θ - ∑ j, b j • (Ioc 0 1).indicator (fun t : ℝ ↦ (t : ℂ) ^ a j)) ((2 : ℝ)⁻¹ ^ m)‖ ≤
          C * Real.exp (-c * (2 : ℝ) ^ m)

/-- Dyadic shell domination: exponential decay on the dyadic grid `2⁻¹ ^ m` extends to
exponential decay with rate `c / 2` across every dyadic shell `[2⁻¹ ^ (m + 1), 2⁻¹ ^ m]`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic]
    (k : ℕ) (b a : Fin k → ℂ) (c C : ℝ),
    let d := Module.finrank ℚ K
    let W := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
      Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    let θ := fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n * x) : ℂ)
    let R := θ - ∑ j, b j • (Ioc 0 1).indicator (fun t : ℝ ↦ (t : ℂ) ^ a j)
    (∀ j, -(3 / 2 : ℝ) ≤ (a j).re) → 0 < c → 0 ≤ C →
    (∀ m : ℕ, ‖R ((2 : ℝ)⁻¹ ^ m)‖ ≤ C * Real.exp (-c * (2 : ℝ) ^ m)) →
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (m : ℕ) (t : ℝ), (2 : ℝ)⁻¹ ^ (m + 1) ≤ t → t ≤ (2 : ℝ)⁻¹ ^ m →
      ‖R t‖ ≤ D * Real.exp (-(c / 2) * (2 : ℝ) ^ m)

theorem main :
    H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2.H2 := by
  intro h1 h2 K _ _ _ E _
  obtain ⟨k, b, a, c, C, ha, hc, hC, hgrid⟩ := h1 K E
  obtain ⟨D, hD, hshell⟩ := h2 K E k b a c C ha hc hC hgrid
  refine ⟨k, b, a, ha, fun r ↦ ?_⟩
  let d := Module.finrank ℚ K
  let W := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
    Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
  let θ := fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n * x) : ℂ)
  let R := θ - ∑ j, b j • (Ioc 0 1).indicator (fun t : ℝ ↦ (t : ℂ) ^ a j)
  let α : ℝ := c / 2
  have hα : 0 < α := half_pos hc
  let N : ℕ := Nat.ceil (max r 0)
  have hα2 : 0 < α / 2 := half_pos hα
  refine IsBigO.of_bound (D * ((N.factorial : ℝ) / (α / 2) ^ N)) ?_
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
  refine Filter.mem_of_superset hmem fun t ht ↦ ?_
  obtain ⟨m, hm1, hm2⟩ := exists_dyadic_shell ht.1 (le_of_lt ht.2)
  have hRt : ‖R t‖ ≤ D * Real.exp (-α * (2 : ℝ) ^ m) := hshell m t hm1 hm2
  have hinv_le : 1 / t ≤ (2 : ℝ) ^ (m + 1) := by
    have hpow_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (m + 1) := pow_pos (by norm_num) _
    have h1 : 1 / t ≤ 1 / ((2 : ℝ)⁻¹ ^ (m + 1)) := one_div_le_one_div_of_le hpow_pos hm1
    have h2 : 1 / ((2 : ℝ)⁻¹ ^ (m + 1)) = (2 : ℝ) ^ (m + 1) := by
      simp [inv_pow]
    linarith
  have h2m_ge : 1 / (2 * t) ≤ (2 : ℝ) ^ m := by
    have hmul : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by rw [pow_succ']
    have hle2 : 1 / t ≤ 2 * (2 : ℝ) ^ m := by linarith
    have : 1 / (2 * t) = (1 / t) / 2 := by ring
    linarith
  have hexp_le : Real.exp (-α * (2 : ℝ) ^ m) ≤ Real.exp (-(α / 2) / t) := by
    apply Real.exp_le_exp.mpr
    have h1 : (α / 2) / t = α * (1 / (2 * t)) := by ring
    have h2 : α * (1 / (2 * t)) ≤ α * (2 : ℝ) ^ m := mul_le_mul_of_nonneg_left h2m_ge (le_of_lt hα)
    rw [neg_div]
    linarith
  have hrpow : Real.exp (-(α / 2) / t) ≤ ((N.factorial : ℝ) / (α / 2) ^ N) * t ^ r :=
    exp_neg_div_le_rpow hα2 ht.1 (le_of_lt ht.2)
  have htr_nonneg : 0 ≤ t ^ r := Real.rpow_nonneg (le_of_lt ht.1) r
  change ‖R t‖ ≤ D * ((N.factorial : ℝ) / (α / 2) ^ N) * ‖t ^ r‖
  rw [Real.norm_of_nonneg htr_nonneg, mul_assoc]
  exact le_trans hRt (mul_le_mul_of_nonneg_left (le_trans hexp_le hrpow) hD)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R3
