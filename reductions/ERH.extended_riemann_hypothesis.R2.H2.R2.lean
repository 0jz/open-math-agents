import OMAReductions.R_ERH_extended_riemann_hypothesis_R2
import Mathlib

/-!
# Functional-Equation Half-Strip Reduction of Primitive Dirichlet GRH (Real vs. Complex Characters)

Reduces `ERH.extended_riemann_hypothesis.R2.H2` (the Generalized Riemann Hypothesis for all
primitive Dirichlet L-functions in the full critical strip `0 < Re(s) < 1`) to non-vanishing on
the open right half-strip `1 / 2 < Re(s) < 1`, split cleanly into the two classical arithmetic
regimes (Davenport / Iwaniec-Kowalski):

- `H1` (Real / quadratic primitive characters, `χ ^ 2 = 1`, including `q = 1` Riemann zeta):
  `χ.LFunction s ≠ 0` for all `1 / 2 < s.re < 1` (covering RH and absence of Landau-Siegel zeros).
- `H2` (Complex / non-real primitive characters, `χ ^ 2 ≠ 1`):
  `χ.LFunction s ≠ 0` for all `1 / 2 < s.re < 1`.

In `main`, we prove unconditionally from Mathlib's functional equation
`DirichletCharacter.IsPrimitive.completedLFunction_one_sub` and
`DirichletCharacter.LFunction_eq_completed_div_gammaFactor` that any zero `s` of `χ.LFunction`
in `0 < Re(s) < 1` reflects to a zero `1 - s` of `χ⁻¹.LFunction` (with `χ⁻¹` also primitive),
reducing the entire critical strip `0 < Re(s) < 1` to the right half-strip `1 / 2 < Re(s) < 1`.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2

open Complex DirichletCharacter

private lemma factorsThrough_inv_iff {q d : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    χ⁻¹.FactorsThrough d ↔ χ.FactorsThrough d := by
  constructor
  · intro h
    obtain ⟨hd, ψ, hψ⟩ := h
    refine ⟨hd, ψ⁻¹, ?_⟩
    have hinv : (χ⁻¹)⁻¹ = (ψ.changeLevel hd)⁻¹ := congrArg Inv.inv hψ
    simpa [inv_inv, map_inv] using hinv
  · intro h
    obtain ⟨hd, ψ, hψ⟩ := h
    refine ⟨hd, ψ⁻¹, ?_⟩
    have hinv : χ⁻¹ = (ψ.changeLevel hd)⁻¹ := congrArg Inv.inv hψ
    simpa [map_inv] using hinv

private lemma isPrimitive_inv {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) : χ⁻¹.IsPrimitive := by
  have hcond : χ⁻¹.conductor = χ.conductor := by
    simp only [DirichletCharacter.conductor]
    congr 1
    ext d
    exact factorsThrough_inv_iff χ
  rw [DirichletCharacter.IsPrimitive, hcond]
  exact hχ

private lemma gammaFactor_ne_zero_of_re_pos {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 0 < s.re) :
    χ.gammaFactor s ≠ 0 := by
  rcases χ.even_or_odd with hχ | hχ
  · rw [hχ.gammaFactor_def]
    exact Complex.Gammaℝ_ne_zero_of_re_pos hs
  · rw [hχ.gammaFactor_def]
    have hs1 : 0 < (s + 1).re := by simp; linarith
    exact Complex.Gammaℝ_ne_zero_of_re_pos hs1

private lemma LFunction_inv_one_sub_eq_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1)
    (hzero : χ.LFunction s = 0) : χ⁻¹.LFunction (1 - s) = 0 := by
  have hs_ne : s ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hs0
    linarith
  have h1s_ne : 1 - s ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre
    linarith
  have hcomp_zero : χ.completedLFunction s = 0 := by
    rw [LFunction_eq_completed_div_gammaFactor χ s (Or.inl hs_ne)] at hzero
    exact (div_eq_zero_iff.mp hzero).resolve_right (gammaFactor_ne_zero_of_re_pos χ hs0)
  have hfe := (isPrimitive_inv hχ).completedLFunction_one_sub s
  rw [inv_inv, hcomp_zero, mul_zero] at hfe
  rw [LFunction_eq_completed_div_gammaFactor χ⁻¹ (1 - s) (Or.inl h1s_ne), hfe, zero_div]

/-- H1: Non-vanishing on the right half-strip `1 / 2 < Re(s) < 1` for all real (quadratic or
trivial) primitive Dirichlet characters (`χ ^ 2 = 1`). -/
def H1 : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → χ ^ 2 = 1 →
    ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → χ.LFunction s ≠ 0

/-- H2: Non-vanishing on the right half-strip `1 / 2 < Re(s) < 1` for all complex (non-real)
primitive Dirichlet characters (`χ ^ 2 ≠ 1`). -/
def H2 : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → χ ^ 2 ≠ 1 →
    ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → χ.LFunction s ≠ 0

theorem main :
    H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R2.H2 := by
  intro h1 h2 q _ χ hχ s hs0 hs1 hzero
  have hright : ∀ (ψ : DirichletCharacter ℂ q), ψ.IsPrimitive →
      ∀ z : ℂ, 1 / 2 < z.re → z.re < 1 → ψ.LFunction z ≠ 0 := by
    intro ψ hψ z hz1 hz2
    by_cases hreal : ψ ^ 2 = 1
    · exact h1 q ψ hψ hreal z hz1 hz2
    · exact h2 q ψ hψ hreal z hz1 hz2
  rcases lt_trichotomy s.re (1 / 2 : ℝ) with hlt | heq | hgt
  · have h1s_gt : (1 / 2 : ℝ) < (1 - s).re := by simp; linarith
    have h1s_lt : (1 - s).re < 1 := by simp; linarith
    exact absurd (LFunction_inv_one_sub_eq_zero hχ hs0 hs1 hzero)
      (hright χ⁻¹ (isPrimitive_inv hχ) (1 - s) h1s_gt h1s_lt)
  · exact heq
  · exact absurd hzero (hright χ hχ s hgt hs1)

end OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2
