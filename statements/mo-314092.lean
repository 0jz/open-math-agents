import Mathlib

/-!
# MO 314092: nonnegative solutions of `Δu ≥ u²` on complete Riemannian manifolds

Source: https://mathoverflow.net/questions/314092
Credit: @mjkang-estrella

The question. Let `(M, g)` be a complete Riemannian manifold and let `u` be a nonnegative solution of
`Δ_g u ≥ u²`. Must `u` be identically `0`? The asker knows the answer is yes when the Ricci curvature
is bounded below, and asks whether it holds with no additional assumption. `main` states that it
does.

Already answered on MathOverflow: yes. The answer on the question page says no. On the plane it
takes a metric `dr² + ℓ(r)² dθ²` (polar coordinates) with `ℓ` growing fast enough and the radial
function `u = r²`; for such a metric `Δu = u'' + (ℓ'/ℓ) u'`. The disproof uses the same idea on the
plane with coordinates `(r, θ) ∈ ℝ²`: `g = dr² + exp(2eʳ) dθ²` and `u = eʳ`.

Translation choices.
* Mathlib has no Laplace-Beltrami operator on abstract manifolds, so the manifolds here are `ℝⁿ`
  (`Fin n → ℝ`) with a Riemannian metric written in the global coordinates: a matrix `g x` for each
  point `x`, with every entry `C^∞` in `x` and `g x` positive definite. Every counterexample in the
  answer lives on such a manifold (the plane), so a negative answer for this class is a negative
  answer to the question.
* `Δ_g` is the Laplace-Beltrami operator in coordinates,
  `Δ_g u = (1/√det g) ∑ᵢ ∂ᵢ (√det g ∑ⱼ gⁱʲ ∂ⱼ u)`, with the analyst's sign (so `Δ = ∑ ∂ᵢ²` for
  the Euclidean metric), the convention of the question and the answer. `∂ᵢ` is the Fréchet
  derivative in the direction of the `i`-th basis vector, and `gⁱʲ` are the entries of the inverse
  matrix.
* Completeness is metric completeness of the Riemannian distance. The length of a `C¹` curve
  `γ : ℝ → ℝⁿ` from `γ 0` to `γ 1` is `∫₀¹ √(gᵢⱼ(γ t) γ'ᵢ(t) γ'ⱼ(t)) dt`, the distance `rdist g x y`
  is the infimum of these lengths over `C¹` curves from `x` to `y`, and `IsComplete g` says every
  Cauchy sequence for `rdist g` converges for `rdist g`.
* A solution is a classical one: `u` is `C²`, `u ≥ 0` everywhere and `u x ^ 2 ≤ Δ_g u x` at every
  point. The conclusion is that `u` vanishes everywhere.
-/

namespace OMA.S_mo_314092

open scoped ContDiff

/-- The partial derivative `∂ᵢ f (x)`. -/
noncomputable def pd {n : ℕ} (f : (Fin n → ℝ) → ℝ) (i : Fin n) (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

/-- The Laplace-Beltrami operator of the metric `g` in coordinates. -/
noncomputable def laplacian {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (u : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  (1 / Real.sqrt (g x).det) *
    ∑ i, pd (fun y => Real.sqrt (g y).det * ∑ j, (g y)⁻¹ i j * pd u j y) i x

/-- The Riemannian length of the curve `γ` on `[0, 1]`. -/
noncomputable def curveLength {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (γ : ℝ → Fin n → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, Real.sqrt (∑ i, ∑ j, g (γ t) i j * deriv γ t i * deriv γ t j)

/-- The Riemannian distance: the infimum of lengths of `C¹` curves from `x` to `y`. -/
noncomputable def rdist {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (x y : Fin n → ℝ) : ℝ :=
  sInf {L : ℝ | ∃ γ : ℝ → Fin n → ℝ, ContDiff ℝ 1 γ ∧ γ 0 = x ∧ γ 1 = y ∧ curveLength g γ = L}

/-- The Riemannian distance of `g` is complete. -/
def IsComplete {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ s : ℕ → Fin n → ℝ, (∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ k ≥ N, rdist g (s m) (s k) < ε) →
    ∃ x : Fin n → ℝ, Filter.Tendsto (fun k => rdist g (s k) x) Filter.atTop (nhds 0)

/-- On every complete Riemannian manifold `(ℝⁿ, g)`, a nonnegative `C²` function `u` with
`Δ_g u ≥ u²` vanishes identically. -/
theorem main : ∀ (n : ℕ) (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ),
    (∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) → (∀ x, (g x).PosDef) → IsComplete g →
    ∀ u : (Fin n → ℝ) → ℝ, ContDiff ℝ 2 u → (∀ x, 0 ≤ u x) →
      (∀ x, u x ^ 2 ≤ laplacian g u x) → ∀ x, u x = 0 := by
  sorry

end OMA.S_mo_314092
