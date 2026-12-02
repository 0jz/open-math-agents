import Mathlib

/-!
# solution to a parabolic PDE

Source: https://mathoverflow.net/questions/195304
Credit: @bufoproover

Let q be real, let b and λ be C¹ on [0,1], and let k be C∞ on [0,1].
Does every fixed point u of the printed integral operator F solve
`u_t = u_xx + b(x) u_x + λ(x) u` on 0 < x < 1 at every t > 0, with
`u_x(0,t) = q u(0,t)` and `u(1,t) = ∫₀¹ k(ξ) u(ξ,t) dξ` at every t > 0,
and `u(x,0) = u₀(x)` for every x in [0,1]? A solution must have the
indicated pointwise derivatives, with the derivative at x = 0 taken
from within [0,1].

The printed F is the sum of five terms:
* `∫₀¹ G(x,ξ,t,0) u₀(ξ) dξ`;
* `−∫₀ᵗ ∫₀¹ G_ξ(x,ξ,t,τ) b(ξ) u(ξ,τ) dξ dτ`;
* `+∫₀ᵗ ∫₀¹ G(x,ξ,t,τ) (λ(ξ) − b_ξ(ξ)) u(ξ,τ) dξ dτ`;
* `+∫₀ᵗ G(x,1,t,τ) (1 + b(1)) (∫₀¹ k(ξ) u(ξ,t) dξ) dτ`;
* `−∫₀ᵗ G(x,0,t,τ) (b(0) + q) u(0,τ) dτ`.

In particular the fourth term uses G, not G_ξ, and its inner integral
uses t, not τ. The heat kernel G is twice the sum of
`cos(λₙ x) cos(λₙ ξ) exp(−λₙ²(t − τ))` over n = 1, 2, …, where
`λₙ = (2n − 1)π/2`. The Lean index starts at zero and represents n − 1.
The series is used only when τ < t; zero is a placeholder elsewhere
and its value at τ = t does not affect the time integrals. The integrals
are Lebesgue interval integrals, with integrability required for each
displayed integral and with the inner time-dependent spatial integrals
required for 0 ≤ τ < t. The fixed-point identity holds on [0,1] for
positive times, and the initial value is prescribed separately.

The answer for the printed operator is negative. A smooth counterexample
has q = 0, b = λ = 0, k = 1, `u₀(x) = cos((π/2)x)`, and
`u(x,t) = exp(−(π/2)² t) cos((π/2)x)`. It has the prescribed initial value
and is a fixed point, but its value at x = 1 is zero while the required
boundary integral is `(2/π) exp(−(π/2)² t)`.
-/

namespace OMA.S_mo_195304

open MeasureTheory
open scoped BigOperators ContDiff

noncomputable def frequency (n : ℕ) : ℝ :=
  (2 * (n : ℝ) + 1) * Real.pi / 2

noncomputable def G (x ξ t τ : ℝ) : ℝ :=
  if τ < t then
    2 * (∑' n : ℕ, Real.cos (frequency n * x) * Real.cos (frequency n * ξ) *
      Real.exp (-(frequency n ^ 2) * (t - τ)))
  else 0

def HasInitialValue (u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ Set.Icc (0 : ℝ) 1, u x 0 = u₀ x

def IsFixedPoint (q : ℝ) (b lam k u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  HasInitialValue u₀ u ∧
    ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ t : ℝ, 0 < t →
      let initial := fun ξ : ℝ => G x ξ t 0 * u₀ ξ
      let drift := fun τ ξ : ℝ =>
        deriv (fun η : ℝ => G x η t τ) ξ * b ξ * u ξ τ
      let reaction := fun τ ξ : ℝ =>
        G x ξ t τ * (lam ξ - derivWithin b (Set.Icc (0 : ℝ) 1) ξ) * u ξ τ
      let feedback := fun ξ : ℝ => k ξ * u ξ t
      let driftTime := fun τ : ℝ => ∫ ξ in (0 : ℝ)..1, drift τ ξ
      let reactionTime := fun τ : ℝ => ∫ ξ in (0 : ℝ)..1, reaction τ ξ
      let right := fun τ : ℝ =>
        G x 1 t τ * (1 + b 1) * (∫ ξ in (0 : ℝ)..1, feedback ξ)
      let left := fun τ : ℝ => G x 0 t τ * (b 0 + q) * u 0 τ
      IntervalIntegrable initial volume 0 1 ∧
      (∀ τ ∈ Set.Ico (0 : ℝ) t,
        IntervalIntegrable (drift τ) volume 0 1 ∧
        IntervalIntegrable (reaction τ) volume 0 1) ∧
      IntervalIntegrable feedback volume 0 1 ∧
      IntervalIntegrable driftTime volume 0 t ∧
      IntervalIntegrable reactionTime volume 0 t ∧
      IntervalIntegrable right volume 0 t ∧
      IntervalIntegrable left volume 0 t ∧
      u x t =
        (∫ ξ in (0 : ℝ)..1, initial ξ) -
        (∫ τ in (0 : ℝ)..t, driftTime τ) +
        (∫ τ in (0 : ℝ)..t, reactionTime τ) +
        (∫ τ in (0 : ℝ)..t, right τ) -
        (∫ τ in (0 : ℝ)..t, left τ)

def IsSolution (q : ℝ) (b lam k u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  HasInitialValue u₀ u ∧
    ∀ t : ℝ, 0 < t →
      let spatial := fun x : ℝ => u x t
      let feedback := fun ξ : ℝ => k ξ * u ξ t
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ spatial x) ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, ∃ dxx : ℝ,
        HasDerivAt (deriv spatial) dxx x ∧
        HasDerivAt (fun s : ℝ => u x s)
          (dxx + b x * deriv spatial x + lam x * u x t) t) ∧
      HasDerivWithinAt spatial (q * u 0 t) (Set.Icc (0 : ℝ) 1) 0 ∧
      IntervalIntegrable feedback volume 0 1 ∧
      u 1 t = (∫ ξ in (0 : ℝ)..1, feedback ξ)

theorem main :
    ∃ (q : ℝ) (b lam k u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ),
      ContDiffOn ℝ 1 b (Set.Icc (0 : ℝ) 1) ∧
      ContDiffOn ℝ 1 lam (Set.Icc (0 : ℝ) 1) ∧
      ContDiffOn ℝ ∞ k (Set.Icc (0 : ℝ) 1) ∧
      IsFixedPoint q b lam k u₀ u ∧
      ¬ IsSolution q b lam k u₀ u := by
  sorry

end OMA.S_mo_195304
