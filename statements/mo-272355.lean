import Mathlib

/-!
# Critical maps for the exterior-square energy

Source: https://mathoverflow.net/questions/272355
Credit: @gearashi

We express the question in oriented local coordinates. Both stationarity under
compactly supported variations and vanishing of the covariant codifferential
are local, so it suffices to quantify over pairs of open coordinate domains.
The source's Euler–Lagrange equation is used for stationarity.

For a variation field `v` along `f`, the first variation of the pullback
area tensor on `(eᵢ,eⱼ)` is `∇ᵢv ∧ df(eⱼ) + df(eᵢ) ∧ ∇ⱼv`. Antisymmetry
makes the two terms equal in the first variation of the energy. Integrating
by parts against `v` gives the contraction of `df` with the codifferential
of the area tensor, using the target metric to contract a target index.
There is no boundary term for compactly supported interior variations
(or variations fixed on the boundary). Thus every component of `tension`
vanishes exactly when the first variation does, by the fundamental lemma.

`K` is the inverse domain metric and `ρ` its Riemannian volume density.
`h` is the target metric. The two domain indices of the pulled-back area
form are raised before taking its divergence. `flux` includes the density.
Thus `divArea` is minus the covariant codifferential with its domain index
raised, multiplied by the positive density. These operations preserve its
vanishing. The two Christoffel terms act on its two target indices.
-/

namespace OMA.S_mo_272355

open Matrix Set
open scoped ContDiff

abbrev V (d : ℕ) := Fin d → ℝ
abbrev MetricField (d : ℕ) := V d → Matrix (Fin d) (Fin d) ℝ

noncomputable def partialD {d : ℕ} (i : Fin d) (u : V d → ℝ) (x : V d) : ℝ :=
  deriv (fun t => u (Function.update x i (x i + t))) 0

def smoothMetric {d : ℕ} (U : Set (V d)) (g : MetricField d) : Prop :=
  (∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) U) ∧
  ∀ x ∈ U, (∀ i j, g x i j = g x j i) ∧
    ∀ v : V d, v ≠ 0 → 0 < ∑ i, ∑ j, v i * g x i j * v j

noncomputable def christoffel {d : ℕ} (h : MetricField d) (y : V d)
    (a b c : Fin d) : ℝ :=
  (∑ k, (h y)⁻¹ a k * (partialD b (fun z => h z k c) y +
    partialD c (fun z => h z b k) y - partialD k (fun z => h z b c) y)) / 2

noncomputable def jac {d : ℕ} (f : V d → V d) (x : V d) (i a : Fin d) : ℝ :=
  partialD i (fun z => f z a) x

noncomputable def raised {d : ℕ} (K : MetricField d) (f : V d → V d)
    (x : V d) (i a : Fin d) : ℝ := ∑ k, K x i k * jac f x k a

noncomputable def flux {d : ℕ} (K : MetricField d) (ρ : V d → ℝ)
    (f : V d → V d) (x : V d) (i j a b : Fin d) : ℝ :=
  ρ x * (raised K f x i a * raised K f x j b - raised K f x i b * raised K f x j a)

noncomputable def divArea {d : ℕ} (K : MetricField d) (ρ : V d → ℝ)
    (h : MetricField d) (f : V d → V d) (x : V d) (j a b : Fin d) : ℝ :=
  ∑ i, (partialD i (fun z => flux K ρ f z i j a b) x +
    ∑ c, ∑ e, jac f x i c *
      (christoffel h (f x) a c e * flux K ρ f x i j e b +
       christoffel h (f x) b c e * flux K ρ f x i j a e))

noncomputable def tension {d : ℕ} (K : MetricField d) (ρ : V d → ℝ)
    (h : MetricField d) (f : V d → V d) (x : V d) (a : Fin d) : ℝ :=
  ∑ j, ∑ b, ∑ c, jac f x j c * h (f x) c b * divArea K ρ h f x j a b

theorem main : ∀ (d : ℕ) (U T : Set (V d)), IsOpen U → IsOpen T →
    ∀ (K : MetricField d) (ρ : V d → ℝ) (h : MetricField d) (f : V d → V d),
    smoothMetric U K → (∀ x ∈ U, 0 < ρ x ∧ (ρ x)^2 * (K x).det = 1) →
    smoothMetric T h → MapsTo f U T → ContDiffOn ℝ ∞ f U →
    (∀ x ∈ U, ∀ a, tension K ρ h f x a = 0) →
    ∀ x ∈ U, ∀ j a b, divArea K ρ h f x j a b = 0 := by sorry

end OMA.S_mo_272355
