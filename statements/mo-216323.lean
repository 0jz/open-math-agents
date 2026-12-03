import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Data.Nat.Squarefree

/-!
# Functional equation or analytic continuation of certain approximations to ζ^z(s)?

Source: https://mathoverflow.net/questions/216323

For every complex parameter z, the specified Dirichlet series admits an explicit
analytic continuation past the line Re(s) = 1/2. Extracting the powers of ζ(s)
and ζ(2s) with exponents z and −(z² + z)/2 gives the displayed Euler-product
formula with a holomorphic remainder on Re(s) > 1/3. The continuation takes
place along paths that avoid the zeros and poles of the two zeta factors.
The logarithms in the initial half-plane are normalized by the Euler product.
The zeta function in this half-plane is given by Euler summation of its
Dirichlet series, which extends it to Re(s) > 0 away from its pole.
-/

namespace OMA.S_mo_216323

open Complex Set Filter
open scoped Topology unitInterval

noncomputable def primeTerm (p : Nat.Primes) (s : ℂ) : ℂ := (p : ℂ) ^ (-s)

/-- The coefficient |μ(n)| z^ω(n), using that |μ(n)| is the squarefree indicator. -/
noncomputable def coefficient (z : ℂ) (n : ℕ) : ℂ :=
  if Squarefree n then z ^ n.primeFactors.card else 0

noncomputable def dirichletSeries (z s : ℂ) : ℂ :=
  ∑' n : ℕ, coefficient z n * (n : ℂ) ^ (-s)

noncomputable def exponentTwo (z : ℂ) : ℂ := (z ^ 2 + z) / 2

noncomputable def correction (z x : ℂ) : ℂ :=
  (1 + z * x) * exp (z * log (1 - x) - exponentTwo z * log (1 - x ^ 2))

noncomputable def remainder (z s : ℂ) : ℂ :=
  ∏' p : Nat.Primes, correction z (primeTerm p s)

noncomputable def zetaLog (s : ℂ) : ℂ :=
  ∑' p : Nat.Primes, -log (1 - primeTerm p s)

def halfPlane (a : ℝ) : Set ℂ := {s | a < s.re}

/-- Euler summation subtracts the integral of x to the power −s over each unit interval. -/
noncomputable def zetaCorr (n : ℕ) (s : ℂ) : ℂ :=
  (s - 1) * ((n + 1 : ℕ) : ℂ) ^ (-s) +
    ((n + 2 : ℕ) : ℂ) ^ (1 - s) - ((n + 1 : ℕ) : ℂ) ^ (1 - s)

noncomputable def zetaNumerator (s : ℂ) : ℂ := 1 + ∑' n, zetaCorr n s

/-- The Riemann zeta function for Re(s) > 0 away from its pole, given by Euler summation. -/
noncomputable def zeta (s : ℂ) : ℂ := zetaNumerator s / (s - 1)

def continuationDomain : Set ℂ :=
  {s ∈ halfPlane (1 / 3) | s ≠ 1 ∧ 2 * s ≠ 1 ∧
    zeta s ≠ 0 ∧ zeta (2 * s) ≠ 0}

noncomputable def formula (z s l₁ l₂ : ℂ) : ℂ :=
  remainder z s * exp (z * l₁ - exponentTwo z * l₂)

/-- For each path parameter, a holomorphic germ represents the branch of the formula
with the logarithms reached by continuous lifting along the path. Nearby germs agree
near the corresponding point on the path. -/
def ContinuesAlong (z : ℂ) (γ : C(unitInterval, ℂ)) : Prop :=
  ∃ l₁ l₂ : C(unitInterval, ℂ), ∃ G : unitInterval → ℂ → ℂ,
    l₁ 0 = zetaLog (γ 0) ∧ l₂ 0 = zetaLog (2 * γ 0) ∧
    G 0 =ᶠ[𝓝 (γ 0)] dirichletSeries z ∧
    ∀ t, exp (l₁ t) = zeta (γ t) ∧ exp (l₂ t) = zeta (2 * γ t) ∧
      AnalyticAt ℂ (G t) (γ t) ∧ G t (γ t) = formula z (γ t) (l₁ t) (l₂ t) ∧
      ∀ᶠ u in 𝓝 t, G u =ᶠ[𝓝 (γ u)] G t

theorem main :
    AnalyticOnNhd ℂ zetaNumerator (halfPlane 0) ∧
    (∀ s ∈ halfPlane 1, zeta s = ∑' n : ℕ, (n : ℂ) ^ (-s)) ∧
    (∀ s ∈ continuationDomain, ∃ a ∈ halfPlane 1, JoinedIn continuationDomain a s) ∧
    (∃ s ∈ continuationDomain, s.re < 1 / 2) ∧
    ∀ z : ℂ,
      HasProdLocallyUniformlyOn (fun p s ↦ correction z (primeTerm p s))
        (remainder z) (halfPlane (1 / 3)) ∧
      AnalyticOnNhd ℂ (remainder z) (halfPlane (1 / 3)) ∧
      (∀ s ∈ halfPlane 1,
        HasProd (fun p ↦ 1 + z * primeTerm p s) (dirichletSeries z s) ∧
        dirichletSeries z s = formula z s (zetaLog s) (zetaLog (2 * s))) ∧
      (∀ γ : C(unitInterval, ℂ), γ 0 ∈ halfPlane 1 →
        (∀ t, γ t ∈ continuationDomain) → ContinuesAlong z γ) := by sorry

end OMA.S_mo_216323
