import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Definition of p-adic regulator and Minkowski theory

Source: https://mathoverflow.net/questions/247089

For every number field and every prime, compare the two matrices with rows indexed by
embeddings into the completed algebraic closure of the p-adic numbers and columns indexed by
a fundamental system of global units. The ordinary entries use the Iwasawa logarithm.
An entry is computed by taking a common positive power that is 1 modulo the cube of the prime,
expanding the logarithm around 1, and dividing by that exponent. This is the power-series
formula for the Iwasawa logarithm on these inputs.

The p-adic absolute value has real values. On embedded global units those values are all 1,
so they have a unique rational lift, which can be fed into the same p-adic logarithm.
All entries of the resulting matrix vanish. An ordinary logarithm entry vanishes precisely
for a torsion unit, and the two ranks differ precisely when the Dirichlet unit rank is positive.
-/

namespace OMA.S_mo_247089

open NumberField
open scoped NumberField

noncomputable section

def congruenceIdeal (p : ℕ) (K : Type*) [Field K] : Ideal (𝓞 K) :=
  Ideal.span { (p : 𝓞 K) ^ 3 }

def logExponent (p : ℕ) (K : Type*) [Field K] :=
  Nat.card ((𝓞 K ⧸ congruenceIdeal p K)ˣ) * NumberField.Units.torsionOrder K

def logTerm (p : ℕ) [Fact p.Prime] (t : ℂ_[p]) (n : ℕ) : ℂ_[p] :=
  (-t) ^ n * t / ((n + 1 : ℕ) : ℂ_[p])

def unitLog (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] (x : ℂ_[p]) : ℂ_[p] :=
  (∑' n : ℕ, logTerm p (x ^ logExponent p K - 1) n) / (logExponent p K : ℂ_[p])

abbrev Embeddings (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [NumberField K] :=
  K →ₐ[ℚ] ℂ_[p]

def embedUnit {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [NumberField K]
    (σ : Embeddings p K) (u : (𝓞 K)ˣ) : ℂ_[p] :=
  σ (algebraMap (𝓞 K) K (u : 𝓞 K))

def regulatorMatrix (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [NumberField K] :
    Matrix (Embeddings p K) (Fin (NumberField.Units.rank K)) ℂ_[p] :=
  Matrix.of fun σ i => unitLog p K (embedUnit σ (NumberField.Units.fundSystem K i))

theorem main : ∀ (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [NumberField K],
    (∀ (σ : Embeddings p K) (u : (𝓞 K)ˣ),
      ‖embedUnit σ u‖ = 1 ∧ (unitLog p K (embedUnit σ u) = 0 ↔ IsOfFinOrder u)) ∧
    ∃ A : Matrix (Embeddings p K) (Fin (NumberField.Units.rank K)) ℚ,
      (∀ σ i, (A σ i : ℝ) = ‖embedUnit σ (NumberField.Units.fundSystem K i)‖) ∧
      (A.map fun a => unitLog p K (a : ℂ_[p])).rank = 0 ∧
      ((A.map fun a => unitLog p K (a : ℂ_[p])).rank < (regulatorMatrix p K).rank ↔
        0 < NumberField.Units.rank K) := by sorry

end

end OMA.S_mo_247089
