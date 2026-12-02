import Mathlib

/-!
# Skorohod theorem (weak convergence) on a discrete setting

Source: https://mathoverflow.net/questions/157133
Credit: @bufoproover

Let N be a positive integer, let p > 2 be real, and let Ω be the N-fold
product of the nonnegative reals, including zero, with its product topology
and Borel σ-algebra. Write Sᵢ(ω) = ωᵢ for the i-th coordinate, indexed from
1 to N, and ‖ω‖ = maxᵢ |ωᵢ|.

Let H consist of the continuous real-valued functions on the nonnegative
reals satisfying |f(x)| ≤ C(1 + xᵖ) for some constant C independent of x.
For n = 1, 2, …, let Uₙ = {k/n : k = 0, 1, …} and Ωₙ = (Uₙ)ᴺ.
Let Hₙ consist of the real-valued functions on Uₙ satisfying the same growth
condition there, and let Wₙ consist of the f in Hₙ for which
sup_{x ∈ Uₙ} |f(x)| / (1 + xᵖ) ≤ n. Let Dₙ consist of the probability
measures Q on Ω supported on Ωₙ, meaning that its complement has measure
zero, for which E_Q[‖S‖ᵖ] is finite.

Suppose Qₙ ∈ Dₙ for every n and Qₙ converges weakly to a probability measure Q̃.
Assume that for each k = 1, …, N − 1, the supremum over n of
E_{Qₙ}[Sₖ 1_{Sₖ > A}] tends to zero as the real threshold A tends to infinity,
and that supₙ E_{Qₙ}[S_Nᵖ] is finite. Does it follow that for every g ∈ H,
the limit of E_{Qₙ}[g(S_N)] as n tends to infinity equals E_{Q̃}[g(S_N)]?
The statement below records the proposed equality as convergence of real
expectations, using extended nonnegative expectations for the suprema in
the hypotheses. In Lean, the dimension is written as N + 1 so that
`Fin.last N` is the terminal coordinate and `Fin.castSucc` indexes precisely
the earlier coordinates.
-/

namespace OMA.S_mo_157133

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

abbrev Path (N : ℕ) := Fin (N + 1) → ℝ≥0

def U (n : ℕ+) : Set ℝ≥0 :=
  {x | ∃ k : ℕ, (x : ℝ) = (k : ℝ) / ((n : ℕ) : ℝ)}

def grid (N : ℕ) (n : ℕ+) : Set (Path N) :=
  {ω | ∀ i, ω i ∈ U n}

def H (p : ℝ) : Set (ℝ≥0 → ℝ) :=
  {g | Continuous g ∧ ∃ C : ℝ, ∀ x : ℝ≥0, |g x| ≤ C * (1 + Real.rpow (x : ℝ) p)}

def D (N : ℕ) (p : ℝ) (n : ℕ+) : Set (ProbabilityMeasure (Path N)) :=
  {Q | (Q : Measure (Path N)) (grid N n)ᶜ = 0 ∧
    Integrable (fun ω : Path N => Real.rpow ‖(fun i : Fin (N + 1) => (ω i : ℝ))‖ p)
      (Q : Measure (Path N))}

theorem main :
    ∀ (N : ℕ) (p : ℝ), 2 < p →
    ∀ (Q : ℕ+ → ProbabilityMeasure (Path N)) (Qlim : ProbabilityMeasure (Path N)),
      (∀ n, Q n ∈ D N p n) →
      Tendsto Q atTop (𝓝 Qlim) →
      (∀ i : Fin N,
        Tendsto
          (fun A : ℝ => ⨆ n : ℕ+,
            ∫⁻ ω in {ω : Path N | A < (ω i.castSucc : ℝ)},
              (ω i.castSucc : ℝ≥0∞) ∂(Q n : Measure (Path N)))
          atTop (𝓝 0)) →
      (⨆ n : ℕ+,
        ∫⁻ ω, ENNReal.ofReal (Real.rpow (ω (Fin.last N) : ℝ) p)
          ∂(Q n : Measure (Path N))) < ⊤ →
      ∀ g ∈ H p,
        Tendsto (fun n => ∫ ω, g (ω (Fin.last N)) ∂(Q n : Measure (Path N)))
          atTop (𝓝 (∫ ω, g (ω (Fin.last N)) ∂(Qlim : Measure (Path N)))) := by
  sorry

end OMA.S_mo_157133
