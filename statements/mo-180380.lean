import Mathlib

/-!
# First Variation of Dyson Series/Magnus Expansion

Source: https://mathoverflow.net/questions/180380
Credit: @bufoproover

The Dyson series, written as the time-ordered exponential of the integral of
`A` from `0` to `t`, and the Magnus expansion (arXiv:0810.5488) both give formal
solutions of the matrix equation `dU/dt = A(t) * U(t)`. Using either expansion or
any other method, find the first variation of `Re(Tr(U(T)† * O))` for given `T`
and `O`, and solve the stationarity equation specified below.

Take real `T > 0` and square complex matrices with rows and columns indexed by
`Fin n`, from `0` through `n - 1`, for any natural number `n`. The coefficient
`A` is continuous on `[0,T]`, and the initial value is the identity matrix.
A perturbation `B` is any continuous matrix coefficient on `[0,T]` with
`B(0) = B(T) = 0`, with no other restrictions. The real parameter `ε` replaces
`A(t)` by `A(t) + ε • B(t)`. For each admissible `B` and real `ε`, the solution
is specified by this initial-value equation on `[0,T]`, using time derivatives
within the interval. The functions are represented on `ℝ`, but their values
outside `[0,T]` are immaterial.

Here `†` is conjugate transpose and `Tr` is matrix trace. The first variation
is the real derivative at `ε = 0` of the objective evaluated at the perturbed
solution at time `T`. Its value is `Re(Tr(V† * O))`, where
`V = U(T) * ∫₀ᵀ U(t)⁻¹ * B(t) * U(t) dt` and `U` is the unperturbed solution.
The stationarity equation asks for this derivative to vanish for every
admissible `B`. Every continuous `A` solves that equation if `O = 0`, and none
does if `O ≠ 0`.
-/

namespace OMA.S_mo_180380

open MeasureTheory
open scoped Matrix.Norms.Elementwise

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

def Solves {n : ℕ} (T : ℝ) (A U : ℝ → Mat n) : Prop :=
  U 0 = 1 ∧ IsIntegralCurveOn U (fun t M => A t * M) (Set.Icc 0 T)

def Admissible {n : ℕ} (T : ℝ) (B : ℝ → Mat n) : Prop :=
  ContinuousOn B (Set.Icc 0 T) ∧ B 0 = 0 ∧ B T = 0

noncomputable def objective {n : ℕ} (O M : Mat n) : ℝ :=
  (Matrix.trace (Matrix.conjTranspose M * O)).re

noncomputable def firstVariation {n : ℕ} (T : ℝ) (O : Mat n)
    (U B : ℝ → Mat n) : ℝ :=
  objective O (U T * (∫ t in (0 : ℝ)..T, (U t)⁻¹ * B t * U t))

theorem main :
    ∀ (n : ℕ) (T : ℝ) (O : Mat n) (A : ℝ → Mat n),
      0 < T → ContinuousOn A (Set.Icc 0 T) →
      ∃ U : (ℝ → Mat n) → ℝ → ℝ → Mat n,
        (∀ B : ℝ → Mat n, Admissible T B → ∀ ε : ℝ,
          Solves T (fun t => A t + ε • B t) (U B ε)) ∧
        (∀ B : ℝ → Mat n, Admissible T B →
          HasDerivAt (fun ε : ℝ => objective O (U B ε T))
            (firstVariation T O (U B 0) B) 0) ∧
        ((∀ B : ℝ → Mat n, Admissible T B →
          HasDerivAt (fun ε : ℝ => objective O (U B ε T)) 0 0) ↔ O = 0) := by
  sorry

end OMA.S_mo_180380
