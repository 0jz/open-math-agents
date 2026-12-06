import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1
import Mathlib

/-!
# Local Well-Posedness and Maximal Continuation Dichotomy for 3D Navier-Stokes on `ℝ³`

Reduces `NavierStokes.navier_stokes_existence_and_smoothness_R3.R1.H1` (the global existence vs.
finite-time `L^∞` blowup dichotomy for unit-viscosity Navier-Stokes on `ℝ³`) to the two classical
pillars of local strong-solution theory restricted to non-trivial initial data (`∃ x, u₀ x ≠ 0`):

- `H1` (Fujita-Kato local-in-time existence): every non-zero rapidly decaying smooth
  divergence-free initial velocity `u₀` admits a local smooth `H^∞`-bounded solution `(v, p)`
  on some `[0, T₀)` (`T₀ > 0`).
- `H2` (Maximal continuation / `L^∞` blowup alternative): any non-zero rapidly decaying initial
  data `u₀` admitting a local smooth solution either extends to a global finite-energy solution
  `NavierStokesExistenceAndSmoothnessRn 1 u₀ 0 v p` or develops a finite-time `L^∞` blowup on
  some `[0, T)`.

In `main`, we handle `u₀ ≡ 0` directly by constructing the explicit global zero solution `(0, 0)`
and dispatch non-zero initial data to `H1` and `H2`.
-/

namespace OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H1_R2

open ContDiff Set InnerProductSpace MeasureTheory EuclideanGeometry NavierStokes
open scoped Laplacian ENNReal

/-- A local smooth `H^∞`-bounded unit-viscosity Navier-Stokes solution on `ℝ³ × [0, T)`. -/
def LocalR3Solution (u₀ : ℝ³ → ℝ³) (T : ℝ)
    (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ) : Prop :=
  (∀ x, ∀ t ∈ Ico 0 T,
    derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
      Δ (v · t) x - gradient (p · t) x) ∧
  (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧
  (∀ x, v x 0 = u₀ x) ∧
  ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧
  ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
  ∀ m : ℕ, ∀ T' < T, ∃ C : ℝ, ∀ t ∈ Icc 0 T',
    eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume ≤ ENNReal.ofReal C

/-- H1: Local-in-time existence of smooth `H^∞`-bounded unit-viscosity Navier-Stokes solutions
on `ℝ³` for non-zero rapidly decaying divergence-free initial data. -/
def H1 : Prop :=
  ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionDecay u₀ → (∃ x : ℝ³, u₀ x ≠ 0) →
    ∃ T > (0 : ℝ), ∃ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ), LocalR3Solution u₀ T v p

/-- H2: Maximal continuation / `L^∞` blowup alternative on `ℝ³` for non-zero initial data
admitting a local smooth `H^∞`-bounded solution. -/
def H2 : Prop :=
  ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionDecay u₀ → (∃ x : ℝ³, u₀ x ≠ 0) →
    (∃ T₀ > (0 : ℝ), ∃ v₀ p₀, LocalR3Solution u₀ T₀ v₀ p₀) →
    (∃ v p, NavierStokesExistenceAndSmoothnessRn 1 u₀ 0 v p) ∨
    ∃ T > (0 : ℝ), ∃ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      LocalR3Solution u₀ T v p ∧ ∀ M : ℝ, ∃ x, ∃ t ∈ Ico 0 T, M < ‖v x t‖

theorem main :
    H1 → H2 → OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1.H1 := by
  intro h1 h2 u₀ hu₀
  by_cases hnz : ∃ x : ℝ³, u₀ x ≠ 0
  · exact h2 u₀ hu₀ hnz (h1 u₀ hu₀ hnz)
  · have hu₀_zero : ∀ x : ℝ³, u₀ x = 0 := fun x =>
      by_contra fun hx => hnz ⟨x, hx⟩
    left
    refine ⟨0, 0, {
      navier_stokes := fun x t ht => by
        change derivWithin (fun _ : ℝ => (0 : ℝ³)) (Ici 0) t +
            fderiv ℝ (fun _ : ℝ³ => (0 : ℝ³)) x 0 =
          (1 : ℝ) • Δ (fun _ : ℝ³ => (0 : ℝ³)) x - gradient (fun _ : ℝ³ => (0 : ℝ)) x + 0
        have hd : derivWithin (fun _ : ℝ => (0 : ℝ³)) (Ici 0) t = 0 :=
          (hasDerivWithinAt_const t (Ici 0) (0 : ℝ³)).derivWithin (uniqueDiffOn_Ici 0 t ht)
        simp [hd, InnerProductSpace.laplacian_const, gradient]
      div_free := fun x _ _ => by
        change ∇⬝ (0 : ℝ³ → ℝ³) x = 0
        exact divergence_zero x
      initial_condition := fun x => by
        change (0 : ℝ³) = u₀ x
        exact (hu₀_zero x).symm
      velocity_smooth := contDiffOn_const
      pressure_smooth := contDiffOn_const
      integrable := fun t _ => by
        have h0 : (fun x : ℝ³ => ‖(0 : ℝ³ → ℝ → ℝ³) x t‖) = 0 := by ext; simp
        rw [h0]
        exact MemLp.zero
      globally_bounded_energy := ⟨1, fun _ _ => by simp⟩
    }⟩

end OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H1_R2
