import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Critical set of a p-harmonic function

Left to Solve: https://lefttosolve.com/p/mo-401577
MathOverflow: https://mathoverflow.net/questions/401577/dimension-of-critical-set-of-p-harmonic-function
-/

open MeasureTheory Set
open scoped BigOperators

namespace OMA.S_mo_401577

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Standard local smooth defining function for the domain boundary. -/
def IsSmoothDomain {n : ℕ} (Ω : Set (E n)) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧
  ∀ x ∈ frontier Ω, ∃ (U : Set (E n)) (ρ : E n → ℝ),
    IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ⊤ ρ U ∧ ρ x = 0 ∧
    (∀ y ∈ U, ρ y = 0 → fderiv ℝ ρ y ≠ 0) ∧
    Ω ∩ U = {y ∈ U | ρ y < 0}

/-- In coordinates of the standard orthonormal basis. -/
noncomputable def grad {n : ℕ} (u : E n → ℝ) (x : E n) : E n :=
  (WithLp.equiv 2 _).symm (fun i => fderiv ℝ u x (EuclideanSpace.single i 1))

noncomputable def flux {n : ℕ} (p : ℝ) (v : E n) : E n :=
  if v = 0 then 0 else Real.rpow ‖v‖ (p - 2) • v

/-- The C¹ interior representative of a W¹,p weak solution. For a C¹
representative the distributional gradient is its classical gradient. -/
def IsPHarmonic {n : ℕ} (p : ℝ) (Ω : Set (E n)) (u : E n → ℝ) : Prop :=
  ContDiffOn ℝ 1 u Ω ∧
  MemLp u (ENNReal.ofReal p) (volume.restrict Ω) ∧
  MemLp (grad u) (ENNReal.ofReal p) (volume.restrict Ω) ∧
  ∀ φ : E n → ℝ, ContDiff ℝ ⊤ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    (∫ x in Ω, fderiv ℝ φ x (flux p (grad u x))) = 0

/-- Hausdorff dimension at most d, using the definition by countable
covers: the s-dimensional Hausdorff measure is zero for every s > d.
The number r i bounds the diameter of U i (rather than its radius). -/
def HausdorffDimensionAtMost {n : ℕ} (S : Set (E n)) (d : ℕ) : Prop :=
  ∀ s : ℝ, (d : ℝ) < s →
    ∀ δ ε : ℝ, 0 < δ → 0 < ε →
      ∃ (U : ℕ → Set (E n)) (r : ℕ → ℝ),
        S ⊆ ⋃ i, U i ∧
        (∀ i, 0 ≤ r i ∧ r i ≤ δ ∧ ∀ x ∈ U i, ∀ y ∈ U i, dist x y ≤ r i) ∧
        Summable (fun i => Real.rpow (r i) s) ∧
        (∑' i, Real.rpow (r i) s) < ε

def CriticalSetConjecture : Prop :=
  ∀ (n : ℕ) (p : ℝ), 1 < p → p < (n : ℝ) →
    ∀ (Ω : Set (E n)) (u : E n → ℝ),
      IsSmoothDomain Ω → IsPHarmonic p Ω u →
      (∃ x ∈ Ω, ∃ y ∈ Ω, u x ≠ u y) →
      HausdorffDimensionAtMost {x ∈ Ω | grad u x = 0} (n-2)

/-- Statement only; no proof is claimed. -/
theorem main : CriticalSetConjecture := by
  sorry

end OMA.S_mo_401577

