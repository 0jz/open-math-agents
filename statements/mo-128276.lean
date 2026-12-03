import Mathlib.Probability.HasLaw
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Process.Adapted
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology

/-!
# When is an ODE a good approximation to an SDE?

Source: https://mathoverflow.net/questions/128276

Fix a standard Brownian motion in positive finite dimension. For each event `F` in
continuous path space, the statement characterizes when the proposed inequality holds
for every smooth weak Itô SDE and every event `E` satisfying the smooth reconstruction
premise. The characterization is that the Brownian path belongs to `F` almost surely.
This condition gives the inequality for arbitrary path laws on the probability space.
The final clause tests the closed-set conjecture with a closed `F` of positive
Brownian probability and an `E` that contains a smooth path. The exhibited `F` is closed for uniform convergence on the
entire half-line because it is defined by an evaluation.

Diffusion coefficients take invertible values, as required to define the displayed
reconstruction on all smooth paths. Smoothness refers to the maps into the space of
linear maps and into the state space, respectively. The stochastic integral in the
weak equation is expressed as the limit in probability of left-endpoint sums, the
Itô convention for continuous adapted integrands. The initial value is unrestricted.
An event is required to have measurable preimage in the completion of the underlying
probability space. Continuous processes are represented by continuous-path versions.
-/

namespace OMA.S_mo_128276

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

universe u

abbrev State (d : ℕ) := Fin d → ℝ

abbrev Path (d : ℕ) := C(ℝ≥0, State d)

instance (d : ℕ) : MeasurableSpace (Path d) := borel _

instance (d : ℕ) : BorelSpace (Path d) := ⟨rfl⟩

abbrev Diffusion (d : ℕ) := State d → (State d ≃L[ℝ] State d)

abbrev Drift (d : ℕ) := State d → State d

variable {d : ℕ} {Ω : Type u} [mΩ : MeasurableSpace Ω]

/-- The density of the real standard normal distribution with respect to Lebesgue measure. -/
noncomputable def standardNormalDensity (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(x ^ 2) / 2) / Real.sqrt (2 * Real.pi))

noncomputable def standardNormal : Measure ℝ := volume.withDensity standardNormalDensity

/-- Brownian motion relative to the filtration, with independent standard coordinates. -/
structure StandardBrownian (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (W : Ω → Path d) : Prop where
  adapted : Adapted ℱ (fun t ω ↦ W ω t)
  startsAtZero : ∀ᵐ ω ∂P, W ω 0 = 0
  incrementLaw : ∀ (s t : ℝ≥0), s < t → ∀ i : Fin d,
    HasLaw (fun ω ↦ (W ω t i - W ω s i) / Real.sqrt ((t : ℝ) - (s : ℝ))) standardNormal P
  independentCoordinates : ∀ (s t : ℝ≥0), s ≤ t →
    iIndepFun (fun (i : Fin d) ω ↦ W ω t i - W ω s i) P
  independentPast : ∀ (s t : ℝ≥0), s ≤ t →
    Indep (ℱ s) (MeasurableSpace.comap (fun ω ↦ W ω t - W ω s) inferInstance) P

/-- The `j`th time of the partition of `[0,t]` into `m + 1` equal intervals. -/
noncomputable def partitionTime (t : ℝ≥0) (m j : ℕ) : ℝ≥0 := t * j / (m + 1)

/-- The adapted continuous solution and the integral equation at every time. -/
def WeakSolution (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (W X : Ω → Path d)
    (σ : Diffusion d) (b : Drift d) : Prop :=
  Adapted ℱ (fun t ω ↦ X ω t) ∧
  ∀ t : ℝ≥0, TendstoInMeasure P
    (fun (m : ℕ) ω ↦ ∑ j ∈ Finset.range (m + 1),
      σ (X ω (partitionTime t m j))
        (W ω (partitionTime t m (j + 1)) - W ω (partitionTime t m j))) atTop
    (fun ω ↦ X ω t - X ω 0 - ∫ s in (0 : ℝ)..(t : ℝ), b (X ω s.toNNReal))

/-- Reparametrization by real time, extended constantly to negative times. -/
noncomputable def realTime (f : Path d) (s : ℝ) : State d := f s.toNNReal

def SmoothPath (f : Path d) : Prop := ContDiffOn ℝ 1 (realTime f) (Ici 0)

/-- The pointwise formula for the smooth reconstruction in the question. -/
noncomputable def reconstruction (σ : Diffusion d) (b : Drift d) (f : Path d)
    (t : ℝ≥0) : State d :=
  ∫ s in (0 : ℝ)..(t : ℝ),
    (σ (realTime f s)).symm (derivWithin (realTime f) (Ici 0) s - b (realTime f s))

/-- Every smooth path in `E` has its reconstruction in `F`. -/
def ReconstructsInto (σ : Diffusion d) (b : Drift d) (E F : Set (Path d)) : Prop :=
  ∀ f ∈ E, SmoothPath f → ∃ w ∈ F, ∀ t, w t = reconstruction σ b f t

/-- Events whose preimages are measurable in the completed probability space. -/
def PathEvent (P : Measure Ω) (X : Ω → Path d) (E : Set (Path d)) : Prop :=
  NullMeasurableSet (X ⁻¹' E) P

/-- Closedness in the topology of uniform convergence on the whole half-line. -/
def UniformClosed (F : Set (Path d)) : Prop :=
  @IsClosed _ (TopologicalSpace.induced
    (fun f : Path d ↦ UniformFun.ofFun (fun t ↦ f t))
    (UniformFun.topologicalSpace ℝ≥0 (State d))) F

/-- Uniform sufficiency of `F` for the weak equations in the question. -/
def Sufficient (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (W : Ω → Path d)
    (F : Set (Path d)) : Prop :=
  ∀ (X : Ω → Path d) (σ : Diffusion d) (b : Drift d),
    Measurable X → ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x ↦ (σ x).toContinuousLinearMap) →
    ContDiff ℝ (↑(⊤ : ℕ∞)) b →
    WeakSolution P ℱ W X σ b →
    ∀ E : Set (Path d), PathEvent P X E → ReconstructsInto σ b E F →
      P (X ⁻¹' E) ≤ P (W ⁻¹' F)

/-- The constant identity diffusion and the zero drift give the additive equation. -/
noncomputable def identityDiffusion : Diffusion d := fun _ ↦ ContinuousLinearEquiv.refl ℝ (State d)

def zeroDrift : Drift d := fun _ ↦ 0

theorem main :
    ∀ (d : ℕ), 0 < d →
    ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ℱ : Filtration ℝ≥0 mΩ) (W : Ω → Path d),
      Measurable W → StandardBrownian P ℱ W →
      (∀ F : Set (Path d), PathEvent P W F →
        (Sufficient P ℱ W F ↔ P (W ⁻¹' F) = 1) ∧
        (P (W ⁻¹' F) = 1 → ∀ (X : Ω → Path d) (E : Set (Path d)),
          P (X ⁻¹' E) ≤ P (W ⁻¹' F))) ∧
      (∃ E F : Set (Path d), PathEvent P W E ∧ PathEvent P W F ∧ UniformClosed F ∧
        (0 : Path d) ∈ E ∧ (0 : Path d) ∈ F ∧
        WeakSolution P ℱ W W identityDiffusion zeroDrift ∧
        ReconstructsInto identityDiffusion zeroDrift E F ∧
        0 < P (W ⁻¹' F) ∧ P (W ⁻¹' F) < P (W ⁻¹' E)) := by sorry

end OMA.S_mo_128276
