import Mathlib

/-!
# Uniformization theorem with boundary in the non-compact case

Source: https://mathoverflow.net/questions/369496
Credit: @bufoproover

Let Σ be a simply connected smooth two-dimensional manifold with nonempty,
connected boundary. The manifold is Hausdorff and second countable, and its
interior and boundary are those of its half-space manifold structure. Let g be
a smooth Riemannian metric on the interior of Σ, with no requirement that it
extend to the boundary. Suppose u : Σ → ℝ is smooth on all of Σ, strictly
positive and g-harmonic on the interior, and zero everywhere on the boundary.

Let H be the open upper half-plane {z ∈ ℂ | 0 < Im z}, with the Euclidean
metric, and let H̄ be {z ∈ ℂ | 0 ≤ Im z}, with the subspace topology. Must there
be a conformal equivalence f from the interior of Σ onto H that extends to a
homeomorphism from Σ onto H̄? The theorem states the affirmative assertion.

Harmonicity means that the Laplace–Beltrami operator vanishes at each interior
point. It is computed in the preferred extended chart at that point by the
coordinate divergence formula, with both coordinate indices ranging over
`Fin 2`, namely 0 and 1. A conformal equivalence is a smooth diffeomorphism
whose pullback of the Euclidean metric, computed in real and imaginary
coordinates, is a positive scalar multiple of g at every interior point.
No orientation is part of the data: Σ is orientable, and reflection across
the imaginary axis preserves both H and H̄, so a map of the opposite
orientation can be made orientation-preserving. The homeomorphism must
agree with f at every interior point.
-/

namespace OMA.S_mo_369496

open Manifold
open scoped BigOperators ContDiff Manifold Matrix

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def surfaceInterior (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] :
    TopologicalSpace.Opens M :=
  ⟨(𝓡∂ 2).interior M, by
    apply ModelWithCorners.isOpen_interior (n := 1)
    exact one_ne_zero⟩

abbrev SurfaceMetric (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] :=
  Bundle.ContMDiffRiemannianMetric (𝓡∂ 2) ∞ Plane
    (fun x : surfaceInterior M => TangentSpace (𝓡∂ 2) x)

abbrev ClosedUpperHalfPlane := {z : ℂ // 0 ≤ z.im}

noncomputable def laplaceBeltramiAt {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    (g : SurfaceMetric M) (u : M → ℝ) (x : surfaceInterior M) : ℝ :=
  let c : PartialEquiv (surfaceInterior M) Plane := extChartAt (𝓡∂ 2) x
  let invChart : Plane → surfaceInterior M := fun y => c.symm y
  let e : Fin 2 → Plane := fun i => EuclideanSpace.basisFun (Fin 2) ℝ i
  let d := fun y : Plane => mfderiv (𝓡 2) (𝓡∂ 2) invChart y
  let G : Plane → Matrix (Fin 2) (Fin 2) ℝ := fun y =>
    Matrix.of fun i j => g.toRiemannianMetric.inner (invChart y) (d y (e i)) (d y (e j))
  let ρ : Plane → ℝ := fun y => Real.sqrt (G y).det
  let U : Plane → ℝ := fun y => u (invChart y : M)
  let flux : Fin 2 → Plane → ℝ := fun i y =>
    ρ y * (∑ j : Fin 2, ((G y)⁻¹) i j * (fderiv ℝ U y) (e j))
  let y₀ := c x
  (∑ i : Fin 2, (fderiv ℝ (flux i) y₀) (e i)) / ρ y₀

theorem main :
    ∀ (M : Type*) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
      [SimplyConnectedSpace M],
      ((𝓡∂ 2).boundary M).Nonempty →
      IsConnected ((𝓡∂ 2).boundary M) →
      ∀ (g : SurfaceMetric M) (u : M → ℝ),
        ContMDiff (𝓡∂ 2) (modelWithCornersSelf ℝ ℝ) ∞ u →
        (∀ x : surfaceInterior M, laplaceBeltramiAt g u x = 0) →
        (∀ x : surfaceInterior M, 0 < u (x : M)) →
        (∀ x ∈ (𝓡∂ 2).boundary M, u x = 0) →
        ∃ f : Diffeomorph (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ)
            (surfaceInterior M) UpperHalfPlane ∞,
          (∀ x : surfaceInterior M,
            let D := mfderiv (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ)
              (fun p : surfaceInterior M => (f p : ℂ)) x
            ∃ a : ℝ, 0 < a ∧
              ∀ v w : TangentSpace (𝓡∂ 2) x,
                Complex.re (D v) * Complex.re (D w) +
                  Complex.im (D v) * Complex.im (D w) =
                    a * g.toRiemannianMetric.inner x v w) ∧
          ∃ F : M ≃ₜ ClosedUpperHalfPlane,
            ∀ x : surfaceInterior M, (F (x : M)).val = (f x : ℂ) := by
  sorry

end OMA.S_mo_369496
