import Mathlib

/-!
# About the space of function used in the harmonic extensions for elliptic problems involving the fractional laplacian

Source: https://mathoverflow.net/questions/201331
Credit: @bufoproover

Let N be a positive integer, let 0 < α < 2, and let H be the open half-space
of points z = (x, y) in ℝ^(N+1) with y > 0. The space X^α is the completion
of C_c^∞(closure H) in the norm given by the square root of the integral
over H of y^(1−α) times the squared Euclidean norm of the gradient.
Here C_c^∞(closure H) consists of restrictions of smooth, compactly supported
ambient functions. These functions need not vanish on the boundary.

Is X^α a function space in the following sense? For every sequence φ_n in
C_c^∞(closure H) that is Cauchy in this norm, is there a real-valued function
φ on H such that both of the following hold?

(i) The entire sequence φ_n converges pointwise to φ Lebesgue-almost
everywhere on H.

(ii) For each coordinate j = 1, …, N+1, the weak partial derivative of φ
in coordinate j exists and the classical partial derivatives of φ_n in
that coordinate converge to it in L²(H, y^(1−α) dx dy).

The weak derivative is defined for locally integrable functions by the
unweighted integration-by-parts identity against smooth test functions
with compact support contained in H. The limit and its weak derivatives
are represented by ambient functions whose values outside H are ignored.
Sequences are indexed by ℕ starting at zero. Coordinates are indexed by
Fin (N + 1) starting at zero, with the last coordinate equal to y.
The theorem states the affirmative answer to the question as posed.
-/

namespace OMA.S_mo_201331

open MeasureTheory Filter

abbrev Ambient (N : ℕ) := EuclideanSpace ℝ (Fin (N + 1))

def halfSpace (N : ℕ) : Set (Ambient N) :=
  {z | 0 < z (Fin.last N)}

noncomputable def halfVolume (N : ℕ) : Measure (Ambient N) :=
  volume.restrict (halfSpace N)

noncomputable def weightedVolume (N : ℕ) (α : ℝ) : Measure (Ambient N) :=
  (halfVolume N).withDensity
    (fun z => ENNReal.ofReal (Real.rpow (z (Fin.last N)) (1 - α)))

noncomputable def energyNorm {N : ℕ} (α : ℝ) (f : Ambient N → ℝ) : ℝ :=
  Real.sqrt (∫ z, ‖gradient f z‖ ^ (2 : ℕ) ∂(weightedVolume N α))

def HasWeakPartial {N : ℕ} (f g : Ambient N → ℝ) (j : Fin (N + 1)) : Prop :=
  LocallyIntegrableOn f (halfSpace N) volume ∧
  LocallyIntegrableOn g (halfSpace N) volume ∧
  ∀ ψ : TestFunction (⊤ : TopologicalSpace.Opens (Ambient N)) ℝ (⊤ : ENat),
    tsupport (ψ : Ambient N → ℝ) ⊆ halfSpace N →
    (∫ z, f z * (gradient (ψ : Ambient N → ℝ) z) j ∂(halfVolume N)) =
      -(∫ z, g z * ψ z ∂(halfVolume N))

theorem main :
    ∀ (N : ℕ), 0 < N → ∀ (α : ℝ), 0 < α → α < 2 →
    ∀ u : ℕ → TestFunction (⊤ : TopologicalSpace.Opens (Ambient N)) ℝ (⊤ : ENat),
      (∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ m n : ℕ, k ≤ m → k ≤ n →
        energyNorm (N := N) α (fun z => u m z - u n z) < ε) →
      ∃ φ : Ambient N → ℝ,
        (∀ᵐ z ∂(halfVolume N), Tendsto (fun n => u n z) atTop (nhds (φ z))) ∧
        ∀ j : Fin (N + 1), ∃ g : Ambient N → ℝ,
          HasWeakPartial (N := N) φ g j ∧
          MemLp g 2 (weightedVolume N α) ∧
          (∀ n, MemLp (fun z => (gradient (u n : Ambient N → ℝ) z) j)
            2 (weightedVolume N α)) ∧
          Tendsto
            (fun n => eLpNorm (fun z => (gradient (u n : Ambient N → ℝ) z) j - g z)
              2 (weightedVolume N α))
            atTop (nhds 0) := by
  sorry

end OMA.S_mo_201331
