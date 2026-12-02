import Mathlib

/-!
# Pointwise a.e. formulation of parabolic PDE, what if null set depends on test function?

Source: https://mathoverflow.net/questions/182279
Credit: @bufoproover

Let `T > 0` and let `V ⊂ H ⊂ V*` be a real Gelfand triple: `V` is a reflexive
Banach space, `H` is a Hilbert space, and the continuous linear inclusion
`i : V → H` is injective with dense range. The inclusion of `H` in the
continuous dual `V*` sends `h` to the functional `v ↦ ⟪h, i v⟫`.
No separability is assumed.

Let `u ∈ L²(0,T;V)` have weak time derivative `u_t ∈ L²(0,T;V*)`, and
let `f ∈ L²(0,T;V*)`. These are Bochner spaces, and pointwise evaluations
use representatives. The weak derivative is taken after including `V` in
`V*` through `H`, and is tested against smooth scalar functions with compact
support in `(0,T)`. No initial condition is specified. The forms `a(t; ·, ·)`
are continuous bilinear forms, uniformly bounded and coercive for
`t ∈ [0,T]`, and Lebesgue measurable in `t` for each fixed pair of vectors.

The equation is `⟨u_t(t), v⟩ + a(t; u(t), v) = ⟨f(t), v⟩`. In the usual
pointwise formulation there is one Lebesgue-null set `Z` such that the
equation holds for every `v ∈ V` and every `t ∈ [0,T] \ Z`. Does anything
go wrong if each fixed `v` is instead allowed its own null set? The statement
asserts that the fixed-test-vector formulation need not imply the formulation
with a single null set. Both almost-everywhere quantifiers use Lebesgue
measure restricted to `[0,T]`.
-/

namespace OMA.S_mo_182279

open MeasureTheory

def HasWeakTimeDerivative {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : ℝ) (i : V →L[ℝ] H) (u : ℝ → V)
    (ut : ℝ → (V →L[ℝ] ℝ)) : Prop :=
  ∀ (v : V) (φ : TestFunction
      (⟨Set.Ioo (0 : ℝ) T, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) ℝ ⊤),
    (∫ t in Set.Ioo (0 : ℝ) T,
      deriv (φ : ℝ → ℝ) t * inner ℝ (i (u t)) (i v)) =
      -(∫ t in Set.Ioo (0 : ℝ) T, φ t * ut t v)

theorem main :
    ¬ (∀ (T : ℝ), 0 < T →
      ∀ (V H : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
        [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        (i : V →L[ℝ] H),
        Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V) →
        Function.Injective i → DenseRange i →
        ∀ (a : ℝ → (V →L[ℝ] V →L[ℝ] ℝ)) (u : ℝ → V)
          (ut f : ℝ → (V →L[ℝ] ℝ)),
          let μ := volume.restrict (Set.Icc (0 : ℝ) T)
          let ν := volume.restrict (Set.Ioo (0 : ℝ) T)
          (∀ x y : V, AEMeasurable (fun t => a t x y) μ) →
          (∃ M : ℝ, 0 < M ∧ ∀ t ∈ Set.Icc (0 : ℝ) T, ‖a t‖ ≤ M) →
          (∃ c : ℝ, 0 < c ∧ ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ v : V,
            c * ‖v‖ ^ 2 ≤ a t v v) →
          MemLp u 2 ν → MemLp ut 2 ν → MemLp f 2 ν →
          HasWeakTimeDerivative T i u ut →
          (∀ v : V, ∀ᵐ t ∂μ, ut t v + a t (u t) v = f t v) →
          (∀ᵐ t ∂μ, ∀ v : V, ut t v + a t (u t) v = f t v)) := by
  sorry

end OMA.S_mo_182279
