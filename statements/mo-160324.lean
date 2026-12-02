import Mathlib

/-!
# $f,g , |f|f, |g|g \in A(\mathbb R) \ \text{(Banach algebra)} \implies \left\|f|f|- g|g|\right\|\leq C \left \|f-g\right \|$?

Source: https://mathoverflow.net/questions/160324
Credit: @bufoproover

For a complex-valued function on ℝ, use the Fourier transform
$f̂(y)=\int_{\mathbb R} f(x)e^{-2\pi ixy}\,dx$ for $y\in\mathbb R$.
All integrals and $L^1$ conditions use Lebesgue measure on ℝ. The space
$A(\mathbb R)$ consists of the $L^1$ functions whose Fourier transforms
are also in $L^1$. We use the continuous representatives of these
$L^1$ classes and retain the $L^1$ condition on the functions themselves.
The norm on this space is $\|f\|_A=\int_{\mathbb R}|f̂(\xi)|\,d\xi$,
where the absolute value is complex modulus.

Fix any real $M>0$. Let $B_M$ consist of the $f\in A(\mathbb R)$ such
that $f|f|\in A(\mathbb R)$ and $\|f\|_A\leq M$, with products and
differences taken pointwise. The question is whether a finite real
constant $C$, allowed to depend on $M$ but not on $f$ or $g$, satisfies
$\|f|f|-g|g|\|_A\leq C\|f-g\|_A$ for all $f,g\in B_M$. The negative
answer is stated in counterexample form: for every such $M$ and every
real $C$, there are $f,g\in B_M$ that strictly violate the estimate.
-/

namespace OMA.S_mo_160324

open MeasureTheory
open scoped FourierTransform

def A : Set (ℝ → ℂ) :=
  {f | Continuous f ∧ Integrable f volume ∧
    Integrable (𝓕 f : ℝ → ℂ) volume}

noncomputable def fourierNorm (f : ℝ → ℂ) : ℝ :=
  ∫ ξ : ℝ, ‖(𝓕 f : ℝ → ℂ) ξ‖ ∂volume

noncomputable def mulAbs (f : ℝ → ℂ) : ℝ → ℂ :=
  fun x => f x * Complex.ofReal ‖f x‖

def B (M : ℝ) : Set (ℝ → ℂ) :=
  {f | f ∈ A ∧ mulAbs f ∈ A ∧ fourierNorm f ≤ M}

theorem main :
    ∀ M : ℝ, 0 < M → ∀ C : ℝ,
      ∃ f g : ℝ → ℂ, f ∈ B M ∧ g ∈ B M ∧
        C * fourierNorm (f - g) < fourierNorm (mulAbs f - mulAbs g) := by
  sorry

end OMA.S_mo_160324
