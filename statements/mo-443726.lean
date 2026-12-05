import Mathlib

/-!
# A measure of non-reflexivity of Banach spaces

Source: https://mathoverflow.net/questions/443726
Credit: @bufoproover

For a Banach space X, define γ(X) as the real supremum of the absolute
differences between the two iterated limits of x*_m(x_n). The sequences x_n
and x*_m lie in the closed unit balls of X and its continuous dual,
respectively, and are indexed by the natural numbers starting at zero.
A pair of sequences contributes to the supremum only when the inner limit
exists at every fixed index in each order and both outer limits exist.
These are sequential limits in the scalar field, and the absolute
difference is the scalar norm of the difference.

Question 1 asks whether γ(X) is either 1 or 2 for every non-reflexive
Banach space X. Question 2 asks whether, for every real t in the closed
interval [1, 2], some Banach space X satisfies γ(X) = t.

The theorem records the affirmative answer to Question 2 and the resulting
negative answer to Question 1: by the vanishing of γ on reflexive spaces
noted in the source, any witness for an interior value is a counterexample
to the proposed dichotomy.

The scalar field, left implicit in the source, may be real or complex.
For each t, a witness over either field suffices. Non-reflexivity means
that the canonical map to the continuous bidual is not surjective.
The statement is polymorphic in the universes of the underlying spaces.
-/

namespace OMA.S_mo_443726

open Filter

noncomputable def gamma (𝕜 : Type) [RCLike 𝕜]
    (X : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X] : ℝ :=
  sSup {d : ℝ |
    ∃ (x : ℕ → X) (f : ℕ → StrongDual 𝕜 X)
      (a b : ℕ → 𝕜) (A B : 𝕜),
      (∀ n, x n ∈ Metric.closedBall (0 : X) 1) ∧
      (∀ m, f m ∈ Metric.closedBall (0 : StrongDual 𝕜 X) 1) ∧
      (∀ n, Tendsto (fun m => f m (x n)) atTop (nhds (a n))) ∧
      (∀ m, Tendsto (fun n => f m (x n)) atTop (nhds (b m))) ∧
      Tendsto a atTop (nhds A) ∧
      Tendsto b atTop (nhds B) ∧
      d = ‖A - B‖}

theorem main :
    (¬ (∀ (𝕜 : Type) [RCLike 𝕜] (X : Type*) [NormedAddCommGroup X]
        [NormedSpace 𝕜 X] [CompleteSpace X],
      ¬ Function.Surjective (fun x : X => NormedSpace.inclusionInDoubleDual 𝕜 X x) →
        gamma 𝕜 X = 1 ∨ gamma 𝕜 X = 2)) ∧
    (∀ t ∈ Set.Icc (1 : ℝ) 2,
      ∃ (𝕜 : Type) (h𝕜 : RCLike 𝕜) (X : Type*) (hX : NormedAddCommGroup X),
        letI : RCLike 𝕜 := h𝕜
        letI : NormedAddCommGroup X := hX
        ∃ (hS : NormedSpace 𝕜 X) (_ : CompleteSpace X),
          letI : NormedSpace 𝕜 X := hS
          gamma 𝕜 X = t) := by
  sorry

end OMA.S_mo_443726
