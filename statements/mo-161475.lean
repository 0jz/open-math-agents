import Mathlib

/-!
# Do all $L^{\infty}(\mu)$ spaces have the Grothendieck property?

Source: https://mathoverflow.net/questions/161475
Credit: @bufoproover

For an arbitrary measure space $(\Omega,\Sigma,\mu)$, does
$L^{\infty}(\Omega,\Sigma,\mu)$ have the Grothendieck property? The source
notes that the answer is affirmative for localizable measure spaces and
suggests a possible counterexample using the Bourgain–Delbaen space,
a separable $\mathcal{L}_{\infty}$ space with the Schur property whose
bidual is complemented in some $L^{\infty}(\mu)$.

The statement gives the affirmative answer without assuming localizability.
Here $L^{\infty}$ is the real space of essentially bounded measurable
functions modulo equality almost everywhere. For every sequence `f` in its
continuous dual, indexed by the natural numbers starting at zero, and
every `g` in that dual, if `f n x` converges to `g x` for every `x` in
$L^{\infty}$, then `Φ (f n)` converges to `Φ g` for every continuous linear
functional `Φ` on the dual equipped with its operator norm. All scalar
limits are taken in ℝ.
-/

namespace OMA.S_mo_161475

open Filter

theorem main :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
      (f : ℕ → StrongDual ℝ (MeasureTheory.Lp ℝ ⊤ μ))
      (g : StrongDual ℝ (MeasureTheory.Lp ℝ ⊤ μ)),
      (∀ x : MeasureTheory.Lp ℝ ⊤ μ,
        Tendsto (fun n => f n x) atTop (nhds (g x))) →
      ∀ Φ : StrongDual ℝ (StrongDual ℝ (MeasureTheory.Lp ℝ ⊤ μ)),
        Tendsto (fun n => Φ (f n)) atTop (nhds (Φ g)) := by
  sorry

end OMA.S_mo_161475
