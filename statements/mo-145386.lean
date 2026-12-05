import Mathlib

/-!
# Quasi-isometry of giant components in Erdos-Renyi graphs

Source: https://mathoverflow.net/questions/145386
Credit: @bufoproover

Fix a real number c > 1. Draw two independent graphs G₁ and G₂ from G(n, c/n),
and let C₁ and C₂ be their giant components. Are C₁ and C₂ quasi-isometric
with high probability as n tends to infinity, with constants independent of n?
The source also suggests that the question may make sense at c = 1, but the
statement here is for c > 1.

For each n, the vertex labels are 0 through n − 1. Within each graph the edges
are independent Bernoulli trials on unordered pairs of distinct labels. To
define the law for all natural n, c/n is clipped to [0, 1], with division by
zero interpreted as zero. In each graph we take a component of maximum vertex
count, breaking ties in favor of the component containing the smallest label
among the tied components. At n = 0 we use the empty vertex set.

A solution consists of a map f from C₁ to C₂ and a map in the reverse direction.
For every pair x, y of vertices of C₁, the forward map must satisfy
(1/C) d₁(x,y) − L ≤ d₂(f(x),f(y)) ≤ C d₁(x,y) + L, where d₁ and d₂ are
shortest-path distances in the respective induced component graphs. The
reverse map satisfies the same bounds with the roles interchanged. There is
no coarse-surjectivity or inverse requirement. The real constants C ≥ 1 and
L ≥ 0 may depend on c but are fixed before taking the limit. With high
probability means that the probability of the existence of both maps tends
to one.
-/

namespace OMA.S_mo_145386

open Filter

noncomputable def giantVerts {n : ℕ} (G : SimpleGraph (Fin n)) : Set (Fin n) :=
  let component (v : Fin n) : Set (Fin n) := (G.connectedComponentMk v).supp
  {x | ∃ v : Fin n,
    (∀ w : Fin n, (component w).ncard ≤ (component v).ncard) ∧
    (∀ w : Fin n, (component w).ncard = (component v).ncard → v ≤ w) ∧
    x ∈ component v}

def HasDistanceBounds {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W)
    (C L : ℝ) : Prop :=
  ∃ f : V → W, ∀ x y : V,
    (1 / C) * (G.dist x y : ℝ) - L ≤ (H.dist (f x) (f y) : ℝ) ∧
    (H.dist (f x) (f y) : ℝ) ≤ C * (G.dist x y : ℝ) + L

theorem main : ∀ c : ℝ, 1 < c →
    ∃ C L : ℝ, 1 ≤ C ∧ 0 ≤ L ∧
      Tendsto (fun n : ℕ =>
        let μ := SimpleGraph.binomialRandom (Fin n)
          (Set.projIcc (0 : ℝ) 1 zero_le_one (c / (n : ℝ)))
        (μ.prod μ).real {g |
          let G := g.1.induce (giantVerts g.1)
          let H := g.2.induce (giantVerts g.2)
          HasDistanceBounds G H C L ∧ HasDistanceBounds H G C L})
        atTop (nhds (1 : ℝ)) := by
  sorry

end OMA.S_mo_145386
