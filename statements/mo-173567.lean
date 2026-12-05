import Mathlib

/-!
# The geometric shape of domains of flows

Source: https://mathoverflow.net/questions/173567
Credit: @bufoproover

For a smooth vector field X on a noncompact smooth manifold M, the maximal
flow domain is the union of {p} × Iₚ over p ∈ M, where Iₚ is the maximal
open interval containing zero on which the integral curve starting at p
exists. If the domain contains M × (-ε, ε) for some ε > 0, the flow is
complete. On a compact manifold such a uniform strip always exists.

The question is to characterize the possible domains of incomplete flows
on a prescribed M and to determine what is required beyond the absence
of a uniform strip. The characterization below uses an equivalence relation
on M × ℝ invariant under simultaneous translation of both time coordinates.
Each class meets the zero-time slice in at most one point. The union of
the classes that meet that slice must be exactly U, and the map sending
a point to the spatial coordinate of that intersection must be smooth
on some open neighborhood of the zero-time slice.

In particular, if (p, s) belongs to U, the fiber at the point paired with
(p, s) on the zero-time slice must be the fiber at p translated by -s.
This is a restriction beyond non-uniform width: on ℝ, the fibers
(-exp(-p²), exp(-p²)) have no uniform strip, but translating any such
fiber by a nonzero time in it gives a fiber not centered at zero.

Manifolds are finite-dimensional, real, Hausdorff, second-countable,
and without boundary. Vector fields are smooth sections of the tangent
bundle. Pairs are ordered as (initial point, time). Time fibers are open
intervals containing zero and may be unbounded on either side. A time t
belongs to the maximal fiber at p if some open interval containing zero
and t carries an integral curve with value p at zero. Values of the Lean
curve outside that interval are ignored. Realizability requires equality
with the maximal domain, not merely a flow restricted to U. An incomplete
flow is one whose maximal domain is not all of M × ℝ.
-/

namespace OMA.S_mo_173567

open scoped Manifold ContDiff

def maximalFlowDomain {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    (X : (p : M) → TangentSpace (𝓘(ℝ, E)) p) : Set (M × ℝ) :=
  {a | ∃ J : Set ℝ, IsOpen J ∧ Set.OrdConnected J ∧ 0 ∈ J ∧ a.2 ∈ J ∧
    ∃ γ : ℝ → M, γ 0 = a.1 ∧ IsMIntegralCurveOn (I := 𝓘(ℝ, E)) γ X J}

def hasSmoothTimeRelation {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] (U : Set (M × ℝ)) : Prop :=
  ∃ R : Setoid (M × ℝ),
    (∀ (a b : M × ℝ) (s : ℝ),
      R.r (a.1, a.2 + s) (b.1, b.2 + s) ↔ R.r a b) ∧
    (∀ p q : M, R.r (p, (0 : ℝ)) (q, (0 : ℝ)) → p = q) ∧
    (∀ a : M × ℝ, a ∈ U ↔ ∃ q : M, R.r a (q, (0 : ℝ))) ∧
    ∃ (W : Set (M × ℝ)) (f : M × ℝ → M),
      IsOpen W ∧
      (∀ p : M, (p, (0 : ℝ)) ∈ W) ∧
      ContMDiffOn ((𝓘(ℝ, E)).prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, E)) ∞ f W ∧
      (∀ a ∈ W, R.r a (f a, (0 : ℝ)))

theorem main :
    ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] (M : Type*) [TopologicalSpace M] [T2Space M]
      [SecondCountableTopology M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
      (U : Set (M × ℝ)),
      ¬ IsCompact (Set.univ : Set M) →
      IsOpen U →
      (∀ p : M, (p, (0 : ℝ)) ∈ U) →
      (∀ p : M, Set.OrdConnected {t : ℝ | (p, t) ∈ U}) →
      ((U ≠ Set.univ ∧
          ∃ X : (p : M) → TangentSpace (𝓘(ℝ, E)) p,
            ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent ∞
              (fun p => (⟨p, X p⟩ : TangentBundle (𝓘(ℝ, E)) M)) ∧
            maximalFlowDomain (E := E) X = U) ↔
        ((¬ ∃ ε : ℝ, 0 < ε ∧
            Set.prod (Set.univ : Set M) (Set.Ioo (-ε) ε) ⊆ U) ∧
          hasSmoothTimeRelation (E := E) U)) := by
  sorry

end OMA.S_mo_173567
