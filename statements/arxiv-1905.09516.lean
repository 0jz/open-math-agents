import Mathlib

/-!
# Finiteness of topological entropy for locally compact abelian groups

Source: https://arxiv.org/abs/1905.09516
Credit: @bufoproover

The general Addition Theorem asserts that for every locally compact Hausdorff abelian group
G, every continuous endomorphism φ of G, and every closed subgroup H with φ(H) ⊆ H,
the topological entropy of φ equals the sum of the topological entropies of its restriction
to H and its induced endomorphism on G/H. The subgroup has the subspace topology and the
quotient has the quotient topology. Invariance means forward invariance, not φ(H) = H.

For a compact neighborhood U of the identity and a positive integer n, the nth cotrajectory
Cₙ(φ, U) is the intersection of the preimages of U under the iterates numbered 0 through n − 1,
with iterate 0 the identity map. The local entropy is the limsup, as n tends to infinity,
of −log(μ(Cₙ(φ, U)))/n, where μ is a left Haar measure on the Borel sets and log is the natural
logarithm. The topological entropy is the supremum over all compact identity neighborhoods.
The formalization writes the group additively, indexes the positive lengths by n + 1 for
n : ℕ, and uses a choice of Haar measure separately on each group. Cotrajectories have
positive finite Haar measure. The limsup is taken in the extended reals and the resulting
nonnegative entropy is expressed in the extended nonnegative reals, allowing infinity.
-/

namespace OMA.S_arxiv_1905_09516

open MeasureTheory

noncomputable def haarTopologicalEntropy {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [LocallyCompactSpace G] [T2Space G]
    (f : G → G) : ENNReal :=
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.addHaar
  ⨆ U : {U : Set G // IsCompact U ∧ U ∈ nhds (0 : G)},
    (Filter.limsup
      (fun n : ℕ =>
        let C : Set G :=
          ⋂ i : Fin (n + 1), Set.preimage (Nat.iterate f i.val) U.val
        let rate : ℝ := -Real.log (μ C).toReal / ((n + 1 : ℕ) : ℝ)
        (rate : EReal))
      Filter.atTop).toENNReal

theorem main :
    ∀ (G : Type*) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
      [LocallyCompactSpace G] [T2Space G] (φ : G →+ G), Continuous φ →
      ∀ (H : AddSubgroup G) (hH : IsClosed (H : Set G)) (hφH : H ≤ H.comap φ),
        letI : Fact (IsClosed (H : Set G)) := ⟨hH⟩
        letI : LocallyCompactSpace H := hH.isClosedEmbedding_subtypeVal.locallyCompactSpace
        haarTopologicalEntropy (G := G) φ =
          haarTopologicalEntropy (G := ↥H)
              (fun x : H => ⟨φ x.val, hφH x.property⟩) +
            haarTopologicalEntropy (G := G ⧸ H) (QuotientAddGroup.map H H φ hφH) := by
  sorry

end OMA.S_arxiv_1905_09516
