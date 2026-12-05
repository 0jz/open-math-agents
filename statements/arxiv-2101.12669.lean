import Mathlib

/-!
# Characteristic measures for language stable subshifts

Source: https://arxiv.org/abs/2101.12669
Credit: @bufoproover

Cyr and Kra, Theorem 1.1: Every language stable subshift supports a
characteristic measure.

Give the finite alphabet `A` the discrete topology and the space of
bi-infinite sequences `ℤ → A` the product topology. The shift sends `x`
to the sequence with coordinate `x (i + 1)` at `i`; its inverse uses
`i - 1`. A subshift `X` is a nonempty closed subset preserved by both
maps, with the subspace topology.

A word of length `n` occurs in `X` if it is the block at coordinates
`i, ..., i + n - 1` in some point of `X`, for some `i : ℤ`. A word is
minimal forbidden if it does not occur but every strictly shorter
contiguous subword does. The empty word occurs in every nonempty subshift.
By Definition 4.1, `X` is language stable if the set of positive lengths
with no minimal forbidden word has upper Banach density one. This density
is the limsup, as the positive interval length `N` tends to infinity,
of the supremum over `k : ℕ` of the proportion of those lengths in
`{k + 1, ..., k + N}`.

An automorphism is a homeomorphism of `X` onto itself that commutes with
the restricted shift. A characteristic measure is a probability measure
on the Borel sigma algebra of `X` whose pushforward under every
automorphism equals itself.
-/

namespace OMA.S_arxiv_2101_12669

open MeasureTheory

def WordOccurs {A : Type*} (X : Set (ℤ → A)) (w : List A) : Prop :=
  ∃ x ∈ X, ∃ i : ℤ,
    List.ofFn (fun j : Fin w.length => x (i + (j.val : ℤ))) = w

def IsMinimalForbidden {A : Type*} (X : Set (ℤ → A)) (w : List A) : Prop :=
  ¬ WordOccurs X w ∧
    ∀ u : List A, List.IsInfix u w → u.length < w.length → WordOccurs X u

noncomputable def upperBanachDensity (S : Set ℕ) : ℝ :=
  Filter.limsup
    (fun m : ℕ =>
      ⨆ k : ℕ, ((S ∩ Set.Ioc k (k + (m + 1))).ncard : ℝ) / ((m : ℝ) + 1))
    Filter.atTop

def LanguageStable {A : Type*} (X : Set (ℤ → A)) : Prop :=
  upperBanachDensity
    {n : ℕ | 0 < n ∧ ¬ ∃ w : List A, w.length = n ∧ IsMinimalForbidden X w} = 1

theorem main :
    ∀ (A : Type*) [Finite A] [TopologicalSpace A] [DiscreteTopology A]
      (X : Set (ℤ → A)),
      X.Nonempty →
      IsClosed X →
      (hshift : Set.MapsTo (translate (-1 : ℤ)) X X) →
      Set.MapsTo (translate (1 : ℤ)) X X →
      LanguageStable X →
      letI : MeasurableSpace ↥X := borel ↥X
      let σ : ↥X → ↥X := Set.MapsTo.restrict (translate (-1 : ℤ)) X X hshift
      ∃ μ : ProbabilityMeasure ↥X,
        ∀ e : ↥X ≃ₜ ↥X,
          Function.Commute (e : ↥X → ↥X) σ →
          Measure.map (e : ↥X → ↥X) (μ : Measure ↥X) = (μ : Measure ↥X) := by
  sorry

end OMA.S_arxiv_2101_12669
