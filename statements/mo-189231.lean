import Mathlib

/-!
# TCAs (total combinatory algebras) with oracles

Source: https://mathoverflow.net/questions/189231
Credit: @bufoproover

Is there a natural, non-trivial example of a TCA (total combinatory algebra, cf. pca)
with a natural notion of an oracle?

The example is the computably enumerable part of Scott's graph model, as in
Section 7 of Golov and Terwijn's Embeddings between Partial Combinatory Algebras.
The base carrier consists of all computably enumerable subsets of the natural
numbers. Natural numbers and binary bit positions start at zero. The finite
set `D_d` consists of the positions of the 1 bits of `d`, so `D_0` is empty.
Graph application of `A` to `B` returns the set of all `n` for which there is a
`d` with `Nat.pair n d` in `A` and `D_d` contained in `B`. The output index
comes first in the pair.

Nontrivial means that the carrier has at least two distinct elements.
Application is total on a carrier when it returns an element of that carrier
for every pair of its elements. The combinators `K` and `S` belong to the
carrier and satisfy `K A B = A` and `S A B C = (A C) (B C)` for all inputs in
the carrier, with juxtaposition denoting left-associated graph application.

An oracle is any subset `X` of the natural numbers. Graph application to `X`
uses finite positive membership witnesses. Adjoining `X` means taking the
least collection containing the base carrier and `X` and closed under graph
application. This gives a total combinatory algebra with the same application
and the same `K` and `S`, and at least one oracle gives a proper extension.
-/

namespace OMA.S_mo_189231

def finiteSet (d : ℕ) : Finset ℕ :=
  (Nat.bitIndices d).toFinset

def graphApp (A B : Set ℕ) : Set ℕ :=
  {n | ∃ d : ℕ, Nat.pair n d ∈ A ∧ (finiteSet d : Set ℕ) ⊆ B}

def ceSets : Set (Set ℕ) :=
  {A | REPred (fun n : ℕ => n ∈ A)}

def GraphClosed (C : Set (Set ℕ)) : Prop :=
  ∀ A ∈ C, ∀ B ∈ C, graphApp A B ∈ C

def adjoinOracle (X : Set ℕ) : Set (Set ℕ) :=
  Set.sInter {C : Set (Set ℕ) | ceSets ⊆ C ∧ X ∈ C ∧ GraphClosed C}

def IsNontrivialGraphTCA (C : Set (Set ℕ)) (K S : Set ℕ) : Prop :=
  C.Nontrivial ∧ GraphClosed C ∧ K ∈ C ∧ S ∈ C ∧
    (∀ A ∈ C, ∀ B ∈ C, graphApp (graphApp K A) B = A) ∧
    (∀ A ∈ C, ∀ B ∈ C, ∀ D ∈ C,
      graphApp (graphApp (graphApp S A) B) D =
        graphApp (graphApp A D) (graphApp B D))

theorem main :
    ∃ K S : Set ℕ,
      IsNontrivialGraphTCA ceSets K S ∧
      (∀ X : Set ℕ,
        ceSets ⊆ adjoinOracle X ∧ X ∈ adjoinOracle X ∧
          IsNontrivialGraphTCA (adjoinOracle X) K S) ∧
      (∃ X : Set ℕ, ceSets < adjoinOracle X) := by
  sorry

end OMA.S_mo_189231
