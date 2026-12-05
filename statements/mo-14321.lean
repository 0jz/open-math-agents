import Mathlib

/-!
# When deRham curve is bijection?

Source: https://mathoverflow.net/questions/14321
Credit: @bufoproover

Let I be the closed real interval [0, 1], and let M = I × I have the
Euclidean metric inherited from the plane. Given two strict contractions
d₀ and d₁ from M to itself, under what conditions is the image of their
de Rham curve the graph of a bijection from I onto I?

For each t ∈ I, use its binary expansions with digits in {0, 1}. In Lean,
digit b n has weight 2⁻⁽ⁿ⁺¹⁾. For each expansion take the limit, as n tends
to infinity, of the composition of the first n maps applied to any
starting point of M. The first digit gives the outermost map and the empty
composition is the identity. The image K consists of all these limits.
Both expansions of an interior dyadic parameter are allowed, with no
requirement that their limits agree. The endpoints 0 and 1 are coded by
the all-zero and all-one sequences, respectively. The graph must consist
of exactly the pairs (x, f x) for x ∈ I and a bijection f : I → I; the
binary parameter need not be x, and continuity in that parameter is not
required.

The criterion stated here is that d₀(K) and d₁(K) intersect and that each
coordinate projection satisfies the following test: it attains both 0
and 1 on K, and for every ε > 0 there is a δ > 0 such that any two points
of K at distance at least ε have projected distance at least δ. The
distance condition is vacuous if there are no such pairs.
-/

namespace OMA.S_mo_14321

open unitInterval

abbrev UnitSquare := WithLp 2 (I × I)

def IsCodeLimit (d : Fin 2 → UnitSquare → UnitSquare) (b : ℕ → Fin 2)
    (p : UnitSquare) : Prop :=
  ∀ z : UnitSquare,
    Filter.Tendsto (fun n : ℕ => Fin.foldr n (fun i => d (b i.val)) z)
      Filter.atTop (nhds p)

def codedAttractor (d : Fin 2 → UnitSquare → UnitSquare) : Set UnitSquare :=
  {p | ∃ (t : I) (b : ℕ → Fin 2),
    Real.ofDigits b = (t : ℝ) ∧ IsCodeLimit d b p}

def EndpointSeparation (K : Set UnitSquare) (π : UnitSquare → I) : Prop :=
  0 ∈ π '' K ∧ 1 ∈ π '' K ∧
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ K, ∀ y ∈ K, ε ≤ dist x y → δ ≤ dist (π x) (π y)

theorem main : ∀ (d : Fin 2 → UnitSquare → UnitSquare)
    (_hd : ∀ i : Fin 2, ∃ r : NNReal, ContractingWith r (d i)),
    let K := codedAttractor d
    (∃ f : I → I, Function.Bijective f ∧
      WithLp.ofLp '' K = Set.range (fun x : I => (x, f x))) ↔
    ((d 0 '' K) ∩ (d 1 '' K)).Nonempty ∧
      EndpointSeparation K WithLp.fst ∧
      EndpointSeparation K WithLp.snd := by
  sorry

end OMA.S_mo_14321
