import Mathlib

/-!
# Neighborhood-Bounded regular graphs

Source: https://mathoverflow.net/questions/462751
Credit: @bufoproover

An NBRG(n, k, λ) is a simple undirected graph on n vertices in which every
vertex has degree k and every pair of adjacent vertices has at least λ
common neighbors. There is no condition on nonadjacent pairs. The parameters
are natural numbers and the vertices are indexed by `Fin n`, from 0 up to
but not including n. No extra parameter inequalities are imposed; on the
empty vertex set the local conditions are vacuous.

The concrete existence question is whether an NBRG(24, 12, 7) exists. The
post gives no conjectured answer, so this part is stated affirmatively.
Any graph satisfying the conditions counts as a solution; it need not be
circulant or connected. The general question asks exactly which triples
(n, k, λ) admit an NBRG. ([mathoverflow.net](https://mathoverflow.net/questions/462751/neighborhood-bounded-regular-graphs))

The general classification is expressed by a numerical inclusion-exclusion
criterion. A forbidden pattern specifies the pairs that must be edges and
the pairs that must not be edges for a proposed neighborhood to have the
wrong size, or for two adjacent vertices to have too few common neighbors.
A collection of patterns contributes zero if its requirements conflict.
Otherwise it contributes a signed power of two, with one factor of two
for every unordered pair of distinct vertices left unspecified. The
criterion is that the resulting integer is positive.
-/

namespace OMA.S_mo_462751

def NBRG (n k lam : ℕ) : Prop := by
  classical
  exact ∃ G : SimpleGraph (Fin n),
    G.IsRegularOfDegree k ∧
      ∀ u v, G.Adj u v → lam ≤ Nat.card ↥(G.commonNeighbors u v)

noncomputable def admissibilityCount (n k lam : ℕ) : ℤ := by
  classical
  let vertices : Finset (Fin n) := Finset.univ
  let choices (v : Fin n) := (vertices.erase v).powerset
  let incident (v : Fin n) (a : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
    a.image (fun w => s(v, w))
  let requirements (v : Fin n) (a : Finset (Fin n)) :=
    (incident v a, incident v (vertices.erase v \ a))
  let badDegree := vertices.biUnion fun v =>
    ((choices v).filter (fun a => a.card ≠ k)).image (requirements v)
  let badOverlap := vertices.offDiag.biUnion fun e =>
    (((choices e.1).product (choices e.2)).filter (fun p =>
      e.2 ∈ p.1 ∧ e.1 ∈ p.2 ∧ (p.1 ∩ p.2).card < lam)).image fun p =>
        let a := requirements e.1 p.1
        let b := requirements e.2 p.2
        (a.1 ∪ b.1, a.2 ∪ b.2)
  exact (badDegree ∪ badOverlap).powerset.sum fun f =>
    let present := f.biUnion Prod.fst
    let absent := f.biUnion Prod.snd
    if present ∩ absent = ∅ then
      (-1 : ℤ) ^ f.card * (2 : ℤ) ^ (n.choose 2 - (present ∪ absent).card)
    else 0

theorem main :
    (∀ n k lam : ℕ, NBRG n k lam ↔ 0 < admissibilityCount n k lam) ∧
      NBRG 24 12 7 := by
  sorry

end OMA.S_mo_462751
