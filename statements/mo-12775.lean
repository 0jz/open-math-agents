import Mathlib

/-!
# A generalization of Boolean matrix multiplication for order-3 tensors

Source: https://mathoverflow.net/questions/12775
Credit: @bufoproover

The Boolean product of two square 0–1 matrices has entry `(i, j)` equal
to the disjunction over `k = 1, …, n` of `A(i, k) ∧ B(k, j)`. For the
adjacency matrix of a graph, its Boolean square records two-step
connections, and a connection whose endpoints are adjacent detects a
3-clique. ([mathoverflow.net](https://mathoverflow.net/questions/12775/a-generalization-of-boolean-matrix-multiplication-for-order-3-tensors))

For a 3-uniform hypergraph with adjacency tensor `A`, a triangle on
`i, j, k` consists of the three edges `{ℓ, i, j}`, `{ℓ, j, k}`, and
`{ℓ, k, i}` for some vertex `ℓ`. The Boolean tensor `T` records these
triangles by taking the disjunction over `ℓ = 1, …, n` of
`A(i, j, ℓ) ∧ A(j, ℓ, k) ∧ A(ℓ, k, i)`. An adjacency entry is 1 exactly
when its three indices form an edge, so repeated indices do not give
an edge. A 4-clique exists exactly when both `T(i, j, k)` and
`A(i, j, k)` are 1 for some triple. ([mathoverflow.net](https://mathoverflow.net/questions/12775/a-generalization-of-boolean-matrix-multiplication-for-order-3-tensors))

The question asks for a name in the literature for the operation that
takes three `n × n × n` tensors `A, B, C` and returns the tensor with
entry `(i, j, k)` equal to the sum over `ℓ = 1, …, n` of
`A(i, j, ℓ) * B(j, ℓ, k) * C(ℓ, k, i)`. The Boolean case uses OR for
addition and AND for multiplication, with all three inputs equal to the
adjacency tensor. ([mathoverflow.net](https://mathoverflow.net/questions/12775/a-generalization-of-boolean-matrix-multiplication-for-order-3-tensors))

The naming answer is expressed as equality with the ternary
Bhattacharya–Mesner product in the convention of Gnang and Filmus
(arXiv:1706.06090), on inputs `X(i, ℓ, k) = C(ℓ, k, i)`,
`Y(i, j, ℓ) = A(i, j, ℓ)`, and `Z(ℓ, j, k) = B(j, ℓ, k)`.
Since the source does not specify the scalars, the statement uses a
commutative semiring, so the cyclic reordering of factors preserves
each summand. Each index ranges over `Fin n`, with value `r` representing
source index `r + 1`; an empty sum is zero and an empty disjunction is
false. ([mathoverflow.net](https://mathoverflow.net/questions/12775/a-generalization-of-boolean-matrix-multiplication-for-order-3-tensors))
-/

namespace OMA.S_mo_12775

def bhattacharyaMesnerProduct {n : ℕ} {R : Type*} [CommSemiring R]
    (X Y Z : Fin n → Fin n → Fin n → R) :
    Fin n → Fin n → Fin n → R :=
  fun i j k =>
    Finset.univ.sum (fun ℓ : Fin n => X i ℓ k * Y i j ℓ * Z ℓ j k)

theorem main :
    ∀ (n : ℕ) (R : Type*) [CommSemiring R]
      (A B C : Fin n → Fin n → Fin n → R),
      (fun i j k : Fin n =>
        Finset.univ.sum (fun ℓ : Fin n => A i j ℓ * B j ℓ k * C ℓ k i)) =
      bhattacharyaMesnerProduct
        (fun i ℓ k => C ℓ k i)
        A
        (fun ℓ j k => B j ℓ k) := by
  sorry

end OMA.S_mo_12775
