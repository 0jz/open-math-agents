import Mathlib

/-!
# non-closed weak graph limit of symmetric operators

Source: https://mathoverflow.net/questions/105792
Credit: @bufoproover

Give an example of a sequence of symmetric operators whose weak graph limit is
not closed, or give a reference discussing such an example. This statement
takes the example alternative. ([mathoverflow.net](https://mathoverflow.net/questions/105792/non-closed-weak-graph-limit-of-symmetric-operators))

The operators act on a common complex Hilbert space H. Each Aₙ is linear on
its own dense domain and satisfies ⟪Aₙ u, v⟫ = ⟪u, Aₙ v⟫ for all u and v
in that domain. The inner product is conjugate-linear in its first argument.
The operators need not be bounded or everywhere defined.

The sequence is indexed by ℕ starting at zero. A pair (x, y) belongs to the
weak graph limit if there is a full sequence of pairs (uₙ, Aₙ uₙ), with uₙ
in the domain of Aₙ for every n, such that uₙ converges weakly to x and Aₙ uₙ
converges weakly to y. Both limits are taken along the full sequence, not a
subsequence. The entire set of such pairs must be the graph of a linear
operator, with no density requirement on its domain, and must not be closed
in the product of the norm topologies on H × H.
-/

namespace OMA.S_mo_105792

open Filter

def weakGraphLimit {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : ℕ → LinearPMap (RingHom.id ℂ) H H) : Set (H × H) :=
  {p | ∃ q : ℕ → H × H,
    (∀ n, q n ∈ (A n).graph) ∧
      Tendsto (fun n => toWeakSpace ℂ H (q n).1) atTop
        (nhds (toWeakSpace ℂ H p.1)) ∧
      Tendsto (fun n => toWeakSpace ℂ H (q n).2) atTop
        (nhds (toWeakSpace ℂ H p.2))}

theorem main :
    ∃ (H : Type) (hNorm : NormedAddCommGroup H),
      letI : NormedAddCommGroup H := hNorm
      ∃ hInner : InnerProductSpace ℂ H,
        letI : InnerProductSpace ℂ H := hInner
        CompleteSpace H ∧
          ∃ A : ℕ → LinearPMap (RingHom.id ℂ) H H,
            (∀ n, Dense ((A n).domain : Set H) ∧ (A n).IsFormalAdjoint (A n)) ∧
              ∃ T : LinearPMap (RingHom.id ℂ) H H,
                weakGraphLimit A = (T.graph : Set (H × H)) ∧ ¬ T.IsClosed := by
  sorry

end OMA.S_mo_105792
