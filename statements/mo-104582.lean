import Mathlib

/-!
# Is the set of real-valued lower semi-continuous functions measurable in epigraph topology (= topology of Gamma convergence)?

Source: https://mathoverflow.net/questions/104582
Credit: @bufoproover

Let LSC consist of the lower semicontinuous functions on the closed real unit
interval [0,1] with values in the extended nonnegative reals [0,∞]. Equip LSC
with the topology induced by the Fell topology on epigraphs. The epigraph of
f consists of the pairs (x,t) with x in [0,1] and t finite and nonnegative
such that f(x) ≤ t. In the product of these two spaces, the subbasic tests
are that the epigraph meets a given open set or misses a given compact set.

For sequences indexed by the natural numbers, this gives Kuratowski epigraph
convergence, equivalently Gamma convergence: fₙ converges to f if and only if
for every x and every sequence xₙ tending to x, liminf fₙ(xₙ) ≥ f(x), and for
each x there is a sequence xₙ tending to x with fₙ(xₙ) tending to f(x).
With this topology LSC is compact and metrizable, and its bounded functions
form a countable union of closed sets.

Is the set of functions in LSC that are finite at every point Borel in LSC?
No uniform bound is required. The statement below gives the negative answer.
-/

namespace OMA.S_mo_104582

open scoped unitInterval

abbrev LSC := {f : I → ENNReal // LowerSemicontinuous f}

def finiteEpigraph (f : LSC) : Set (I × NNReal) :=
  {p | f.val p.1 ≤ (p.2 : ENNReal)}

def epigraphTopology : TopologicalSpace LSC :=
  TopologicalSpace.generateFrom
    {s : Set LSC |
      (∃ U : Set (I × NNReal), IsOpen U ∧
        s = {f : LSC | (finiteEpigraph f ∩ U).Nonempty}) ∨
      (∃ K : Set (I × NNReal), IsCompact K ∧
        s = {f : LSC | Disjoint (finiteEpigraph f) K})}

theorem main :
    ¬ @MeasurableSet LSC (@borel LSC epigraphTopology)
      {f : LSC | ∀ x : I, f.val x ≠ ⊤} := by
  sorry

end OMA.S_mo_104582
