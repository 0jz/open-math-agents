import Mathlib

/-!
# Graph decompositions in projective geometries

Source: https://arxiv.org/abs/1907.03194
Credit: @bufoproover

Conjecture 10.2, read as the Singer specialization of the connected-graph
Conjecture 9.2: write `[m]_q = (q^m - 1) / (q - 1)`. For every prime
power `q`, every integer `v ≥ 3`, and every integer `i` with
`1 ≤ i ≤ [v - 2]_q`, every connected simple graph on `[v - 1]_q` vertices
that is regular of degree `q * i` admits a Singer-graceful labeling.

The ambient projective space has dimension `v - 1`. In its cyclic model,
a residue `a` modulo `[v]_q` represents the one-dimensional `F_q`-subspace
of `F_(q^v)` spanned by `g^a`, where `g` generates the multiplicative
group and the exponent is the least nonnegative representative of `a`.
A Singer difference set is the set of residues representing the points
of a hyperplane, given by an `F_q`-subspace of vector dimension `v - 1`.

The vertices are indexed from zero. A solution is a bijection from the
vertices onto a Singer difference set such that every nonzero residue
occurs exactly `i` times as the first label minus the second label of
an ordered adjacent pair. Each undirected edge contributes both
orientations, and repeated differences are counted with multiplicity.
-/

namespace OMA.S_arxiv_1907_03194

def qNumber (q m : ℕ) : ℕ :=
  (q ^ m - 1) / (q - 1)

def IsSingerDifferenceSet (q v : ℕ) (D : Set (ZMod (qNumber q v))) : Prop :=
  ∃ (F K : Type) (hF : Field F) (hK : Field K),
    letI : Field F := hF
    letI : Field K := hK
    ∃ A : Algebra F K,
      letI : Algebra F K := A
      ∃ (g : K) (H : Submodule F K),
        Nat.card F = q ∧
        Nat.card K = q ^ v ∧
        IsPrimitiveRoot g (q ^ v - 1) ∧
        Module.finrank F H = v - 1 ∧
        D = {a : ZMod (qNumber q v) | g ^ a.val ∈ H}

def SingerGraceful (q v i : ℕ)
    (G : SimpleGraph (Fin (qNumber q (v - 1)))) : Prop := by
  classical
  exact
    ∃ (D : Set (ZMod (qNumber q v))) (f : Fin (qNumber q (v - 1)) ≃ ↥D),
      IsSingerDifferenceSet q v D ∧
      ∀ a : ZMod (qNumber q v), a ≠ 0 →
        (Finset.univ.filter
          (fun e : Fin (qNumber q (v - 1)) × Fin (qNumber q (v - 1)) =>
            G.Adj e.1 e.2 ∧ (f e.1).val - (f e.2).val = a)).card = i

theorem main : ∀ q v i : ℕ,
    IsPrimePow q → 3 ≤ v → 1 ≤ i → i ≤ qNumber q (v - 2) →
    ∀ G : SimpleGraph (Fin (qNumber q (v - 1))),
      G.Connected →
      letI : DecidableRel G.Adj := fun _ _ => Classical.propDecidable _
      G.IsRegularOfDegree (q * i) → SingerGraceful q v i G := by
  sorry

end OMA.S_arxiv_1907_03194
