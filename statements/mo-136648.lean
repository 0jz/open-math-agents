import Mathlib

/-!
# Counting the number of rooted trees given the distance distribution at each level

Source: https://mathoverflow.net/questions/136648
Credit: @bufoproover

For a tree with a distinguished root, let dᵢ be the number of vertices at
distance i from the root. Given the distance distribution [d₁, …, dₖ], how many
non-isomorphic rooted trees have that distribution? How many remain if every
vertex is required to have degree at most a given natural number c? How many
non-isomorphic connected simple graphs have at least one vertex with that
distribution?

The source calls k the diameter; for this distribution it is the eccentricity
of the chosen vertex, not the maximum distance between arbitrary vertices.
The root is the only vertex at distance zero and is omitted from the list.
Thus the listed sizes are positive, with the empty list allowed for a single
vertex. The index i : Fin k represents distance i.val + 1. Graphs are labeled
on Fin (1 + ∑ i, dᵢ) before taking isomorphism classes. In both tree counts the
root is labeled zero and isomorphisms fix it. In the connected graph count no
root is distinguished, so several qualifying vertices do not give several
copies of the same graph. The bound c = 4 is the motivating example, not a
restriction on the question.

The counts are given by finite sums: for each allowed permutation, count its
invariant edge sets that pass the layer test, then divide the sum by the
number of allowed permutations. The tree counts additionally require exactly
one fewer edge than vertices, and the bounded count checks every vertex degree.
-/

namespace OMA.S_mo_136648

open scoped BigOperators

abbrev Vertices {k : ℕ} (d : Fin k → ℕ) :=
  Fin ((∑ i : Fin k, d i) + 1)

noncomputable def HasProfile {k : ℕ} (d : Fin k → ℕ)
    (G : SimpleGraph (Vertices d)) (r : Vertices d) : Prop :=
  G.eccent r = ↑k ∧
    ∀ i : Fin k, Nat.card {v : Vertices d // G.dist r v = i.val + 1} = d i

noncomputable def DegreeBound {V : Type} [Fintype V]
    (G : SimpleGraph V) (c : ℕ) : Prop := by
  classical
  exact ∀ v, G.degree v ≤ c

def HasLayers {k : ℕ} (d : Fin k → ℕ)
    (G : SimpleGraph (Vertices d)) (r : Vertices d) : Prop :=
  ∃ level : Vertices d → Fin (k + 1),
    (∀ v, level v = 0 ↔ v = r) ∧
    (∀ i : Fin k, (Finset.univ.filter (fun v => level v = i.succ)).card = d i) ∧
    (∀ u v, G.Adj u v →
      (level u).val ≤ (level v).val + 1 ∧ (level v).val ≤ (level u).val + 1) ∧
    (∀ v, v ≠ r → ∃ u, G.Adj u v ∧ (level u).val + 1 = (level v).val)

def FixesRoot {V : Type} (root : Option V) (f : V → V) : Prop :=
  ∀ r, root = some r → f r = r

def IsoClasses {V : Type} (root : Option V) (ok : SimpleGraph V → Prop) : Type :=
  Quot (fun (G H : {G : SimpleGraph V // ok G}) =>
    ∃ e : SimpleGraph.Iso G.val H.val, FixesRoot root ⇑e)

noncomputable def CountByEdges {V : Type} [Fintype V]
    (root : Option V) (ok : SimpleGraph V → ℕ → Prop) : ℕ := by
  classical
  let perms : Finset (Equiv.Perm V) :=
    Finset.univ.filter (fun (σ : Equiv.Perm V) => FixesRoot root σ.toFun)
  let edges : Finset (Sym2 V) :=
    (Finset.univ : Finset V).sym2.filter (fun e => ¬ e.IsDiag)
  let fixedCount (σ : Equiv.Perm V) : ℕ :=
    (edges.powerset.filter (fun (E : Finset (Sym2 V)) =>
      let G := SimpleGraph.fromEdgeSet (E : Set (Sym2 V))
      ok G E.card ∧ (∀ u v, G.Adj (σ u) (σ v) ↔ G.Adj u v))).card
  exact Finset.sum perms fixedCount / perms.card

theorem main :
    ∀ (k : ℕ) (d : Fin k → ℕ), (∀ i, 0 < d i) →
      let root : Vertices d := 0
      let tree := fun G : SimpleGraph (Vertices d) => G.IsTree ∧ HasProfile d G root
      let treeLayers := fun (G : SimpleGraph (Vertices d)) (m : ℕ) =>
        m = (∑ i : Fin k, d i) ∧ HasLayers d G root
      Nat.card (IsoClasses (some root) tree) = CountByEdges (some root) treeLayers ∧
      (∀ c : ℕ,
        Nat.card (IsoClasses (some root) (fun G => tree G ∧ DegreeBound G c)) =
          CountByEdges (some root) (fun G m => treeLayers G m ∧ DegreeBound G c)) ∧
      Nat.card (IsoClasses none
        (fun G : SimpleGraph (Vertices d) => G.Connected ∧ ∃ r, HasProfile d G r)) =
        CountByEdges none (fun (G : SimpleGraph (Vertices d)) _ => ∃ r, HasLayers d G r) := by
  sorry

end OMA.S_mo_136648
