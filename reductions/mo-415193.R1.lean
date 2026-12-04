import OMAStatements.S_mo_415193

/-!
Connectivity across cuts converts minimal connected graphs to maximal graphs
without a spanning biclique. A complement disconnects only when a cut has one
vertex on one side: otherwise two vertices on each side give two distinct
tree paths with the same endpoints.
-/

namespace OMA.R_mo_415193_R1

open SimpleGraph OMA.S_mo_415193

theorem cut_connected {V : Type*} [Nonempty V] (G : SimpleGraph V) :
    G.Connected ↔ ∀ S : Set V, S.Nonempty → Sᶜ.Nonempty →
      ∃ u ∈ S, ∃ v ∈ Sᶜ, G.Adj u v := by
  classical
  constructor
  · intro connected S hs ht
    obtain ⟨s, hs⟩ := hs
    obtain ⟨t, ht⟩ := ht
    have cross : ∀ {a b : V}, G.Walk a b → a ∈ S → b ∉ S →
        ∃ u ∈ S, ∃ v ∈ Sᶜ, G.Adj u v := by
      intro a b p ha hb
      induction p with
      | nil => exact (hb ha).elim
      | @cons a c b adj tail ih =>
        by_cases hc : c ∈ S
        · exact ih hc hb
        · exact ⟨a, ha, c, hc, adj⟩
    exact cross (Classical.choice (connected s t)) hs ht
  · intro cut
    apply Connected.mk
    intro u v
    by_contra bad
    let S : Set V := {w | G.Reachable u w}
    obtain ⟨a, ha, b, hb, edge⟩ := cut S ⟨u, Reachable.rfl⟩ ⟨v, bad⟩
    exact hb ((show G.Reachable u a from ha).trans edge.reachable)

theorem cut_complement {V : Type*} [Nonempty V] (G : SimpleGraph V) :
    Gᶜ.Connected ↔ NoSpanningBiclique G := by
  rw [cut_connected]
  constructor
  · intro h S hs ht
    obtain ⟨u, hu, v, hv, hAdj⟩ := h S hs ht
    exact ⟨u, hu, v, hv, hAdj.2⟩
  · intro h S hs ht
    obtain ⟨u, hu, v, hv, hAdj⟩ := h S hs ht
    exact ⟨u, hu, v, hv, fun eq => hv (eq ▸ hu), hAdj⟩

theorem maximal_cut {V : Type*} [Nonempty V] (G : SimpleGraph V) :
    Gᶜ.IsTree ↔ NoSpanningBiclique G ∧
      ∀ H : SimpleGraph V, G ≤ H → NoSpanningBiclique H → G = H := by
  rw [isTree_iff_minimal_connected]
  constructor
  · intro minimal
    refine ⟨(cut_complement G).mp minimal.prop, fun H hle hH => ?_⟩
    have anti := compl_le_compl hle
    have reverse := minimal.le_of_le (cut_complement H |>.mpr hH) anti
    exact le_antisymm hle (compl_le_compl_iff_le.mp reverse)
  · rintro ⟨cut, maximal⟩
    refine ⟨(cut_complement G).mpr cut, ?_⟩
    intro T conn le
    have anti : G ≤ Tᶜ := by simpa using compl_le_compl le
    have cutT : NoSpanningBiclique Tᶜ := (cut_complement Tᶜ).mp (by simpa using conn)
    have eq := congrArg (fun H : SimpleGraph V => Hᶜ) (maximal Tᶜ anti cutT)
    simpa using le_of_eq eq

theorem coloring {V : Type*} {G : SimpleGraph V} (tree : Gᶜ.IsTree) :
    ∃ c : V → Bool, ∀ u v, u ≠ v → c u = c v → G.Adj u v := by
  classical
  obtain ⟨c⟩ := tree.isBipartite
  refine ⟨fun v => decide (c v = 0), fun u v ne same => ?_⟩
  by_contra missing
  have diff := c.valid (show Gᶜ.Adj u v from ⟨ne, missing⟩)
  apply diff
  by_cases hu : c u = 0 <;> by_cases hv : c v = 0
  · exact hu.trans hv.symm
  · simp [hu, hv] at same
  · simp [hu, hv] at same
  · have one (x : Fin 2) (hx : x ≠ 0) : x = 1 := by fin_cases x <;> simp_all
    exact (one (c u) hu).trans (one (c v) hv).symm

theorem common_neighbors_unique {V : Type*} {T : SimpleGraph V} (tree : T.IsTree)
    {a b x y : V} (ab : a ≠ b) (ax : T.Adj a x) (xb : T.Adj x b)
    (ay : T.Adj a y) (yb : T.Adj y b) : x = y := by
  have twoPath (z : V) (az : T.Adj a z) (zb : T.Adj z b) :
      (Walk.cons az (Walk.cons zb Walk.nil)).IsPath := by
    refine (Walk.IsPath.nil.cons ?_).cons ?_
    · simpa using zb.ne
    · simpa [az.ne, ab]
  let p : T.Path a b := ⟨_, twoPath x ax xb⟩
  let q : T.Path a b := ⟨_, twoPath y ay yb⟩
  have heq := (tree.isAcyclic.subsingleton_path a b).elim p q
  simpa [p, q] using congrArg (fun p : T.Path a b => p.1.getVert 1) heq

theorem no_triangle {V : Type*} {T : SimpleGraph V} (tree : T.IsTree)
    {a b c : V} (ab : T.Adj a b) (bc : T.Adj b c) (ac : T.Adj a c) : False := by
  have path : (Walk.cons ab (Walk.cons bc Walk.nil)).IsPath := by
    refine (Walk.IsPath.nil.cons ?_).cons ?_
    · simpa using bc.ne
    · simpa [ab.ne, ac.ne]
  let p : T.Path a c := ⟨_, path⟩
  let q : T.Path a c := Path.singleton ac
  have eq := (tree.isAcyclic.subsingleton_path a c).elim p q
  have lengths := congrArg (fun p : T.Path a c => p.1.length) eq
  simp [p, q, Path.singleton] at lengths

theorem isolated_or_connected {V : Type*} [Nontrivial V] {G : SimpleGraph V}
    (tree : Gᶜ.IsTree) :
    ¬ G.Connected ↔ ∃ v, (∀ w, ¬ G.Adj v w) ∧
      ∀ u w, u ≠ v → w ≠ v → u ≠ w → G.Adj u w := by
  classical
  have single_cut : ∀ S : Set V, S.Nonempty → Sᶜ.Nonempty →
      (∀ a ∈ S, ∀ b ∈ Sᶜ, ¬ G.Adj a b) →
      (∃ v, ∀ w, ¬ G.Adj v w) := by
    intro S hs ht noCross
    obtain ⟨a, ha⟩ := hs
    obtain ⟨b, hb⟩ := ht
    have cross : ∀ u ∈ S, ∀ v ∈ Sᶜ, Gᶜ.Adj u v :=
      fun u hu v hv => ⟨fun eq => hv (eq ▸ hu), noCross u hu v hv⟩
    by_cases left : ∃ a' ∈ S, a' ≠ a
    · obtain ⟨a', ha', nea⟩ := left
      refine ⟨b, fun w adj => ?_⟩
      by_cases hw : w ∈ S
      · exact noCross w hw b hb adj.symm
      · exact adj.ne (common_neighbors_unique tree nea.symm
          (cross a ha b hb) (cross a' ha' b hb).symm
          (cross a ha w hw) (cross a' ha' w hw).symm)
    · refine ⟨a, fun w adj => ?_⟩
      by_cases hw : w ∈ S
      · exact left ⟨w, hw, adj.ne.symm⟩
      · exact noCross a ha w hw adj
  constructor
  · intro bad
    rw [cut_connected] at bad
    push Not at bad
    obtain ⟨S, hs, ht, missing⟩ := bad
    obtain ⟨v, hv⟩ := single_cut S hs ht missing
    refine ⟨v, hv, fun u w hu hw ne => ?_⟩
    by_contra missing
    exact no_triangle tree
      (show Gᶜ.Adj v u from ⟨hu.symm, hv u⟩)
      (show Gᶜ.Adj u w from ⟨ne, missing⟩)
      (show Gᶜ.Adj v w from ⟨hw.symm, hv w⟩)
  · rintro ⟨v, hv, _⟩ connected
    obtain ⟨w, hw⟩ := exists_ne v
    obtain ⟨u, hu, z, _, adj⟩ := (cut_connected G).mp connected {v}
      ⟨v, by simp⟩ ⟨w, by simpa using hw⟩
    have huv : u = v := by simpa using hu
    exact hv z (huv ▸ adj)

def H1 : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Gᶜ.IsTree →
  (Chordal G ↔ Gᶜ.diam ≤ 3)

def H2 : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Gᶜ.IsTree →
  (PathShape Gᶜ ↔ ∀ v, codegree G v ≤ 2)

def H3 : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Gᶜ.IsTree →
  (PathShape (deleteCodegreeOne G)ᶜ ↔ ¬ Nonempty ((spider 2)ᶜ ↪g G))

def H4 : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Gᶜ.IsTree →
  (PathShape (deleteCodegreeOne (deleteCodegreeOne G))ᶜ ↔
    ¬ Nonempty ((spider 3)ᶜ ↪g G))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_415193.main := by
  intro chordal paths spiderTwo spiderThree
  constructor
  · intro n G positive
    let : Nonempty (Fin n) := ⟨⟨0, positive⟩⟩
    exact maximal_cut G
  · intro n G tree
    refine ⟨coloring tree, chordal n G tree, ?_, paths n G tree,
      spiderTwo n G tree, spiderThree n G tree⟩
    intro hn
    let : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by
      intro eq
      have absurd := congrArg Fin.val eq
      simp at absurd⟩⟩
    exact isolated_or_connected tree

end OMA.R_mo_415193_R1
