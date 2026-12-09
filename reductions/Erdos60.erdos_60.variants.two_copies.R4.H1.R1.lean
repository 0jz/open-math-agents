import OMAReductions.R_Erdos60_erdos_60_variants_two_copies_R4
import OMAReductions.R_Erdos60_erdos_60_variants_two_copies_R4_H2_R1

/-! Remove a degree-two corner of the unique chordless square.
If any remaining pair lacks a common neighbor, reconnect the removed
vertex to that pair, preserving the edge count without creating a square.
Only full coverage and the case with no degree-two corner remain. -/
namespace OMA.R_Erdos60_erdos_60_variants_two_copies_R4_H1_R1

open SimpleGraph Finset Filter
open OMA.R_Erdos60_erdos_60_variants_two_copies_R4_H2_R1 (deletion_bound repair_square)

def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    let c (u v : Fin n) := Fintype.card (G.commonNeighbors u v)
    (∀ u v, u ≠ v → c u v ≤ 2) →
    (∑ u : Fin n, ∑ v : {v : Fin n // v ≠ u}, if c u v.1 = 2 then 1 else 0) = 4 →
    (∀ u v, u ≠ v → c u v = 2 → ¬ G.Adj u v) →
    (∀ a b d, a ≠ d → c a d = 2 → G.Adj a b → G.Adj d b → G.degree b ≠ 2) →
    ∃ F : SimpleGraph (Fin n), (cycleGraph 4).Free F ∧ G.edgeSet.ncard ≤ F.edgeSet.ncard

def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    let c (u v : Fin n) := Fintype.card (G.commonNeighbors u v)
    (∀ u v, u ≠ v → c u v ≤ 2) →
    (∑ u : Fin n, ∑ v : {v : Fin n // v ≠ u}, if c u v.1 = 2 then 1 else 0) = 4 →
    (∀ u v, u ≠ v → c u v = 2 → ¬ G.Adj u v) →
    ∀ a b d : Fin n, a ≠ d → c a d = 2 → G.Adj a b → G.Adj d b → G.degree b = 2 →
    (∀ u v, u ≠ b → v ≠ b → u ≠ v →
      ∃ z, (G.deleteIncidenceSet b).Adj u z ∧ (G.deleteIncidenceSet b).Adj v z) →
    ∃ F : SimpleGraph (Fin n), (cycleGraph 4).Free F ∧ G.edgeSet.ncard ≤ F.edgeSet.ncard

theorem main : H1 → H2 → OMA.R_Erdos60_erdos_60_variants_two_copies_R4.H1 := by
  intro large covered
  filter_upwards [large, covered] with n large covered
  intro G inst c bound four plain
  classical
  by_cases all : ∀ a b d, a ≠ d → Fintype.card (G.commonNeighbors a d) = 2 →
      G.Adj a b → G.Adj d b → G.degree b ≠ 2
  · exact large G bound four plain all
  · push_neg at all
    obtain ⟨a, b, d, had, had₂, hab, hdb, deg⟩ := all
    let D := G.deleteIncidenceSet b
    by_cases full : ∀ u v, u ≠ b → v ≠ b → u ≠ v → ∃ z, D.Adj u z ∧ D.Adj v z
    · exact covered G bound four plain a b d had had₂ hab hdb deg full
    · push_neg at full
      obtain ⟨x, y, hx, hy, hxy, gap⟩ := full
      have fD := deletion_bound G bound four had hab hdb had₂
      apply repair_square G deg hx hy hxy fD
      intro z hz
      exact gap z hz.1 hz.2

end OMA.R_Erdos60_erdos_60_variants_two_copies_R4_H1_R1
