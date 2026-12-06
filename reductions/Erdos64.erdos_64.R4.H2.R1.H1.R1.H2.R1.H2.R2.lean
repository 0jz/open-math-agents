import OMAReductions.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
# Removing uniform two-support graphs from the girth-twelve branch

H2 gives a C32 from cubic degree, vertex transitivity, bipartite girth at least
twelve, and exactly two distinct dodecagon supports through each vertex.
H1 retains every original girth-twelve premise and excludes this uniform family.
The original parent geometry and its attribution are retained from merged PR #174580.
This reduction does not assert that its remaining H1 or the original problem is solved.
-/

namespace OMA.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H2_R2

open SimpleGraph Finset Function

/-- The exact girth-twelve branch without the uniform two-support property. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a, b)) →
    (∀ x, G.degree x = 3) →
    (∀ x y, ∃ g : G ≃g G, g x = y) →
    G.IsBipartite →
    (∀ m : ℕ, 1 ≤ m → ¬ cycleGraph (2 * m + 1) ⊑ G) →
    (¬ cycleGraph 4 ⊑ G) →
    (¬ cycleGraph 6 ⊑ G) →
    (¬ cycleGraph 8 ⊑ G) →
    (¬ cycleGraph 10 ⊑ G) →
    cycleGraph 12 ⊑ G →
    (¬ cycleGraph 16 ⊑ G) →
    (∀ v : V, ∃ c : (cycleGraph 12).Copy G, c 0 = v) →
    (∀ c : (cycleGraph 12).Copy G, ∃ w : Fin 12 ↪ V,
      (∀ i j, c i ≠ w j) ∧
      (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i j : Fin 12, ¬ G.Adj (w i) (w j)) ∧
      (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        ∀ i j : Fin 12, G.Adj u (w i) → G.Adj u (w j) → i = j)) →
    (∀ c1 c2 : (cycleGraph 12).Copy G,
      c1 0 = c2 0 → c1 1 = c2 1 → c1 2 = c2 2 → c1 3 = c2 3 → c1 4 = c2 4 →
      c1 5 = c2 5 ∨ c1 11 = c2 11) →
    Even (Fintype.card V) →
    126 ≤ Fintype.card V →
    (∀ k : ℕ, Fintype.card V ≠ 2 ^ k) →
    (∀ p : ℕ, p.Prime → Fintype.card V ≠ 2 * p) →
    (¬ ∃ σ : G ≃g G, σ ≠ 1 ∧ (∀ x, σ (σ x) = x) ∧
      (∀ x y, ∃ g : G ≃g G, g x = y ∧ ∀ z, g (σ z) = σ (g z))) →
    (¬ ∀ v : V, ∃ c d : (cycleGraph 12).Copy G,
      v ∈ Set.range c ∧ v ∈ Set.range d ∧ Set.range c ≠ Set.range d ∧
      ∀ e : (cycleGraph 12).Copy G, v ∈ Set.range e →
        Set.range e = Set.range c ∨ Set.range e = Set.range d) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G

/-- The direct C32 theorem for exactly two dodecagon supports through every vertex. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (v : V),
    (∀ x, G.degree x = 3) →
    (∀ x y, ∃ g : G ≃g G, g x = y) →
    G.IsBipartite →
    (¬ cycleGraph 4 ⊑ G) →
    (¬ cycleGraph 6 ⊑ G) →
    (¬ cycleGraph 8 ⊑ G) →
    (¬ cycleGraph 10 ⊑ G) →
    (∀ x : V, ∃ c d : (cycleGraph 12).Copy G,
      x ∈ Set.range c ∧ x ∈ Set.range d ∧ Set.range c ≠ Set.range d ∧
      ∀ e : (cycleGraph 12).Copy G, x ∈ Set.range e →
        Set.range e = Set.range c ∨ Set.range e = Set.range d) →
    cycleGraph 32 ⊑ G

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1.H2 := by
  intro hrest hq2 V G _ _ hconn hbridge hdeg htrans hbip hodd h4 h6 h8 h10 h12 h16
    hcover hcollar hoverlap heven hsize hpow hprime hinvol
  classical
  by_cases htwo : ∀ v : V, ∃ c d : (cycleGraph 12).Copy G,
      v ∈ Set.range c ∧ v ∈ Set.range d ∧ Set.range c ≠ Set.range d ∧
      ∀ e : (cycleGraph 12).Copy G, v ∈ Set.range e →
        Set.range e = Set.range c ∨ Set.range e = Set.range d
  · obtain ⟨v⟩ := hconn.nonempty
    have hc32 := hq2 V G v hdeg htrans hbip h4 h6 h8 h10 htwo
    exact ⟨5, by decide, by simpa using hc32⟩
  · exact hrest V G hconn hbridge hdeg htrans hbip hodd h4 h6 h8 h10 h12 h16 hcover
      hcollar hoverlap heven hsize hpow hprime hinvol htwo

end OMA.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H2_R2
