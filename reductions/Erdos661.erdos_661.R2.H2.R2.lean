import OMAReductions.R_Erdos661_erdos_661_R2
import Mathlib

/-!
# Exact finite graphs from a squared-distance palette

Normalize two blue anchors to (0,0) and (1,0). Two squared labels and
a sign determine a red candidate by intersecting the two circles.
Two distinct red candidates serve as anchors for the blue candidates.
Edges test membership of the actual squared distance in the palette.
A balanced complete bipartite subgraph gives a configuration. At a
fixed palette size each side has at most 2m² candidate codes, with
the palette providing the only real parameters.
-/

namespace OMA.R_Erdos661_erdos_661_R2_H2_R2

open Filter EuclideanGeometry

/-- Decode complete bipartite subgraphs of finite labelled site catalogs. -/
def H1 : Prop :=
  ∀ (n m : ℕ) (R B : Finset (Fin m × Fin m × Bool))
      (u v : Fin m × Fin m × Bool → ℝ × ℝ) (s : Fin m → ℝ),
    R.card = n → B.card = n → (∀ l, 0 < s l) →
    Set.InjOn u (R : Set _) → Set.InjOn v (B : Set _) →
    (∀ i ∈ R, ∀ j ∈ B, ∃ l, ((u i).1-(v j).1)^2 + ((u i).2-(v j).2)^2 = s l) →
    ∃ A B : Finset ℝ², A.card = n ∧ B.card = n ∧ Disjoint A B ∧
      (Erdos661.crossDistanceSet A B).card ≤ m

/-- Find a balanced biclique in an exact graph whose vertices are pairs of
squared-distance labels and a Boolean. Once s and the red anchors are
chosen, all sites and all edges are determined. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
    ∃ m : ℕ, (m : ℝ) ≤ ε * ((2 ^ k : ℝ) / Real.sqrt (k : ℝ)) ∧
    ∃ s : Fin m → ℝ, (∀ l, 0 < s l) ∧
    let site (u v : ℝ × ℝ) (c : Fin m × Fin m × Bool) : ℝ × ℝ :=
      let dx := v.1-u.1
      let dy := v.2-u.2
      let d := dx^2 + dy^2
      let a := (1 + (s c.1-s c.2.1)/d)/2
      let root := Real.sqrt (s c.1/d-a^2)
      let h := if c.2.2 then root else -root
      (u.1+a*dx-h*dy, u.2+a*dy+h*dx)
    let red := site (0,0) (1,0)
    ∃ r₀ r₁ : Fin m × Fin m × Bool, red r₀ ≠ red r₁ ∧
    let blue := site (red r₀) (red r₁)
    ∃ R B : Finset (Fin m × Fin m × Bool),
      R.card = 2^k ∧ B.card = 2^k ∧
      Set.InjOn red (R : Set _) ∧ Set.InjOn blue (B : Set _) ∧
      ∀ i ∈ R, ∀ j ∈ B, ∃ l, ((red i).1-(blue j).1)^2 + ((red i).2-(blue j).2)^2 = s l

theorem main : H1 → H2 → OMA.R_Erdos661_erdos_661_R2.H2 := by
  intro decode graphs ε hε
  filter_upwards [graphs ε hε] with k hk
  obtain ⟨m, hm, s, hs, r₀, r₁, _, R, B, hR, hB, hu, hv, hedges⟩ := hk
  obtain ⟨A, B', hA, hB', hdisjoint, hcard⟩ :=
    decode (2^k) m R B _ _ s hR hB hs hu hv hedges
  exact ⟨A, B', hA, hB', hdisjoint,
    (show ((Erdos661.crossDistanceSet A B').card : ℝ) ≤ m by exact_mod_cast hcard).trans hm⟩

end OMA.R_Erdos661_erdos_661_R2_H2_R2
