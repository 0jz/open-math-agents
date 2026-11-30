import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R3.H2.R1.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R3.H2.R1.H2
-- Credit: @theopavlove

/-! Split the corank-at-least-two branch of the BSD rank equality along its two
independent axes. In the range where the Mordell-Weil rank is at least two the
hypothesis is met unconditionally, so the leaf there is exactly the higher-rank
rank equality; it decomposes into the two standard inequalities, which are
attacked by different methods (vanishing of low derivatives versus
nonvanishing of the rank-th derivative). The complementary configuration, rank
at most one with a nontrivial divisible two-torsion class in Sha, is separated
into its own step: it is the one case the sibling low-corank step
(`...R3.H2.R1.H1`, which covers `c ≤ 1`) does not reach, and it is expected to
be empty, since a low analytic order forces Sha to be finite while a nontrivial
divisible class forces Sha[2^∞] to be unbounded. -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H2_R1

/-- In rank at least two, the algebraic rank is a lower bound for the order at
one of any meromorphic continuation of the L-series. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
      2 ≤ Module.finrank ℤ E.Point →
        (Module.finrank ℤ E.Point : WithTop ℤ) ≤ meromorphicOrderAt L 1

/-- In rank at least two, the order at one of any meromorphic continuation of
the L-series is at most the algebraic rank. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
      2 ≤ Module.finrank ℤ E.Point →
        meromorphicOrderAt L 1 ≤ (Module.finrank ℤ E.Point : WithTop ℤ)

/-- Low rank together with a nontrivial divisible two-torsion class in Sha: the
order at one of any meromorphic continuation still equals the algebraic rank. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
      let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
        ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
      Module.finrank ℤ E.Point ≤ 1 →
        2 ≤ Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V) →
          meromorphicOrderAt L 1 = (Module.finrank ℤ E.Point : WithTop ℤ)

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1.H2 := by
  intro hlower hupper hsha E _ L hL _V hc
  by_cases hr : Module.finrank ℤ E.Point ≤ 1
  · exact hsha E L hL hr hc
  · have hr2 : 2 ≤ Module.finrank ℤ E.Point := by omega
    exact le_antisymm (hupper E L hL hr2) (hlower E L hL hr2)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H2_R1
