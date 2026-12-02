import Mathlib

/-!
# triangle group representation

Source: https://mathoverflow.net/questions/104661
Credit: @bufoproover

Let G(α, β, γ) be the orientation-preserving hyperbolic triangle group with
generators a, b, c and relations a^α = b^β = c^γ = abc = 1. The generator c,
used in the displayed relations on the source page, is included among the
generators. Each parameter is a natural number at least 2, and hyperbolicity
means that 1/α + 1/β + 1/γ < 1, computed in the rationals.

Suppose G(α, β, γ) is isomorphic to a finite-index subgroup of another
hyperbolic triangle group G(α₁, β₁, γ₁), and Γ is a subgroup of SL(3, ℝ)
isomorphic to G(α, β, γ). Must there be a subgroup Γ₁ of SL(3, ℝ)
isomorphic to G(α₁, β₁, γ₁) that contains Γ as a finite-index subgroup?
Is there a counterexample or a condition under which this holds? What
happens with SL(2, ℝ) in place of SL(3, ℝ)?

The isomorphisms are abstract group isomorphisms, with no prescribed
compatibility, and no discreteness assumption is imposed. The containment
of Γ in Γ₁ is literal subgroup inclusion. Finite index is expressed by
nonzero index, with no separate properness requirement. The generators
a, b, c are indexed by 0, 1, 2, and the matrix rows and columns by 0
through n − 1 in dimension n. The statement asserts a counterexample
to the universal extension assertion in each of dimensions 3 and 2.
-/

namespace OMA.S_mo_104661

abbrev TriangleGroup (α β γ : ℕ) : Type :=
  let a : FreeGroup (Fin 3) := FreeGroup.of 0
  let b : FreeGroup (Fin 3) := FreeGroup.of 1
  let c : FreeGroup (Fin 3) := FreeGroup.of 2
  PresentedGroup ({a ^ α, b ^ β, c ^ γ, a * b * c} : Set (FreeGroup (Fin 3)))

def HyperbolicSignature (α β γ : ℕ) : Prop :=
  2 ≤ α ∧ 2 ≤ β ∧ 2 ≤ γ ∧
    (1 : ℚ) / (α : ℚ) + 1 / (β : ℚ) + 1 / (γ : ℚ) < 1

def ExtensionProperty (n : ℕ) : Prop :=
  ∀ (α β γ α₁ β₁ γ₁ : ℕ),
    HyperbolicSignature α β γ →
    HyperbolicSignature α₁ β₁ γ₁ →
    (∃ H : Subgroup (TriangleGroup α₁ β₁ γ₁),
      H.index ≠ 0 ∧ Nonempty (TriangleGroup α β γ ≃* ↥H)) →
    ∀ Γ : Subgroup (Matrix.SpecialLinearGroup (Fin n) ℝ),
      Nonempty (↥Γ ≃* TriangleGroup α β γ) →
      ∃ Γ₁ : Subgroup (Matrix.SpecialLinearGroup (Fin n) ℝ),
        Nonempty (↥Γ₁ ≃* TriangleGroup α₁ β₁ γ₁) ∧
          Γ ≤ Γ₁ ∧ Γ.relIndex Γ₁ ≠ 0

theorem main : ¬ ExtensionProperty 3 ∧ ¬ ExtensionProperty 2 := by
  sorry

end OMA.S_mo_104661
