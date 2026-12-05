import Mathlib

/-!
# Crossed homomorphisms between power series groups

Source: https://mathoverflow.net/questions/215207
Credit: @bufoproover

Let G be the group under composition of formal complex power series
h = a₁z + a₂z² + ⋯ with a₁ ≠ 0. Coefficients are indexed by the natural
numbers starting at 0, so h has constant coefficient zero. The coefficient
module is all of ℂ[[z]], including constants, with right action by
substitution.

The source asks for the classification of all functions β : G → ℂ[[z]]
such that β(h₂ ∘ h₁) = β(h₁) + β(h₂) ∘ h₁ for every h₁ and h₂ in G.
No continuity or other regularity is required. The principal crossed
homomorphisms are h ↦ g ∘ h − g for arbitrary g in ℂ[[z]], and the first
cohomology is the quotient by these principal maps.

The source conjectures that the class of ln(h/z) alone generates this
quotient over ℂ. In the source's scalar-plus-formal interpretation,
ln(h/z) is L(a₁) + log(h/(a₁z)), where L is a single choice of complex
logarithm on ℂˣ, so exp(L(a)) = a for every a in ℂˣ. No such choice
yields a crossed homomorphism: on dilations it would have to be additive
under multiplication, which fails for the dilation by −1 of order two.
The statement records this obstruction and addresses the source's
classification question on the full group and module.

The classification formula is
β(h) = χ(a₁) + c log(h/(a₁z)) + d log(h′/a₁) + g ∘ h − g.
Here χ is an arbitrary homomorphism from the multiplicative group ℂˣ
to the additive group of ℂ, and χ(a₁) is included as a constant series.
The scalars c and d are complex, and g is a single formal series used
for every h. The coefficient of h/(a₁z) at index n is aₙ₊₁/a₁ for every
n ≥ 0, and h′ is the formal derivative. Both formal logarithms have
inputs with constant coefficient 1 and outputs with constant
coefficient zero. The formula describes exactly the crossed
homomorphisms, and χ, c, and d are unique; g is not required to be unique.
Thus these three parameters describe the first cohomology, answering
the precise classification question rather than the open-ended request
for further applications of cohomological methods.
-/

namespace OMA.S_mo_215207

abbrev Substitution :=
  {h : PowerSeries ℂ // PowerSeries.constantCoeff h = 0 ∧ PowerSeries.coeff 1 h ≠ 0}

def IsCrossedHomomorphism (β : Substitution → PowerSeries ℂ) : Prop :=
  ∀ h₁ h₂ : Substitution, ∃ k : Substitution,
    k.val = PowerSeries.subst h₁.val h₂.val ∧
    β k = β h₁ + PowerSeries.subst h₁.val (β h₂)

noncomputable def linearUnit (h : Substitution) : ℂˣ :=
  Units.mk0 (PowerSeries.coeff 1 h.val) h.property.2

noncomputable def normalizedLog (h : Substitution) : PowerSeries ℂ :=
  PowerSeries.logOf
    (PowerSeries.mk fun n => PowerSeries.coeff (n + 1) h.val / (linearUnit h : ℂ))

noncomputable def normalizedDerivativeLog (h : Substitution) : PowerSeries ℂ :=
  PowerSeries.logOf
    ((linearUnit h : ℂ)⁻¹ • PowerSeries.derivative (R := ℂ) h.val)

noncomputable def principal (g : PowerSeries ℂ) (h : Substitution) : PowerSeries ℂ :=
  PowerSeries.subst h.val g - g

abbrev Parameters := (Additive ℂˣ →+ ℂ) × ℂ × ℂ

def HasParameters (β : Substitution → PowerSeries ℂ) (p : Parameters) : Prop :=
  ∃ g : PowerSeries ℂ, ∀ h : Substitution,
    β h = PowerSeries.C (p.1 (Additive.ofMul (linearUnit h))) +
      p.2.1 • normalizedLog h + p.2.2 • normalizedDerivativeLog h + principal g h

theorem main :
    (∀ β : Substitution → PowerSeries ℂ,
      (IsCrossedHomomorphism β ↔ ∃ p : Parameters, HasParameters β p) ∧
      (∀ p q : Parameters, HasParameters β p → HasParameters β q → p = q)) ∧
    (¬ ∃ L : ℂˣ → ℂ,
      (∀ a : ℂˣ, Complex.exp (L a) = (a : ℂ)) ∧
      IsCrossedHomomorphism
        (fun h => PowerSeries.C (L (linearUnit h)) + normalizedLog h)) := by
  sorry

end OMA.S_mo_215207
