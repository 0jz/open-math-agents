import Mathlib

/-!
# Monogenic period equations are cyclotomic polynomials

Source: https://arxiv.org/abs/2002.04445
Credit: @bufoproover

Let e and f be positive integers with e ≥ 4 and p = ef + 1 prime. Let H be
the subgroup of order f in the group of units modulo p. For a primitive p-th
root of unity ζ in the p-th cyclotomic field over ℚ, form the Gaussian period
η by summing ζ raised to the least nonnegative representative of each element
of H, counting each element once. Allowing ζ to vary over primitive roots
accounts for the periods indexed by the cosets of H. The period equation
ψₑ is the minimal polynomial of η over ℚ. ([arxiv.org](https://arxiv.org/pdf/2002.04445.pdf))

The period equation is monogenic when η itself generates the full ring of
integers of ℚ(η) as a ℤ-algebra. The conjecture is that this forces f = 1 or
f = 2: for f = 1 the equation is the p-th cyclotomic polynomial, and for
f = 2 it is its real de Moivre reduction, the minimal polynomial of
ζ + ζ⁻¹. The conjecture has no upper bound on e or p. ([arxiv.org](https://arxiv.org/abs/2002.04445))
-/

namespace OMA.S_arxiv_2002_04445

open scoped BigOperators

noncomputable def gaussianPeriod {p : ℕ} (hp : Nat.Prime p)
    (H : Subgroup (ZMod p)ˣ) (ζ : CyclotomicField p ℚ) : CyclotomicField p ℚ := by
  classical
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : Fintype ↥H := Fintype.ofFinite ↥H
  exact ∑ u : ↥H, ζ ^ ZMod.val (Units.val u.val)

theorem main :
    ∀ (e f p : ℕ) (hp : Nat.Prime p), 4 ≤ e → p = e * f + 1 →
      ∀ (H : Subgroup (ZMod p)ˣ), Nat.card ↥H = f →
        ∀ (ζ : CyclotomicField p ℚ), IsPrimitiveRoot ζ p →
          let η := gaussianPeriod hp H ζ
          let K := IntermediateField.adjoin ℚ ({η} : Set (CyclotomicField p ℚ))
          (∃ a : NumberField.RingOfIntegers ↥K,
            ((a : ↥K) : CyclotomicField p ℚ) = η ∧
              Algebra.adjoin ℤ ({a} : Set (NumberField.RingOfIntegers ↥K)) = ⊤) →
          f = 1 ∨ f = 2 := by
  sorry

end OMA.S_arxiv_2002_04445
