import Mathlib

/-!
# The sum of linear partial differential operators of equal strength

Source: https://mathoverflow.net/questions/266734
Credit: @bufoproover

Let U ⊆ ℝᵐ and V ⊆ ℝⁿ be open. Let P and P' be linear partial
differential operators with constant complex coefficients on U, and Q
and Q' such operators on V. Two operators have equal strength when both
ratios of their strengths are bounded on the whole real frequency space.
The strength of P at a frequency is the square root of the sum of the
squared moduli of all multi-index partial derivatives of its symbol.

If P and P' have equal strength and Q and Q' have equal strength, must
P + Q and P' + Q' have equal strength on U × V? Here P + Q means
P ⊗ id + id ⊗ Q. If not, what sufficient and, if possible, necessary
conditions ensure equal strength of the sums?

The first conjunct states the negative answer to the general question.
For example, take P(x) = P'(x) = x, Q(y) = y, and Q'(y) = −y as symbols.
The strengths in each block agree, but on x = y = t the squared strengths
of the sums are 4t² + 2 and 2. The second conjunct gives a necessary and
sufficient condition under the block hypotheses. Each sum symbol must be
nonzero, and in both directions its squared value must be bounded uniformly
by a constant times the squared value of the opposite sum plus the
positive-order derivative energies of the opposite blocks. A nonzero sum
symbol is tested by the existence of a real frequency where its value is nonzero.

Dimensions range over natural numbers. In dimension d, coordinates are
indexed by Fin d starting at zero. The operator ∑α aα D^α, with
D^α = (−i)^|α| ∂^α, is represented by the symbol ∑α aα X^α.
The product symbol uses the first m coordinates for P and the last n
for Q. Frequencies range over the entire real coordinate spaces, not
just U and V. The derivative sum includes the zero multi-index.
Coordinate derivatives are iterated in coordinate order, and each entry
of the multi-index ranges from zero through the total degree of the
symbol, because all omitted derivatives vanish.

The source does not specify a value for 0/0. Here both ratios are required
to be defined everywhere, so an identically zero symbol is not of equal
strength with any symbol. A nonzero symbol has positive strength everywhere
because it has a nonzero constant derivative of maximal order. For nonzero
symbols, the bounded-ratio condition is expressed by two pointwise bounds
on squared strengths with a single constant C ≥ 1.
-/

namespace OMA.S_mo_266734

open scoped BigOperators

noncomputable def symbolValue {d : ℕ} (P : MvPolynomial (Fin d) ℂ)
    (ξ : Fin d → ℝ) : ℂ :=
  MvPolynomial.eval (fun j => Complex.ofReal (ξ j)) P

noncomputable def strengthSq {d : ℕ} (P : MvPolynomial (Fin d) ℂ)
    (ξ : Fin d → ℝ) : ℝ :=
  ∑ α : Fin d → Fin (P.totalDegree + 1),
    let D := Fin.foldl d
      (fun (R : MvPolynomial (Fin d) ℂ) j =>
        Nat.iterate (fun S : MvPolynomial (Fin d) ℂ => MvPolynomial.pderiv j S)
          (α j).val R) P
    Complex.normSq (symbolValue D ξ)

def EqualStrength {d : ℕ} (P P' : MvPolynomial (Fin d) ℂ) : Prop :=
  P ≠ 0 ∧ P' ≠ 0 ∧
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ξ : Fin d → ℝ,
      strengthSq P ξ ≤ C * strengthSq P' ξ ∧
        strengthSq P' ξ ≤ C * strengthSq P ξ

noncomputable def blockSum {m n : ℕ} (P : MvPolynomial (Fin m) ℂ)
    (Q : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin (m + n)) ℂ :=
  MvPolynomial.rename (Fin.castAdd n) P + MvPolynomial.rename (Fin.natAdd m) Q

noncomputable def blockWeight {m n : ℕ} (P : MvPolynomial (Fin m) ℂ)
    (Q : MvPolynomial (Fin n) ℂ) (ξ : Fin m → ℝ) (η : Fin n → ℝ) : ℝ :=
  Complex.normSq (symbolValue P ξ + symbolValue Q η) +
    (strengthSq P ξ - Complex.normSq (symbolValue P ξ)) +
    (strengthSq Q η - Complex.normSq (symbolValue Q η))

def PreservesEqualStrength : Prop :=
  ∀ (m n : ℕ) (U : Set (Fin m → ℝ)) (V : Set (Fin n → ℝ)),
    IsOpen U → IsOpen V →
    ∀ (P P' : MvPolynomial (Fin m) ℂ) (Q Q' : MvPolynomial (Fin n) ℂ),
      EqualStrength P P' → EqualStrength Q Q' →
        EqualStrength (blockSum P Q) (blockSum P' Q')

theorem main :
    (¬ PreservesEqualStrength) ∧
      (∀ (m n : ℕ) (U : Set (Fin m → ℝ)) (V : Set (Fin n → ℝ)),
        IsOpen U → IsOpen V →
        ∀ (P P' : MvPolynomial (Fin m) ℂ) (Q Q' : MvPolynomial (Fin n) ℂ),
          EqualStrength P P' → EqualStrength Q Q' →
            (EqualStrength (blockSum P Q) (blockSum P' Q') ↔
              (∃ (ξ : Fin m → ℝ) (η : Fin n → ℝ),
                symbolValue P ξ + symbolValue Q η ≠ 0) ∧
              (∃ (ξ : Fin m → ℝ) (η : Fin n → ℝ),
                symbolValue P' ξ + symbolValue Q' η ≠ 0) ∧
              (∃ C : ℝ, 1 ≤ C ∧ ∀ (ξ : Fin m → ℝ) (η : Fin n → ℝ),
                Complex.normSq (symbolValue P ξ + symbolValue Q η) ≤
                  C * blockWeight P' Q' ξ η ∧
                Complex.normSq (symbolValue P' ξ + symbolValue Q' η) ≤
                  C * blockWeight P Q ξ η))) := by
  sorry

end OMA.S_mo_266734
