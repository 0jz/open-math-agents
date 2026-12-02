import Mathlib

/-!
# Bound for the degree of the field of definition for a closed point of a variety

Source: https://mathoverflow.net/questions/128388
Credit: @bufoproover

Let `k` be a field and let `X = Spec(A)` be a nonempty affine variety presented
by `A = k[x₁, …, xₙ]/(f₁, …, fₘ)`. Is there an upper bound on the least
residue field degree `[l : k]` of a closed point `Spec(l) → X` that depends
only on `k`, `n`, and the degrees of the defining polynomials? The source
also asks what can be said for `C_r` fields and seeks references for finite
fields or other `C_1` fields.

The variables and equations are indexed by `Fin n` and `Fin m`, respectively,
with `n` and `m` natural numbers. Nonemptiness means that the ideal generated
by the equations is proper. Degrees are total degrees, with the zero
polynomial assigned degree zero. Prescribing upper bounds on the degrees
is equivalent to prescribing exact degrees for this question, since there
are only finitely many lists of exact degrees below any fixed list of bounds.

The affirmative statement asks for a common zero in a finite field extension
of degree at most the bound. The field generated over `k` by the coordinates
of such a zero is the residue field of the resulting closed point and has
no larger degree. Conversely, the coordinates of a closed point give a
common zero over its residue field.
-/

namespace OMA.S_mo_128388

abbrev HasBoundedCommonZero.{u} {k : Type u} [Field k] {n m : ℕ}
    (f : Fin m → MvPolynomial (Fin n) k) (B : ℕ) : Prop :=
  ∃ (l : Type u) (hl : Field l),
    letI : Field l := hl
    ∃ ha : Algebra k l,
      letI : Algebra k l := ha
      FiniteDimensional k l ∧ Module.finrank k l ≤ B ∧
        ∃ x : Fin n → l, ∀ j, MvPolynomial.eval₂ (algebraMap k l) x (f j) = 0

theorem main :
    ∀ (k : Type _) [Field k] (n m : ℕ) (d : Fin m → ℕ),
      ∃ B : ℕ, ∀ f : Fin m → MvPolynomial (Fin n) k,
        (∀ j, (f j).totalDegree ≤ d j) →
        Ideal.span (Set.range f) ≠ ⊤ →
        HasBoundedCommonZero f B := by
  sorry

end OMA.S_mo_128388
