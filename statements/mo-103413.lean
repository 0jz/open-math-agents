import Mathlib

/-!
# Rational solutions of $x (y - z) y (z - x) z (x - y) = t^2$

Source: https://mathoverflow.net/questions/103413
Credit: @bufoproover

The problem asks how many disjoint lattices formed by Vieta jumps are needed
to cover every rational solution of the displayed equation. A solution is
an ordered rational quadruple `(x, y, z, t)` satisfying the equation, including
solutions with `t = 0`. The equation is homogeneous, but scaled quadruples
are not identified.

For the lattice count, fix the substitution `t = x*y*z*u`. Where `x*y*z ≠ 0`,
the reduced equation is `(y-z)*(z-x)*(x-y) = x*y*z*u^2`. A jump fixes `u`
and two of `x, y, z`, and replaces the remaining coordinate by the other
distinct rational root of the reduced equation, provided it is genuinely
quadratic in that coordinate and the new product `x*y*z` is nonzero. The new
`t` is determined by the same substitution. A repeated root or an equation
of degree less than two gives no jump. Solutions with `x*y*z = 0` remain in
the solution set and have no jumps.

A lattice is an equivalence class under finite sequences of these jumps,
including the empty sequence. The alternative substitution `t = x*(y-z)*u`
is suggested as a way to move between lattices, not as a jump within the
fixed substitution used for the count. The proposed answer is that infinitely
many lattices are needed.
-/

namespace OMA.S_mo_103413

abbrev RationalSolution :=
  {p : ℚ × ℚ × ℚ × ℚ //
    let (x, y, z, t) := p
    x * (y - z) * y * (z - x) * z * (x - y) = t ^ 2}

def VietaJump (p q : RationalSolution) : Prop :=
  let (x, y, z, t) := p.val
  let (a, b, c, s) := q.val
  x * y * z ≠ 0 ∧ a * b * c ≠ 0 ∧
    t / (x * y * z) = s / (a * b * c) ∧
    ((y = b ∧ z = c ∧ y ≠ z ∧ x ≠ a) ∨
     (z = c ∧ x = a ∧ z ≠ x ∧ y ≠ b) ∨
     (x = a ∧ y = b ∧ x ≠ y ∧ z ≠ c))

theorem main : Infinite (Quot VietaJump) := by
  sorry

end OMA.S_mo_103413
