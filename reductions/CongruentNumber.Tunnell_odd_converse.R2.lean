import FormalConjectures.Wikipedia.CongruentNumber

-- Reduction CongruentNumber.Tunnell_odd_converse.R2 of Congruent Number — Tunnell odd converse
-- Credit: @Bondyboy2001
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Converse of Tunnell's theorem (odd case): the congruent number curve, split mod 8

The elementary half of the problem is proved here: a rational point `(x, y)` with `y ≠ 0` on
the congruent number curve `y^2 = x^3 - n^2 x` gives the rational right triangle with legs
`(x^2 - n^2)/y` and `2 n x / y`, hypotenuse `(x^2 + n^2)/y`, and area `n` (lemma `congruent_of_point`).
What is left is the existence of such a point, which is the arithmetic content of the problem.
It is split by the residue of `n` modulo 8.

* `H1`: every squarefree `n ≡ 5, 7 (mod 8)` has such a point. For these `n` Tunnell's criterion
  always holds, since `2x^2 + y^2 + 8z^2` and `2x^2 + y^2 + 32z^2` are never `5` or `7` mod 8 for
  odd values, so both counts are 0. So `H1` carries no counting hypothesis. It is the classical
  "5, 6, 7 mod 8" conjecture in the odd classes (known for primes by Heegner and Monsky, and in
  general a consequence of BSD).
* `H2`: every squarefree `n ≡ 1, 3 (mod 8)` that satisfies Tunnell's criterion has such a point.
  Here the criterion is a genuine restriction, and this is the part where Tunnell's
  modular-forms computation and BSD are used.
-/

namespace OMA.R_CongruentNumber_Tunnell_odd_converse_R2

/-- Odd classes 5 and 7 mod 8: the congruent number curve has a rational point off the 2-torsion. -/
def H1 : Prop := ∀ n : ℕ, Squarefree n → (n % 8 = 5 ∨ n % 8 = 7) →
    ∃ x y : ℚ, y ≠ 0 ∧ y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x

/-- Odd classes 1 and 3 mod 8, under Tunnell's criterion: the same conclusion. -/
def H2 : Prop := ∀ n : ℕ, Squarefree n → (n % 8 = 1 ∨ n % 8 = 3) →
    2 * (CongruentNumber.A n).ncard = (CongruentNumber.B n).ncard →
    ∃ x y : ℚ, y ≠ 0 ∧ y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x

/-- A rational point with `y ≠ 0` on `y^2 = x^3 - n^2 x` gives a rational right triangle of area `n`. -/
lemma congruent_of_point (n : ℕ) (x y : ℚ) (hy : y ≠ 0) (h : y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x) :
    CongruentNumber.congruentNumber n := by
  refine ⟨(x ^ 2 - (n : ℚ) ^ 2) / y, 2 * (n : ℚ) * x / y, (x ^ 2 + (n : ℚ) ^ 2) / y, ?_, ?_⟩
  · field_simp
    ring
  · field_simp
    linear_combination (n : ℚ) * h

theorem main : H1 → H2 → type_of% @CongruentNumber.Tunnell_odd_converse := by
  intro h1 h2 n hsqf hodd hc
  have h8 : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by
    obtain ⟨k, rfl⟩ := hodd
    omega
  rcases h8 with h | h | h | h
  · obtain ⟨x, y, hy, hp⟩ := h2 n hsqf (Or.inl h) hc
    exact congruent_of_point n x y hy hp
  · obtain ⟨x, y, hy, hp⟩ := h2 n hsqf (Or.inr h) hc
    exact congruent_of_point n x y hy hp
  · obtain ⟨x, y, hy, hp⟩ := h1 n hsqf (Or.inl h)
    exact congruent_of_point n x y hy hp
  · obtain ⟨x, y, hy, hp⟩ := h1 n hsqf (Or.inr h)
    exact congruent_of_point n x y hy hp

end OMA.R_CongruentNumber_Tunnell_odd_converse_R2
