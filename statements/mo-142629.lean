import Mathlib

/-!
# Does the difference of two converging infinite series correctly induce the non-trivial zeros of ζ(s)?

Source: https://mathoverflow.net/questions/142629
Credit: @bufoproover

The source contrasts an expression for the analytic continuation of ζ whose
two series do not converge separately in the critical strip with the proposal

Z(s) = (1 / (2 * (s - 1))) *
  (∑_{n=1}^∞ (s + (-1)^n * (1 + 2*n)) / n^s
   - ∑_{n=0}^∞ (s + (-1)^n * (1 + 2*n)) / (n+1)^s).

The edit gives an equivalent sum: omit the s in each numerator, replace
(-1)^n by (-1)^(n+1) in the second numerator, and add the two series.

Do the two series converge individually for Re(s) > 1 and recover the
non-trivial zeros of ζ shifted by 1? Convergence means convergence of the
partial sums in increasing index order, not necessarily absolute convergence.
The first series is indexed in Lean by writing its original index as n + 1,
and the second retains its original index n, with n ranging over ℕ in both
cases. Powers of positive bases with complex exponents use `Complex.cpow`;
the alternating signs use natural-number powers.

The proposed identity is
Z(s) = 2 * (1 - 2^(2-s)) * ζ(s-1) / (1-s) for Re(s) > 1, with s = 2
excluded only from this product formula because ζ(s-1) has a pole there.
The zero correspondence means that for 1 < Re(s) < 2, Z(s) vanishes exactly
when ζ(s-1) does. The additional zeros noted on Re(s) = 2 are outside this
comparison, and the Riemann hypothesis is not assumed.
-/

namespace OMA.S_mo_142629

noncomputable def firstTerm (s : ℂ) (n : ℕ) : ℂ :=
  (s + (-1 : ℂ) ^ (n + 1 : ℕ) * (1 + 2 * ((n : ℂ) + 1))) /
    Complex.cpow ((n : ℂ) + 1) s

noncomputable def secondTerm (s : ℂ) (n : ℕ) : ℂ :=
  (s + (-1 : ℂ) ^ n * (1 + 2 * (n : ℂ))) /
    Complex.cpow ((n : ℂ) + 1) s

noncomputable def Z (s : ℂ) : ℂ :=
  (1 / (2 * (s - 1))) *
    (tsum (firstTerm s) (SummationFilter.conditional ℕ) -
      tsum (secondTerm s) (SummationFilter.conditional ℕ))

theorem main :
    ∀ s : ℂ, 1 < s.re →
      Summable (firstTerm s) (SummationFilter.conditional ℕ) ∧
      Summable (secondTerm s) (SummationFilter.conditional ℕ) ∧
      (s ≠ 2 →
        Z s = 2 * (1 - Complex.cpow 2 (2 - s)) * riemannZeta (s - 1) / (1 - s)) ∧
      (s.re < 2 → (Z s = 0 ↔ riemannZeta (s - 1) = 0)) := by
  sorry

end OMA.S_mo_142629
