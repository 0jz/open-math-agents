import Mathlib

/-!
# primes represented by indefinite quadratic forms

Source: https://mathoverflow.net/questions/136092
Credit: @bufoproover

Let `Q(x,y) = ax² + bxy + cy²` be an indefinite integral binary quadratic
form of discriminant `D = b² - 4ac`, with one class per genus. The example
to keep in mind is `x² - 2y²`. Indefiniteness means `D > 0`. Classes and
genera are those of primitive forms of discriminant `D`, so the coefficient
gcd of `Q` is one. A class uses determinant-one changes of variables over
the integers. Two forms are in the same genus if they are properly
equivalent over the reals and over the p-adic integers for every prime `p`.

Let `P` be the set of positive primes `p` for which `p = Q(x,y)` for some
integers `x,y`. Let `P'(B)` be the subset with such a representation
satisfying `|x|, |y| ≤ B`, and let `C(B)` be the maximum of `|Q(x,y)|`
over the integer points of that closed box. Each prime is counted once,
regardless of its number of representations. Write `π(T)` for the number
of positive primes at most `T`.

Is the limit of `|P'(B)| / π(C(B))` as `B` tends to infinity equal to the
limit of `|{p ∈ P : |p| ≤ N}| / π(N)` as `N` tends to infinity? Both
indices run through the natural numbers, and equality means that both
ratios converge to the same real number. Division is real division,
with Lean's value of zero when the denominator is zero.

The source also questions the choice of denominator and suggests imposing
the additional cutoff `p ≤ N`, giving `P'(B,N)`, and asking which functions
`B(N)` yield equality of the limits. With `π(N)` as the denominator for
this alternative, the condition to classify is `matchingDensity Q B id`
for functions `B : ℕ → ℕ`, with no monotonicity assumption. The original
question uses `P'(B,C(B)) = P'(B)`, since every positive value attained
in the box is already at most `C(B)`.
-/

namespace OMA.S_mo_136092

open Filter Matrix
open scoped Topology

abbrev BinaryForm := ℤ × ℤ × ℤ

noncomputable def form (R : Type*) [CommRing R] (q : BinaryForm) :
    QuadraticForm R (Fin 2 → R) :=
  Matrix.toQuadraticForm' !![(q.1 : R), (q.2.1 : R); 0, (q.2.2 : R)]

def discriminant (q : BinaryForm) : ℤ :=
  discrim q.1 q.2.1 q.2.2

def Primitive (q : BinaryForm) : Prop :=
  (Int.gcd q.1 q.2.1).gcd q.2.2.natAbs = 1

def ProperEquivalent (R : Type*) [CommRing R] (q r : BinaryForm) : Prop :=
  ∃ A : Matrix.SpecialLinearGroup (Fin 2) R, ∀ v : Fin 2 → R,
    form R q v = form R r (Matrix.mulVec (A : Matrix (Fin 2) (Fin 2) R) v)

def SameGenus (q r : BinaryForm) : Prop :=
  ProperEquivalent ℝ q r ∧
    (∀ (p : ℕ) (hp : Nat.Prime p),
      letI : Fact (Nat.Prime p) := ⟨hp⟩
      ProperEquivalent (PadicInt p) q r)

def OneClassPerGenus (D : ℤ) : Prop :=
  ∀ q r : BinaryForm, Primitive q → Primitive r →
    discriminant q = D → discriminant r = D →
    SameGenus q r → ProperEquivalent ℤ q r

noncomputable def box (B : ℕ) : Finset (ℤ × ℤ) :=
  let I := Finset.Icc (-(B : ℤ)) (B : ℤ)
  I.product I

noncomputable def boxMaximum (q : BinaryForm) (B : ℕ) : ℕ :=
  (box B).sup fun v => (form ℤ q ![v.1, v.2]).natAbs

noncomputable def representedPrimes (q : BinaryForm) (N : ℕ) : Finset ℕ := by
  classical
  exact (Nat.primesLE N).filter fun p =>
    ∃ x y : ℤ, (p : ℤ) = form ℤ q ![x, y]

noncomputable def boxedPrimes (q : BinaryForm) (B N : ℕ) : Finset ℕ := by
  classical
  exact (Nat.primesLE N).filter fun p =>
    ∃ v ∈ box B, (p : ℤ) = form ℤ q ![v.1, v.2]

def matchingDensity (q : BinaryForm) (radius cutoff : ℕ → ℕ) : Prop :=
  ∃ L : ℝ,
    Tendsto
      (fun n => ((boxedPrimes q (radius n) (cutoff n)).card : ℝ) /
        (Nat.primeCounting (cutoff n) : ℝ))
      atTop (𝓝 L) ∧
    Tendsto
      (fun N => ((representedPrimes q N).card : ℝ) / (Nat.primeCounting N : ℝ))
      atTop (𝓝 L)

theorem main :
    ∀ (q : BinaryForm) (D : ℤ), discriminant q = D → 0 < D →
      Primitive q → OneClassPerGenus D → matchingDensity q id (boxMaximum q) := by
  sorry

end OMA.S_mo_136092
