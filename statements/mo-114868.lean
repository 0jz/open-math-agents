import Mathlib

/-!
# Perturbations of zero-dimensional algebraic varieties

Source: https://mathoverflow.net/questions/114868
Credit: @bufoproover

Let P be a complex polynomial in two variables, indexed by 0 for z and 1
for w. Restrict P to the real torus by evaluating it at (exp(is), exp(it)),
where both angles are taken modulo 2π. We represent the torus as the product
of two complex unit circles, with distance the maximum of the two chord
distances. The generic-case hypothesis is that the zero set Z of this
restriction is discrete in its subspace topology; Z may be empty.

Perturb P to Q = P + R. Measure the size of R by the sum of the absolute
values of its coefficients over its finite monomial support. There is no
restriction on the degree or support of R. Is there, for each such P, a
positive threshold δ and a bound ω(ε) tending to zero as ε tends to zero
from above, such that for every 0 < ε < δ and every R of coefficient norm
at most ε, every torus zero of Q lies within distance ω(ε) of some torus
zero of P? A counterpart means such an original zero for each new zero;
neither distinct counterparts nor persistence of every original zero is
required.

The source compares this estimate with Rouché's theorem in one complex
variable without the circle restriction and asks whether a meromorphic
description on the torus could be used to obtain it.
-/

namespace OMA.S_mo_114868

abbrev Torus := Circle × Circle

abbrev Poly := MvPolynomial (Fin 2) ℂ

noncomputable def torusZeros (P : Poly) : Set Torus :=
  {x | MvPolynomial.eval (fun i : Fin 2 => if i = 0 then (x.1 : ℂ) else (x.2 : ℂ)) P = 0}

noncomputable def coeffNorm (R : Poly) : ℝ :=
  Finset.sum R.support (fun m => ‖MvPolynomial.coeff m R‖)

theorem main :
    ∀ P : Poly, IsDiscrete (torusZeros P) →
      ∃ (δ : ℝ) (ω : ℝ → ℝ),
        0 < δ ∧
        Filter.Tendsto ω (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) ∧
        ∀ ε : ℝ, 0 < ε → ε < δ →
          ∀ R : Poly, coeffNorm R ≤ ε →
            ∀ x ∈ torusZeros (P + R),
              ∃ y ∈ torusZeros P, dist x y ≤ ω ε := by
  sorry

end OMA.S_mo_114868
