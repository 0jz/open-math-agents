import OMAStatements.S_mo_143922
import Mathlib.Algebra.Field.ULift
import Mathlib.FieldTheory.PerfectClosure
import Mathlib.FieldTheory.RatFunc.Basic

open OMA.S_mo_143922

universe u

private theorem counterexample : ¬ (type_of% @OMA.S_mo_143922.main.{u}) := by
  intro h
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let F := ULift.{u} (ZMod 3)
  let k := PerfectClosure (RatFunc F) 3
  obtain ⟨r, hr, frob, hfrob, _⟩ := h 3 k
  have fixed (x : k) : x ^ (3 ^ r) = x := by
    apply (algebraMap k (AlgebraicClosure k)).injective
    rw [map_pow, ← hfrob, frob.commutes]
  let j : Polynomial F →+* k :=
    (PerfectClosure.of (RatFunc F) 3).comp (algebraMap (Polynomial F) (RatFunc F))
  have hj : Function.Injective j :=
    (PerfectClosure.of (RatFunc F) 3).injective.comp
      (IsFractionRing.injective (Polynomial F) (RatFunc F))
  have hX : (Polynomial.X : Polynomial F) ^ (3 ^ r) = Polynomial.X := by
    apply hj
    rw [map_pow, fixed]
  have hq : 1 < 3 ^ r := one_lt_pow₀ (by decide) hr.ne'
  have hcoeff := congrArg (fun f : Polynomial F => f.coeff (3 ^ r)) hX
  rw [Polynomial.coeff_X_pow_self, Polynomial.coeff_X, if_neg hq.ne] at hcoeff
  exact one_ne_zero hcoeff

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_143922.main) :=
  counterexample
