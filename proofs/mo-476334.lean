import OMAStatements.S_mo_476334
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_476334.main := by
  intro n hn
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n) ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply,
    ArithmeticFunction.natCoe_apply] at h
  have hne : n ≠ 1 := Nat.ne_of_gt hn
  rw [if_neg hne] at h
  have h0 : n ≠ 0 := by omega
  have hsum : ∑ x ∈ n.divisorsAntidiagonal,
      ArithmeticFunction.moebius x.1 * (ArithmeticFunction.zeta x.2 : ℤ) =
      ∑ d ∈ n.divisors, ArithmeticFunction.moebius d := by
    rw [← Nat.sum_divisorsAntidiagonal (f := fun d _ => ArithmeticFunction.moebius d)]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx2 : x.2 ≠ 0 := (Nat.mem_divisorsAntidiagonal.mp hx).1 |> fun hmul => by
      intro h2; rw [h2, mul_zero] at hmul; exact h0 hmul.symm
    simp [ArithmeticFunction.zeta_apply, hx2]
  rw [← hsum]
  exact h
