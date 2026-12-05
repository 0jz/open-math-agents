import OMAStatements.S_mo_294627
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

theorem OMA.solution : type_of% @OMA.S_mo_294627.main := by
  intro x hx
  let f (n : ℤ) : ℝ := Real.exp (-(x / 2) * |(n : ℝ)|)
  have hn : Summable (fun n : ℕ => Real.exp ((n : ℝ) * -(x / 2))) :=
    Real.summable_exp_nat_mul_iff.mpr (by linarith)
  have hf : Summable f := by
    apply summable_int_iff_summable_nat_and_neg.mpr
    have ha (n : ℕ) : |(n : ℝ)| = n := abs_of_nonneg (Nat.cast_nonneg n)
    constructor <;> simpa [f, ha, mul_comm] using hn
  have hm : Summable (fun q : ℤ × ℤ => f q.1 * f q.2) := by
    apply (summable_prod_of_nonneg (fun q : ℤ × ℤ => show 0 ≤ f q.1 * f q.2 by dsimp [f]; positivity)).mpr
    exact ⟨fun n => hf.mul_left (f n), by simp only [tsum_mul_left]; exact hf.mul_right _⟩
  refine hm.of_nonneg_of_le (fun _ => Real.exp_nonneg _) ?_
  intro q
  dsimp [f]
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  let a : ℝ := q.1
  let b : ℝ := q.2
  let r := Real.sqrt (a ^ 2 + b ^ 2)
  change -x * r ≤ -(x / 2) * |a| + -(x / 2) * |b|
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hs : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have ha : |a| ≤ r := (sq_le_sq₀ (abs_nonneg _) hr).mp (by rw [sq_abs, hs]; linarith [sq_nonneg b])
  have hb : |b| ≤ r := (sq_le_sq₀ (abs_nonneg _) hr).mp (by rw [sq_abs, hs]; linarith [sq_nonneg a])
  nlinarith [mul_nonneg hx.le (sub_nonneg.mpr ha), mul_nonneg hx.le (sub_nonneg.mpr hb)]
