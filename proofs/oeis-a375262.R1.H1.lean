import OMAReductions.R_oeis_a375262_R1
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Tactic

-- Credit: @albenweeks
private noncomputable def p (k : ℕ) : ℚ := Nat.nth Nat.Prime k

private theorem p_two (k : ℕ) : 2 ≤ p k := by
  unfold p
  exact_mod_cast (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k).two_le

private theorem sum_bound (n : ℕ) :
    1 + ∑ k ∈ Finset.range n, 1 / p k ≤ ∏ k ∈ Finset.range n, ((p k+1)/(p k-1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have htwo := p_two n
    have hp : 0 < p n := by linarith
    have hd : 0 < p n - 1 := by linarith
    have hr : 0 ≤ 1 / p n := by positivity
    have hs : 0 ≤ ∑ k ∈ Finset.range n, 1 / p k := by
      exact Finset.sum_nonneg fun k _ => one_div_nonneg.mpr (by linarith [p_two k])
    have hf : 1 + 1 / p n ≤ (p n+1) / (p n-1) := by
      rw [le_div_iff₀ hd]
      nlinarith [div_mul_cancel₀ (1 : ℚ) hp.ne']
    calc
      _ ≤ (1 + ∑ k ∈ Finset.range n, 1 / p k) * (1 + 1 / p n) := by nlinarith [mul_nonneg hs hr]
      _ ≤ _ := mul_le_mul ih hf (by linarith) (by linarith)

theorem OMA.solution : OMA.R_oeis_a375262_R1.H1 := by
  intro R
  by_contra! h
  have hsum : Summable (fun k : ℕ => 1 / ((Nat.nth Nat.Prime k : ℕ) : ℝ)) := by
    apply summable_of_sum_range_le (c := (R:ℝ)) (fun _ => by positivity)
    intro n
    have hb := sum_bound n
    have hlt := h n
    change (∏ k ∈ Finset.range n, ((p k+1)/(p k-1))) < R at hlt
    have hle : (∑ k ∈ Finset.range n, 1 / p k) ≤ R := by linarith
    dsimp [p] at hle
    have hr : ((∑ k ∈ Finset.range n, 1 / ((Nat.nth Nat.Prime k : ℕ) : ℚ) : ℚ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast hle
    push_cast at hr
    exact hr
  apply Nat.Primes.not_summable_one_div
  let e : ℕ ≃ Nat.Primes :=
    { toFun := fun k => ⟨Nat.nth Nat.Prime k, Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k⟩
      invFun := fun q => Nat.count Nat.Prime q
      left_inv := fun k => Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime k
      right_inv := fun q => Subtype.ext (Nat.nth_count q.property) }
  exact e.summable_iff.mp hsum
