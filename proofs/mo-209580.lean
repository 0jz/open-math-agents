import OMAStatements.S_mo_209580
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open scoped BigOperators
open Finset

namespace OMA.S_mo_209580

private theorem roundedQuotient_sum {ι : Type*} [Fintype ι]
    (w : ι → ℤ) (k : ι → ℕ) {b : ℤ}
    (hb : 1 < b) (hm : 2 * (∑ i, |w i|) < b) (e : ℕ) :
    roundedQuotient (∑ i, w i * b ^ k i) (b ^ e) =
      ∑ i ∈ univ.filter (fun i => e ≤ k i), w i * b ^ (k i - e) := by
  let low := ∑ i ∈ univ.filter (fun i => ¬ e ≤ k i), w i * b ^ k i
  let high := ∑ i ∈ univ.filter (fun i => e ≤ k i), w i * b ^ (k i - e)
  have bpos : 0 < b := by omega
  have epos : 0 < b ^ e := pow_pos bpos _
  have split : (∑ i, w i * b ^ k i) = low + high * b ^ e := by
    rw [← sum_filter_add_sum_filter_not _ (fun i => e ≤ k i), add_comm]
    congr 1
    unfold high
    rw [sum_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (mem_filter.mp hi).2]
  -- Terms below e have total magnitude strictly less than half the divisor.
  have lowBound : 2 * |low| < b ^ e := by
    cases e with
    | zero => simp [low]
    | succ d =>
      have absBound : |low| ≤ (∑ i, |w i|) * b ^ d := by
        calc
          |low| ≤ ∑ i ∈ univ.filter (fun i => ¬ d.succ ≤ k i), |w i * b ^ k i| :=
            abs_sum_le_sum_abs _ _
          _ ≤ ∑ i ∈ univ.filter (fun i => ¬ d.succ ≤ k i), |w i| * b ^ d := by
            refine sum_le_sum fun i hi => ?_
            rw [abs_mul, abs_of_pos (pow_pos bpos _)]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ (by omega) (by have := (mem_filter.mp hi).2; omega))
              (abs_nonneg _)
          _ ≤ ∑ i, |w i| * b ^ d :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
              (fun i _ _ => mul_nonneg (abs_nonneg _) (pow_nonneg bpos.le _))
          _ = (∑ i, |w i|) * b ^ d := by rw [sum_mul]
      rw [pow_succ]
      calc
        2 * |low| ≤ (2 * ∑ i, |w i|) * b ^ d := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left absBound (by norm_num)
        _ < b ^ d * b := by
          rw [mul_comm (b ^ d) b]
          exact mul_lt_mul_of_pos_right hm (pow_pos bpos _)
  have small : (2 * low + b ^ e) / (2 * b ^ e) = 0 := by
    have h₁ := le_abs_self low
    have h₂ := neg_abs_le low
    exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
  change roundedQuotient _ _ = high
  rw [split, roundedQuotient,
    show 2 * (low + high * b ^ e) + b ^ e =
      (2 * low + b ^ e) + high * (2 * b ^ e) by ring,
    Int.add_mul_ediv_right _ _ (by omega), small, zero_add]

private theorem extract_coefficient {ι : Type*} [Fintype ι]
    (w : ι → ℤ) (k : ι → ℕ) {b : ℤ}
    (hb : 1 < b) (hm : 2 * (∑ i, |w i|) < b) (e : ℕ) :
    let p := ∑ i, w i * b ^ k i
    roundedQuotient p (b ^ e) - b * roundedQuotient p (b ^ (e + 1)) =
      ∑ i ∈ univ.filter (fun i => k i = e), w i := by
  -- Terms above e occur in both quotients and cancel after scaling by b.
  dsimp only
  rw [roundedQuotient_sum w k hb hm, roundedQuotient_sum w k hb hm]
  simp only [sum_filter, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy (k i) e with h | h | h
  · simp [h.ne, show ¬ e ≤ k i by omega, show ¬ e + 1 ≤ k i by omega]
  · simp [h]
  · simp only [h.ne', if_false, h.le, show e + 1 ≤ k i by omega, if_true]
    rw [show k i - e = (k i - (e + 1)) + 1 by omega, pow_succ]
    ring

private def exponent {t : ℕ} (r : ℕ) (digits : Fin t → ℕ) : ℕ :=
  ∑ i, digits i * r ^ i.val

private theorem exponent_eq_ofDigits {t : ℕ} (r : ℕ) (digits : Fin t → ℕ) :
    exponent r digits = Nat.ofDigits r (List.ofFn digits) := by
  induction t with
  | zero => simp [exponent, List.ofFn_zero, Nat.ofDigits_nil]
  | succ t ih =>
    rw [List.ofFn_succ, Nat.ofDigits_cons, ← ih]
    simp [exponent, Fin.sum_univ_succ, pow_succ', mul_left_comm, Finset.mul_sum]

private theorem exponent_eq_iff {t r : ℕ} {x y : Fin t → ℕ}
    (hr : 1 < r) (hx : ∀ i, x i < r) (hy : ∀ i, y i < r) :
    exponent r x = exponent r y ↔ x = y := by
  constructor
  · intro h
    rw [exponent_eq_ofDigits, exponent_eq_ofDigits] at h
    apply List.ofFn_injective
    exact Nat.ofDigits_inj_of_len_eq hr (by simp)
      (fun _ hi => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hi; exact hx i)
      (fun _ hi => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hi; exact hy i) h
  · rintro rfl
    rfl

private theorem sum_choose_power (b : ℤ) (n : ℕ) :
    (1 + b) ^ n = ∑ j : Fin (n + 1), (n.choose j.val : ℤ) * b ^ j.val := by
  rw [add_comm, add_pow, Fin.sum_univ_eq_sum_range
    (fun j : ℕ => (n.choose j : ℤ) * b ^ j) (n + 1)]
  exact sum_congr rfl fun _ _ => by simp [mul_comm]

private theorem choose_eq_sum_matching (a c i j : ℕ) :
    binomialWithIntIndex (a + c) ((a : ℤ) - i + j) =
      ∑ k : Fin (a + c + 1), if k.val + j = c + i then
        ((a + c).choose k.val : ℤ) else 0 := by
  classical
  by_cases hj : j ≤ c + i
  · let k := c + i - j
    have hk : k + j = c + i := by dsimp [k]; omega
    by_cases hb : k ≤ a + c
    · have hz : 0 ≤ (a : ℤ) - i + j := by omega
      let l : Fin (a + c + 1) := ⟨k, by omega⟩
      rw [binomialWithIntIndex, if_pos hz, sum_eq_single l]
      · rw [if_pos (show l.val + j = c + i from hk)]
        congr 1
        change (a + c).choose (((a : ℤ) - i + j).toNat) = (a + c).choose k
        exact Nat.choose_symm_of_eq_add (by omega)
      · intro x _ hxl
        refine if_neg fun he => hxl (Fin.ext ?_)
        change x.val = k
        omega
      · simp
    · have hz : ¬ 0 ≤ (a : ℤ) - i + j := by omega
      rw [binomialWithIntIndex, if_neg hz]
      symm
      refine sum_eq_zero fun x _ => if_neg ?_
      have hx := x.isLt
      omega
  · have hz : 0 ≤ (a : ℤ) - i + j := by omega
    have hz' : a + c < ((a : ℤ) - i + j).toNat := by omega
    rw [binomialWithIntIndex, if_pos hz, Nat.choose_eq_zero_of_lt hz', Nat.cast_zero]
    symm
    exact sum_eq_zero fun x _ => if_neg (by omega)

end OMA.S_mo_209580

open OMA.S_mo_209580

theorem OMA.solution : type_of% @OMA.S_mo_209580.main := by
  classical
  intro t c a _ _
  dsimp only
  let n : Fin t → ℕ := fun i => a i + c
  let total := ∑ i, n i
  let r := t + c + total + 1
  let b : ℤ := 2 * ((t.factorial : ℤ) * 2 ^ total + 1)
  let v : Fin t → ℤ := fun i => b ^ (r ^ i.val)
  let e := exponent r (fun i : Fin t => c + i.val)
  let p := (∏ i, (1 + v i) ^ n i) * ∏ i, ∏ j ∈ Ioi i, (v j - v i)
  let M : Matrix (Fin t) (Fin t) ℤ := Matrix.of fun i j =>
    binomialWithIntIndex (n i) ((a i : ℤ) - i.val + j.val)
  change M.det = roundedQuotient p (b ^ e) - b * roundedQuotient p (b ^ (e + 1))
  let Digits := ∀ i : Fin t, Fin (n i + 1)
  let W : Equiv.Perm (Fin t) × Digits → ℤ := fun q =>
    (q.1.sign : ℤ) * ∏ i, ((n i).choose (q.2 i).val : ℤ)
  let K : Equiv.Perm (Fin t) × Digits → ℕ := fun q =>
    exponent r (fun i => (q.2 i).val + (q.1 i).val)
  have detRows (A : Matrix (Fin t) (Fin t) ℤ) :
      A.det = ∑ σ : Equiv.Perm (Fin t), (σ.sign : ℤ) * ∏ i, A i (σ i) := by
    rw [← Matrix.det_transpose A, Matrix.det_apply']
    rfl
  have expand (σ : Equiv.Perm (Fin t)) :
      (∏ i, (1 + v i) ^ n i * v i ^ (σ i).val) =
        ∑ k : Digits, (∏ i, ((n i).choose (k i).val : ℤ)) * b ^ K (σ, k) := by
    simp only [sum_choose_power, sum_mul, mul_assoc, ← pow_add]
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [prod_mul_distrib]
    congr 1
    simp only [v, ← pow_mul, K, exponent, prod_pow_eq_pow_sum]
    congr 2
    funext i
    exact Nat.mul_comm _ _
  -- Expanding the Vandermonde product selects one column exponent in each row.
  have productExpansion : p = ∑ q, W q * b ^ K q := by
    calc
      p = (∏ i, (1 + v i) ^ n i) * (Matrix.vandermonde v).det := by
        rw [Matrix.det_vandermonde]
      _ = ∑ σ : Equiv.Perm (Fin t), (σ.sign : ℤ) *
          ∏ i, (1 + v i) ^ n i * v i ^ (σ i).val := by
        rw [detRows, mul_sum]
        refine sum_congr rfl fun σ _ => ?_
        rw [prod_mul_distrib]
        simp only [Matrix.vandermonde_apply]
        ring
      _ = ∑ q, W q * b ^ K q := by
        rw [Fintype.sum_prod_type]
        simp only [expand, mul_sum, W, mul_assoc]
  have signAbs (σ : Equiv.Perm (Fin t)) : |(σ.sign : ℤ)| = 1 := by
    rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]
  have sumAbs : (∑ q, |W q|) = (t.factorial : ℤ) * 2 ^ total := by
    have sumAtOne (i : Fin t) :
        (∑ j : Fin (n i + 1), ((n i).choose j.val : ℤ)) = 2 ^ n i := by
      simpa using (sum_choose_power 1 (n i)).symm
    rw [Fintype.sum_prod_type]
    simp only [W, abs_mul, signAbs, one_mul, abs_prod, abs_of_nonneg (Int.natCast_nonneg _)]
    change (∑ _ : Equiv.Perm (Fin t), ∑ k : ∀ i : Fin t, Fin (n i + 1),
      ∏ i : Fin t, ((n i).choose (k i).val : ℤ)) = _
    rw [← Fintype.prod_sum (fun i (j : Fin (n i + 1)) => ((n i).choose j.val : ℤ))]
    simp only [sumAtOne, prod_pow_eq_pow_sum]
    simp [Fintype.card_perm, total]
  have matchExponent (σ : Equiv.Perm (Fin t)) (k : Digits) :
      K (σ, k) = e ↔ ∀ i, (k i).val + (σ i).val = c + i.val := by
    change exponent r _ = exponent r _ ↔ _
    rw [exponent_eq_iff (r := r) (by dsimp [r]; omega)]
    · exact funext_iff
    · intro i
      have hni : n i ≤ total := single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (mem_univ i)
      have hk := (k i).isLt
      have hs := (σ i).isLt
      dsimp [r]
      omega
    · intro i
      have hi := i.isLt
      dsimp [r]
      omega
  have coefficient : (∑ q ∈ univ.filter (fun q => K q = e), W q) = M.det := by
    rw [sum_filter, Fintype.sum_prod_type, detRows]
    refine sum_congr rfl fun σ _ => ?_
    simp only [matchExponent, W, M, Matrix.of_apply, n, choose_eq_sum_matching,
      Fintype.prod_sum, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    by_cases h : ∀ i, (k i).val + (σ i).val = c + i.val
    · simp [h]
    · rw [if_neg h]
      obtain ⟨i, hi⟩ := not_forall.mp h
      have hp : (∏ l, if (k l).val + (σ l).val = c + l.val then
          ((n l).choose (k l).val : ℤ) else 0) = 0 :=
        prod_eq_zero (mem_univ i) (if_neg hi)
      rw [hp, mul_zero]
  have hb : 1 < b := by
    have hm : 0 ≤ (t.factorial : ℤ) * 2 ^ total := by positivity
    dsimp [b]
    omega
  have hm : 2 * (∑ q, |W q|) < b := by
    rw [sumAbs]
    dsimp [b]
    omega
  rw [productExpansion, extract_coefficient W K hb hm, coefficient]
