import FormalConjectures.ErdosProblems.«409»
import Mathlib.Data.Matrix.Mul

/-! An exact matrix-power formula for the first prime hitting time. -/

open scoped Nat

abbrev OMA.step (n : ℕ) : ℕ := Nat.totient n + 1

-- State zero is an absorbing exit. From a decreasing row there is one
-- edge to the totient successor and one edge to the exit.
def OMA.pathMatrix (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℕ :=
  Matrix.of fun i j =>
    if i = 0 then (if j = 0 then 1 else 0)
    else if h : OMA.step i.val < i.val then
      (if j = 0 then 1 else 0) +
      (if j = (⟨OMA.step i.val, h.trans i.isLt⟩ : Fin (m + 1)) then 1 else 0)
    else 0

noncomputable def OMA.answer (n : ℕ) : ℕ :=
  if n = 1 then 1 else (OMA.pathMatrix n ^ (n - 2)) ⟨n, Nat.lt_succ_self n⟩ 0

lemma OMA.pow_exit (m k : ℕ) : (OMA.pathMatrix m ^ k) 0 0 = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp [OMA.pathMatrix, ite_mul, Finset.sum_ite_eq']
    exact ih

lemma OMA.pow_down {m : ℕ} (k : ℕ) {i : Fin (m + 1)} (hi : i ≠ 0)
    (h : OMA.step i.val < i.val) :
    (OMA.pathMatrix m ^ (k + 1)) i 0 =
      1 + (OMA.pathMatrix m ^ k) ⟨OMA.step i.val, h.trans i.isLt⟩ 0 := by
  rw [pow_succ', Matrix.mul_apply]
  simp [OMA.pathMatrix, hi, h, add_mul, ite_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq']
  exact OMA.pow_exit m k

lemma OMA.pow_stop {m : ℕ} (k : ℕ) {i : Fin (m + 1)} (hi : i ≠ 0)
    (h : ¬ OMA.step i.val < i.val) : (OMA.pathMatrix m ^ (k + 1)) i 0 = 0 := by
  rw [pow_succ', Matrix.mul_apply]
  simp [OMA.pathMatrix, hi, h]

lemma OMA.down_iff {n : ℕ} (hn : 1 < n) : OMA.step n < n ↔ ¬ n.Prime := by
  have hlt := Nat.totient_lt n hn
  have he := Nat.totient_eq_iff_prime (show 0 < n by omega)
  constructor
  · intro hd hp
    have hh := he.mpr hp
    change Nat.totient n + 1 < n at hd
    omega
  · intro hp
    have hh : Nat.totient n ≠ n - 1 := fun e => hp (he.mp e)
    change Nat.totient n + 1 < n
    omega

lemma OMA.prime_least {n : ℕ} (hp : n.Prime) :
    IsLeast {r | (OMA.step^[r] n).Prime} (0 : ℕ) := by
  refine ⟨?_, fun _ _ => Nat.zero_le _⟩
  change (OMA.step^[0] n).Prime
  simpa only [Function.iterate_zero_apply] using hp

lemma OMA.next_least {n k : ℕ} (hp : ¬ n.Prime)
    (hk : IsLeast {r | (OMA.step^[r] (OMA.step n)).Prime} k) :
    IsLeast {r | (OMA.step^[r] n).Prime} (k + 1) := by
  refine ⟨?_, ?_⟩
  · change (OMA.step^[k + 1] n).Prime
    rw [Function.iterate_succ_apply]
    exact hk.1
  · intro r hr
    cases r with
    | zero =>
      change (OMA.step^[0] n).Prime at hr
      rw [Function.iterate_zero_apply] at hr
      exact (hp hr).elim
    | succ r =>
      apply Nat.succ_le_succ
      apply hk.2
      change (OMA.step^[r + 1] n).Prime at hr
      rw [Function.iterate_succ_apply] at hr
      exact hr

lemma OMA.pow_least {m : ℕ} (k : ℕ) (i : Fin (m + 1))
    (hi : 1 < i.val) (hk : i.val ≤ k + 2) :
    IsLeast {r | (OMA.step^[r] i.val).Prime} ((OMA.pathMatrix m ^ k) i 0) := by
  induction k generalizing i with
  | zero =>
    have hi0 : i ≠ 0 := by rintro rfl; simp at hi
    have he : i.val = 2 := by omega
    have hp : i.val.Prime := he.symm ▸ Nat.prime_two
    simpa [Matrix.one_apply, hi0] using OMA.prime_least hp
  | succ k ih =>
    have hi0 : i ≠ 0 := by rintro rfl; simp at hi
    by_cases hd : OMA.step i.val < i.val
    · rw [OMA.pow_down k hi0 hd, Nat.add_comm 1]
      apply OMA.next_least ((OMA.down_iff hi).mp hd)
      apply ih
      · change 1 < Nat.totient i.val + 1
        have ht := Nat.totient_pos.mpr (show 0 < i.val by omega)
        omega
      · change OMA.step i.val ≤ k + 2
        omega
    · rw [OMA.pow_stop k hi0 hd]
      exact OMA.prime_least (not_not.mp (mt (OMA.down_iff hi).mpr hd))

theorem OMA.solution : Erdos409.erdos_409.parts.i.answer = OMA.answer → type_of% @Erdos409.erdos_409.parts.i := by
  intro h
  rw [h]
  intro n hn
  change IsLeast {r | (OMA.step^[r] n).Prime} (OMA.answer n)
  by_cases he : n = 1
  · subst n
    rw [OMA.answer, if_pos rfl]
    apply OMA.next_least Nat.not_prime_one
    exact OMA.prime_least (by simpa only [OMA.step, Nat.totient_one] using Nat.prime_two)
  · rw [OMA.answer, if_neg he]
    exact OMA.pow_least (n - 2) ⟨n, Nat.lt_succ_self n⟩ (by change 1 < n; omega)
      (by change n ≤ n - 2 + 2; omega)
