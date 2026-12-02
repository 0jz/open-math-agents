import OMAStatements.S_mo_389414
import Mathlib

namespace W262A
open OMA.S_mo_389414

lemma prod_zpow_sum {ι : Type*} (a : Coeff) (ha : a ≠ 0) (f : ι → ℤ) (s : Finset ι) :
    ∏ i ∈ s, a ^ f i = a ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, zpow_add₀ ha]

lemma sum_range_w (n m : ℕ) : ∑ i ∈ Finset.range m, ((n : ℤ) - 2 * (i : ℤ)) = (m : ℤ) * n - (m : ℤ) * ((m : ℤ) - 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma sum_weight (n : ℕ) : ∑ i : Fin (n + 1), weight n i = 0 := by
  unfold weight
  rw [Fin.sum_univ_eq_sum_range (fun i => (n : ℤ) - 2 * (i : ℤ)) (n + 1), sum_range_w]
  push_cast; ring

lemma rootQ_ne : rootQ ≠ 0 := RatFunc.X_ne_zero

lemma ladder_le (n k : ℕ) (out inp : Index n) (h : ladderEntry n k out inp ≠ 0) :
    out ≤ inp ∧ (out = inp → k = 0) := by
  obtain ⟨i', j'⟩ := out
  obtain ⟨i, j⟩ := inp
  unfold ladderEntry at h
  change (if i'.val + k = i.val ∧ j.val + k = j'.val then _ else _) ≠ 0 at h
  split_ifs at h with hc
  swap
  · exact absurd rfl h
  obtain ⟨h1, h2⟩ := hc
  constructor
  · change toLex (i', j') ≤ toLex (i, j)
    rw [Prod.Lex.toLex_le_toLex]
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      right
      refine ⟨Fin.ext (by simpa using h1), ?_⟩
      exact Fin.le_of_eq (Fin.ext (by simpa using h2.symm))
    · left
      exact (Fin.lt_def.mpr (show i'.val < i.val by omega) : i' < i)
  · intro he
    have : i' = i := congrArg Prod.fst he
    subst this
    omega

theorem solution : ∀ n : ℕ, (rMatrix n).det = 1 := by
  intro n
  rw [Matrix.det_of_isUpperTriangular]
  · have hd : ∀ x : Index n, rMatrix n x x = rootQ ^ (weight n (ofLex x).1 * weight n (ofLex x).2) := by
      intro x
      unfold rMatrix
      rw [Finset.sum_eq_single 0]
      · simp [ladderEntry, qFactorial]
      · intro k _ hk
        by_contra hne
        exact hk ((ladder_le n k x x hne).2 rfl)
      · intro h; simp at h
    simp only [hd]
    rw [prod_zpow_sum _ rootQ_ne]
    have : ∑ x : Index n, weight n (ofLex x).1 * weight n (ofLex x).2 = 0 := by
      show ∑ x : Fin (n + 1) × Fin (n + 1), weight n x.1 * weight n x.2 = 0
      rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, sum_weight, zero_mul]
    rw [this, zpow_zero]
  · intro i j hij
    unfold rMatrix
    rw [Finset.sum_eq_zero, mul_zero]
    intro k _
    by_contra hne
    exact absurd (ladder_le n k i j hne).1 (not_le.mpr hij)

end W262A

theorem OMA.solution : type_of% @OMA.S_mo_389414.main := W262A.solution
