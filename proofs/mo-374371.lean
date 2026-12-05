import OMAStatements.S_mo_374371
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped BigOperators

lemma OMA.esymm_eval_shift (s : Multiset ℝ) (t : ℝ) :
    (s.map (fun a => t + a)).prod =
      ∑ j ∈ Finset.range (s.card + 1), s.esymm j * t ^ (s.card - j) := by
  have h := congrArg (Polynomial.eval t) (Multiset.prod_X_add_C_eq_sum_esymm s)
  rw [Polynomial.eval_multiset_prod, Polynomial.eval_finsetSum, Multiset.map_map] at h
  simpa [Function.comp_def] using h

theorem OMA.solution : type_of% @OMA.S_mo_374371.main := by
  intro n x
  let s := (Finset.univ : Finset (Fin n)).val.map x
  have hcard : s.card = n := by simp [s]
  have hs0 : s.esymm 0 = 1 := by
    simp [Multiset.esymm, Multiset.powersetCard_zero_left]
  constructor
  · intro h i
    by_contra! hi
    have ht : 0 < -x i := neg_pos.mpr hi
    have hzero : (s.map (fun a => -x i + a)).prod = 0 := by
      apply Multiset.prod_eq_zero
      exact Multiset.mem_map.mpr ⟨x i, Multiset.mem_map.mpr ⟨i, by simp, rfl⟩, by simp⟩
    rw [OMA.esymm_eval_shift] at hzero
    have hp : 0 < ∑ j ∈ Finset.range (s.card + 1), s.esymm j * (-x i) ^ (s.card - j) := by
      apply Finset.sum_pos'
      · intro j hj
        apply mul_nonneg _ (pow_nonneg ht.le _)
        by_cases hj0 : j = 0
        · simp [hj0, hs0]
        · exact h j (Nat.one_le_iff_ne_zero.mpr hj0) (by
            rw [← hcard]
            exact Nat.le_of_lt_succ (Finset.mem_range.mp hj))
      · exact ⟨0, by simp, by simpa [hs0] using pow_pos ht s.card⟩
    exact (ne_of_gt hp) hzero
  · intro h j _ _
    rw [Finset.esymm_map_val]
    exact Finset.sum_nonneg fun t _ => Finset.prod_nonneg fun i _ => h i