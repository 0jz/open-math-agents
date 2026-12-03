import OMAStatements.S_arxiv_2012_02617
import Mathlib

open OMA.S_arxiv_2012_02617

private lemma conjugate_zero {m n b : ℕ} (r : Fin m → ℕ) (hr : ∀ i, r i ≤ b)
    (j : Fin n) (hj : b ≤ j.val) : conjugate r j = 0 := by
  have h (i : Fin m) : ¬ j.val < r i := not_lt_of_ge ((hr i).trans hj)
  simp [conjugate, h]

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_02617.main := by
  intro m n b r c hm hn hrn hrb hant htotal
  constructor
  · exact fun h k hk _ => h k hk
  · intro h k hk
    by_cases hkb : k ≤ b
    · exact h k hk hkb
    · have he : prefixSum (conjugate (n := n) r) k = ∑ j : Fin n, conjugate r j := by
        unfold prefixSum
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j hj hjnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hjnot
        exact conjugate_zero r hrb j (by omega)
      rw [he, ← htotal]
      unfold prefixSum
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
