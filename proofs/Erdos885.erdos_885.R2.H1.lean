import OMAReductions.R_Erdos885_erdos_885_R2
import Mathlib

/-!
Step `Erdos885.erdos_885.R2.H1`.

Erdos 885 on `1 ≤ k ≤ 4`. For `k = 2, 3, 4` this is exactly the solved variants of the
conjecture in `FormalConjectures.ErdosProblems.885` (Erdos-Rosenfeld: `Ns = {12, 42}`;
Jimenez-Urroz: `Ns = {1936, 4900, 32400}`; and the `k = 4` witness set), so those cases are
discharged by citing them. For `k = 1` the set `Ns = {2}` works: `factorDifferenceSet 2`
contains `1 = |1 - 2|`, and `Set.ncard_le_ncard` against the finite intersection gives
`1 ≤ ncard`. Credit for the `k = 2, 3, 4` witnesses: formal-conjectures contributors.

-/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_Erdos885_erdos_885_R2.H1 := by
  intro k h1 h4
  interval_cases k
  · refine ⟨{2}, by decide, by decide, ?_⟩
    have hmem : (1 : ℕ) ∈ ⋂ n ∈ ({2} : Finset ℕ), Erdos885.factorDifferenceSet n := by
      first
        | (rw [Set.mem_iInter₂]
           intro n hn
           rw [Finset.mem_singleton] at hn
           subst hn
           exact ⟨1, 2, by norm_num, by norm_num⟩)
        | (simp only [Set.mem_iInter, Finset.mem_singleton]
           intro n hn _
           subst hn
           exact ⟨1, 2, by norm_num, by norm_num⟩)
    have hfin : (⋂ n ∈ ({2} : Finset ℕ), Erdos885.factorDifferenceSet n).Finite :=
      (Erdos885.factorDifferenceSet_finite (by norm_num)).subset (Set.iInter₂_subset 2 (by simp))
    have hle : ({1} : Set ℕ).ncard ≤
        (⋂ n ∈ ({2} : Finset ℕ), Erdos885.factorDifferenceSet n).ncard :=
      Set.ncard_le_ncard (Set.singleton_subset_iff.mpr hmem) hfin
    have hc : ({1} : Set ℕ).ncard = 1 := Set.ncard_singleton 1
    rw [hc] at hle
    exact hle
  · exact Erdos885.erdos_885.variants.k_eq_2
  · exact Erdos885.erdos_885.variants.k_eq_3
  · exact Erdos885.erdos_885.variants.k_eq_4
