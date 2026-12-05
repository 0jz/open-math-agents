import OMAStatements.S_mo_268807

open Finset OMA.S_mo_268807

namespace OMA.SingletonCounterexample

lemma score_bound (k : ℕ) (B : Finset ℕ) :
    (singletons ((range (k + 1)).powersetCard k) B).card ≤ 2 := by
  classical
  let U := range (k + 1)
  let A := U.powersetCard k
  let T := singletons A B
  change T.card ≤ 2
  have hT (x : ℕ) (hx : x ∈ T) : x ∈ B ∧ ∃ S ∈ A, S ∩ B = {x} :=
    mem_filter.mp hx
  have hTU : T ⊆ U := by
    intro x hx
    obtain ⟨_, S, hS, hxS⟩ := hT x hx
    have hx' : x ∈ S ∩ B := by simp [hxS]
    exact (mem_powersetCard.mp hS).1 (mem_inter.mp hx').1
  by_cases ht : T.Nonempty
  · obtain ⟨x, hx⟩ := ht
    obtain ⟨_, S, hS, hSB⟩ := hT x hx
    obtain ⟨hSU, hc⟩ := mem_powersetCard.mp hS
    have hsub : T ⊆ {x} ∪ (U \ S) := by
      intro y hy
      apply mem_union.mpr
      by_cases hyS : y ∈ S
      · left
        have h : y ∈ S ∩ B := mem_inter.mpr ⟨hyS, (hT y hy).1⟩
        rwa [hSB] at h
      · exact Or.inr (mem_sdiff.mpr ⟨hTU hy, hyS⟩)
    calc
      T.card ≤ ({x} ∪ (U \ S)).card := card_le_card hsub
      _ ≤ ({x} : Finset ℕ).card + (U \ S).card := card_union_le _ _
      _ = 2 := by simp [card_sdiff_of_subset hSU, U, hc]
  · simp [not_nonempty_iff_eq_empty.mp ht]

end OMA.SingletonCounterexample

open OMA.SingletonCounterexample

theorem OMA.solution : type_of% @OMA.S_mo_268807.main := by
  classical
  rintro ⟨c, hc, N, h⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (max (N : ℝ) (2 / c))
  have hkN : N ≤ k := by
    exact_mod_cast ((le_max_left (N : ℝ) (2 / c)).trans hk.le)
  have hck : 2 < c * (k : ℝ) := by
    rw [mul_comm c]
    exact (div_lt_iff₀ hc).mp ((le_max_right (N : ℝ) (2 / c)).trans_lt hk)
  let A := (range (k + 1)).powersetCard k
  have hA : A.card = k + 1 := by
    simp [A, Nat.choose_succ_self_right]
  obtain ⟨B, hB⟩ := h (k + 1) k (by omega) hkN (by omega) A hA
    (fun S hS => (mem_powersetCard.mp hS).2)
  have hp : 1 ≤ ((↑(k + 1) : ℝ) ^ ((1 : ℝ) / (k : ℝ))) := by
    apply Real.one_le_rpow
    · exact_mod_cast (show 1 ≤ k + 1 by omega)
    · positivity
  have ht : ((singletons A B).card : ℝ) ≤ 2 := by
    exact_mod_cast score_bound k B
  have hl : c * (k : ℝ) ≤ c * (k : ℝ) * (↑(k + 1) : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ c * (k : ℝ))
  exact (not_lt_of_ge (hl.trans (hB.trans ht))) hck
