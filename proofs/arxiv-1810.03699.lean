import OMAStatements.S_arxiv_1810_03699
import Mathlib

namespace W293B

open MvPolynomial Finset

noncomputable def g (W B : Finset ℕ) : MvPolynomial (Fin 2) ℤ :=
  if (∀ i ∈ B, i ∈ W ∧ i + 1 ∈ W) then X 0 ^ W.card * X 1 ^ B.card else 0

noncomputable def Pp (k : ℕ) : MvPolynomial (Fin 2) ℤ :=
  ∑ W ∈ (range k).powerset, ∑ B ∈ (range (k - 1)).powerset, g W B

noncomputable def Qq (k : ℕ) : MvPolynomial (Fin 2) ℤ :=
  ∑ W ∈ (range k).powerset, ∑ B ∈ (range (k - 1)).powerset, if k - 1 ∈ W then g W B else 0

lemma pf_eq (k : ℕ) : OMA.S_arxiv_1810_03699.partitionFunction k = Pp k := by
  unfold OMA.S_arxiv_1810_03699.partitionFunction OMA.S_arxiv_1810_03699.partitions Pp
  rw [Finset.sum_filter, Finset.sum_product]
  rfl

lemma L1 (m : ℕ) (W B : Finset ℕ) (hW : W ⊆ range (m + 1)) :
    g W (insert m B) = 0 := by
  unfold g
  rw [if_neg]
  intro h
  have := (h m (mem_insert_self _ _)).2
  have := hW this
  simp at this

lemma L2 (m : ℕ) (W B : Finset ℕ) (hW : W ⊆ range (m + 1)) (hB : B ⊆ range m) :
    g (insert (m + 1) W) B = X 0 * g W B := by
  have hn : m + 1 ∉ W := fun h => by simpa using hW h
  unfold g
  rw [card_insert_of_notMem hn]
  have hiff : (∀ i ∈ B, i ∈ insert (m + 1) W ∧ i + 1 ∈ insert (m + 1) W) ↔
      (∀ i ∈ B, i ∈ W ∧ i + 1 ∈ W) := by
    constructor
    · intro h i hi
      have hi' := hB hi
      simp at hi'
      obtain ⟨h1, h2⟩ := h i hi
      rw [mem_insert] at h1 h2
      exact ⟨h1.resolve_left (by omega), h2.resolve_left (by omega)⟩
    · intro h i hi
      exact ⟨mem_insert_of_mem (h i hi).1, mem_insert_of_mem (h i hi).2⟩
  by_cases hc : ∀ i ∈ B, i ∈ W ∧ i + 1 ∈ W
  · rw [if_pos (hiff.mpr hc), if_pos hc]; ring
  · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]; ring

lemma L3 (m : ℕ) (W B : Finset ℕ) (hW : W ⊆ range (m + 1)) (hB : B ⊆ range m) :
    g (insert (m + 1) W) (insert m B) = if m ∈ W then X 0 * X 1 * g W B else 0 := by
  have hn : m + 1 ∉ W := fun h => by simpa using hW h
  have hm : m ∉ B := fun h => by simpa using hB h
  unfold g
  rw [card_insert_of_notMem hn, card_insert_of_notMem hm]
  have hiff : (∀ i ∈ insert m B, i ∈ insert (m + 1) W ∧ i + 1 ∈ insert (m + 1) W) ↔
      (m ∈ W ∧ ∀ i ∈ B, i ∈ W ∧ i + 1 ∈ W) := by
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · have := (h m (mem_insert_self _ _)).1
        rw [mem_insert] at this
        exact this.resolve_left (by omega)
      · intro i hi
        have hi' := hB hi
        simp at hi'
        obtain ⟨h1, h2⟩ := h i (mem_insert_of_mem hi)
        rw [mem_insert] at h1 h2
        exact ⟨h1.resolve_left (by omega), h2.resolve_left (by omega)⟩
    · rintro ⟨hmW, h⟩ i hi
      rw [mem_insert] at hi
      rcases hi with rfl | hi
      · exact ⟨mem_insert_of_mem hmW, mem_insert_self _ _⟩
      · exact ⟨mem_insert_of_mem (h i hi).1, mem_insert_of_mem (h i hi).2⟩
  by_cases hmW : m ∈ W
  · by_cases hc : ∀ i ∈ B, i ∈ W ∧ i + 1 ∈ W
    · rw [if_pos (hiff.mpr ⟨hmW, hc⟩), if_pos hmW, if_pos hc]; ring
    · rw [if_neg (fun h => hc (hiff.mp h).2), if_pos hmW, if_neg hc]; ring
  · rw [if_neg (fun h => hmW (hiff.mp h).1), if_neg hmW]

lemma expand (m : ℕ) (f : Finset ℕ → Finset ℕ → MvPolynomial (Fin 2) ℤ) :
    ∑ W ∈ (range (m + 2)).powerset, ∑ B ∈ (range (m + 2 - 1)).powerset, f W B =
      ∑ W ∈ (range (m + 1)).powerset, ∑ B ∈ (range m).powerset,
        (f W B + f W (insert m B) + f (insert (m + 1) W) B
          + f (insert (m + 1) W) (insert m B)) := by
  rw [show m + 2 - 1 = m + 1 by omega, range_add_one (n := m + 1),
    sum_powerset_insert (by simp : m + 1 ∉ range (m + 1))]
  simp only [range_add_one (n := m)]
  simp only [sum_powerset_insert (by simp : m ∉ range m)]
  simp only [sum_add_distrib]
  abel

lemma recP (m : ℕ) : Pp (m + 2) = (1 + X 0) * Pp (m + 1) + X 0 * X 1 * Qq (m + 1) := by
  unfold Pp
  rw [expand]
  unfold Qq
  rw [show m + 1 - 1 = m by omega]
  rw [show (1 + X 0) * (∑ W ∈ (range (m + 1)).powerset, ∑ B ∈ (range m).powerset, g W B) +
      X 0 * X 1 * (∑ W ∈ (range (m + 1)).powerset, ∑ B ∈ (range m).powerset,
        if m ∈ W then g W B else 0) =
      ∑ W ∈ (range (m + 1)).powerset, ∑ B ∈ (range m).powerset,
        ((1 + X 0) * g W B + X 0 * X 1 * (if m ∈ W then g W B else 0)) by
    simp only [mul_sum, sum_add_distrib]]
  refine sum_congr rfl (fun W hW => ?_)
  rw [mem_powerset] at hW
  refine sum_congr rfl (fun B hB => ?_)
  rw [mem_powerset] at hB
  rw [L1 m W B hW, L2 m W B hW hB, L3 m W B hW hB]
  split_ifs <;> ring

lemma recQ (m : ℕ) : Qq (m + 2) = X 0 * Pp (m + 1) + X 0 * X 1 * Qq (m + 1) := by
  unfold Qq
  rw [expand]
  unfold Pp
  rw [show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega]
  rw [show X 0 * (∑ W ∈ (range (m + 1)).powerset, ∑ B ∈ (range m).powerset, g W B) +
      X 0 * X 1 * (∑ W ∈ (range (m + 1)).powerset, ∑ B ∈ (range m).powerset,
        if m ∈ W then g W B else 0) =
      ∑ W ∈ (range (m + 1)).powerset, ∑ B ∈ (range m).powerset,
        (X 0 * g W B + X 0 * X 1 * (if m ∈ W then g W B else 0)) by
    simp only [mul_sum, sum_add_distrib]]
  refine sum_congr rfl (fun W hW => ?_)
  rw [mem_powerset] at hW
  have hn : m + 1 ∉ W := fun h => by simpa using hW h
  refine sum_congr rfl (fun B hB => ?_)
  rw [mem_powerset] at hB
  rw [if_neg hn, if_neg hn, if_pos (mem_insert_self _ _), if_pos (mem_insert_self _ _),
    L2 m W B hW hB, L3 m W B hW hB]
  split_ifs <;> ring

lemma P0 : Pp 0 = 1 := by simp [Pp, g]
lemma Q0 : Qq 0 = 0 := by simp [Qq]
lemma P1 : Pp 1 = 1 + X 0 := by
  simp [Pp, g, range_one]
  rw [show ({0} : Finset ℕ) = insert 0 ∅ from rfl, sum_powerset_insert (by simp)]
  simp
lemma Q1 : Qq 1 = X 0 := by
  simp [Qq, g, range_one]
  rw [show ({0} : Finset ℕ) = insert 0 ∅ from rfl, sum_powerset_insert (by simp)]
  simp

lemma recP' (k : ℕ) : Pp (k + 1) = (1 + X 0) * Pp k + X 0 * X 1 * Qq k := by
  rcases k with _ | m
  · rw [P1, P0, Q0]; ring
  · exact recP m
lemma recQ' (k : ℕ) : Qq (k + 1) = X 0 * Pp k + X 0 * X 1 * Qq k := by
  rcases k with _ | m
  · rw [Q1, P0, Q0]; ring
  · exact recQ m

lemma casor (k : ℕ) : Pp (k + 1) * Qq k - Qq (k + 1) * Pp k = -(X 0 * (X 0 * X 1) ^ k) := by
  induction k with
  | zero => rw [P1, P0, Q0, Q1]; ring
  | succ k ih =>
    have e1 := recP' k
    have e2 := recQ' k
    rw [recP' (k + 1), recQ' (k + 1), pow_succ, e1, e2]
    rw [e1, e2] at ih
    linear_combination (X 0 * X 1) * ih

lemma quad (k : ℕ) : Pp (k + 2) * Pp k = X 0 ^ (k + 2) * X 1 ^ (k + 1) + Pp (k + 1) ^ 2 := by
  have h1 := recP' (k + 1)
  have h2 := recP' k
  have h3 := casor k
  rw [h1]
  linear_combination (-Pp (k + 1)) * h2 - X 0 * X 1 * h3

lemma cc (k : ℕ) : constantCoeff (Pp k) = 1 ∧ constantCoeff (Qq k) = 0 := by
  induction k with
  | zero => rw [P0, Q0]; simp
  | succ k ih =>
    rw [recP', recQ']
    simp [ih.1, ih.2]

lemma Pne (k : ℕ) : Pp k ≠ 0 := by
  intro h
  have := (cc k).1
  rw [h] at this
  simp at this

end W293B

open W293B in
theorem OMA.solution : type_of% @OMA.S_arxiv_1810_03699.main := by
  refine ⟨?_, ?_⟩
  · intro k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    simp only [pf_eq, show m + 2 - 2 = m by omega, show m + 2 - 1 = m + 1 by omega]
    exact quad m
  · intro F h0 h1 hrec k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rw [pf_eq]
      rcases k with _ | _ | m
      · rw [h0, P0]
      · rw [h1, P1, add_comm]
      · have hr := hrec (m + 2) (by omega)
        simp only [show m + 2 - 2 = m by omega, show m + 2 - 1 = m + 1 by omega] at hr
        rw [ih m (by omega), ih (m + 1) (by omega), pf_eq, pf_eq, ← quad m] at hr
        exact mul_right_cancel₀ (Pne m) hr
