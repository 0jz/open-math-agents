import OMAReductions.R_oeis_a331729_R1

-- Step oeis-a331729.R1.H1: hypothesis H1 of reduction oeis-a331729.R1
-- The Ulam numbers up to u 24 are computed: each next term is certified as the least m with a
-- unique representation (kernel-checked), then the finite inequalities are decided.

namespace OMAHelp_a331729
open OMA.S_oeis_a331729

def cnt (l : List ℕ) (m : ℕ) : ℕ :=
  ((l.toFinset ×ˢ l.toFinset).filter fun p => p.1 < p.2 ∧ p.1 + p.2 = m).card

def good (l : List ℕ) (m : ℕ) : Bool :=
  decide (l.headD 0 < m) && cnt l m == 1

lemma next_eq (l : List ℕ) (m : ℕ) (h : (good l m && (List.range m).all fun k => !good l k) = true) :
    next l = m := by
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at h
  obtain ⟨h1, h2⟩ := h
  simp only [good, cnt, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1 h2
  unfold next
  apply le_antisymm (Nat.sInf_le h1)
  apply le_csInf ⟨m, h1⟩
  intro k hk
  by_contra hlt
  push Not at hlt
  have := h2 k hlt
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at this
  rcases this with h | h
  · exact h hk.1
  · simp only [beq_eq_false_iff_ne] at h
    exact h hk.2

lemma t0 : terms 0 = [2, 1] := rfl

lemma t1 : terms 1 = [3, 2, 1] := by
  rw [terms, t0, next_eq _ 3 (by decide +kernel)]

lemma t2 : terms 2 = [4, 3, 2, 1] := by
  rw [terms, t1, next_eq _ 4 (by decide +kernel)]

lemma t3 : terms 3 = [6, 4, 3, 2, 1] := by
  rw [terms, t2, next_eq _ 6 (by decide +kernel)]

lemma t4 : terms 4 = [8, 6, 4, 3, 2, 1] := by
  rw [terms, t3, next_eq _ 8 (by decide +kernel)]

lemma t5 : terms 5 = [11, 8, 6, 4, 3, 2, 1] := by
  rw [terms, t4, next_eq _ 11 (by decide +kernel)]

lemma t6 : terms 6 = [13, 11, 8, 6, 4, 3, 2, 1] := by
  rw [terms, t5, next_eq _ 13 (by decide +kernel)]

lemma t7 : terms 7 = [16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  rw [terms, t6, next_eq _ 16 (by decide +kernel)]

lemma t8 : terms 8 = [18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  rw [terms, t7, next_eq _ 18 (by decide +kernel)]

lemma t9 : terms 9 = [26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  rw [terms, t8, next_eq _ 26 (by decide +kernel)]

lemma t10 : terms 10 = [28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  rw [terms, t9, next_eq _ 28 (by decide +kernel)]

lemma t11 : terms 11 = [36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  rw [terms, t10, next_eq _ 36 (by decide +kernel)]

lemma t12 : terms 12 = [38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  rw [terms, t11, next_eq _ 38 (by decide +kernel)]

lemma t13 : terms 13 = [47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  rw [terms, t12, next_eq _ 47 (by decide +kernel)]

lemma t14 : terms 14 = [48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  rw [terms, t13, next_eq _ 48 (by decide +kernel)]

lemma t15 : terms 15 = [53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  rw [terms, t14, next_eq _ 53 (by decide +kernel)]

lemma t16 : terms 16 = [57, 53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  rw [terms, t15, next_eq _ 57 (by decide +kernel)]

lemma t17 : terms 17 = [62, 57, 53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  rw [terms, t16, next_eq _ 62 (by decide +kernel)]

lemma t18 : terms 18 = [69, 62, 57, 53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  rw [terms, t17, next_eq _ 69 (by decide +kernel)]

lemma t19 : terms 19 = [72, 69, 62, 57, 53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  rw [terms, t18, next_eq _ 72 (by decide +kernel)]

lemma t20 : terms 20 = [77, 72, 69, 62, 57, 53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  rw [terms, t19, next_eq _ 77 (by decide +kernel)]

lemma t21 : terms 21 = [82, 77, 72, 69, 62, 57, 53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  rw [terms, t20, next_eq _ 82 (by decide +kernel)]

lemma t22 : terms 22 = [87, 82, 77, 72, 69, 62, 57, 53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  rw [terms, t21, next_eq _ 87 (by decide +kernel)]

end OMAHelp_a331729

open OMA.S_oeis_a331729 OMAHelp_a331729 in
theorem OMA.solution : OMA.R_oeis_a331729_R1.H1 := by
  show ∀ n : ℕ, 5 ≤ n → n ≤ 20 → u (n + 2) < 2 * u n
  intro n h1 h2
  interval_cases n <;> simp only [Nat.reduceAdd, Nat.reduceSub, u, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22] <;> decide
