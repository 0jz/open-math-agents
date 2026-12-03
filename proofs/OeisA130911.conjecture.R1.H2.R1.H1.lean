import OMAReductions.R_OeisA130911_conjecture_R1_H2_R1

namespace OMA.A130911H1

theorem sign_eq (k : ℕ) : OeisA130911.signWeight k =
    2 * (if (Nat.digits 2 k).sum % 2 = 1 then (1 : ℤ) else 0) - 1 := by
  unfold OeisA130911.signWeight; split_ifs <;> norm_num

end OMA.A130911H1

theorem OMA.solution : OMA.R_OeisA130911_conjecture_R1_H2_R1.H1 := by
  intro h n hn
  have h1 := h n hn
  set P : ℕ → Prop := fun i => (Nat.digits 2 (Nat.nth Nat.Prime i)).sum % 2 = 1 with hP
  have hsplit : Finset.range n = Finset.range 4 ∪ Finset.Ico 4 n := by
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
      Finset.Ico_union_Ico_eq_Ico (by norm_num : 0 ≤ 4) (by omega : 4 ≤ n)]
  have hdisj : Disjoint (Finset.range 4) (Finset.Ico 4 n) := by
    rw [Finset.range_eq_Ico]; exact Finset.Ico_disjoint_Ico_consecutive 0 4 n
  have ha : OeisA130911.a n =
      2 * (((Finset.range n).filter P).card : ℤ) - n := by
    unfold OeisA130911.a
    simp_rw [OMA.A130911H1.sign_eq]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
    simp [hP]
  have h4 : ((Finset.range 4).filter P).card = 2 := by
    rw [show Finset.range 4 = {0, 1, 2, 3} by decide]
    simp only [hP, Finset.filter_insert, Finset.filter_singleton, Nat.nth_prime_zero_eq_two,
      Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
    norm_num
  have hc : ((Finset.range n).filter P).card =
      2 + ((Finset.Ico 4 n).filter P).card := by
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter hdisj), h4]
  rw [ha, hc]
  push_cast
  have : (n : ℤ) ≤ 2 * (((Finset.Ico 4 n).filter P).card : ℤ) + 4 := by exact_mod_cast h1
  linarith
