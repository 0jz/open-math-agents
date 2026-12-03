import OMAStatements.S_arxiv_2212_12451
import Mathlib

namespace OMA.W294

theorem anti1 {R : Type} [Ring R] (a b : R) (h : a * b = -(b * a)) :
    ∀ n : ℕ, a * b ^ n = ((-1 : ℤ) ^ n) • (b ^ n * a) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, h, pow_succ,
      mul_comm ((-1 : ℤ) ^ n) (-1), mul_smul, neg_one_smul, mul_neg, smul_neg, mul_assoc]

theorem anti2 {R : Type} [Ring R] (a b : R) (h : a * b = -(b * a)) (k : ℕ) :
    ∀ n : ℕ, a ^ n * b ^ k = ((-1 : ℤ) ^ (n * k)) • (b ^ k * a ^ n) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_assoc, anti1 a b h k, mul_smul_comm, ← mul_assoc, ih, smul_mul_assoc,
      smul_smul, mul_assoc, ← pow_succ, ← pow_add]
    congr 2
    ring

end OMA.W294

theorem OMA.solution : type_of% @OMA.S_arxiv_2212_12451.main := by
  intro R _ n M hM k hk
  have hkk : Odd (k * k) := hk.mul hk
  have key : ∀ i j, i ≠ j → M i ^ k * M j ^ k = -(M j ^ k * M i ^ k) := by
    intro i j hij
    rw [OMA.W294.anti2 (M i) (M j) (hM i j hij) k k, hkk.neg_one_pow, neg_one_smul]
  have hsq : ∀ i, (M i ^ 2) ^ k = M i ^ k * M i ^ k := by
    intro i
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  simp only [hsq]
  rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
  rw [← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag _)]
  have h0 : ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, M p.1 ^ k * M p.2 ^ k = 0 := by
    refine Finset.sum_involution (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
      rw [key p.1 p.2 hne]
      simp
    · intro p hp _ heq
      have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
      apply hne
      exact (Prod.ext_iff.mp heq).2
    · intro p hp
      simp only [Finset.mem_offDiag] at hp ⊢
      exact ⟨hp.2.1, hp.1, Ne.symm hp.2.2⟩
    · intro p _
      rfl
  rw [h0, add_zero, Finset.sum_diag]
