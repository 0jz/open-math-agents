import OMAStatements.S_mo_294898
import Mathlib

namespace W232A
open Configuration

theorem cnt (P L : Type) [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L]
    [∀ (p : P) (l : L), Decidable (p ∈ l)] (l : L) :
    (Finset.univ.filter (fun p : P => p ∈ l)).card = ProjectivePlane.order P L + 1 := by
  rw [← ProjectivePlane.pointCount_eq P l, pointCount, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

theorem cnt2 (P L : Type) [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L]
    [∀ (p : P) (l : L), Decidable (p ∈ l)] (l l' : L) (h : l ≠ l') :
    (Finset.univ.filter (fun p : P => p ∈ l ∧ p ∈ l')).card = 1 := by
  obtain ⟨p, hp, hu⟩ := HasPoints.existsUnique_point P L l l' h
  rw [Finset.card_eq_one]
  refine ⟨p, ?_⟩
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun hx => hu x hx, fun hx => hx ▸ hp⟩

end W232A

open Configuration in
theorem OMA.solution : type_of% @OMA.S_mo_294898.main := by
  intro P L _ _ _ _ _
  have hN : 1 < ProjectivePlane.order P L := ProjectivePlane.one_lt_order P L
  have hpos : (0 : ℝ) < (ProjectivePlane.order P L : ℝ) + 1 := by positivity
  have hc : (1 / Real.sqrt ((ProjectivePlane.order P L : ℝ) + 1)) * (1 / Real.sqrt ((ProjectivePlane.order P L : ℝ) + 1)) = 1 / ((ProjectivePlane.order P L : ℝ) + 1) := by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hpos.le]
  have hsq : ∀ l : L, ∑ p, OMA.S_mo_294898.vec P L l p ^ 2 = 1 := by
    intro l
    have : ∀ p, OMA.S_mo_294898.vec P L l p ^ 2 =
        if p ∈ l then 1 / ((ProjectivePlane.order P L : ℝ) + 1) else 0 := by
      intro p
      unfold OMA.S_mo_294898.vec
      split_ifs
      · rw [sq, hc]
      · simp
    rw [Finset.sum_congr rfl (fun p _ => this p), Finset.sum_ite, Finset.sum_const_zero,
      add_zero, Finset.sum_const, W232A.cnt, nsmul_eq_mul]
    push_cast
    field_simp
  have hip : ∀ l l' : L, l ≠ l' →
      ∑ p, OMA.S_mo_294898.vec P L l p * OMA.S_mo_294898.vec P L l' p = 1 / ((ProjectivePlane.order P L : ℝ) + 1) := by
    intro l l' h
    have : ∀ p, OMA.S_mo_294898.vec P L l p * OMA.S_mo_294898.vec P L l' p =
        if p ∈ l ∧ p ∈ l' then 1 / ((ProjectivePlane.order P L : ℝ) + 1) else 0 := by
      intro p
      unfold OMA.S_mo_294898.vec
      by_cases h1 : p ∈ l <;> by_cases h2 : p ∈ l' <;> simp only [h1, h2, if_true, if_false, and_self, and_true, and_false, mul_zero, zero_mul, hc]
    rw [Finset.sum_congr rfl (fun p _ => this p), Finset.sum_ite, Finset.sum_const_zero,
      add_zero, Finset.sum_const, W232A.cnt2 P L l l' h, one_smul]
  refine ⟨ProjectivePlane.card_points P L, ProjectivePlane.card_lines P L, ?_, hsq, hip⟩
  intro l l' heq
  by_contra h
  have h1 := hip l l' h
  rw [← heq] at h1
  simp only [← sq, hsq l] at h1
  have : (ProjectivePlane.order P L : ℝ) + 1 = 1 := by
    field_simp at h1
    linarith
  have : (ProjectivePlane.order P L : ℝ) = 0 := by linarith
  have : ProjectivePlane.order P L = 0 := by exact_mod_cast this
  omega
