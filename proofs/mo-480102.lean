import OMAStatements.S_mo_480102
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_480102.main := by
  intro k N M c X label upper w hc hup x approx
  have h1 : ∀ b : Fin k → Fin M,
      (∏ i, ∑ a : Fin N, if label a = b i then w i a else 0)
        = ∑ a : Fin k → Fin N, if (fun i => label (a i)) = b then ∏ i, w i (a i) else 0 := by
    intro b
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Fintype.prod_ite_zero]
    simp [funext_iff]
  have h2 : approx = ∑ a : Fin k → Fin N,
      if (∏ i, upper (label (a i))) ≤ X then ∏ i, w i (a i) else 0 := by
    show (∑ b : Fin k → Fin M, if (∏ i, upper (b i)) ≤ X then
        ∏ i, ∑ a : Fin N, if label a = b i then w i a else 0 else 0) = _
    calc (∑ b : Fin k → Fin M, if (∏ i, upper (b i)) ≤ X then
            ∏ i, ∑ a : Fin N, if label a = b i then w i a else 0 else 0)
        = ∑ b : Fin k → Fin M, ∑ a : Fin k → Fin N,
            if (fun i => label (a i)) = b then
              (if (∏ i, upper (label (a i))) ≤ X then ∏ i, w i (a i) else 0) else 0 := by
          refine Finset.sum_congr rfl (fun b _ => ?_)
          rw [h1 b]
          by_cases hb : (∏ i, upper (b i)) ≤ X
          · rw [if_pos hb]
            refine Finset.sum_congr rfl (fun a _ => ?_)
            by_cases hab : (fun i => label (a i)) = b
            · subst hab
              rw [if_pos rfl, if_pos rfl, if_pos hb]
            · rw [if_neg hab, if_neg hab]
          · rw [if_neg hb]
            symm
            refine Finset.sum_eq_zero (fun a _ => ?_)
            by_cases hab : (fun i => label (a i)) = b
            · subst hab
              rw [if_pos rfl, if_neg hb]
            · rw [if_neg hab]
      _ = ∑ a : Fin k → Fin N, ∑ b : Fin k → Fin M,
            if (fun i => label (a i)) = b then
              (if (∏ i, upper (label (a i))) ≤ X then ∏ i, w i (a i) else 0) else 0 :=
          Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          simp
  have hxU : ∀ a : Fin k → Fin N, x a ≤ ∏ i, upper (label (a i)) := fun a =>
    Finset.prod_le_prod (fun i _ => by positivity) (fun i _ => (hup (a i)).1)
  have hUc : ∀ a : Fin k → Fin N, ∏ i, upper (label (a i)) ≤ c ^ k * x a := by
    intro a
    calc ∏ i, upper (label (a i)) ≤ ∏ i, (c * ((a i).val + 1 : ℝ)) :=
          Finset.prod_le_prod (fun i _ => le_trans (by positivity) (hup (a i)).1)
            (fun i _ => (hup (a i)).2)
      _ = c ^ k * ∏ i, ((a i).val + 1 : ℝ) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = c ^ k * x a := rfl
  have hterm : ∀ a : Fin k → Fin N,
      |(if x a ≤ X then ∏ i, w i (a i) else 0)
          - (if (∏ i, upper (label (a i))) ≤ X then ∏ i, w i (a i) else 0)|
        ≤ if X < c ^ k * x a ∧ x a ≤ X then |∏ i, w i (a i)| else 0 := by
    intro a
    have hnn : (0 : ℝ) ≤ if X < c ^ k * x a ∧ x a ≤ X then |∏ i, w i (a i)| else 0 := by
      split_ifs
      · exact abs_nonneg _
      · exact le_rfl
    by_cases h1 : x a ≤ X
    · by_cases h2 : (∏ i, upper (label (a i))) ≤ X
      · rw [if_pos h1, if_pos h2, sub_self, abs_zero]
        exact hnn
      · rw [if_pos h1, if_neg h2, sub_zero,
          if_pos ⟨lt_of_lt_of_le (not_le.mp h2) (hUc a), h1⟩]
    · have h2 : ¬ (∏ i, upper (label (a i))) ≤ X := fun h => h1 (le_trans (hxU a) h)
      rw [if_neg h1, if_neg h2, sub_zero, abs_zero]
      exact hnn
  rw [h2, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun a _ => hterm a))
