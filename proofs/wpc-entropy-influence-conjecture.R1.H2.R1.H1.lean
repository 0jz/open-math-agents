import OMAReductions.R_wpc_entropy_influence_conjecture_R1_H2_R1

open OMA.S_wpc_entropy_influence_conjecture

namespace OMA.EIH1

lemma term_zero {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n))
    (hS : S.card = 0 ∨ S.card = n) :
    fourier f S ^ 2 *
      Real.logb 2 ((∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = S.card),
        fourier f T ^ 2) / fourier f S ^ 2) = 0 := by
  have hfil : Finset.univ.filter (fun T : Finset (Fin n) => T.card = S.card) = {S} := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hT
      rcases hS with h0 | hn
      · rw [Finset.card_eq_zero.mp h0, Finset.card_eq_zero.mp (hT.trans h0)]
      · have h1 : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hn)
        have h2 : T = Finset.univ := Finset.eq_univ_of_card T (by simpa using hT.trans hn)
        rw [h1, h2]
    · rintro rfl; rfl
  rw [hfil, Finset.sum_singleton]
  rcases eq_or_ne (fourier f S ^ 2) 0 with h | h
  · rw [h, zero_mul]
  · rw [div_self h, Real.logb_one, mul_zero]

lemma infl_nonneg {n : ℕ} (f : (Fin n → Bool) → Bool) : 0 ≤ totalInfluence f := by
  unfold totalInfluence
  exact Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

end OMA.EIH1

theorem OMA.solution : OMA.R_wpc_entropy_influence_conjecture_R1_H2_R1.H1 := by
  rintro ⟨K, hK⟩
  refine ⟨K / Real.log 2, fun n f => ?_⟩
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set P : Finset (Fin n) → Prop := fun S => 1 ≤ S.card ∧ S.card < n with hP
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
  have hrest : ∑ S ∈ Finset.univ.filter (fun S => ¬ P S), fourier f S ^ 2 *
      Real.logb 2 ((∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = S.card),
        fourier f T ^ 2) / fourier f S ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun S hS => OMA.EIH1.term_zero f S ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hP, not_and_or, not_le,
      not_lt] at hS
    have hle : S.card ≤ n := by simpa using Finset.card_le_univ S
    omega
  rw [hrest, add_zero]
  have heq : ∑ S ∈ Finset.univ.filter P, fourier f S ^ 2 *
      Real.logb 2 ((∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = S.card),
        fourier f T ^ 2) / fourier f S ^ 2) =
      (∑ S ∈ Finset.univ.filter P, fourier f S ^ 2 *
        Real.log ((∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = S.card),
          fourier f T ^ 2) / fourier f S ^ 2)) / Real.log 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Real.logb, mul_div_assoc]
  rw [heq, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hlog]
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have hempty : Finset.univ.filter P = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro S _ hPS
      simp only [hP] at hPS
      omega
    rw [hempty, Finset.sum_empty]
    exact mul_nonneg (Nat.cast_nonneg _) (OMA.EIH1.infl_nonneg f)
  · exact hK n hn f
