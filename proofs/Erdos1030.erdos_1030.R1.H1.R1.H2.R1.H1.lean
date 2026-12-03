import OMAReductions.R_Erdos1030_erdos_1030_R1_H1_R1_H2_R1

open SimpleGraph

namespace OMA.E1030H1

lemma not_zero_mem {k : ℕ} (hk : 1 ≤ k) :
    ¬ ∀ C : SimpleGraph (Fin 0),
      (completeGraph (Fin k)).IsContained C ∨ (completeGraph (Fin k)).IsContained Cᶜ := by
  intro h
  rcases h ⊥ with h1 | h1 <;> exact ((Nonempty.some h1).toHom ⟨0, hk⟩).elim0

lemma pos_of_pos {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (hm : 0 < classicalRamsey m m) :
    0 < classicalRamsey k k := by
  rw [Nat.pos_iff_ne_zero] at hm ⊢
  intro h0
  apply hm
  unfold classicalRamsey graphRamsey at h0 ⊢
  rcases Nat.sInf_eq_zero.mp h0 with h | h
  · exact absurd h (not_zero_mem hk)
  · by_contra hne
    have hne' : {N : ℕ | ∀ C : SimpleGraph (Fin N),
        (completeGraph (Fin m)).IsContained C ∨ (completeGraph (Fin m)).IsContained Cᶜ}.Nonempty := by
      by_contra he
      exact hne (Nat.sInf_eq_zero.mpr (Or.inr (Set.not_nonempty_iff_eq_empty.mp he)))
    obtain ⟨N, hN⟩ := hne'
    have hkm' : (completeGraph (Fin k)).IsContained (completeGraph (Fin m)) :=
      ⟨(SimpleGraph.Embedding.completeGraph (Fin.castLEEmb hkm)).toCopy⟩
    have : N ∈ {N : ℕ | ∀ C : SimpleGraph (Fin N),
        (completeGraph (Fin k)).IsContained C ∨ (completeGraph (Fin k)).IsContained Cᶜ} := by
      intro C
      rcases hN C with h1 | h1
      · exact Or.inl (hkm'.trans h1)
      · exact Or.inr (hkm'.trans h1)
    rw [h] at this
    exact this

end OMA.E1030H1

theorem OMA.solution : OMA.R_Erdos1030_erdos_1030_R1_H1_R1_H2_R1.H1 := by
  intro h δ hδ
  obtain ⟨q, hq⟩ := exists_nat_one_div_lt hδ
  obtain ⟨K, hK⟩ := h (q + 1) (by omega)
  refine ⟨max K 1, fun k m hk hkm => ?_⟩
  have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hk
  have hcnn : (0 : ℝ) ≤ (classicalRamsey (k + 1) k : ℝ) / (classicalRamsey k k : ℝ) := by
    positivity
  rcases Nat.eq_zero_or_pos (classicalRamsey m m) with hm0 | hm0
  · rw [hm0, Nat.cast_zero, div_zero]; linarith
  have hk0 := OMA.E1030H1.pos_of_pos hk1 hkm hm0
  have hineq := hK k m (le_trans (le_max_left _ _) hk) hkm
  set a := classicalRamsey (m + 1) m
  set b := classicalRamsey m m
  set c := classicalRamsey (k + 1) k
  set e := classicalRamsey k k
  have hbR : (0 : ℝ) < b := by exact_mod_cast hm0
  have heR : (0 : ℝ) < e := by exact_mod_cast hk0
  have hqR : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have h1 : ((q : ℝ) + 1) * ((a : ℝ) * e) ≤ ((q : ℝ) + 1) * ((c : ℝ) * b) + (b : ℝ) * e := by
    exact_mod_cast hineq
  rw [div_le_iff₀ hbR]
  have h3 : (a : ℝ) ≤ (c : ℝ) / e * b + b / ((q : ℝ) + 1) := by
    rw [div_mul_eq_mul_div, div_add_div _ _ heR.ne' hqR.ne', le_div_iff₀ (by positivity)]
    nlinarith
  have h4 : (b : ℝ) / ((q : ℝ) + 1) ≤ δ * b := by
    rw [div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_right hq.le hbR.le
  rw [add_mul]
  linarith
