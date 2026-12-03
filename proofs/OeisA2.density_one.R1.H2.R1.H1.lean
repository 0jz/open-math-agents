import OMAReductions.R_OeisA2_density_one_R1_H2_R1

namespace OMA.OA2

theorem pd (b : ℕ) : ({n : ℕ | OeisA2.a n = 1} : Set ℕ).partialDensity Set.univ b =
    (((Finset.range b).filter (fun n => OeisA2.a n = 1)).card : ℝ) / b := by
  unfold Set.partialDensity
  have h1 : ({n : ℕ | OeisA2.a n = 1} ∩ Set.univ ∩ Set.Iio b : Set ℕ) =
      ↑((Finset.range b).filter (fun n => OeisA2.a n = 1)) := by
    ext n; simp [and_comm]
  have h2 : (Set.univ ∩ Set.Iio b : Set ℕ) = ↑(Finset.range b) := by
    ext n; simp
  rw [h1, h2, Set.ncard_coe_finset, Set.ncard_coe_finset, Finset.card_range]

end OMA.OA2

theorem OMA.solution : OMA.R_OeisA2_density_one_R1_H2_R1.H1 := by
  intro h ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨B, hB⟩ := h (k + 1) (by omega)
  rw [Filter.eventually_atTop]
  refine ⟨max B 1, fun b hb => ?_⟩
  rw [OMA.OA2.pd]
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast le_of_max_le_right hb
  have hbB := hB b (le_of_max_le_left hb)
  set c := ((Finset.range b).filter (fun n => OeisA2.a n = 1)).card
  have hc : ((k : ℝ) + 1) * b ≤ 2 * (((k : ℝ) + 1) * c + b) := by exact_mod_cast hbB
  rw [le_div_iff₀ (by linarith)]
  have hk1 : 0 < (k : ℝ) + 1 := by positivity
  have : (1 / 2 - 1 / ((k : ℝ) + 1)) * b ≤ c := by
    rw [show (1 / 2 - 1 / ((k : ℝ) + 1)) * b = (((k : ℝ) + 1) * b - 2 * b) / (2 * ((k : ℝ) + 1)) by
      field_simp]
    rw [div_le_iff₀ (by positivity)]; linarith
  nlinarith
