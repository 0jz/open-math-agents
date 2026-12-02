import OMAStatements.S_mo_29691
import Mathlib

namespace OMA.P29691

open MeasureTheory

lemma hat_eq (A : Set ℝ) : OMA.S_mo_29691.hatA A =
    (Set.Icc (0 : ℝ) 1 ∩ A) ×ˢ (Set.Icc (0 : ℝ) 1 \ A) := by
  ext x
  simp only [OMA.S_mo_29691.hatA, Set.mem_setOf_eq, Set.mem_prod, Set.mem_inter_iff,
    Set.mem_diff]
  tauto

lemma vol_hat (A : Set ℝ) : volume (OMA.S_mo_29691.hatA A) =
    volume (Set.Icc (0 : ℝ) 1 ∩ A) * volume (Set.Icc (0 : ℝ) 1 \ A) := by
  rw [hat_eq, Measure.volume_eq_prod, Measure.prod_prod]

lemma key (a : ENNReal) (ha : a ≤ 1) : a * (1 - a) ≤ 1 / 4 := by
  have hat : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ha
  have h1 : (1 - a) ≠ ⊤ := ENNReal.sub_ne_top ENNReal.one_ne_top
  rw [← ENNReal.ofReal_toReal (ENNReal.mul_ne_top hat h1)]
  have : (1 / 4 : ENNReal) = ENNReal.ofReal (1 / 4) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  rw [this]
  apply ENNReal.ofReal_le_ofReal
  rw [ENNReal.toReal_mul, ENNReal.toReal_sub_of_le ha ENNReal.one_ne_top]
  simp only [ENNReal.toReal_one]
  nlinarith [sq_nonneg (a.toReal - 1 / 2)]

end OMA.P29691

open OMA.P29691 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_29691.main := by
  unfold OMA.S_mo_29691.lambda1
  apply le_antisymm
  · refine iSup_le fun A => iSup_le fun hA => iSup_le fun hsub => ?_
    rw [vol_hat]
    have hI : Set.Icc (0 : ℝ) 1 ∩ A = A := Set.inter_eq_right.mpr hsub
    have hvI : volume (Set.Icc (0 : ℝ) 1) = 1 := by simp [Real.volume_Icc]
    rw [hI, measure_diff hsub hA.nullMeasurableSet (measure_ne_top_of_subset hsub (by
      rw [hvI]; exact ENNReal.one_ne_top)), hvI]
    apply key
    calc volume A ≤ volume (Set.Icc (0 : ℝ) 1) := measure_mono hsub
      _ = 1 := hvI
  · have hsub : Set.Icc (0 : ℝ) (1 / 2) ⊆ Set.Icc (0 : ℝ) 1 :=
      Set.Icc_subset_Icc le_rfl (by norm_num)
    refine le_iSup_of_le (Set.Icc (0 : ℝ) (1 / 2)) (le_iSup_of_le measurableSet_Icc
      (le_iSup_of_le hsub ?_))
    rw [vol_hat, Set.inter_eq_right.mpr hsub]
    have hd : Set.Icc (0 : ℝ) 1 \ Set.Icc 0 (1 / 2) = Set.Ioc (1 / 2) 1 := by
      ext x; simp only [Set.mem_diff, Set.mem_Icc, Set.mem_Ioc]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨?_, h2⟩
        by_contra h; exact h3 ⟨h1, by linarith⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨by linarith, h2⟩, fun h => by linarith [h.2]⟩
    rw [hd, Real.volume_Icc, Real.volume_Ioc, ← ENNReal.ofReal_mul (by norm_num)]
    have e : ((1 : ℝ) / 2 - 0) * (1 - 1 / 2) = 1 / 4 := by norm_num
    rw [e, ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
