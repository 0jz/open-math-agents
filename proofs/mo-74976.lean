import OMAStatements.S_mo_74976
import Mathlib

namespace OMA.P_mo_74976

open MeasureTheory OMA.S_mo_74976

private lemma step_sum_eq {t s : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) :
    (∑ n ∈ Finset.Icc 1 ⌊s⌋₊, (1 : ℝ) / n) =
      ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, if (n : ℝ) ≤ s then (1 : ℝ) / n else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext n
  simp only [Finset.mem_Icc, Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    have hns : (n : ℝ) ≤ s := (Nat.le_floor_iff hs0).mp h2
    have hnt : n ≤ ⌊t⌋₊ := (Nat.le_floor_iff (le_trans hs0 hst)).mpr (le_trans hns hst)
    exact ⟨⟨h1, hnt⟩, hns⟩
  · rintro ⟨⟨h1, _⟩, hns⟩
    exact ⟨h1, (Nat.le_floor_iff hs0).mpr hns⟩

private lemma integral_step {t : ℝ} {n : ℕ} (hnt : (n : ℝ) ≤ t) :
    (∫ s in (0 : ℝ)..t, if (n : ℝ) ≤ s then (1 : ℝ) / n else 0) = (t - n) / n := by
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hpart1 : IntervalIntegrable (fun s : ℝ => if (n : ℝ) ≤ s then (1 : ℝ) / n else 0)
      volume (0 : ℝ) (n : ℝ) := by
    have hcongr : Set.EqOn (fun s : ℝ => if (n : ℝ) ≤ s then (1 : ℝ) / n else 0)
        (fun _ => (0 : ℝ)) (Set.Ioo (0 : ℝ) (n : ℝ)) := fun s hs => by
      simp [not_le.mpr hs.2]
    exact (intervalIntegrable_const (c := (0 : ℝ))).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr (by
        have hae : ∀ᵐ s ∂volume, s ≠ (n : ℝ) := by
          simp [ae_iff]
        filter_upwards [hae] with s hs hmem
        rw [Set.uIoc_of_le hn0] at hmem
        have hlt : s < (n : ℝ) := lt_of_le_of_ne hmem.2 hs
        simp [not_le.mpr hlt]))
  have hpart2 : IntervalIntegrable (fun s : ℝ => if (n : ℝ) ≤ s then (1 : ℝ) / n else 0)
      volume (n : ℝ) t := by
    refine (intervalIntegrable_const (c := (1 : ℝ) / n)).congr_ae ?_
    refine (ae_restrict_iff' measurableSet_uIoc).mpr (Filter.Eventually.of_forall fun s hmem => ?_)
    rw [Set.uIoc_of_le hnt] at hmem
    simp [le_of_lt hmem.1]
  rw [← intervalIntegral.integral_add_adjacent_intervals hpart1 hpart2]
  have hI1 : (∫ s in (0 : ℝ)..(n : ℝ), if (n : ℝ) ≤ s then (1 : ℝ) / n else 0) = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ))]
    · simp
    · have hae : ∀ᵐ s ∂volume, s ≠ (n : ℝ) := by simp [ae_iff]
      filter_upwards [hae] with s hs hmem
      rw [Set.uIoc_of_le hn0] at hmem
      have hlt : s < (n : ℝ) := lt_of_le_of_ne hmem.2 hs
      simp [not_le.mpr hlt]
  have hI2 : (∫ s in (n : ℝ)..t, if (n : ℝ) ≤ s then (1 : ℝ) / n else 0) = (t - n) / n := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (1 : ℝ) / n)]
    · rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    · refine Filter.Eventually.of_forall fun s hmem => ?_
      rw [Set.uIoc_of_le hnt] at hmem
      simp [le_of_lt hmem.1]
  rw [hI1, hI2, zero_add]

private lemma intervalIntegrable_step {t : ℝ} {n : ℕ} (hnt : (n : ℝ) ≤ t) :
    IntervalIntegrable (fun s : ℝ => if (n : ℝ) ≤ s then (1 : ℝ) / n else 0) volume (0 : ℝ) t := by
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h1 : IntervalIntegrable (fun s : ℝ => if (n : ℝ) ≤ s then (1 : ℝ) / n else 0)
      volume (0 : ℝ) (n : ℝ) := by
    refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
    refine (ae_restrict_iff' measurableSet_uIoc).mpr ?_
    have hae : ∀ᵐ s ∂volume, s ≠ (n : ℝ) := by simp [ae_iff]
    filter_upwards [hae] with s hs hmem
    rw [Set.uIoc_of_le hn0] at hmem
    have hlt : s < (n : ℝ) := lt_of_le_of_ne hmem.2 hs
    simp [not_le.mpr hlt]
  have h2 : IntervalIntegrable (fun s : ℝ => if (n : ℝ) ≤ s then (1 : ℝ) / n else 0)
      volume (n : ℝ) t := by
    refine (intervalIntegrable_const (c := (1 : ℝ) / n)).congr_ae ?_
    refine (ae_restrict_iff' measurableSet_uIoc).mpr (Filter.Eventually.of_forall fun s hmem => ?_)
    rw [Set.uIoc_of_le hnt] at hmem
    simp [le_of_lt hmem.1]
  exact h1.trans h2

end OMA.P_mo_74976

theorem OMA.solution : type_of% @OMA.S_mo_74976.main := by
  intro t ht
  unfold OMA.S_mo_74976.F OMA.S_mo_74976.f
  have hint_sum : IntervalIntegrable
      (fun s : ℝ => ∑ n ∈ Finset.Icc 1 ⌊s⌋₊, (1 : ℝ) / n) MeasureTheory.volume (0 : ℝ) t := by
    have hint_rhs : IntervalIntegrable
        (fun s : ℝ => ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, if (n : ℝ) ≤ s then (1 : ℝ) / n else 0)
        MeasureTheory.volume (0 : ℝ) t := by
      have hfun : (fun s : ℝ => ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, if (n : ℝ) ≤ s then (1 : ℝ) / n else 0) =
          ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, fun s : ℝ => if (n : ℝ) ≤ s then (1 : ℝ) / n else 0 := by
        ext s
        simp [Finset.sum_apply]
      rw [hfun]
      refine IntervalIntegrable.sum (Finset.Icc 1 ⌊t⌋₊) fun n hn => ?_
      exact OMA.P_mo_74976.intervalIntegrable_step
        ((Nat.le_floor_iff ht).mp (Finset.mem_Icc.mp hn).2)
    refine hint_rhs.congr_ae ?_
    refine (MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr
      (Filter.Eventually.of_forall fun s hs => ?_)
    rw [Set.uIoc_of_le ht] at hs
    exact (OMA.P_mo_74976.step_sum_eq (le_of_lt hs.1) hs.2).symm
  have hint_log : IntervalIntegrable Real.log MeasureTheory.volume (0 : ℝ) t :=
    intervalIntegral.intervalIntegrable_log'
  rw [intervalIntegral.integral_sub hint_sum hint_log]
  have hlog : (∫ s in (0 : ℝ)..t, Real.log s) = t * Real.log t - t := by
    simp [integral_log]
  have hsum : (∫ s in (0 : ℝ)..t, ∑ n ∈ Finset.Icc 1 ⌊s⌋₊, (1 : ℝ) / n) =
      ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, (t - n) / n := by
    have hcongr : (∫ s in (0 : ℝ)..t, ∑ n ∈ Finset.Icc 1 ⌊s⌋₊, (1 : ℝ) / n) =
        ∫ s in (0 : ℝ)..t, ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, if (n : ℝ) ≤ s then (1 : ℝ) / n else 0 := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le ht] at hs
      exact OMA.P_mo_74976.step_sum_eq hs.1 hs.2
    rw [hcongr, intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun n hn => ?_
      exact OMA.P_mo_74976.integral_step
        ((Nat.le_floor_iff ht).mp (Finset.mem_Icc.mp hn).2)
    · intro n hn
      exact OMA.P_mo_74976.intervalIntegrable_step
        ((Nat.le_floor_iff ht).mp (Finset.mem_Icc.mp hn).2)
  rw [hsum, hlog]
  ring
