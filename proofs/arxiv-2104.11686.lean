import OMAStatements.S_arxiv_2104_11686
import Mathlib

open MeasureTheory Set OMA.S_arxiv_2104_11686 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2104_11686.main := by
  intro σ hσ hfin p z hp hz
  have hF : ∃ F : Finset ℕ, ∀ j, j ∈ F ↔ σ j < z := ⟨(hfin z).toFinset, fun j => by simp⟩
  obtain ⟨F, hFmem⟩ := hF
  have hfint : IntegrableOn (fun t : ℝ => (z - t) ^ (p - 1)) (Ioc 0 z) := by
    have h1 : IntervalIntegrable (fun x : ℝ => x ^ (p - 1)) volume z 0 :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have h2 := h1.comp_sub_left z
    simp only [sub_self, sub_zero] at h2
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hz.le).mp h2
  have hsingle : ∀ j ∈ F, ∫ t in Ioc 0 z,
      (Ioi (σ j)).indicator (fun t : ℝ => (z - t) ^ (p - 1)) t = (z - σ j) ^ p / p := by
    intro j hj
    have hjz : σ j < z := (hFmem j).mp hj
    rw [setIntegral_indicator measurableSet_Ioi, Ioc_inter_Ioi, sup_eq_right.mpr (hσ j),
      ← intervalIntegral.integral_of_le hjz.le]
    have h3 : ∫ t in σ j..z, (z - t) ^ (p - 1) = ∫ x in z - z..z - σ j, x ^ (p - 1) :=
      intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ (p - 1)) z
    rw [h3, sub_self, integral_rpow (Or.inl (by linarith))]
    rw [sub_add_cancel, Real.zero_rpow hp.ne', sub_zero]
  have hL : (∑' j, (max (z - σ j) 0) ^ p) = ∑ j ∈ F, (z - σ j) ^ p := by
    rw [tsum_eq_sum (s := F)]
    · apply Finset.sum_congr rfl
      intro j hj
      rw [max_eq_left (by linarith [(hFmem j).mp hj])]
    · intro j hj
      have h4 : z ≤ σ j := not_lt.mp (fun h => hj ((hFmem j).mpr h))
      rw [max_eq_right (by linarith), Real.zero_rpow hp.ne']
  have hR : ∫ t in (0:ℝ)..z, (z - t) ^ (p - 1) * spectralCount σ t =
      ∑ j ∈ F, (z - σ j) ^ p / p := by
    rw [intervalIntegral.integral_of_le hz.le]
    have hcongr : ∫ t in Ioc 0 z, (z - t) ^ (p - 1) * spectralCount σ t =
        ∫ t in Ioc 0 z, ∑ j ∈ F, (Ioi (σ j)).indicator (fun t : ℝ => (z - t) ^ (p - 1)) t := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      simp only
      unfold spectralCount
      rw [tsum_eq_sum (s := F), Finset.mul_sum]
      · apply Finset.sum_congr rfl
        intro j hj
        by_cases h : σ j < t
        · simp [Set.indicator, h]
        · simp [Set.indicator, h]
      · intro j hj
        have h4 : z ≤ σ j := not_lt.mp (fun h => hj ((hFmem j).mpr h))
        have h5 : ¬ σ j < t := not_lt.mpr (ht.2.trans h4)
        simp [h5]
    rw [hcongr, integral_finset_sum]
    · exact Finset.sum_congr rfl hsingle
    · intro j _
      exact hfint.indicator measurableSet_Ioi
  rw [hL, hR, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  field_simp
