import OMAReductions.R_Erdos120_erdos_120_R3

-- Step Erdos120.erdos_120.R3.H1: hypothesis H1 of reduction Erdos120.erdos_120.R3
-- The complement is measurable, and its measure is at least 1 minus the sum of the volumes.

open MeasureTheory Set in
theorem OMA.solution : OMA.R_Erdos120_erdos_120_R3.H1 := by
  intro U hU hsum
  refine ⟨measurableSet_Icc.diff (MeasurableSet.iUnion fun m => (hU m).measurableSet), ?_⟩
  have h1 : volume (Icc (0 : ℝ) 1) - volume (⋃ m, U m) ≤ volume (Icc (0 : ℝ) 1 \ ⋃ m, U m) :=
    le_measure_sdiff
  have h2 : volume (⋃ m, U m) < 1 := lt_of_le_of_lt (measure_iUnion_le U) hsum
  rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one] at h1
  exact lt_of_lt_of_le (tsub_pos_of_lt h2) h1
