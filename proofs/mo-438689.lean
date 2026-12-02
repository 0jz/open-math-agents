import OMAStatements.S_mo_438689
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_438689.main) := by
  intro h
  have key := h 1 1 1 one_pos one_pos one_pos (fun t => Real.exp (-t)) (fun _ => 0)
    (fun t => 1 - Real.exp (-t)) ?_
  · simp only [MeasureTheory.integral_zero, mul_zero, one_mul] at key
    rw [integral_exp_neg_Ioi_zero] at key
    norm_num at key
  · have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-t)) t := by
      intro t
      have := (hasDerivAt_neg t).exp
      simpa using this
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t _
      refine ⟨?_, ?_, ?_⟩
      · simpa using hd t
      · simpa using hasDerivAt_const t (0 : ℝ)
      · have := (hd t).const_sub 1
        simpa using this
    · intro t ht
      refine ⟨(Real.exp_pos _).le, le_refl _, ?_⟩
      have : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    · simp
    · refine Filter.Tendsto.prodMk_nhds Real.tendsto_exp_neg_atTop_nhds_zero
        (Filter.Tendsto.prodMk_nhds tendsto_const_nhds ?_)
      have := (Real.tendsto_exp_neg_atTop_nhds_zero).const_sub 1
      simpa using this
    · have := exp_neg_integrableOn_Ioi 0 (one_pos)
      simpa using this
    · exact MeasureTheory.integrableOn_zero
