import OMAStatements.S_mo_491527
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_491527.main := by
  refine ⟨?_, ?_⟩
  · intro n cube f g h φ x
    constructor
    · rintro ⟨r, hr, hs⟩
      refine ⟨r, fun i => ((g i).eval x * r i)⁻¹, fun i => Real.sqrt (r i), ?_, ?_, ?_⟩
      · intro i
        have := (hr i).1
        unfold OMA.S_mo_491527.IsRadical at this
        split_ifs with hc
        · simpa [hc] using this
        · simp only [hc] at this
          exact ⟨this.2, (Real.sq_sqrt this.1).symm⟩
      · intro i
        exact mul_inv_cancel₀ (hr i).2
      · simpa [div_eq_mul_inv] using hs
    · rintro ⟨r, v, z, hr, hv, hs⟩
      have hne : ∀ i, (g i).eval x * r i ≠ 0 := fun i h0 => by
        have := hv i
        rw [h0, zero_mul] at this
        exact zero_ne_one this
      have hveq : ∀ i, v i = ((g i).eval x * r i)⁻¹ := fun i =>
        eq_inv_of_mul_eq_one_right (hv i)
      refine ⟨r, fun i => ⟨?_, hne i⟩, ?_⟩
      · have := hr i
        unfold OMA.S_mo_491527.IsRadical
        split_ifs with hc
        · simpa [hc] using this
        · simp only [hc] at this
          exact ⟨by rw [this.2]; positivity, this.1⟩
      · rw [← hs]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hveq i, div_eq_mul_inv]
  · refine ⟨Polynomial.X, 1, Polynomial.X ^ 2, 1, ⟨-1, ?_, ?_, ?_⟩, ?_⟩
    · simp
    · simp
    · simp
      norm_num
    · intro P hP
      apply Polynomial.eq_zero_of_infinite_isRoot
      refine Set.Infinite.mono ?_ (Set.Ioi_infinite (0 : ℝ))
      intro x hx
      have hx0 : (0 : ℝ) < x := hx
      refine hP x ?_ ?_ ?_
      · simp; positivity
      · simp
      · simp [Real.sqrt_sq hx0.le, hx0.ne']
