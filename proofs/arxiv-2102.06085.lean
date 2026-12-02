import OMAStatements.S_arxiv_2102_06085
import Mathlib
open Set MeasureTheory Metric

private lemma localValue {T x : ℝ} {e : ℝ → ℝ} {B : Set ℝ} (hx : x ∈ Ioo 0 T) (hn : x ∉ B) (hc : IsClosed B) (hd : ∀ t ∈ Icc 0 T \ B, HasDerivWithinAt e 0 (Icc 0 T) t) : ∃ q : ℚ, e q = e x := by
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp (isOpen_Ioo.inter hc.isOpen_compl) x (show x ∈ Ioo 0 T ∩ Bᶜ from ⟨hx, hn⟩)
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (show x < x+r by linarith)
  have hqmem : (q : ℝ) ∈ ball x r := by rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hq)]; linarith
  have hh (y) (hy : y ∈ ball x r) : HasDerivAt e 0 y := (hd y ⟨Ioo_subset_Icc_self (hb hy).1, (hb hy).2⟩).hasDerivAt (Icc_mem_nhds (hb hy).1.1 (hb hy).1.2)
  refine ⟨q, (convex_ball x r).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (fun y hy => (hh y hy).differentiableAt.differentiableWithinAt) (fun y hy => ?_) hqmem (mem_ball_self hr)⟩
  rw [fderivWithin_of_isOpen isOpen_ball hy, (hh y hy).hasFDerivAt.fderiv]; simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2102_06085.main := by
  intro T θ e B hθ _ hholder hc hs hn hd t ht
  obtain ⟨C,h⟩ := hholder
  have hb : HolderOnWith C θ e B := fun x hx y hy => h x (hs hx) y (hs hy)
  have hm := hb.hausdorffMeasure_image_le hθ (d := 1) zero_le_one
  simp [hn] at hm
  let S := insert (e 0) (insert (e T) (range (fun q : ℚ => e q)))
  have hS : S.Countable := (countable_range _).insert _ |>.insert _
  have hsub : e '' Icc 0 T ⊆ (e '' B) ∪ S := by
    rintro y ⟨x,hx,rfl⟩
    by_cases hB : x ∈ B
    · exact Or.inl ⟨x,hB,rfl⟩
    right
    rcases hx.1.eq_or_lt with h0|h0
    · simp [S, ← h0]
    rcases hx.2.eq_or_lt with hT|hT
    · simp [S,hT]
    obtain ⟨q,hq⟩ := localValue ⟨h0,hT⟩ hB hc hd
    exact Or.inr (Or.inr ⟨q,hq⟩)
  have hu : uIcc 0 t ⊆ Icc 0 T := by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
  have hz := measure_mono_null ((intermediate_value_uIcc ((h.continuousOn hθ).mono hu)).trans ((image_mono hu).trans hsub)) (measure_union_null hm (hS.measure_zero volume))
  norm_num [S] at *
  grind
