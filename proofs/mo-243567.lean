import OMAStatements.S_mo_243567
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_243567.main := by
  intro _ _ μ _ _ _ Q
  have hQ : Measurable Q := Q.continuous.measurable
  have hA : ∀ (R n : ℕ),
      MeasurableSet {y : ℕ → ℝ | ∑ i ∈ Finset.range n, (y i) ^ 2 ≤ (R : ℝ)} := by
    intro R n
    exact measurableSet_le (by fun_prop) measurable_const
  have hS : {y : ℕ → ℝ | Summable (fun i : ℕ => (y i) ^ 2)}
      = ⋃ R : ℕ, ⋂ n : ℕ, {y : ℕ → ℝ | ∑ i ∈ Finset.range n, (y i) ^ 2 ≤ (R : ℝ)} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
    constructor
    · intro hs
      refine ⟨⌈∑' i, (y i) ^ 2⌉₊, fun n => ?_⟩
      exact (hs.sum_le_tsum _ (fun i _ => sq_nonneg _)).trans (Nat.le_ceil _)
    · rintro ⟨R, hR⟩
      exact summable_of_sum_range_le (fun i => sq_nonneg _) hR
  have hmono : Monotone (fun R : ℕ => ⋂ n : ℕ,
      Q ⁻¹' {y : ℕ → ℝ | ∑ i ∈ Finset.range n, (y i) ^ 2 ≤ (R : ℝ)}) := by
    intro R R' hRR'
    refine Set.iInter_mono (fun n => Set.preimage_mono ?_)
    intro y hy
    have hy' : ∑ i ∈ Finset.range n, (y i) ^ 2 ≤ (R : ℝ) := hy
    show ∑ i ∈ Finset.range n, (y i) ^ 2 ≤ (R' : ℝ)
    exact le_trans hy' (by exact_mod_cast hRR')
  have hanti : ∀ R : ℕ, Antitone (fun n : ℕ =>
      Q ⁻¹' {y : ℕ → ℝ | ∑ i ∈ Finset.range n, (y i) ^ 2 ≤ (R : ℝ)}) := by
    intro R n n' hnn'
    refine Set.preimage_mono ?_
    intro y hy
    have hy' : ∑ i ∈ Finset.range n', (y i) ^ 2 ≤ (R : ℝ) := hy
    show ∑ i ∈ Finset.range n, (y i) ^ 2 ≤ (R : ℝ)
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnn')
      (fun i _ _ => sq_nonneg _)) hy'
  have heq : (μ.map Q) {y | Summable (fun i : ℕ => (y i) ^ 2)}
      = ⨆ R : ℕ, ⨅ n : ℕ, μ {x | ∑ i ∈ Finset.range n, (Q x i) ^ 2 ≤ (R : ℝ)} := by
    rw [hS, Measure.map_apply hQ
      (MeasurableSet.iUnion fun R => MeasurableSet.iInter fun n => hA R n), Set.preimage_iUnion]
    simp only [Set.preimage_iInter]
    rw [hmono.measure_iUnion]
    refine iSup_congr (fun R => ?_)
    rw [(hanti R).measure_iInter (fun n => (hQ (hA R n)).nullMeasurableSet)
      ⟨0, measure_ne_top μ _⟩]
    rfl
  rw [heq]
