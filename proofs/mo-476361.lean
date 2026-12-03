import OMAStatements.S_mo_476361
import Mathlib

open MeasureTheory Filter Topology Set

private lemma values_closed {X E : Type} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup E] {Y : Set E} (h : IsClosed Y) : IsClosed {f : Lp E 2 μ | ∀ᵐ x ∂μ, f x ∈ Y} := by
  apply IsSeqClosed.isClosed
  intro u f hu hf
  obtain ⟨φ, _, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae
  filter_upwards [hφ, ae_all_iff.2 (fun n => hu (φ n))] with x hx hy
  exact h.mem_of_tendsto hx (Eventually.of_forall hy)

private lemma values_convex {X E : Type} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup E] [NormedSpace ℝ E] {Y : Set E} (h : Convex ℝ Y) : Convex ℝ {f : Lp E 2 μ | ∀ᵐ x ∂μ, f x ∈ Y} := by
  intro f hf g hg a b ha hb hab
  change ∀ᵐ x ∂μ, (a • f + b • g) x ∈ Y
  change ∀ᵐ x ∂μ, f x ∈ Y at hf
  change ∀ᵐ x ∂μ, g x ∈ Y at hg
  filter_upwards [Lp.coeFn_add (a • f) (b • g), Lp.coeFn_smul a f, Lp.coeFn_smul b g, hf, hg] with x h1 h2 h3 h4 h5
  simpa only [h1, Pi.add_apply, h2, h3, Pi.smul_apply] using h h4 h5 ha hb hab

private lemma values_bound {X E : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] [NormedAddCommGroup E] {Y : Set E} (h : Bornology.IsBounded Y) : Bornology.IsBounded {f : Lp E 2 μ | ∀ᵐ x ∂μ, f x ∈ Y} := by
  obtain ⟨r, hr⟩ := h.subset_closedBall (0 : E)
  apply Bornology.IsBounded.subset (Metric.isBounded_closedBall (x := (0 : Lp E 2 μ)) (r := (measureUnivNNReal μ : ℝ) ^ (ENNReal.toReal 2)⁻¹ * |r|))
  intro f hf
  rw [Metric.mem_closedBall, dist_zero_right]
  exact Lp.norm_le_of_ae_bound (abs_nonneg r) (by filter_upwards [hf] with x hx; exact (show ‖f x‖ ≤ r by simpa using hr hx).trans (le_abs_self r))

theorem OMA.solution : type_of% @OMA.S_mo_476361.main := by
  intro X _ μ _ p Y hY hc
  have hC := values_convex (μ := μ) hc
  have hF := values_closed (μ := μ) hY.isClosed
  have hB := values_bound (μ := μ) hY.isBounded
  have hw := hC.toWeakSpace_closure (𝕜 := ℝ)
  rw [hF.closure_eq] at hw
  rw [hw]
  apply NormedSpace.isCompact_closure_of_isBounded
  · rwa [Set.preimage_image_eq _ (toWeakSpace ℝ _).injective]
  · intro z _
    change ∃ x, NormedSpace.inclusionInDoubleDual ℝ _ x = z
    let H := Lp (EuclideanSpace ℝ (Fin p)) 2 μ
    let D := InnerProductSpace.toDual ℝ H
    let Z : StrongDual ℝ (StrongDual ℝ H) := z
    let L : StrongDual ℝ H := Z.comp D.toContinuousLinearEquiv.toContinuousLinearMap
    refine ⟨D.symm L, ?_⟩
    ext l
    obtain ⟨v, rfl⟩ := D.surjective l
    change inner ℝ v (D.symm L) = L v
    rw [real_inner_comm]
    change D (D.symm L) v = L v
    rw [D.apply_symm_apply]
/-
  apply IsCompact.of_isClosed_subset (s := Metric.closedBall (0 : Lp (EuclideanSpace ℝ (Fin p)) 2 μ) (|Classical.choose (hY.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin p)))| * (μ Set.univ).toReal ^ (1 / 2 : ℝ)))
  · exact NormedSpace.isCompact_closedBall
  · exact hF
  · intro f hf
    exact hB hf -/
