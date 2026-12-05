import OMAStatements.S_mo_435446
import Mathlib

open Set Filter Topology

def cexX (n : ℕ) : Set ℝ :=
  (⋃ k : ℕ, Ioo (1 / ((k : ℝ) + 2)) (1 / ((k : ℝ) + 1)))ᶜ ∩ Icc 0 (1 / ((n : ℝ) + 1))

theorem cexX_zero_mem (n : ℕ) : (0 : ℝ) ∈ cexX n := by
  refine ⟨?_, ?_⟩
  · simp only [mem_compl_iff, mem_iUnion, mem_Ioo, not_exists, not_and]
    intro k hk
    have : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    linarith
  · exact ⟨le_refl _, by positivity⟩

theorem cexX_top_mem (n : ℕ) : (1 / ((n : ℝ) + 1)) ∈ cexX n := by
  refine ⟨?_, ?_⟩
  · simp only [mem_compl_iff, mem_iUnion, mem_Ioo, not_exists, not_and]
    intro k hk1 hk2
    rw [one_div_lt_one_div (by positivity) (by positivity)] at hk1 hk2
    have h1 : n + 1 < k + 2 := by exact_mod_cast hk1
    have h2 : k + 1 < n + 1 := by exact_mod_cast hk2
    omega
  · exact ⟨by positivity, le_refl _⟩

theorem cexX_not_convex (n : ℕ) : ¬ Convex ℝ (cexX n) := by
  intro hc
  have hsub := hc.ordConnected.out (cexX_zero_mem n) (cexX_top_mem n)
  have hlt : 1 / ((n : ℝ) + 2) < 1 / ((n : ℝ) + 1) := by
    rw [one_div_lt_one_div (by positivity) (by positivity)]
    linarith
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  have hcmem : (1 / ((n : ℝ) + 2) + 1 / ((n : ℝ) + 1)) / 2 ∈ cexX n :=
    hsub ⟨by linarith, by linarith⟩
  exact hcmem.1 (mem_iUnion.mpr ⟨n, by constructor <;> linarith⟩)

theorem cexX_bound (n : ℕ) :
    OMA.S_mo_435446.nonconvexity (cexX n) ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
  unfold OMA.S_mo_435446.nonconvexity
  have h1 : closure (convexHull ℝ (cexX n)) ⊆ Icc 0 (1 / ((n : ℝ) + 1)) :=
    closure_minimal (convexHull_min inter_subset_right (convex_Icc _ _)) isClosed_Icc
  have h0 : (0 : ℝ) ∈ closure (convexHull ℝ (cexX n)) :=
    subset_closure (subset_convexHull ℝ _ (cexX_zero_mem n))
  calc Metric.hausdorffEDist (closure (convexHull ℝ (cexX n))) (cexX n)
      ≤ Metric.ediam (closure (convexHull ℝ (cexX n)) ∪ cexX n) :=
        Metric.hausdorffEDist_le_ediam ⟨0, h0⟩ ⟨0, cexX_zero_mem n⟩
    _ ≤ Metric.ediam (Icc (0 : ℝ) (1 / ((n : ℝ) + 1))) :=
        Metric.ediam_mono (union_subset h1 inter_subset_right)
    _ = ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by rw [Real.ediam_Icc, sub_zero]

theorem OMA.solution : type_of% @OMA.S_mo_435446.main := by
  refine ⟨?_, univ, id, cexX, mapsTo_univ _ _, ?_, ?_, ?_⟩
  · intro E _ _ A T L hA hT hsub
    unfold OMA.S_mo_435446.nonconvexity
    apply Metric.hausdorffEDist_le_of_infEDist
    · intro y hy
      obtain ⟨z, hz, rfl⟩ := hsub hy
      have h1 : Metric.infEDist z A ≤ Metric.hausdorffEDist (closure (convexHull ℝ A)) A :=
        Metric.infEDist_le_hausdorffEDist_of_mem hz
      have h2 : Metric.infEDist (T z) (T '' A) ≤ (L : ENNReal) * Metric.infEDist z A := by
        by_cases hL : (L : ENNReal) = 0
        · obtain ⟨a, ha⟩ := hA
          have h3 := hT.edist_le_mul z a
          rw [hL, zero_mul] at h3 ⊢
          exact le_trans (Metric.infEDist_le_edist_of_mem (mem_image_of_mem T ha)) h3
        · have h4 : Metric.infEDist z A = ⨅ a ∈ A, edist z a := rfl
          rw [h4]
          simp_rw [ENNReal.mul_iInf_of_ne hL ENNReal.coe_ne_top]
          exact le_iInf₂ fun a ha =>
            (Metric.infEDist_le_edist_of_mem (mem_image_of_mem T ha)).trans (hT.edist_le_mul z a)
      calc Metric.infEDist (T z) (T '' A) ≤ (L : ENNReal) * Metric.infEDist z A := h2
        _ ≤ (L : ENNReal) * Metric.hausdorffEDist (closure (convexHull ℝ A)) A := by gcongr
    · intro y hy
      rw [Metric.infEDist_zero_of_mem (subset_closure (subset_convexHull ℝ _ hy))]
      exact zero_le
  · intro n m hnm
    refine Set.inter_subset_inter subset_rfl (Icc_subset_Icc_right ?_)
    apply one_div_le_one_div_of_le (by positivity)
    have h : (n : ℝ) ≤ m := by exact_mod_cast hnm
    linarith
  · intro n
    refine ⟨subset_univ _, ?_, cexX_not_convex n, fun x hx => hx⟩
    exact (isOpen_iUnion fun k => isOpen_Ioo).isClosed_compl.inter isClosed_Icc
  · have h : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have h5 := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa using h5
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      cexX_bound
