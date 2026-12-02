import OMAStatements.S_mo_262377
import Mathlib

namespace OMA.W260

open MeasureTheory

theorem inv_dist (g x y : ℝ × ℤ) : dist (g + x) (g + y) = dist x y := by
  simp [Prod.dist_eq, Int.dist_eq]

theorem snd_zero {x : ℝ × ℤ} (hx : x ∈ Metric.ball (0 : ℝ × ℤ) 1) : x.2 = 0 := by
  rw [Metric.mem_ball, Prod.dist_eq] at hx
  have h2 : dist x.2 (0 : ℤ) < 1 := lt_of_le_of_lt (le_max_right _ _) hx
  rw [Int.dist_eq] at h2
  have : |x.2 - 0| < 1 := by exact_mod_cast h2
  rw [abs_lt] at this
  omega

theorem key (μ : Measure (ℝ × ℤ)) (hμ : μ.IsAddHaarMeasure) :
    ¬ Continuous (fun r : ℝ => μ (Metric.ball (0 : ℝ × ℤ) r)) := by
  intro hcont
  set B : Set (ℝ × ℤ) := Metric.ball 0 1 with hB
  set c : ℝ × ℤ := (0, 1) with hc
  set C : Set (ℝ × ℤ) := (fun x => -c + x) ⁻¹' B with hC
  have hpos : 0 < μ B := Metric.isOpen_ball.measure_pos μ ⟨0, Metric.mem_ball_self one_pos⟩
  have hfin : μ B < ⊤ := measure_ball_lt_top
  have hCB : μ C = μ B := measure_preimage_add μ (-c) B
  have hdisj : Disjoint B C := by
    rw [Set.disjoint_left]
    intro x hx hx'
    have h1 := snd_zero hx
    have h2 := snd_zero hx'
    simp [hc] at h2
    omega
  have hsub : ∀ r : ℝ, 1 < r → B ∪ C ⊆ Metric.ball (0 : ℝ × ℤ) r := by
    intro r hr x hx
    rcases hx with hx | hx
    · exact Metric.ball_subset_ball hr.le hx
    · have h2 := snd_zero hx
      have hx1 : (-c + x) ∈ Metric.ball (0 : ℝ × ℤ) 1 := hx
      rw [Metric.mem_ball, Prod.dist_eq] at hx1
      have h1 : dist (-c + x).1 (0 : ℝ × ℤ).1 < 1 := lt_of_le_of_lt (le_max_left _ _) hx1
      simp [hc] at h1 h2
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      constructor
      · simpa using lt_trans h1 hr
      · have : x.2 = 1 := by omega
        rw [this, Int.dist_eq]
        simpa using hr
  have hge : ∀ r : ℝ, 1 < r → μ B + μ B ≤ μ (Metric.ball (0 : ℝ × ℤ) r) := by
    intro r hr
    have hCm : MeasurableSet C := (measurable_const_add (-c)) Metric.isOpen_ball.measurableSet
    calc μ B + μ B = μ B + μ C := by rw [hCB]
      _ = μ (B ∪ C) := (measure_union hdisj hCm).symm
      _ ≤ _ := measure_mono (hsub r hr)
  have ht : Filter.Tendsto (fun r : ℝ => μ (Metric.ball (0 : ℝ × ℤ) r)) (nhdsWithin 1 (Set.Ioi 1))
      (nhds (μ B)) := (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
  have hle : μ B + μ B ≤ μ B :=
    ge_of_tendsto ht (Filter.eventually_of_mem self_mem_nhdsWithin hge)
  have : μ B + μ B ≤ μ B + 0 := by simpa using hle
  have h0 := (ENNReal.add_le_add_iff_left hfin.ne).mp this
  exact absurd h0 (not_le.mpr hpos)

theorem nondisc : ¬ DiscreteTopology (ℝ × ℤ) := by
  intro h
  have hinj : Function.Injective (fun x : ℝ => ((x, 0) : ℝ × ℤ)) := fun a b hab => by
    simpa using hab
  have hd : DiscreteTopology ℝ :=
    DiscreteTopology.of_continuous_injective (by fun_prop) hinj
  exact not_isOpen_singleton (0 : ℝ) (isOpen_discrete _)

end OMA.W260

theorem OMA.solution : type_of% @OMA.S_mo_262377.main :=
  ⟨ℝ × ℤ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, OMA.W260.nondisc, OMA.W260.inv_dist, OMA.W260.key⟩
