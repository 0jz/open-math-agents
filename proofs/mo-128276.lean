import OMAStatements.S_mo_128276
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

open MeasureTheory ProbabilityTheory Filter Set OMA.S_mo_128276
open scoped ENNReal NNReal Topology

namespace OMA.S_mo_128276

private noncomputable def radius (n : ℕ) : ℝ≥0 := 1 / (n + 1)

private lemma radius_pos (n : ℕ) : 0 < radius n := by
  unfold radius
  positivity

private lemma radius_tendsto : Tendsto (fun n ↦ (radius n : ℝ)) atTop (𝓝 0) := by
  simpa [radius] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

private noncomputable def scaledIncrement {d : ℕ} (i : Fin d) (n : ℕ) (f : Path d) : ℝ :=
  (radius n : ℝ)⁻¹ * (f (radius n ^ 2) i - f 0 i)

private def boundedSlopes {d : ℕ} (i : Fin d) : Set (Path d) :=
  ⋃ M : ℕ, ⋃ N : ℕ, ⋂ n : ℕ,
    {f | |scaledIncrement i (n + N) f| ≤ (M : ℝ) * (radius (n + N) : ℝ)}

private lemma continuous_path_eval {d : ℕ} (t : ℝ≥0) (i : Fin d) :
    Continuous (fun f : Path d ↦ f t i) :=
  (continuous_apply i).comp (continuous_eval_const t)

private lemma measurableSet_boundedSlopes {d : ℕ} (i : Fin d) :
    MeasurableSet (boundedSlopes i) := by
  refine MeasurableSet.iUnion fun M ↦ MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun n ↦ ?_
  apply measurableSet_le _ measurable_const
  exact ((continuous_const.mul
    ((continuous_path_eval (radius (n + N) ^ 2) i).sub (continuous_path_eval 0 i))).abs).measurable

private lemma smooth_mem_boundedSlopes {d : ℕ} (i : Fin d) {f : Path d} (hf : SmoothPath f) :
    f ∈ boundedSlopes i := by
  have hdiff : DifferentiableWithinAt ℝ (realTime f) (Ici 0) 0 :=
    hf.differentiableOn (by decide) 0 (by simp)
  have hcoord : DifferentiableWithinAt ℝ (fun t ↦ realTime f t i) (Ici 0) 0 := by
    change DifferentiableWithinAt ℝ
      (fun t ↦ (ContinuousLinearMap.proj i : State d →L[ℝ] ℝ) (realTime f t)) (Ici 0) 0
    fun_prop
  have ht : Tendsto (fun n ↦ (radius n : ℝ) ^ 2) atTop (𝓝[Ici 0 \ {0}] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa using radius_tendsto.pow 2
    · exact Eventually.of_forall fun n ↦ ⟨mem_Ici.mpr (sq_nonneg _), by
        have hr : 0 < (radius n : ℝ) := radius_pos n
        simpa using (pow_pos hr 2).ne'⟩
  let a := derivWithin (fun t ↦ realTime f t i) (Ici 0) 0
  have hs := (hasDerivWithinAt_iff_tendsto_slope.mp hcoord.hasDerivWithinAt).comp ht
  have habs : Tendsto _ atTop (𝓝 |a|) := hs.abs
  obtain ⟨M, hM⟩ := exists_nat_gt |a|
  obtain ⟨N, hN⟩ := eventually_atTop.mp (habs.eventually (gt_mem_nhds hM))
  refine mem_iUnion.mpr ⟨M, mem_iUnion.mpr ⟨N, mem_iInter.mpr fun n ↦ ?_⟩⟩
  have hb := hN (n + N) (by omega)
  have hr : 0 < (radius (n + N) : ℝ) := radius_pos _
  have heq : scaledIncrement i (n + N) f =
      (radius (n + N) : ℝ) * slope (fun t ↦ realTime f t i) 0 ((radius (n + N) : ℝ) ^ 2) := by
    simp only [scaledIncrement, slope, sub_zero, smul_eq_mul, realTime, Real.toNNReal_zero,
      vsub_eq_sub]
    rw [← NNReal.coe_pow, Real.toNNReal_coe, NNReal.coe_pow]
    field_simp
  change |scaledIncrement i (n + N) f| ≤ _
  rw [heq, abs_mul, abs_of_pos hr, mul_comm]
  exact mul_le_mul_of_nonneg_right hb.le hr.le

private lemma scaledIncrement_law {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : Ω → Path d}
    (h : StandardBrownian P ℱ W) (i : Fin d) (n : ℕ) :
    HasLaw (fun ω ↦ scaledIncrement i n (W ω)) standardNormal P := by
  have hn := h.incrementLaw 0 (radius n ^ 2) (pow_pos (radius_pos n) 2) i
  simpa [scaledIncrement, NNReal.coe_pow, Real.sqrt_sq (NNReal.coe_nonneg (radius n)),
    div_eq_mul_inv, mul_comm] using hn

private lemma normal_singleton_zero : standardNormal ({0} : Set ℝ) = 0 :=
  withDensity_absolutelyContinuous _ _ (measure_singleton 0)

private lemma normal_measure_pos {s : Set ℝ} (h : 0 < volume s) : 0 < standardNormal s := by
  have hd : volume ≪ standardNormal := by
    apply withDensity_absolutelyContinuous'
    · unfold standardNormalDensity
      fun_prop
    · refine ae_of_all _ fun x ↦ ne_of_gt ?_
      unfold standardNormalDensity
      exact ENNReal.ofReal_pos.mpr (div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (by positivity)))
  exact pos_iff_ne_zero.mpr fun hz ↦ h.ne' (hd hz)

private lemma measure_boundedSlopes {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {W : Ω → Path d}
    (h : StandardBrownian P ℱ W) (i : Fin d) : P (W ⁻¹' boundedSlopes i) = 0 := by
  let := (scaledIncrement_law h i 0).isFiniteMeasure_iff.mp inferInstance
  simp only [boundedSlopes, preimage_iUnion, measure_iUnion_null_iff]
  intro M N
  let J (n : ℕ) : Set ℝ := {x | |x| ≤ (M : ℝ) * (radius (n + N) : ℝ)}
  have hm (n : ℕ) : MeasurableSet (J n) := measurableSet_le continuous_abs.measurable measurable_const
  have hanti : Antitone J := by
    intro n m hnm x hx
    change |x| ≤ (M : ℝ) * (radius (m + N) : ℝ) at hx
    change |x| ≤ (M : ℝ) * (radius (n + N) : ℝ)
    refine hx.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg M))
    simp only [radius, NNReal.coe_div, NNReal.coe_one, NNReal.coe_add, NNReal.coe_natCast]
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  have hJ : (⋂ n, J n) = {0} := by
    ext x
    simp only [mem_iInter, J, mem_ofPred_eq, mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, fun hx n ↦ by rw [hx, abs_zero]; positivity⟩
    have hlim : Tendsto (fun n ↦ (M : ℝ) * (radius (n + N) : ℝ)) atTop (𝓝 0) := by
      simpa using (radius_tendsto.comp (tendsto_add_atTop_nat N)).const_mul (M : ℝ)
    have hx' : |x| ≤ 0 := ge_of_tendsto hlim (Eventually.of_forall hx)
    exact abs_eq_zero.mp (le_antisymm hx' (abs_nonneg x))
  have hInf : (⨅ n, standardNormal (J n)) = 0 := by
    rw [← hanti.measure_iInter (fun n ↦ (hm n).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩,
      hJ, normal_singleton_zero]
  apply le_antisymm ?_ (by positivity)
  rw [← hInf]
  refine le_iInf fun n ↦ ?_
  rw [← (scaledIncrement_law h i (n + N)).measure_eq (hm n)]
  exact measure_mono (preimage_mono (iInter_subset _ n))

private lemma weak_additive {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : Ω → Path d}
    (hW : StandardBrownian P ℱ W) : WeakSolution P ℱ W W identityDiffusion zeroDrift := by
  refine ⟨hW.adapted, fun t ε hε ↦ ?_⟩
  have hsum (m : ℕ) (ω : Ω) :
      (∑ j ∈ Finset.range (m + 1), identityDiffusion (W ω (partitionTime t m j))
        (W ω (partitionTime t m (j + 1)) - W ω (partitionTime t m j))) = W ω t - W ω 0 := by
    simp only [identityDiffusion, ContinuousLinearEquiv.refl_apply]
    calc
      _ = W ω (partitionTime t m (m + 1)) - W ω (partitionTime t m 0) :=
        Finset.sum_range_sub (fun j ↦ W ω (partitionTime t m j)) (m + 1)
      _ = W ω t - W ω 0 := by
        have ht : partitionTime t m (m + 1) = t := by
          unfold partitionTime
          push_cast
          exact mul_div_cancel_right₀ _ (by positivity)
        rw [ht, show partitionTime t m 0 = 0 by simp [partitionTime]]
  simpa only [hsum, zeroDrift, intervalIntegral.integral_zero, sub_zero, edist_self, hε.not_ge,
    ofPred_false, measure_empty] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ≥0∞)) atTop (𝓝 0))

private lemma reconstruction_zero {d : ℕ} (t : ℝ≥0) :
    reconstruction identityDiffusion zeroDrift (0 : Path d) t = 0 := by
  have hzero : realTime (0 : Path d) = fun _ ↦ 0 := rfl
  simp [reconstruction, identityDiffusion, zeroDrift, hzero]

end OMA.S_mo_128276

theorem OMA.solution : type_of% @OMA.S_mo_128276.main := by
  intro d hd Ω mΩ P hP ℱ W hMeas hW
  let i : Fin d := ⟨0, hd⟩
  let R := (boundedSlopes i)ᶜ
  have hRmeas : MeasurableSet R := (measurableSet_boundedSlopes i).compl
  have hR : P (W ⁻¹' R) = 1 := by
    rw [show W ⁻¹' R = (W ⁻¹' boundedSlopes i)ᶜ by rfl,
      measure_compl (hMeas (measurableSet_boundedSlopes i)) (measure_ne_top _ _),
      measure_boundedSlopes hW i]
    simp
  have hle (E : Set Ω) : P E ≤ 1 := by
    simpa using measure_mono (μ := P) (subset_univ E)
  have hAdditive := weak_additive hW
  have hσ : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : State d ↦ (identityDiffusion x).toContinuousLinearMap) := by
    unfold identityDiffusion
    exact contDiff_const
  have hb : ContDiff ℝ (↑(⊤ : ℕ∞)) (zeroDrift : Drift d) := contDiff_const
  constructor
  · intro F _
    refine ⟨⟨fun h ↦ ?_, fun h X σ b _ _ _ _ E _ _ ↦ h ▸ hle _⟩,
      fun h X E ↦ h ▸ hle _⟩
    have hRec : ReconstructsInto identityDiffusion zeroDrift R F := by
      intro f hf hSmooth
      exact (hf (smooth_mem_boundedSlopes i hSmooth)).elim
    have hbound := h W identityDiffusion zeroDrift hMeas hσ hb hAdditive R
      (hMeas hRmeas).nullMeasurableSet hRec
    exact le_antisymm (hle _) (hR ▸ hbound)
  · let F : Set (Path d) := {f | f 1 i ≤ 0}
    let E : Set (Path d) := R ∪ {0}
    have hFmeas : MeasurableSet F :=
      (isClosed_le (continuous_path_eval 1 i) continuous_const).measurableSet
    have hIncrement : HasLaw (fun ω ↦ W ω 1 i - W ω 0 i) standardNormal P := by
      simpa using hW.incrementLaw 0 1 zero_lt_one i
    have hLaw : HasLaw (fun ω ↦ W ω 1 i) standardNormal P := by
      apply hIncrement.congr
      filter_upwards [hW.startsAtZero] with ω h0
      simp [h0]
    have hFpos : 0 < P (W ⁻¹' F) := by
      change 0 < P {ω | W ω 1 i ≤ 0}
      rw [hLaw.measure_eq (p := fun x ↦ x ≤ 0) measurableSet_Iic]
      exact normal_measure_pos (lt_of_lt_of_le (by simp [Real.volume_Ioo])
        (measure_mono (show Ioo (-1 : ℝ) 0 ⊆ Iic 0 from fun _ hx ↦ hx.2.le)))
    have hFcomp : 0 < P (W ⁻¹' F)ᶜ := by
      have heq : (W ⁻¹' F)ᶜ = {ω | 0 < W ω 1 i} := by
        ext ω
        simp [F]
      rw [heq, hLaw.measure_eq (p := fun x ↦ 0 < x) measurableSet_Ioi]
      exact normal_measure_pos (lt_of_lt_of_le (by simp [Real.volume_Ioo])
        (measure_mono (Ioo_subset_Ioi_self : Ioo (0 : ℝ) 1 ⊆ Ioi 0)))
    have hFlt : P (W ⁻¹' F) < 1 := by
      refine lt_of_le_of_ne (hle _) fun heq ↦ hFcomp.ne' ?_
      simp [measure_compl (hMeas hFmeas) (measure_ne_top _ _), heq]
    have hFclosed : UniformClosed F := by
      let : TopologicalSpace (Path d) := TopologicalSpace.induced
        (fun f : Path d ↦ UniformFun.ofFun (fun t ↦ f t))
        (UniformFun.topologicalSpace ℝ≥0 (State d))
      have hα : Continuous (fun f : Path d ↦ UniformFun.ofFun (fun t ↦ f t)) :=
        continuous_induced_dom
      have heval := (UniformFun.uniformContinuous_eval (State d) (1 : ℝ≥0)).continuous
      exact isClosed_le ((continuous_apply i).comp (heval.comp hα)) continuous_const
    refine ⟨E, F, (hMeas (hRmeas.union (measurableSet_singleton 0))).nullMeasurableSet,
      (hMeas hFmeas).nullMeasurableSet, hFclosed, by simp [E], by simp [F],
      hAdditive, ?_, hFpos, ?_⟩
    · intro f hf hSmooth
      rcases hf with hf | hf
      · exact (hf (smooth_mem_boundedSlopes i hSmooth)).elim
      · have hf0 : f = 0 := hf
        subst f
        exact ⟨0, by simp [F], fun t ↦ by simp [reconstruction_zero]⟩
    · have hmono : P (W ⁻¹' R) ≤ P (W ⁻¹' E) :=
        measure_mono (preimage_mono subset_union_left)
      rw [hR] at hmono
      exact hFlt.trans_le hmono

