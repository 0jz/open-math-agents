import OMAStatements.S_mo_178664

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace OMA

lemma whole_eq_cut {f : ℝ → ℝ} {m M r : ℝ} (hi : Integrable f volume)
    (hn : ∀ t, 0 ≤ f t) (he : (∫ t, f t) = ∫ t in Icc m M, f t)
    (hs : Icc m M ⊆ Icc (-r) r) : (∫ t in Icc (-r) r, f t) = ∫ t, f t := by
  apply le_antisymm (setIntegral_le_integral hi (ae_of_all _ hn))
  rw [he]
  exact setIntegral_mono_set hi.integrableOn (ae_of_all _ hn) (ae_of_all _ hs)

lemma eventually_in_cut (a b : ℝ) : ∀ᶠ k : ℕ in atTop,
    Icc a b ⊆ Icc (-(k + 1 : ℝ)) (k + 1 : ℝ) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max (-a) b)
  filter_upwards [eventually_ge_atTop k] with l hl t ht
  have hkl : (k : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have ha := le_max_left (-a) b
  have hb := le_max_right (-a) b
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

lemma integral_tendsto_cut {f : ℝ → ℝ} (hi : Integrable f volume) :
    Tendsto (fun k : ℕ => ∫ t in Icc (-(k + 1 : ℝ)) (k + 1 : ℝ), f t) atTop
      (𝓝 (∫ t, f t)) := by
  have h : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop := by
    apply tendsto_atTop_mono (fun k => le_add_of_nonneg_right (by norm_num))
    exact tendsto_natCast_atTop_atTop
  exact (aecover_Icc (tendsto_neg_atTop_atBot.comp h) h).integral_tendsto_of_countably_generated hi

lemma dist_iff_test {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : ι → Ω → ℝ} {G : Ω → ℝ} {l : Filter ι}
    (hF : ∀ n, AEMeasurable (F n) P) (hG : AEMeasurable G P) :
    TendstoInDistribution F l G (fun _ => P) P ↔
      ∀ φ : BoundedContinuousFunction ℝ ℝ, Tendsto (fun n => ∫ ω, φ (F n ω) ∂P) l
        (𝓝 (∫ ω, φ (G ω) ∂P)) := by
  constructor
  · intro h φ
    have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h.tendsto φ
    change Tendsto (fun n => ∫ x, φ x ∂(P.map (F n))) l (𝓝 (∫ x, φ x ∂(P.map G))) at ht
    simpa only [integral_map (hF _) φ.continuous.aestronglyMeasurable,
      integral_map hG φ.continuous.aestronglyMeasurable] using ht
  · intro h
    refine ⟨hF, hG, ?_⟩
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro φ
    change Tendsto (fun n => ∫ x, φ x ∂(P.map (F n))) l (𝓝 (∫ x, φ x ∂(P.map G)))
    simpa only [integral_map (hF _) φ.continuous.aestronglyMeasurable,
      integral_map hG φ.continuous.aestronglyMeasurable] using h φ

lemma boundIntegrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : Ω → ℝ} (hg : AEMeasurable g P) {C : ℝ}
    (hC : ∀ ω, ‖g ω‖ ≤ C) : Integrable g P := by
  exact (integrable_const C).mono' hg.aestronglyMeasurable (ae_of_all _ hC)

lemma aeTest {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {V : ℕ → Ω → ℝ} {G : Ω → ℝ}
    (hV : ∀ k, AEMeasurable (V k) P) (hGV : ∀ᵐ ω ∂P, Tendsto (fun k => V k ω) atTop (𝓝 (G ω)))
    (φ : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun k => ∫ ω, φ (V k ω) ∂P) atTop (𝓝 (∫ ω, φ (G ω) ∂P)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖φ‖)
    (fun k => (φ.continuous.measurable.comp_aemeasurable (hV k)).aestronglyMeasurable)
    (integrable_const _) (fun k => ae_of_all _ (fun ω => φ.norm_coe_le_norm (V k ω))) ?_
  filter_upwards [hGV] with ω hω
  exact (φ.continuous.tendsto _).comp hω

lemma aeIndicator {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] {P : Measure Ω}
    {F U : ι → Ω → ℝ} (hF : ∀ n, AEMeasurable (F n) P) (hU : ∀ n, AEMeasurable (U n) P)
    (c : ℝ) (d : DecidablePred fun ω => ∀ n, U n ω = F n ω) :
    AEMeasurable (fun ω => if ∀ n, U n ω = F n ω then 0 else c) P := by
  classical
  let A : Set Ω := ⋂ n, {ω | (hU n).mk (U n) ω = (hF n).mk (F n) ω}
  have hA : MeasurableSet A := by
    apply MeasurableSet.iInter
    intro n
    have hu := (hU n).measurable_mk
    have hf := (hF n).measurable_mk
    convert (measurableSet_le hu hf).inter (measurableSet_le hf hu) using 1
    ext ω
    exact ⟨fun h => ⟨le_of_eq h, le_of_eq h.symm⟩, fun h => le_antisymm h.1 h.2⟩
  have hm : Measurable (fun ω => if ω ∈ A then (0 : ℝ) else c) :=
    Measurable.ite hA measurable_const measurable_const
  refine hm.aemeasurable.congr ?_
  have hEqU : ∀ᵐ ω ∂P, ∀ n, U n ω = (hU n).mk (U n) ω :=
    ae_all_iff.mpr (fun n => (hU n).ae_eq_mk)
  have hEqF : ∀ᵐ ω ∂P, ∀ n, F n ω = (hF n).mk (F n) ω :=
    ae_all_iff.mpr (fun n => (hF n).ae_eq_mk)
  filter_upwards [hEqU, hEqF] with ω hu hf
  have h : ω ∈ A ↔ ∀ n, U n ω = F n ω := by
    simp only [A, mem_iInter, mem_ofPred_eq, hu, hf]
  by_cases he : ∀ n, U n ω = F n ω
  · simp [he, h.mpr he]
  · simp [he, mt h.mp he]

lemma tendsto_of_test_approx {ι : Type*} {l : Filter ι} {a : ι → ℝ} {b : ℝ}
    {u : ℕ → ι → ℝ} {v e : ℕ → ℝ} (hu : ∀ k, Tendsto (u k) l (𝓝 (v k)))
    (hv : Tendsto v atTop (𝓝 b)) (he : Tendsto e atTop (𝓝 0))
    (hle : ∀ k n, dist (a n) (u k n) ≤ e k) : Tendsto a l (𝓝 b) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h₁ := Metric.tendsto_nhds.mp hv (ε / 3) (by positivity)
  have h₂ := Metric.tendsto_nhds.mp he (ε / 3) (by positivity)
  obtain ⟨k, hk₁, hk₂⟩ := (h₁.and h₂).exists
  have hek : e k < ε / 3 := (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hk₂)
  filter_upwards [Metric.tendsto_nhds.mp (hu k) (ε / 3) (by positivity)] with n hn
  have htri₁ := dist_triangle (a n) (u k n) b
  have htri₂ := dist_triangle (u k n) (v k) b
  linarith [hle k n]

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_178664.main := by
  classical
  intro Ω mΩ P hP T B X Y hT hB
  dsimp only
  intro hXm hYm hXc hXnn hXi hYc hYi hdist
  let F := fun (n : ℕ+) (ω : Ω) => ∫ t, X n t ω
  let G := fun (ω : Ω) => ∫ t, Y t ω
  let U := fun (k : ℕ) (n : ℕ+) (ω : Ω) => ∫ t in Icc (-(k + 1 : ℝ)) (k + 1 : ℝ), X n t ω
  let V := fun (k : ℕ) (ω : Ω) => ∫ t in Icc (-(k + 1 : ℝ)) (k + 1 : ℝ), Y t ω
  have hUV (k : ℕ) : TendstoInDistribution (U k) atTop (V k) (fun _ => P) P :=
    hdist _ (by positivity)
  have hU : ∀ k n, AEMeasurable (U k n) P := fun k n => (hUV k).forall_aemeasurable n
  have hV : ∀ k, AEMeasurable (V k) P := fun k => (hUV k).aemeasurable_limit
  have hFU : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ∀ n, U k n ω = F n ω := by
    filter_upwards [ae_all_iff.mpr hXnn, ae_all_iff.mpr hXi] with ω hnn hi
    filter_upwards [OMA.eventually_in_cut (sInf ((fun s => B s ω) '' Icc 0 T))
      (sSup ((fun s => B s ω) '' Icc 0 T))] with k hk n
    exact OMA.whole_eq_cut (hi n).1 (hnn n) (hi n).2 hk
  have hGV : ∀ᵐ ω ∂P, Tendsto (fun k => V k ω) atTop (𝓝 (G ω)) := by
    filter_upwards [hYi] with ω hi
    exact OMA.integral_tendsto_cut hi.1
  have hF (n : ℕ+) : AEMeasurable (F n) P := by
    apply aemeasurable_of_tendsto_metrizable_ae atTop (fun k => hU k n)
    filter_upwards [hFU] with ω hω
    exact tendsto_const_nhds.congr' (hω.mono (fun k hk => (hk n).symm))
  have hG : AEMeasurable G P := aemeasurable_of_tendsto_metrizable_ae atTop hV hGV
  change TendstoInDistribution F atTop G (fun _ => P) P
  apply (OMA.dist_iff_test hF hG).mpr
  intro φ
  let D : ℕ → Ω → ℝ := fun k ω => if ∀ n, U k n ω = F n ω then 0 else 2 * ‖φ‖
  have hDm (k : ℕ) : AEMeasurable (D k) P := OMA.aeIndicator hF (hU k) _ _
  have hDb (k : ℕ) (ω : Ω) : ‖D k ω‖ ≤ 2 * ‖φ‖ := by
    dsimp only [D]
    split_ifs <;> simp
  have hDt : Tendsto (fun k => ∫ ω, D k ω ∂P) atTop (𝓝 0) := by
    rw [← integral_zero (μ := P) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence (fun _ => 2 * ‖φ‖)
      (fun k => (hDm k).aestronglyMeasurable) (integrable_const _) (fun k => ae_of_all _ (hDb k)) ?_
    filter_upwards [hFU] with ω hω
    exact tendsto_const_nhds.congr' (hω.mono (fun k hk => by simp [D, hk]))
  apply OMA.tendsto_of_test_approx
    (fun k => (OMA.dist_iff_test (hU k) (hV k)).mp (hUV k) φ) (OMA.aeTest hV hGV φ) hDt
  intro k n
  have hfi : Integrable (fun ω => φ (F n ω)) P :=
    OMA.boundIntegrable (φ.continuous.measurable.comp_aemeasurable (hF n))
      (fun ω => φ.norm_coe_le_norm (F n ω))
  have hui : Integrable (fun ω => φ (U k n ω)) P :=
    OMA.boundIntegrable (φ.continuous.measurable.comp_aemeasurable (hU k n))
      (fun ω => φ.norm_coe_le_norm (U k n ω))
  rw [Real.dist_eq, ← Real.norm_eq_abs, ← integral_sub hfi hui]
  apply norm_integral_le_of_norm_le (OMA.boundIntegrable (hDm k) (hDb k))
  filter_upwards [] with ω
  by_cases h : ∀ j, U k j ω = F j ω
  · simp [D, h, h n]
  · calc
      ‖φ (F n ω) - φ (U k n ω)‖ ≤ ‖φ (F n ω)‖ + ‖φ (U k n ω)‖ := norm_sub_le _ _
      _ ≤ 2 * ‖φ‖ := by linarith [φ.norm_coe_le_norm (F n ω), φ.norm_coe_le_norm (U k n ω)]
      _ = D k ω := by simp [D, h]
