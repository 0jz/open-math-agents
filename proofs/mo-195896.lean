import OMAStatements.S_mo_195896

open MeasureTheory Filter Set Function Finset
open scoped Topology ENNReal

namespace OMA.MO195896

lemma ceDCT {Ω : Type*} {m₀ : MeasurableSpace Ω} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hm : m₀ ≤ m) {f : ℕ → Ω → ℝ} {B : Ω → ℝ}
    (hf : ∀ n, Measurable (f n)) (hB : Integrable B μ)
    (hb : ∀ᵐ x ∂μ, ∀ n, |f n x| ≤ B x)
    (hc : ∀ᵐ x ∂μ, CauchySeq (fun n => f n x)) :
    ∀ᵐ x ∂μ, CauchySeq (fun n => condExp m₀ μ (f n) x) := by
  let d (n : ℕ) (x : Ω) := ⨆ p : ℕ × ℕ, |f (n + p.1) x - f (n + p.2) x|
  have hd (x : Ω) (hx : ∀ n, |f n x| ≤ B x) (n : ℕ) :
      ∀ p : ℕ × ℕ, |f (n+p.1) x - f (n+p.2) x| ≤ 2 * B x := by
    intro p
    rw [sub_eq_add_neg]
    apply (abs_add_le _ _).trans
    rw [abs_neg, two_mul]
    exact add_le_add (hx _) (hx _)
  have hdle (x : Ω) (hx : ∀ n, |f n x| ≤ B x) (n i j : ℕ) : |f (n+i) x - f (n+j) x| ≤ d n x :=
    le_ciSup (f := fun p : ℕ × ℕ => |f (n + p.1) x - f (n + p.2) x|)
      ⟨2 * B x, by rintro _ ⟨p,rfl⟩; exact hd x hx n p⟩ (i,j)
  have hd0 (x : Ω) (hx : ∀ n, |f n x| ≤ B x) (n : ℕ) : 0 ≤ d n x :=
    le_trans (abs_nonneg _) (hdle x hx n 0 0)
  have hdm (n : ℕ) : Measurable (d n) := Measurable.iSup (fun p => ((hf _).sub (hf _)).abs)
  have hdb (n : ℕ) : ∀ᵐ x ∂μ, ‖d n x‖ ≤ 2 * B x := by
    filter_upwards [hb] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hd0 x hx n)]
    exact ciSup_le (hd x hx n)
  have hdi (n : ℕ) : Integrable (d n) μ := (hB.const_mul 2).mono' (hdm n).aestronglyMeasurable (hdb n)
  have hfi (n : ℕ) : Integrable (f n) μ := by
    apply hB.mono' (hf n).aestronglyMeasurable
    filter_upwards [hb] with x hx using hx n
  have hdt : ∀ᵐ x ∂μ, Tendsto (fun n => d n x) atTop (𝓝 0) := by
    filter_upwards [hc, hb] with x hx hxb
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hx (ε / 2) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have hu : d n x ≤ ε / 2 := by
      apply ciSup_le
      intro p
      exact le_of_lt (by simpa [Real.dist_eq] using hN (n+p.1) (by omega) (n+p.2) (by omega))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd0 x hxb n)]
    linarith
  have hL := tendsto_condExpL1_of_dominated_convergence (μ := μ) (fs := d) (f := 0) hm (fun x => 2 * B x)
    (fun n => (hdm n).aestronglyMeasurable) (hB.const_mul 2) hdb hdt
  have hLp : Tendsto (fun n => condExpL1 hm μ (d n)) atTop (𝓝 0) := by simpa using hL
  obtain ⟨u, _, huv⟩ := (tendstoInMeasure_of_tendsto_Lp hLp).exists_seq_tendsto_ae'
  have heq : ∀ᵐ x ∂μ, ∀ n, condExpL1 hm μ (d (u n)) x = condExp m₀ μ (d (u n)) x :=
    ae_all_iff.mpr fun n => (condExp_ae_eq_condExpL1 hm _).symm
  have hdiff : ∀ᵐ x ∂μ, ∀ n i j : ℕ,
      |condExp m₀ μ (f (n+i)) x - condExp m₀ μ (f (n+j)) x| ≤ condExp m₀ μ (d n) x := by
    refine ae_all_iff.mpr fun n => ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    have h (i j : ℕ) : (f (n+i) - f (n+j)) ≤ᵐ[μ] d n := by
      filter_upwards [hb] with x hx using (le_abs_self _).trans (hdle x hx n i j)
    filter_upwards [condExp_sub (hfi (n+i)) (hfi (n+j)) (m := m₀),
      condExp_sub (hfi (n+j)) (hfi (n+i)) (m := m₀),
      condExp_mono (m := m₀) ((hfi (n+i)).sub (hfi (n+j))) (hdi n) (h i j),
      condExp_mono (m := m₀) ((hfi (n+j)).sub (hfi (n+i))) (hdi n) (h j i)] with x h₁ h₂ h₃ h₄
    simp only [Pi.sub_apply] at h₁ h₂ h₃ h₄
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  filter_upwards [huv, heq, hdiff, Lp.coeFn_zero (μ := μ) (E := ℝ) (p := 1)] with x hx he hd hz
  simp only [hz, Pi.zero_apply] at hx
  have hT : Tendsto (fun n => condExp m₀ μ (d (u n)) x) atTop (𝓝 0) := by
    simpa only [funext he] using hx
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.mp hT ε hε)
  refine ⟨u n, fun i hi j hj => ?_⟩
  have h := hd (u n) (i-u n) (j-u n)
  rw [Nat.add_sub_of_le hi, Nat.add_sub_of_le hj] at h
  rw [Real.dist_eq]
  exact lt_of_le_of_lt h (lt_of_le_of_lt (le_abs_self _) (by simpa [Real.dist_eq] using hn n le_rfl))

def levels {Ω : Type*} (U : Ω → Ω) (A : Set Ω) : ℕ → Set Ω
  | 0 => A
  | k+1 => Aᶜ ∩ U ⁻¹' (levels U A k)

lemma levelsMeas {Ω : Type*} [MeasurableSpace Ω] {U : Ω → Ω} (hU : Measurable U)
    {A : Set Ω} (hA : MeasurableSet A) (k : ℕ) : MeasurableSet (levels U A k) := by
  induction k with
  | zero => exact hA
  | succ k ih => exact hA.compl.inter (hU ih)

lemma levelsDisj {Ω : Type*} (U : Ω → Ω) (A : Set Ω) : Pairwise (Disjoint on levels U A) := by
  intro i
  induction i with
  | zero =>
    intro j hj
    cases j with
    | zero => exact (hj rfl).elim
    | succ j => exact disjoint_left.mpr fun x hx hy => hy.1 hx
  | succ i ih =>
    intro j hj
    cases j with
    | zero => exact disjoint_left.mpr fun x hx hy => hx.1 hy
    | succ j =>
      exact disjoint_left.mpr fun x hx hy => disjoint_left.mp (ih (by omega)) hx.2 hy.2

lemma levelsCover {Ω : Type*} {U : Ω → Ω} {A : Set Ω} {x : Ω} (n : ℕ) (h : U^[n] x ∈ A) :
    ∃ k : ℕ, x ∈ levels U A k := by
  induction n generalizing x with
  | zero => exact ⟨0,h⟩
  | succ n ih =>
    by_cases hx : x ∈ A
    · exact ⟨0,hx⟩
    · rw [Function.iterate_succ_apply] at h
      obtain ⟨k,hk⟩ := ih h
      exact ⟨k+1,hx,hk⟩

lemma orbitBound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {D : ℕ → Set Ω}
    (hD : ∀ n, MeasurableSet (D n)) (hd : Pairwise (Disjoint on D))
    {X : Ω → ℝ} (hm : Measurable X) (hi : Integrable X μ) :
    ∃ G : Ω → ℝ, Integrable G μ ∧ ∀ᵐ x ∂μ, ∀ n, 0 ≤ G x ∧
      (∑ i ∈ range n, (D i).indicator (fun y => |X y|) (T^[i] x)) ≤ G x := by
  let a (i : ℕ) := (D i).indicator (fun y => ENNReal.ofReal |X y|)
  let g (x : Ω) := ∑' i, a i (T^[i] x)
  have ham (i : ℕ) : Measurable (a i) := hm.abs.ennreal_ofReal.indicator (hD i)
  have hgm : Measurable g := Measurable.tsum fun i => (ham i).comp (hT.measurable.iterate i)
  have hgi : (∫⁻ x, g x ∂μ) < ⊤ := by
    rw [show (∫⁻ x, g x ∂μ) = ∑' i, ∫⁻ x, a i (T^[i] x) ∂μ from
      lintegral_tsum fun i => ((ham i).comp (hT.measurable.iterate i)).aemeasurable]
    simp_rw [(hT.iterate _).lintegral_comp (ham _), a, lintegral_indicator (hD _)]
    rw [← lintegral_iUnion hD hd]
    exact lt_of_le_of_lt (lintegral_mono' Measure.restrict_le_self le_rfl)
      ((hasFiniteIntegral_iff_norm X).1 hi.2)
  refine ⟨fun x => (g x).toReal, ⟨hgm.ennreal_toReal.aestronglyMeasurable,
    hasFiniteIntegral_toReal_of_lintegral_ne_top hgi.ne⟩, ?_⟩
  filter_upwards [ae_lt_top hgm hgi.ne] with x hx n
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  have hle := ENNReal.sum_le_tsum (s := range n) (f := fun i => a i (T^[i] x))
  have hnon (i : ℕ) : 0 ≤ (D i).indicator (fun y => |X y|) (T^[i] x) := by
    by_cases h : T^[i] x ∈ D i <;> simp [h]
  apply (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
  rw [ENNReal.ofReal_toReal hx.ne, ENNReal.ofReal_sum_of_nonneg (fun i _ => hnon i)]
  convert hle using 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : T^[i] x ∈ D i <;> simp [a, h]

lemma shiftCE {Ω : Type*} {m₀ : MeasurableSpace Ω} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {T : Ω ≃ᵐ Ω} (hT : MeasurePreserving T μ μ) (hm : m₀ ≤ m)
    (hle : m₀ ≤ MeasurableSpace.comap T m₀) {f : Ω → ℝ} (hf : Integrable f μ) :
    condExp m₀ μ ((condExp m₀ μ f) ∘ T) =ᵐ[μ] condExp m₀ μ (f ∘ T) := by
  have hbig : MeasurableSpace.comap T m₀ ≤ m :=
    (MeasurableSpace.comap_mono hm).trans (measurable_iff_comap_le.mp hT.measurable)
  have hsh : (condExp m₀ μ f) ∘ T =ᵐ[μ] condExp (MeasurableSpace.comap T m₀) μ (f ∘ T) := by
    apply ae_eq_condExp_of_forall_setIntegral_eq hbig (hT.integrable_comp_of_integrable hf)
    · intro s hs hsfin
      exact (hT.integrable_comp_of_integrable integrable_condExp).integrableOn
    · intro s hs hsfin
      rcases hs with ⟨t, ht, rfl⟩
      have hp := hT.restrict_preimage (hm _ ht)
      calc
        (∫ x in T ⁻¹' t, (condExp m₀ μ f ∘ T) x ∂μ) = ∫ x in t, condExp m₀ μ f x ∂μ :=
          hp.integral_comp T.measurableEmbedding _
        _ = ∫ x in t, f x ∂μ := setIntegral_condExp hm hf ht
        _ = ∫ x in T ⁻¹' t, (f ∘ T) x ∂μ := (hp.integral_comp T.measurableEmbedding _).symm
    · have hme : @Measurable Ω Ω (MeasurableSpace.comap T m₀) m₀ T :=
        fun s hs => ⟨s, hs, rfl⟩
      exact (stronglyMeasurable_condExp.measurable.comp hme).stronglyMeasurable.aestronglyMeasurable
  exact (condExp_congr_ae (m := m₀) hsh).trans (condExp_condExp_of_le hle hbig)

lemma pastMeas {Ω : Type*} {m₀ : MeasurableSpace Ω} [m : MeasurableSpace Ω] {T : Ω ≃ᵐ Ω}
    (hle : m₀ ≤ MeasurableSpace.comap T m₀) : @Measurable Ω Ω m₀ m₀ T.symm := by
  intro s hs
  rcases hle s hs with ⟨t, ht, hts⟩
  rw [← hts, preimage_preimage]
  simpa using ht

lemma visits {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {T : Ω → Ω} (hT : Ergodic T μ) {A : Set Ω} (hAm : MeasurableSet A) (hA : μ A ≠ 0) :
    ∀ᵐ x ∂μ, ∃ n : ℕ, T^[n] x ∈ A := by
  let U := ⋃ n : ℕ, T^[n] ⁻¹' A
  have hUm : MeasurableSet U := MeasurableSet.iUnion fun n => (hT.toMeasurePreserving.measurable.iterate n) hAm
  have hsub : T ⁻¹' U ⊆ U := by
    intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨n+1, by simpa [Function.iterate_succ_apply] using hn⟩
  rcases hT.ae_empty_or_univ_of_preimage_ae_le hUm.nullMeasurableSet (ae_of_all _ hsub) with h | h
  · exfalso
    apply hA
    apply measure_mono_null _ (measure_congr h |>.trans measure_empty)
    intro x hx
    exact mem_iUnion.mpr ⟨0, hx⟩
  · filter_upwards [h] with x hx
    exact mem_iUnion.mp (hx.mpr (mem_univ x))

lemma cePatch {Ω : Type*} {m₀ : MeasurableSpace Ω} [m : MeasurableSpace Ω] {μ : Measure Ω}
    {A : Set Ω} [DecidablePred (· ∈ A)] (hA : MeasurableSet[m₀] A) {f g : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hm : m₀ ≤ m) :
    condExp m₀ μ (A.piecewise f g) =ᵐ[μ] A.piecewise (condExp m₀ μ f) (condExp m₀ μ g) := by
  have h (f g : Ω → ℝ) : A.piecewise f g = A.indicator f + Aᶜ.indicator g := by
    ext x
    by_cases hx : x ∈ A <;> simp [hx, Pi.add_apply]
  rw [h f g, h (condExp m₀ μ f) (condExp m₀ μ g)]
  exact (condExp_add (hf.indicator (hm _ hA)) (hg.indicator (hm _ hA.compl)) _).trans
    ((condExp_indicator hf hA).add (condExp_indicator hg hA.compl))

set_option maxHeartbeats 800000 in
lemma propagate {Ω : Type*} {m₀ : MeasurableSpace Ω} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {T : Ω ≃ᵐ Ω} (he : Ergodic T μ) (hm : m₀ ≤ m)
    (hle : m₀ ≤ MeasurableSpace.comap T m₀) {X : Ω → ℝ} (hX : Measurable[m₀] X) (hi : Integrable X μ)
    {S : ℕ → Ω → ℝ} (hS : ∀ n, Measurable[m₀] (S n)) (hSi : ∀ n, Integrable (S n) μ)
    (hS0 : S 0 = 0) (hSn : ∀ n, X + condExp m₀ μ (S n ∘ T) =ᵐ[μ] S (n+1))
    {A : Set Ω} (hA : MeasurableSet[m₀] A) (hpos : μ A ≠ 0) {M : ℝ} (hM : 0 ≤ M)
    (hAB : ∀ x ∈ A, ∀ n, |S n x| ≤ M) (hAC : ∀ x ∈ A, ∃ a, Tendsto (fun n => S n x) atTop (𝓝 a)) :
    ∀ᵐ x ∂μ, CauchySeq (fun n => S n x) := by
  classical
  have hT := he.toMeasurePreserving
  have hv := visits he (hm _ hA) hpos
  let B := levels T.symm A
  have hBm (k : ℕ) : MeasurableSet[m₀] (B k) := @levelsMeas Ω m₀ _ (pastMeas hle) A hA k
  have hp : ∀ᵐ x ∂μ, ∃ k, x ∈ B k := by
    filter_upwards [visits (Ergodic.symm he) (hm _ hA) hpos] with x hx
    obtain ⟨k,hk⟩ := hx
    exact levelsCover k hk
  let F : ℕ → Ω → ℝ := Nat.rec 0 (fun n f => A.piecewise (S (n+1)) (X + f ∘ T))
  have hFm (n : ℕ) : Measurable (F n) := by
    induction n with
    | zero => exact measurable_const
    | succ n ih =>
      exact ((hS (n+1)).mono hm le_rfl).piecewise (hm _ hA) ((hX.mono hm le_rfl).add (ih.comp hT.measurable))
  have hFi (n : ℕ) : Integrable (F n) μ := by
    induction n with
    | zero => exact integrable_zero _ _ _
    | succ n ih =>
      exact Integrable.piecewise (hm _ hA) (hSi (n+1)).integrableOn
        (hi.add (hT.integrable_comp_of_integrable ih)).integrableOn
  have hFA (x : Ω) (hx : x ∈ A) (n : ℕ) : F n x = S n x := by
    cases n with
    | zero => simp [F, hS0]
    | succ n => exact piecewise_eq_of_mem _ _ _ hx
  have hFC (n : ℕ) : condExp m₀ μ (F n) =ᵐ[μ] S n := by
    induction n with
    | zero => simp [F, hS0]
    | succ n ih =>
      have hShift : condExp m₀ μ (F n ∘ T) =ᵐ[μ] condExp m₀ μ (S n ∘ T) :=
        (shiftCE hT hm hle (hFi n)).symm.trans
          (condExp_congr_ae (ih.comp_tendsto hT.quasiMeasurePreserving.tendsto_ae))
      have hself : condExp m₀ μ X =ᵐ[μ] X := by rw [condExp_of_stronglyMeasurable hm hX.stronglyMeasurable hi]
      have hh : condExp m₀ μ (X + F n ∘ T) =ᵐ[μ] S (n+1) :=
        (condExp_add hi (hT.integrable_comp_of_integrable (hFi n)) m₀).trans <|
          (hself.add hShift).trans (hSn n)
      change condExp m₀ μ (A.piecewise (S (n+1)) (X + F n ∘ T)) =ᵐ[μ] S (n+1)
      refine (cePatch hA (hSi _) (hi.add (hT.integrable_comp_of_integrable (hFi n))) hm).trans ?_
      filter_upwards [hh] with x hx
      by_cases ha : x ∈ A
      · rw [piecewise_eq_of_mem _ _ _ ha, condExp_of_stronglyMeasurable hm (hS _).stronglyMeasurable (hSi _)]
      · rwa [piecewise_eq_of_notMem _ _ _ ha]
  have hFt : ∀ᵐ x ∂μ, ∃ a, Tendsto (fun n => F n x) atTop (𝓝 a) := by
    filter_upwards [hv] with x hx
    obtain ⟨j, hj⟩ := hx
    induction j generalizing x with
    | zero => simpa only [hFA x hj] using hAC x hj
    | succ j ih =>
      by_cases ha : x ∈ A
      · simpa only [hFA x ha] using hAC x ha
      · rw [Function.iterate_succ_apply] at hj
        obtain ⟨a, ha'⟩ := ih (T x) hj
        refine ⟨X x + a, (tendsto_add_atTop_iff_nat 1).mp ?_⟩
        change Tendsto (fun n => (A.piecewise (S (n+1)) (X + F n ∘ T)) x) atTop _
        simp only [piecewise_eq_of_notMem _ _ _ ha, Pi.add_apply, comp_apply]
        exact tendsto_const_nhds.add ha'
  have hnon (k i : ℕ) (x : Ω) : 0 ≤ (B (k+i)).indicator (fun y => |X y|) ((T : Ω → Ω)^[i] x) := by
    by_cases hx : (T : Ω → Ω)^[i] x ∈ B (k+i) <;> simp [hx]
  have hbound (n k : ℕ) (x : Ω) (hx : x ∈ B k) : |F n x| ≤ M +
      ∑ i ∈ range n, (B (k+i)).indicator (fun y => |X y|) ((T : Ω → Ω)^[i] x) := by
    induction n generalizing k x with
    | zero => simpa [F] using hM
    | succ n ih =>
      by_cases ha : x ∈ A
      · rw [hFA x ha (n+1)]
        exact (hAB x ha _).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hnon k i x))
      · change |(A.piecewise (S (n+1)) (X + F n ∘ T)) x| ≤ _
        rw [piecewise_eq_of_notMem _ _ _ ha, Pi.add_apply, comp_apply, Finset.sum_range_succ']
        simp only [Function.iterate_zero_apply, Nat.add_zero, indicator_of_mem hx, Function.iterate_succ_apply]
        apply (abs_add_le _ _).trans
        by_cases ha' : T x ∈ A
        · rw [hFA (T x) ha' n]
          have hn := Finset.sum_nonneg (s := range n) (fun i _ => hnon k (i+1) x)
          simp only [Function.iterate_succ_apply] at hn
          linarith [hAB _ ha' n]
        · have hb' : T x ∈ B (k+1) := ⟨ha', by simpa using hx⟩
          have hh := ih (k+1) (T x) hb'
          simp only [Nat.add_left_comm, Nat.add_comm] at hh ⊢
          linarith
  have hl (k : ℕ) : ∀ᵐ x ∂μ, x ∈ B k → CauchySeq (fun n => S n x) := by
    obtain ⟨G, hGi, hGb⟩ := orbitBound hT (D := fun i => B (k+i))
      (fun i => hm _ (hBm (k+i))) (fun i j hij => levelsDisj T.symm A (show k+i ≠ k+j by omega))
      (hX.mono hm le_rfl) hi
    let f (n : ℕ) := (B k).indicator (F n)
    have hfm (n : ℕ) : Measurable (f n) := (hFm n).indicator (hm _ (hBm k))
    have hdom : ∀ᵐ x ∂μ, ∀ n, |f n x| ≤ M + G x := by
      filter_upwards [hGb] with x hx n
      by_cases hk : x ∈ B k
      · rw [show f n x = F n x from indicator_of_mem hk _]
        exact (hbound n k x hk).trans (add_le_add le_rfl (hx n).2)
      · simp only [f, indicator_of_notMem hk, abs_zero]
        exact add_nonneg hM (hx n).1
    have hft : ∀ᵐ x ∂μ, CauchySeq (fun n => f n x) := by
      filter_upwards [hFt] with x hx
      by_cases h : x ∈ B k
      · obtain ⟨a, ha⟩ := hx
        simpa [f, h] using ha.cauchySeq
      · simp [f, h, cauchySeq_const]
    have hcond := ceDCT hm hfm ((integrable_const M).add hGi) hdom hft
    have hc (n : ℕ) : condExp m₀ μ (f n) =ᵐ[μ] (B k).indicator (S n) :=
      (condExp_indicator (hFi n) (hBm k)).trans (hFC n).indicator
    filter_upwards [hcond, ae_all_iff.mpr hc] with x hx he hk
    simpa only [funext he, indicator_of_mem hk] using hx
  filter_upwards [hp, ae_all_iff.mpr hl] with x hx he
  obtain ⟨k,hk⟩ := hx
  exact he k hk

lemma measurableCauchy {Ω : Type*} [MeasurableSpace Ω] {S : ℕ → Ω → ℝ}
    (hS : ∀ n, Measurable (S n)) : MeasurableSet {x | CauchySeq (fun n => S n x)} := by
  have h (x : Ω) : CauchySeq (fun n => S n x) ↔ ∀ k : ℕ, ∃ N : ℕ,
       ∀ i : ℕ, N ≤ i → ∀ j : ℕ, N ≤ j → dist (S i x) (S j x) < 1 / ((k : ℝ) + 1) := by
    rw [Metric.cauchySeq_iff]
    constructor
    · intro h k
      exact h _ (by positivity)
    · intro h ε he
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
      obtain ⟨N, hN⟩ := h k
      exact ⟨N, fun i hi j hj => (hN i hi j hj).trans (by
        apply (div_lt_iff₀ (by positivity)).mpr
        have := (div_lt_iff₀ he).mp hk
        nlinarith)⟩
  have he : {x | CauchySeq (fun n => S n x)} = ⋂ k : ℕ, ⋃ N : ℕ, ⋂ i : ℕ, ⋂ _ : N ≤ i,
      ⋂ j : ℕ, ⋂ _ : N ≤ j, {x | dist (S i x) (S j x) < 1 / ((k : ℝ) + 1)} := by
    ext x
    simpa only [mem_ofPred_eq, mem_iInter, mem_iUnion] using h x
  rw [he]
  exact MeasurableSet.iInter fun k => MeasurableSet.iUnion fun N => MeasurableSet.iInter fun i =>
    MeasurableSet.iInter fun _ : N ≤ i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ : N ≤ j => measurableSet_lt ((hS i).dist (hS j)) measurable_const

lemma goodSet {Ω : Type*} {m₀ : MeasurableSpace Ω} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : ℕ → Ω → ℝ} (hS : ∀ n, Measurable[m₀] (S n))
    {p : Ω → Prop} (hpos : ¬ ∀ᵐ x ∂μ, ¬ p x)
    (hc : ∀ᵐ x ∂μ, p x → ∃ a, Tendsto (fun n => S n x) atTop (𝓝 a)) :
    ∃ (A : Set Ω) (k : ℕ), MeasurableSet[m₀] A ∧ μ A ≠ 0 ∧
       (∀ x ∈ A, ∀ n, |S n x| ≤ k) ∧ (∀ x ∈ A, ∃ a, Tendsto (fun n => S n x) atTop (𝓝 a)) := by
  let A (k : ℕ) := {x | CauchySeq (fun n => S n x)} ∩ ⋂ n : ℕ, {x | |S n x| ≤ (k : ℝ)}
  have hAm (k : ℕ) : MeasurableSet[m₀] (A k) := by
    letI : MeasurableSpace Ω := m₀
    exact (measurableCauchy hS).inter (MeasurableSet.iInter fun n => measurableSet_le (hS n).abs measurable_const)
  have hcov : ∀ᵐ x ∂μ, p x → x ∈ ⋃ k, A k := by
    filter_upwards [hc] with x hx hpx
    obtain ⟨a, ha⟩ := hx hpx
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ha 1 zero_lt_one
    obtain ⟨k, hk⟩ := exists_nat_gt (|a| + 1 + ∑ i ∈ range N, |S i x|)
    refine mem_iUnion.mpr ⟨k, ha.cauchySeq, mem_iInter.mpr fun n => ?_⟩
    change |S n x| ≤ (k : ℝ)
    by_cases h : N ≤ n
    · have h' := hN n h
      rw [Real.dist_eq] at h'
      have hh : |S n x| ≤ |S n x - a| + |a| := by
        simpa only [sub_add_cancel] using abs_add_le (S n x - a) a
      have hnon : 0 ≤ ∑ i ∈ range N, |S i x| := sum_nonneg fun _ _ => abs_nonneg _
      linarith
    · have hh : |S n x| ≤ ∑ i ∈ range N, |S i x| := single_le_sum (fun i _ => abs_nonneg (S i x)) (Finset.mem_range.mpr (by omega))
      linarith [abs_nonneg a]
  have hex : ∃ k, μ (A k) ≠ 0 := by
    by_contra! he
    have hn : μ (⋃ k, A k) = 0 := measure_iUnion_null he
    have hn' : ∀ᵐ x ∂μ, x ∉ ⋃ k, A k := by
      apply ae_iff.mpr
      rwa [show {x | ¬ x ∉ ⋃ k, A k} = ⋃ k, A k from by ext x; simp]
    apply hpos
    filter_upwards [hcov, hn'] with x hx hn
    exact mt hx hn
  obtain ⟨k, hk⟩ := hex
  exact ⟨A k, k, hAm k, hk, fun x hx n => mem_iInter.mp hx.2 n, fun x hx => cauchySeq_tendsto_of_complete hx.1⟩

end OMA.MO195896

open OMA.MO195896 OMA.S_mo_195896

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_195896.main := by
  classical
  intro Ω G m μ hμ T f hm hInv he hf hi
  letI : MeasurableSpace Ω := m
  letI : IsProbabilityMeasure μ := hμ
  dsimp only
  have hT := he.toMeasurePreserving
  have hle : G ≤ MeasurableSpace.comap T G := by
    intro s hs
    exact ⟨T.symm ⁻¹' s, hInv hs, by rw [preimage_preimage]; ext x; simp⟩
  let P (n : ℕ) (x : Ω) := ∑ i ∈ range n, f (T^[i] x)
  let S (n : ℕ) := condExp G μ (P n)
  have hPi (n : ℕ) : Integrable (P n) μ := by
    simpa only [P, Finset.sum_apply, comp_apply] using
      (integrable_finsetSum (range n) (fun i _ => (hT.iterate i).integrable_comp_of_integrable hi))
  have hSi (n : ℕ) : Integrable (S n) μ := integrable_condExp
  have hSm (n : ℕ) : Measurable[G] (S n) := stronglyMeasurable_condExp.measurable
  have hP0 : P 0 = 0 := by ext x; simp [P]
  have hS0 : S 0 = 0 := by simp [S, hP0]
  have hRec (n : ℕ) : f + condExp G μ (S n ∘ T) =ᵐ[μ] S (n+1) := by
    have heq : P (n+1) = f + P n ∘ T := by
      ext x
      simp [P, Finset.sum_range_succ', Function.iterate_succ_apply, add_comm]
    change _ =ᵐ[μ] condExp G μ (P (n+1))
    rw [heq]
    have hself : condExp G μ f = f := condExp_of_stronglyMeasurable hm hf.stronglyMeasurable hi
    have hadd := condExp_add hi (hT.integrable_comp_of_integrable (hPi n)) G
    rw [hself] at hadd
    have hshift := shiftCE hT hm hle (hPi n)
    exact ((ae_eq_refl f).add hshift).trans hadd.symm
  have hprop {p : Ω → Prop} (hp : ¬ ∀ᵐ x ∂μ, ¬ p x)
      (hc : ∀ᵐ x ∂μ, p x → converges (fun n => forecast μ G T f n x)) :
      ∀ᵐ x ∂μ, converges (fun n => forecast μ G T f n x) := by
    have hc' : ∀ᵐ x ∂μ, p x → ∃ a, Tendsto (fun n => S n x) atTop (𝓝 a) := by
      filter_upwards [hc] with x hx hpx
      obtain ⟨a, ha⟩ := hx hpx
      exact ⟨a, (tendsto_add_atTop_iff_nat 1).mp ha⟩
    obtain ⟨A, k, hAm, hA, hAB, hAC⟩ := goodSet hSm hp hc'
    filter_upwards [propagate he hm hle hf hi hSm hSi hS0 hRec hAm hA (Nat.cast_nonneg k) hAB hAC] with x hx
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hx
    exact ⟨a, (tendsto_add_atTop_iff_nat 1).mpr ha⟩
  constructor
  · rintro ⟨B, _, hB, hBC⟩
    apply hprop (p := fun x => x ∈ B)
    · simpa [ae_iff] using hB.ne'
    · exact ae_of_all _ hBC
  · intro h
    by_cases hz : f =ᵐ[μ] 0
    · have hp0 (n : ℕ) : P n =ᵐ[μ] 0 := by
        have hall : ∀ᵐ x ∂μ, ∀ i : ℕ, f (T^[i] x) = 0 :=
          ae_all_iff.mpr fun i => hz.comp_tendsto (hT.iterate i).quasiMeasurePreserving.tendsto_ae
        filter_upwards [hall] with x hx
        simp [P, hx]
      have hsz (n : ℕ) : S n =ᵐ[μ] 0 := by
        simpa [S] using condExp_congr_ae (m := G) (hp0 n)
      filter_upwards [ae_all_iff.mpr hsz] with x hx
      refine ⟨0, ?_⟩
      change Tendsto (fun n => S (n+1) x) atTop _
      simpa only [hx, Pi.zero_apply] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    · apply hprop (p := fun x => f x ≠ 0)
      · intro hzero
        apply hz
        filter_upwards [hzero] with x hx
        exact not_ne_iff.mp hx
      · filter_upwards [h] with x hx hx0
        obtain ⟨a, ha⟩ := hx
        have ht := (tendsto_const_nhds (x := (f x)⁻¹)).mul ha
        exact ⟨(f x)⁻¹ * a, by simpa only [← mul_assoc, inv_mul_cancel₀ hx0, one_mul] using ht⟩