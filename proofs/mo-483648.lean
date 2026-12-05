import OMAStatements.S_mo_483648

open MeasureTheory Filter Set Function OMA.S_mo_483648
open scoped ENNReal Topology

namespace OMA.Occ

variable {X : Type*} {T : X → X}

noncomputable def ind (D : Set X) : X → ℝ := D.indicator (fun _ => 1)

lemma ind_bounds (D : Set X) (x : X) : 0 ≤ ind D x ∧ ind D x ≤ 1 := by
  by_cases h : x ∈ D <;> simp [ind, h]

noncomputable def count (T : X → X) (D : Set X) (n : ℕ) (x : X) : ℝ :=
  birkhoffSum T (ind D) n (T x)

lemma count_step (D : Set X) (n : ℕ) (x : X) :
    count T D (n+1) x = count T D n x + ind D (T^[n] (T x)) := birkhoffSum_succ ..

lemma occ_count {X : Type} (T : X → X) (D : Set X) (n : ℕ) (x : X) :
    occ T D n x = count T D n x := by
  induction n with
  | zero => simp [occ, count, birkhoffSum]
  | succ n ih =>
    rw [count_step, ← ih, ← Function.iterate_succ_apply]
    exact Finset.sum_Icc_succ_top (by omega : 1 ≤ n+1) _

def event (T : X → X) (D : Set X) (t : ℝ) (n : ℕ) : Set X :=
  {x | t ≤ count T D n x}

lemma theta_eq {X : Type} [MeasurableSpace X] (μ : Measure X) (T : X → X)
    (D : Set X) (p : ℝ) (n : ℕ) : theta μ T D p n =
    sSup {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal p * μ D ≤ μ (D ∩ event T D t n)} := by
  simp only [theta, event, occ_count]

lemma count_bounds (D : Set X) (n : ℕ) (x : X) : 0 ≤ count T D n x ∧ count T D n x ≤ n := by
  induction n with
  | zero => simp [count, birkhoffSum]
  | succ n ih =>
    rw [count_step, Nat.cast_succ]
    obtain ⟨h₁,h₂⟩ := ind_bounds D (T^[n] (T x))
    constructor <;> linarith [ih.1, ih.2]

lemma count_mono (D : Set X) (x : X) : Monotone (fun n => count T D n x) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [count_step]
  exact le_add_of_nonneg_right (ind_bounds ..).1

lemma count_visits {D : Set X} {x : X} (hx : ∃ᶠ k in atTop, T^[k] x ∈ D) :
    ∀ m : ℕ, ∃ n, (m : ℝ) ≤ count T D n x := by
  intro m
  induction m with
  | zero => exact ⟨0, by simp [count, birkhoffSum]⟩
  | succ m ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨k, hk, hhit⟩ := frequently_atTop.mp hx (n+1)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hh : T^[j] (T x) ∈ D := by simpa only [Function.iterate_succ_apply] using hhit
    have hj := count_mono (T := T) D x (show n ≤ j by omega)
    refine ⟨j+1, ?_⟩
    rw [count_step, Nat.cast_succ]
    simp only [ind, indicator_of_mem hh]
    linarith

lemma count_shift (D : Set X) (n : ℕ) (x : X) : count T D n (T x) ≤ count T D n x + 1 := by
  have h := (birkhoffSum_succ T (ind D) n (T x)).symm.trans (birkhoffSum_succ' T (ind D) n (T x))
  change count T D n x + ind D (T^[n] (T x)) = ind D (T x) + count T D n (T x) at h
  linarith [(ind_bounds D (T x)).1, (ind_bounds D (T^[n] (T x))).2]

lemma clamp_shift {u v d : ℝ} (hd : 0 ≤ d) (h : u ≤ v + d) :
    max 0 (min 1 u) ≤ max 0 (min 1 v) + d := by
  apply max_le (add_nonneg (le_max_left ..) hd)
  rcases le_total 1 v with hv | hv
  · rw [min_eq_left hv]
    linarith [le_max_right (0 : ℝ) 1, min_le_left (1 : ℝ) u]
  · rw [min_eq_right hv]
    linarith [le_max_right (0 : ℝ) v, min_le_right (1 : ℝ) u]

noncomputable def peaks (T : X → X) (g : X → ℝ) : ℕ → X → ℝ
  | 0 => fun _ => 0
  | n+1 => fun x => max 0 (g x + peaks T g n (T x))

lemma peaks_nonneg (g : X → ℝ) (n : ℕ) (x : X) : 0 ≤ peaks T g n x := by
  cases n <;> simp [peaks]

lemma peaks_mono (g : X → ℝ) (n : ℕ) (x : X) : peaks T g n x ≤ peaks T g (n+1) x := by
  induction n generalizing x with
  | zero => exact peaks_nonneg g 1 x
  | succ n ih => exact max_le_max le_rfl (add_le_add_right (ih (T x)) _)

lemma sum_le_peaks (g : X → ℝ) (n : ℕ) (x : X) : birkhoffSum T g n x ≤ peaks T g n x := by
  induction n generalizing x with
  | zero => simp [birkhoffSum, peaks]
  | succ n ih => rw [birkhoffSum_succ', peaks]; exact (add_le_add_right (ih (T x)) _).trans (le_max_right ..)

def sweep (T : X → X) (D : Set X) : ℕ → Set X
  | 0 => D
  | n+1 => D ∪ T ⁻¹' sweep T D n

lemma sweep_mono (D : Set X) : Monotone (sweep T D) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact subset_union_left
  | succ n ih => exact union_subset_union_right D (preimage_mono ih)

lemma hit_sweep {D : Set X} {x : X} {n : ℕ} (hx : T^[n] x ∈ D) : x ∈ sweep T D n := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih =>
    right
    apply ih
    simpa only [Function.iterate_succ_apply] using hx

variable [MeasurableSpace X] {μ : Measure X}

lemma ind_meas {D : Set X} (hD : MeasurableSet D) : Measurable (ind D) := measurable_const.indicator hD

lemma ind_intg {D : Set X} (hD : MeasurableSet D) (hDf : μ D ≠ ⊤) : Integrable (ind D) μ :=
  (integrable_indicator_iff hD).2 (integrableOn_const hDf)

lemma int_ind {D : Set X} (hD : MeasurableSet D) : ∫ x, ind D x ∂μ = (μ D).toReal := by
  rw [ind, integral_indicator hD]
  simp [measureReal_def]

lemma int_comp (hT : MeasurePreserving T μ μ) {g : X → ℝ} (hg : Measurable g) :
    ∫ x, g (T x) ∂μ = ∫ x, g x ∂μ := by
  rw [← integral_map hT.measurable.aemeasurable hg.aestronglyMeasurable, hT.map_eq]

lemma sum_meas (hT : Measurable T) {g : X → ℝ} (hg : Measurable g) (n : ℕ) :
    Measurable (birkhoffSum T g n) := by
  induction n with
  | zero => change Measurable (fun _ : X => (0 : ℝ)); exact measurable_const
  | succ n ih =>
    rw [show birkhoffSum T g (n+1) = fun x => g x + birkhoffSum T g n (T x) from funext (birkhoffSum_succ' T g n)]
    exact hg.add (ih.comp hT)

lemma count_meas (hT : Measurable T) {D : Set X} (hD : MeasurableSet D) (n : ℕ) :
    Measurable (count T D n) := (sum_meas hT (ind_meas hD) n).comp hT

lemma event_meas (hT : Measurable T) {D : Set X} (hD : MeasurableSet D) (n : ℕ) (t : ℝ) :
    MeasurableSet (event T D t n) := measurableSet_le measurable_const (count_meas hT hD n)

lemma cover {D : Set X} (hDf : μ D ≠ ⊤) {E : ℕ → Set X} (hmono : Monotone E)
    (hcover : ∀ᵐ x ∂μ, x ∈ D → ∃ n, x ∈ E n) :
    Tendsto (fun n => (μ (D ∩ E n)).toReal) atTop (𝓝 (μ D).toReal) := by
  have heq : μ (⋃ n, D ∩ E n) = μ D := by
    apply measure_congr
    filter_upwards [hcover] with x hx
    apply propext
    change (x ∈ ⋃ n, D ∩ E n) ↔ x ∈ D
    simp only [mem_iUnion, mem_inter_iff]
    exact ⟨fun ⟨_, h, _⟩ => h, fun h => let ⟨n, hn⟩ := hx h; ⟨n,h,hn⟩⟩
  have ht := tendsto_measure_iUnion_atTop (μ := μ) (s := fun n => D ∩ E n)
    (fun i j hij => inter_subset_inter_right D (hmono hij))
  rw [heq] at ht
  exact (ENNReal.tendsto_toReal hDf).comp ht

lemma peaks_integrable (hT : MeasurePreserving T μ μ) {g : X → ℝ} (hg : Integrable g μ)
    (n : ℕ) : Integrable (peaks T g n) μ := by
  induction n with
  | zero => exact integrable_zero _ _ _
  | succ n ih =>
    exact Integrable.sup (integrable_zero _ _ _) (hg.add ((hT.integrable_comp ih.aestronglyMeasurable).2 ih))

lemma peaks_meas (hT : Measurable T) {g : X → ℝ} (hg : Measurable g) (n : ℕ) :
    Measurable (peaks T g n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact measurable_const.max (hg.add (ih.comp hT))

lemma peak_int (hT : MeasurePreserving T μ μ) {g : X → ℝ} (hg : Integrable g μ)
    (hgm : Measurable g) (n : ℕ) : 0 ≤ ∫ x, {x | 0 < peaks T g n x}.indicator g x ∂μ := by
  let E := {x | 0 < peaks T g n x}
  have hE : MeasurableSet E := measurableSet_lt measurable_const (peaks_meas hT.measurable hgm n)
  have hi := peaks_integrable hT hg n
  have hj := (hT.integrable_comp hi.aestronglyMeasurable).2 hi
  have hc : ∀ x, peaks T g n x ≤ E.indicator g x + peaks T g n (T x) := by
    intro x
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx]
      have h := peaks_mono (T := T) g n x
      change peaks T g n x ≤ max 0 (g x + peaks T g n (T x)) at h
      rcases le_max_iff.mp h with hh | hh
      · exact False.elim (not_le_of_gt hx hh)
      · exact hh
    · rw [Set.indicator_of_notMem hx, zero_add]
      exact (le_of_not_gt hx).trans (peaks_nonneg g n (T x))
  have h := integral_mono hi ((hg.indicator hE).add hj) hc
  change (∫ x, peaks T g n x ∂μ) ≤ ∫ x, E.indicator g x + (peaks T g n ∘ T) x ∂μ at h
  rw [integral_add (hg.indicator hE) hj] at h
  simp only [Function.comp_apply, int_comp hT (peaks_meas hT.measurable hgm n)] at h
  change 0 ≤ ∫ x, E.indicator g x ∂μ
  linarith

lemma bounded_sums (he : Ergodic T μ) {g : X → ℝ} (hgm : Measurable g) (hg : Integrable g μ)
    (hneg : ∫ x, g x ∂μ < 0) : ∀ᵐ x ∂μ, BddAbove (range fun n => birkhoffSum T g n x) := by
  let S := {x | BddAbove (range fun n => birkhoffSum T g n x)}
  have hS : MeasurableSet S := measurableSet_bddAbove_range (sum_meas he.measurable hgm)
  have hinv : T ⁻¹' S = S := by
    ext x
    change BddAbove (range fun n => birkhoffSum T g n (T x)) ↔ BddAbove (range fun n => birkhoffSum T g n x)
    constructor
    · rintro ⟨K, hK⟩
      refine ⟨max 0 (g x + K), ?_⟩
      rintro _ ⟨n, rfl⟩
      change birkhoffSum T g n x ≤ _
      cases n with
      | zero => simp [birkhoffSum]
      | succ n => rw [birkhoffSum_succ']; exact (add_le_add_right (hK (mem_range_self n)) _).trans (le_max_right ..)
    · rintro ⟨K, hK⟩
      refine ⟨K - g x, ?_⟩
      rintro _ ⟨n, rfl⟩
      have h := hK (mem_range_self (n+1))
      change birkhoffSum T g (n+1) x ≤ K at h
      rw [birkhoffSum_succ'] at h
      change birkhoffSum T g n (T x) ≤ K - g x
      linarith
  rcases he.toPreErgodic.ae_mem_or_ae_notMem hS hinv with h | h
  · exact h
  exfalso
  let E (n : ℕ) := {x | 0 < peaks T g n x}
  have hE (n : ℕ) : MeasurableSet (E n) := measurableSet_lt measurable_const (peaks_meas he.measurable hgm n)
  have ht : Tendsto (fun n => ∫ x, (E n).indicator g x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖g x‖)
    · exact Eventually.of_forall fun n => (hgm.indicator (hE n)).aestronglyMeasurable
    · apply Eventually.of_forall
      intro n
      apply ae_of_all
      intro x
      by_cases hx : x ∈ E n <;> simp [hx]
    · exact hg.norm
    · filter_upwards [h] with x hx
      have hex : ∃ n, 0 < birkhoffSum T g n x := by
        by_contra! hn
        exact hx ⟨0, by rintro _ ⟨i, rfl⟩; exact hn i⟩
      obtain ⟨n, hn⟩ := hex
      have hm : Monotone (fun k => peaks T g k x) := monotone_nat_of_le_succ fun k => peaks_mono g k x
      apply tendsto_atTop_of_eventually_const (i₀ := n)
      intro i hi
      have hmem : x ∈ E i := (hn.trans_le (sum_le_peaks g n x)).trans_le (hm hi)
      exact Set.indicator_of_mem (s := E i) (a := x) hmem g
  exact (not_le_of_gt hneg) (le_of_tendsto_of_tendsto' tendsto_const_nhds ht
    (peak_int he.toMeasurePreserving hg hgm))

lemma sweep_meas (hT : Measurable T) {D : Set X} (hD : MeasurableSet D) (n : ℕ) :
    MeasurableSet (sweep T D n) := by
  induction n with
  | zero => exact hD
  | succ n ih => exact hD.union (hT ih)

lemma sweep_finite (hT : MeasurePreserving T μ μ) {D : Set X} (hD : MeasurableSet D)
    (hDf : μ D ≠ ⊤) (n : ℕ) : μ (sweep T D n) ≠ ⊤ := by
  induction n with
  | zero => exact hDf
  | succ n ih =>
    apply ne_top_of_le_ne_top _ (measure_union_le _ _)
    rw [hT.measure_preimage (sweep_meas hT.measurable hD n).nullMeasurableSet]
    exact ENNReal.add_ne_top.2 ⟨hDf, ih⟩

lemma cut (hT : MeasurePreserving T μ μ) (hcon : Conservative T μ)
    {D : Set X} (hD : MeasurableSet D) (hDf : μ D ≠ ⊤) {δ : ℝ} (hδ : 0 < δ) :
    ∃ U : Set X, MeasurableSet U ∧ D ⊆ U ∧ μ U ≠ ⊤ ∧
      μ (T ⁻¹' U \ U) ≠ ⊤ ∧ (μ (T ⁻¹' U \ U)).toReal < δ := by
  let P (n : ℕ) := T ⁻¹' sweep T D n
  have hlim := cover hDf (E := P) (fun i j hij => preimage_mono (sweep_mono D hij)) (by
    filter_upwards [hcon.ae_mem_imp_frequently_image_mem hD.nullMeasurableSet] with x hx hxD
    obtain ⟨k, hk, hhit⟩ := frequently_atTop.mp (hx hxD) 1
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact ⟨j, hit_sweep (by simpa only [Function.iterate_succ_apply] using hhit)⟩)
  obtain ⟨n, hn⟩ := ((tendsto_order.1 hlim).1 _ (show (μ D).toReal - δ < (μ D).toReal by linarith)).exists
  let U := sweep T D n
  have hU : MeasurableSet U := sweep_meas hT.measurable hD n
  have hUf : μ U ≠ ⊤ := sweep_finite hT hD hDf n
  have hDU : D ⊆ U := sweep_mono D (Nat.zero_le n)
  have hPm : MeasurableSet (P n) := hT.measurable hU
  have hp : μ (P n) = μ U := hT.measure_preimage hU.nullMeasurableSet
  have hPf : μ (P n) ≠ ⊤ := by rw [hp]; exact hUf
  refine ⟨U,hU,hDU,hUf,ne_top_of_le_ne_top hPf (measure_mono sdiff_subset),?_⟩
  have ha : P n \ U = P n \ (U ∩ P n) := by ext x; simp
  have hb : U \ P n = U \ (U ∩ P n) := by ext x; simp
  have hEq : μ.real (P n \ U) = μ.real (U \ P n) := by
    rw [ha, hb, measureReal_sdiff inter_subset_right (hU.inter hPm) hPf,
      measureReal_sdiff inter_subset_left (hU.inter hPm) hUf]
    simp only [measureReal_def, hp]
  have hc : U \ P n = D \ P n := by
    change sweep T D n \ P n = D \ P n
    cases n with
    | zero => rfl
    | succ n =>
      ext x
      have hh : x ∈ P n → x ∈ P (n+1) := by
        intro hx
        exact sweep_mono (T := T) D (Nat.le_succ n) (show T x ∈ sweep T D n from hx)
      change (x ∈ (D ∪ P n) \ P (n+1)) ↔ x ∈ D \ P (n+1)
      simp only [Set.mem_sdiff, mem_union]
      tauto
  change μ.real (P n \ U) < δ
  rw [hEq, hc, show D \ P n = D \ (D ∩ P n) by ext x; simp,
    measureReal_sdiff inter_subset_left (hD.inter hPm) hDf]
  change (μ D).toReal - (μ (D ∩ P n)).toReal < δ
  linarith

lemma potential (hT : MeasurePreserving T μ μ) (hcon : Conservative T μ) {D : Set X} {g : X → ℝ}
    (hD : MeasurableSet D) (hDf : μ D ≠ ⊤) (hgm : Measurable g) (hg : Integrable g μ)
    (hsupp : ∀ x ∉ D, g x = 0) (hb : ∀ᵐ x ∂μ, BddAbove (range fun n => birkhoffSum T g n x))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v e : X → ℝ, Measurable v ∧ Integrable v μ ∧ (∀ x, 0 ≤ v x) ∧
      Integrable e μ ∧ (∀ x, 0 ≤ e x) ∧ (∫ x, e x ∂μ) < ε ∧
      ∀ᵐ x ∂μ, g x ≤ v x - v (T x) + e x := by
  let H (x : X) := ⨆ n, birkhoffSum T g n x
  have hH : Measurable H := Measurable.iSup (sum_meas hT.measurable hgm)
  have hrec : ∀ᵐ x ∂μ, 0 ≤ H x ∧ 0 ≤ H (T x) ∧ g x + H (T x) ≤ H x := by
    filter_upwards [hb] with x hx
    have h₁ (n : ℕ) : birkhoffSum T g (n+1) x ≤ H x := le_ciSup hx (n+1)
    have hh (n : ℕ) : birkhoffSum T g n (T x) ≤ H x - g x := by
      have h := h₁ n
      rw [birkhoffSum_succ'] at h
      linarith
    have hb' : BddAbove (range fun n => birkhoffSum T g n (T x)) := ⟨_, by rintro _ ⟨n, rfl⟩; exact hh n⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa [birkhoffSum, H] using (le_ciSup hx 0)
    · simpa [birkhoffSum, H] using (le_ciSup hb' 0)
    · have h : H (T x) ≤ H x - g x := ciSup_le hh
      linarith
  let Q (n : ℕ) := {x | (n : ℝ) < H x}
  have hQ (n : ℕ) : MeasurableSet (Q n) := measurableSet_lt measurable_const hH
  have hlim : Tendsto (fun n => ∫ x, (Q n).indicator (fun x => ‖g x‖) x ∂μ) atTop (𝓝 0) := by
    have hl := tendsto_integral_filter_of_dominated_convergence (fun x => ‖g x‖)
      (f := fun _ => (0 : ℝ))
      (Eventually.of_forall fun n => (hgm.norm.indicator (hQ n)).aestronglyMeasurable)
      (Eventually.of_forall fun n => ae_of_all _ fun x => by
        by_cases hx : x ∈ Q n <;> simp [hx])
      hg.norm (ae_of_all _ fun x => by
        obtain ⟨k, hk⟩ := exists_nat_ge (H x)
        apply tendsto_atTop_of_eventually_const (i₀ := k)
        intro i hi
        have hn : x ∉ Q i := not_lt_of_ge (hk.trans (by exact_mod_cast hi))
        simp [hn])
    simpa only [integral_zero] using hl
  obtain ⟨n, hsmall⟩ := eventually_atTop.mp ((tendsto_order.1 hlim).2 _ (show 0 < ε/2 by linarith))
  let M : ℝ := ((n+1 : ℕ) : ℝ)
  have hM : 0 < M := by positivity
  have hsmall' := hsmall (n+1) (Nat.le_succ n)
  obtain ⟨U, hU, hDU, hUf, hVf, hVsmall⟩ := cut hT hcon hD hDf (δ := ε / 2 / M) (by positivity)
  let V := T ⁻¹' U \ U
  have hV : MeasurableSet V := (hT.measurable hU).diff hU
  let P (x : X) := max 0 (min M (H x))
  have hP : Measurable P := measurable_const.max (measurable_const.min hH)
  have hP0 (x : X) : 0 ≤ P x := le_max_left ..
  have hPM (x : X) : P x ≤ M := max_le hM.le (min_le_left ..)
  let v := U.indicator P
  let e₁ := (Q (n+1)).indicator (fun x => ‖g x‖)
  let e₂ := V.indicator (fun _ => M)
  have hvi : Integrable v μ := by
    have hdom := (integrable_indicator_iff hU).2 (integrableOn_const (C := M) hUf)
    apply hdom.mono' (hP.indicator hU).aestronglyMeasurable
    apply ae_of_all μ
    intro x
    by_cases hx : x ∈ U
    · simpa [v, hx, Real.norm_eq_abs, abs_of_nonneg (hP0 x)] using hPM x
    · simp [hx]
  have he₁ : Integrable e₁ μ := hg.norm.indicator (hQ _)
  have he₂ : Integrable e₂ μ := (integrable_indicator_iff hV).2 (integrableOn_const hVf)
  have ha (x : X) : 0 ≤ e₁ x := by by_cases hx : x ∈ Q (n+1) <;> simp [e₁, hx]
  have hi₂ : ∫ x, e₂ x ∂μ < ε/2 := by
    rw [show (∫ x, e₂ x ∂μ) = (μ V).toReal * M by
      rw [integral_indicator hV]; simp [measureReal_def, smul_eq_mul]]
    exact (lt_div_iff₀ hM).1 hVsmall
  refine ⟨v, fun x => e₁ x + e₂ x, hP.indicator hU, hvi, ?_, he₁.add he₂, ?_, ?_, ?_⟩
  · intro x; by_cases hx : x ∈ U <;> simp [v, hx, hP0]
  · intro x
    have hb : 0 ≤ e₂ x := by by_cases hx : x ∈ V <;> simp [e₂, hx, hM.le]
    exact add_nonneg (ha x) hb
  · rw [integral_add he₁ he₂]
    change (∫ x, e₁ x ∂μ) < ε/2 at hsmall'
    linarith
  · filter_upwards [hrec] with x hx
    have hloc : g x ≤ P x - P (T x) + e₁ x := by
      have hPxeq : P x = min M (H x) := max_eq_right (le_min hM.le hx.1)
      have hPy : P (T x) ≤ H (T x) := max_le hx.2.1 (min_le_right ..)
      by_cases h : M < H x
      · have hh : x ∈ Q (n+1) := h
        have hc : P x = M := by rw [hPxeq, min_eq_left h.le]
        simp only [e₁, indicator_of_mem hh, hc, Real.norm_eq_abs]
        linarith [hPM (T x), le_abs_self (g x)]
      · have hh : x ∉ Q (n+1) := h
        simp only [e₁, indicator_of_notMem hh, hPxeq, min_eq_right (le_of_not_gt h)]
        linarith [hx.2.2]
    by_cases hxU : x ∈ U <;> by_cases hyU : T x ∈ U
    · have hh : x ∉ V := fun h => h.2 hxU
      simpa [v, e₂, hxU, hyU, hh] using hloc
    · have hh : x ∉ V := fun h => h.2 hxU
      simp only [v, e₂, indicator_of_mem hxU, indicator_of_notMem hyU, indicator_of_notMem hh]
      linarith [hP0 (T x)]
    · have hh : x ∈ V := ⟨hyU, hxU⟩
      have hn : x ∉ D := fun h => hxU (hDU h)
      simp only [v, e₂, indicator_of_notMem hxU, indicator_of_mem hyU, indicator_of_mem hh, hsupp x hn]
      linarith [hPM (T x), ha x]
    · have hh : x ∉ V := fun h => hyU h.1
      have hn : x ∉ D := fun h => hxU (hDU h)
      simp only [v, e₂, indicator_of_notMem hxU, indicator_of_notMem hyU, indicator_of_notMem hh, hsupp x hn]
      linarith [ha x]

lemma transfer (hT : MeasurePreserving T μ μ) {A B : Set X}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAf : μ A ≠ ⊤) (hBf : μ B ≠ ⊤)
    {d ε : ℝ} (hd : 0 ≤ d) (hε : 0 < ε)
    {v e : X → ℝ} (hvm : Measurable v) (hvi : Integrable v μ) (hv0 : ∀ x, 0 ≤ v x)
    (hei : Integrable e μ) (he0 : ∀ x, 0 ≤ e x) (heε : (∫ x, e x ∂μ) < ε/2)
    (hineq : ∀ᵐ x ∂μ, d * ind B x - ind A x ≤ v x - v (T x) + e x) :
    ∃ W > (0 : ℝ), ∀ n t,
      d * (μ (B ∩ event T B t n)).toReal ≤
        (μ (A ∩ event T B (t-W) n)).toReal + ε := by
  let L := ∫ x, v x ∂μ
  have hL : 0 ≤ L := integral_nonneg hv0
  let W := (L+1)/(ε/2)
  have hW : 0 < W := div_pos (by linarith) (by positivity)
  refine ⟨W, hW, ?_⟩
  intro n t
  let E := event T B t n
  let F := event T B (t-W) n
  let r (x : X) := (count T B n x - (t-W))/W
  let φ (x : X) := max 0 (min 1 (r x))
  have hφ : Measurable φ := measurable_const.max (measurable_const.min
    (((count_meas hT.measurable hB n).sub measurable_const).div measurable_const))
  have hφ0 (x : X) : 0 ≤ φ x := le_max_left ..
  have hφ1 (x : X) : φ x ≤ 1 := max_le zero_le_one (min_le_left ..)
  have hφE {x : X} (hx : x ∈ E) : φ x = 1 := by
    change t ≤ count T B n x at hx
    have hr : 1 ≤ r x := (le_div_iff₀ hW).2 (by linarith)
    simp [φ, min_eq_left hr]
  have hφF {x : X} (hx : x ∉ F) : φ x = 0 := by
    change ¬ t-W ≤ count T B n x at hx
    have hr : r x ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [lt_of_not_ge hx]) hW.le
    exact max_eq_left ((min_le_right ..).trans hr)
  have hshift (x : X) : φ (T x) - φ x ≤ 1/W := by
    have hr : r (T x) ≤ r x + 1/W := by
      change (count T B n (T x)-(t-W))/W ≤ (count T B n x-(t-W))/W + 1/W
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith [count_shift (T := T) B n x]) hW.le
    linarith [clamp_shift (by positivity : 0 ≤ 1/W) hr]
  have hm {f : X → ℝ} (hf : Integrable f μ) : Integrable (fun x => φ x * f x) μ :=
    hf.bdd_mul (c := 1) hφ.aestronglyMeasurable (ae_of_all _ fun x => by
      simpa [Real.norm_eq_abs, abs_of_nonneg (hφ0 x)] using hφ1 x)
  have hvi' := (hT.integrable_comp hvi.aestronglyMeasurable).2 hvi
  have hgB := hm (ind_intg hB hBf)
  have hgA := hm (ind_intg hA hAf)
  have hcomp := int_comp hT (hφ.mul hvm)
  have hup := integral_mono_ae ((hgB.const_mul d).sub hgA) (((hm hvi).sub (hm hvi')).add (hm hei)) (by
    filter_upwards [hineq] with x hx
    have h := mul_le_mul_of_nonneg_left hx (hφ0 x)
    change d * (φ x * ind B x) - φ x * ind A x ≤
      (φ x * v x - φ x * v (T x)) + φ x * e x
    linarith)
  change (∫ x, d * (φ x * ind B x) - φ x * ind A x ∂μ) ≤
    ∫ x, ((fun y => φ y * v y) - fun y => φ y * (v ∘ T) y) x + φ x * e x ∂μ at hup
  rw [integral_sub (hgB.const_mul d) hgA, integral_const_mul,
    integral_add ((hm hvi).sub (hm hvi')) (hm hei)] at hup
  have hs := integral_sub (hm hvi) (hm hvi')
  change (∫ x, ((fun y => φ y * v y) - fun y => φ y * (v ∘ T) y) x ∂μ) = _ at hs
  rw [hs] at hup
  simp only [Function.comp_apply] at hup
  have hj := integral_mono (hm hei) hei (fun x => by
    exact (mul_le_mul_of_nonneg_right (hφ1 x) (he0 x)).trans_eq (one_mul _))
  have hk : (∫ x, φ x * v x ∂μ) - (∫ x, φ x * v (T x) ∂μ) ≤ (1/W)*L := by
    change (∫ x, (φ * v) x ∂μ) - _ ≤ (1/W) * (∫ x, v x ∂μ)
    rw [← hcomp]
    have hh := (hT.integrable_comp (hm hvi).aestronglyMeasurable).2 (hm hvi)
    have hh' := integral_sub hh (hm hvi')
    change (∫ x, φ (T x) * v (T x) - φ x * v (T x) ∂μ) =
      (∫ x, (φ * v) (T x) ∂μ) - (∫ x, φ x * v (T x) ∂μ) at hh'
    rw [← hh', ← int_comp hT hvm, ← integral_const_mul]
    apply integral_mono (hh.sub (hm hvi')) (hvi'.const_mul (1/W))
    intro x
    change φ (T x)*v (T x) - φ x*v (T x) ≤ (1/W)*v (T x)
    nlinarith [mul_le_mul_of_nonneg_right (hshift x) (hv0 (T x))]
  have hWε : (1/W)*L ≤ ε/2 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hW]
    dsimp [W]
    rw [mul_comm (ε/2), div_mul_cancel₀ _ (by positivity : ε/2 ≠ 0)]
    linarith
  have hBE := hB.inter (event_meas hT.measurable hB n t)
  have hAF := hA.inter (event_meas hT.measurable hB n (t-W))
  have hlow := integral_mono (ind_intg hBE (ne_top_of_le_ne_top hBf (measure_mono inter_subset_left))) hgB (fun x => by
    change ind (B ∩ E) x ≤ φ x * ind B x
    by_cases hx : x ∈ B ∩ E
    · simp [ind, hx, hx.1, hφE hx.2]
    · simp only [ind, indicator_of_notMem hx]
      exact mul_nonneg (hφ0 x) (ind_bounds B x).1)
  have hhigh := integral_mono hgA (ind_intg hAF (ne_top_of_le_ne_top hAf (measure_mono inter_subset_left))) (fun x => by
    change φ x * ind A x ≤ ind (A ∩ F) x
    by_cases hxa : x ∈ A
    · by_cases hxf : x ∈ F
      · have hh : x ∈ A ∩ F := ⟨hxa,hxf⟩
        simpa [ind, hh, hxa] using hφ1 x
      · have hh : x ∉ A ∩ F := fun h => hxf h.2
        simp [ind, hh, hφF hxf]
    · simpa [ind, hxa] using (ind_bounds (A ∩ F) x).1)
  rw [int_ind hBE] at hlow
  rw [int_ind hAF] at hhigh
  linarith [mul_le_mul_of_nonneg_left hlow hd]

lemma mass_iff {C E : Set X} (hCf : μ C ≠ ⊤) {p : ℝ} (hp : 0 ≤ p) :
    ENNReal.ofReal p * μ C ≤ μ (C ∩ E) ↔ p * (μ C).toReal ≤ (μ (C ∩ E)).toReal := by
  have hf := ne_top_of_le_ne_top hCf (measure_mono (μ := μ) (inter_subset_left : C ∩ E ⊆ C))
  rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ENNReal.ofReal_mul hp,
    ENNReal.ofReal_toReal hCf, ENNReal.ofReal_toReal hf]

lemma quant_bdd {C : Set X} (hC0 : μ C ≠ 0) (hCf : μ C ≠ ⊤)
    {p : ℝ} (hp : 0 < p) (n : ℕ) : BddAbove {t : ℝ | 0 ≤ t ∧
      ENNReal.ofReal p * μ C ≤ μ (C ∩ event T C t n)} := by
  refine ⟨n, ?_⟩
  rintro t ⟨ht, hc⟩
  by_contra! hn
  have hz : event T C t n = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.2
    intro x hx
    exact hn.not_ge ((show t ≤ count T C n x from hx).trans (count_bounds C n x).2)
  rw [hz, mass_iff hCf hp.le, inter_empty, measure_empty, ENNReal.toReal_zero] at hc
  exact (mul_pos hp (ENNReal.toReal_pos hC0 hCf)).not_ge hc

lemma quant_zero {C : Set X} (hCf : μ C ≠ ⊤)
    {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    (0 : ℝ) ∈ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal p * μ C ≤ μ (C ∩ event T C t n)} := by
  refine ⟨le_rfl, ?_⟩
  have hz : event T C 0 n = univ := eq_univ_of_forall fun x => (count_bounds C n x).1
  rw [hz, mass_iff hCf hp, inter_univ]
  simpa using mul_le_mul_of_nonneg_right hp1 (ENNReal.toReal_nonneg (a := μ C))

lemma quant_large {X : Type} [MeasurableSpace X] {μ : Measure X} {T : X → X}
    (hr : Conservative T μ) {C : Set X}
    (hC : MeasurableSet C) (hC0 : μ C ≠ 0) (hCf : μ C ≠ ⊤)
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᶠ n : ℕ in atTop, t ≤ theta μ T C p n := by
  have hc := cover hCf (E := fun n => event T C t n)
    (fun i j hij x hx => (show t ≤ count T C i x from hx).trans (count_mono C x hij)) (by
      filter_upwards [hr.ae_mem_imp_frequently_image_mem hC.nullMeasurableSet] with x hx hxC
      obtain ⟨m, hm⟩ := exists_nat_ge t
      obtain ⟨n, hn⟩ := count_visits (hx hxC) m
      exact ⟨n, hm.trans hn⟩)
  have hh : p * (μ C).toReal < (μ C).toReal := by
    simpa using mul_lt_mul_of_pos_right hp1 (ENNReal.toReal_pos hC0 hCf)
  filter_upwards [(tendsto_order.1 hc).1 _ hh] with n hn
  rw [theta_eq]
  apply le_csSup (quant_bdd (T := T) hC0 hCf hp n)
  exact ⟨ht, (mass_iff hCf hp.le).2 hn.le⟩

lemma good_set (hT : Measurable T) {A : Set X} (hA : MeasurableSet A) (hAf : μ A ≠ ⊤)
    {g : X → ℝ} (hgm : Measurable g)
    (hb : ∀ᵐ x ∂μ, BddAbove (range fun n => birkhoffSum T g n (T x))) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∃ G : Set X, μ.real (A \ G) < ε ∧
      ∀ x ∈ G, ∀ n, birkhoffSum T g n (T x) ≤ K := by
  let E (k : ℕ) := {x | ∀ n, birkhoffSum T g n (T x) ≤ (k : ℝ)}
  have hE k : MeasurableSet (E k) := by
    rw [show E k = ⋂ n, {x | birkhoffSum T g n (T x) ≤ (k : ℝ)} by ext x; simp [E]]
    exact MeasurableSet.iInter fun n => measurableSet_le ((sum_meas hT hgm n).comp hT) measurable_const
  have hc := cover hAf (E := E) (fun i j hij x hx n => (hx n).trans (by exact_mod_cast hij)) (by
    filter_upwards [hb] with x hx _
    obtain ⟨M, hM⟩ := hx
    obtain ⟨k, hk⟩ := exists_nat_ge M
    exact ⟨k, fun n => (hM (mem_range_self n)).trans hk⟩)
  obtain ⟨k, hk⟩ := ((tendsto_order.1 hc).1 _ (show (μ A).toReal - ε < (μ A).toReal by linarith)).exists
  refine ⟨k, E k, ?_, fun x hx => hx⟩
  rw [show A \ E k = A \ (A ∩ E k) by ext x; simp,
    measureReal_sdiff inter_subset_left (hA.inter (hE k)) hAf]
  change (μ A).toReal - (μ (A ∩ E k)).toReal < ε
  linarith

end OMA.Occ

open OMA.Occ

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_483648.main := by
  intro X inst μ T he hr A B hA hB hA0 hAf hB0 hBf α β hα hαβ hβ q hq
  have hT := he.toMeasurePreserving
  have hcon : Conservative T μ := by
    refine ⟨hT.quasiMeasurePreserving, ?_⟩
    intro C hC hC0
    obtain ⟨k, hk, hp⟩ := hr C hC (pos_iff_ne_zero.2 hC0)
    obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero hp.ne'
    exact ⟨x, hx.1, k, by omega, hx.2⟩
  let a := (μ A).toReal
  let b := (μ B).toReal
  have ha : 0 < a := ENNReal.toReal_pos hA0.ne' hAf.ne
  have hb : 0 < b := ENNReal.toReal_pos hB0.ne' hBf.ne
  have hβ0 : 0 < β := hα.trans hαβ
  have hq' : q < a/b := hq
  have hsmall : α*a/(β*b) < a/b := by
    apply (div_lt_iff₀ (mul_pos hβ0 hb)).2
    calc
      α*a < β*a := mul_lt_mul_of_pos_right hαβ ha
      _ = a/b * (β*b) := by field_simp
  obtain ⟨c,hc₁,hc₂⟩ := exists_between (max_lt hq' hsmall)
  have hcq : q < c := (le_max_left ..).trans_lt hc₁
  have hca : α*a < c*(β*b) := (div_lt_iff₀ (mul_pos hβ0 hb)).1 ((le_max_right ..).trans_lt hc₁)
  have hc0 : 0 < c := (div_pos (mul_pos hα ha) (mul_pos hβ0 hb)).trans ((le_max_right ..).trans_lt hc₁)
  let g (x : X) := c * ind B x - ind A x
  have hgB := ind_intg hB hBf.ne
  have hgA := ind_intg hA hAf.ne
  have hgm : Measurable g := (measurable_const.mul (ind_meas hB)).sub (ind_meas hA)
  have hg : Integrable g μ := (hgB.const_mul c).sub hgA
  have hgneg : ∫ x, g x ∂μ < 0 := by
    change (∫ x, c * ind B x - ind A x ∂μ) < 0
    rw [integral_sub (hgB.const_mul c) hgA, integral_const_mul, int_ind hA, int_ind hB]
    exact sub_neg.mpr ((lt_div_iff₀ hb).1 hc₂)
  have hbd := bounded_sums he hgm hg hgneg
  let ε := (c*(β*b)-α*a)/3
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hDf : μ (A ∪ B) ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hAf.ne,hBf.ne⟩) (measure_union_le A B)
  have hsupp : ∀ x ∉ A ∪ B, g x = 0 := by
    intro x hx
    have h₁ : x ∉ A := fun h => hx (Or.inl h)
    have h₂ : x ∉ B := fun h => hx (Or.inr h)
    simp [g, ind, h₁,h₂]
  obtain ⟨v,e,hvm,hvi,hv,hei,he0,heε,hi⟩ :=
    potential hT hcon (hA.union hB) hDf hgm hg hsupp hbd (ε := ε/2) (by positivity)
  obtain ⟨W,hW,htransfer⟩ := transfer hT hA hB hAf.ne hBf.ne hc0.le hε hvm hvi hv hei he0 heε hi
  obtain ⟨K,G,hG,hKg⟩ := good_set he.measurable hA hAf.ne hgm (hT.quasiMeasurePreserving.ae hbd) hε
  have hsum (n : ℕ) (x : X) : birkhoffSum T g n (T x) = c*count T B n x - count T A n x := by
    simp only [birkhoffSum, count, g, Finset.sum_sub_distrib, Finset.mul_sum]
  have hcompare (n : ℕ) : c * theta μ T B β n ≤ theta μ T A α n + (K : ℝ) + c*W := by
    have hzero : 0 ≤ theta μ T A α n := by
      rw [theta_eq]
      exact le_csSup (quant_bdd (T := T) hA0.ne' hAf.ne hα n)
        (quant_zero hAf.ne hα.le (hαβ.trans hβ).le n)
    have hs : theta μ T B β n ≤ (theta μ T A α n + (K : ℝ) + c*W)/c := by
      rw [theta_eq μ T B β n]
      apply csSup_le ⟨0, quant_zero (T := T) hBf.ne hβ0.le hβ.le n⟩
      rintro t ⟨ht,htp⟩
      apply (le_div_iff₀ hc0).2
      let u := c*(t-W)-(K : ℝ)
      suffices u ≤ theta μ T A α n by dsimp [u] at this; linarith
      by_cases hu : 0 ≤ u
      · rw [theta_eq]
        apply le_csSup (quant_bdd (T := T) hA0.ne' hAf.ne hα n)
        refine ⟨hu, (mass_iff hAf.ne hα.le).2 ?_⟩
        have hBt := (mass_iff hBf.ne hβ0.le).1 htp
        have hlow := (mul_le_mul_of_nonneg_left hBt hc0.le).trans (htransfer n t)
        let E := event T B (t-W) n
        let F := event T A u n
        have hsub : A ∩ E ⊆ (A ∩ F) ∪ (A \ G) := by
          intro x hx
          by_cases hxG : x ∈ G
          · left
            refine ⟨hx.1, ?_⟩
            have hk := hKg x hxG n
            rw [hsum] at hk
            have h := mul_le_mul_of_nonneg_left (show t-W ≤ count T B n x from hx.2) hc0.le
            change u ≤ count T A n x
            dsimp [u]
            linarith
          · exact Or.inr ⟨hx.1,hxG⟩
        have hfin : μ ((A ∩ F) ∪ (A \ G)) ≠ ⊤ :=
          ne_top_of_le_ne_top hAf.ne (measure_mono (union_subset inter_subset_left sdiff_subset))
        have hhigh := (measureReal_mono hsub hfin).trans (measureReal_union_le (μ := μ) (A ∩ F) (A \ G))
        change (μ (A ∩ E)).toReal ≤ (μ (A ∩ F)).toReal + μ.real (A \ G) at hhigh
        change c*(β*b) ≤ (μ (A ∩ E)).toReal + ε at hlow
        change α*a ≤ (μ (A ∩ F)).toReal
        dsimp [ε] at hlow hG
        linarith
      · exact (le_of_not_ge hu).trans hzero
    have hh := (le_div_iff₀ hc0).1 hs
    linarith
  let C := (K : ℝ) + c*W
  have hC : 0 ≤ C := add_nonneg (Nat.cast_nonneg _) (mul_nonneg hc0.le hW.le)
  let M := C/(c-q) + 1
  have hgap : 0 < c-q := sub_pos.2 hcq
  have hM : 0 < M := by dsimp [M]; positivity
  filter_upwards [quant_large hcon hB hB0.ne' hBf.ne hβ0 hβ hM.le] with n hn
  have hp : 0 < theta μ T B β n := hM.trans_le hn
  apply (le_div_iff₀ hp).2
  have hMC : C ≤ (c-q)*M := by
    rw [mul_comm]
    apply (div_le_iff₀ hgap).1
    dsimp [M]
    linarith
  have hh := hMC.trans (mul_le_mul_of_nonneg_left hn hgap.le)
  have h := hcompare n
  dsimp [C] at hh
  linarith