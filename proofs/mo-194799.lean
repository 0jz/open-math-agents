import OMAStatements.S_mo_194799

open Set Filter InnerProductSpace
open scoped Topology BigOperators InnerProductSpace ENNReal

namespace OMA
open S_mo_194799

lemma thinReal (μ : Set ℕ → ℝ) (C δ : ℝ) (hδ : 0 < δ)
    (hb : ∀ A, |μ A| ≤ C)
    (ha : ∀ A B, Disjoint A B → μ (A ∪ B) = μ A + μ B)
    (R : Set ℕ) (hR : R.Infinite) :
    ∃ T ⊆ R, T.Infinite ∧ ∀ A ⊆ T, |μ A| < δ := by
  classical
  let f : ℕ → ℕ := fun i => (hR.natEmbedding R i).val
  have hf : Function.Injective f := Subtype.val_injective.comp (hR.natEmbedding R).injective
  let B (i : ℕ) : Set ℕ := range (fun j => f (Nat.pair i j))
  have hBij : Function.Injective fun p : ℕ × ℕ => Nat.pair p.1 p.2 := Nat.pairEquiv.injective
  have hBR (i : ℕ) : B i ⊆ R := by rintro _ ⟨j, rfl⟩; exact (hR.natEmbedding R _).property
  have hBI (i : ℕ) : (B i).Infinite := by
    apply infinite_range_of_injective
    intro a b hab
    have h : Nat.pair i a = Nat.pair i b := hf hab
    have h' : (i,a) = (i,b) := hBij h
    exact congrArg Prod.snd h'
  have hBD : Pairwise (fun i j => Disjoint (B i) (B j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨b, hab⟩
    have h : Nat.pair i a = Nat.pair j b := hf hab.symm
    have h' : (i,a) = (j,b) := hBij h
    exact hij (congrArg Prod.fst h')
  by_contra! h
  choose A hAB hA using fun i => h (B i) (hBR i) (hBI i)
  have hAD : Pairwise (fun i j => Disjoint (A i) (A j)) :=
    fun _ _ hij => (hBD hij).mono (hAB _) (hAB _)
  have hsum (s : Finset ℕ) : μ (⋃ i ∈ s, A i) = ∑ i ∈ s, μ (A i) := by
    induction s using Finset.induction_on with
    | empty =>
      have hz := ha ∅ ∅ (by simp)
      simp at hz
      simp [hz]
    | insert i s hi ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert hi, ha, ih]
      simp only [Set.disjoint_iUnion_right]
      exact fun j hj => hAD (ne_of_mem_of_not_mem hj hi).symm
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * C / δ)
  let s := Finset.range n
  let p := s.filter fun i => 0 ≤ μ (A i)
  let q := s.filter fun i => μ (A i) < 0
  have hp : (∑ i ∈ p, μ (A i)) ≤ C := by rw [← hsum]; exact (abs_le.mp (hb _)).2
  have hq : -(∑ i ∈ q, μ (A i)) ≤ C := by rw [← hsum]; linarith [(abs_le.mp (hb (⋃ i ∈ q, A i))).1]
  have hl : n * δ ≤ ∑ i ∈ s, |μ (A i)| := by
    simpa [s] using Finset.sum_le_sum (s := s) (f := fun _ => δ) (g := fun i => |μ (A i)|) (fun i _ => hA i)
  have he : (∑ i ∈ s, |μ (A i)|) = (∑ i ∈ p, μ (A i)) - (∑ i ∈ q, μ (A i)) := by
    rw [← Finset.sum_filter_add_sum_filter_not s (fun i => 0 ≤ μ (A i))]
    have hh : (∑ i ∈ p, |μ (A i)|) = ∑ i ∈ p, μ (A i) :=
      Finset.sum_congr rfl fun i hi => abs_of_nonneg ((Finset.mem_filter.mp hi).2)
    rw [hh]
    have hq' : s.filter (fun i => ¬0 ≤ μ (A i)) = q := by simp [q]
    rw [hq', sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i hi => abs_of_neg ((Finset.mem_filter.mp hi).2)
  have := (div_lt_iff₀ hδ).mp hn
  linarith

lemma phillipsCore (μ : ℕ → Set ℕ → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (ha : ∀ n A B, Disjoint A B → μ n (A ∪ B) = μ n A + μ n B)
    (ht : ∀ A, Tendsto (fun n => μ n A) atTop (𝓝 0))
    (hthin : ∀ n (R : Set ℕ), R.Infinite → ∃ T ⊆ R, T.Infinite ∧ ∀ A ⊆ T, |μ n A| < δ)
    (hd : ∀ n, 3 * δ ≤ μ n {n}) : False := by
  classical
  have step (P : Finset ℕ) (R : Set ℕ) (hR : R.Infinite) :
      ∃ n ∈ R, ∃ T ⊆ R \ {n}, T.Infinite ∧ |μ n (P : Set ℕ)| < δ ∧
        ∀ A ⊆ T, |μ n A| < δ := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 (ht P) δ hδ)
    obtain ⟨n, hn, hge⟩ := hR.exists_gt N
    obtain ⟨T, hT, hTi, hTs⟩ := hthin n (R \ {n}) (hR.sdiff (finite_singleton n))
    exact ⟨n, hn, T, hT, hTi, by simpa [Real.dist_eq] using hN n hge.le, hTs⟩
  choose pick hp next hn hi hsmall htail using step
  let S := Finset ℕ × {R : Set ℕ // R.Infinite}
  let states : ℕ → S := fun k => Nat.rec (⟨∅, ⟨univ, infinite_univ⟩⟩ : S)
    (fun _ p => (insert (pick p.1 p.2 p.2.property) p.1,
      ⟨next p.1 p.2 p.2.property, hi p.1 p.2 p.2.property⟩)) k
  let P (k : ℕ) := (states k).1
  let R (k : ℕ) : Set ℕ := (states k).2
  let n (k : ℕ) := pick (P k) (R k) (states k).2.property
  have hP (k : ℕ) : P (k + 1) = insert (n k) (P k) := rfl
  have hR (k : ℕ) : R (k + 1) ⊆ R k \ {n k} := hn _ _ _
  have hnR (k : ℕ) : n k ∈ R k := hp _ _ _
  have hRA : Antitone R := antitone_nat_of_succ_le fun k => (hR k).trans sdiff_subset
  have hnj {i j : ℕ} (hij : i < j) : n j ≠ n i :=
    fun e => (hR i (hRA (by omega : i + 1 ≤ j) (hnR j))).2 (by simpa using e)
  have hprefix (k : ℕ) : (P k : Set ℕ) = n '' Iio k := by
    induction k with
    | zero => simp [P, states]
    | succ k ih =>
      rw [hP, Finset.coe_insert, ih]
      ext x
      simp only [mem_insert_iff, mem_image, mem_Iio]
      constructor
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · exact ⟨k, by omega, rfl⟩
        · exact ⟨i, by omega, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        by_cases hik : i = k
        · simp [hik]
        · exact Or.inr ⟨i, by omega, rfl⟩
  let T (k : ℕ) := n '' Ioi k
  have hTs (k : ℕ) : T k ⊆ R (k + 1) := by
    rintro _ ⟨i, hi, rfl⟩
    exact hRA (Nat.succ_le_of_lt hi) (hnR i)
  have hd1 (k : ℕ) : Disjoint (P k : Set ℕ) {n k} := by
    rw [hprefix, Set.disjoint_left]
    rintro x ⟨i, hi, rfl⟩ hx
    exact hnj hi (mem_singleton_iff.mp hx).symm
  have hd2 (k : ℕ) : Disjoint ((P k : Set ℕ) ∪ {n k}) (T k) := by
    rw [hprefix, Set.disjoint_left]
    rintro x hx ⟨i, hi, rfl⟩
    rcases hx with (⟨j, hj, he⟩ | hj)
    · exact hnj (lt_trans hj hi) he.symm
    · exact hnj hi (mem_singleton_iff.mp hj)
  have hdecomp (k : ℕ) : range n = ((P k : Set ℕ) ∪ {n k}) ∪ T k := by
    rw [hprefix]
    ext x
    simp only [mem_range, mem_union, mem_image, mem_Iio, mem_Ioi, mem_singleton_iff, T]
    constructor
    · rintro ⟨i, rfl⟩
      rcases lt_trichotomy i k with h | rfl | h
      · exact Or.inl (Or.inl ⟨i, h, rfl⟩)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨i, h, rfl⟩
    · rintro ((⟨i, _, rfl⟩ | rfl) | ⟨i, _, rfl⟩)
      · exact ⟨i, rfl⟩
      · exact ⟨k, rfl⟩
      · exact ⟨i, rfl⟩
  have hlarge (k : ℕ) : δ < μ (n k) (range n) := by
    rw [hdecomp k, ha _ _ _ (hd2 k), ha _ _ _ (hd1 k)]
    have h1 : |μ (n k) (P k : Set ℕ)| < δ := hsmall _ _ _
    have h2 : |μ (n k) (T k)| < δ := htail _ _ _ _ (hTs k)
    linarith [(abs_lt.mp h1).1, (abs_lt.mp h2).1, hd (n k)]
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 (ht (range n)) δ hδ)
  have hinj : Function.Injective n := by
    intro i j e
    rcases lt_trichotomy i j with h | h | h
    · exact False.elim (hnj h e.symm)
    · exact h
    · exact False.elim (hnj h e)
  obtain ⟨m, ⟨k, rfl⟩, hm⟩ := (infinite_range_of_injective hinj).exists_gt N
  have hh : |μ (n k) (range n)| < δ := by simpa [Real.dist_eq] using hN _ hm.le
  linarith [(abs_lt.mp hh).2, hlarge k]

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma noncompactSeq (S : H →L[ℂ] H) (hS : ¬ IsCompactOperator S) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ x : ℕ → H, Orthonormal ℂ x ∧ ∀ n, ε < ‖S (x n)‖ := by
  classical
  have hcl : S ∉ closure {T : H →L[ℂ] H | IsCompactOperator T} := by
    rw [isClosed_setOf_isCompactOperator.closure_eq]
    exact hS
  rw [Metric.mem_closure_iff] at hcl
  push Not at hcl
  obtain ⟨ε, hε, hεS⟩ := hcl
  let d := ε / 2
  have hd : 0 < d := by dsimp [d]; positivity
  have step (P : Finset H) : ∃ u : H, ‖u‖ = 1 ∧ d < ‖S u‖ ∧ ∀ v ∈ P, ⟪v, u⟫_ℂ = 0 := by
    let W := Submodule.span ℂ (P : Set H)
    letI : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ P.finite_toSet
    let T := (S.comp W.subtypeL).comp W.orthogonalProjectionOnto
    have hT : IsCompactOperator T :=
      (isCompactOperator_of_locallyCompactSpace_rng (S.comp W.subtypeL)).comp_clm _
    have hnorm : ε ≤ ‖S - T‖ := by simpa [dist_eq_norm] using hεS T hT
    have hr : ¬ ∀ z : H, ‖(S - T) z‖ ≤ d * ‖z‖ := by
      intro h
      have h' := ContinuousLinearMap.opNorm_le_bound (S - T) hd.le h
      dsimp [d] at h'
      linarith
    push Not at hr
    obtain ⟨z, hz⟩ := hr
    let w := Wᗮ.starProjection z
    have hww : w = z - W.starProjection z := by simp [w]
    have hSw : S w = (S - T) z := by rw [hww, map_sub]; rfl
    have hw : w ≠ 0 := by
      intro h
      rw [← hSw, h, map_zero, norm_zero] at hz
      exact (not_lt_of_ge (mul_nonneg hd.le (norm_nonneg z))) hz
    have hwn := norm_pos_iff.mpr hw
    have hle : ‖w‖ ≤ ‖z‖ := Submodule.norm_starProjection_apply_le _ _
    let u := ((‖w‖⁻¹ : ℝ) : ℂ) • w
    refine ⟨u, ?_, ?_, ?_⟩
    · simp [u, norm_smul, inv_mul_cancel₀ hwn.ne']
    · have hh : d * ‖w‖ < ‖S w‖ := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle hd.le) (hSw ▸ hz)
      simpa [u, norm_smul, abs_of_pos hwn, inv_mul_eq_div] using (lt_div_iff₀ hwn).mpr hh
    · intro v hv
      have hmem : w ∈ Wᗮ := hww ▸ Submodule.sub_starProjection_mem_orthogonal z
      have h := (W.mem_orthogonal w).mp hmem v (Submodule.subset_span hv)
      simp [u, h]
  choose pick hp hlarge horth using step
  let P : ℕ → Finset H := fun n => Nat.rec ∅ (fun _ s => insert (pick s) s) n
  let x (n : ℕ) := pick (P n)
  have hP (n : ℕ) : P (n + 1) = insert (x n) (P n) := rfl
  have hm : Monotone P := monotone_nat_of_le_succ fun n => by rw [hP]; exact Finset.subset_insert _ _
  have hlt {i j : ℕ} (h : i < j) : ⟪x i, x j⟫_ℂ = 0 := by
    apply horth (P j)
    exact hm (by omega : i + 1 ≤ j) (by rw [hP]; simp)
  refine ⟨d, hd, x, ⟨fun n => hp (P n), ?_⟩, fun n => hlarge (P n)⟩
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hlt h
  · rw [← inner_conj_symm, hlt h, map_zero]

lemma compactDecay (e : ℕ → H) (he : Orthonormal ℂ e) (K : H →L[ℂ] H)
    (hK : IsCompactOperator K) : Tendsto (fun n => ‖K (e n)‖) atTop (𝓝 0) := by
  have hw (v : H) : Tendsto (fun n => ⟪K (e n), v⟫_ℂ) atTop (𝓝 0) := by
    have hs := (he.inner_products_summable (K.adjoint v)).tendsto_atTop_zero
    rw [Metric.tendsto_nhds] at hs ⊢
    intro ε hε
    filter_upwards [hs (ε ^ 2) (by positivity)] with n hn
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at hn
    rw [dist_zero_right, ← K.adjoint_inner_right]
    nlinarith [norm_nonneg ⟪e n, K.adjoint v⟫_ℂ]
  by_contra h
  rw [Metric.tendsto_nhds] at h
  push Not at h
  obtain ⟨ε, hε, hf⟩ := h
  have hf' : ∃ᶠ n : ℕ in atTop, ε ≤ dist ‖K (e n)‖ 0 := by
    simpa only [Filter.Frequently, not_le] using hf
  obtain ⟨j, hj, hlarge⟩ := extraction_of_frequently_atTop hf'
  obtain ⟨A, hA, hAs⟩ := hK.image_closedBall_subset_compact (f := K.toLinearMap) 1
  obtain ⟨v, _, k, hk, hv⟩ := hA.tendsto_subseq (x := fun n => K (e (j n))) fun n =>
    hAs ⟨e (j n), by simp [Metric.mem_closedBall, he.norm_eq_one], rfl⟩
  have hl : Tendsto (fun n => ⟪K (e (j (k n))), v⟫_ℂ) atTop (𝓝 ⟪v, v⟫_ℂ) := hv.inner tendsto_const_nhds
  have hz := tendsto_nhds_unique hl ((hw v).comp (hj.tendsto_atTop.comp hk.tendsto_atTop))
  have hv0 : v = 0 := inner_self_eq_zero.mp hz
  have hlim := (continuous_norm.tendsto v).comp hv
  rw [hv0, norm_zero, Metric.tendsto_nhds] at hlim
  obtain ⟨n, hn⟩ := (hlim ε hε).exists
  exact (not_lt_of_ge (hlarge (k n))) hn

lemma seqOrth {v : ℕ → H} (hv : Orthonormal ℂ v) :
    OrthogonalFamily ℂ (fun _ : ℕ => ℂ) (fun n => LinearIsometry.toSpanSingleton ℂ H (hv.norm_eq_one n)) := by
  intro i j hij a b
  change ⟪a • v i, b • v j⟫_ℂ = 0
  simp [hv.inner_eq_zero hij]

noncomputable def seqIso {v : ℕ → H} (hv : Orthonormal ℂ v) : lp (fun _ : ℕ => ℂ) 2 →ₗᵢ[ℂ] H := (seqOrth hv).linearIsometry

lemma seqIso_single {v : ℕ → H} (hv : Orthonormal ℂ v) (i : ℕ) (a : ℂ) :
    seqIso hv (lp.single 2 i a) = a • v i := (seqOrth hv).linearIsometry_apply_single a

noncomputable abbrev Ltwo := lp (fun _ : ℕ => ℂ) 2

noncomputable def seqMask (A : Set ℕ) (z : Ltwo) : Ltwo := by
  classical
  have h : Memℓp (fun i : ℕ => z i) 2 := z.property
  refine ⟨A.indicator (fun i : ℕ => z i), Memℓp.mono' h ?_⟩
  intro i
  by_cases hi : i ∈ A <;> simp [hi]

@[simp] lemma seqMask_apply (A : Set ℕ) (z : Ltwo) (i : ℕ) :
    seqMask A z i = A.indicator (fun j : ℕ => z j) i := rfl

lemma seqMask_norm (A : Set ℕ) (z : Ltwo) : ‖seqMask A z‖ ≤ ‖z‖ := by
  apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
  intro i
  classical
  by_cases hi : i ∈ A <;> simp [hi]

noncomputable def seqMaskCLM (A : Set ℕ) : Ltwo →L[ℂ] Ltwo := by
  classical
  refine LinearMap.mkContinuous ⟨⟨seqMask A, ?_⟩, ?_⟩ 1 ?_
  · intro x y
    ext i
    by_cases hi : i ∈ A <;> simp [hi]
  · intro c x
    ext i
    by_cases hi : i ∈ A <;> simp [hi]
  · intro x
    simpa using seqMask_norm A x

set_option maxHeartbeats 1000000 in
lemma seqBlock (v e : ℕ → H) (hv : Orthonormal ℂ v) (he : Orthonormal ℂ e) :
    ∃ B : Set ℕ → H →L[ℂ] H, (∀ A, ‖B A‖ ≤ 1) ∧
      (∀ A D, Disjoint A D → B (A ∪ D) = B A + B D) ∧
      (∀ i, B {i} = rankOne ℂ (v i) (e i)) := by
  classical
  let V := (seqIso hv).toContinuousLinearMap
  let E := (seqIso he).toContinuousLinearMap
  refine ⟨fun A => V.comp ((seqMaskCLM A).comp E.adjoint), ?_, ?_, ?_⟩
  · intro A
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    have hn : ‖E.adjoint‖ ≤ 1 := by
      rw [LinearIsometryEquiv.norm_map]
      exact (seqIso he).norm_toContinuousLinearMap_le
    simp only [ContinuousLinearMap.comp_apply, one_mul]
    change ‖(seqIso hv) (seqMask A (E.adjoint x))‖ ≤ ‖x‖
    rw [LinearIsometry.norm_map]
    exact (seqMask_norm _ _).trans ((E.adjoint.le_opNorm x).trans (by nlinarith [norm_nonneg x]))
  · intro A D hd
    ext x : 1
    simp only [ContinuousLinearMap.comp_apply, add_apply, ← map_add]
    congr 1
    ext i
    change seqMask (A ∪ D) (E.adjoint x) i = seqMask A (E.adjoint x) i + seqMask D (E.adjoint x) i
    have h : i ∈ A → i ∈ D → False := fun hi => Set.disjoint_left.mp hd hi
    by_cases ha : i ∈ A <;> by_cases hD : i ∈ D <;> simp_all
  · intro i
    ext x : 1
    simp only [ContinuousLinearMap.comp_apply, rankOne_apply]
    change seqIso hv (seqMask {i} (E.adjoint x)) = _
    have hc : E.adjoint x i = ⟪e i, x⟫_ℂ := by
      have h := E.adjoint_inner_right (lp.single 2 i (1 : ℂ)) x
      rw [show E (lp.single 2 i (1 : ℂ)) = e i by simp [E, seqIso_single], lp.inner_single_left] at h
      simpa using h
    rw [show seqMask {i} (E.adjoint x) = lp.single 2 i ⟪e i, x⟫_ℂ by
      ext j
      by_cases h : j = i <;> simp [h, hc]]
    exact seqIso_single hv i _

lemma weakVector (p : Ultrafilter ℕ) (f : ℕ → H) (C : ℝ) (hb : ∀ n, ‖f n‖ ≤ C) :
    ∃ y : H, ‖y‖ ≤ C ∧ ∀ v : H, Tendsto (fun n => ⟪f n, v⟫_ℂ) p (𝓝 ⟪y, v⟫_ℂ) := by
  classical
  have hex (v : H) : ∃ z : ℂ, ‖z‖ ≤ C * ‖v‖ ∧ Tendsto (fun n => ⟪f n, v⟫_ℂ) p (𝓝 z) := by
    let g (n : ℕ) := ⟪f n, v⟫_ℂ
    have hmem (n : ℕ) : g n ∈ Metric.closedBall (0 : ℂ) (C * ‖v‖) := by
      simp only [Metric.mem_closedBall, dist_zero_right, g]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hb n) (norm_nonneg v))
    have he : (p.map g : Filter ℂ) ≤ 𝓟 (Metric.closedBall (0 : ℂ) (C * ‖v‖)) := by
      change Filter.map g (p : Filter ℕ) ≤ _
      rw [le_principal_iff]
      change ∀ᶠ n in (p : Filter ℕ), g n ∈ Metric.closedBall (0 : ℂ) (C * ‖v‖)
      exact Eventually.of_forall hmem
    obtain ⟨z, hz, hlim⟩ := (isCompact_closedBall (0 : ℂ) (C * ‖v‖)).ultrafilter_le_nhds (p.map g) he
    exact ⟨z, by simpa [Metric.mem_closedBall] using hz, hlim⟩
  choose z hz hl using hex
  let L : H →L[ℂ] ℂ := LinearMap.mkContinuous
    ⟨⟨z, fun v w => tendsto_nhds_unique (hl (v + w)) (by simpa only [inner_add_right] using (hl v).add (hl w))⟩,
      fun c v => tendsto_nhds_unique (hl (c • v)) (by simpa only [inner_smul_right, RingHom.id_apply, smul_eq_mul] using (tendsto_const_nhds (x := c)).mul (hl v))⟩ C hz
  let y := (toDual ℂ H).symm L
  have hL : toDual ℂ H y = L := (toDual ℂ H).apply_symm_apply L
  have hy (v : H) : ⟪y, v⟫_ℂ = z v := by
    rw [← toDual_apply_apply, hL]; rfl
  refine ⟨y, ?_, fun v => hy v ▸ hl v⟩
  rw [← (toDual ℂ H).norm_map y, hL]
  exact ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg (f 0)).trans (hb 0)) hz

lemma sameWeak (p : Ultrafilter ℕ) (f : ℕ → H) (v w : H)
    (hv : ∀ z : H, Tendsto (fun n => ⟪f n, z⟫_ℂ) p (𝓝 ⟪v, z⟫_ℂ))
    (hw : ∀ z : H, Tendsto (fun n => ⟪f n, z⟫_ℂ) p (𝓝 ⟪w, z⟫_ℂ)) : v = w := by
  apply ext_inner_right ℂ
  intro z
  exact tendsto_nhds_unique (hv z) (hw z)

lemma weakOperator (p : Ultrafilter ℕ) (K : ℕ → H →L[ℂ] H) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ n, ‖K n‖ ≤ C) : ∃ S : H →L[ℂ] H, ‖S‖ ≤ C ∧
    ∀ x z : H, Tendsto (fun n => ⟪K n x, z⟫_ℂ) p (𝓝 ⟪S x, z⟫_ℂ) := by
  classical
  have h (x : H) := weakVector p (fun n => K n x) (C * ‖x‖) fun n =>
    ((K n).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hb n) (norm_nonneg x))
  choose y hy hl using h
  let S : H →L[ℂ] H := LinearMap.mkContinuous
    ⟨⟨y, fun x x' => sameWeak p (fun n => K n (x + x')) _ _ (hl _) fun z => by
        simpa only [map_add, inner_add_left] using (hl x z).add (hl x' z)⟩,
      fun c x => sameWeak p (fun n => K n (c • x)) _ _ (hl _) fun z => by
        simpa only [map_smul, inner_smul_left, RingHom.id_apply] using
          (tendsto_const_nhds (x := (starRingEnd ℂ) c)).mul (hl x z)⟩ C hy
  exact ⟨S, ContinuousLinearMap.opNorm_le_bound S hC hy, hl⟩

set_option maxHeartbeats 1000000 in
lemma compactLimit (p : Ultrafilter ℕ) (hp : (p : Filter ℕ) ≤ atTop) (e : ℕ → H) (he : Orthonormal ℂ e)
    (F : (H →L[ℂ] H) →L[ℂ] ↥(compactOperators H)) (S : H →L[ℂ] H)
    (hl : ∀ x z : H, Tendsto (fun n => ⟪(F (rankOne ℂ x (e n))).val (e n), z⟫_ℂ) p (𝓝 ⟪S x, z⟫_ℂ)) :
    IsCompactOperator S := by
  classical
  by_contra hS
  obtain ⟨ε, hε, x, hx, hbig⟩ := noncompactSeq S hS
  let y (n : ℕ) := S (x n)
  let δ := ε ^ 2 / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have step (n m : ℕ) : ∃ k > m, 3 * δ ≤ (⟪(F (rankOne ℂ (x n) (e k))).val (e k), y n⟫_ℂ).re := by
    have hself : (⟪y n, y n⟫_ℂ).re = ‖y n‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    have hc : Tendsto (fun k => (⟪(F (rankOne ℂ (x n) (e k))).val (e k), y n⟫_ℂ).re) p (𝓝 (‖y n‖ ^ 2)) := by
      rw [← hself]
      exact (Complex.continuous_re.tendsto _).comp (hl (x n) (y n))
    have hlt : 3 * δ < ‖y n‖ ^ 2 := by
      have h := hbig n
      change ε < ‖y n‖ at h
      dsimp [δ]
      nlinarith [mul_pos (show 0 < ‖y n‖ - ε by linarith) (show 0 < ‖y n‖ + ε by positivity), sq_nonneg ε]
    have hh := (tendsto_order.1 hc).1 _ hlt
    have hm : ∀ᶠ k in (p : Filter ℕ), m < k := hp (eventually_gt_atTop m)
    obtain ⟨k, hk, hmk⟩ := (hh.and hm).exists
    exact ⟨k, hmk, hk.le⟩
  choose pick hgt hpick using step
  let j (n : ℕ) : ℕ := Nat.rec (pick 0 0) (fun k a => pick (k + 1) a) n
  have hj : StrictMono j := strictMono_nat_of_lt_succ fun n => hgt (n + 1) (j n)
  have hjbig (n : ℕ) : 3 * δ ≤ (⟪(F (rankOne ℂ (x n) (e (j n)))).val (e (j n)), y n⟫_ℂ).re := by
    cases n with
    | zero => exact hpick 0 0
    | succ n => exact hpick (n + 1) (j n)
  have hej := he.comp j hj.injective
  obtain ⟨B, hB, hBa, hBs⟩ := seqBlock x (e ∘ j) hx hej
  let μ (n : ℕ) (A : Set ℕ) := (⟪(F (B A)).val (e (j n)), y n⟫_ℂ).re
  have ha (n : ℕ) (A D : Set ℕ) (hd : Disjoint A D) : μ n (A ∪ D) = μ n A + μ n D := by
    dsimp only [μ]
    rw [hBa _ _ hd, map_add]
    change (⟪(F (B A)).val (e (j n)) + (F (B D)).val (e (j n)), y n⟫_ℂ).re = _
    rw [inner_add_left, Complex.add_re]
  have hy (n : ℕ) : ‖y n‖ ≤ ‖S‖ := by simpa [y, hx.norm_eq_one] using S.le_opNorm (x n)
  have hb (n : ℕ) (A : Set ℕ) : |μ n A| ≤ ‖(F (B A)).val (e (j n))‖ * ‖S‖ :=
    (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hy n) (norm_nonneg _)))
  have hb' (n : ℕ) (A : Set ℕ) : |μ n A| ≤ ‖F‖ * ‖S‖ := by
    refine (hb n A).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have h1 : ‖(F (B A)).val (e (j n))‖ ≤ ‖F (B A)‖ := by
      simpa [he.norm_eq_one] using (F (B A)).val.le_opNorm (e (j n))
    exact h1.trans ((F.le_opNorm (B A)).trans (by nlinarith [hB A, norm_nonneg F]))
  have ht (A : Set ℕ) : Tendsto (fun n => μ n A) atTop (𝓝 0) := by
    have h := compactDecay (e ∘ j) hej (F (B A)).val (F (B A)).property
    have hc : Tendsto (fun n => ‖(F (B A)).val (e (j n))‖ * ‖S‖) atTop (𝓝 0) := by
      simpa using h.mul (tendsto_const_nhds (x := ‖S‖))
    rw [Metric.tendsto_nhds] at hc ⊢
    intro r hr
    filter_upwards [hc r hr] with n hn
    simp only [Real.dist_eq, sub_zero] at hn ⊢
    exact (hb n A).trans_lt ((le_abs_self _).trans_lt hn)
  exact phillipsCore μ δ hδ ha ht (fun n => thinReal (μ n) _ δ hδ (hb' n) (ha n)) fun n => by simpa [μ, hBs] using hjbig n

end
end OMA

open OMA.S_mo_194799

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_194799.main := by
  classical
  intro H _ _ _ X _ _ _ Y _ _ _ ρX ρY _ hY ξ hξ hr φ hφ
  obtain ⟨r, hr⟩ := hr
  by_cases hs : Subsingleton H
  · letI := hs
    refine ⟨0, fun a y => Subtype.ext (ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _), ?_⟩
    exact ContinuousLinearMap.ext fun _ => Subtype.ext (ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _)
  haveI := not_subsingleton_iff_nontrivial.mp hs
  obtain ⟨e, he, horth⟩ : ∃ e : ℕ → H, (∀ n, ‖e n‖ = 1) ∧ ((∃ x : ℕ → H, Orthonormal ℂ x) → Orthonormal ℂ e) := by
    by_cases h : ∃ x : ℕ → H, Orthonormal ℂ x
    · obtain ⟨e, he⟩ := h
      exact ⟨e, he.norm_eq_one, fun _ => he⟩
    · obtain ⟨w, hw⟩ := exists_ne (0 : H)
      refine ⟨fun _ => ((‖w‖⁻¹ : ℝ) : ℂ) • w, fun _ => ?_, fun h' => (h h').elim⟩
      simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  let p := Ultrafilter.of (atTop : Filter ℕ)
  have hp : (p : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let A := H →L[ℂ] H
  let ρ : Aᵐᵒᵖ →L[ℂ] (Y →L[ℂ] Y) := ⟨⟨⟨ρY, map_add ρY⟩, map_smul ρY⟩, hY⟩
  let opL : A →L[ℂ] Aᵐᵒᵖ := (MulOpposite.opLinearEquiv ℂ).toLinearMap.mkContinuous 1 (fun a => by change ‖a‖ ≤ 1 * ‖a‖; simp)
  let F (y : Y) : A →L[ℂ] ↥(compactOperators H) :=
    (φ.comp r).comp ((ContinuousLinearMap.apply ℂ Y y).comp (ρ.comp opL))
  have hf (y : Y) (a : A) : F y a = φ (r (ρY (MulOpposite.op a) y)) := rfl
  let C := ‖φ‖ * (‖r‖ * ‖ρ‖)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hF (y : Y) (a : A) : ‖F y a‖ ≤ (C * ‖y‖) * ‖a‖ := by
    rw [hf]
    have hρ : ‖ρY (MulOpposite.op a)‖ ≤ ‖ρ‖ * ‖a‖ := ρ.le_opNorm (MulOpposite.op a)
    calc
      ‖φ (r (ρY (MulOpposite.op a) y))‖ ≤ ‖φ‖ * ‖r (ρY (MulOpposite.op a) y)‖ := φ.le_opNorm _
      _ ≤ ‖φ‖ * (‖r‖ * ‖ρY (MulOpposite.op a) y‖) := by gcongr <;> exact r.le_opNorm _
      _ ≤ ‖φ‖ * (‖r‖ * (‖ρY (MulOpposite.op a)‖ * ‖y‖)) := by gcongr <;> exact (ρY (MulOpposite.op a)).le_opNorm _
      _ ≤ ‖φ‖ * (‖r‖ * ((‖ρ‖ * ‖a‖) * ‖y‖)) := by gcongr
      _ = _ := by dsimp [C]; ring
  let G (y : Y) (n : ℕ) (x : H) := (F y (rankOne ℂ x (e n))).val (e n)
  have hrankAdd (n : ℕ) (x x' : H) : rankOne ℂ (x + x') (e n) = rankOne ℂ x (e n) + rankOne ℂ x' (e n) := by
    ext z
    simp [rankOne_apply]
  have hrankSmul (n : ℕ) (c : ℂ) (x : H) : rankOne ℂ (c • x) (e n) = c • rankOne ℂ x (e n) := by
    ext z
    simp [rankOne_apply, smul_comm c]
  have hG (y : Y) (n : ℕ) (x : H) : ‖G y n x‖ ≤ (C * ‖y‖) * ‖x‖ := by
    have h := (F y (rankOne ℂ x (e n))).val.le_opNorm (e n)
    rw [he, mul_one] at h
    have hn : ‖rankOne ℂ x (e n)‖ = ‖x‖ := by rw [norm_rankOne, he, mul_one]
    have h' := hF y (rankOne ℂ x (e n))
    rw [hn] at h'
    exact h.trans h'
  let K (y : Y) (n : ℕ) : H →L[ℂ] H := LinearMap.mkContinuous
    ⟨⟨G y n, fun x x' => by
        change G y n (x + x') = G y n x + G y n x'
        unfold G
        rw [hrankAdd n x x', map_add]
        rfl⟩,
      fun c x => by
        change G y n (c • x) = c • G y n x
        unfold G
        rw [hrankSmul n c x, map_smul]
        rfl⟩ (C * ‖y‖) (hG y n)
  have hk (y : Y) := weakOperator p (K y) (C * ‖y‖) (mul_nonneg hC (norm_nonneg _)) fun n =>
    ContinuousLinearMap.opNorm_le_bound (K y n) (mul_nonneg hC (norm_nonneg _)) (hG y n)
  choose S hS ht using hk
  have hlim (y : Y) (x z : H) : Tendsto (fun n => ⟪G y n x, z⟫_ℂ) p (𝓝 ⟪S y x, z⟫_ℂ) := ht y x z
  have hc (y : Y) : IsCompactOperator (S y) := by
    by_contra hn
    obtain ⟨_, _, f, hfo, _⟩ := noncompactSeq (S y) hn
    exact hn (compactLimit p hp e (horth ⟨f, hfo⟩) (F y) (S y) (hlim y))
  have hadd (y y' : Y) : S (y + y') = S y + S y' := by
    ext x : 1
    apply ext_inner_right ℂ
    intro z
    have h (n : ℕ) : G (y + y') n x = G y n x + G y' n x := by simp only [G, hf, map_add]; rfl
    apply tendsto_nhds_unique (hlim (y + y') x z)
    simpa only [add_apply, inner_add_left, h] using (hlim y x z).add (hlim y' x z)
  have hsmul (c : ℂ) (y : Y) : S (c • y) = c • S y := by
    ext x : 1
    apply ext_inner_right ℂ
    intro z
    have h (n : ℕ) : G (c • y) n x = c • G y n x := by simp only [G, hf, map_smul]; rfl
    apply tendsto_nhds_unique (hlim (c • y) x z)
    simpa only [smul_apply, inner_smul_left, h] using
      (tendsto_const_nhds (x := (starRingEnd ℂ) c)).mul (hlim y x z)
  let ψ : Y →L[ℂ] ↥(compactOperators H) := LinearMap.mkContinuous
    ⟨⟨fun y => ⟨S y, hc y⟩, fun y y' => Subtype.ext (hadd y y')⟩, fun c y => Subtype.ext (hsmul c y)⟩ C hS
  refine ⟨ψ, ?_, ?_⟩
  · intro a y
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℂ
    intro z
    change ⟪S (ρY (MulOpposite.op a) y) x, z⟫_ℂ = ⟪S y (a x), z⟫_ℂ
    have hh (n : ℕ) : G (ρY (MulOpposite.op a) y) n x = G y n (a x) := by
      simp only [G, hf, ← ContinuousLinearMap.mul_apply, ← map_mul, ← MulOpposite.op_mul]
      rw [show a * rankOne ℂ x (e n) = rankOne ℂ (a x) (e n) from comp_rankOne _ _ _]
    apply tendsto_nhds_unique (hlim _ x z)
    simpa only [hh] using hlim y (a x) z
  · apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_right ℂ
    intro z
    change ⟪S (ξ x) v, z⟫_ℂ = ⟪(φ x).val v, z⟫_ℂ
    have hh (n : ℕ) : G (ξ x) n v = (φ x).val v := by
      simp only [G, hf, ← hξ]
      rw [show r (ξ (ρX (MulOpposite.op (rankOne ℂ v (e n))) x)) = ρX (MulOpposite.op (rankOne ℂ v (e n))) x from hr _, hφ]
      change (φ x).val (rankOne ℂ v (e n) (e n)) = _
      simp [rankOne_apply, inner_self_eq_norm_sq_to_K, he]
    apply tendsto_nhds_unique (hlim _ v z)
    simpa only [hh] using (tendsto_const_nhds (x := ⟪(φ x).val v, z⟫_ℂ) : Tendsto (fun _ : ℕ => _) p _)
