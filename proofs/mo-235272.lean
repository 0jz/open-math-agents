import OMAStatements.S_mo_235272

open OMA.S_mo_235272 Set Filter Topology

private lemma char_lemma (f g : Path) (hf : InJ f) (hg : InJ g) :
    AdditionPreservesAt f g ↔
      ∀ t, ContinuousAt (f + g) t → ContinuousAt f t ∧ ContinuousAt g t := by
  constructor
  · intro hpres t ht
    have htf : ContinuousAt f t := by
      by_cases ht0 : t = 0
      · subst ht0
        have hIci : Ici (0 : NNReal) = Set.univ :=
          Set.ext fun _ => ⟨fun _ => trivial, fun _ => mem_Ici.mpr zero_le⟩
        have h0 := hf.1 0
        rwa [hIci, continuousWithinAt_univ] at h0
      · have htpos : 0 < t := pos_iff_ne_zero.mpr ht0
        obtain ⟨l, hl⟩ := hf.2 t htpos
        by_contra hnot
        have hne : l ≠ f t := by
          intro hlf
          apply hnot
          have hlt : Tendsto f (𝓝[<] t) (𝓝 (f t)) := hlf ▸ hl
          have hge : Tendsto f (𝓝[≥] t) (𝓝 (f t)) := hf.1 t
          have hsup : Tendsto f (𝓝[<] t ⊔ 𝓝[≥] t) (𝓝 (f t)) := hlt.sup hge
          rwa [← nhdsWithin_union, Iio_union_Ici, nhdsWithin_univ] at hsup
        let δ : ℕ → NNReal := fun n => 1 / ((n : NNReal) + 1)
        have hδpos : ∀ n, 0 < δ n := fun n => by positivity
        let u : ℕ → Path := fun n s => if t ≤ s ∧ s < t + δ n then l else f s
        have hu_inJ : ∀ n, InJ (u n) := by
          intro n
          refine ⟨?_, ?_⟩
          · intro s
            by_cases hst : s < t
            · have hev : u n =ᶠ[𝓝[≥] s] f := by
                refine Filter.Eventually.mono (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hst)) ?_
                intro x hx
                simp [u, not_le.mpr hx]
              exact (hf.1 s).congr_of_eventuallyEq hev (by simp [u, not_le.mpr hst])
            · have hts : t ≤ s := not_lt.mp hst
              by_cases hsn : s < t + δ n
              · have hev : u n =ᶠ[𝓝[≥] s] fun _ => l := by
                  have hmem : Ici s ∩ Iio (t + δ n) ∈ 𝓝[≥] s :=
                    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hsn))
                  refine Filter.Eventually.mono hmem ?_
                  intro x hx
                  simp [u, hts.trans (mem_Ici.mp hx.1), mem_Iio.mp hx.2]
                exact continuousWithinAt_const.congr_of_eventuallyEq hev (by simp [u, hts, hsn])
              · have hev : u n =ᶠ[𝓝[≥] s] f := by
                  refine Filter.Eventually.mono self_mem_nhdsWithin ?_
                  intro x hx
                  have hnx : ¬ x < t + δ n := not_lt.mpr ((not_lt.mp hsn).trans hx)
                  simp [u, hnx]
                exact (hf.1 s).congr_of_eventuallyEq hev (by simp [u, hsn])
          · intro s hspos
            by_cases hst : s ≤ t
            · refine ⟨(hf.2 s hspos).choose, ?_⟩
              have hev : u n =ᶠ[𝓝[<] s] f := by
                refine Filter.Eventually.mono self_mem_nhdsWithin ?_
                intro x hx
                have hxt : ¬ t ≤ x := not_le.mpr (lt_of_lt_of_le hx hst)
                simp [u, hxt]
              exact (hf.2 s hspos).choose_spec.congr' hev.symm
            · have hts : t < s := not_le.mp hst
              by_cases hsn : s ≤ t + δ n
              · refine ⟨l, ?_⟩
                have hev : u n =ᶠ[𝓝[<] s] fun _ => l := by
                  have hmem : Iio s ∩ Ioi t ∈ 𝓝[<] s :=
                    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hts))
                  refine Filter.Eventually.mono hmem ?_
                  intro x hx
                  simp [u, (mem_Ioi.mp hx.2).le, lt_of_lt_of_le (mem_Iio.mp hx.1) hsn]
                exact tendsto_const_nhds.congr' hev.symm
              · have hns : t + δ n < s := not_le.mp hsn
                refine ⟨(hf.2 s hspos).choose, ?_⟩
                have hev : u n =ᶠ[𝓝[<] s] f := by
                  have hmem : Ioi (t + δ n) ∈ 𝓝[<] s :=
                    nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hns)
                  refine Filter.Eventually.mono hmem ?_
                  intro x hx
                  simp [u, not_lt.mpr (le_of_lt hx)]
                exact (hf.2 s hspos).choose_spec.congr' hev.symm
        have hu_conv : Converges u f := by
          intro s hs
          by_cases hst : s ≤ t
          · have hlt : s < t := lt_of_le_of_ne hst fun h => hnot (h ▸ hs)
            refine tendsto_const_nhds.congr fun n => ?_
            simp [u, not_le.mpr hlt]
          · have hts : t < s := not_le.mp hst
            have hdiff : (0 : ℝ) < (s : ℝ) - (t : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr hts)
            obtain ⟨N, hN⟩ := exists_nat_one_div_lt hdiff
            refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
            have hle : t + δ n < s := by
              rw [← NNReal.coe_lt_coe]
              push_cast [δ]
              have hle1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
                gcongr
              linarith
            simp [u, not_lt.mpr hle.le]
        have hfg_conv := hpres u (fun _ => g) hu_inJ (fun _ => hg) hu_conv
          (fun s _ => tendsto_const_nhds) t ht
        have heq : (fun n => (u n + g) t) = fun _ => l + g t := by
          ext n
          simp [u, lt_add_of_pos_right t (hδpos n)]
        rw [heq] at hfg_conv
        have hlim := tendsto_const_nhds_iff.mp hfg_conv
        apply hne
        have : l + g t = f t + g t := hlim
        exact add_right_cancel this
    refine ⟨htf, ?_⟩
    simpa using ht.sub htf
  · intro h u v _ _ hu hv t ht
    obtain ⟨htf, htg⟩ := h t ht
    exact (hu t htf).add (hv t htg)

theorem OMA.solution : type_of% @OMA.S_mo_235272.main := by
  refine ⟨?_, char_lemma⟩
  intro h
  let f : Path := fun t => if 1 ≤ t then 1 else 0
  let g : Path := -f
  have hf : InJ f := by
    refine ⟨?_, ?_⟩
    · intro t
      by_cases ht : 1 ≤ t
      · have hev : f =ᶠ[𝓝[≥] t] fun _ => 1 := by
          refine Filter.Eventually.mono self_mem_nhdsWithin fun x hx => ?_
          simp [f, ht.trans hx]
        exact continuousWithinAt_const.congr_of_eventuallyEq hev (by simp [f, ht])
      · have hev : f =ᶠ[𝓝[≥] t] fun _ => 0 := by
          refine Filter.Eventually.mono (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (not_le.mp ht)))
            fun x hx => ?_
          simp [f, not_le.mpr hx]
        exact continuousWithinAt_const.congr_of_eventuallyEq hev (by simp [f, ht])
    · intro t _
      by_cases ht : t ≤ 1
      · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [self_mem_nhdsWithin] with x hx
        simp [f, not_le.mpr (lt_of_lt_of_le (mem_Iio.mp hx) ht)]
      · refine ⟨1, tendsto_const_nhds.congr' ?_⟩
        have hmem : Ioi (1 : NNReal) ∈ 𝓝[<] t :=
          nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (not_le.mp ht))
        filter_upwards [hmem] with x hx
        simp [f, (mem_Ioi.mp hx).le]
  have hg : InJ g := by
    refine ⟨fun t => (hf.1 t).neg, fun t ht => ?_⟩
    obtain ⟨l, hl⟩ := hf.2 t ht
    exact ⟨-l, hl.neg⟩
  have hfg_cont : ContinuousAt (f + g) 1 := by
    have : f + g = 0 := add_neg_cancel f
    rw [this]
    exact continuousAt_const
  have hcont := ((char_lemma f g hf hg).mp (h f g hf hg) 1 hfg_cont).1
  have hlt1 : Tendsto f (𝓝[<] 1) (𝓝 (1 : ℝ)) := by
    have h1 : f 1 = 1 := by simp [f]
    rw [← h1]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hlt0 : Tendsto f (𝓝[<] 1) (𝓝 (0 : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp [f, not_le.mpr (mem_Iio.mp hx)]
  have hnebot : (𝓝[<] (1 : NNReal)).NeBot := by
    rw [Filter.neBot_iff]
    intro hbot
    have hempty : (∅ : Set NNReal) ∈ 𝓝[<] (1 : NNReal) := hbot ▸ Filter.mem_bot
    rw [mem_nhdsWithin] at hempty
    obtain ⟨U, hUo, h1U, hUempty⟩ := hempty
    rw [Metric.isOpen_iff] at hUo
    obtain ⟨ε, hε, hball⟩ := hUo 1 h1U
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδpos : 0 < δ := lt_min (half_pos hε) (by norm_num)
    let x : NNReal := ⟨1 - δ, by linarith [min_le_right (ε / 2) (1 / 2)]⟩
    have hxU : x ∈ U := by
      apply hball
      rw [Metric.mem_ball, NNReal.dist_eq]
      change |(1 - δ) - 1| < ε
      rw [abs_of_nonpos (by linarith)]
      linarith [min_le_left (ε / 2) (1 / 2)]
    have hxIio : x ∈ Iio (1 : NNReal) := by
      rw [mem_Iio, ← NNReal.coe_lt_coe]
      change 1 - δ < 1
      linarith
    exact hUempty ⟨hxU, hxIio⟩
  exact one_ne_zero (tendsto_nhds_unique hlt1 hlt0)
