import OMAStatements.S_mo_475817
import Mathlib

theorem OMA.mo475817_L0 (x X δ : ℝ) (hx0 : 0 ≤ x) (hxX : x ≤ X) (hδ0 : 0 < δ) (hδ : δ ≤ Real.pi)
    (hc : Real.cos δ < Real.cos x) :
    ∃ m : ℕ, m ≤ ⌈X / (2 * Real.pi)⌉₊ ∧ |x - 2 * Real.pi * m| < δ := by
  have hpi := Real.pi_pos
  set z : ℤ := round (x / (2 * Real.pi)) with hz
  have h1 := abs_sub_round (x / (2 * Real.pi))
  rw [← hz] at h1
  have hq : 0 ≤ x / (2 * Real.pi) := by positivity
  have hz0 : 0 ≤ z := by
    have : (-1 : ℝ) < z := by
      have := (abs_le.mp h1).2
      linarith
    have : (-1 : ℤ) < z := by exact_mod_cast this
    omega
  have hcast : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by
    have := Int.toNat_of_nonneg hz0
    exact_mod_cast this
  refine ⟨z.toNat, ?_, ?_⟩
  · have hc1 := Nat.le_ceil (X / (2 * Real.pi))
    have hxX' : x / (2 * Real.pi) ≤ X / (2 * Real.pi) := by
      apply div_le_div_of_nonneg_right hxX; positivity
    have : ((z.toNat : ℕ) : ℝ) < (⌈X / (2 * Real.pi)⌉₊ : ℝ) + 1 := by
      rw [hcast]
      have := (abs_le.mp h1).1
      linarith
    have : z.toNat < ⌈X / (2 * Real.pi)⌉₊ + 1 := by exact_mod_cast this
    omega
  · rw [hcast]
    have hy : |x - 2 * Real.pi * z| ≤ Real.pi := by
      have : x - 2 * Real.pi * z = (2 * Real.pi) * (x / (2 * Real.pi) - z) := by
        field_simp
      rw [this, abs_mul, abs_of_pos (by positivity)]
      nlinarith
    by_contra hge
    have hge' : δ ≤ |x - 2 * Real.pi * z| := not_lt.mp hge
    have h3 := Real.cos_le_cos_of_nonneg_of_le_pi hδ0.le hy hge'
    rw [Real.cos_abs] at h3
    have h4 : Real.cos (x - 2 * Real.pi * z) = Real.cos x := by
      rw [show x - 2 * Real.pi * z = x - z * (2 * Real.pi) by ring]
      exact Real.cos_sub_int_mul_two_pi x z
    linarith

theorem OMA.mo475817_L1 (w θ δ T : ℝ) (hw : 0 < w) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 2 * Real.pi)
    (hδ0 : 0 < δ) (hδ : δ ≤ Real.pi) (hT : 0 ≤ T) :
    MeasureTheory.volume {t : ℝ | t ∈ Set.Ioc 0 T ∧ Real.cos δ < Real.cos (w * t + θ)} ≤
      ENNReal.ofReal (δ * T / Real.pi + 6 * δ / w) := by
  have hpi := Real.pi_pos
  set N := ⌈(w * T + θ) / (2 * Real.pi)⌉₊ with hN
  have hsub : {t : ℝ | t ∈ Set.Ioc 0 T ∧ Real.cos δ < Real.cos (w * t + θ)} ⊆
      ⋃ m ∈ Finset.range (N + 1), Set.Ioo ((2 * Real.pi * m - θ - δ) / w)
        ((2 * Real.pi * m - θ + δ) / w) := by
    rintro t ⟨⟨ht0, htT⟩, hc⟩
    obtain ⟨m, hm, hm'⟩ := OMA.mo475817_L0 (w * t + θ) (w * T + θ) δ (by positivity)
      (by nlinarith) hδ0 hδ hc
    simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_Ioo]
    refine ⟨m, by omega, ?_, ?_⟩
    · rw [div_lt_iff₀ hw]
      have := (abs_lt.mp hm').1
      linarith
    · rw [lt_div_iff₀ hw]
      have := (abs_lt.mp hm').2
      linarith
  have hNle : (N : ℝ) + 1 ≤ w * T / (2 * Real.pi) + 3 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ (w * T + θ) / (2 * Real.pi) by positivity)
    rw [← hN] at this
    have h2 : (w * T + θ) / (2 * Real.pi) ≤ w * T / (2 * Real.pi) + 1 := by
      rw [div_le_iff₀ (by positivity)]
      rw [add_mul, div_mul_cancel₀ _ (by positivity)]
      linarith
    linarith
  calc MeasureTheory.volume {t : ℝ | t ∈ Set.Ioc 0 T ∧ Real.cos δ < Real.cos (w * t + θ)}
      ≤ MeasureTheory.volume (⋃ m ∈ Finset.range (N + 1), Set.Ioo
          ((2 * Real.pi * m - θ - δ) / w) ((2 * Real.pi * m - θ + δ) / w)) :=
        MeasureTheory.measure_mono hsub
    _ ≤ ∑ m ∈ Finset.range (N + 1), MeasureTheory.volume (Set.Ioo
          ((2 * Real.pi * m - θ - δ) / w) ((2 * Real.pi * m - θ + δ) / w)) :=
        MeasureTheory.measure_biUnion_finset_le _ _
    _ = ∑ m ∈ Finset.range (N + 1), ENNReal.ofReal (2 * δ / w) := by
        apply Finset.sum_congr rfl
        intro m _
        rw [Real.volume_Ioo]
        congr 1
        field_simp
        ring
    _ = ENNReal.ofReal (((N : ℝ) + 1) * (2 * δ / w)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [show ((N : ℝ) + 1) = ((N + 1 : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (δ * T / Real.pi + 6 * δ / w) := by
        apply ENNReal.ofReal_le_ofReal
        calc ((N : ℝ) + 1) * (2 * δ / w) ≤ (w * T / (2 * Real.pi) + 3) * (2 * δ / w) :=
              mul_le_mul_of_nonneg_right hNle (by positivity)
          _ = δ * T / Real.pi + 6 * δ / w := by field_simp; ring

theorem OMA.mo475817_L2 (n : ℝ) (hn : 2 ≤ n) (x : ℝ) (h1 : Real.pi / n ≤ x)
    (h2 : x ≤ Real.pi - Real.pi / n) : Real.sin (Real.pi / n) ≤ Real.sin x := by
  have hpi := Real.pi_pos
  have hpn : Real.pi / n ≤ Real.pi / 2 := by
    apply div_le_div_of_nonneg_left hpi.le (by norm_num) hn
  have hpn0 : 0 < Real.pi / n := by positivity
  by_cases hx : x ≤ Real.pi / 2
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hx h1
  · rw [← Real.sin_pi_sub x]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

theorem OMA.solution : type_of% @OMA.S_mo_475817.main := by
  intro n hn
  have hpi := Real.pi_pos
  rcases Nat.lt_or_ge 1 n with h2 | h1
  swap
  · refine ⟨1, one_pos, fun v _ _ => ⟨⟨0, hn⟩, ⟨0, hn⟩, 1, one_pos, fun k l hkl => ?_⟩⟩
    exact absurd (Prod.ext (Fin.ext (by have := k.2; simp; omega))
      (Fin.ext (by have := l.2; simp; omega))) hkl
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast h2
  have hnpos : (0 : ℝ) < n := by linarith
  set s := Real.sin (Real.pi / n) ^ 2 with hs
  have hsin0 : 0 < Real.sin (Real.pi / n) := by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ hnpos]; nlinarith
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := by rw [hs]; nlinarith [Real.sin_sq_add_cos_sq (Real.pi / n)]
  set δ := Real.pi / (3 * n) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδpi : δ ≤ Real.pi := by
    rw [hδ, div_le_iff₀ (by positivity)]; nlinarith
  refine ⟨min δ (Real.arccos (1 - s / 8)), lt_min hδ0 (Real.arccos_pos.mpr (by linarith)), ?_⟩
  intro v hv hinj
  set i0 : Fin n := ⟨0, by omega⟩ with hi0
  set V := v i0 i0 with hV
  have hV0 : 0 < V := hv i0 i0
  set w : Fin n → ℝ := fun l => |V - v i0 l| with hw
  have hwpos : ∀ l ∈ Finset.univ.erase i0, 0 < w l := by
    intro l hl
    have hl' : l ≠ i0 := Finset.ne_of_mem_erase hl
    apply abs_pos.mpr
    intro h
    apply hl'
    have : Function.uncurry v (i0, i0) = Function.uncurry v (i0, l) := by
      simp only [Function.uncurry_apply_pair]; linarith
    have := hinj this
    exact (congrArg Prod.snd this).symm
  set C := ∑ l ∈ Finset.univ.erase i0, 6 * δ / w l + 6 * (Real.pi / 3) / (2 * V) with hC
  have hC0 : 0 ≤ C := by
    apply add_nonneg
    · apply Finset.sum_nonneg; intro l hl; have := hwpos l hl; positivity
    · positivity
  set T := 3 * C + 3 with hT
  have hT0 : 0 < T := by positivity
  set badV := {t : ℝ | t ∈ Set.Ioc 0 T ∧ Real.cos (Real.pi / 3) < Real.cos (2 * V * t + Real.pi)}
  set badL := fun l : Fin n => {t : ℝ | t ∈ Set.Ioc 0 T ∧ Real.cos δ < Real.cos (w l * t + 0)}
  have hvolV : MeasureTheory.volume badV ≤
      ENNReal.ofReal (Real.pi / 3 * T / Real.pi + 6 * (Real.pi / 3) / (2 * V)) :=
    OMA.mo475817_L1 (2 * V) Real.pi (Real.pi / 3) T (by positivity) hpi.le (by linarith)
      (by positivity) (by linarith) hT0.le
  have hvolL : ∀ l ∈ Finset.univ.erase i0, MeasureTheory.volume (badL l) ≤
      ENNReal.ofReal (δ * T / Real.pi + 6 * δ / w l) := fun l hl =>
    OMA.mo475817_L1 (w l) 0 δ T (hwpos l hl) le_rfl (by positivity) hδ0 hδpi hT0.le
  have hcard : ((Finset.univ.erase i0).card : ℝ) = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    rw [Nat.cast_sub (by omega)]; simp
  have hsumreal : Real.pi / 3 * T / Real.pi + 6 * (Real.pi / 3) / (2 * V) +
      ∑ l ∈ Finset.univ.erase i0, (δ * T / Real.pi + 6 * δ / w l) < T := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
    have e1 : Real.pi / 3 * T / Real.pi = T / 3 := by field_simp
    have e2 : ((n : ℝ) - 1) * (δ * T / Real.pi) ≤ T / 3 := by
      rw [hδ]
      have : ((n : ℝ) - 1) * (Real.pi / (3 * n) * T / Real.pi) = T / 3 * ((n - 1) / n) := by
        field_simp
      rw [this]
      have : ((n : ℝ) - 1) / n ≤ 1 := by rw [div_le_one hnpos]; linarith
      nlinarith
    have e3 : C = ∑ l ∈ Finset.univ.erase i0, 6 * δ / w l + 6 * (Real.pi / 3) / (2 * V) := hC
    linarith
  have hex : ∃ t ∈ Set.Ioc 0 T, t ∉ badV ∧ ∀ l ∈ Finset.univ.erase i0, t ∉ badL l := by
    by_contra hcon
    push Not at hcon
    have hsub : Set.Ioc 0 T ⊆ badV ∪ ⋃ l ∈ Finset.univ.erase i0, badL l := by
      intro t ht
      by_cases h : t ∈ badV
      · exact Or.inl h
      · obtain ⟨l, hl, hlt⟩ := hcon t ht h
        exact Or.inr (Set.mem_biUnion hl hlt)
    have := MeasureTheory.measure_mono (μ := MeasureTheory.volume) hsub
    rw [Real.volume_Ioc, sub_zero] at this
    have h2 : MeasureTheory.volume (badV ∪ ⋃ l ∈ Finset.univ.erase i0, badL l) ≤
        ENNReal.ofReal (Real.pi / 3 * T / Real.pi + 6 * (Real.pi / 3) / (2 * V) +
          ∑ l ∈ Finset.univ.erase i0, (δ * T / Real.pi + 6 * δ / w l)) := by
      calc _ ≤ MeasureTheory.volume badV +
            MeasureTheory.volume (⋃ l ∈ Finset.univ.erase i0, badL l) :=
            MeasureTheory.measure_union_le _ _
        _ ≤ ENNReal.ofReal (Real.pi / 3 * T / Real.pi + 6 * (Real.pi / 3) / (2 * V)) +
            ∑ l ∈ Finset.univ.erase i0, ENNReal.ofReal (δ * T / Real.pi + 6 * δ / w l) := by
            gcongr
            exact (MeasureTheory.measure_biUnion_finset_le _ _).trans
              (Finset.sum_le_sum hvolL)
        _ = _ := by
            rw [← ENNReal.ofReal_sum_of_nonneg, ← ENNReal.ofReal_add (by positivity)]
            · apply Finset.sum_nonneg; intro l hl; have := hwpos l hl; positivity
            · intro l hl; have := hwpos l hl; positivity
    have h3 := this.trans h2
    rw [ENNReal.ofReal_le_ofReal_iff (by
      apply add_nonneg (by positivity)
      apply Finset.sum_nonneg; intro l hl; have := hwpos l hl; positivity)] at h3
    linarith
  obtain ⟨t, ⟨ht0, htT⟩, htV, htL⟩ := hex
  have hcosV : 1 / 4 ≤ Real.cos (V * t) ^ 2 := by
    have : ¬ (Real.cos (Real.pi / 3) < Real.cos (2 * V * t + Real.pi)) := by
      intro h; exact htV ⟨⟨ht0, htT⟩, h⟩
    rw [Real.cos_pi_div_three, Real.cos_add_pi, show 2 * V * t = 2 * (V * t) by ring,
      Real.cos_two_mul] at this
    linarith
  refine ⟨i0, i0, t, ht0, fun k l hkl => ?_⟩
  unfold OMA.S_mo_475817.separation
  simp only [Real.Angle.cos_coe, Real.Angle.sin_coe]
  by_cases hk : k = i0
  · subst hk
    have hl : l ∈ Finset.univ.erase i0 := by
      refine Finset.mem_erase.mpr ⟨fun h => hkl (by rw [h]), Finset.mem_univ _⟩
    have hgood : ¬ (Real.cos δ < Real.cos (w l * t + 0)) := fun h => htL l hl ⟨⟨ht0, htT⟩, h⟩
    have hcw : Real.cos (w l * t + 0) = Real.cos (V * t - v i0 l * t) := by
      rw [add_zero, hw]
      simp only
      rw [← Real.cos_abs (V * t - v i0 l * t), show V * t - v i0 l * t = (V - v i0 l) * t by ring,
        abs_mul, abs_of_pos ht0]
    rw [hcw, Real.cos_sub] at hgood
    simp only [sub_self, mul_zero, zero_div, Real.cos_zero, mul_one]
    apply (min_le_left _ _).trans
    calc δ = Real.arccos (Real.cos δ) := (Real.arccos_cos hδ0.le hδpi).symm
      _ ≤ _ := Real.arccos_le_arccos (not_lt.mp hgood)
  · apply (min_le_right _ _).trans
    apply Real.arccos_le_arccos
    have hk1 : 1 ≤ k.val := by
      rcases Nat.eq_zero_or_pos k.val with h | h
      · exact absurd (Fin.ext h) hk
      · exact h
    have hk2 : k.val < n := k.2
    set φ := Real.pi * (((i0.val : ℕ) : ℝ) - (k.val : ℝ)) / n with hφ
    have hsinφ : s ≤ Real.sin φ ^ 2 := by
      have e : φ = -(Real.pi * k.val / n) := by rw [hφ, hi0]; simp; ring
      rw [e, Real.sin_neg, neg_sq, hs]
      have hk1' : (1 : ℝ) ≤ k.val := by exact_mod_cast hk1
      have hk2' : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast hk2
      have := OMA.mo475817_L2 n hn2 (Real.pi * k.val / n)
        (div_le_div_of_nonneg_right (by nlinarith) hnpos.le)
        (by
          rw [show Real.pi - Real.pi / n = Real.pi * (n - 1) / n by field_simp]
          exact div_le_div_of_nonneg_right (by nlinarith) hnpos.le)
      exact pow_le_pow_left₀ hsin0.le this 2
    set a := V * t
    set b := v k l * t
    set x := Real.cos a * Real.cos b * Real.cos φ + Real.sin a * Real.sin b
    have hcs : x ^ 2 ≤ 1 - s / 4 := by
      have pa := Real.sin_sq_add_cos_sq a
      have pb := Real.sin_sq_add_cos_sq b
      have pφ := Real.sin_sq_add_cos_sq φ
      have cs : x ^ 2 ≤ (Real.cos a ^ 2 * Real.cos φ ^ 2 + Real.sin a ^ 2) *
          (Real.cos b ^ 2 + Real.sin b ^ 2) := by
        nlinarith [sq_nonneg (Real.cos a * Real.cos φ * Real.sin b - Real.sin a * Real.cos b)]
      have h4 : Real.cos a ^ 2 * Real.sin φ ^ 2 ≥ 1 / 4 * s := by
        apply mul_le_mul hcosV hsinφ hs0.le (sq_nonneg _)
      have hb1 : Real.cos b ^ 2 + Real.sin b ^ 2 = 1 := by linarith
      rw [hb1, mul_one] at cs
      have : Real.cos a ^ 2 * Real.cos φ ^ 2 + Real.sin a ^ 2 =
          1 - Real.cos a ^ 2 * Real.sin φ ^ 2 := by
        linear_combination (Real.cos a ^ 2) * pφ + pa
      linarith
    nlinarith
