import OMAStatements.S_mo_349735

open OMA.S_mo_349735

theorem OMA.solution : type_of% @OMA.S_mo_349735.main := by
  intro T₁ T₂ M k hT₁ hT₂ hM hk
  classical
  have hint : ∀ (S : Finset ℤ) (u r : ℝ), 0 < |u| →
      (S.filter fun a : ℤ => |(a:ℝ) * u - r| ≤ M).card ≤ ⌊2 * M / |u|⌋₊ + 1 := by
    intro S u r hu
    have hu0 : u ≠ 0 := abs_pos.mp hu
    have hsub : (S.filter fun a : ℤ => |(a:ℝ) * u - r| ≤ M) ⊆
        Finset.Icc ⌈r / u - M / |u|⌉ ⌊r / u + M / |u|⌋ := by
      intro a ha
      rw [Finset.mem_filter] at ha
      have h1 : |(a:ℝ) - r / u| ≤ M / |u| := by
        have e : ((a:ℝ) * u - r) / u = (a:ℝ) - r / u := by
          rw [sub_div, mul_div_assoc, div_self hu0, mul_one]
        rw [← e, abs_div]
        exact div_le_div_of_nonneg_right ha.2 (abs_nonneg u)
      rw [abs_le] at h1
      rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor]
      constructor <;> linarith [h1.1, h1.2]
    refine (Finset.card_le_card hsub).trans ?_
    rw [Int.card_Icc]
    have hreal : ((⌊r / u + M / |u|⌋ - ⌈r / u - M / |u|⌉ : ℤ) : ℝ) <
        ((⌊2 * M / |u|⌋₊ : ℤ) : ℝ) + 1 := by
      have e1 := Int.floor_le (r / u + M / |u|)
      have e2 := Int.le_ceil (r / u - M / |u|)
      have e3 := Nat.lt_floor_add_one (2 * M / |u|)
      have e4 : 2 * M / |u| = 2 * (M / |u|) := by ring
      push_cast
      linarith
    have hz : (⌊r / u + M / |u|⌋ - ⌈r / u - M / |u|⌉ : ℤ) < (⌊2 * M / |u|⌋₊ : ℤ) + 1 := by
      exact_mod_cast hreal
    omega
  have hbox : ∀ (T : ℝ) (x : GaussianInt), x ∈ annulus T →
      x.re ∈ Finset.Icc (-(⌊2*T⌋₊ : ℤ)) (⌊2*T⌋₊) ∧ x.im ∈ Finset.Icc (-(⌊2*T⌋₊ : ℤ)) (⌊2*T⌋₊) := by
    intro T x hx
    unfold annulus at hx
    obtain ⟨hx1, _⟩ := Finset.mem_filter.mp hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx1
    exact Finset.mem_product.mp hp
  have hnorm : ∀ (T : ℝ) (x : GaussianInt), x ∈ annulus T → T < ‖(x : ℂ)‖ := by
    intro T x hx
    unfold annulus at hx
    exact (Finset.mem_filter.mp hx).2.1
  unfold count
  refine (Finset.sum_le_card_nsmul _ _ _ fun z hz => ?_).trans (by rw [smul_eq_mul])
  set w : ℂ := (z : ℂ) ^ k with hw
  set u : ℝ := w.re with hu
  set v : ℝ := w.im with hv
  set I : Finset ℤ := Finset.Icc (-(⌊2*T₁⌋₊ : ℤ)) (⌊2*T₁⌋₊) with hI
  have hre : ∀ x : GaussianInt, ((x:ℂ) * w).re = (x.re : ℝ) * u - (x.im : ℝ) * v := by
    intro x
    simp [Complex.mul_re, u, v]
  have hwn : T₂ ^ k < ‖w‖ := by
    rw [hw, norm_pow]
    exact pow_lt_pow_left₀ (hnorm T₂ z hz) hT₂.le (by omega)
  have hw2 : ‖w‖ ^ 2 = u ^ 2 + v ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hcardI : I.card = 2 * ⌊2*T₁⌋₊ + 1 := by
    rw [hI, Int.card_Icc]; omega
  have hTk : 0 < T₂ ^ k := pow_pos hT₂ k
  have hN : ∀ s : ℝ, 0 < |s| → T₂ ^ k ≤ Real.sqrt 2 * |s| →
      ⌊2 * M / |s|⌋₊ ≤ ⌊2 * Real.sqrt 2 * M / T₂ ^ k⌋₊ := by
    intro s hs hTs
    apply Nat.floor_le_floor
    rw [div_le_div_iff₀ hs hTk]
    calc 2 * M * T₂ ^ k ≤ 2 * M * (Real.sqrt 2 * |s|) :=
          mul_le_mul_of_nonneg_left hTs (by linarith)
      _ = 2 * Real.sqrt 2 * M * |s| := by ring
  have hT : ∀ s t : ℝ, |t| ≤ |s| → ‖w‖ ^ 2 = s ^ 2 + t ^ 2 → T₂ ^ k ≤ Real.sqrt 2 * |s| := by
    intro s t hst hw2'
    have hts : t ^ 2 ≤ s ^ 2 := sq_le_sq.mpr hst
    by_contra hcon
    push_neg at hcon
    have h0 : 0 ≤ Real.sqrt 2 * |s| := by positivity
    have hsq : (Real.sqrt 2 * |s|) ^ 2 = 2 * s ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), sq_abs]
    have h1 : (Real.sqrt 2 * |s|) ^ 2 < (T₂ ^ k) ^ 2 := pow_lt_pow_left₀ hcon h0 two_ne_zero
    have h2 : (T₂ ^ k) ^ 2 < ‖w‖ ^ 2 := pow_lt_pow_left₀ hwn hTk.le two_ne_zero
    linarith
  have hpos : ∀ s : ℝ, T₂ ^ k ≤ Real.sqrt 2 * |s| → 0 < |s| := by
    intro s hs
    by_contra h
    push_neg at h
    have : |s| = 0 := le_antisymm h (abs_nonneg s)
    rw [this, mul_zero] at hs
    linarith
  have hmaps : Set.MapsTo (fun x : GaussianInt => (x.re, x.im))
      ((annulus T₁).filter fun x : GaussianInt => |((x : ℂ) * w).re| ≤ M)
      ((I ×ˢ I).filter fun p : ℤ × ℤ => |(p.1 : ℝ) * u - (p.2 : ℝ) * v| ≤ M) := by
    intro x hx
    obtain ⟨hxa, hxP⟩ := Finset.mem_filter.mp hx
    obtain ⟨h1, h2⟩ := hbox T₁ x hxa
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, ?_⟩
    show |(x.re : ℝ) * u - (x.im : ℝ) * v| ≤ M
    rw [← hre]
    exact hxP
  have hinj : Set.InjOn (fun x : GaussianInt => (x.re, x.im))
      ((annulus T₁).filter fun x : GaussianInt => |((x : ℂ) * w).re| ≤ M) := by
    intro x _ y _ h
    simp only [Prod.mk.injEq] at h
    exact Zsqrtd.ext h.1 h.2
  refine (Finset.card_le_card_of_injOn _ hmaps hinj).trans ?_
  rcases le_total |v| |u| with huv | hvu
  · have hTu := hT u v huv hw2
    have hu0 := hpos u hTu
    calc ((I ×ˢ I).filter fun p : ℤ × ℤ => |(p.1 : ℝ) * u - (p.2 : ℝ) * v| ≤ M).card
        = ∑ b ∈ I, (I.filter fun a : ℤ => |(a : ℝ) * u - (b : ℝ) * v| ≤ M).card := by
          rw [Finset.card_filter, Finset.sum_product_right]
          simp only [Finset.card_filter]
      _ ≤ ∑ b ∈ I, (⌊2 * Real.sqrt 2 * M / T₂ ^ k⌋₊ + 1) := by
          refine Finset.sum_le_sum fun b _ => ?_
          have := hint I u ((b : ℝ) * v) hu0
          have := hN u hu0 hTu
          omega
      _ = (2 * ⌊2*T₁⌋₊ + 1) * (⌊2 * Real.sqrt 2 * M / T₂ ^ k⌋₊ + 1) := by
          rw [Finset.sum_const, hcardI, smul_eq_mul]
  · have hTv := hT v u hvu (by rw [hw2]; ring)
    have hv0 := hpos v hTv
    have hsw : ∀ a b : ℤ, |(a : ℝ) * u - (b : ℝ) * v| = |(b : ℝ) * v - (a : ℝ) * u| :=
      fun a b => abs_sub_comm _ _
    calc ((I ×ˢ I).filter fun p : ℤ × ℤ => |(p.1 : ℝ) * u - (p.2 : ℝ) * v| ≤ M).card
        = ∑ a ∈ I, (I.filter fun b : ℤ => |(b : ℝ) * v - (a : ℝ) * u| ≤ M).card := by
          rw [Finset.card_filter, Finset.sum_product]
          simp only [Finset.card_filter, hsw]
      _ ≤ ∑ a ∈ I, (⌊2 * Real.sqrt 2 * M / T₂ ^ k⌋₊ + 1) := by
          refine Finset.sum_le_sum fun a _ => ?_
          have := hint I v ((a : ℝ) * u) hv0
          have := hN v hv0 hTv
          omega
      _ = (2 * ⌊2*T₁⌋₊ + 1) * (⌊2 * Real.sqrt 2 * M / T₂ ^ k⌋₊ + 1) := by
          rw [Finset.sum_const, hcardI, smul_eq_mul]
