import OMAStatements.S_mo_356802

open OMA.S_mo_356802

theorem OMA.solution : type_of% @OMA.S_mo_356802.main := by
  rintro ⟨c, hc, N₀, h⟩
  set m : ℕ := ⌈6 / c ^ 2⌉₊ + N₀ + 1 with hm
  have hm1 : 1 ≤ m := by omega
  have hmN : N₀ ≤ m := by omega
  have hmR : (0:ℝ) < m := by exact_mod_cast hm1
  have hcm : 6 < c ^ 2 * m := by
    have h1 : 6 / c ^ 2 ≤ (⌈6 / c ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈6 / c ^ 2⌉₊ : ℝ) < m := by
      have : ⌈6 / c ^ 2⌉₊ < m := by omega
      exact_mod_cast this
    have hc2 : 0 < c ^ 2 := by positivity
    have : 6 / c ^ 2 < m := lt_of_le_of_lt h1 h2
    rw [div_lt_iff₀ hc2] at this
    linarith
  have hn2 : ∀ a b a' b' : ℝ,
      ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2)) - !₂[a', b']‖ ^ 2 = (a - a') ^ 2 + (b - b') ^ 2 := by
    intro a b a' b'
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hn1 : ∀ a b : ℝ, ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = a ^ 2 + b ^ 2 := by
    intro a b
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  let e : Fin (m ^ 2) × Fin (m ^ 3) ≃ Fin (m ^ 2 * m ^ 3) := finProdFinEquiv
  let y : Fin (m ^ 2) × Fin (m ^ 3) → EuclideanSpace ℝ (Fin 2) :=
    fun p => !₂[2 * ((p.1 : ℕ) : ℝ), ((p.2 : ℕ) : ℝ) * Real.sqrt 2 / m]
  let x : Fin (m ^ 2 * m ^ 3) → EuclideanSpace ℝ (Fin 2) := fun i => y (e.symm i)
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have hdist : ∀ p q : Fin (m ^ 2) × Fin (m ^ 3), ‖y p - y q‖ ^ 2 =
      4 * (((p.1 : ℕ) : ℝ) - ((q.1 : ℕ) : ℝ)) ^ 2 +
        2 * (((p.2 : ℕ) : ℝ) - ((q.2 : ℕ) : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by
    intro p q
    simp only [y]
    rw [hn2]
    field_simp
    rw [Real.sq_sqrt (by norm_num)]
    ring
  have hnat : ∀ a b : ℕ, a ≠ b → 1 ≤ ((a : ℝ) - (b : ℝ)) ^ 2 := by
    intro a b hab
    rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
    · have : (a : ℝ) + 1 ≤ b := by exact_mod_cast hlt
      nlinarith
    · have : (b : ℝ) + 1 ≤ a := by exact_mod_cast hlt
      nlinarith
  have hyinj : Function.Injective y := by
    intro p q hpq
    have h0 := hdist p q
    rw [hpq, sub_self, norm_zero] at h0
    have hA := sq_nonneg (((p.1 : ℕ) : ℝ) - ((q.1 : ℕ) : ℝ))
    have hB : 0 ≤ 2 * (((p.2 : ℕ) : ℝ) - ((q.2 : ℕ) : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by positivity
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · by_contra hne
      have := hnat _ _ hne
      nlinarith
    · by_contra hne
      have := hnat _ _ hne
      have h3 : 2 / (m:ℝ) ^ 2 ≤ 2 * (((p.2 : ℕ) : ℝ) - ((q.2 : ℕ) : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by
        apply div_le_div_of_nonneg_right _ (by positivity); linarith
      have h4 : 0 < 2 / (m:ℝ) ^ 2 := by positivity
      nlinarith
  have hinj : Function.Injective x := hyinj.comp e.symm.injective
  have hterm : ∀ p q : Fin (m ^ 2) × Fin (m ^ 3),
      (‖y p - y q‖ ^ 2)⁻¹ ≤ 1 / 4 + (if q.1 = p.1 then (m : ℝ) ^ 2 / 2 else 0) := by
    intro p q
    rw [hdist]
    have hB : 0 ≤ 2 * (((p.2 : ℕ) : ℝ) - ((q.2 : ℕ) : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by positivity
    by_cases hg : q.1 = p.1
    · rw [if_pos hg, hg, sub_self]
      by_cases hk : q.2 = p.2
      · rw [hk, sub_self]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
          add_zero, inv_zero]
        positivity
      · have h1 := hnat _ _ (fun h => hk (Fin.ext h).symm)
        have h3 : 2 / (m:ℝ) ^ 2 ≤ 2 * (((p.2 : ℕ) : ℝ) - ((q.2 : ℕ) : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by
          apply div_le_div_of_nonneg_right _ (by positivity); linarith
        have h4 : 0 < 2 / (m:ℝ) ^ 2 := by positivity
        have h5 : (4 * (0:ℝ) ^ 2 + 2 * (((p.2 : ℕ) : ℝ) - ((q.2 : ℕ) : ℝ)) ^ 2 / (m : ℝ) ^ 2)⁻¹
            ≤ (2 / (m:ℝ) ^ 2)⁻¹ := inv_anti₀ h4 (by linarith)
        rw [inv_div] at h5
        linarith
    · rw [if_neg hg]
      have h1 := hnat _ _ (fun h => hg (Fin.ext h).symm)
      have h5 : (4 * (((p.1 : ℕ) : ℝ) - ((q.1 : ℕ) : ℝ)) ^ 2 +
          2 * (((p.2 : ℕ) : ℝ) - ((q.2 : ℕ) : ℝ)) ^ 2 / (m : ℝ) ^ 2)⁻¹ ≤ (4:ℝ)⁻¹ :=
        inv_anti₀ (by norm_num) (by linarith)
      linarith
  have hNR : ((m ^ 2 * m ^ 3 : ℕ) : ℝ) = (m : ℝ) ^ 5 := by push_cast; ring
  have hinner : ∀ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), (‖x i - x j‖ ^ 2)⁻¹
      ≤ 3 / 4 * (m : ℝ) ^ 5 := by
    intro i
    calc ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), (‖x i - x j‖ ^ 2)⁻¹
        ≤ ∑ j, (‖x i - x j‖ ^ 2)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => by positivity)
      _ = ∑ q, (‖y (e.symm i) - y q‖ ^ 2)⁻¹ := by
          rw [← e.sum_comp]
          simp only [x, Equiv.symm_apply_apply]
      _ ≤ ∑ q : Fin (m ^ 2) × Fin (m ^ 3),
            (1 / 4 + (if q.1 = (e.symm i).1 then (m : ℝ) ^ 2 / 2 else 0)) :=
          Finset.sum_le_sum fun q _ => hterm _ q
      _ = (m : ℝ) ^ 5 / 4 + (m : ℝ) ^ 3 * ((m : ℝ) ^ 2 / 2) := by
          have hite : ∑ q : Fin (m ^ 2) × Fin (m ^ 3),
              (if q.1 = (e.symm i).1 then (m : ℝ) ^ 2 / 2 else 0) = (m : ℝ) ^ 3 * ((m : ℝ) ^ 2 / 2) := by
            rw [Fintype.sum_prod_type, Finset.sum_eq_single (e.symm i).1]
            · simp only [if_pos rfl, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul]
              push_cast
              ring
            · intro b _ hb
              exact Finset.sum_eq_zero fun k _ => if_neg hb
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [Finset.sum_add_distrib, hite]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul]
          push_cast
          ring
      _ = 3 / 4 * (m : ℝ) ^ 5 := by ring
  have hF : F x ≤ 1 := by
    unfold F
    rw [hNR]
    have hsum : ∑ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), (‖x i - x j‖ ^ 2)⁻¹
        ≤ ∑ _i : Fin (m ^ 2 * m ^ 3), 3 / 4 * (m : ℝ) ^ 5 := Finset.sum_le_sum fun i _ => hinner i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hNR] at hsum
    have hm5 : 0 < (m : ℝ) ^ 5 := by positivity
    calc 1 / ((m : ℝ) ^ 5) ^ 2 * ∑ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
          (‖x i - x j‖ ^ 2)⁻¹ ≤ 1 / ((m : ℝ) ^ 5) ^ 2 * ((m : ℝ) ^ 5 * (3 / 4 * (m : ℝ) ^ 5)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 3 / 4 := by field_simp
      _ ≤ 1 := by norm_num
  have hN : m ^ 2 * m ^ 3 ≥ N₀ := by
    have : m ≤ m ^ 2 * m ^ 3 := by
      rw [← pow_add]; exact Nat.le_self_pow (by norm_num) m
    omega
  have hc' := h (m ^ 2 * m ^ 3) hN x hinj hF
  unfold confNorm at hc'
  have hS : ∑ i, ‖x i‖ ^ 2 ≤ 6 * (m : ℝ) ^ 9 := by
    calc ∑ i, ‖x i‖ ^ 2 = ∑ q, ‖y q‖ ^ 2 := by
          rw [← e.sum_comp]
          simp only [x, Equiv.symm_apply_apply]
      _ ≤ ∑ _q : Fin (m ^ 2) × Fin (m ^ 3), 6 * (m : ℝ) ^ 4 := by
          refine Finset.sum_le_sum fun q _ => ?_
          simp only [y]
          rw [hn1]
          have hg : ((q.1 : ℕ) : ℝ) ≤ (m : ℝ) ^ 2 := by
            have := q.1.isLt
            exact_mod_cast this.le
          have hk : ((q.2 : ℕ) : ℝ) ≤ (m : ℝ) ^ 3 := by
            have := q.2.isLt
            exact_mod_cast this.le
          have hg0 : (0:ℝ) ≤ ((q.1 : ℕ) : ℝ) := Nat.cast_nonneg _
          have hk0 : (0:ℝ) ≤ ((q.2 : ℕ) : ℝ) := Nat.cast_nonneg _
          have e1 : (((q.2 : ℕ) : ℝ) * Real.sqrt 2 / m) ^ 2 = 2 * ((q.2 : ℕ) : ℝ) ^ 2 / (m:ℝ) ^ 2 := by
            field_simp
            rw [Real.sq_sqrt (by norm_num)]
          rw [e1]
          have e2 : 2 * ((q.2 : ℕ) : ℝ) ^ 2 / (m:ℝ) ^ 2 ≤ 2 * (m : ℝ) ^ 4 := by
            rw [div_le_iff₀ (by positivity)]
            have : ((q.2 : ℕ) : ℝ) ^ 2 ≤ ((m : ℝ) ^ 3) ^ 2 := pow_le_pow_left₀ hk0 hk 2
            nlinarith
          have e3 : (2 * ((q.1 : ℕ) : ℝ)) ^ 2 ≤ 4 * (m : ℝ) ^ 4 := by
            have : ((q.1 : ℕ) : ℝ) ^ 2 ≤ ((m : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ hg0 hg 2
            nlinarith
          linarith
      _ = 6 * (m : ℝ) ^ 9 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  have hS0 : 0 ≤ ∑ i, ‖x i‖ ^ 2 := Finset.sum_nonneg fun i _ => by positivity
  rw [hNR] at hc'
  have hcN : 0 ≤ c * (m : ℝ) ^ 5 := by positivity
  have hsq : (c * (m : ℝ) ^ 5) ^ 2 ≤ ∑ i, ‖x i‖ ^ 2 := by
    have := pow_le_pow_left₀ hcN hc' 2
    rwa [Real.sq_sqrt hS0] at this
  have hm9 : 0 < (m : ℝ) ^ 9 := by positivity
  have : 6 * (m : ℝ) ^ 9 < (c * (m : ℝ) ^ 5) ^ 2 := by
    have : (c * (m : ℝ) ^ 5) ^ 2 = (c ^ 2 * m) * (m : ℝ) ^ 9 := by ring
    rw [this]
    exact mul_lt_mul_of_pos_right hcm hm9
  linarith
