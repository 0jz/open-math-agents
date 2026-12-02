import OMAStatements.S_mo_196474

open OMA.S_mo_196474

private lemma norm_smul_padicInt {p : ℕ} [Fact p.Prime] (c : ℤ_[p]) (x : ℚ_[p]) :
    ‖c • x‖ = ‖(c : ℚ_[p])‖ * ‖x‖ := by
  change ‖(c : ℚ_[p]) * x‖ = ‖(c : ℚ_[p])‖ * ‖x‖
  exact norm_mul _ _

private lemma exists_three_mul_padicInt [Fact (Nat.Prime 3)] {a : ℚ_[3]} (ha : ‖a‖ < 1) :
    ∃ c : ℤ_[3], (c : ℚ_[3]) * 3 = a := by
  by_cases h0 : a = 0
  · exact ⟨0, by simp [h0]⟩
  · have hnorm : ‖a‖ = (3 : ℝ) ^ (-Padic.valuation a) := by
      simpa using Padic.norm_eq_zpow_neg_valuation h0
    have hlt : (3 : ℝ) ^ (-Padic.valuation a) < (3 : ℝ) ^ (0 : ℤ) := by simpa [hnorm] using ha
    have hval_le : -Padic.valuation a ≤ -1 := by
      have hneg : -Padic.valuation a < 0 :=
        (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).mp hlt
      omega
    have hle : ‖a‖ ≤ (3 : ℝ)⁻¹ := by
      rw [hnorm]
      calc (3 : ℝ) ^ (-Padic.valuation a) ≤ (3 : ℝ) ^ (-1 : ℤ) :=
            zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hval_le
        _ = (3 : ℝ)⁻¹ := by norm_num
    have h3norm : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := by simpa using (Padic.norm_p (p := 3))
    have hdiv_le : ‖a / 3‖ ≤ 1 := by
      rw [norm_div, h3norm, div_eq_mul_inv, inv_inv]; linarith
    refine ⟨⟨a / 3, hdiv_le⟩, ?_⟩
    change (a / 3) * 3 = a
    have h3ne : (3 : ℚ_[3]) ≠ 0 := fun h => by rw [h, norm_zero] at h3norm; norm_num at h3norm
    exact div_mul_cancel₀ a h3ne

private def L_cex [Fact (Nat.Prime 3)] : Lattice 3 3 where
  carrier := {x : Fin 3 → ℚ_[3] | (∀ i, ‖x i‖ ≤ 1) ∧ ‖x 0 + x 1 + x 2‖ < 1}
  zero_mem' := ⟨fun _ => by simp, by simp⟩
  add_mem' := fun {a b} ha hb => by
    refine ⟨fun i => (IsUltrametricDist.norm_add_le_max (a i) (b i)).trans (max_le (ha.1 i) (hb.1 i)), ?_⟩
    have hsum : (a + b) 0 + (a + b) 1 + (a + b) 2 = (a 0 + a 1 + a 2) + (b 0 + b 1 + b 2) := by
      simp [Pi.add_apply]; ring
    rw [hsum]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha.2 hb.2)
  smul_mem' := fun c {x} hx => by
    refine ⟨fun i => ?_, ?_⟩
    · rw [Pi.smul_apply, norm_smul_padicInt]
      nlinarith [c.2, hx.1 i, norm_nonneg (c : ℚ_[3]), norm_nonneg (x i)]
    · have hsum : (c • x) 0 + (c • x) 1 + (c • x) 2 = c • (x 0 + x 1 + x 2) := by
        change (c : ℚ_[3]) * x 0 + (c : ℚ_[3]) * x 1 + (c : ℚ_[3]) * x 2 =
          (c : ℚ_[3]) * (x 0 + x 1 + x 2); ring
      rw [hsum, norm_smul_padicInt]
      nlinarith [c.2, hx.2, norm_nonneg (c : ℚ_[3]), norm_nonneg (x 0 + x 1 + x 2)]

private def L'_cex [Fact (Nat.Prime 3)] : Lattice 3 3 where
  carrier := {x : Fin 3 → ℚ_[3] | (∀ i, ‖x i‖ ≤ 1) ∧ ‖x 0 - x 1‖ < 1 ∧ ‖x 0 - x 2‖ < 1}
  zero_mem' := ⟨fun _ => by simp, by simp, by simp⟩
  add_mem' := fun {a b} ha hb => by
    refine ⟨fun i => (IsUltrametricDist.norm_add_le_max (a i) (b i)).trans (max_le (ha.1 i) (hb.1 i)), ?_, ?_⟩
    · have h : (a + b) 0 - (a + b) 1 = (a 0 - a 1) + (b 0 - b 1) := by simp [Pi.add_apply]; ring
      rw [h]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha.2.1 hb.2.1)
    · have h : (a + b) 0 - (a + b) 2 = (a 0 - a 2) + (b 0 - b 2) := by simp [Pi.add_apply]; ring
      rw [h]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha.2.2 hb.2.2)
  smul_mem' := fun c {x} hx => by
    refine ⟨fun i => ?_, ?_, ?_⟩
    · rw [Pi.smul_apply, norm_smul_padicInt]
      nlinarith [c.2, hx.1 i, norm_nonneg (c : ℚ_[3]), norm_nonneg (x i)]
    · have h : (c • x) 0 - (c • x) 1 = c • (x 0 - x 1) := by
        change (c : ℚ_[3]) * x 0 - (c : ℚ_[3]) * x 1 = (c : ℚ_[3]) * (x 0 - x 1); ring
      rw [h, norm_smul_padicInt]
      nlinarith [c.2, hx.2.1, norm_nonneg (c : ℚ_[3]), norm_nonneg (x 0 - x 1)]
    · have h : (c • x) 0 - (c • x) 2 = c • (x 0 - x 2) := by
        change (c : ℚ_[3]) * x 0 - (c : ℚ_[3]) * x 2 = (c : ℚ_[3]) * (x 0 - x 2); ring
      rw [h, norm_smul_padicInt]
      nlinarith [c.2, hx.2.2, norm_nonneg (c : ℚ_[3]), norm_nonneg (x 0 - x 2)]

private lemma span_top_of_three_single [Fact (Nat.Prime 3)] (L : Lattice 3 3)
    (h3 : ∀ i : Fin 3, (3 : ℚ_[3]) • Pi.single i (1 : ℚ_[3]) ∈ L) :
    Submodule.span ℚ_[3] (L : Set (Fin 3 → ℚ_[3])) = ⊤ := by
  have h3ne : (3 : ℚ_[3]) ≠ 0 := by
    intro h
    have hnorm : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := by simpa using (Padic.norm_p (p := 3))
    rw [h, norm_zero] at hnorm; norm_num at hnorm
  rw [eq_top_iff]
  intro x _
  have hsingle : ∀ i : Fin 3, Pi.single i (1 : ℚ_[3]) ∈ Submodule.span ℚ_[3] (L : Set (Fin 3 → ℚ_[3])) := by
    intro i
    have hsmul := Submodule.smul_mem _ (3 : ℚ_[3])⁻¹ (Submodule.subset_span (h3 i))
    rwa [inv_smul_smul₀ h3ne] at hsmul
  have hx : x = ∑ i : Fin 3, x i • Pi.single i (1 : ℚ_[3]) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [hx]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (x i) (hsingle i)

private lemma norm_eq_one_of_le_and_inv_le [Fact (Nat.Prime 3)] (a : ℚ_[3]ˣ)
    (h1 : ‖(a : ℚ_[3])‖ ≤ 1) (h2 : ‖((a : ℚ_[3]))⁻¹‖ ≤ 1) : ‖(a : ℚ_[3])‖ = 1 := by
  have hmul : ‖(a : ℚ_[3])‖ * ‖((a : ℚ_[3]))⁻¹‖ = 1 := by
    rw [← norm_mul, mul_inv_cancel₀ (Units.ne_zero a), norm_one]
  nlinarith [norm_nonneg (a : ℚ_[3]), norm_nonneg ((a : ℚ_[3]))⁻¹]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_196474.main) := by
  classical
  intro hmain
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h3norm : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := by simpa using (Padic.norm_p (p := 3))
  have hL_full : Full L_cex := by
    constructor
    · rw [Module.Finite.iff_fg]
      let v0 : Fin 3 → ℚ_[3] := ![1, 0, -1]
      let v1 : Fin 3 → ℚ_[3] := ![0, 1, -1]
      let v2 : Fin 3 → ℚ_[3] := ![0, 0, 3]
      refine ⟨{v0, v1, v2}, le_antisymm ?_ ?_⟩
      · rw [Submodule.span_le]
        intro x hx
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨fun i => by fin_cases i <;> simp [v0], by simp [v0]⟩
        · exact ⟨fun i => by fin_cases i <;> simp [v1], by simp [v1]⟩
        · exact ⟨fun i => by fin_cases i <;> simp [v2, h3norm]; norm_num,
            by simp [v2, h3norm]; norm_num⟩
      · intro x hx
        let c0 : ℤ_[3] := ⟨x 0, hx.1 0⟩
        let c1 : ℤ_[3] := ⟨x 1, hx.1 1⟩
        obtain ⟨c2, hc2⟩ := exists_three_mul_padicInt hx.2
        have hdecomp : x = c0 • v0 + c1 • v1 + c2 • v2 := by
          ext i; fin_cases i
          · change x 0 = x 0 * 1 + x 1 * 0 + (c2 : ℚ_[3]) * 0; ring
          · change x 1 = x 0 * 0 + x 1 * 1 + (c2 : ℚ_[3]) * 0; ring
          · change x 2 = x 0 * (-1) + x 1 * (-1) + (c2 : ℚ_[3]) * 3; rw [hc2]; ring
        rw [hdecomp]
        refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
        · exact Submodule.smul_mem _ c0 (Submodule.subset_span (by simp))
        · exact Submodule.smul_mem _ c1 (Submodule.subset_span (by simp))
        · exact Submodule.smul_mem _ c2 (Submodule.subset_span (by simp))
    · refine span_top_of_three_single L_cex fun i => ⟨fun j => ?_, ?_⟩
      · fin_cases i <;> fin_cases j <;> simp [h3norm] <;> norm_num
      · fin_cases i <;> simp [h3norm] <;> norm_num
  have hL'_full : Full L'_cex := by
    constructor
    · rw [Module.Finite.iff_fg]
      let w0 : Fin 3 → ℚ_[3] := ![1, 1, 1]
      let w1 : Fin 3 → ℚ_[3] := ![0, -3, 0]
      let w2 : Fin 3 → ℚ_[3] := ![0, 0, -3]
      refine ⟨{w0, w1, w2}, le_antisymm ?_ ?_⟩
      · rw [Submodule.span_le]
        intro x hx
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨fun i => by fin_cases i <;> simp [w0], by simp [w0], by simp [w0]⟩
        · exact ⟨fun i => by fin_cases i <;> simp [w1, h3norm]; norm_num,
            by simp [w1, h3norm]; norm_num, by simp [w1]⟩
        · exact ⟨fun i => by fin_cases i <;> simp [w2, h3norm]; norm_num,
            by simp [w2], by simp [w2, h3norm]; norm_num⟩
      · intro x hx
        let c0 : ℤ_[3] := ⟨x 0, hx.1 0⟩
        obtain ⟨c1, hc1⟩ := exists_three_mul_padicInt hx.2.1
        obtain ⟨c2, hc2⟩ := exists_three_mul_padicInt hx.2.2
        have hdecomp : x = c0 • w0 + c1 • w1 + c2 • w2 := by
          ext i; fin_cases i
          · change x 0 = x 0 * 1 + (c1 : ℚ_[3]) * 0 + (c2 : ℚ_[3]) * 0; ring
          · change x 1 = x 0 * 1 + (c1 : ℚ_[3]) * (-3) + (c2 : ℚ_[3]) * 0; linear_combination hc1
          · change x 2 = x 0 * 1 + (c1 : ℚ_[3]) * 0 + (c2 : ℚ_[3]) * (-3); linear_combination hc2
        rw [hdecomp]
        refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
        · exact Submodule.smul_mem _ c0 (Submodule.subset_span (by simp))
        · exact Submodule.smul_mem _ c1 (Submodule.subset_span (by simp))
        · exact Submodule.smul_mem _ c2 (Submodule.subset_span (by simp))
    · refine span_top_of_three_single L'_cex fun i => ⟨fun j => ?_, ?_, ?_⟩
      · fin_cases i <;> fin_cases j <;> simp [h3norm] <;> norm_num
      · fin_cases i <;> simp [h3norm] <;> norm_num
      · fin_cases i <;> simp [h3norm] <;> norm_num
  have hstab_L : ∀ u : Fin 3 → ℚ_[3]ˣ,
      Related u L_cex L_cex ↔
        (∀ i, ‖(u i : ℚ_[3])‖ = 1) ∧ ‖(u 0 : ℚ_[3]) - (u 1 : ℚ_[3])‖ < 1 ∧
          ‖(u 0 : ℚ_[3]) - (u 2 : ℚ_[3])‖ < 1 := by
    intro u
    constructor
    · intro hu
      have h01 : (![1, -1, 0] : Fin 3 → ℚ_[3]) ∈ L_cex := ⟨fun i => by fin_cases i <;> simp, by simp⟩
      have h02 : (![1, 0, -1] : Fin 3 → ℚ_[3]) ∈ L_cex := ⟨fun i => by fin_cases i <;> simp, by simp⟩
      have hu01 := (hu ![1, -1, 0]).mp h01
      have hu02 := (hu ![1, 0, -1]).mp h02
      have hinv01 : (fun i => ((u i : ℚ_[3]))⁻¹ * (![1, -1, 0] : Fin 3 → ℚ_[3]) i) ∈ L_cex := by
        rw [hu]
        have heq : (fun i => (u i : ℚ_[3]) * (((u i : ℚ_[3]))⁻¹ * (![1, -1, 0] : Fin 3 → ℚ_[3]) i)) =
            ![1, -1, 0] := by ext i; rw [← mul_assoc, mul_inv_cancel₀ (Units.ne_zero (u i)), one_mul]
        rwa [heq]
      have hinv02 : (fun i => ((u i : ℚ_[3]))⁻¹ * (![1, 0, -1] : Fin 3 → ℚ_[3]) i) ∈ L_cex := by
        rw [hu]
        have heq : (fun i => (u i : ℚ_[3]) * (((u i : ℚ_[3]))⁻¹ * (![1, 0, -1] : Fin 3 → ℚ_[3]) i)) =
            ![1, 0, -1] := by ext i; rw [← mul_assoc, mul_inv_cancel₀ (Units.ne_zero (u i)), one_mul]
        rwa [heq]
      refine ⟨fun i => norm_eq_one_of_le_and_inv_le (u i) ?_ ?_,
        by simpa [sub_eq_add_neg] using hu01.2, by simpa [sub_eq_add_neg] using hu02.2⟩
      · fin_cases i
        · simpa using hu01.1 0
        · simpa using hu01.1 1
        · simpa using hu02.1 2
      · fin_cases i
        · simpa using hinv01.1 0
        · simpa using hinv01.1 1
        · simpa using hinv02.1 2
    · rintro ⟨hnorm, h01, h02⟩ x
      have hux_norm : ∀ i, ‖(u i : ℚ_[3]) * x i‖ = ‖x i‖ := fun i => by rw [norm_mul, hnorm i, one_mul]
      have haux : ∀ y : Fin 3 → ℚ_[3], (∀ i, ‖y i‖ ≤ 1) →
          (‖y 0 + y 1 + y 2‖ < 1 ↔
            ‖(u 0 : ℚ_[3]) * y 0 + (u 1 : ℚ_[3]) * y 1 + (u 2 : ℚ_[3]) * y 2‖ < 1) := by
        intro y hy
        have hdiff_lt : ‖((u 1 : ℚ_[3]) - (u 0 : ℚ_[3])) * y 1 +
            ((u 2 : ℚ_[3]) - (u 0 : ℚ_[3])) * y 2‖ < 1 := by
          have ht1 : ‖((u 1 : ℚ_[3]) - (u 0 : ℚ_[3])) * y 1‖ < 1 := by
            rw [norm_mul, norm_sub_rev]
            nlinarith [hy 1, norm_nonneg (y 1), norm_nonneg ((u 0 : ℚ_[3]) - (u 1 : ℚ_[3]))]
          have ht2 : ‖((u 2 : ℚ_[3]) - (u 0 : ℚ_[3])) * y 2‖ < 1 := by
            rw [norm_mul, norm_sub_rev]
            nlinarith [hy 2, norm_nonneg (y 2), norm_nonneg ((u 0 : ℚ_[3]) - (u 2 : ℚ_[3]))]
          exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ht1 ht2)
        have hident : (u 0 : ℚ_[3]) * y 0 + (u 1 : ℚ_[3]) * y 1 + (u 2 : ℚ_[3]) * y 2 =
            (u 0 : ℚ_[3]) * (y 0 + y 1 + y 2) +
              (((u 1 : ℚ_[3]) - (u 0 : ℚ_[3])) * y 1 + ((u 2 : ℚ_[3]) - (u 0 : ℚ_[3])) * y 2) := by ring
        have hmain_norm : ‖(u 0 : ℚ_[3]) * (y 0 + y 1 + y 2)‖ = ‖y 0 + y 1 + y 2‖ := by
          rw [norm_mul, hnorm 0, one_mul]
        constructor
        · intro hlt; rw [hident]
          exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (by rwa [hmain_norm]) hdiff_lt)
        · intro hlt
          have hrev : (u 0 : ℚ_[3]) * (y 0 + y 1 + y 2) =
              ((u 0 : ℚ_[3]) * y 0 + (u 1 : ℚ_[3]) * y 1 + (u 2 : ℚ_[3]) * y 2) +
                -(((u 1 : ℚ_[3]) - (u 0 : ℚ_[3])) * y 1 + ((u 2 : ℚ_[3]) - (u 0 : ℚ_[3])) * y 2) := by
            linear_combination -hident
          rw [← hmain_norm, hrev]
          exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hlt (by rw [norm_neg]; exact hdiff_lt))
      constructor
      · intro hx; exact ⟨fun i => by rw [hux_norm i]; exact hx.1 i, (haux x hx.1).mp hx.2⟩
      · intro hux
        have hx1 : ∀ i, ‖x i‖ ≤ 1 := fun i => by rw [← hux_norm i]; exact hux.1 i
        exact ⟨hx1, (haux x hx1).mpr hux.2⟩
  have hstab_L' : ∀ u : Fin 3 → ℚ_[3]ˣ,
      Related u L'_cex L'_cex ↔
        (∀ i, ‖(u i : ℚ_[3])‖ = 1) ∧ ‖(u 0 : ℚ_[3]) - (u 1 : ℚ_[3])‖ < 1 ∧
          ‖(u 0 : ℚ_[3]) - (u 2 : ℚ_[3])‖ < 1 := by
    intro u
    constructor
    · intro hu
      have h111 : (![1, 1, 1] : Fin 3 → ℚ_[3]) ∈ L'_cex := ⟨fun i => by fin_cases i <;> simp, by simp, by simp⟩
      have hu1 := (hu ![1, 1, 1]).mp h111
      have hinv1 : (fun i => ((u i : ℚ_[3]))⁻¹) ∈ L'_cex := by
        rw [hu]
        have heq : (fun i => (u i : ℚ_[3]) * ((u i : ℚ_[3]))⁻¹) = ![1, 1, 1] := by
          ext i; fin_cases i <;> simp
        rwa [heq]
      refine ⟨fun i => norm_eq_one_of_le_and_inv_le (u i) ?_ (hinv1.1 i),
        by simpa using hu1.2.1, by simpa using hu1.2.2⟩
      fin_cases i
      · simpa using hu1.1 0
      · simpa using hu1.1 1
      · simpa using hu1.1 2
    · rintro ⟨hnorm, h01, h02⟩ x
      have hux_norm : ∀ i, ‖(u i : ℚ_[3]) * x i‖ = ‖x i‖ := fun i => by rw [norm_mul, hnorm i, one_mul]
      have hpair : ∀ (j : Fin 3), ‖(u 0 : ℚ_[3]) - (u j : ℚ_[3])‖ < 1 →
          ∀ y : Fin 3 → ℚ_[3], (∀ i, ‖y i‖ ≤ 1) →
          (‖y 0 - y j‖ < 1 ↔ ‖(u 0 : ℚ_[3]) * y 0 - (u j : ℚ_[3]) * y j‖ < 1) := by
        intro j h0j y hy
        have hdiff_lt : ‖((u 0 : ℚ_[3]) - (u j : ℚ_[3])) * y j‖ < 1 := by
          rw [norm_mul]; nlinarith [hy j, norm_nonneg (y j), norm_nonneg ((u 0 : ℚ_[3]) - (u j : ℚ_[3]))]
        have hident : (u 0 : ℚ_[3]) * y 0 - (u j : ℚ_[3]) * y j =
            (u 0 : ℚ_[3]) * (y 0 - y j) + ((u 0 : ℚ_[3]) - (u j : ℚ_[3])) * y j := by ring
        have hmain_norm : ‖(u 0 : ℚ_[3]) * (y 0 - y j)‖ = ‖y 0 - y j‖ := by
          rw [norm_mul, hnorm 0, one_mul]
        constructor
        · intro hlt; rw [hident]
          exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (by rwa [hmain_norm]) hdiff_lt)
        · intro hlt
          have hrev : (u 0 : ℚ_[3]) * (y 0 - y j) =
              ((u 0 : ℚ_[3]) * y 0 - (u j : ℚ_[3]) * y j) +
                -(((u 0 : ℚ_[3]) - (u j : ℚ_[3])) * y j) := by linear_combination -hident
          rw [← hmain_norm, hrev]
          exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hlt (by rw [norm_neg]; exact hdiff_lt))
      constructor
      · intro hx; exact ⟨fun i => by rw [hux_norm i]; exact hx.1 i,
          (hpair 1 h01 x hx.1).mp hx.2.1, (hpair 2 h02 x hx.1).mp hx.2.2⟩
      · intro hux
        have hx1 : ∀ i, ‖x i‖ ≤ 1 := fun i => by rw [← hux_norm i]; exact hux.1 i
        exact ⟨hx1, (hpair 1 h01 x hx1).mpr hux.2.1, (hpair 2 h02 x hx1).mpr hux.2.2⟩
  obtain ⟨u, hu⟩ := hmain 3 (by norm_num) 3 L_cex L'_cex hL_full hL'_full
    (fun u => by rw [hstab_L, hstab_L'])
  have hu01 := (hu ![1, -1, 0]).mp ⟨fun i => by fin_cases i <;> simp, by simp⟩
  have hu0_lt : ‖(u 0 : ℚ_[3])‖ < 1 := by simpa using hu01.2.2
  have hinv : (fun i => ((u i : ℚ_[3]))⁻¹) ∈ L_cex := by
    rw [hu]
    have heq : (fun i => (u i : ℚ_[3]) * ((u i : ℚ_[3]))⁻¹) = ![1, 1, 1] := by
      ext i; fin_cases i <;> simp
    rw [heq]
    exact ⟨fun i => by fin_cases i <;> simp, by simp, by simp⟩
  have hmul : ‖(u 0 : ℚ_[3])‖ * ‖((u 0 : ℚ_[3]))⁻¹‖ = 1 := by
    rw [← norm_mul, mul_inv_cancel₀ (Units.ne_zero (u 0)), norm_one]
  nlinarith [hinv.1 0, norm_nonneg ((u 0 : ℚ_[3]))⁻¹, norm_nonneg (u 0 : ℚ_[3])]
