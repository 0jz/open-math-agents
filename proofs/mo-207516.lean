import OMAStatements.S_mo_207516

open scoped Pointwise BigOperators
open Set MeasureTheory MvPolynomial
open OMA.S_mo_207516

namespace OMA
abbrev W := Fin 2 → ℝ
abbrev P := MvPolynomial (Fin 2) ℝ
noncomputable def e : W := ![2, 1]
noncomputable def f : W := ![1, 2]

lemma e_nn : 0 ≤ e := by intro k; fin_cases k <;> norm_num [e]
lemma f_nn : 0 ≤ f := by intro k; fin_cases k <;> norm_num [f]

lemma pair_eval (s : ℝ) :
    ((s • e + (1-s) • f) 0 * (s • f + (1-s) • e) 1 +
      (s • f + (1-s) • e) 0 * (s • e + (1-s) • f) 1) / 2 =
      ((1+s)^2 + (2-s)^2) / 2 := by
  simp [e, f, Pi.add_apply, smul_eq_mul]
  ring

lemma fail_pair {E : Type} [Add E] [SMul ℝ E] (m : (Fin 2 → E) → ℝ)
    (x y : E) (C : Fin 2 → E)
    (h : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      m ![s • x + (1-s) • y, s • y + (1-s) • x] = ((1+s)^2 + (2-s)^2) / 2) :
    ¬ ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun s : ℝ =>
      (m (fill 2 1 1 (s • x + (1-s) • y) (s • y + (1-s) • x) C)) ^
      ((1 : ℝ) / ((1 + 1 : ℕ) : ℝ))) := by
  have aux (s : ℝ) : fill 2 1 1 (s • x + (1-s) • y) (s • y + (1-s) • x) C =
      ![s • x + (1-s) • y, s • y + (1-s) • x] := by
    funext k
    fin_cases k <;> norm_num [fill]
  intro hc
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hh : (1/2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hc₀ := hc.2
  have hc' := hc₀ (x := 0) (y := 1) h0 h1
    (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
  have hv : (1/2 : ℝ) • (0 : ℝ) + (1/2 : ℝ) • (1 : ℝ) = 1/2 := by norm_num [smul_eq_mul]
  simp only [aux] at hc'
  rw [hv, h 0 h0, h 1 h1, h (1/2) hh] at hc'
  have ht : Real.rpow (9/4 : ℝ) (1/2 : ℝ) < Real.rpow (5/2 : ℝ) (1/2 : ℝ) :=
    Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
  norm_num [smul_eq_mul] at hc' ht
  linarith

noncomputable def expTwo : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ => 1)

noncomputable def poly (u v : W) : P :=
  (C (u 0) * X 0 + C (v 0) * X 1) * (C (u 1) * X 0 + C (v 1) * X 1)

lemma poly_coeff (u v : W) :
    coeff expTwo (poly u v) = u 0 * v 1 + v 0 * u 1 := by
  classical
  have h : expTwo = Finsupp.single 0 1 + Finsupp.single 1 1 := by
    apply Finsupp.ext
    intro k
    have hk : expTwo k = 1 := congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (fun _ : Fin 2 => (1 : ℕ))) k
    rw [hk]
    fin_cases k <;> norm_num [Finsupp.add_apply, Finsupp.single_apply]
  have h0 : Finsupp.single (0 : Fin 2) (1 : ℕ) + Finsupp.single 0 1 ≠ expTwo := by
    intro eq
    have ee := congrArg (fun d : Fin 2 →₀ ℕ => d 0) (eq.trans h)
    norm_num [Finsupp.add_apply, Finsupp.single_apply] at ee
  have h1 : Finsupp.single (1 : Fin 2) (1 : ℕ) + Finsupp.single 1 1 ≠ expTwo := by
    intro eq
    have ee := congrArg (fun d : Fin 2 →₀ ℕ => d 1) (eq.trans h)
    norm_num [Finsupp.add_apply, Finsupp.single_apply] at ee
  have h' : Finsupp.single (1 : Fin 2) (1 : ℕ) + Finsupp.single 0 1 = expTwo := by
    rw [h, add_comm]
  simp only [poly, C_mul_X_eq_monomial, add_mul, mul_add, monomial_mul, coeff_add,
    coeff_monomial, h0, h1, h', h.symm, if_false, if_true, zero_add, add_zero]
  exact add_comm _ _

lemma mat_calc (u v : W) :
    mixedDisc 2 ![Matrix.diagonal u, Matrix.diagonal v] =
      (u 0 * v 1 + v 0 * u 1) / 2 := by
  classical
  have he : (∑ k : Fin 2, (X k : P) •
    (![Matrix.diagonal u, Matrix.diagonal v] k).map (C : ℝ → P)) =
    Matrix.diagonal (fun r => C (u r) * (X 0 : P) + C (v r) * X 1) := by
    ext r c
    by_cases hr : r = c
    · subst c
      simp [Fin.sum_univ_two, smul_eq_mul, mul_comm]
    · simp [Fin.sum_univ_two, hr]
  unfold mixedDisc
  rw [he, Matrix.det_diagonal, Fin.prod_univ_two, ← poly]
  change coeff expTwo (poly u v) / _ = _
  rw [poly_coeff]
  norm_num [Nat.factorial]

lemma diag_mix (u v : W) (s : ℝ) :
    s • Matrix.diagonal u + (1-s) • Matrix.diagonal v =
      Matrix.diagonal (s • u + (1-s) • v) := by
  ext r c
  by_cases h : r = c
  · subst c
    simp
  · simp [h]

lemma mat_pair (s : ℝ) :
    mixedDisc 2 ![s • Matrix.diagonal e + (1-s) • Matrix.diagonal f,
      s • Matrix.diagonal f + (1-s) • Matrix.diagonal e] =
      ((1+s)^2 + (2-s)^2) / 2 := by
  rw [diag_mix, diag_mix, mat_calc, pair_eval]

abbrev box (w : W) : Set W := Set.Icc 0 w

lemma box_ad (w : W) (hw : 0 ≤ w) : IsBody 2 (box w) :=
  ⟨⟨0, le_rfl, hw⟩, isCompact_Icc, convex_Icc _ _⟩

lemma box_add (u v : W) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    box u + box v = box (u + v) := by
  ext x
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨add_nonneg ha.1 hb.1, add_le_add ha.2 hb.2⟩
  · intro hx
    let a : W := fun k => min (x k) (u k)
    have ha0 : 0 ≤ a := fun k => le_min (hx.1 k) (hu k)
    have hau : a ≤ u := fun k => min_le_right _ _
    have hax : a ≤ x := fun k => min_le_left _ _
    refine ⟨a, ⟨ha0, hau⟩, x - a, ⟨sub_nonneg.mpr hax, ?_⟩, by abel_nf⟩
    intro k
    change x k - min (x k) (u k) ≤ v k
    have h := hx.2 k
    change x k ≤ u k + v k at h
    rw [sub_le_iff_le_add', ← min_add_add_right]
    exact le_min (le_add_of_nonneg_right (hv k)) h

lemma box_smul (u : W) (hu : 0 ≤ u) (s : ℝ) (hs : 0 ≤ s) :
    s • box u = box (s • u) := by
  rcases hs.eq_or_lt with h | h
  · subst s
    have hn : (box u).Nonempty := ⟨0, le_rfl, hu⟩
    rw [Set.zero_smul_set hn, zero_smul, box, Set.Icc_self]
    rfl
  · ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨smul_nonneg h.le ha.1, smul_le_smul_of_nonneg_left ha.2 h.le⟩
    · intro hx
      refine ⟨s⁻¹ • x, ⟨smul_nonneg (inv_nonneg.mpr h.le) hx.1, ?_⟩, ?_⟩
      · simpa [smul_smul, inv_mul_cancel₀ h.ne'] using
          smul_le_smul_of_nonneg_left hx.2 (inv_nonneg.mpr h.le)
      · simp [smul_smul, mul_inv_cancel₀ h.ne']

lemma volume_box (w : W) (hw : 0 ≤ w) : (volume (box w)).toReal = w 0 * w 1 := by
  rw [box, Real.volume_Icc_pi_toReal hw, Fin.prod_univ_two]
  simp

lemma vol_calc (u v : W) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    mixedVol 2 ![box u, box v] = (u 0 * v 1 + v 0 * u 1) / 2 := by
  have hp : (Finset.univ : Finset (Fin 2)).powerset =
      ({∅, {0}, {1}, {0, 1}} : Finset (Finset (Fin 2))) := by decide
  unfold mixedVol
  rw [hp]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty,
    Matrix.cons_val_zero, Matrix.cons_val_one, Finset.card_empty, Finset.card_singleton,
    Finset.card_insert_of_notMem]
  rw [box_add u v hu hv, volume_box _ hu, volume_box _ hv, volume_box _ (add_nonneg hu hv)]
  have hz : (0 : Set W) = box 0 := by rw [box, Set.Icc_self]; rfl
  rw [hz, volume_box _ le_rfl]
  norm_num [Nat.factorial, Pi.add_apply]
  ring

lemma box_pair (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    mixedVol 2 ![s • box e + (1-s) • box f, s • box f + (1-s) • box e] =
      ((1+s)^2 + (2-s)^2) / 2 := by
  have h0 : 0 ≤ s := hs.1
  have h1 : 0 ≤ 1-s := sub_nonneg.mpr hs.2
  have he0 := smul_nonneg h0 e_nn
  have hf0 := smul_nonneg h0 f_nn
  have he1 := smul_nonneg h1 e_nn
  have hf1 := smul_nonneg h1 f_nn
  rw [box_smul e e_nn _ h0, box_smul f f_nn _ h1,
    box_smul f f_nn _ h0, box_smul e e_nn _ h1,
    box_add _ _ he0 hf1, box_add _ _ hf0 he1,
    vol_calc _ _ (add_nonneg he0 hf1) (add_nonneg hf0 he1), pair_eval]
end OMA

open OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_207516.main) := by
  intro h
  rcases h with h | h | h
  · have he := Matrix.isSymm_diagonal e
    have hf := Matrix.isSymm_diagonal f
    exact fail_pair (mixedDisc 2) _ _ _ (fun s _ => mat_pair s)
      (h 2 1 1 (by decide) (by decide) (by decide) _ _ _ _
        (fun _ => Matrix.diagonal e) he hf hf he (fun _ => he))
  · have he := Matrix.PosSemidef.diagonal e_nn
    have hf := Matrix.PosSemidef.diagonal f_nn
    exact fail_pair (mixedDisc 2) _ _ _ (fun s _ => mat_pair s)
      (h 2 1 1 (by decide) (by decide) (by decide) _ _ _ _
        (fun _ => Matrix.diagonal e) he hf hf he (fun _ => he))
  · have he := box_ad e e_nn
    have hf := box_ad f f_nn
    exact fail_pair (mixedVol 2) _ _ _ box_pair
      (h 2 1 1 (by decide) (by decide) (by decide) _ _ _ _
        (fun _ => box e) he hf hf he (fun _ => he))
