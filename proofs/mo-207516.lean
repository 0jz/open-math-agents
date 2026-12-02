import OMAStatements.S_mo_207516
import Mathlib

namespace OMA.S_mo_207516

open scoped Pointwise

private lemma not_concave_half_lt_inv_sqrt_two {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) f)
    (h0 : f 0 = (1 / 2 : ℝ) ^ (1 / 2 : ℝ))
    (h1 : f 1 = (1 / 2 : ℝ) ^ (1 / 2 : ℝ))
    (hh : f (1 / 2) = (1 / 4 : ℝ) ^ (1 / 2 : ℝ)) : False := by
  have hineq := hf.2 (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num)
    (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (by norm_num)
  have hmid : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) = 1 / 2 := by norm_num
  rw [hmid, h0, h1, hh] at hineq
  have hlhs : (1 / 2 : ℝ) • ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) +
      (1 / 2 : ℝ) • ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) = (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := by
    simp only [smul_eq_mul]; ring
  rw [hlhs] at hineq
  have hlt : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) < (1 / 2 : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
  linarith

private lemma mixedDisc_fin2_diag (u v w z : ℝ) :
    mixedDisc 2 ![Matrix.diagonal ![u, v], Matrix.diagonal ![w, z]] = (u * z + v * w) / 2 := by
  unfold mixedDisc
  have hsum : (∑ k : Fin 2, (MvPolynomial.X k : MvPolynomial (Fin 2) ℝ) •
      (![Matrix.diagonal ![u, v], Matrix.diagonal ![w, z]] k).map
        (MvPolynomial.C : ℝ → MvPolynomial (Fin 2) ℝ)) =
      !![MvPolynomial.C u * MvPolynomial.X 0 + MvPolynomial.C w * MvPolynomial.X 1, 0;
         0, MvPolynomial.C v * MvPolynomial.X 0 + MvPolynomial.C z * MvPolynomial.X 1] := by
    rw [Fin.sum_univ_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_comm]
  rw [hsum, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_zero, sub_zero, Nat.factorial_two, Nat.cast_ofNat]
  congr 1
  set d : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ : Fin 2 => 1)
  have hd_eq : d = Finsupp.single 0 1 + Finsupp.single 1 1 := by
    ext i
    fin_cases i <;> simp [d]
  have hexp :
      (MvPolynomial.C u * (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) +
        MvPolynomial.C w * MvPolynomial.X 1) *
      (MvPolynomial.C v * MvPolynomial.X 0 + MvPolynomial.C z * MvPolynomial.X 1) =
      MvPolynomial.C (u * v) * (MvPolynomial.X 0 * MvPolynomial.X 0) +
      MvPolynomial.C (u * z + v * w) * (MvPolynomial.X 0 * MvPolynomial.X 1) +
      MvPolynomial.C (w * z) * (MvPolynomial.X 1 * MvPolynomial.X 1) := by
    simp only [map_add, map_mul]
    ring
  rw [hexp, MvPolynomial.coeff_add, MvPolynomial.coeff_add, hd_eq]
  have hc00 : MvPolynomial.coeff (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1)
      (MvPolynomial.C (u * v) * (MvPolynomial.X 0 * MvPolynomial.X 0)) = 0 := by
    rw [← pow_two, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial]
    have hne : Finsupp.single (0 : Fin 2) 2 ≠ Finsupp.single 0 1 + Finsupp.single 1 1 := by
      intro h
      have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
      simp at this
    rw [if_neg hne]
  have hc11 : MvPolynomial.coeff (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1)
      (MvPolynomial.C (w * z) * (MvPolynomial.X 1 * MvPolynomial.X 1)) = 0 := by
    rw [← pow_two, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial]
    have hne : Finsupp.single (1 : Fin 2) 2 ≠ Finsupp.single 0 1 + Finsupp.single 1 1 := by
      intro h
      have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
      simp at this
    rw [if_neg hne]
  have hc01 : MvPolynomial.coeff (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1)
      (MvPolynomial.C (u * z + v * w) * (MvPolynomial.X 0 * MvPolynomial.X 1)) = u * z + v * w := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one,
      MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial, if_pos rfl]
  rw [hc00, hc01, hc11, zero_add, add_zero]

private lemma not_discConcave_of_diag {P : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Prop}
    (h1 : P 2 (Matrix.diagonal ![1, 0])) (h2 : P 2 (Matrix.diagonal ![0, 1])) :
    ¬ DiscConcave P := by
  intro hconc
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  let A' : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
  have hf := hconc 2 1 1 le_rfl le_rfl le_rfl A A' A' A (fun _ => A) h1 h2 h2 h1 (fun _ => h1)
  have hval : ∀ a : ℝ,
      mixedDisc 2 (fill 2 1 1 (a • A + (1 - a) • A') (a • A' + (1 - a) • A) (fun _ => A)) =
        (a ^ 2 + (1 - a) ^ 2) / 2 := by
    intro a
    have hfill : fill 2 1 1 (a • A + (1 - a) • A') (a • A' + (1 - a) • A) (fun _ => A) =
        ![Matrix.diagonal ![a, 1 - a], Matrix.diagonal ![1 - a, a]] := by
      funext k
      fin_cases k
      · ext i j; fin_cases i <;> fin_cases j <;> simp [fill, A, A']
      · ext i j; fin_cases i <;> fin_cases j <;> simp [fill, A, A']
    rw [hfill, mixedDisc_fin2_diag]
    ring
  refine not_concave_half_lt_inv_sqrt_two hf ?_ ?_ ?_
  · rw [hval]; norm_num
  · rw [hval]; norm_num
  · rw [hval]; norm_num

private def rect (a b : ℝ) : Set (Fin 2 → ℝ) :=
  Set.univ.pi ![Set.Icc 0 a, Set.Icc 0 b]

private lemma mem_rect_iff {a b : ℝ} {x : Fin 2 → ℝ} :
    x ∈ rect a b ↔ (0 ≤ x 0 ∧ x 0 ≤ a) ∧ (0 ≤ x 1 ∧ x 1 ≤ b) := by
  simp only [rect, Set.mem_univ_pi, Fin.forall_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Set.mem_Icc]

private lemma isBody_rect {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : IsBody 2 (rect a b) := by
  refine ⟨⟨0, mem_rect_iff.mpr ⟨⟨le_rfl, ha⟩, ⟨le_rfl, hb⟩⟩⟩, ?_, ?_⟩
  · exact isCompact_univ_pi fun i => by fin_cases i <;> exact isCompact_Icc
  · exact convex_pi fun i _ => by fin_cases i <;> exact convex_Icc _ _

private lemma smul_rect {c a b : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    c • rect a b = rect (c * a) (c * b) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_rect_iff] at hy ⊢
    exact ⟨⟨mul_nonneg hc hy.1.1, mul_le_mul_of_nonneg_left hy.1.2 hc⟩,
      ⟨mul_nonneg hc hy.2.1, mul_le_mul_of_nonneg_left hy.2.2 hc⟩⟩
  · intro hx
    rw [mem_rect_iff] at hx
    by_cases hc0 : c = 0
    · subst hc0
      refine ⟨0, mem_rect_iff.mpr ⟨⟨le_rfl, ha⟩, ⟨le_rfl, hb⟩⟩, ?_⟩
      ext i; fin_cases i <;> simp at hx ⊢ <;> linarith
    · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
      refine ⟨c⁻¹ • x, mem_rect_iff.mpr ?_, by simp [smul_smul, mul_inv_cancel₀ hc0]⟩
      constructor
      · exact ⟨mul_nonneg (inv_nonneg.mpr hc) hx.1.1,
          by show c⁻¹ * x 0 ≤ a; rw [inv_mul_le_iff₀ hcpos]; exact hx.1.2⟩
      · exact ⟨mul_nonneg (inv_nonneg.mpr hc) hx.2.1,
          by show c⁻¹ * x 1 ≤ b; rw [inv_mul_le_iff₀ hcpos]; exact hx.2.2⟩

private lemma add_rect {a1 b1 a2 b2 : ℝ} (ha1 : 0 ≤ a1) (hb1 : 0 ≤ b1)
    (ha2 : 0 ≤ a2) (hb2 : 0 ≤ b2) :
    rect a1 b1 + rect a2 b2 = rect (a1 + a2) (b1 + b2) := by
  ext x
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩
    rw [mem_rect_iff] at hy hz ⊢
    exact ⟨⟨add_nonneg hy.1.1 hz.1.1, add_le_add hy.1.2 hz.1.2⟩,
      ⟨add_nonneg hy.2.1 hz.2.1, add_le_add hy.2.2 hz.2.2⟩⟩
  · intro hx
    rw [mem_rect_iff] at hx
    let y : Fin 2 → ℝ := ![min (x 0) a1, min (x 1) b1]
    let z : Fin 2 → ℝ := ![x 0 - min (x 0) a1, x 1 - min (x 1) b1]
    refine ⟨y, mem_rect_iff.mpr ?_, z, mem_rect_iff.mpr ?_, ?_⟩
    · exact ⟨⟨le_min hx.1.1 ha1, min_le_right _ _⟩, ⟨le_min hx.2.1 hb1, min_le_right _ _⟩⟩
    · refine ⟨⟨sub_nonneg.mpr (min_le_left _ _), ?_⟩, ⟨sub_nonneg.mpr (min_le_left _ _), ?_⟩⟩
      · change x 0 - min (x 0) a1 ≤ a2
        rcases le_total (x 0) a1 with h | h
        · rw [min_eq_left h]; linarith
        · rw [min_eq_right h]; linarith
      · change x 1 - min (x 1) b1 ≤ b2
        rcases le_total (x 1) b1 with h | h
        · rw [min_eq_left h]; linarith
        · rw [min_eq_right h]; linarith
    · ext i; fin_cases i <;> simp [y, z]

private lemma volume_rect {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (MeasureTheory.volume (rect a b)).toReal = a * b := by
  unfold rect
  rw [MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.volume_Icc, sub_zero,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]

private lemma not_volConcave : ¬ VolConcave := by
  intro hconc
  let K : Set (Fin 2 → ℝ) := rect 1 0
  let K' : Set (Fin 2 → ℝ) := rect 0 1
  have hK : IsBody 2 K := isBody_rect zero_le_one le_rfl
  have hK' : IsBody 2 K' := isBody_rect le_rfl zero_le_one
  have hf := hconc 2 1 1 le_rfl le_rfl le_rfl K K' K' K (fun _ => K) hK hK' hK' hK (fun _ => hK)
  have hval : ∀ a ∈ Set.Icc (0 : ℝ) 1,
      mixedVol 2 (fill 2 1 1 (a • K + (1 - a) • K') (a • K' + (1 - a) • K) (fun _ => K)) =
        (a ^ 2 + (1 - a) ^ 2) / 2 := by
    intro a ha
    have ha0 : 0 ≤ a := ha.1
    have ha1 : 0 ≤ 1 - a := sub_nonneg.mpr ha.2
    have hX : a • K + (1 - a) • K' = rect a (1 - a) := by
      simp only [K, K', smul_rect ha0 zero_le_one le_rfl, smul_rect ha1 le_rfl zero_le_one,
        mul_one, mul_zero, add_rect ha0 le_rfl le_rfl ha1, add_zero, zero_add]
    have hY : a • K' + (1 - a) • K = rect (1 - a) a := by
      simp only [K, K', smul_rect ha0 le_rfl zero_le_one, smul_rect ha1 zero_le_one le_rfl,
        mul_one, mul_zero, add_rect le_rfl ha0 ha1 le_rfl, add_zero, zero_add]
    let F := fill 2 1 1 (a • K + (1 - a) • K') (a • K' + (1 - a) • K) (fun _ => K)
    have hF0 : F 0 = rect a (1 - a) := by simpa [F, fill] using hX
    have hF1 : F 1 = rect (1 - a) a := by simpa [F, fill] using hY
    unfold mixedVol
    change (∑ S ∈ (Finset.univ : Finset (Fin 2)).powerset,
        (-1 : ℝ) ^ (2 - S.card) * (MeasureTheory.volume (∑ k ∈ S, F k)).toReal) /
        ((Nat.factorial 2 : ℕ) : ℝ) = (a ^ 2 + (1 - a) ^ 2) / 2
    have hpow : (Finset.univ : Finset (Fin 2)).powerset =
        {∅, {0}, {1}, {0, 1}} := by decide
    rw [hpow, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide)]
    have hsing : ∑ S ∈ ({{0, 1}} : Finset (Finset (Fin 2))),
        (-1 : ℝ) ^ (2 - S.card) * (MeasureTheory.volume (∑ k ∈ S, F k)).toReal =
        (-1 : ℝ) ^ (2 - ({0, 1} : Finset (Fin 2)).card) *
          (MeasureTheory.volume (∑ k ∈ ({0, 1} : Finset (Fin 2)), F k)).toReal :=
      Finset.sum_singleton _ _
    rw [hsing]
    have h00 : (MeasureTheory.volume (∑ k ∈ (∅ : Finset (Fin 2)), F k)).toReal = 0 := by
      rw [Finset.sum_empty]
      change (MeasureTheory.volume ({0} : Set (Fin 2 → ℝ))).toReal = 0
      simp
    have h10 : (MeasureTheory.volume (∑ k ∈ ({0} : Finset (Fin 2)), F k)).toReal = a * (1 - a) := by
      rw [Finset.sum_singleton, hF0, volume_rect ha0 ha1]
    have h01 : (MeasureTheory.volume (∑ k ∈ ({1} : Finset (Fin 2)), F k)).toReal = (1 - a) * a := by
      rw [Finset.sum_singleton, hF1, volume_rect ha1 ha0]
    have h11 : (MeasureTheory.volume (∑ k ∈ ({0, 1} : Finset (Fin 2)), F k)).toReal = 1 := by
      rw [Finset.sum_pair (by decide), hF0, hF1, add_rect ha0 ha1 ha1 ha0]
      have heq1 : a + (1 - a) = 1 := by ring
      have heq2 : (1 - a) + a = 1 := by ring
      rw [heq1, heq2, volume_rect zero_le_one zero_le_one, mul_one]
    rw [h00, h10, h01, h11]
    norm_num [Nat.factorial_two]
    ring
  refine not_concave_half_lt_inv_sqrt_two hf ?_ ?_ ?_
  · rw [hval 0 (by norm_num)]; norm_num
  · rw [hval 1 (by norm_num)]; norm_num
  · rw [hval (1 / 2) (by norm_num)]; norm_num

private lemma disproof_aux :
    ¬ (DiscConcave (fun _ M => M.IsSymm) ∨ DiscConcave (fun _ M => M.PosSemidef) ∨ VolConcave) := by
  rintro (h1 | h2 | h3)
  · exact not_discConcave_of_diag
      (Matrix.isSymm_diagonal _) (Matrix.isSymm_diagonal _) h1
  · exact not_discConcave_of_diag
      (Matrix.posSemidef_diagonal_iff.mpr fun i => by fin_cases i <;> norm_num)
      (Matrix.posSemidef_diagonal_iff.mpr fun i => by fin_cases i <;> norm_num) h2
  · exact not_volConcave h3

end OMA.S_mo_207516

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_207516.main) := OMA.S_mo_207516.disproof_aux
