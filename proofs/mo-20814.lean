import OMAStatements.S_mo_20814
import Mathlib

open OMA.S_mo_20814

private lemma int_sq_eq_one_iff (x : ℤ) (h : x * x = 1) : x = 1 ∨ x = -1 := by
  have hfac : (x - 1) * (x + 1) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h1 | hm1
  · left; omega
  · right; omega

private lemma sl2_center_eq_pm_one (Z : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hZ : Z ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) ℤ)) :
    (Z : Matrix (Fin 2) (Fin 2) ℤ) = 1 ∨ (Z : Matrix (Fin 2) (Fin 2) ℤ) = -1 := by
  let S : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨!![1, 1; 0, 1], by decide⟩
  let T : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨!![1, 0; 1, 1], by decide⟩
  have hS : (S : Matrix (Fin 2) (Fin 2) ℤ) * (Z : Matrix (Fin 2) (Fin 2) ℤ) =
      (Z : Matrix (Fin 2) (Fin 2) ℤ) * (S : Matrix (Fin 2) (Fin 2) ℤ) := by
    simpa [Matrix.SpecialLinearGroup.coe_mul] using
      congrArg Subtype.val ((Subgroup.mem_center_iff.mp hZ) S)
  have hT : (T : Matrix (Fin 2) (Fin 2) ℤ) * (Z : Matrix (Fin 2) (Fin 2) ℤ) =
      (Z : Matrix (Fin 2) (Fin 2) ℤ) * (T : Matrix (Fin 2) (Fin 2) ℤ) := by
    simpa [Matrix.SpecialLinearGroup.coe_mul] using
      congrArg Subtype.val ((Subgroup.mem_center_iff.mp hZ) T)
  have hS00 := congrFun (congrFun hS 0) 0
  have hS01 := congrFun (congrFun hS 0) 1
  have hT00 := congrFun (congrFun hT 0) 0
  simp only [S, T, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, zero_mul, mul_one, mul_zero,
    add_zero, zero_add] at hS00 hS01 hT00
  have h10 : (Z : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := by linarith
  have h01 : (Z : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0 := by linarith
  have hdiag : (Z : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = (Z : Matrix (Fin 2) (Fin 2) ℤ) 1 1 := by
    linarith
  have hdet := Z.2
  rw [Matrix.det_fin_two, h10, h01, ← hdiag] at hdet
  have hsq : (Z : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * (Z : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 1 := by
    linarith
  rcases int_sq_eq_one_iff _ hsq with h1 | hm1
  · left
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h1, hdiag.symm.trans h1, h01, h10]
  · right
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hm1, hdiag.symm.trans hm1, h01, h10]

private lemma sl2_sq_eq_neg_one_of_order_two (B : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hB_not : (B : Matrix (Fin 2) (Fin 2) ℤ) ≠ 1 ∧ (B : Matrix (Fin 2) (Fin 2) ℤ) ≠ -1)
    (hB2 : (B : Matrix (Fin 2) (Fin 2) ℤ) * (B : Matrix (Fin 2) (Fin 2) ℤ) = 1 ∨
           (B : Matrix (Fin 2) (Fin 2) ℤ) * (B : Matrix (Fin 2) (Fin 2) ℤ) = -1) :
    (B : Matrix (Fin 2) (Fin 2) ℤ) 0 0 + (B : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 0 ∧
    (B : Matrix (Fin 2) (Fin 2) ℤ) * (B : Matrix (Fin 2) (Fin 2) ℤ) = -1 := by
  set x := (B : Matrix (Fin 2) (Fin 2) ℤ) 0 0
  set y := (B : Matrix (Fin 2) (Fin 2) ℤ) 0 1
  set z := (B : Matrix (Fin 2) (Fin 2) ℤ) 1 0
  set w := (B : Matrix (Fin 2) (Fin 2) ℤ) 1 1
  have hdet : x * w - y * z = 1 := by
    have := B.2
    rw [Matrix.det_fin_two] at this
    exact this
  rcases hB2 with h1 | hm1
  · exfalso
    have e00 := congrFun (congrFun h1 0) 0
    have e01 := congrFun (congrFun h1 0) 1
    have e10 := congrFun (congrFun h1 1) 0
    have e11 := congrFun (congrFun h1 1) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at e00 e01 e10 e11
    have hx : x * x + y * z = 1 := by simpa [x, y, z, w] using e00
    have hxy : x * y + y * w = 0 := by simpa [x, y, z, w] using e01
    have hxz : z * x + w * z = 0 := by simpa [x, y, z, w] using e10
    have hw : z * y + w * w = 1 := by simpa [x, y, z, w] using e11
    have htr_ne : x + w ≠ 0 := by
      intro htr
      have hw_eq : w = -x := by linarith
      rw [hw_eq] at hdet
      nlinarith
    have hy0 : y = 0 := by
      have : y * (x + w) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right htr_ne
    have hz0 : z = 0 := by
      have : z * (x + w) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right htr_ne
    rw [hy0, hz0] at hx hw hdet
    have hxsq : x * x = 1 := by linarith
    rcases int_sq_eq_one_iff x hxsq with hx1 | hxm1
    · have hw1 : w = 1 := by rw [hx1] at hdet; linarith
      apply hB_not.1
      ext i j; fin_cases i <;> fin_cases j <;> simp [x, y, z, w, hx1, hw1, hy0, hz0]
    · have hwm1 : w = -1 := by rw [hxm1] at hdet; linarith
      apply hB_not.2
      ext i j; fin_cases i <;> fin_cases j <;> simp [x, y, z, w, hxm1, hwm1, hy0, hz0]
  · refine ⟨?_, hm1⟩
    have e00 := congrFun (congrFun hm1 0) 0
    have e11 := congrFun (congrFun hm1 1) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply, Matrix.one_apply] at e00 e11
    have hx : x * x + y * z = -1 := by simpa [x, y, z, w] using e00
    have hw : z * y + w * w = -1 := by simpa [x, y, z, w] using e11
    nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_20814.main := by
  intro f hf
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have hτ_ne : τ ≠ 1 := by decide
  have hτ2 : τ * τ = 1 := by decide
  have hσ_ne : σ ≠ 1 := by decide
  have hσ3 : σ * σ * σ = 1 := by decide
  have hrel : τ * σ * τ * σ = 1 := by decide
  obtain ⟨A0, hA0⟩ := QuotientGroup.mk_surjective (f σ)
  obtain ⟨B, hB⟩ := QuotientGroup.mk_surjective (f τ)
  have hB_not_center : B ∉ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) ℤ) := by
    intro hc
    have h1 : f τ = 1 := by
      rw [← hB]
      exact (QuotientGroup.eq_one_iff B).mpr hc
    exact hτ_ne (hf (h1.trans (map_one f).symm))
  have hm1_mem : (-1 : Matrix.SpecialLinearGroup (Fin 2) ℤ) ∈
      Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) ℤ) := by
    rw [Subgroup.mem_center_iff]; intro g; simp
  have hB_not_pm : (B : Matrix (Fin 2) (Fin 2) ℤ) ≠ 1 ∧ (B : Matrix (Fin 2) (Fin 2) ℤ) ≠ -1 := by
    refine ⟨fun h => hB_not_center ?_, fun h => hB_not_center ?_⟩
    · have hB1 : B = 1 := Subtype.ext h
      rw [hB1]; exact Subgroup.one_mem _
    · have hBm1 : B = -1 := Subtype.ext h
      rw [hBm1]; exact hm1_mem
  have hB2_center : B * B ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) ℤ) := by
    rw [← QuotientGroup.eq_one_iff]
    change QuotientGroup.mk (B * B) = 1
    rw [QuotientGroup.mk_mul, hB, ← map_mul, hτ2, map_one]
  have hB2_pm : (B : Matrix (Fin 2) (Fin 2) ℤ) * (B : Matrix (Fin 2) (Fin 2) ℤ) = 1 ∨
      (B : Matrix (Fin 2) (Fin 2) ℤ) * (B : Matrix (Fin 2) (Fin 2) ℤ) = -1 := by
    simpa [Matrix.SpecialLinearGroup.coe_mul] using sl2_center_eq_pm_one (B * B) hB2_center
  obtain ⟨hB_tr, hB2⟩ := sl2_sq_eq_neg_one_of_order_two B hB_not_pm hB2_pm
  have hA0_not_center : A0 ∉ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) ℤ) := by
    intro hc
    have h1 : f σ = 1 := by
      rw [← hA0]
      exact (QuotientGroup.eq_one_iff A0).mpr hc
    exact hσ_ne (hf (h1.trans (map_one f).symm))
  have hA0_3_center : A0 * A0 * A0 ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) ℤ) := by
    rw [← QuotientGroup.eq_one_iff]
    change QuotientGroup.mk (A0 * A0 * A0) = 1
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, hA0, ← map_mul, ← map_mul, hσ3, map_one]
  have hA0_3_pm : (A0 : Matrix (Fin 2) (Fin 2) ℤ) * (A0 : Matrix (Fin 2) (Fin 2) ℤ) *
      (A0 : Matrix (Fin 2) (Fin 2) ℤ) = 1 ∨
      (A0 : Matrix (Fin 2) (Fin 2) ℤ) * (A0 : Matrix (Fin 2) (Fin 2) ℤ) *
      (A0 : Matrix (Fin 2) (Fin 2) ℤ) = -1 := by
    simpa [Matrix.SpecialLinearGroup.coe_mul] using sl2_center_eq_pm_one (A0 * A0 * A0) hA0_3_center
  have hexA : ∃ A : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      ((A : Matrix (Fin 2) (Fin 2) ℤ) ≠ 1 ∧ (A : Matrix (Fin 2) (Fin 2) ℤ) ≠ -1) ∧
      (A : Matrix (Fin 2) (Fin 2) ℤ) * (A : Matrix (Fin 2) (Fin 2) ℤ) *
      (A : Matrix (Fin 2) (Fin 2) ℤ) = -1 ∧
      QuotientGroup.mk A = f σ := by
    rcases hA0_3_pm with h1 | hm1
    · refine ⟨-A0, ⟨?_, ?_⟩, ?_, ?_⟩
      · intro h
        apply hA0_not_center
        have hA0m1 : A0 = -1 := by
          apply Subtype.ext
          change (A0 : Matrix (Fin 2) (Fin 2) ℤ) = -1
          have : -(A0 : Matrix (Fin 2) (Fin 2) ℤ) = 1 := h
          rw [← neg_neg (A0 : Matrix (Fin 2) (Fin 2) ℤ), this]
        rw [hA0m1]; exact hm1_mem
      · intro h
        apply hA0_not_center
        have hA01 : A0 = 1 := by
          apply Subtype.ext
          change (A0 : Matrix (Fin 2) (Fin 2) ℤ) = 1
          have : -(A0 : Matrix (Fin 2) (Fin 2) ℤ) = -1 := h
          exact neg_inj.mp this
        rw [hA01]; exact Subgroup.one_mem _
      · change (-(A0 : Matrix (Fin 2) (Fin 2) ℤ)) * (-(A0 : Matrix (Fin 2) (Fin 2) ℤ)) *
          (-(A0 : Matrix (Fin 2) (Fin 2) ℤ)) = -1
        simp only [neg_mul, mul_neg, neg_neg]
        exact congrArg Neg.neg h1
      · have : (-A0 : Matrix.SpecialLinearGroup (Fin 2) ℤ) = (-1) * A0 := by simp
        rw [this, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr hm1_mem, one_mul, hA0]
    · refine ⟨A0, ⟨?_, ?_⟩, hm1, hA0⟩
      · intro h
        apply hA0_not_center
        have hA01 : A0 = 1 := Subtype.ext h
        rw [hA01]; exact Subgroup.one_mem _
      · intro h
        apply hA0_not_center
        have hA0m1 : A0 = -1 := Subtype.ext h
        rw [hA0m1]; exact hm1_mem
  obtain ⟨A, hA_not, hA3, hA_mk⟩ := hexA
  set a := (A : Matrix (Fin 2) (Fin 2) ℤ) 0 0
  set b := (A : Matrix (Fin 2) (Fin 2) ℤ) 0 1
  set c := (A : Matrix (Fin 2) (Fin 2) ℤ) 1 0
  set d := (A : Matrix (Fin 2) (Fin 2) ℤ) 1 1
  have hAdet : a * d - b * c = 1 := by
    have := A.2; rw [Matrix.det_fin_two] at this; exact this
  have hA2_ch : (A : Matrix (Fin 2) (Fin 2) ℤ) * (A : Matrix (Fin 2) (Fin 2) ℤ) =
      (a + d) • (A : Matrix (Fin 2) (Fin 2) ℤ) - 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, Fin.isValue, ↓reduceIte,
        show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide]
    · change a * a + b * c = (a + d) * a - 1; linarith [hAdet]
    · change a * b + b * d = (a + d) * b - 0; ring
    · change c * a + d * c = (a + d) * c - 0; ring
    · change c * b + d * d = (a + d) * d - 1; linarith [hAdet]
  have hA3_ch : ((a + d) ^ 2 - 1) • (A : Matrix (Fin 2) (Fin 2) ℤ) =
      (a + d - 1) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
    have h1 : (A : Matrix (Fin 2) (Fin 2) ℤ) * (A : Matrix (Fin 2) (Fin 2) ℤ) *
        (A : Matrix (Fin 2) (Fin 2) ℤ) =
        ((a + d) ^ 2 - 1) • (A : Matrix (Fin 2) (Fin 2) ℤ) -
        (a + d) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
      rw [hA2_ch, sub_mul, smul_mul_assoc, one_mul, hA2_ch]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          Fin.isValue, ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide,
          show (1 : Fin 2) ≠ 0 by decide] <;> ring
    rw [hA3] at h1
    ext i j
    have hij := congrFun (congrFun h1 i) j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.neg_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Fin.isValue, ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide,
        show (1 : Fin 2) ≠ 0 by decide] at hij ⊢ <;> linarith
  have hAtr : a + d = 1 := by
    by_contra hne
    have hcoeff : (a + d) ^ 2 - 1 ≠ 0 := by
      intro hsq
      have hmul1 : (a + d) * (a + d) = 1 := by linarith
      rcases int_sq_eq_one_iff (a + d) hmul1 with h1 | hm1
      · exact hne h1
      · have h00 := congrFun (congrFun hA3_ch 0) 0
        simp [hm1] at h00
    have hb0 : b = 0 := by
      have h01 := congrFun (congrFun hA3_ch 0) 1
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, show (0 : Fin 2) ≠ 1 by decide,
        ↓reduceIte, mul_zero] at h01
      exact (mul_eq_zero.mp h01).resolve_left hcoeff
    have hc0 : c = 0 := by
      have h10 := congrFun (congrFun hA3_ch 1) 0
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, show (1 : Fin 2) ≠ 0 by decide,
        ↓reduceIte, mul_zero] at h10
      exact (mul_eq_zero.mp h10).resolve_left hcoeff
    rw [hb0, hc0] at hAdet
    have had1 : a * d = 1 := by linarith
    rcases Int.eq_one_or_neg_one_of_mul_eq_one had1 with ha1 | ham1
    · have hd1 : d = 1 := by rw [ha1] at had1; linarith
      apply hA_not.1
      ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, c, d, ha1, hd1, hb0, hc0]
    · have hdm1 : d = -1 := by rw [ham1] at had1; linarith
      apply hA_not.2
      ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, c, d, ham1, hdm1, hb0, hc0]
  have hrel_center : B * A * B * A ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) ℤ) := by
    rw [← QuotientGroup.eq_one_iff]
    change QuotientGroup.mk (B * A * B * A) = 1
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul, hB, hA_mk,
        ← map_mul, ← map_mul, ← map_mul, hrel, map_one]
  have hrel_pm : (B : Matrix (Fin 2) (Fin 2) ℤ) * (A : Matrix (Fin 2) (Fin 2) ℤ) *
      (B : Matrix (Fin 2) (Fin 2) ℤ) * (A : Matrix (Fin 2) (Fin 2) ℤ) = 1 ∨
      (B : Matrix (Fin 2) (Fin 2) ℤ) * (A : Matrix (Fin 2) (Fin 2) ℤ) *
      (B : Matrix (Fin 2) (Fin 2) ℤ) * (A : Matrix (Fin 2) (Fin 2) ℤ) = -1 := by
    simpa [Matrix.SpecialLinearGroup.coe_mul] using sl2_center_eq_pm_one (B * A * B * A) hrel_center
  have hAinv : (A : Matrix (Fin 2) (Fin 2) ℤ) * (1 - (A : Matrix (Fin 2) (Fin 2) ℤ)) = 1 := by
    rw [mul_sub, mul_one, hA2_ch, hAtr, one_smul]; abel
  have hBABA : (B : Matrix (Fin 2) (Fin 2) ℤ) * (A : Matrix (Fin 2) (Fin 2) ℤ) *
      (B : Matrix (Fin 2) (Fin 2) ℤ) * (A : Matrix (Fin 2) (Fin 2) ℤ) = -1 := by
    rcases hrel_pm with h1 | hm1
    · exfalso
      have hBAB : (B : Matrix (Fin 2) (Fin 2) ℤ) * (A : Matrix (Fin 2) (Fin 2) ℤ) *
          (B : Matrix (Fin 2) (Fin 2) ℤ) = 1 - (A : Matrix (Fin 2) (Fin 2) ℤ) := by
        have hmul := congrArg (fun M => M * (1 - (A : Matrix (Fin 2) (Fin 2) ℤ))) h1
        rw [Matrix.mul_assoc, Matrix.mul_assoc, hAinv, mul_one, one_mul] at hmul
        simpa [Matrix.mul_assoc] using hmul
      have htr1 : Matrix.trace ((B : Matrix (Fin 2) (Fin 2) ℤ) * (A : Matrix (Fin 2) (Fin 2) ℤ) *
          (B : Matrix (Fin 2) (Fin 2) ℤ)) = -1 := by
        rw [Matrix.trace_mul_cycle, hB2, Matrix.neg_mul, Matrix.one_mul, Matrix.trace_neg]
        simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
        change -(a + d) = -1
        omega
      have htr2 : Matrix.trace (1 - (A : Matrix (Fin 2) (Fin 2) ℤ)) = 1 := by
        simp only [Matrix.trace, Matrix.diag, Matrix.sub_apply, Matrix.one_apply, Fin.sum_univ_two,
          ↓reduceIte]
        change 1 - a + (1 - d) = 1
        omega
      rw [hBAB] at htr1
      omega
    · exact hm1
  have hAB_BA : (A : Matrix (Fin 2) (Fin 2) ℤ) * (B : Matrix (Fin 2) (Fin 2) ℤ) +
      (B : Matrix (Fin 2) (Fin 2) ℤ) * (A : Matrix (Fin 2) (Fin 2) ℤ) =
      (B : Matrix (Fin 2) (Fin 2) ℤ) := by
    have hBAB : (B : Matrix (Fin 2) (Fin 2) ℤ) * (A : Matrix (Fin 2) (Fin 2) ℤ) *
        (B : Matrix (Fin 2) (Fin 2) ℤ) = (A : Matrix (Fin 2) (Fin 2) ℤ) - 1 := by
      have hmul := congrArg (fun M => M * (1 - (A : Matrix (Fin 2) (Fin 2) ℤ))) hBABA
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hAinv, mul_one] at hmul
      have hneg : -(1 : Matrix (Fin 2) (Fin 2) ℤ) * (1 - (A : Matrix (Fin 2) (Fin 2) ℤ)) =
          (A : Matrix (Fin 2) (Fin 2) ℤ) - 1 := by
        rw [neg_mul, one_mul, neg_sub]
      rw [hneg] at hmul
      simpa [Matrix.mul_assoc] using hmul
    have hmulB := congrArg (fun M => M * (B : Matrix (Fin 2) (Fin 2) ℤ)) hBAB
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hB2, mul_neg, mul_one, sub_mul, one_mul] at hmulB
    have h1 : (A : Matrix (Fin 2) (Fin 2) ℤ) * (B : Matrix (Fin 2) (Fin 2) ℤ) -
        (B : Matrix (Fin 2) (Fin 2) ℤ) =
        -((B : Matrix (Fin 2) (Fin 2) ℤ) * (A : Matrix (Fin 2) (Fin 2) ℤ)) := by
      simpa [Matrix.mul_assoc] using hmulB.symm
    ext i j
    have hij := congrFun (congrFun h1 i) j
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.add_apply] at hij ⊢
    linarith
  set x := (B : Matrix (Fin 2) (Fin 2) ℤ) 0 0
  set y := (B : Matrix (Fin 2) (Fin 2) ℤ) 0 1
  set z := (B : Matrix (Fin 2) (Fin 2) ℤ) 1 0
  set w := (B : Matrix (Fin 2) (Fin 2) ℤ) 1 1
  have hBdet : x * w - y * z = 1 := by
    have := B.2; rw [Matrix.det_fin_two] at this; exact this
  have hw_eq : w = -x := by linarith [hB_tr]
  have hBsq : x ^ 2 + y * z = -1 := by
    rw [hw_eq] at hBdet; nlinarith
  have hy_ne : y ≠ 0 := by
    intro hy0
    rw [hy0] at hBsq
    nlinarith
  set p : ℤ := 2 * a - 1
  set q : ℤ := 2 * b
  set r : ℤ := 2 * c
  have hd_eq : d = 1 - a := by linarith [hAtr]
  have hXsq : p ^ 2 + q * r = -3 := by
    rw [hd_eq] at hAdet
    dsimp only [p, q, r]
    nlinarith
  have h00 := congrFun (congrFun hAB_BA 0) 0
  simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two] at h00
  have hanticomm : 2 * p * x + q * z + r * y = 0 := by
    have h00' : a * x + b * z + (x * a + y * c) = x := by simpa [a, b, c, d, x, y, z, w] using h00
    dsimp only [p, q, r]
    linarith
  have hid : (p * y - q * x) ^ 2 + q ^ 2 * (-(x ^ 2 + y * z)) =
      y ^ 2 * (p ^ 2 + q * r) - q * y * (2 * p * x + q * z + r * y) := by
    ring
  rw [hBsq, hXsq, hanticomm] at hid
  nlinarith [sq_nonneg (p * y - q * x), sq_nonneg q, sq_pos_of_ne_zero hy_ne]
