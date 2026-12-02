import OMAStatements.S_mo_256366
import Mathlib

namespace OMA.P_mo_256366

open Matrix OMA.S_mo_256366

private lemma inputs_iff {p β : ℝ} {a : ℤ} :
    Inputs p β a ↔ ⌊β * p⌋ + 1 ≤ a ∧ a ≤ ⌈p⌉ - 1 := by
  unfold Inputs
  constructor
  · rintro ⟨h1, h2⟩
    have ha1 : ⌊β * p⌋ < a := Int.floor_lt.mpr h1
    have ha2 : a < ⌈p⌉ := Int.lt_ceil.mpr h2
    omega
  · rintro ⟨h1, h2⟩
    have ha1 : ⌊β * p⌋ < a := by omega
    have ha2 : a < ⌈p⌉ := by omega
    exact ⟨Int.floor_lt.mp ha1, Int.lt_ceil.mp ha2⟩

private lemma l_ge_one {p β : ℝ} (hp : 0 < p) (hβ : 0 < β) :
    (1 : ℤ) ≤ ⌊β * p⌋ + 1 := by
  have h0 : (0 : ℤ) ≤ ⌊β * p⌋ := Int.floor_nonneg.mpr (le_of_lt (mul_pos hβ hp))
  omega

private lemma B_ge_one_of_not_small {p β : ℝ} (hp : 0 < p) (hβ : 0 < β)
    (hns : ¬ (⌈p⌉ - 1 < ⌊β * p⌋ + 1 ∨ ⌈p⌉ - 1 ≤ ⌊Real.sqrt p⌋)) :
    (1 : ℤ) ≤ ⌊Real.sqrt p⌋ := by
  have hl1 : (1 : ℤ) ≤ ⌊β * p⌋ + 1 := l_ge_one hp hβ
  have h1 : ⌊β * p⌋ + 1 ≤ ⌈p⌉ - 1 := not_lt.mp fun h => hns (Or.inl h)
  have hceil : (2 : ℤ) ≤ ⌈p⌉ := by omega
  have hp1 : (1 : ℝ) < p := by
    have : (1 : ℤ) < ⌈p⌉ := by omega
    simpa using Int.lt_ceil.mp this
  have hsq : (1 : ℝ) ≤ Real.sqrt p := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (le_of_lt hp1)
  exact Int.le_floor.mpr (by simpa using hsq)

private lemma small_implies_allOrders1 {p β : ℝ} (hp : 0 < p) (hβ : 0 < β)
    (hsm : ⌈p⌉ - 1 < ⌊β * p⌋ + 1 ∨ ⌈p⌉ - 1 ≤ ⌊Real.sqrt p⌋) :
    AllOrders 1 p β := by
  refine ⟨1, 0, fun _ => 0, by simp, fun a ha k hk r c => ?_⟩
  have hle : k ≤ 1 := by
    have := Fintype.card_le_of_injective r r.injective
    simpa using this
  have hk1 : k = 1 := by omega
  subst hk1
  have ha' := inputs_iff.mp ha
  have hl1 : (1 : ℤ) ≤ ⌊β * p⌋ + 1 := l_ge_one hp hβ
  have hB : (1 : ℤ) ≤ ⌊Real.sqrt p⌋ ∧ a ≤ ⌊Real.sqrt p⌋ ∧ 0 ≤ a := by
    rcases hsm with h | h <;> omega
  have hr0 : r 0 = 0 := Subsingleton.elim _ _
  have hdet : ((aug (1 : Mat 1) (Function.update (fun _ => (0 : ℤ)) 0 a)).submatrix r c).det =
      aug (1 : Mat 1) (Function.update (fun _ => (0 : ℤ)) 0 a) 0 (c 0) := by
    rw [Matrix.det_fin_one, Matrix.submatrix_apply, hr0]
  rw [hdet]
  cases hc : c 0 with
  | none =>
    simp [aug, abs_of_nonneg hB.2.2, hB.2.1]
  | some j =>
    have hj0 : j = 0 := Subsingleton.elim _ _
    subst hj0
    simp [aug, hB.1]

private lemma allOrders_implies_small {n : ℕ} {p β : ℝ} (hp : 0 < p) (hβ : 0 < β)
    (hAO : AllOrders n p β) :
    ⌈p⌉ - 1 < ⌊β * p⌋ + 1 ∨ ⌈p⌉ - 1 ≤ ⌊Real.sqrt p⌋ := by
  by_contra hns
  rcases hAO with ⟨A, i, b, _, hbound⟩
  have hlh : ⌊β * p⌋ + 1 ≤ ⌈p⌉ - 1 := not_lt.mp fun h => hns (Or.inl h)
  have hBh : ⌊Real.sqrt p⌋ < ⌈p⌉ - 1 := not_le.mp fun h => hns (Or.inr h)
  have hinh : Inputs p β (⌈p⌉ - 1) := inputs_iff.mpr ⟨hlh, le_refl _⟩
  let r : Fin 1 ↪ Fin n := ⟨fun _ => i, fun x y _ => Subsingleton.elim x y⟩
  let c : Fin 1 ↪ Option (Fin n) := ⟨fun _ => none, fun x y _ => Subsingleton.elim x y⟩
  have h1 := hbound (⌈p⌉ - 1) hinh 1 (by norm_num) r c
  rw [Matrix.det_fin_one, Matrix.submatrix_apply] at h1
  change |aug A (Function.update b i (⌈p⌉ - 1)) i none| ≤ ⌊Real.sqrt p⌋ at h1
  simp only [aug, Option.elim_none, Function.update_self] at h1
  have hl1 : (1 : ℤ) ≤ ⌊β * p⌋ + 1 := l_ge_one hp hβ
  rw [abs_of_nonneg (by omega)] at h1
  omega

private lemma small_implies_full1 {p β : ℝ} (hp : 0 < p) (hβ : 0 < β)
    (hsm : ⌈p⌉ - 1 < ⌊β * p⌋ + 1 ∨ ⌈p⌉ - 1 ≤ ⌊Real.sqrt p⌋) :
    Full 1 p β := by
  refine ⟨1, 0, fun _ => 0, by simp, fun a ha => ?_⟩
  have ha' := inputs_iff.mp ha
  have hl1 : (1 : ℤ) ≤ ⌊β * p⌋ + 1 := l_ge_one hp hβ
  have hB : (1 : ℤ) ≤ ⌊Real.sqrt p⌋ ∧ a ≤ ⌊Real.sqrt p⌋ ∧ 0 ≤ a := by
    rcases hsm with h | h <;> omega
  refine ⟨by simp [hB.1], fun j => ?_⟩
  have hj0 : j = 0 := Subsingleton.elim _ _
  subst hj0
  rw [Matrix.det_fin_one]
  simp [Matrix.updateCol_self, abs_of_nonneg hB.2.2, hB.2.1]

private lemma full1_implies_small {p β : ℝ} (hp : 0 < p) (hβ : 0 < β)
    (hF : Full 1 p β) :
    ⌈p⌉ - 1 < ⌊β * p⌋ + 1 ∨ ⌈p⌉ - 1 ≤ ⌊Real.sqrt p⌋ := by
  by_contra hns
  rcases hF with ⟨A, i, b, _, hbound⟩
  have hi0 : i = 0 := Subsingleton.elim _ _
  subst hi0
  have hlh : ⌊β * p⌋ + 1 ≤ ⌈p⌉ - 1 := not_lt.mp fun h => hns (Or.inl h)
  have hBh : ⌊Real.sqrt p⌋ < ⌈p⌉ - 1 := not_le.mp fun h => hns (Or.inr h)
  have hinh : Inputs p β (⌈p⌉ - 1) := inputs_iff.mpr ⟨hlh, le_refl _⟩
  have h1 := (hbound (⌈p⌉ - 1) hinh).2 0
  rw [Matrix.det_fin_one] at h1
  simp only [Matrix.updateCol_self, Function.update_self] at h1
  have hl1 : (1 : ℤ) ≤ ⌊β * p⌋ + 1 := l_ge_one hp hβ
  rw [abs_of_nonneg (by omega)] at h1
  omega

private lemma full_implies_gap {n : ℕ} {p β : ℝ}
    (hns : ¬ (⌈p⌉ - 1 < ⌊β * p⌋ + 1 ∨ ⌈p⌉ - 1 ≤ ⌊Real.sqrt p⌋))
    (hF : Full n p β) :
    (⌈p⌉ - 1) - (⌊β * p⌋ + 1) ≤ 2 * ⌊Real.sqrt p⌋ := by
  set l : ℤ := ⌊β * p⌋ + 1
  set h : ℤ := ⌈p⌉ - 1
  set B : ℤ := ⌊Real.sqrt p⌋
  have hlh : l ≤ h := not_lt.mp fun hc => hns (Or.inl hc)
  rcases hF with ⟨A, i, b, hdet, hbound⟩
  have hex_j : ∃ j : Fin n, A.adjugate j i ≠ 0 := by
    by_contra hall
    have hall0 : ∀ j : Fin n, A.adjugate j i = 0 := fun j => not_not.mp fun hc => hall ⟨j, hc⟩
    have hmul := congrFun (congrFun (Matrix.mul_adjugate A) i) i
    simp [Matrix.mul_apply, hall0] at hmul
    exact hdet hmul.symm
  obtain ⟨j, hj⟩ := hex_j
  have hupd : Function.update b i h = Function.update b i l + (h - l) • Pi.single i (1 : ℤ) := by
    ext k
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk]
  have hdiff_det : (A.updateCol j (Function.update b i h)).det -
      (A.updateCol j (Function.update b i l)).det = (h - l) * A.adjugate j i := by
    rw [hupd, Matrix.det_updateCol_add, Matrix.det_updateCol_smul]
    have hcram : (A.updateCol j (Pi.single i (1 : ℤ))).det = A.adjugate j i := by
      have hc := Matrix.cramer_apply A (Pi.single i (1 : ℤ)) j
      rw [← hc, Matrix.cramer_eq_adjugate_mulVec]
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hcram]
    ring
  have hinl : Inputs p β l := inputs_iff.mpr ⟨le_refl l, hlh⟩
  have hinh : Inputs p β h := inputs_iff.mpr ⟨hlh, le_refl h⟩
  have hbl : |(A.updateCol j (Function.update b i l)).det| ≤ B := (hbound l hinl).2 j
  have hbh : |(A.updateCol j (Function.update b i h)).det| ≤ B := (hbound h hinh).2 j
  have habs_diff : |(h - l) * A.adjugate j i| ≤ 2 * B := by
    rw [← hdiff_det]
    calc |(A.updateCol j (Function.update b i h)).det -
            (A.updateCol j (Function.update b i l)).det|
        ≤ |(A.updateCol j (Function.update b i h)).det| +
            |(A.updateCol j (Function.update b i l)).det| := abs_sub _ _
      _ ≤ B + B := add_le_add hbh hbl
      _ = 2 * B := by ring
  rw [abs_mul, abs_of_nonneg (by omega : 0 ≤ h - l)] at habs_diff
  have haj_ge : (1 : ℤ) ≤ |A.adjugate j i| := by
    have : 0 < |A.adjugate j i| := abs_pos.mpr hj
    omega
  nlinarith

private lemma gap_implies_full2 {p β : ℝ} (hp : 0 < p) (hβ : 0 < β)
    (hns : ¬ (⌈p⌉ - 1 < ⌊β * p⌋ + 1 ∨ ⌈p⌉ - 1 ≤ ⌊Real.sqrt p⌋))
    (hgap : (⌈p⌉ - 1) - (⌊β * p⌋ + 1) ≤ 2 * ⌊Real.sqrt p⌋) :
    Full 2 p β := by
  set l : ℤ := ⌊β * p⌋ + 1
  set h : ℤ := ⌈p⌉ - 1
  set B : ℤ := ⌊Real.sqrt p⌋
  set m : ℤ := l + B
  have hB1 : (1 : ℤ) ≤ B := B_ge_one_of_not_small hp hβ hns
  refine ⟨!![1, m; 0, 1], 0, ![0, 1], ?_, fun a ha => ?_⟩
  · simp [Matrix.det_fin_two]
  · have ha' : l ≤ a ∧ a ≤ h := inputs_iff.mp ha
    refine ⟨by simp [Matrix.det_fin_two]; exact hB1, fun j => ?_⟩
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.det_fin_two, Matrix.updateCol_apply,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Function.update_apply, ↓reduceIte,
        (by decide : (1 : Fin 2) ≠ 0), mul_one]
      rw [abs_le]
      omega
    · simp only [Fin.mk_one, Fin.isValue, Matrix.det_fin_two, Matrix.updateCol_apply,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Function.update_apply, ↓reduceIte,
        (by decide : (1 : Fin 2) ≠ 0), (by decide : (0 : Fin 2) ≠ 1),
        mul_one, mul_zero, sub_zero, abs_one]
      exact hB1

end OMA.P_mo_256366

theorem OMA.solution : type_of% @OMA.S_mo_256366.main := by
  intro p β hp hβ _
  dsimp only
  refine ⟨⟨fun ⟨_, hAO⟩ => OMA.P_mo_256366.allOrders_implies_small hp hβ hAO,
      fun hsm => ⟨1, OMA.P_mo_256366.small_implies_allOrders1 hp hβ hsm⟩⟩,
    fun hsm => OMA.P_mo_256366.small_implies_allOrders1 hp hβ hsm,
    ⟨OMA.P_mo_256366.full1_implies_small hp hβ, OMA.P_mo_256366.small_implies_full1 hp hβ⟩,
    fun hns => ⟨fun ⟨_, hF⟩ => OMA.P_mo_256366.full_implies_gap hns hF,
      fun hgap => ⟨2, OMA.P_mo_256366.gap_implies_full2 hp hβ hns hgap⟩⟩,
    fun hns hgap => OMA.P_mo_256366.gap_implies_full2 hp hβ hns hgap⟩
