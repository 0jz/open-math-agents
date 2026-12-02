import OMAStatements.S_mo_449544
import Mathlib

namespace W260

lemma key (A0 A1 A2 B0 B1 B2 C0 C1 C2 : ℝ) (hA0 : A0 ≠ 0) (hB0 : B0 ≠ 0) (hB1 : B1 ≠ 0)
    (hC0 : C0 ≠ 0) (hC1 : C1 ≠ 0) (hC2 : C2 ≠ 0)
    (h000 : A0 * B0 * C0 = -1) (h202 : A2 * B0 * C2 = -1) (h022 : A0 * B2 * C2 = -1)
    (h221 : A2 * B2 * C1 = -1) (h101 : A1 * B0 * C1 = -1) (h110 : A1 * B1 * C0 = -1)
    (h011 : A0 * B1 * C1 = -1) : A1 * B0 * C0 = -1 := by
  have e1 : A1 * B0 = A2 * B2 := by
    apply mul_right_cancel₀ hC1; linarith
  have e2 : A0 * B2 = A2 * B0 := by
    apply mul_right_cancel₀ hC2; linarith
  have e3 : A1 * A0 = A2 ^ 2 := by
    apply mul_right_cancel₀ hB0
    calc A1 * A0 * B0 = (A1 * B0) * A0 := by ring
      _ = A2 * (A0 * B2) := by rw [e1]; ring
      _ = A2 ^ 2 * B0 := by rw [e2]; ring
  have e4 : A1 * C0 = A0 * C1 := by
    apply mul_right_cancel₀ hB1
    linear_combination h110 - h011
  have e5 : A1 * C1 = A0 * C0 := by
    apply mul_right_cancel₀ hB0
    linear_combination h101 - h000
  have e6 : A1 ^ 2 = A0 ^ 2 := by
    apply mul_right_cancel₀ (mul_ne_zero hC0 hC1)
    linear_combination (A1 * C1) * e4 + (A0 * C1) * e5
  have e7 : A1 = A0 := by
    have : (A1 - A0) * (A1 + A0) = 0 := by linear_combination e6
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exfalso
      have hA1 : A1 = -A0 := by linarith
      rw [hA1] at e3
      have : 0 < A0 ^ 2 := by positivity
      nlinarith [sq_nonneg A2]
  rw [e7]; exact h000

lemma tri (p q r : Fin 3 → ℝ) (hp : p 2 = 0) (hq : q 0 = 0) (hr : r 1 = 0) (hp0 : p 0 ≠ 0)
    (hq1 : q 1 ≠ 0) (hr2 : r 2 ≠ 0) :
    (Matrix.of ![p, q, r]).det = 0 ↔ (p 1 / p 0) * (q 2 / q 1) * (r 0 / r 2) = -1 := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, hp, hq, hr]
  rw [div_mul_div_comm, div_mul_div_comm, div_eq_iff (mul_ne_zero (mul_ne_zero hp0 hq1) hr2)]
  constructor <;> intro h <;> linarith

end W260

open OMA.S_mo_449544 in
theorem OMA.solution : type_of% @OMA.S_mo_449544.main := by
  rintro ⟨l, -, h⟩
  set L : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![l 0, l 1, l 2] with hL
  have hLdet : L.det ≠ 0 := by
    intro h0
    have := (h 0 1 2).1 h0
    revert this
    simp [Lc, uu, Matrix.det_fin_three]
  have hu : IsUnit L.det := isUnit_iff_ne_zero.mpr hLdet
  set c : Fin 15 → Fin 3 → ℝ := fun k => Matrix.vecMul (l k) L⁻¹ with hcdef
  have hv : ∀ m, Matrix.vecMul (c m) L = l m := by
    intro m
    simp only [c, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hu, Matrix.vecMul_one]
  have hc : ∀ i j k, (Matrix.of ![l i, l j, l k]).det
      = (Matrix.of ![c i, c j, c k]).det * L.det := by
    intro i j k
    rw [← Matrix.det_mul]
    congr 1
    ext a b
    rw [Matrix.mul_apply]
    fin_cases a
    · simp only [Matrix.of_apply, Matrix.cons_val_zero]
      rw [← hv i]; rfl
    · simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.head_cons]
      rw [← hv j]; rfl
    · simp only [Matrix.of_apply, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      rw [← hv k]; rfl
  have H : ∀ i j k, (Matrix.of ![c i, c j, c k]).det = 0 ↔
      (Matrix.of ![Lc i, Lc j, Lc k]).det = 0 := by
    intro i j k
    rw [← h i j k, hc, mul_eq_zero]
    simp [hLdet]
  have hrow : ∀ m : Fin 3, ∀ j, c (Fin.castLE (by norm_num) m) j = (1 : Matrix (Fin 3) (Fin 3) ℝ) m j := by
    intro m j
    rw [← Matrix.mul_nonsing_inv L hu, Matrix.mul_apply]
    fin_cases m <;> rfl
  have hc0 : ∀ j, c 0 j = (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 j := hrow 0
  have hc1 : ∀ j, c 1 j = (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 j := hrow 1
  have hc2 : ∀ j, c 2 j = (1 : Matrix (Fin 3) (Fin 3) ℝ) 2 j := hrow 2
  have d01 : ∀ k, (Matrix.of ![c 0, c 1, c k]).det = c k 2 := by
    intro k; rw [Matrix.det_fin_three]; simp [hc0, hc1, Matrix.one_apply]
  have d12 : ∀ k, (Matrix.of ![c 1, c 2, c k]).det = c k 0 := by
    intro k; rw [Matrix.det_fin_three]; simp [hc2, hc1, Matrix.one_apply]
  have d02 : ∀ k, (Matrix.of ![c 0, c 2, c k]).det = -c k 1 := by
    intro k; rw [Matrix.det_fin_three]; simp [hc0, hc2, Matrix.one_apply]
  have z01 : ∀ k, (Matrix.of ![Lc 0, Lc 1, Lc k]).det = 0 → c k 2 = 0 := by
    intro k hk; rw [← d01 k]; exact (H 0 1 k).2 hk
  have z12 : ∀ k, (Matrix.of ![Lc 1, Lc 2, Lc k]).det = 0 → c k 0 = 0 := by
    intro k hk; rw [← d12 k]; exact (H 1 2 k).2 hk
  have z02 : ∀ k, (Matrix.of ![Lc 0, Lc 2, Lc k]).det = 0 → c k 1 = 0 := by
    intro k hk; rw [← neg_eq_zero, ← d02 k]; exact (H 0 2 k).2 hk
  have n01 : ∀ k, (Matrix.of ![Lc 0, Lc 1, Lc k]).det ≠ 0 → c k 2 ≠ 0 := by
    intro k hk h0; apply hk; apply (H 0 1 k).1; rw [d01 k]; exact h0
  have n12 : ∀ k, (Matrix.of ![Lc 1, Lc 2, Lc k]).det ≠ 0 → c k 0 ≠ 0 := by
    intro k hk h0; apply hk; apply (H 1 2 k).1; rw [d12 k]; exact h0
  have n02 : ∀ k, (Matrix.of ![Lc 0, Lc 2, Lc k]).det ≠ 0 → c k 1 ≠ 0 := by
    intro k hk h0; apply hk; apply (H 0 2 k).1; rw [d02 k, h0, neg_zero]
  have a32 := z01 3 (by simp [Lc, uu, Matrix.det_fin_three])
  have a42 := z01 4 (by simp [Lc, uu, Matrix.det_fin_three])
  have a52 := z01 5 (by simp [Lc, uu, Matrix.det_fin_three])
  have a30 := n12 3 (by simp [Lc, uu, Matrix.det_fin_three])
  have a40 := n12 4 (by simp [Lc, uu, Matrix.det_fin_three])
  have a50 := n12 5 (by simp [Lc, uu, Matrix.det_fin_three])
  have a31 := n02 3 (by simp [Lc, uu, Matrix.det_fin_three])
  have a41 := n02 4 (by simp [Lc, uu, Matrix.det_fin_three])
  have a51 := n02 5 (by simp [Lc, uu, Matrix.det_fin_three])
  have b70 := z12 7 (by simp [Lc, uu, Matrix.det_fin_three])
  have b80 := z12 8 (by simp [Lc, uu, Matrix.det_fin_three])
  have b90 := z12 9 (by simp [Lc, uu, Matrix.det_fin_three])
  have b71 := n02 7 (by simp [Lc, uu, Matrix.det_fin_three])
  have b81 := n02 8 (by simp [Lc, uu, Matrix.det_fin_three])
  have b91 := n02 9 (by simp [Lc, uu, Matrix.det_fin_three])
  have b72 := n01 7 (by simp [Lc, uu, Matrix.det_fin_three])
  have b82 := n01 8 (by simp [Lc, uu, Matrix.det_fin_three])
  have b92 := n01 9 (by simp [Lc, uu, Matrix.det_fin_three])
  have r111 := z02 11 (by simp [Lc, uu, Matrix.det_fin_three])
  have r121 := z02 12 (by simp [Lc, uu, Matrix.det_fin_three])
  have r131 := z02 13 (by simp [Lc, uu, Matrix.det_fin_three])
  have r110 := n12 11 (by simp [Lc, uu, Matrix.det_fin_three])
  have r120 := n12 12 (by simp [Lc, uu, Matrix.det_fin_three])
  have r130 := n12 13 (by simp [Lc, uu, Matrix.det_fin_three])
  have r112 := n01 11 (by simp [Lc, uu, Matrix.det_fin_three])
  have r122 := n01 12 (by simp [Lc, uu, Matrix.det_fin_three])
  have r132 := n01 13 (by simp [Lc, uu, Matrix.det_fin_three])
  have T000 := (W260.tri _ _ _ a32 b70 r111 a30 b71 r112).1 ((H 3 7 11).2 (by simp [Lc, uu, Matrix.det_fin_three]))
  have T202 := (W260.tri _ _ _ a52 b70 r131 a50 b71 r132).1 ((H 5 7 13).2 (by simp [Lc, uu, Matrix.det_fin_three]))
  have T022 := (W260.tri _ _ _ a32 b90 r131 a30 b91 r132).1 ((H 3 9 13).2 (by simp [Lc, uu, Matrix.det_fin_three]))
  have T221 := (W260.tri _ _ _ a52 b90 r121 a50 b91 r122).1 ((H 5 9 12).2 (by simp [Lc, uu, Matrix.det_fin_three]))
  have T101 := (W260.tri _ _ _ a42 b70 r121 a40 b71 r122).1 ((H 4 7 12).2 (by simp [Lc, uu, Matrix.det_fin_three]))
  have T110 := (W260.tri _ _ _ a42 b80 r111 a40 b81 r112).1 ((H 4 8 11).2 (by simp [Lc, uu, Matrix.det_fin_three]))
  have T011 := (W260.tri _ _ _ a32 b80 r121 a30 b81 r122).1 ((H 3 8 12).2 (by simp [Lc, uu, Matrix.det_fin_three]))
  have hne : (Matrix.of ![Lc 4, Lc 7, Lc 11]).det ≠ 0 := by simp [Lc, uu, Matrix.det_fin_three]
  apply hne
  apply (H 4 7 11).1
  apply (W260.tri _ _ _ a42 b70 r111 a40 b71 r112).2
  exact W260.key _ _ _ _ _ _ _ _ _ (div_ne_zero a31 a30) (div_ne_zero b72 b71)
    (div_ne_zero b82 b81) (div_ne_zero r110 r112) (div_ne_zero r120 r122) (div_ne_zero r130 r132)
    T000 T202 T022 T221 T101 T110 T011
