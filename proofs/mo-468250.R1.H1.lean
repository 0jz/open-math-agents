import OMAReductions.R_mo_468250_R1
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Polynomial.Reverse

-- Step mo-468250.R1.H1: hypothesis H1 of reduction mo-468250.R1
-- Credit: @antigravity

namespace OMA.P_mo_468250_R1_H1

open Polynomial Matrix Finset

/-- Gram-matrix AM-GM bound: for any `n × n` complex matrix (`0 < n`),
`‖A.det‖ ^ 2 ≤ ((∑ i, ∑ j, ‖A i j‖ ^ 2) / n) ^ n`. -/
lemma norm_det_sq_le {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ) :
    ‖A.det‖ ^ 2 ≤ ((∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2) / (n : ℝ)) ^ n := by
  let G := A * Aᴴ
  have hG : G.IsHermitian := Matrix.isHermitian_mul_conjTranspose_self A
  let ev := hG.eigenvalues
  have hev_nn : ∀ i : Fin n, 0 ≤ ev i := fun i =>
    Matrix.eigenvalues_self_mul_conjTranspose_nonneg A i
  have hdet_eq : ‖A.det‖ ^ 2 = ∏ i : Fin n, ev i := by
    have h1 : (G.det).re = ∏ i : Fin n, ev i := by
      have hprod : G.det = ∏ i : Fin n, (ev i : ℂ) := hG.det_eq_prod_eigenvalues
      have hre : (∏ i : Fin n, (ev i : ℂ)).re = ∏ i : Fin n, ev i := by
        rw [← Complex.ofReal_prod, Complex.ofReal_re]
      rw [hprod, hre]
    have h2 : G.det = A.det * star A.det := by
      rw [Matrix.det_mul, Matrix.det_conjTranspose]
    have h3 : (A.det * star A.det).re = ‖A.det‖ ^ 2 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    linarith [congr_arg Complex.re h2]
  have htr_eq : ∑ i : Fin n, ev i = ∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2 := by
    have htr1 : (G.trace).re = ∑ i : Fin n, ev i := by
      have hsum : G.trace = ∑ i : Fin n, (ev i : ℂ) := hG.trace_eq_sum_eigenvalues
      have hre : (∑ i : Fin n, (ev i : ℂ)).re = ∑ i : Fin n, ev i := by
        rw [← Complex.ofReal_sum, Complex.ofReal_re]
      rw [hsum, hre]
    have htr2 : (G.trace).re = ∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2 := by
      simp only [G, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ : Fin n => (1 : ℝ) / (n : ℝ)) ev
    (fun _ _ => by positivity)
    (by simp [hn_pos.ne'])
    (fun i _ => hev_nn i)
  have hrhs : ∑ i : Fin n, ((1 : ℝ) / (n : ℝ)) * ev i =
      (∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2) / (n : ℝ) := by
    rw [← Finset.mul_sum, htr_eq, one_div, inv_mul_eq_div]
  have hlhs_nn : 0 ≤ ∏ i : Fin n, ev i ^ ((1 : ℝ) / (n : ℝ)) :=
    Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hev_nn i) _
  have hpow : (∏ i : Fin n, ev i ^ ((1 : ℝ) / (n : ℝ))) ^ n ≤
      ((∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2) / (n : ℝ)) ^ n := by
    rw [← hrhs]
    exact pow_le_pow_left₀ hlhs_nn hamgm n
  have hlhs_pow : (∏ i : Fin n, ev i ^ ((1 : ℝ) / (n : ℝ))) ^ n = ∏ i : Fin n, ev i := by
    rw [← Finset.prod_pow (s := Finset.univ)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hev_nn i), one_div, inv_mul_cancel₀ hn_pos.ne',
      Real.rpow_one]
  rw [hdet_eq, ← hlhs_pow]
  exact hpow

lemma sum_sq_Icc (d : ℕ) :
    6 * ∑ k ∈ Finset.Icc 1 d, k ^ 2 = d * (d + 1) * (2 * d + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le d)), mul_add, ih]
    ring

lemma sum_tri_Icc (d : ℕ) :
    6 * ∑ k ∈ Finset.Icc 2 d, (k * (k - 1) / 2) = (d + 1) * d * (d - 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rcases d with _ | d
    · simp
    · rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
      have hdiv : 2 ∣ (d + 2) * (d + 1) := by
        rcases Nat.even_or_odd d with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exact dvd_mul_of_dvd_left ⟨m + 1, by ring⟩ _
        · exact dvd_mul_of_dvd_right ⟨m + 1, by ring⟩ _
      have hmul : 6 * ((d + 2) * (d + 1) / 2) = 3 * ((d + 2) * (d + 1)) := by
        have h2 : 2 * ((d + 2) * (d + 1) / 2) = (d + 2) * (d + 1) := Nat.mul_div_cancel' hdiv
        omega
      have hsub : d + 1 + 1 - 1 = d + 1 := by omega
      have hsub2 : d + 1 - 1 = d := by omega
      rw [hsub, hsub2, hmul]
      ring

/-- For `d ≥ 3`, `(1 + 1/(8d))^(d - 2) ≤ 5/4`. -/
lemma one_add_inv_eight_mul_pow_le {d : ℕ} (hd : 3 ≤ d) :
    (1 + 1 / (8 * (d : ℝ))) ^ (d - 2) ≤ (5 / 4 : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : 1 + 1 / (8 * (d : ℝ)) ≤ Real.exp (1 / (8 * (d : ℝ))) := by
    linarith [Real.add_one_le_exp (1 / (8 * (d : ℝ)))]
  have h2 : (1 + 1 / (8 * (d : ℝ))) ^ (d - 2) ≤
      (Real.exp (1 / (8 * (d : ℝ)))) ^ (d - 2) :=
    pow_le_pow_left₀ (by positivity) h1 (d - 2)
  have h3 : (Real.exp (1 / (8 * (d : ℝ)))) ^ (d - 2) =
      Real.exp (((d - 2 : ℕ) : ℝ) / (8 * (d : ℝ))) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hexp_le : (((d - 2 : ℕ) : ℝ) / (8 * (d : ℝ))) ≤ 1 / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hle : ((d - 2 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (Nat.sub_le d 2)
    nlinarith
  have h4 : Real.exp (1 / 8 : ℝ) ≤ 5 / 4 := by
    have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hrpow : Real.exp (1 / 8 : ℝ) = (Real.exp 1) ^ (1 / 8 : ℝ) := by
      rw [← Real.exp_mul, one_mul]
    rw [hrpow]
    have hpow8 : ((Real.exp 1) ^ (1 / 8 : ℝ)) ^ (8 : ℕ) = Real.exp 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.exp_pos 1).le]
      norm_num
    have hlt8 : ((Real.exp 1) ^ (1 / 8 : ℝ)) ^ (8 : ℕ) < (5 / 4 : ℝ) ^ (8 : ℕ) := by
      rw [hpow8]
      have : (3 : ℝ) < (5 / 4 : ℝ) ^ (8 : ℕ) := by norm_num
      linarith
    exact le_of_lt (lt_of_pow_lt_pow_left₀ 8 (by norm_num) hlt8)
  exact h2.trans (h3.symm ▸ (Real.exp_le_exp.mpr hexp_le).trans h4)

/-- Numerical bound for all `d ≥ 3`:
`3 * ((5 / 24 : ℝ) * d * (d - 1)) ^ 2 < 3 ^ (d - 1)`. -/
lemma key_deg_ineq (d : ℕ) (hd : 3 ≤ d) :
    3 * ((5 / 24 : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) ^ 2 < (3 : ℝ) ^ (d - 1) := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rcases eq_or_lt_of_le hk with rfl | hk4
    · norm_num
    · have hk_ge4 : 4 ≤ k := hk4
      have hkR : (4 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk_ge4
      have hratio : (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1)) ^ 2 ≤
          (5 / 3 : ℝ) ^ 2 * ((k : ℝ) * ((k : ℝ) - 1)) ^ 2 := by
        have h1 : (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1)) = (k : ℝ) * ((k : ℝ) + 1) := by
          push_cast; ring
        rw [h1]
        have h2 : (k : ℝ) * ((k : ℝ) + 1) ≤ (5 / 3 : ℝ) * ((k : ℝ) * ((k : ℝ) - 1)) := by
          nlinarith
        have hnn : 0 ≤ (k : ℝ) * ((k : ℝ) + 1) := by positivity
        nlinarith
      have hstep : 3 * ((5 / 24 : ℝ) * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1)) ^ 2 ≤
          (25 / 9 : ℝ) * (3 * ((5 / 24 : ℝ) * (k : ℝ) * ((k : ℝ) - 1)) ^ 2) := by
        have hsq : ((5 / 24 : ℝ) * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1)) ^ 2 =
            (5 / 24 : ℝ) ^ 2 * (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1)) ^ 2 := by ring
        have hsq2 : ((5 / 24 : ℝ) * (k : ℝ) * ((k : ℝ) - 1)) ^ 2 =
            (5 / 24 : ℝ) ^ 2 * ((k : ℝ) * ((k : ℝ) - 1)) ^ 2 := by ring
        rw [hsq, hsq2]
        nlinarith [hratio]
      have hpow : (3 : ℝ) ^ (k + 1 - 1) = 3 * (3 : ℝ) ^ (k - 1) := by
        rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ']
      rw [hpow]
      have hlt : (25 / 9 : ℝ) * (3 * ((5 / 24 : ℝ) * (k : ℝ) * ((k : ℝ) - 1)) ^ 2) <
          (25 / 9 : ℝ) * (3 : ℝ) ^ (k - 1) := by linarith
      have hpos3 : (0 : ℝ) < (3 : ℝ) ^ (k - 1) := by positivity
      linarith

/-- Inductive Taylor-remainder lemma for monomials `X^k`. -/
lemma monomial_deriv_diff (k : ℕ) {z w : ℂ} (hz1 : ‖z‖ ≤ 1) :
    ∃ Q : ℂ, (w - z) * (k : ℂ) * z ^ (k - 1) - (w ^ k - z ^ k) = (z - w) ^ 2 * Q ∧
      ‖Q‖ ≤ ((k * (k - 1) / 2 : ℕ) : ℝ) * (max 1 ‖w‖) ^ (k - 2) := by
  induction k with
  | zero =>
    refine ⟨0, by simp, by simp⟩
  | succ k ih =>
    rcases k with _ | k
    · refine ⟨0, by simp, by simp⟩
    · obtain ⟨Qk, hQk_eq, hQk_norm⟩ := ih
      refine ⟨w * Qk - ((k + 1 : ℕ) : ℂ) * z ^ k, ?_, ?_⟩
      · have hk1 : (k + 1 - 1 : ℕ) = k := by omega
        have hk2 : (k + 1 + 1 - 1 : ℕ) = k + 1 := by omega
        rw [hk1] at hQk_eq
        rw [hk2]
        have hpow_w : w ^ (k + 1 + 1) = w * w ^ (k + 1) := by ring
        have hpow_z : z ^ (k + 1 + 1) = z * z ^ (k + 1) := by ring
        have hpow_z2 : z ^ (k + 1) = z * z ^ k := by ring
        rw [hpow_w, hpow_z, hpow_z2]
        push_cast at hQk_eq ⊢
        linear_combination w * hQk_eq
      · let M := max 1 ‖w‖
        have hM1 : 1 ≤ M := le_max_left 1 ‖w‖
        have hMw : ‖w‖ ≤ M := le_max_right 1 ‖w‖
        have hM_nn : 0 ≤ M := le_trans (by norm_num) hM1
        have hzpow : ‖z ^ k‖ ≤ 1 := by
          rw [norm_pow]
          exact pow_le_one₀ (norm_nonneg z) hz1
        have h1 : ‖w * Qk - ((k + 1 : ℕ) : ℂ) * z ^ k‖ ≤
            M * (((k + 1) * k / 2 : ℕ) : ℝ) * M ^ (k - 1) + (k + 1 : ℝ) := by
          calc ‖w * Qk - ((k + 1 : ℕ) : ℂ) * z ^ k‖
              ≤ ‖w * Qk‖ + ‖((k + 1 : ℕ) : ℂ) * z ^ k‖ := norm_sub_le _ _
            _ = ‖w‖ * ‖Qk‖ + ((k + 1 : ℕ) : ℝ) * ‖z ^ k‖ := by
              rw [norm_mul, norm_mul, Complex.norm_natCast]
            _ ≤ M * (((k + 1) * (k + 1 - 1) / 2 : ℕ) : ℝ) * M ^ (k + 1 - 2) + (k + 1 : ℝ) * 1 := by
              have hmul : ‖w‖ * ‖Qk‖ ≤ M * (((k + 1) * (k + 1 - 1) / 2 : ℕ) : ℝ) * M ^ (k + 1 - 2) := by
                rw [mul_assoc]
                exact mul_le_mul hMw hQk_norm (norm_nonneg _) hM_nn
              have hterm2 : ((k + 1 : ℕ) : ℝ) * ‖z ^ k‖ ≤ (k + 1 : ℝ) * 1 := by
                push_cast
                exact mul_le_mul_of_nonneg_left hzpow (by positivity)
              linarith
            _ = M * (((k + 1) * k / 2 : ℕ) : ℝ) * M ^ (k - 1) + (k + 1 : ℝ) := by
              have ha : k + 1 - 1 = k := by omega
              have hb : k + 1 - 2 = k - 1 := by omega
              rw [ha, hb]
              ring
        have htri : ((k + 1) * k / 2 : ℕ) + (k + 1) = (k + 2) * (k + 1) / 2 := by
          have hdiv1 : 2 ∣ (k + 1) * k := by
            rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
            · exact dvd_mul_of_dvd_right ⟨m, by ring⟩ _
            · exact dvd_mul_of_dvd_left ⟨m + 1, by ring⟩ _
          have hdiv2 : 2 ∣ (k + 2) * (k + 1) := by
            rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
            · exact dvd_mul_of_dvd_left ⟨m + 1, by ring⟩ _
            · exact dvd_mul_of_dvd_right ⟨m + 1, by ring⟩ _
          have hd1 := Nat.mul_div_cancel' hdiv1
          have hd2 := Nat.mul_div_cancel' hdiv2
          apply Nat.mul_left_cancel (by omega : 0 < 2)
          linarith
        have hk2_sub : k + 1 + 1 - 2 = k := by omega
        have hk2_sub1 : k + 1 + 1 - 1 = k + 1 := by omega
        rw [hk2_sub, hk2_sub1]
        rcases k with _ | k
        · have h1_zero : ‖w * Qk - ((0 + 1 : ℕ) : ℂ) * z ^ 0‖ ≤ 1 := by
            simpa using h1
          have hMpow_ge1 : (1 : ℝ) ≤ M ^ 0 := by simp
          simpa using h1_zero.trans hMpow_ge1
        · have hMpow : M * M ^ ((k + 1) - 1) = M ^ (k + 1) := by
            rw [show k + 1 - 1 = k by omega, ← pow_succ']
          have hMpow_ge1 : (1 : ℝ) ≤ M ^ (k + 1) := one_le_pow₀ hM1
          have hA : M * (((k + 1 + 1) * (k + 1) / 2 : ℕ) : ℝ) * M ^ ((k + 1) - 1) =
              (((k + 1 + 1) * (k + 1) / 2 : ℕ) : ℝ) * M ^ (k + 1) := by
            calc M * (((k + 1 + 1) * (k + 1) / 2 : ℕ) : ℝ) * M ^ ((k + 1) - 1)
                = (((k + 1 + 1) * (k + 1) / 2 : ℕ) : ℝ) * (M * M ^ ((k + 1) - 1)) := by ring
              _ = (((k + 1 + 1) * (k + 1) / 2 : ℕ) : ℝ) * M ^ (k + 1) := by rw [hMpow]
          have hB : ((k + 1 : ℕ) : ℝ) + 1 ≤ (((k + 1 : ℕ) : ℝ) + 1) * M ^ (k + 1) :=
            le_mul_of_one_le_right (by positivity) hMpow_ge1
          have hC : (((k + 1 + 1) * (k + 1) / 2 : ℕ) : ℝ) + (((k + 1 : ℕ) : ℝ) + 1) =
              (((k + 1 + 2) * (k + 1 + 1) / 2 : ℕ) : ℝ) := by
            exact_mod_cast htri
          rw [hA] at h1
          change ‖w * Qk - ↑(k + 1 + 1) * z ^ (k + 1)‖ ≤
            ↑((k + 1 + 2) * (k + 1 + 1) / 2) * M ^ (k + 1)
          have hsum_le : ↑((k + 1 + 1) * (k + 1) / 2) * M ^ (k + 1) + (↑k + 1 + 1) ≤
              ↑((k + 1 + 2) * (k + 1 + 1) / 2) * M ^ (k + 1) := by
            have h12 : (↑k + 1 + 1 : ℝ) ≤ (↑k + 1 + 1 : ℝ) * M ^ (k + 1) := by
              push_cast at hB; exact hB
            have hC' : ↑((k + 1 + 1) * (k + 1) / 2) * M ^ (k + 1) + (↑k + 1 + 1) * M ^ (k + 1) =
                ↑((k + 1 + 2) * (k + 1 + 1) / 2) * M ^ (k + 1) := by
              rw [← add_mul]
              congr 1
              push_cast at hC ⊢
              exact hC
            linarith
          push_cast at h1 ⊢
          exact h1.trans hsum_le

/-- Derivative difference bound: if `p(z) = 0` and `p(w) = 0` with `z ≠ w`,
`‖z‖ ≤ 1`, and `‖w‖ ≤ 1 + 1/(8d)`, then
`‖p'.eval z‖ ≤ ‖z - w‖ * (5/4) * H * ((d+1)*d*(d-1))/6`. -/
lemma norm_deriv_eval_le {d H : ℕ} (hd : 3 ≤ d) (p : Polynomial ℤ)
    (hdeg : p.natDegree = d) (hht : ∀ i : ℕ, (p.coeff i).natAbs ≤ H)
    {z w : ℂ} (hzw : z ≠ w)
    (hz : p.eval₂ (Int.castRingHom ℂ) z = 0)
    (hw : p.eval₂ (Int.castRingHom ℂ) w = 0)
    (hz1 : ‖z‖ ≤ 1) (hw1 : ‖w‖ ≤ 1 + 1 / (8 * (d : ℝ))) :
    ‖(p.map (Int.castRingHom ℂ)).derivative.eval z‖ ≤
      ‖z - w‖ * (5 / 4 : ℝ) * (H : ℝ) * (((d + 1) * d * (d - 1) : ℕ) : ℝ) / 6 := by
  let pC := p.map (Int.castRingHom ℂ)
  have hpC_deg : pC.natDegree ≤ d := natDegree_map_le.trans hdeg.le
  have hzC : pC.eval z = 0 := by simpa [pC, eval_map] using hz
  have hwC : pC.eval w = 0 := by simpa [pC, eval_map] using hw
  have hsum_deriv : pC.derivative.eval z =
      ∑ k ∈ Finset.Icc 1 d, pC.coeff k * (k : ℂ) * z ^ (k - 1) := by
    have hpC_ddeg : pC.derivative.natDegree < d :=
      lt_of_le_of_lt ((Polynomial.natDegree_derivative_le pC).trans
        (Nat.sub_le_sub_right hpC_deg 1)) (by omega)
    rw [eval_eq_sum_range' hpC_ddeg, Finset.range_eq_Ico]
    have hshift : ∑ i ∈ Finset.Ico 0 d, pC.derivative.coeff i * z ^ i =
        ∑ k ∈ Finset.Icc 1 d, pC.derivative.coeff (k - 1) * z ^ (k - 1) := by
      change ∑ i ∈ Finset.Ico 0 d, pC.derivative.coeff ((i + 1) - 1) * z ^ ((i + 1) - 1) =
        ∑ k ∈ Finset.Ico (0 + 1) (d + 1), pC.derivative.coeff (k - 1) * z ^ (k - 1)
      exact Finset.sum_Ico_add' (fun k => pC.derivative.coeff (k - 1) * z ^ (k - 1)) 0 d 1
    rw [hshift]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    rw [coeff_derivative, show k - 1 + 1 = k by omega]
    have hk1 : ((k - 1 : ℕ) : ℂ) + 1 = (k : ℂ) := by exact_mod_cast (by omega : k - 1 + 1 = k)
    rw [hk1]
  have hsum_eval : pC.eval w - pC.eval z =
      ∑ k ∈ Finset.Icc 1 d, pC.coeff k * (w ^ k - z ^ k) := by
    rw [eval_eq_sum_range' (lt_of_le_of_lt hpC_deg (Nat.lt_succ_self d)),
      eval_eq_sum_range' (lt_of_le_of_lt hpC_deg (Nat.lt_succ_self d)),
      ← Finset.sum_sub_distrib, Finset.range_eq_Ico]
    change ∑ x ∈ Finset.Ico 0 (d + 1), (pC.coeff x * w ^ x - pC.coeff x * z ^ x) = _
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < d + 1)]
    simp only [pow_zero, sub_self, zero_add]
    rw [show Finset.Ico 1 (d + 1) = Finset.Icc 1 d by rfl]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  choose Q hQ_eq hQ_norm using fun k : ℕ => monomial_deriv_diff k (z := z) (w := w) hz1
  have hdiff_eq : (w - z) * pC.derivative.eval z =
      (z - w) ^ 2 * ∑ k ∈ Finset.Icc 2 d, pC.coeff k * Q k := by
    have h0 : (w - z) * pC.derivative.eval z =
        (w - z) * pC.derivative.eval z - (pC.eval w - pC.eval z) := by
      rw [hwC, hzC, sub_self, sub_zero]
    rw [h0, hsum_deriv, hsum_eval, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have h1 : Finset.Icc 1 d = insert 1 (Finset.Icc 2 d) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp)]
    have hfirst : (w - z) * (pC.coeff 1 * ((1 : ℕ) : ℂ) * z ^ (1 - 1)) -
        pC.coeff 1 * (w ^ 1 - z ^ 1) = 0 := by
      simp; ring
    rw [hfirst, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    linear_combination pC.coeff k * hQ_eq k
  have hcoeff_le : ∀ k : ℕ, ‖pC.coeff k‖ ≤ (H : ℝ) := by
    intro k
    simp only [pC, coeff_map, eq_intCast, Complex.norm_intCast]
    have hnat : ((p.coeff k).natAbs : ℝ) ≤ (H : ℝ) := Nat.cast_le.mpr (hht k)
    simpa [Int.cast_abs] using hnat
  have hM_le : (max 1 ‖w‖) ^ (d - 2) ≤ (5 / 4 : ℝ) := by
    rcases le_or_gt ‖w‖ 1 with hw_le | hw_gt
    · rw [max_eq_left hw_le, one_pow]
      norm_num
    · rw [max_eq_right hw_gt.le]
      exact le_trans (pow_le_pow_left₀ (norm_nonneg w) hw1 (d - 2))
        (one_add_inv_eight_mul_pow_le hd)
  have hM_ge1 : (1 : ℝ) ≤ max 1 ‖w‖ := le_max_left 1 ‖w‖
  have hsum_norm : ‖∑ k ∈ Finset.Icc 2 d, pC.coeff k * Q k‖ ≤
      (5 / 4 : ℝ) * (H : ℝ) * (((d + 1) * d * (d - 1) : ℕ) : ℝ) / 6 := by
    have h1 : ‖∑ k ∈ Finset.Icc 2 d, pC.coeff k * Q k‖ ≤
        ∑ k ∈ Finset.Icc 2 d, ‖pC.coeff k‖ * ‖Q k‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [norm_mul]
    have h2 : ∑ k ∈ Finset.Icc 2 d, ‖pC.coeff k‖ * ‖Q k‖ ≤
        ∑ k ∈ Finset.Icc 2 d, (H : ℝ) * (((k * (k - 1) / 2 : ℕ) : ℝ) * (5 / 4 : ℝ)) := by
      refine Finset.sum_le_sum fun k hk => ?_
      rw [Finset.mem_Icc] at hk
      have hpow_le : (max 1 ‖w‖) ^ (k - 2) ≤ (5 / 4 : ℝ) :=
        (pow_le_pow_right₀ hM_ge1 (by omega : k - 2 ≤ d - 2)).trans hM_le
      have hQk_le : ‖Q k‖ ≤ ((k * (k - 1) / 2 : ℕ) : ℝ) * (5 / 4 : ℝ) :=
        (hQ_norm k).trans (mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _))
      exact mul_le_mul (hcoeff_le k) hQk_le (norm_nonneg _) (Nat.cast_nonneg _)
    have hsum_triR : ∑ k ∈ Finset.Icc 2 d, ((k * (k - 1) / 2 : ℕ) : ℝ) =
        (((d + 1) * d * (d - 1) : ℕ) : ℝ) / 6 := by
      have hnat : (6 * ∑ k ∈ Finset.Icc 2 d, k * (k - 1) / 2 : ℝ) =
          (((d + 1) * d * (d - 1) : ℕ) : ℝ) := by
        exact_mod_cast sum_tri_Icc d
      push_cast at hnat ⊢
      linarith
    have h3 : ∑ k ∈ Finset.Icc 2 d, (H : ℝ) * (((k * (k - 1) / 2 : ℕ) : ℝ) * (5 / 4 : ℝ)) =
        (5 / 4 : ℝ) * (H : ℝ) * (((d + 1) * d * (d - 1) : ℕ) : ℝ) / 6 := by
      have hfac : ∑ k ∈ Finset.Icc 2 d, (H : ℝ) * (((k * (k - 1) / 2 : ℕ) : ℝ) * (5 / 4 : ℝ)) =
          (H : ℝ) * (5 / 4 : ℝ) * ∑ k ∈ Finset.Icc 2 d, ((k * (k - 1) / 2 : ℕ) : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hfac, hsum_triR]
      ring
    exact (h1.trans h2).trans_eq h3
  have hzw_pos : 0 < ‖z - w‖ := norm_sub_pos_iff.mpr hzw
  have hnorm_eq : ‖z - w‖ * ‖pC.derivative.eval z‖ =
      ‖z - w‖ ^ 2 * ‖∑ k ∈ Finset.Icc 2 d, pC.coeff k * Q k‖ := by
    have hl : ‖(w - z) * pC.derivative.eval z‖ = ‖z - w‖ * ‖pC.derivative.eval z‖ := by
      rw [norm_mul, norm_sub_rev]
    have hr : ‖(z - w) ^ 2 * ∑ k ∈ Finset.Icc 2 d, pC.coeff k * Q k‖ =
        ‖z - w‖ ^ 2 * ‖∑ k ∈ Finset.Icc 2 d, pC.coeff k * Q k‖ := by
      rw [norm_mul, norm_pow]
    rw [← hl, ← hr, hdiff_eq]
  have hmul_le : ‖z - w‖ * ‖pC.derivative.eval z‖ ≤
      ‖z - w‖ * (‖z - w‖ * (5 / 4 : ℝ) * (H : ℝ) * (((d + 1) * d * (d - 1) : ℕ) : ℝ) / 6) := by
    rw [hnorm_eq]
    have hrhs_eq : ‖z - w‖ * (‖z - w‖ * (5 / 4 : ℝ) * (H : ℝ) * (((d + 1) * d * (d - 1) : ℕ) : ℝ) / 6) =
        ‖z - w‖ ^ 2 * ((5 / 4 : ℝ) * (H : ℝ) * (((d + 1) * d * (d - 1) : ℕ) : ℝ) / 6) := by ring
    rw [hrhs_eq]
    exact mul_le_mul_of_nonneg_left hsum_norm (sq_nonneg _)
  exact le_of_mul_le_mul_left hmul_le hzw_pos

/-- Nonzero Sylvester resultant for an irreducible integer polynomial of degree `≥ 3`. -/
lemma sylvester_det_ne_zero {d : ℕ} (hd : 3 ≤ d) (p : Polynomial ℤ)
    (hdeg : p.natDegree = d) (hirr : Irreducible (p.map (Int.castRingHom ℚ))) :
    (p.derivative.sylvester p (d - 1) d).det ≠ 0 := by
  let pQ := p.map (Int.castRingHom ℚ)
  have hpQ_deg : pQ.natDegree = d := by
    simpa [pQ] using (natDegree_map_eq_of_injective Int.cast_injective p).trans hdeg
  have hpQ_deriv_deg : pQ.derivative.natDegree = d - 1 := by
    apply le_antisymm ((Polynomial.natDegree_derivative_le pQ).trans (by rw [hpQ_deg]))
    apply Polynomial.le_natDegree_of_ne_zero
    rw [Polynomial.coeff_derivative, show d - 1 + 1 = d by omega]
    have hlc : pQ.coeff d ≠ 0 := by
      have : pQ ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hpQ_deg; omega
      simpa [Polynomial.leadingCoeff, hpQ_deg] using Polynomial.leadingCoeff_ne_zero.mpr this
    have hd_ne : ((d - 1 : ℕ) : ℚ) + 1 ≠ 0 := by positivity
    exact mul_ne_zero hlc hd_ne
  have hpQ_deriv_ne : pQ.derivative ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hpQ_deriv_deg
    omega
  have hndvd : ¬ pQ ∣ pQ.derivative := by
    intro hdvd
    have hle := Polynomial.natDegree_le_of_dvd hdvd hpQ_deriv_ne
    omega
  have hcop : IsCoprime pQ.derivative pQ := by
    have h1 : IsCoprime pQ pQ.derivative := hirr.coprime_iff_not_dvd.mpr hndvd
    exact h1.symm
  have hresQ : pQ.derivative.resultant pQ ≠ 0 :=
    Polynomial.resultant_ne_zero pQ.derivative pQ hcop
  have hmap : ((p.derivative.sylvester p (d - 1) d).det : ℚ) = pQ.derivative.resultant pQ := by
    have h1 : (p.derivative.sylvester p (d - 1) d).det = p.derivative.resultant p (d - 1) d := rfl
    change (Int.castRingHom ℚ) (p.derivative.sylvester p (d - 1) d).det = _
    rw [h1, ← Polynomial.resultant_map_map, ← derivative_map]
    change pQ.derivative.resultant pQ (d - 1) d = pQ.derivative.resultant pQ
    rw [hpQ_deriv_deg, hpQ_deg]
  intro h0
  apply hresQ
  rw [← hmap, h0, Int.cast_zero]

/-- Final algebraic contradiction from the Gram AM-GM determinant bound. -/
lemma core_sep_final_ineq {d H : ℕ} (hd : 3 ≤ d) (hH : 0 < H) (delta : ℝ) (hdelta : 0 < delta)
    (hbound :
      (Real.sqrt ((d : ℝ) * (2 * (d : ℝ) + 1) / 6)) ^ (2 * (d - 1)) *
        (Real.sqrt (((d : ℝ) + 1) * (2 * (d : ℝ) + 1) / 6) /
          (((5 / 4 : ℝ) * (((d + 1) * d * (d - 1) : ℕ) : ℝ) / 6) * delta)) ^ 2 ≤
      ((2 * (d : ℝ) * ((d : ℝ) * ((d : ℝ) + 1) * (2 * (d : ℝ) + 1) / 6) * (H : ℝ) ^ 2) /
        ((d - 1 + d : ℕ) : ℝ)) ^ (d - 1 + d)) :
    Real.rpow ((d + 1 : ℝ) * (H : ℝ)) (-(2 * (d : ℝ))) < delta := by
  let m : ℕ := d - 1
  let n : ℕ := m + d
  have hn_pos : 0 < n := by omega
  let s : ℝ := Real.sqrt ((d : ℝ) * (2 * (d : ℝ) + 1) / 6)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  let D0 : ℝ := (5 / 4 : ℝ) * (((d + 1) * d * (d - 1) : ℕ) : ℝ) / 6
  have hD0_pos : 0 < D0 := by
    have hnat : 0 < (d + 1) * d * (d - 1) :=
      Nat.mul_pos (Nat.mul_pos (Nat.succ_pos d) (by omega)) (by omega)
    have hR : (0 : ℝ) < (((d + 1) * d * (d - 1) : ℕ) : ℝ) := Nat.cast_pos.mpr hnat
    positivity
  let K : ℝ := Real.sqrt (((d : ℝ) + 1) * (2 * (d : ℝ) + 1) / 6) / (D0 * delta)
  have hbound' : s ^ (2 * m) * K ^ 2 ≤
      ((2 * (d : ℝ) * ((d : ℝ) * ((d : ℝ) + 1) * (2 * (d : ℝ) + 1) / 6) * (H : ℝ) ^ 2) / (n : ℝ)) ^ n :=
    hbound
  by_contra hle
  push Not at hle
  have hbase_pos : 0 < ((d : ℝ) + 1) * (H : ℝ) := by positivity
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hdelta_sq_le : delta ^ 2 ≤ (((d : ℝ) + 1) * (H : ℝ)) ^ (-(4 * (d : ℝ))) := by
    have h1 : delta ^ 2 ≤ (Real.rpow ((d + 1 : ℝ) * (H : ℝ)) (-(2 * (d : ℝ)))) ^ 2 :=
      pow_le_pow_left₀ hdelta.le hle 2
    have h2 : (Real.rpow ((d + 1 : ℝ) * (H : ℝ)) (-(2 * (d : ℝ)))) ^ 2 =
        Real.rpow ((d + 1 : ℝ) * (H : ℝ)) (-(4 * (d : ℝ))) := by
      change (((d + 1 : ℝ) * (H : ℝ)) ^ (-(2 * (d : ℝ)))) ^ (2 : ℕ) = _
      rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_pos.le]
      congr 1; ring
    exact h1.trans_eq h2
  have hinv_ge : (((d : ℝ) + 1) * (H : ℝ)) ^ (4 * d) ≤ 1 / delta ^ 2 := by
    have h4d_cast : (4 * (d : ℝ)) = ((4 * d : ℕ) : ℝ) := by
      rw [Nat.cast_mul]; norm_num
    have hrpow : (((d : ℝ) + 1) * (H : ℝ)) ^ (-(4 * (d : ℝ))) =
        1 / (((d : ℝ) + 1) * (H : ℝ)) ^ (4 * d) := by
      rw [Real.rpow_neg hbase_pos.le, one_div, h4d_cast, Real.rpow_natCast]
    rw [hrpow] at hdelta_sq_le
    rw [le_div_iff₀ (sq_pos_of_pos hdelta)]
    have := mul_le_mul_of_nonneg_left hdelta_sq_le
      (by positivity : (0 : ℝ) ≤ (((d : ℝ) + 1) * (H : ℝ)) ^ (4 * d))
    rwa [mul_one_div_cancel (by positivity)] at this
  have hK_sq : K ^ 2 = (((d : ℝ) + 1) * (2 * (d : ℝ) + 1) / 6) / (D0 ^ 2 * delta ^ 2) := by
    dsimp [K]
    rw [div_pow, Real.sq_sqrt (by positivity), mul_pow]
  have hLHS_ge : (s ^ 2) ^ m * ((((d : ℝ) + 1) * (2 * (d : ℝ) + 1) / 6) / D0 ^ 2) *
      (((d : ℝ) + 1) * (H : ℝ)) ^ (4 * d) ≤ s ^ (2 * m) * K ^ 2 := by
    rw [show s ^ (2 * m) = (s ^ 2) ^ m by rw [pow_mul], hK_sq]
    have hK_eq : (((d : ℝ) + 1) * (2 * (d : ℝ) + 1) / 6) / (D0 ^ 2 * delta ^ 2) =
        ((((d : ℝ) + 1) * (2 * (d : ℝ) + 1) / 6) / D0 ^ 2) * (1 / delta ^ 2) := by ring
    rw [hK_eq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hinv_ge (by positivity)
  have hcompare := hLHS_ge.trans hbound'
  have h4d_eq : 4 * d = 2 + 2 * n := by omega
  have hH_pow_ge : (H : ℝ) ^ (2 * n) ≤ (H : ℝ) ^ (4 * d) := by
    rw [h4d_eq, pow_add]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hH1)
  have h2d_n : (2 * (d : ℝ) / (n : ℝ)) ^ n ≤ 3 := by
    have h1 : 2 * (d : ℝ) / (n : ℝ) = 1 + 1 / (n : ℝ) := by
      have hnR : (n : ℝ) = 2 * (d : ℝ) - 1 := by
        have : (n + 1 : ℕ) = 2 * d := by omega
        have hcast : ((n + 1 : ℕ) : ℝ) = ((2 * d : ℕ) : ℝ) := congr_arg Nat.cast this
        push_cast at hcast; linarith
      rw [hnR]
      have hn_ne : 2 * (d : ℝ) - 1 ≠ 0 := by
        have : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
        linarith
      field_simp [hn_ne]
      ring
    have h2 : (1 + 1 / (n : ℝ)) ^ n ≤ (Real.exp (1 / (n : ℝ))) ^ n :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (n : ℝ))]) n
    have h3 : (Real.exp (1 / (n : ℝ))) ^ n = Real.exp 1 := by
      rw [← Real.exp_nat_mul]
      congr 1
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
      field_simp [hn_ne]
    have h4 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    linarith [h1.symm ▸ h2, h3]
  let P : ℝ := (d : ℝ) * (2 * (d : ℝ) + 1) / 6
  let Q : ℝ := ((d : ℝ) + 1) * (2 * (d : ℝ) + 1) / 6
  have hP_pos : 0 < P := by positivity
  have hQ_pos : 0 < Q := by positivity
  have hRHS_eq : ((2 * (d : ℝ) * ((d : ℝ) * ((d : ℝ) + 1) * (2 * (d : ℝ) + 1) / 6) * (H : ℝ) ^ 2) / (n : ℝ)) ^ n =
      (2 * (d : ℝ) / (n : ℝ)) ^ n * ((d : ℝ) + 1) ^ n * P ^ n * (H : ℝ) ^ (2 * n) := by
    have hbase : (2 * (d : ℝ) * ((d : ℝ) * ((d : ℝ) + 1) * (2 * (d : ℝ) + 1) / 6) * (H : ℝ) ^ 2) / (n : ℝ) =
        (2 * (d : ℝ) / (n : ℝ)) * ((d : ℝ) + 1) * P * (H : ℝ) ^ 2 := by
      dsimp [P]; ring
    rw [hbase, mul_pow, mul_pow, mul_pow, ← pow_mul, mul_comm 2 n]
  have hP_n : P ^ n = P ^ m * ((d : ℝ) ^ d * (2 * (d : ℝ) + 1) ^ d / 6 ^ d) := by
    have hn_md : n = m + d := rfl
    rw [hn_md, pow_add]
    congr 1
    dsimp [P]
    rw [div_pow, mul_pow]
  have h2d1_le : 2 * (d : ℝ) + 1 ≤ 2 * ((d : ℝ) + 1) := by linarith
  have hd_le : (d : ℝ) ≤ (d : ℝ) + 1 := by linarith
  have hP_split : (d : ℝ) ^ d * (2 * (d : ℝ) + 1) ^ d / 6 ^ d =
      Q * ((d : ℝ) ^ d * (2 * (d : ℝ) + 1) ^ (d - 1) / (6 ^ (d - 1) * ((d : ℝ) + 1))) := by
    have hpow_2d : (2 * (d : ℝ) + 1) ^ d = (2 * (d : ℝ) + 1) * (2 * (d : ℝ) + 1) ^ (d - 1) := by
      nth_rw 2 [show d = (d - 1) + 1 by omega]
      rw [pow_succ']
    have hpow_6 : (6 : ℝ) ^ d = 6 * (6 : ℝ) ^ (d - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
    rw [hpow_2d, hpow_6]
    dsimp [Q]
    have hd1_ne : (d : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hd1_ne]
  have hRHS_bound : ((2 * (d : ℝ) * ((d : ℝ) * ((d : ℝ) + 1) * (2 * (d : ℝ) + 1) / 6) * (H : ℝ) ^ 2) / (n : ℝ)) ^ n ≤
      P ^ m * Q * (H : ℝ) ^ (2 * n) * (3 * ((d : ℝ) + 1) ^ (4 * d - 3) / (3 : ℝ) ^ (d - 1)) := by
    rw [hRHS_eq, hP_n, hP_split]
    have h2d1_pow : (2 * (d : ℝ) + 1) ^ (d - 1) ≤ (2 * ((d : ℝ) + 1)) ^ (d - 1) :=
      pow_le_pow_left₀ (by positivity) h2d1_le (d - 1)
    have hd_pow : (d : ℝ) ^ d ≤ ((d : ℝ) + 1) ^ d :=
      pow_le_pow_left₀ (by positivity) hd_le d
    have hmain_fac : (2 * (d : ℝ) / (n : ℝ)) ^ n * ((d : ℝ) + 1) ^ n *
        ((d : ℝ) ^ d * (2 * (d : ℝ) + 1) ^ (d - 1) / ((6 : ℝ) ^ (d - 1) * ((d : ℝ) + 1))) ≤
        3 * ((d : ℝ) + 1) ^ (4 * d - 3) / (3 : ℝ) ^ (d - 1) := by
      have hsub : ((d : ℝ) + 1) ^ n * ((d : ℝ) ^ d * (2 * (d : ℝ) + 1) ^ (d - 1) / ((6 : ℝ) ^ (d - 1) * ((d : ℝ) + 1))) ≤
          ((d : ℝ) + 1) ^ (4 * d - 3) / (3 : ℝ) ^ (d - 1) := by
        have hB : ((d : ℝ) + 1) ^ n * (((d : ℝ) + 1) ^ d * (2 * ((d : ℝ) + 1)) ^ (d - 1) /
            ((6 : ℝ) ^ (d - 1) * ((d : ℝ) + 1))) = ((d : ℝ) + 1) ^ (4 * d - 3) / (3 : ℝ) ^ (d - 1) := by
          have hdiv1 : (2 * ((d : ℝ) + 1)) ^ (d - 1) / ((6 : ℝ) ^ (d - 1) * ((d : ℝ) + 1)) =
              ((d : ℝ) + 1) ^ (d - 1) / ((3 : ℝ) ^ (d - 1) * ((d : ℝ) + 1)) := by
            rw [mul_pow, show (6 : ℝ) = 2 * 3 by norm_num, mul_pow]
            have h2ne : (2 : ℝ) ^ (d - 1) ≠ 0 := by positivity
            field_simp [h2ne]
          have hn1 : ((d : ℝ) + 1) ^ n = ((d : ℝ) + 1) * ((d : ℝ) + 1) ^ (n - 1) := by
            conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
          rw [mul_div_assoc (((d : ℝ) + 1) ^ d), hdiv1, hn1]
          have hd1_ne : (d : ℝ) + 1 ≠ 0 := by positivity
          have hexp2 : (n - 1) + d + (d - 1) = 4 * d - 3 := by dsimp only [n, m]; omega
          calc (((d : ℝ) + 1) * ((d : ℝ) + 1) ^ (n - 1)) *
                (((d : ℝ) + 1) ^ d * (((d : ℝ) + 1) ^ (d - 1) / ((3 : ℝ) ^ (d - 1) * ((d : ℝ) + 1))))
              = ((d : ℝ) + 1) ^ ((n - 1) + d + (d - 1)) / (3 : ℝ) ^ (d - 1) := by
                rw [pow_add, pow_add]; field_simp [hd1_ne]
            _ = ((d : ℝ) + 1) ^ (4 * d - 3) / (3 : ℝ) ^ (d - 1) := by rw [hexp2]
        have hC : ((d : ℝ) + 1) ^ n * ((d : ℝ) ^ d * (2 * (d : ℝ) + 1) ^ (d - 1) /
            ((6 : ℝ) ^ (d - 1) * ((d : ℝ) + 1))) ≤
            ((d : ℝ) + 1) ^ n * (((d : ℝ) + 1) ^ d * (2 * ((d : ℝ) + 1)) ^ (d - 1) /
            ((6 : ℝ) ^ (d - 1) * ((d : ℝ) + 1))) := by
          gcongr
        exact hC.trans_eq hB
      have hmul3 : (2 * (d : ℝ) / (n : ℝ)) ^ n *
          (((d : ℝ) + 1) ^ n * ((d : ℝ) ^ d * (2 * (d : ℝ) + 1) ^ (d - 1) /
          ((6 : ℝ) ^ (d - 1) * ((d : ℝ) + 1)))) ≤
          3 * (((d : ℝ) + 1) ^ (4 * d - 3) / (3 : ℝ) ^ (d - 1)) :=
        mul_le_mul h2d_n hsub (by positivity) (by norm_num)
      linarith [show 3 * (((d : ℝ) + 1) ^ (4 * d - 3) / (3 : ℝ) ^ (d - 1)) =
          3 * ((d : ℝ) + 1) ^ (4 * d - 3) / (3 : ℝ) ^ (d - 1) by ring]
    have hrearr : (2 * (d : ℝ) / (n : ℝ)) ^ n * ((d : ℝ) + 1) ^ n *
        (P ^ m * (Q * ((d : ℝ) ^ d * (2 * (d : ℝ) + 1) ^ (d - 1) / ((6 : ℝ) ^ (d - 1) * ((d : ℝ) + 1))))) *
        (H : ℝ) ^ (2 * n) =
        P ^ m * Q * (H : ℝ) ^ (2 * n) * ((2 * (d : ℝ) / (n : ℝ)) ^ n * ((d : ℝ) + 1) ^ n *
        ((d : ℝ) ^ d * (2 * (d : ℝ) + 1) ^ (d - 1) / ((6 : ℝ) ^ (d - 1) * ((d : ℝ) + 1)))) := by
      ring
    rw [hrearr]
    exact mul_le_mul_of_nonneg_left hmain_fac (by positivity)
  have hs_sq : s ^ 2 = P := Real.sq_sqrt (by positivity)
  have hLHS_lower : P ^ m * Q * (H : ℝ) ^ (2 * n) * (((d : ℝ) + 1) ^ (4 * d) / D0 ^ 2) ≤
      (s ^ 2) ^ m * ((((d : ℝ) + 1) * (2 * (d : ℝ) + 1) / 6) / D0 ^ 2) * (((d : ℝ) + 1) * (H : ℝ)) ^ (4 * d) := by
    rw [hs_sq, show ((d : ℝ) + 1) * (2 * (d : ℝ) + 1) / 6 = Q by rfl, mul_pow]
    have h1 : P ^ m * Q * (H : ℝ) ^ (2 * n) * (((d : ℝ) + 1) ^ (4 * d) / D0 ^ 2) =
        P ^ m * (Q / D0 ^ 2) * (((d : ℝ) + 1) ^ (4 * d) * (H : ℝ) ^ (2 * n)) := by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hH_pow_ge (by positivity)) (by positivity)
  have hcomb : P ^ m * Q * (H : ℝ) ^ (2 * n) * (((d : ℝ) + 1) ^ (4 * d) / D0 ^ 2) ≤
      P ^ m * Q * (H : ℝ) ^ (2 * n) * (3 * ((d : ℝ) + 1) ^ (4 * d - 3) / (3 : ℝ) ^ (d - 1)) :=
    (hLHS_lower.trans hcompare).trans hRHS_bound
  have hF_pos : 0 < P ^ m * Q * (H : ℝ) ^ (2 * n) := by positivity
  have hcancel : ((d : ℝ) + 1) ^ (4 * d) / D0 ^ 2 ≤
      3 * ((d : ℝ) + 1) ^ (4 * d - 3) / (3 : ℝ) ^ (d - 1) :=
    le_of_mul_le_mul_left hcomb hF_pos
  have h4d_split : ((d : ℝ) + 1) ^ (4 * d) = ((d : ℝ) + 1) ^ (4 * d - 3) * ((d : ℝ) + 1) ^ 3 := by
    rw [← pow_add]; congr 1; omega
  rw [h4d_split] at hcancel
  have hpow_pos : 0 < ((d : ℝ) + 1) ^ (4 * d - 3) := by positivity
  have hcancel2 : ((d : ℝ) + 1) ^ 3 / D0 ^ 2 ≤ 3 / (3 : ℝ) ^ (d - 1) := by
    have hmul : ((d : ℝ) + 1) ^ (4 * d - 3) * (((d : ℝ) + 1) ^ 3 / D0 ^ 2) ≤
        ((d : ℝ) + 1) ^ (4 * d - 3) * (3 / (3 : ℝ) ^ (d - 1)) := by
      calc ((d : ℝ) + 1) ^ (4 * d - 3) * (((d : ℝ) + 1) ^ 3 / D0 ^ 2)
          = ((d : ℝ) + 1) ^ (4 * d - 3) * ((d : ℝ) + 1) ^ 3 / D0 ^ 2 := by ring
        _ ≤ 3 * ((d : ℝ) + 1) ^ (4 * d - 3) / (3 : ℝ) ^ (d - 1) := hcancel
        _ = ((d : ℝ) + 1) ^ (4 * d - 3) * (3 / (3 : ℝ) ^ (d - 1)) := by ring
    exact le_of_mul_le_mul_left hmul hpow_pos
  have hD0_eq : D0 = (5 / 24 : ℝ) * ((d : ℝ) + 1) * (d : ℝ) * ((d : ℝ) - 1) := by
    dsimp [D0]
    have hsub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      have : (1 : ℕ) ≤ d := by omega
      push_cast [this]; ring
    push_cast; rw [hsub]; ring
  have hcross : (3 : ℝ) ^ (d - 1) * ((d : ℝ) + 1) ^ 3 ≤ 3 * D0 ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at hcancel2
    linarith
  have hd1_sq : ((d : ℝ) + 1) ^ 2 ≤ ((d : ℝ) + 1) ^ 3 :=
    pow_le_pow_right₀ (by linarith) (by omega)
  have hkey := key_deg_ineq d hd
  have hD0_sq : 3 * D0 ^ 2 = ((d : ℝ) + 1) ^ 2 * (3 * ((5 / 24 : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) ^ 2) := by
    rw [hD0_eq]; ring
  have hcontr : (3 : ℝ) ^ (d - 1) * ((d : ℝ) + 1) ^ 2 < (3 : ℝ) ^ (d - 1) * ((d : ℝ) + 1) ^ 2 := by
    calc (3 : ℝ) ^ (d - 1) * ((d : ℝ) + 1) ^ 2
        ≤ (3 : ℝ) ^ (d - 1) * ((d : ℝ) + 1) ^ 3 :=
          mul_le_mul_of_nonneg_left hd1_sq (by positivity)
      _ ≤ 3 * D0 ^ 2 := hcross
      _ = ((d : ℝ) + 1) ^ 2 * (3 * ((5 / 24 : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) ^ 2) := hD0_sq
      _ < ((d : ℝ) + 1) ^ 2 * (3 : ℝ) ^ (d - 1) :=
          mul_lt_mul_of_pos_left hkey (by positivity)
      _ = (3 : ℝ) ^ (d - 1) * ((d : ℝ) + 1) ^ 2 := by ring
  exact lt_irrefl _ hcontr

/-- Core Sylvester + Gram AM-GM separation bound when `‖z‖ ≤ 1` and `‖w‖ ≤ 1 + 1/(8d)`. -/
lemma core_sep_bound {d H : ℕ} (hd : 3 ≤ d) (hH : 0 < H) (p : Polynomial ℤ)
    (hdeg : p.natDegree = d) (hht : ∀ i : ℕ, (p.coeff i).natAbs ≤ H)
    (hirr : Irreducible (p.map (Int.castRingHom ℚ)))
    {z w : ℂ} (hzw : z ≠ w)
    (hz : p.eval₂ (Int.castRingHom ℂ) z = 0)
    (hw : p.eval₂ (Int.castRingHom ℂ) w = 0)
    (hz1 : ‖z‖ ≤ 1) (hw1 : ‖w‖ ≤ 1 + 1 / (8 * (d : ℝ))) :
    Real.rpow ((d + 1 : ℝ) * (H : ℝ)) (-(2 * (d : ℝ))) < ‖z - w‖ := by
  let m : ℕ := d - 1
  let n : ℕ := m + d
  have hn_pos : 0 < n := by omega
  have hn_eq : n = 2 * d - 1 := by omega
  let M : Matrix (Fin n) (Fin n) ℂ :=
    ((Int.castRingHom ℂ).mapMatrix (p.derivative.sylvester p m d)).transpose
  have hM_det_ge : (1 : ℝ) ≤ ‖M.det‖ := by
    have hne : (p.derivative.sylvester p m d).det ≠ 0 := sylvester_det_ne_zero hd p hdeg hirr
    have hdet : M.det = ((p.derivative.sylvester p m d).det : ℂ) := by
      simp only [M, Matrix.det_transpose, ← RingHom.map_det]
      rfl
    rw [hdet, Complex.norm_intCast]
    have h1 : (1 : ℤ) ≤ |(p.derivative.sylvester p m d).det| := Int.one_le_abs hne
    exact_mod_cast h1
  let B : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun i j => if j.val = 0 then z ^ i.val else if i = j then 1 else 0
  have hB_det : B.det = 1 := by
    have hlt : Bᵀ.IsUpperTriangular := by
      intro i j hij
      have hij' : j.val < i.val := hij
      have hi0 : i.val ≠ 0 := by omega
      have hji_ne : j ≠ i := Fin.ne_of_lt hij'
      simp [B, hi0, hji_ne]
    rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular hlt]
    refine Finset.prod_eq_one fun i _ => ?_
    by_cases hi0 : i.val = 0
    · simp [B, hi0]
    · simp [B, hi0]
  let pC := p.map (Int.castRingHom ℂ)
  have hzC : pC.eval z = 0 := by simpa [pC, eval_map] using hz
  have hMB_other : ∀ i j : Fin n, j.val ≠ 0 → (M * B) i j = M i j := by
    intro i j hj0
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · simp [B, hj0]
    · intro k _ hkj
      simp [B, hj0, hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hMB_top0 : ∀ i₁ : Fin m, (M * B) (Fin.castAdd d i₁) ⟨0, hn_pos⟩ = 0 := by
    intro i₁
    rw [Matrix.mul_apply]
    have hsum : ∑ k : Fin n, M (Fin.castAdd d i₁) k * B k ⟨0, hn_pos⟩ =
        ∑ k ∈ Finset.Icc i₁.val (i₁.val + d), (p.coeff (k - i₁.val) : ℂ) * z ^ k := by
      have h1 : ∀ k : Fin n, M (Fin.castAdd d i₁) k * B k ⟨0, hn_pos⟩ =
          if k.val ∈ Set.Icc i₁.val (i₁.val + d) then
            (p.coeff (k.val - i₁.val) : ℂ) * z ^ k.val else 0 := by
        intro k
        simp only [M, B, Matrix.transpose_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
          Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, eq_intCast]
        split_ifs <;> simp
      simp_rw [h1]
      rw [Fin.sum_univ_eq_sum_range (fun k =>
        if k ∈ Set.Icc i₁.val (i₁.val + d) then (p.coeff (k - i₁.val) : ℂ) * z ^ k else 0) n]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Set.mem_Icc, Finset.mem_Icc]
      omega
    rw [hsum]
    have hshift : ∑ k ∈ Finset.Icc i₁.val (i₁.val + d), (p.coeff (k - i₁.val) : ℂ) * z ^ k =
        z ^ i₁.val * ∑ r ∈ Finset.range (d + 1), (p.coeff r : ℂ) * z ^ r := by
      have hIco : Finset.Icc i₁.val (i₁.val + d) = Finset.Ico (0 + i₁.val) (d + 1 + i₁.val) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      rw [hIco, ← Finset.sum_Ico_add (fun k => (p.coeff (k - i₁.val) : ℂ) * z ^ k) 0 (d + 1) i₁.val]
      rw [← Finset.range_eq_Ico, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Nat.add_sub_cancel_left, pow_add]
      ring
    have heval_sum : ∑ r ∈ Finset.range (d + 1), (p.coeff r : ℂ) * z ^ r = pC.eval z := by
      have hpC_deg : pC.natDegree ≤ d := natDegree_map_le.trans hdeg.le
      rw [eval_eq_sum_range' (lt_of_le_of_lt hpC_deg (Nat.lt_succ_self d))]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp [pC]
    rw [hshift, heval_sum, hzC, mul_zero]
  have hMB_bot0 : ∀ i₁ : Fin d,
      (M * B) (Fin.natAdd m i₁) ⟨0, hn_pos⟩ = z ^ i₁.val * pC.derivative.eval z := by
    intro i₁
    rw [Matrix.mul_apply]
    have hsum : ∑ k : Fin n, M (Fin.natAdd m i₁) k * B k ⟨0, hn_pos⟩ =
        ∑ k ∈ Finset.Icc i₁.val (i₁.val + m), (p.derivative.coeff (k - i₁.val) : ℂ) * z ^ k := by
      have h1 : ∀ k : Fin n, M (Fin.natAdd m i₁) k * B k ⟨0, hn_pos⟩ =
          if k.val ∈ Set.Icc i₁.val (i₁.val + m) then
            (p.derivative.coeff (k.val - i₁.val) : ℂ) * z ^ k.val else 0 := by
        intro k
        simp only [M, B, Matrix.transpose_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
          Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, eq_intCast]
        split_ifs <;> simp
      simp_rw [h1]
      rw [Fin.sum_univ_eq_sum_range (fun k =>
        if k ∈ Set.Icc i₁.val (i₁.val + m) then (p.derivative.coeff (k - i₁.val) : ℂ) * z ^ k else 0) n]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Set.mem_Icc, Finset.mem_Icc]
      omega
    rw [hsum]
    have hshift : ∑ k ∈ Finset.Icc i₁.val (i₁.val + m), (p.derivative.coeff (k - i₁.val) : ℂ) * z ^ k =
        z ^ i₁.val * ∑ r ∈ Finset.range d, (p.derivative.coeff r : ℂ) * z ^ r := by
      have hIco : Finset.Icc i₁.val (i₁.val + m) = Finset.Ico (0 + i₁.val) (d + i₁.val) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      rw [hIco, ← Finset.sum_Ico_add (fun k => (p.derivative.coeff (k - i₁.val) : ℂ) * z ^ k) 0 d i₁.val]
      rw [← Finset.range_eq_Ico, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Nat.add_sub_cancel_left, pow_add]
      ring
    have heval_sum : ∑ r ∈ Finset.range d, (p.derivative.coeff r : ℂ) * z ^ r = pC.derivative.eval z := by
      have hpC_ddeg : pC.derivative.natDegree ≤ d - 1 :=
        (Polynomial.natDegree_derivative_le pC).trans
          (Nat.sub_le_sub_right (natDegree_map_le.trans hdeg.le) 1)
      rw [eval_eq_sum_range' (by omega : pC.derivative.natDegree < d)]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp [pC, derivative_map]
    rw [hshift, heval_sum]
  -- Now construct scaled matrix A = L * (M * B) * R
  let s : ℝ := Real.sqrt ((d : ℝ) * (2 * (d : ℝ) + 1) / 6)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  let D0 : ℝ := (5 / 4 : ℝ) * (((d + 1) * d * (d - 1) : ℕ) : ℝ) / 6
  have hD0_pos : 0 < D0 := by
    have hnat : 0 < (d + 1) * d * (d - 1) :=
      Nat.mul_pos (Nat.mul_pos (Nat.succ_pos d) (by omega)) (by omega)
    have hR : (0 : ℝ) < (((d + 1) * d * (d - 1) : ℕ) : ℝ) := Nat.cast_pos.mpr hnat
    positivity
  have hzw_pos : 0 < ‖z - w‖ := norm_sub_pos_iff.mpr hzw
  let K : ℝ := Real.sqrt (((d : ℝ) + 1) * (2 * (d : ℝ) + 1) / 6) / (D0 * ‖z - w‖)
  have hK_pos : 0 < K := by positivity
  let L : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.diagonal (Fin.addCases (fun _ => (s : ℂ)) (fun _ => (1 : ℂ)))
  let R : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.diagonal (fun j => if j.val = 0 then (K : ℂ) else 1)
  let A : Matrix (Fin n) (Fin n) ℂ := L * (M * B) * R
  have hL_det : ‖L.det‖ = s ^ m := by
    rw [Matrix.det_diagonal, Fin.prod_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, one_pow, mul_one, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
  have hR_det : ‖R.det‖ = K := by
    rw [Matrix.det_diagonal]
    have hprod : (∏ j : Fin n, if j.val = 0 then (K : ℂ) else 1) = (K : ℂ) := by
      rw [Finset.prod_eq_single ⟨0, hn_pos⟩]
      · simp
      · intro j _ hj
        have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
        simp [hj0]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hprod, Complex.norm_real, Real.norm_of_nonneg hK_pos.le]
  have hA_det_ge : s ^ (2 * m) * K ^ 2 ≤ ‖A.det‖ ^ 2 := by
    have hdet : A.det = L.det * (M.det * B.det) * R.det := by
      simp [A, Matrix.det_mul]
    rw [hdet, hB_det, mul_one, norm_mul, norm_mul, hL_det, hR_det]
    have hmul : (s ^ m * (‖M.det‖ * K)) ^ 2 ≥ (s ^ m * (1 * K)) ^ 2 := by
      have h1 : s ^ m * (1 * K) ≤ s ^ m * (‖M.det‖ * K) := by
        gcongr
      have hnn : 0 ≤ s ^ m * (1 * K) := by positivity
      nlinarith
    have hsq : (s ^ m * (1 * K)) ^ 2 = s ^ (2 * m) * K ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm m 2]
      ring
    linarith
  -- Frobenius norm bound for A
  have hA_top : ∀ i₁ : Fin m, ∑ j : Fin n, ‖A (Fin.castAdd d i₁) j‖ ^ 2 ≤
      ((d : ℝ) * ((d : ℝ) + 1) * (2 * (d : ℝ) + 1) / 6) * (H : ℝ) ^ 2 := by
    intro i₁
    have hA_zero : A (Fin.castAdd d i₁) ⟨0, hn_pos⟩ = 0 := by
      simp only [A, L, R, Matrix.diagonal_mul, Matrix.mul_diagonal, Fin.addCases_left,
        hMB_top0 i₁, mul_zero, zero_mul]
    have hA_other : ∀ j : Fin n, j.val ≠ 0 →
        ‖A (Fin.castAdd d i₁) j‖ ^ 2 = s ^ 2 * ‖M (Fin.castAdd d i₁) j‖ ^ 2 := by
      intro j hj0
      simp only [A, L, R, Matrix.diagonal_mul, Matrix.mul_diagonal, Fin.addCases_left,
        hj0, ↓reduceIte, mul_one, hMB_other _ _ hj0, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg hs_pos.le]
    have hsum_le : ∑ j : Fin n, ‖A (Fin.castAdd d i₁) j‖ ^ 2 ≤
        s ^ 2 * ∑ j : Fin n, ‖M (Fin.castAdd d i₁) j‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj0 : j.val = 0
      · have hj' : j = ⟨0, hn_pos⟩ := Fin.ext hj0
        rw [hj', hA_zero, norm_zero, zero_pow (by norm_num)]
        positivity
      · rw [hA_other j hj0]
    have hM_row : ∑ j : Fin n, ‖M (Fin.castAdd d i₁) j‖ ^ 2 ≤ ((d : ℝ) + 1) * (H : ℝ) ^ 2 := by
      have hterm : ∀ j : Fin n, ‖M (Fin.castAdd d i₁) j‖ ^ 2 ≤
          if j.val ∈ Finset.Icc i₁.val (i₁.val + d) then (H : ℝ) ^ 2 else 0 := by
        intro j
        simp only [M, Matrix.transpose_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
          Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, eq_intCast, Finset.mem_Icc,
          Set.mem_Icc]
        split_ifs
        · rw [Complex.norm_intCast]
          have hnat : ((p.coeff (j.val - i₁.val)).natAbs : ℝ) ≤ (H : ℝ) :=
            Nat.cast_le.mpr (hht _)
          have habs : ‖(p.coeff (j.val - i₁.val) : ℝ)‖ ≤ (H : ℝ) := by
            simpa [Int.cast_abs] using hnat
          have hsq : |(p.coeff (j.val - i₁.val) : ℝ)| ^ 2 ≤ (H : ℝ) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) habs 2
          simpa [sq_abs] using hsq
        · simp
      calc ∑ j : Fin n, ‖M (Fin.castAdd d i₁) j‖ ^ 2
          ≤ ∑ j : Fin n, if j.val ∈ Finset.Icc i₁.val (i₁.val + d) then (H : ℝ) ^ 2 else 0 :=
            Finset.sum_le_sum fun j _ => hterm j
        _ ≤ ∑ j ∈ Finset.Icc i₁.val (i₁.val + d), (H : ℝ) ^ 2 := by
            rw [Fin.sum_univ_eq_sum_range (fun j =>
              if j ∈ Finset.Icc i₁.val (i₁.val + d) then (H : ℝ) ^ 2 else 0) n]
            rw [← Finset.sum_filter]
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (fun x hx => (Finset.mem_filter.mp hx).2)
              (fun _ _ _ => by positivity)
        _ = ((d : ℝ) + 1) * (H : ℝ) ^ 2 := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
            have hcard : i₁.val + d + 1 - i₁.val = d + 1 := by omega
            rw [hcard]
            push_cast; ring
    have hs_sq : s ^ 2 = (d : ℝ) * (2 * (d : ℝ) + 1) / 6 :=
      Real.sq_sqrt (by positivity)
    calc ∑ j : Fin n, ‖A (Fin.castAdd d i₁) j‖ ^ 2
        ≤ s ^ 2 * ∑ j : Fin n, ‖M (Fin.castAdd d i₁) j‖ ^ 2 := hsum_le
      _ ≤ s ^ 2 * (((d : ℝ) + 1) * (H : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hM_row (by positivity)
      _ = ((d : ℝ) * ((d : ℝ) + 1) * (2 * (d : ℝ) + 1) / 6) * (H : ℝ) ^ 2 := by
          rw [hs_sq]; ring
  have hA_bot : ∀ i₁ : Fin d, ∑ j : Fin n, ‖A (Fin.natAdd m i₁) j‖ ^ 2 ≤
      (((d : ℝ) + 1) * ((d : ℝ) + 1) * (2 * (d : ℝ) + 1) / 6) * (H : ℝ) ^ 2 := by
    intro i₁
    have hsplit : ∑ j : Fin n, ‖A (Fin.natAdd m i₁) j‖ ^ 2 =
        ‖A (Fin.natAdd m i₁) ⟨0, hn_pos⟩‖ ^ 2 +
          ∑ j ∈ Finset.univ.erase ⟨0, hn_pos⟩, ‖A (Fin.natAdd m i₁) j‖ ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, hn_pos⟩)]
    have hcol0 : ‖A (Fin.natAdd m i₁) ⟨0, hn_pos⟩‖ ^ 2 ≤
        (((d : ℝ) + 1) * (2 * (d : ℝ) + 1) / 6) * (H : ℝ) ^ 2 := by
      have hval : ‖A (Fin.natAdd m i₁) ⟨0, hn_pos⟩‖ =
          K * ‖z ^ i₁.val * pC.derivative.eval z‖ := by
        simp only [A, L, R, Matrix.diagonal_mul, Matrix.mul_diagonal, Fin.addCases_right,
          ↓reduceIte, one_mul, hMB_bot0 i₁, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hK_pos.le]
        ring
      have hnorm : ‖A (Fin.natAdd m i₁) ⟨0, hn_pos⟩‖ ≤
          Real.sqrt (((d : ℝ) + 1) * (2 * (d : ℝ) + 1) / 6) * (H : ℝ) := by
        rw [hval]
        have hzpow : ‖z ^ i₁.val‖ ≤ 1 := by
          rw [norm_pow]; exact pow_le_one₀ (norm_nonneg z) hz1
        have hderiv : ‖pC.derivative.eval z‖ ≤ ‖z - w‖ * D0 * (H : ℝ) := by
          have hderiv_le := norm_deriv_eval_le hd p hdeg hht hzw hz hw hz1 hw1
          have hD0_eq : ‖z - w‖ * (5 / 4 : ℝ) * (H : ℝ) * (((d + 1) * d * (d - 1) : ℕ) : ℝ) / 6 =
              ‖z - w‖ * D0 * (H : ℝ) := by dsimp [D0]; ring
          simpa [pC] using hderiv_le.trans_eq hD0_eq
        have hprod : ‖z ^ i₁.val * pC.derivative.eval z‖ ≤ ‖z - w‖ * D0 * (H : ℝ) := by
          rw [norm_mul]
          calc ‖z ^ i₁.val‖ * ‖pC.derivative.eval z‖
              ≤ 1 * (‖z - w‖ * D0 * (H : ℝ)) :=
                mul_le_mul hzpow hderiv (norm_nonneg _) (by norm_num)
            _ = ‖z - w‖ * D0 * (H : ℝ) := one_mul _
        have hKprod : K * (‖z - w‖ * D0 * (H : ℝ)) =
            Real.sqrt (((d : ℝ) + 1) * (2 * (d : ℝ) + 1) / 6) * (H : ℝ) := by
          dsimp [K]
          field_simp [hD0_pos.ne', hzw_pos.ne']
        exact (mul_le_mul_of_nonneg_left hprod hK_pos.le).trans_eq hKprod
      have hsq : ‖A (Fin.natAdd m i₁) ⟨0, hn_pos⟩‖ ^ 2 ≤
          (Real.sqrt (((d : ℝ) + 1) * (2 * (d : ℝ) + 1) / 6) * (H : ℝ)) ^ 2 := by
        nlinarith [norm_nonneg (A (Fin.natAdd m i₁) ⟨0, hn_pos⟩)]
      rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
      exact hsq
    have hrest : ∑ j ∈ Finset.univ.erase ⟨0, hn_pos⟩, ‖A (Fin.natAdd m i₁) j‖ ^ 2 ≤
        ((d : ℝ) * ((d : ℝ) + 1) * (2 * (d : ℝ) + 1) / 6) * (H : ℝ) ^ 2 := by
      have hsub : ∑ j ∈ Finset.univ.erase ⟨0, hn_pos⟩, ‖A (Fin.natAdd m i₁) j‖ ^ 2 ≤
          ∑ j : Fin n, ‖M (Fin.natAdd m i₁) j‖ ^ 2 := by
        have hterm_eq : ∀ j ∈ Finset.univ.erase ⟨0, hn_pos⟩,
            ‖A (Fin.natAdd m i₁) j‖ ^ 2 = ‖M (Fin.natAdd m i₁) j‖ ^ 2 := by
          intro j hj
          have hj0 : j.val ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
          simp only [A, L, R, Matrix.diagonal_mul, Matrix.mul_diagonal, Fin.addCases_right,
            hj0, ↓reduceIte, one_mul, mul_one, hMB_other _ _ hj0]
        rw [Finset.sum_congr rfl hterm_eq]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun _ _ _ => sq_nonneg _)
      have hM_row : ∑ j : Fin n, ‖M (Fin.natAdd m i₁) j‖ ^ 2 ≤
          ((d : ℝ) * ((d : ℝ) + 1) * (2 * (d : ℝ) + 1) / 6) * (H : ℝ) ^ 2 := by
        have hterm : ∀ j : Fin n, ‖M (Fin.natAdd m i₁) j‖ ^ 2 ≤
            if j.val ∈ Finset.Icc i₁.val (i₁.val + m) then
              ((j.val - i₁.val + 1 : ℕ) : ℝ) ^ 2 * (H : ℝ) ^ 2 else 0 := by
          intro j
          simp only [M, Matrix.transpose_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
            Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, eq_intCast,
            coeff_derivative, Set.mem_Icc, Finset.mem_Icc]
          split_ifs with hmem
          · have hnorm_c' : ‖((p.coeff (j.val - i₁.val + 1) : ℤ) : ℂ) *
                (((j.val - i₁.val : ℕ) : ℂ) + 1)‖ ≤
                ((j.val - i₁.val + 1 : ℕ) : ℝ) * (H : ℝ) := by
              rw [norm_mul, Complex.norm_intCast]
              have hnat : ((p.coeff (j.val - i₁.val + 1)).natAbs : ℝ) ≤ (H : ℝ) :=
                Nat.cast_le.mpr (hht _)
              have habs : |(p.coeff (j.val - i₁.val + 1) : ℝ)| ≤ (H : ℝ) := by
                simpa [Int.cast_abs] using hnat
              have hplus : ‖((j.val - i₁.val : ℕ) : ℂ) + 1‖ = ((j.val - i₁.val + 1 : ℕ) : ℝ) := by
                have heq : ((j.val - i₁.val : ℕ) : ℂ) + 1 = (((j.val - i₁.val + 1 : ℕ) : ℝ) : ℂ) := by
                  push_cast; ring
                rw [heq, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)]
              rw [hplus, mul_comm]
              exact mul_le_mul_of_nonneg_left habs (Nat.cast_nonneg _)
            have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm_c' 2
            simpa [mul_pow] using hsq
          · simp
        have hsum_Icc : ∑ j ∈ Finset.Icc i₁.val (i₁.val + m),
            ((j - i₁.val + 1 : ℕ) : ℝ) ^ 2 = ((d : ℝ) * ((d : ℝ) + 1) * (2 * (d : ℝ) + 1) / 6) := by
          have hIco2 : Finset.Icc i₁.val (i₁.val + m) =
              Finset.Ico (0 + i₁.val) (d + i₁.val) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
          rw [hIco2, ← Finset.sum_Ico_add (fun j => ((j - i₁.val + 1 : ℕ) : ℝ) ^ 2) 0 d i₁.val]
          have hshift : ∑ r ∈ Finset.Ico 0 d, ((i₁.val + r - i₁.val + 1 : ℕ) : ℝ) ^ 2 =
              ∑ k ∈ Finset.Icc 1 d, (k : ℝ) ^ 2 := by
            have h1 : ∀ r : ℕ, ((i₁.val + r - i₁.val + 1 : ℕ) : ℝ) ^ 2 = ((r + 1 : ℕ) : ℝ) ^ 2 := by
              intro r; congr 2; omega
            simp_rw [h1]
            exact Finset.sum_Ico_add' (fun (k : ℕ) => (k : ℝ) ^ 2) 0 d 1
          rw [hshift]
          have hsq : (6 * ∑ k ∈ Finset.Icc 1 d, k ^ 2 : ℝ) =
              ((d * (d + 1) * (2 * d + 1) : ℕ) : ℝ) := by
            exact_mod_cast sum_sq_Icc d
          push_cast at hsq ⊢
          linarith
        calc ∑ j : Fin n, ‖M (Fin.natAdd m i₁) j‖ ^ 2
            ≤ ∑ j : Fin n, if j.val ∈ Finset.Icc i₁.val (i₁.val + m) then
                ((j.val - i₁.val + 1 : ℕ) : ℝ) ^ 2 * (H : ℝ) ^ 2 else 0 :=
              Finset.sum_le_sum fun j _ => hterm j
          _ ≤ ∑ j ∈ Finset.Icc i₁.val (i₁.val + m),
                ((j - i₁.val + 1 : ℕ) : ℝ) ^ 2 * (H : ℝ) ^ 2 := by
              rw [Fin.sum_univ_eq_sum_range (fun j =>
                if j ∈ Finset.Icc i₁.val (i₁.val + m) then
                  ((j - i₁.val + 1 : ℕ) : ℝ) ^ 2 * (H : ℝ) ^ 2 else 0) n]
              rw [← Finset.sum_filter]
              exact Finset.sum_le_sum_of_subset_of_nonneg
                (fun x hx => (Finset.mem_filter.mp hx).2)
                (fun _ _ _ => by positivity)
          _ = (∑ j ∈ Finset.Icc i₁.val (i₁.val + m), ((j - i₁.val + 1 : ℕ) : ℝ) ^ 2) *
                (H : ℝ) ^ 2 := by rw [← Finset.sum_mul]
          _ = ((d : ℝ) * ((d : ℝ) + 1) * (2 * (d : ℝ) + 1) / 6) * (H : ℝ) ^ 2 := by
              rw [hsum_Icc]
      exact hsub.trans hM_row
    linarith
  have hFrob : ∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2 ≤
      2 * (d : ℝ) * ((d : ℝ) * ((d : ℝ) + 1) * (2 * (d : ℝ) + 1) / 6) * (H : ℝ) ^ 2 := by
    rw [Fin.sum_univ_add]
    have hsum_top : ∑ i₁ : Fin m, ∑ j : Fin n, ‖A (Fin.castAdd d i₁) j‖ ^ 2 ≤
        (m : ℝ) * (((d : ℝ) * ((d : ℝ) + 1) * (2 * (d : ℝ) + 1) / 6) * (H : ℝ) ^ 2) := by
      calc ∑ i₁ : Fin m, ∑ j : Fin n, ‖A (Fin.castAdd d i₁) j‖ ^ 2
          ≤ ∑ _i₁ : Fin m, (((d : ℝ) * ((d : ℝ) + 1) * (2 * (d : ℝ) + 1) / 6) * (H : ℝ) ^ 2) :=
            Finset.sum_le_sum fun i₁ _ => hA_top i₁
        _ = (m : ℝ) * (((d : ℝ) * ((d : ℝ) + 1) * (2 * (d : ℝ) + 1) / 6) * (H : ℝ) ^ 2) := by
            simp
    have hsum_bot : ∑ i₁ : Fin d, ∑ j : Fin n, ‖A (Fin.natAdd m i₁) j‖ ^ 2 ≤
        (d : ℝ) * ((((d : ℝ) + 1) * ((d : ℝ) + 1) * (2 * (d : ℝ) + 1) / 6) * (H : ℝ) ^ 2) := by
      calc ∑ i₁ : Fin d, ∑ j : Fin n, ‖A (Fin.natAdd m i₁) j‖ ^ 2
          ≤ ∑ _i₁ : Fin d, ((((d : ℝ) + 1) * ((d : ℝ) + 1) * (2 * (d : ℝ) + 1) / 6) * (H : ℝ) ^ 2) :=
            Finset.sum_le_sum fun i₁ _ => hA_bot i₁
        _ = (d : ℝ) * ((((d : ℝ) + 1) * ((d : ℝ) + 1) * (2 * (d : ℝ) + 1) / 6) * (H : ℝ) ^ 2) := by
            simp
    have hmR : (m : ℝ) = (d : ℝ) - 1 := by
      have : (m + 1 : ℕ) = d := by omega
      have hcast : ((m + 1 : ℕ) : ℝ) = (d : ℝ) := congr_arg Nat.cast this
      push_cast at hcast; linarith
    have halg : (m : ℝ) * (((d : ℝ) * ((d : ℝ) + 1) * (2 * (d : ℝ) + 1) / 6) * (H : ℝ) ^ 2) +
        (d : ℝ) * ((((d : ℝ) + 1) * ((d : ℝ) + 1) * (2 * (d : ℝ) + 1) / 6) * (H : ℝ) ^ 2) =
        2 * (d : ℝ) * ((d : ℝ) * ((d : ℝ) + 1) * (2 * (d : ℝ) + 1) / 6) * (H : ℝ) ^ 2 := by
      rw [hmR]; ring
    linarith
  have hgram := norm_det_sq_le hn_pos A
  have hbound : s ^ (2 * m) * K ^ 2 ≤
      ((2 * (d : ℝ) * ((d : ℝ) * ((d : ℝ) + 1) * (2 * (d : ℝ) + 1) / 6) * (H : ℝ) ^ 2) / (n : ℝ)) ^ n := by
    have hpow_le : ((∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2) / (n : ℝ)) ^ n ≤
        ((2 * (d : ℝ) * ((d : ℝ) * ((d : ℝ) + 1) * (2 * (d : ℝ) + 1) / 6) * (H : ℝ) ^ 2) / (n : ℝ)) ^ n := by
      refine pow_le_pow_left₀ (by positivity) ?_ n
      exact div_le_div_of_nonneg_right hFrob (by positivity)
    exact (hA_det_ge.trans hgram).trans hpow_le
  exact core_sep_final_ineq hd hH ‖z - w‖ hzw_pos hbound

lemma coeff_zero_ne_zero_of_irreducible {d : ℕ} (hd : 3 ≤ d) (p : Polynomial ℤ)
    (hdeg : p.natDegree = d) (hirr : Irreducible (p.map (Int.castRingHom ℚ))) :
    p.coeff 0 ≠ 0 := by
  intro hc0
  have hpQ_c0 : (p.map (Int.castRingHom ℚ)).coeff 0 = 0 := by simp [hc0]
  obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr hpQ_c0
  rcases hirr.isUnit_or_isUnit hq with hX | hq_unit
  · exact Polynomial.not_isUnit_X hX
  · have hq0 : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hq_unit
    have hq_ne : q ≠ 0 := hq_unit.ne_zero
    have hpQ_deg : (p.map (Int.castRingHom ℚ)).natDegree = d := by
      simpa using (natDegree_map_eq_of_injective Int.cast_injective p).trans hdeg
    have hmul_deg : (Polynomial.X * q).natDegree = 1 := by
      rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hq_ne, Polynomial.natDegree_X, hq0]
    rw [← hq, hpQ_deg] at hmul_deg
    omega

lemma eval_ne_zero_at_zero {d : ℕ} (hd : 3 ≤ d) (p : Polynomial ℤ)
    (hdeg : p.natDegree = d) (hirr : Irreducible (p.map (Int.castRingHom ℚ)))
    {z : ℂ} (hz : p.eval₂ (Int.castRingHom ℂ) z = 0) : z ≠ 0 := by
  intro hz0; subst hz0
  have hc0 := coeff_zero_ne_zero_of_irreducible hd p hdeg hirr
  rw [Polynomial.eval₂_at_zero] at hz
  exact hc0 (Int.cast_eq_zero.mp hz)

lemma irreducible_reflect {d : ℕ} (hd : 3 ≤ d) (p : Polynomial ℤ)
    (hdeg : p.natDegree = d) (hirr : Irreducible (p.map (Int.castRingHom ℚ))) :
    Irreducible ((p.reflect d).map (Int.castRingHom ℚ)) := by
  let pQ := p.map (Int.castRingHom ℚ)
  let qQ := (p.reflect d).map (Int.castRingHom ℚ)
  have hqQ_eq : qQ = pQ.reflect d := by dsimp [qQ, pQ]; rw [Polynomial.reflect_map]
  have hpQ_deg : pQ.natDegree = d := by
    simpa [pQ] using (natDegree_map_eq_of_injective Int.cast_injective p).trans hdeg
  have hc0 : pQ.coeff 0 ≠ 0 := by
    simpa [pQ] using coeff_zero_ne_zero_of_irreducible hd p hdeg hirr
  have hqQ_c0 : qQ.coeff 0 ≠ 0 := by
    rw [hqQ_eq, Polynomial.coeff_reflect, Polynomial.revAt_zero]
    have hlc : pQ.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hirr.ne_zero
    simpa [Polynomial.leadingCoeff, hpQ_deg] using hlc
  have hqQ_cd : qQ.coeff d ≠ 0 := by
    rw [hqQ_eq, Polynomial.coeff_reflect, Polynomial.revAt_le le_rfl, Nat.sub_self]
    exact hc0
  have hqQ_deg : qQ.natDegree = d := by
    apply le_antisymm
    · rw [hqQ_eq]
      exact Polynomial.natDegree_reflect_le.trans (max_le le_rfl hpQ_deg.le)
    · exact Polynomial.le_natDegree_of_ne_zero hqQ_cd
  have hqQ_not_unit : ¬ IsUnit qQ := by
    intro hu
    have hd0 : qQ.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  refine ⟨hqQ_not_unit, ?_⟩
  intro a b hab
  have hqQ_ne : qQ ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hqQ_deg; omega
  have hab_ne : a * b ≠ 0 := by
    intro h0; apply hqQ_ne; exact hab.trans h0
  have ha_ne : a ≠ 0 := left_ne_zero_of_mul hab_ne
  have hb_ne : b ≠ 0 := right_ne_zero_of_mul hab_ne
  have hdeg_ab : a.natDegree + b.natDegree = d := by
    rw [← Polynomial.natDegree_mul ha_ne hb_ne, ← hab, hqQ_deg]
  have href : a.reflect a.natDegree * b.reflect b.natDegree = pQ := by
    rw [← Polynomial.reflect_mul a b le_rfl le_rfl, hdeg_ab, ← hab]
    change qQ.reflect d = pQ
    rw [hqQ_eq, Polynomial.reflect_reflect]
  have ha_c0 : a.coeff 0 ≠ 0 := by
    intro h0; apply hqQ_c0
    rw [show qQ = a * b from hab, Polynomial.mul_coeff_zero, h0, zero_mul]
  have hb_c0 : b.coeff 0 ≠ 0 := by
    intro h0; apply hqQ_c0
    rw [show qQ = a * b from hab, Polynomial.mul_coeff_zero, h0, mul_zero]
  have ha_ref_deg : (a.reflect a.natDegree).natDegree = a.natDegree := by
    apply le_antisymm (Polynomial.natDegree_reflect_le.trans (max_le le_rfl le_rfl))
    apply Polynomial.le_natDegree_of_ne_zero
    rw [Polynomial.coeff_reflect, Polynomial.revAt_le le_rfl, Nat.sub_self]; exact ha_c0
  have hb_ref_deg : (b.reflect b.natDegree).natDegree = b.natDegree := by
    apply le_antisymm (Polynomial.natDegree_reflect_le.trans (max_le le_rfl le_rfl))
    apply Polynomial.le_natDegree_of_ne_zero
    rw [Polynomial.coeff_reflect, Polynomial.revAt_le le_rfl, Nat.sub_self]; exact hb_c0
  rcases hirr.isUnit_or_isUnit href.symm with hua | hub
  · left
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hua
    rw [ha_ref_deg] at h0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
    exact isUnit_C.mpr (Ne.isUnit ha_c0)
  · right
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hub
    rw [hb_ref_deg] at h0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
    exact isUnit_C.mpr (Ne.isUnit hb_c0)

end OMA.P_mo_468250_R1_H1

theorem OMA.solution : OMA.R_mo_468250_R1.H1 := by
  intro d H p hd hH hdeg hht hirr z w hzw hz hw
  wlog hnorm : ‖z‖ ≤ ‖w‖ generalizing z w
  · have hnorm' : ‖w‖ ≤ ‖z‖ := le_of_not_ge hnorm
    simpa [norm_sub_rev] using this w z hzw.symm hw hz hnorm'
  rcases le_or_gt ‖z‖ 1 with hz1 | hz_gt1
  · rcases le_or_gt ‖w‖ (1 + 1 / (8 * (d : ℝ))) with hw1 | hw_gt
    · exact OMA.P_mo_468250_R1_H1.core_sep_bound hd hH p hdeg hht hirr hzw hz hw hz1 hw1
    · have htri : 1 / (8 * (d : ℝ)) < ‖z - w‖ := by
        have h1 : ‖w‖ - ‖z‖ ≤ ‖w - z‖ := norm_sub_norm_le w z
        rw [norm_sub_rev] at h1
        linarith
      have hpow_lt : Real.rpow ((d + 1 : ℝ) * (H : ℝ)) (-(2 * (d : ℝ))) < 1 / (8 * (d : ℝ)) := by
        have hbase_pos : (0 : ℝ) < (d + 1 : ℝ) * (H : ℝ) := by positivity
        have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
        have hbase_ge : (d : ℝ) + 1 ≤ (d + 1 : ℝ) * (H : ℝ) := le_mul_of_one_le_right (by positivity) hH1
        have hpow_le : ((d : ℝ) + 1) ^ (2 * d) ≤ ((d + 1 : ℝ) * (H : ℝ)) ^ (2 * d) :=
          pow_le_pow_left₀ (by positivity) hbase_ge (2 * d)
        have h8d_all : ∀ k : ℕ, 3 ≤ k → 8 * (k : ℝ) < ((k : ℝ) + 1) ^ (2 * k) := by
          intro k hk
          induction k, hk using Nat.le_induction with
          | base => norm_num
          | succ k hk ih =>
            have hk_le : ((k : ℝ) + 1) ^ (2 * k) ≤ (((k + 1 : ℕ) : ℝ) + 1) ^ (2 * k) :=
              pow_le_pow_left₀ (by positivity) (by push_cast; linarith) (2 * k)
            have hmul : (((k + 1 : ℕ) : ℝ) + 1) ^ (2 * (k + 1)) =
                (((k + 1 : ℕ) : ℝ) + 1) ^ (2 * k) * (((k + 1 : ℕ) : ℝ) + 1) ^ 2 := by
              rw [mul_add, mul_one, pow_add]
            have hsq : (16 : ℝ) ≤ (((k + 1 : ℕ) : ℝ) + 1) ^ 2 := by
              have : (4 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : 4 ≤ k + 1 + 1)
              nlinarith
            have hbig : 8 * ((k + 1 : ℕ) : ℝ) < 8 * (k : ℝ) * 16 := by
              have : (3 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
              push_cast; nlinarith
            nlinarith
        have h8d_lt : 8 * (d : ℝ) < ((d : ℝ) + 1) ^ (2 * d) := h8d_all d hd
        have hinv : 1 / ((d + 1 : ℝ) * (H : ℝ)) ^ (2 * d) < 1 / (8 * (d : ℝ)) := by
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          linarith
        have hrpow : Real.rpow ((d + 1 : ℝ) * (H : ℝ)) (-(2 * (d : ℝ))) =
            1 / ((d + 1 : ℝ) * (H : ℝ)) ^ (2 * d) := by
          change ((d + 1 : ℝ) * (H : ℝ)) ^ (-(2 * (d : ℝ))) = _
          rw [Real.rpow_neg hbase_pos.le, one_div]
          congr 1
          have : (2 * (d : ℝ)) = ((2 * d : ℕ) : ℝ) := by push_cast; ring
          rw [this, Real.rpow_natCast]
        linarith
      exact hpow_lt.trans htri
  · have hz_ne0 : z ≠ 0 := OMA.P_mo_468250_R1_H1.eval_ne_zero_at_zero hd p hdeg hirr hz
    have hw_ne0 : w ≠ 0 := OMA.P_mo_468250_R1_H1.eval_ne_zero_at_zero hd p hdeg hirr hw
    let q : Polynomial ℤ := p.reflect d
    have hc0 : p.coeff 0 ≠ 0 := OMA.P_mo_468250_R1_H1.coeff_zero_ne_zero_of_irreducible hd p hdeg hirr
    have hq_deg : q.natDegree = d := by
      apply le_antisymm (Polynomial.natDegree_reflect_le.trans (max_le le_rfl hdeg.le))
      apply Polynomial.le_natDegree_of_ne_zero
      rw [Polynomial.coeff_reflect, Polynomial.revAt_le le_rfl, Nat.sub_self]
      exact hc0
    have hq_ht : ∀ i : ℕ, (q.coeff i).natAbs ≤ H := fun i => by
      dsimp [q]; rw [Polynomial.coeff_reflect]; exact hht _
    have hq_irr : Irreducible (q.map (Int.castRingHom ℚ)) :=
      OMA.P_mo_468250_R1_H1.irreducible_reflect hd p hdeg hirr
    have hq_eval_z : q.eval₂ (Int.castRingHom ℂ) z⁻¹ = 0 := by
      have hpC_deg : (p.map (Int.castRingHom ℂ)).natDegree ≤ d :=
        Polynomial.natDegree_map_le.trans hdeg.le
      have h1 : q.eval₂ (Int.castRingHom ℂ) z⁻¹ =
          ((p.map (Int.castRingHom ℂ)).reflect d).eval z⁻¹ := by
        rw [Polynomial.reflect_map, Polynomial.eval_map]
      rw [h1]
      have hzC : (p.map (Int.castRingHom ℂ)).eval z = 0 := by simpa [Polynomial.eval_map] using hz
      have hqC_deg : ((p.map (Int.castRingHom ℂ)).reflect d).natDegree ≤ d :=
        Polynomial.natDegree_reflect_le.trans (max_le le_rfl hpC_deg)
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hqC_deg)]
      have hsum : ∑ i ∈ Finset.range (d + 1), ((p.map (Int.castRingHom ℂ)).reflect d).coeff i * (z⁻¹) ^ i =
          (z⁻¹) ^ d * ∑ k ∈ Finset.range (d + 1), (p.map (Int.castRingHom ℂ)).coeff k * z ^ k := by
        conv_rhs =>
          rw [Finset.mul_sum, ← Finset.sum_range_reflect (fun k => (z⁻¹) ^ d * ((p.map (Int.castRingHom ℂ)).coeff k * z ^ k)) (d + 1)]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [Polynomial.coeff_reflect, Polynomial.revAt_le (by omega), show d + 1 - 1 - i = d - i by omega]
        have hpow : (z⁻¹) ^ d * z ^ (d - i) = (z⁻¹) ^ i := by
          have : d = i + (d - i) := by omega
          conv_lhs => rw [this, pow_add, mul_assoc]
          rw [Nat.add_sub_cancel_left, ← mul_pow, inv_mul_cancel₀ hz_ne0, one_pow, mul_one]
        calc ((p.map (Int.castRingHom ℂ)).coeff (d - i) * (z⁻¹) ^ i)
            = (p.map (Int.castRingHom ℂ)).coeff (d - i) * ((z⁻¹) ^ d * z ^ (d - i)) := by rw [hpow]
          _ = (z⁻¹) ^ d * ((p.map (Int.castRingHom ℂ)).coeff (d - i) * z ^ (d - i)) := by ring
      rw [hsum, ← Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hpC_deg), hzC, mul_zero]
    have hq_eval_w : q.eval₂ (Int.castRingHom ℂ) w⁻¹ = 0 := by
      have hpC_deg : (p.map (Int.castRingHom ℂ)).natDegree ≤ d :=
        Polynomial.natDegree_map_le.trans hdeg.le
      have h1 : q.eval₂ (Int.castRingHom ℂ) w⁻¹ =
          ((p.map (Int.castRingHom ℂ)).reflect d).eval w⁻¹ := by
        rw [Polynomial.reflect_map, Polynomial.eval_map]
      rw [h1]
      have hwC : (p.map (Int.castRingHom ℂ)).eval w = 0 := by simpa [Polynomial.eval_map] using hw
      have hqC_deg : ((p.map (Int.castRingHom ℂ)).reflect d).natDegree ≤ d :=
        Polynomial.natDegree_reflect_le.trans (max_le le_rfl hpC_deg)
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hqC_deg)]
      have hsum : ∑ i ∈ Finset.range (d + 1), ((p.map (Int.castRingHom ℂ)).reflect d).coeff i * (w⁻¹) ^ i =
          (w⁻¹) ^ d * ∑ k ∈ Finset.range (d + 1), (p.map (Int.castRingHom ℂ)).coeff k * w ^ k := by
        conv_rhs =>
          rw [Finset.mul_sum, ← Finset.sum_range_reflect (fun k => (w⁻¹) ^ d * ((p.map (Int.castRingHom ℂ)).coeff k * w ^ k)) (d + 1)]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [Polynomial.coeff_reflect, Polynomial.revAt_le (by omega), show d + 1 - 1 - i = d - i by omega]
        have hpow : (w⁻¹) ^ d * w ^ (d - i) = (w⁻¹) ^ i := by
          have : d = i + (d - i) := by omega
          conv_lhs => rw [this, pow_add, mul_assoc]
          rw [Nat.add_sub_cancel_left, ← mul_pow, inv_mul_cancel₀ hw_ne0, one_pow, mul_one]
        calc ((p.map (Int.castRingHom ℂ)).coeff (d - i) * (w⁻¹) ^ i)
            = (p.map (Int.castRingHom ℂ)).coeff (d - i) * ((w⁻¹) ^ d * w ^ (d - i)) := by rw [hpow]
          _ = (w⁻¹) ^ d * ((p.map (Int.castRingHom ℂ)).coeff (d - i) * w ^ (d - i)) := by ring
      rw [hsum, ← Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hpC_deg), hwC, mul_zero]
    have hinv_ne : z⁻¹ ≠ w⁻¹ := by intro h; exact hzw (inv_inj.mp h)
    have hzinv_le : ‖z⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hz_gt1.le
    have hwinv_le : ‖w⁻¹‖ ≤ 1 + 1 / (8 * (d : ℝ)) := by
      rw [norm_inv]
      have hw_ge1 : 1 ≤ ‖w‖ := le_trans hz_gt1.le hnorm
      have h1 : ‖w‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hw_ge1
      have h2 : (0 : ℝ) ≤ 1 / (8 * (d : ℝ)) := by positivity
      linarith
    have hcore := OMA.P_mo_468250_R1_H1.core_sep_bound hd hH q hq_deg hq_ht hq_irr hinv_ne
      hq_eval_z hq_eval_w hzinv_le hwinv_le
    have hdiff_eq : z - w = z * w * (w⁻¹ - z⁻¹) := by field_simp [hz_ne0, hw_ne0]
    have hnorm_diff : ‖z - w‖ = ‖z‖ * ‖w‖ * ‖z⁻¹ - w⁻¹‖ := by
      rw [hdiff_eq, norm_mul, norm_mul, norm_sub_rev]
    have hzw_gt1 : 1 < ‖z‖ * ‖w‖ := by
      have hw_gt1 : 1 < ‖w‖ := lt_of_lt_of_le hz_gt1 hnorm
      nlinarith
    have hmul_gt : ‖z⁻¹ - w⁻¹‖ < ‖z - w‖ := by
      rw [hnorm_diff]
      have hpos_diff : 0 < ‖z⁻¹ - w⁻¹‖ := norm_sub_pos_iff.mpr hinv_ne
      nlinarith
    exact hcore.trans hmul_gt
