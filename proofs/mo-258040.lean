import OMAStatements.S_mo_258040

open Polynomial OMA.S_mo_258040
open scoped ComplexConjugate

private lemma factor_norm_sq_diff (w z : ℂ) :
    ‖1 - conj w * z‖ ^ 2 - ‖z - w‖ ^ 2 = (‖w‖ ^ 2 - 1) * (‖z‖ ^ 2 - 1) := by
  have h1 : ‖1 - conj w * z‖ ^ 2 = Complex.normSq (1 - conj w * z) :=
    (Complex.normSq_eq_norm_sq _).symm
  have h2 : ‖z - w‖ ^ 2 = Complex.normSq (z - w) :=
    (Complex.normSq_eq_norm_sq _).symm
  have hw : ‖w‖ ^ 2 = Complex.normSq w := (Complex.normSq_eq_norm_sq _).symm
  have hz : ‖z‖ ^ 2 = Complex.normSq z := (Complex.normSq_eq_norm_sq _).symm
  rw [h1, h2, hw, hz]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

private lemma root_on_unit_circle {n : ℕ} (a : Fin n → ℂ) (hn : 0 < n) (ha : ∀ j, 1 < ‖a j‖)
    {c : ℂ} (hc : c = 1 ∨ c = -1) (z : ℂ) (hz : B a z = c) : ‖z‖ = 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hB_norm : ‖B a z‖ = 1 := by
    rw [hz]
    rcases hc with rfl | rfl <;> simp
  have h_ne_pole : ∀ j, z ≠ a j := by
    intro j hj
    have h0 : B a z = 0 := by
      dsimp [B]
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      simp [hj]
    rw [h0, norm_zero] at hB_norm
    norm_num at hB_norm
  by_contra hne1
  rcases lt_or_gt_of_ne hne1 with hlt | hgt
  · have h_fac : ∀ j : Fin n, ‖(1 - conj (a j) * z) / (z - a j)‖ < 1 := by
      intro j
      have hden : 0 < ‖z - a j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (h_ne_pole j))
      rw [norm_div, div_lt_one hden]
      have hdiff := factor_norm_sq_diff (a j) z
      have hwa : 0 < ‖a j‖ ^ 2 - 1 := by nlinarith [ha j]
      have hza : ‖z‖ ^ 2 - 1 < 0 := by nlinarith [norm_nonneg z]
      have hsq : ‖1 - conj (a j) * z‖ ^ 2 < ‖z - a j‖ ^ 2 := by nlinarith
      nlinarith [norm_nonneg (1 - conj (a j) * z), norm_nonneg (z - a j)]
    have h_prod_lt : ∏ j : Fin n, ‖(1 - conj (a j) * z) / (z - a j)‖ < 1 := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨0, hn⟩)]
      have h_le1 : ∏ j ∈ Finset.univ.erase ⟨0, hn⟩, ‖(1 - conj (a j) * z) / (z - a j)‖ ≤ 1 :=
        Finset.prod_le_one (fun j _ => norm_nonneg _) (fun j _ => (h_fac j).le)
      have h_nn : 0 ≤ ∏ j ∈ Finset.univ.erase ⟨0, hn⟩, ‖(1 - conj (a j) * z) / (z - a j)‖ :=
        Finset.prod_nonneg fun j _ => norm_nonneg _
      have h_nn0 : 0 ≤ ‖(1 - conj (a ⟨0, hn⟩) * z) / (z - a ⟨0, hn⟩)‖ := norm_nonneg _
      nlinarith [h_fac ⟨0, hn⟩]
    dsimp [B] at hB_norm
    rw [norm_prod] at hB_norm
    linarith
  · have h_fac : ∀ j : Fin n, 1 < ‖(1 - conj (a j) * z) / (z - a j)‖ := by
      intro j
      have hden : 0 < ‖z - a j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (h_ne_pole j))
      rw [norm_div, one_lt_div hden]
      have hdiff := factor_norm_sq_diff (a j) z
      have hwa : 0 < ‖a j‖ ^ 2 - 1 := by nlinarith [ha j]
      have hza : 0 < ‖z‖ ^ 2 - 1 := by nlinarith [norm_nonneg z]
      have hsq : ‖z - a j‖ ^ 2 < ‖1 - conj (a j) * z‖ ^ 2 := by nlinarith
      nlinarith [norm_nonneg (1 - conj (a j) * z), norm_nonneg (z - a j)]
    have h_prod_gt : 1 < ∏ j : Fin n, ‖(1 - conj (a j) * z) / (z - a j)‖ := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨0, hn⟩)]
      have h_ge1 : ∀ s : Finset (Fin n), 1 ≤ ∏ j ∈ s, ‖(1 - conj (a j) * z) / (z - a j)‖ := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert j s hjs ih =>
          rw [Finset.prod_insert hjs]
          have hj1 := (h_fac j).le
          nlinarith
      have h_rest := h_ge1 (Finset.univ.erase ⟨0, hn⟩)
      nlinarith [h_fac ⟨0, hn⟩]
    dsimp [B] at hB_norm
    rw [norm_prod] at hB_norm
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_258040.main := by
  intro n a hn ha c hc
  have h_circle : ∀ z : ℂ, B a z = c → ‖z‖ = 1 := root_on_unit_circle a hn ha hc
  refine ⟨h_circle, ?_⟩
  let U : ℂ[X] := ∏ j : Fin n, (1 - C (conj (a j)) * X)
  let V : ℂ[X] := ∏ j : Fin n, (X - C (a j))
  let P : ℂ[X] := U - C c * V
  have hU_eval : ∀ z : ℂ, U.eval z = ∏ j : Fin n, (1 - conj (a j) * z) := by
    intro z; simp [U, eval_prod]
  have hV_eval : ∀ z : ℂ, V.eval z = ∏ j : Fin n, (z - a j) := by
    intro z; simp [V, eval_prod]
  have hV_ne_of_root : ∀ z : ℂ, P.eval z = 0 → V.eval z ≠ 0 := by
    intro z hz hV0
    have hU0 : U.eval z = 0 := by
      have hp : U.eval z - c * V.eval z = 0 := by simpa [P] using hz
      rw [hV0, mul_zero, sub_zero] at hp
      exact hp
    rw [hV_eval, Finset.prod_eq_zero_iff] at hV0
    rw [hU_eval, Finset.prod_eq_zero_iff] at hU0
    obtain ⟨j₀, _, hj₀⟩ := hV0
    obtain ⟨j₁, _, hj₁⟩ := hU0
    have hz_eq : z = a j₀ := sub_eq_zero.mp hj₀
    have hmul : conj (a j₁) * a j₀ = 1 := by
      rw [← hz_eq]
      exact (sub_eq_zero.mp hj₁).symm
    have hnorm := congrArg norm hmul
    rw [norm_mul, Complex.norm_conj, norm_one] at hnorm
    have hgt : 1 < ‖a j₁‖ * ‖a j₀‖ := by nlinarith [ha j₁, ha j₀]
    linarith
  have h_set_eq : {z : ℂ | B a z = c} = {z : ℂ | P.eval z = 0} := by
    ext z
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hz
      have hzc := h_circle z hz
      have hVz : V.eval z ≠ 0 := by
        rw [hV_eval, Finset.prod_ne_zero_iff]
        intro j _ h0
        have : z = a j := sub_eq_zero.mp h0
        linarith [ha j, this ▸ hzc]
      have hB_eq : B a z = U.eval z / V.eval z := by
        dsimp [B]
        rw [hU_eval, hV_eval, Finset.prod_div_distrib]
      rw [hB_eq, div_eq_iff hVz] at hz
      simp [P, hz]
    · intro hz
      have hVz := hV_ne_of_root z hz
      have hB_eq : B a z = U.eval z / V.eval z := by
        dsimp [B]
        rw [hU_eval, hV_eval, Finset.prod_div_distrib]
      have hp : U.eval z - c * V.eval z = 0 := by simpa [P] using hz
      rw [hB_eq, div_eq_iff hVz]
      exact sub_eq_zero.mp hp
  have hV_monic : V.Monic := monic_prod_of_monic _ _ fun j _ => monic_X_sub_C (a j)
  have hV_deg : V.natDegree = n := by
    rw [natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C (a j)]
    simp
  have hU_deg : U.natDegree = n ∧ U.leadingCoeff = ∏ j : Fin n, -conj (a j) := by
    have h_fac_ne : ∀ j : Fin n, (1 - C (conj (a j)) * X : ℂ[X]) ≠ 0 := by
      intro j h0
      have := congrArg (fun p => p.eval 0) h0
      simp at this
    have h_fac_deg : ∀ j : Fin n, (1 - C (conj (a j)) * X : ℂ[X]).natDegree = 1 := by
      intro j
      have hne : -conj (a j) ≠ 0 := by
        intro h0
        have := congrArg norm h0
        simp only [norm_neg, Complex.norm_conj, norm_zero] at this
        have haj := ha j
        rw [this] at haj
        linarith
      rw [show (1 - C (conj (a j)) * X : ℂ[X]) = C (-conj (a j)) * X + C 1 by
        simp only [map_neg, map_one]; ring]
      exact natDegree_linear hne
    have h_fac_lc : ∀ j : Fin n, (1 - C (conj (a j)) * X : ℂ[X]).leadingCoeff = -conj (a j) := by
      intro j
      have hne : -conj (a j) ≠ 0 := by
        intro h0
        have := congrArg norm h0
        simp only [norm_neg, Complex.norm_conj, norm_zero] at this
        have haj := ha j
        rw [this] at haj
        linarith
      rw [show (1 - C (conj (a j)) * X : ℂ[X]) = C (-conj (a j)) * X + C 1 by
        simp only [map_neg, map_one]; ring]
      exact leadingCoeff_linear hne
    refine ⟨?_, ?_⟩
    · rw [natDegree_prod _ _ fun j _ => h_fac_ne j]
      simp [h_fac_deg]
    · rw [leadingCoeff_prod]
      simp [h_fac_lc]
  have hP_deg : P.natDegree = n := by
    have hcV_deg : (C c * V).natDegree ≤ n :=
      (natDegree_C_mul_le c V).trans hV_deg.le
    have hU_le : U.natDegree ≤ n := hU_deg.1.le
    have hP_le : P.natDegree ≤ n := (natDegree_sub_le U (C c * V)).trans (max_le hU_le hcV_deg)
    have h_coeff_n : P.coeff n ≠ 0 := by
      have hUc : U.coeff n = ∏ j : Fin n, -conj (a j) := by
        have h1 : U.coeff U.natDegree = ∏ j : Fin n, -conj (a j) := by
          rw [coeff_natDegree, hU_deg.2]
        rwa [hU_deg.1] at h1
      have hVc : V.coeff n = 1 := by
        have h1 : V.coeff V.natDegree = 1 := by
          rw [coeff_natDegree, hV_monic.leadingCoeff]
        rwa [hV_deg] at h1
      dsimp [P]
      rw [coeff_sub, coeff_C_mul, hUc, hVc, mul_one]
      intro h0
      have h_eq : (∏ j : Fin n, -conj (a j)) = c := sub_eq_zero.mp h0
      have h_norm := congrArg norm h_eq
      rw [norm_prod] at h_norm
      have hc1 : ‖c‖ = 1 := by rcases hc with rfl | rfl <;> simp
      have h_gt : 1 < ∏ j : Fin n, ‖-conj (a j)‖ := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨0, hn⟩)]
        have h_ge1 : ∀ s : Finset (Fin n), 1 ≤ ∏ j ∈ s, ‖-conj (a j)‖ := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert j s hjs ih =>
            rw [Finset.prod_insert hjs]
            have hj1 : 1 ≤ ‖-conj (a j)‖ := by simpa [norm_neg, Complex.norm_conj] using (ha j).le
            nlinarith
        have h_rest := h_ge1 (Finset.univ.erase ⟨0, hn⟩)
        have h0' : 1 < ‖-conj (a ⟨0, hn⟩)‖ := by simpa [norm_neg, Complex.norm_conj] using ha ⟨0, hn⟩
        nlinarith
      linarith
    exact le_antisymm hP_le (le_natDegree_of_ne_zero h_coeff_n)
  have hP_ne : P ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hP_deg
    omega
  have h_simple : ∀ z : ℂ, P.eval z = 0 → P.derivative.eval z ≠ 0 := by
    intro z hz hderiv0
    have hz_B : B a z = c := by
      change z ∈ {z : ℂ | B a z = c}
      rw [h_set_eq]
      exact hz
    have hzc : ‖z‖ = 1 := h_circle z hz_B
    have hVz : V.eval z ≠ 0 := hV_ne_of_root z hz
    have hUz : U.eval z ≠ 0 := by
      have hp : U.eval z - c * V.eval z = 0 := by simpa [P] using hz
      rw [sub_eq_zero.mp hp]
      refine mul_ne_zero ?_ hVz
      rcases hc with rfl | rfl <;> norm_num
    have h_deriv_eq : U.derivative.eval z = c * V.derivative.eval z := by
      have hd : P.derivative = U.derivative - C c * V.derivative := by
        simp [P, derivative_sub]
      rw [hd, eval_sub, eval_mul, eval_C] at hderiv0
      exact sub_eq_zero.mp hderiv0
    have hU_div : U.derivative.eval z / U.eval z =
        ∑ j : Fin n, (-conj (a j)) / (1 - conj (a j) * z) := by
      dsimp [U]
      rw [derivative_prod_finset, show ∀ p, eval z p = evalRingHom z p from fun _ => rfl, map_sum]
      simp only [coe_evalRingHom, eval_mul, eval_prod, eval_sub, eval_one, eval_neg, eval_C,
        eval_X, derivative_sub, derivative_one, derivative_C_mul, derivative_X, mul_one, zero_sub]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h_split : (∏ x ∈ Finset.univ, (1 - conj (a x) * z)) =
          (1 - conj (a j) * z) * ∏ x ∈ Finset.univ.erase j, (1 - conj (a x) * z) :=
        (Finset.mul_prod_erase Finset.univ (fun x => 1 - conj (a x) * z) (Finset.mem_univ j)).symm
      have h_prod_ne : ∏ x ∈ Finset.univ.erase j, (1 - conj (a x) * z) ≠ 0 :=
        right_ne_zero_of_mul (h_split ▸ (hU_eval z ▸ hUz))
      have h_ne_j : 1 - conj (a j) * z ≠ 0 :=
        left_ne_zero_of_mul (h_split ▸ (hU_eval z ▸ hUz))
      rw [h_split, mul_comm (∏ x ∈ Finset.univ.erase j, (1 - conj (a x) * z)) (-conj (a j)),
        mul_div_mul_right _ _ h_prod_ne]
    have hV_div : V.derivative.eval z / V.eval z =
        ∑ j : Fin n, 1 / (z - a j) := by
      dsimp [V]
      rw [derivative_prod_finset, show ∀ p, eval z p = evalRingHom z p from fun _ => rfl, map_sum]
      simp only [coe_evalRingHom, eval_mul, eval_prod, eval_sub, eval_X, eval_C,
        derivative_sub, derivative_X, derivative_C, sub_zero, eval_one]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h_split : (∏ x ∈ Finset.univ, (z - a x)) =
          (z - a j) * ∏ x ∈ Finset.univ.erase j, (z - a x) :=
        (Finset.mul_prod_erase Finset.univ (fun x => z - a x) (Finset.mem_univ j)).symm
      have h_prod_ne : ∏ x ∈ Finset.univ.erase j, (z - a x) ≠ 0 :=
        right_ne_zero_of_mul (h_split ▸ (hV_eval z ▸ hVz))
      have h_ne_j : z - a j ≠ 0 :=
        left_ne_zero_of_mul (h_split ▸ (hV_eval z ▸ hVz))
      rw [h_split]
      field_simp [h_ne_j, h_prod_ne]
    have h_log_eq : V.derivative.eval z / V.eval z - U.derivative.eval z / U.eval z = 0 := by
      have hUV : U.eval z = c * V.eval z := by
        have hp : U.eval z - c * V.eval z = 0 := by simpa [P] using hz
        exact sub_eq_zero.mp hp
      have hc_ne : c ≠ 0 := by rcases hc with rfl | rfl <;> norm_num
      rw [h_deriv_eq, hUV]
      field_simp [hc_ne, hVz]
      ring
    have h_z_mul : z * (V.derivative.eval z / V.eval z - U.derivative.eval z / U.eval z) = 0 := by
      rw [h_log_eq, mul_zero]
    rw [hV_div, hU_div, ← Finset.sum_sub_distrib, Finset.mul_sum] at h_z_mul
    have h_term_real : ∀ j : Fin n,
        z * (1 / (z - a j) - (-conj (a j)) / (1 - conj (a j) * z)) =
          (((1 - ‖a j‖ ^ 2) / ‖1 - conj (a j) * z‖ ^ 2 : ℝ) : ℂ) := by
      intro j
      have h1 : 1 - conj (a j) * z ≠ 0 := by intro h0; apply hUz; rw [hU_eval]; exact Finset.prod_eq_zero (Finset.mem_univ j) h0
      have h2 : z - a j ≠ 0 := by intro h0; apply hVz; rw [hV_eval]; exact Finset.prod_eq_zero (Finset.mem_univ j) h0
      have hz_conj : z * conj z = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hzc]; norm_num
      have h_den : z - a j = z * conj (1 - conj (a j) * z) := by
        simp only [map_sub, map_one, map_mul, RingHomCompTriple.comp_apply]
        calc z - a j = z * 1 - a j * (z * conj z) := by rw [hz_conj, mul_one, mul_one]
          _ = z * (1 - a j * conj z) := by ring
      have h_num_sq : (‖1 - conj (a j) * z‖ : ℂ) ^ 2 = (1 - conj (a j) * z) * conj (1 - conj (a j) * z) := by
        rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      have h_a_sq : (‖a j‖ : ℂ) ^ 2 = a j * conj (a j) := by
        rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      have h_lhs : z * (1 / (z - a j) - (-conj (a j)) / (1 - conj (a j) * z)) =
          (z * (1 - conj (a j) * z) + conj (a j) * z * (z - a j)) / ((z - a j) * (1 - conj (a j) * z)) := by
        rw [div_sub_div _ _ h2 h1, mul_div_assoc']; congr 1; ring
      have h_num_eq : z * (1 - conj (a j) * z) + conj (a j) * z * (z - a j) = z * (1 - a j * conj (a j)) := by ring
      have h_den_eq : (z - a j) * (1 - conj (a j) * z) = z * ((1 - conj (a j) * z) * conj (1 - conj (a j) * z)) := by
        rw [h_den]; ring
      have hz_ne : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hzc; norm_num at hzc
      rw [h_lhs, h_num_eq, h_den_eq, mul_div_mul_left _ _ hz_ne]
      push_cast
      rw [h_num_sq, h_a_sq]
    simp_rw [h_term_real] at h_z_mul
    have h_re := congrArg Complex.re h_z_mul
    rw [Complex.zero_re, Complex.re_sum] at h_re
    simp only [Complex.ofReal_re] at h_re
    have h_pos : 0 < ∑ j : Fin n, -((1 - ‖a j‖ ^ 2) / ‖1 - conj (a j) * z‖ ^ 2) := by
      refine Finset.sum_pos (fun j _ => ?_) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      have hnum : 0 < -(1 - ‖a j‖ ^ 2) := by nlinarith [ha j]
      have hden : 0 < ‖1 - conj (a j) * z‖ ^ 2 := by
        have hne : 1 - conj (a j) * z ≠ 0 := by
          intro h0; apply hUz; rw [hU_eval]; exact Finset.prod_eq_zero (Finset.mem_univ j) h0
        positivity
      rw [← neg_div]
      exact div_pos hnum hden
    rw [Finset.sum_neg_distrib] at h_pos
    linarith
  have h_nodup : P.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro z
    by_contra hgt
    push Not at hgt
    have hz_mem : z ∈ P.roots := Multiset.count_pos.mp (by omega)
    have hz_root : P.IsRoot z := (mem_roots hP_ne).mp hz_mem
    obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr hz_root
    have hQ_ne : (X - C z) * Q ≠ 0 := hQ ▸ hP_ne
    have h_roots_mul : P.roots = (X - C z).roots + Q.roots := by
      rw [hQ, roots_mul hQ_ne]
    have h_count : P.roots.count z = 1 + Q.roots.count z := by
      rw [h_roots_mul, Multiset.count_add, roots_X_sub_C, Multiset.count_singleton]
      simp
    have hz_mem_Q : z ∈ Q.roots := Multiset.count_pos.mp (by omega)
    have hQ_ne0 : Q ≠ 0 := right_ne_zero_of_mul hQ_ne
    have hz_root_Q : Q.IsRoot z := (mem_roots hQ_ne0).mp hz_mem_Q
    obtain ⟨R, hR⟩ := dvd_iff_isRoot.mpr hz_root_Q
    have hPR : P = (X - C z) * ((X - C z) * R) := by rw [hQ, hR]
    have hderiv0 : P.derivative.eval z = 0 := by
      rw [hPR, derivative_mul, derivative_mul]
      simp
    exact h_simple z hz_root hderiv0
  rw [h_set_eq]
  have h_fin : ({z : ℂ | P.eval z = 0} : Set ℂ) = (P.roots.toFinset : Set ℂ) := by
    ext z
    simp [mem_roots hP_ne, IsRoot]
  rw [h_fin, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup h_nodup,
    IsAlgClosed.card_roots_eq_natDegree, hP_deg]
