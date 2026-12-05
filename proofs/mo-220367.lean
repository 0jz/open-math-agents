import OMAStatements.S_mo_220367
import Mathlib

open OMA.S_mo_220367

namespace OMA.Aux_mo_220367

lemma sum_sub_centroid {n : ℕ} (hn : 1 ≤ n) (x : Fin n → E3) :
    ∑ i, (x i - centroid x) = 0 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  unfold centroid
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hn', one_smul, sub_self]

lemma cost_eq {n : ℕ} (hn : 1 ≤ n) (p q : Fin n → E3) (W : Submodule ℝ E3)
    (R : E3 →ₗ[ℝ] E3) (v : E3) (hv : v ∈ W) :
    cost p q R v = rotCost W p q R +
      (n : ℝ) * ‖W.starProjection (centroid q - R (centroid p)) - v‖ ^ 2 := by
  have hsum : ∑ i, ((q i - centroid q) - R (p i - centroid p)) = 0 := by
    rw [Finset.sum_sub_distrib, ← map_sum, sum_sub_centroid hn, sum_sub_centroid hn, map_zero,
      sub_zero]
  have h1 : cost p q R v = ∑ i, ‖(q i - centroid q) - R (p i - centroid p)‖ ^ 2 +
      (n : ℝ) * ‖centroid q - R (centroid p) - v‖ ^ 2 := by
    unfold cost
    have hterm : ∀ i, ‖q i - R (p i) - v‖ ^ 2 =
        ‖(q i - centroid q) - R (p i - centroid p)‖ ^ 2 +
          2 * inner ℝ ((q i - centroid q) - R (p i - centroid p))
            (centroid q - R (centroid p) - v) +
          ‖centroid q - R (centroid p) - v‖ ^ 2 := by
      intro i
      rw [← norm_add_sq_real]
      congr 2
      simp only [map_sub]
      abel
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← sum_inner, hsum,
      inner_zero_left]
    simp
  have h2 : ‖centroid q - R (centroid p) - v‖ ^ 2 =
      ‖W.starProjection (centroid q - R (centroid p)) - v‖ ^ 2 +
        ‖Wᗮ.starProjection (centroid q - R (centroid p))‖ ^ 2 := by
    rw [Submodule.norm_sq_eq_add_norm_sq_starProjection (centroid q - R (centroid p) - v) W]
    have e1 : W.starProjection (centroid q - R (centroid p) - v) =
        W.starProjection (centroid q - R (centroid p)) - v := by
      rw [map_sub, Submodule.starProjection_eq_self_iff.mpr hv]
    have e2 : Wᗮ.starProjection (centroid q - R (centroid p) - v) =
        Wᗮ.starProjection (centroid q - R (centroid p)) := by
      rw [map_sub, Submodule.starProjection_orthogonal_apply_eq_zero hv, sub_zero]
    rw [e1, e2]
  rw [h1, h2]
  unfold rotCost
  ring

lemma part1 {n : ℕ} (hn : 1 ≤ n) (p q : Fin n → E3) (G : Set (E3 →ₗ[ℝ] E3))
    (W : Submodule ℝ E3) (R : E3 →ₗ[ℝ] E3) (hR : R ∈ G) (v : E3) (hv : v ∈ W) :
    (∀ R' ∈ G, ∀ v' ∈ W, cost p q R v ≤ cost p q R' v') ↔
      (v = W.starProjection (centroid q - R (centroid p)) ∧
        ∀ R' ∈ G, rotCost W p q R ≤ rotCost W p q R') := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have key : ∀ (R' : E3 →ₗ[ℝ] E3),
      cost p q R' (W.starProjection (centroid q - R' (centroid p))) = rotCost W p q R' := by
    intro R'
    rw [cost_eq hn p q W R' _ (Submodule.starProjection_apply_mem W _)]
    simp
  constructor
  · intro h
    have h0 := h R hR _ (Submodule.starProjection_apply_mem W (centroid q - R (centroid p)))
    rw [key, cost_eq hn p q W R v hv] at h0
    have hz : ‖W.starProjection (centroid q - R (centroid p)) - v‖ ^ 2 ≤ 0 := by
      by_contra hc
      push_neg at hc
      nlinarith
    have h3 : ‖W.starProjection (centroid q - R (centroid p)) - v‖ ^ 2 = 0 :=
      le_antisymm hz (sq_nonneg _)
    have hz' : W.starProjection (centroid q - R (centroid p)) - v = 0 := by
      simpa using h3
    have hveq : v = W.starProjection (centroid q - R (centroid p)) :=
      (sub_eq_zero.mp hz').symm
    refine ⟨hveq, fun R' hR' => ?_⟩
    have h1 := h R' hR' _
      (Submodule.starProjection_apply_mem W (centroid q - R' (centroid p)))
    rw [key] at h1
    have h2 := key R
    rw [← hveq] at h2
    rw [← h2]
    exact h1
  · rintro ⟨hveq, h⟩ R' hR' v' hv'
    rw [cost_eq hn p q W R v hv, cost_eq hn p q W R' v' hv', ← hveq]
    have h4 := h R' hR'
    have h5 : 0 ≤ (n : ℝ) * ‖W.starProjection (centroid q - R' (centroid p)) - v'‖ ^ 2 := by
      positivity
    simp only [sub_self, norm_zero]
    linarith

noncomputable def rotZL (θ : ℝ) : E3 →ₗ[ℝ] E3 where
  toFun := rotZ θ
  map_add' x y := by
    ext i
    fin_cases i <;> simp [rotZ] <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp [rotZ] <;> ring

lemma rotZL_apply (θ : ℝ) (x : E3) : rotZL θ x = rotZ θ x := rfl

lemma rotZ_sub (θ : ℝ) (x y : E3) : rotZ θ (x - y) = rotZ θ x - rotZ θ y :=
  (rotZL θ).map_sub x y

lemma inner_rotZ (θ : ℝ) (x y : E3) :
    inner ℝ (rotZ θ x) y = inner ℝ x (rotZ (-θ) y) := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, rotZ]
  ring

lemma proj_rotZ (W : Submodule ℝ E3) (hW : ∀ (θ : ℝ), ∀ w ∈ W, rotZ θ w ∈ W) (θ : ℝ)
    (x : E3) : W.starProjection (rotZ θ x) = rotZ θ (W.starProjection x) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (hW θ _ (Submodule.starProjection_apply_mem W x))
  intro w hw
  rw [← rotZ_sub, inner_rotZ]
  exact Submodule.starProjection_inner_eq_zero x _ (hW (-θ) w hw)

lemma norm_sq_E3 (x : E3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

lemma term_eq (θ : ℝ) (x y : E3) :
    ‖x - rotZ θ y‖ ^ 2 = (‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * (y 2 * x 2)) -
      2 * ((y 0 * x 0 + y 1 * x 1) * Real.cos θ + (y 0 * x 1 - y 1 * x 0) * Real.sin θ) := by
  rw [norm_sq_E3, norm_sq_E3, norm_sq_E3]
  simp [rotZ]
  linear_combination (y 0 ^ 2 + y 1 ^ 2) * Real.sin_sq_add_cos_sq θ

lemma rotCost_rotZ {n : ℕ} (hn : 1 ≤ n) (p q : Fin n → E3) (W : Submodule ℝ E3)
    (hW : ∀ (θ : ℝ), ∀ w ∈ W, rotZ θ w ∈ W) (θ : ℝ) :
    rotCost W p q (rotZL θ) =
      ∑ i, (‖shifted W q i‖ ^ 2 + ‖shifted W p i‖ ^ 2 -
          2 * (shifted W p i 2 * shifted W q i 2)) -
        2 * (sumC W p q * Real.cos θ + sumS W p q * Real.sin θ) := by
  have h := cost_eq hn p q W (rotZL θ) _
    (Submodule.starProjection_apply_mem W (centroid q - rotZL θ (centroid p)))
  rw [sub_self, norm_zero] at h
  have h' : rotCost W p q (rotZL θ) =
      cost p q (rotZL θ) (W.starProjection (centroid q - rotZL θ (centroid p))) := by
    rw [h]; simp
  rw [h']
  unfold cost sumC sumS
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← term_eq]
  congr 2
  unfold shifted
  rw [map_sub, rotZL_apply, rotZL_apply, proj_rotZ W hW, rotZ_sub]
  abel

lemma trig_aux (r φ θ : ℝ) (hr : 0 < r) :
    (∀ θ' : ℝ, r * Real.cos (θ' - φ) ≤ r * Real.cos (θ - φ)) ↔
      ∃ k : ℤ, θ = φ + (k : ℝ) * (2 * Real.pi) := by
  constructor
  · intro h
    have h1 := h φ
    rw [sub_self, Real.cos_zero] at h1
    have h2 : Real.cos (θ - φ) = 1 := by
      have := Real.cos_le_one (θ - φ)
      nlinarith
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp h2
    exact ⟨k, by linarith⟩
  · rintro ⟨k, hk⟩ θ'
    have h2 : Real.cos (θ - φ) = 1 := (Real.cos_eq_one_iff _).mpr ⟨k, by linarith⟩
    rw [h2]
    have := Real.cos_le_one (θ' - φ)
    nlinarith

lemma trig_key (C S θ : ℝ) (h : (C, S) ≠ (0, 0)) :
    (∀ θ' : ℝ, C * Real.cos θ' + S * Real.sin θ' ≤ C * Real.cos θ + S * Real.sin θ) ↔
      ∃ k : ℤ, θ = Complex.arg ((C : ℂ) + (S : ℂ) * Complex.I) + (k : ℝ) * (2 * Real.pi) := by
  have hre : ((C : ℂ) + (S : ℂ) * Complex.I).re = C := by simp
  have him : ((C : ℂ) + (S : ℂ) * Complex.I).im = S := by simp
  have hz0 : (C : ℂ) + (S : ℂ) * Complex.I ≠ 0 := by
    intro h0
    apply h
    rw [h0] at hre him
    simp only [Complex.zero_re, Complex.zero_im] at hre him
    rw [← hre, ← him]
  have hr : 0 < ‖(C : ℂ) + (S : ℂ) * Complex.I‖ := norm_pos_iff.mpr hz0
  have hC := Complex.norm_mul_cos_arg ((C : ℂ) + (S : ℂ) * Complex.I)
  have hS := Complex.norm_mul_sin_arg ((C : ℂ) + (S : ℂ) * Complex.I)
  rw [hre] at hC
  rw [him] at hS
  generalize ‖(C : ℂ) + (S : ℂ) * Complex.I‖ = r at hr hC hS
  generalize Complex.arg ((C : ℂ) + (S : ℂ) * Complex.I) = φ at hC hS ⊢
  rw [← trig_aux r φ θ hr]
  have expr : ∀ t : ℝ, C * Real.cos t + S * Real.sin t = r * Real.cos (t - φ) := by
    intro t
    rw [Real.cos_sub]
    linear_combination (-(Real.cos t)) * hC - Real.sin t * hS
  simp only [expr]

end OMA.Aux_mo_220367

open OMA.Aux_mo_220367

theorem OMA.solution : type_of% @OMA.S_mo_220367.main := by
  refine ⟨fun n hn p q G W R hR v hv => part1 hn p q G W R hR v hv, ?_⟩
  intro n hn p q W hW θ v hv
  have h1 := part1 hn p q (Set.range rotZL) W (rotZL θ) ⟨θ, rfl⟩ v hv
  simp only [Set.forall_mem_range] at h1
  have h2 : (∀ (θ' : ℝ), ∀ v' ∈ W, cost p q (rotZ θ) v ≤ cost p q (rotZ θ') v') ↔
      (v = W.starProjection (centroid q - rotZ θ (centroid p)) ∧
        ∀ θ' : ℝ, rotCost W p q (rotZL θ) ≤ rotCost W p q (rotZL θ')) := h1
  rw [h2]
  apply and_congr_right
  intro _
  simp only [rotCost_rotZ hn p q W hW]
  by_cases hCS : (sumC W p q, sumS W p q) = (0, 0)
  · have hC : sumC W p q = 0 := (Prod.mk.inj hCS).1
    have hS : sumS W p q = 0 := (Prod.mk.inj hCS).2
    simp [hC, hS]
  · refine Iff.trans ?_ ⟨fun h _ => h, fun h => h hCS⟩
    rw [← trig_key _ _ θ hCS]
    constructor <;> intro h θ' <;> linarith [h θ']
