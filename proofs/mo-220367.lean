import OMAStatements.S_mo_220367
import Mathlib

namespace OMA.P_mo_220367

open OMA.S_mo_220367
open scoped RealInnerProductSpace

private lemma sum_sub_centroid {n : ℕ} (hn : 1 ≤ n) (x : Fin n → E3) :
    ∑ i : Fin n, (x i - centroid x) = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ]
  simp only [centroid, smul_smul, mul_inv_cancel₀ hn0, one_smul, sub_self]

private lemma starProjection_eq_zero_of_mem_orth (K : Submodule ℝ E3) {y : E3} (hy : y ∈ Kᗮ) :
    K.starProjection y = 0 := by
  have h1 : K.starProjection y ∈ K := Submodule.starProjection_apply_mem K y
  have h2 : y - K.starProjection y ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal y
  have h3 : K.starProjection y ∈ Kᗮ := by
    have : K.starProjection y = y - (y - K.starProjection y) := by abel
    rw [this]
    exact Kᗮ.sub_mem hy h2
  have h0 : ⟪K.starProjection y, K.starProjection y⟫ = 0 :=
    (Submodule.mem_orthogonal K _).mp h3 _ h1
  exact inner_self_eq_zero.mp h0

private lemma starProjection_add_orthogonal (W : Submodule ℝ E3) (x : E3) :
    W.starProjection x + Wᗮ.starProjection x = x := by
  have hmem : x - W.starProjection x ∈ Wᗮ := Submodule.sub_starProjection_mem_orthogonal x
  have hproj : Wᗮ.starProjection (x - W.starProjection x) = x - W.starProjection x :=
    Submodule.starProjection_eq_self_iff.mpr hmem
  have hzero : Wᗮ.starProjection (W.starProjection x) = 0 :=
    starProjection_eq_zero_of_mem_orth Wᗮ (by
      rw [Submodule.orthogonal_orthogonal]
      exact Submodule.starProjection_apply_mem W x)
  have : Wᗮ.starProjection x = x - W.starProjection x := by
    rw [← hproj, map_sub, hzero, sub_zero]
  rw [this, add_sub_cancel]

private lemma cost_eq_rotCost_add {n : ℕ} (hn : 1 ≤ n) (p q : Fin n → E3)
    (W : Submodule ℝ E3) (R : E3 →ₗ[ℝ] E3) (v : E3) (hv : v ∈ W) :
    cost p q R v = rotCost W p q R +
      (n : ℝ) * ‖W.starProjection (centroid q - R (centroid p)) - v‖ ^ 2 := by
  let u : Fin n → E3 := fun i => (q i - centroid q) - R (p i - centroid p)
  let d : E3 := centroid q - R (centroid p)
  have hsum_u : ∑ i : Fin n, u i = 0 := by
    simp only [u, Finset.sum_sub_distrib, ← map_sum, sum_sub_centroid hn, map_zero, sub_self]
  have hrew : ∀ i : Fin n, q i - R (p i) - v = u i + (d - v) := by
    intro i
    simp only [u, d, map_sub]
    abel
  have hcost : cost p q R v = (∑ i : Fin n, ‖u i‖ ^ 2) + (n : ℝ) * ‖d - v‖ ^ 2 := by
    unfold cost
    simp_rw [hrew, norm_add_sq_real]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hcross : ∑ i : Fin n, 2 * ⟪u i, d - v⟫ = 0 := by
      rw [← Finset.mul_sum, ← sum_inner, hsum_u, inner_zero_left, mul_zero]
    rw [hcross, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hd : d - v = Wᗮ.starProjection d + (W.starProjection d - v) := by
    have h := starProjection_add_orthogonal W d
    calc
      d - v = (W.starProjection d + Wᗮ.starProjection d) - v := by rw [h]
      _ = Wᗮ.starProjection d + (W.starProjection d - v) := by abel
  have horth : ⟪Wᗮ.starProjection d, W.starProjection d - v⟫ = 0 := by
    have h1 : Wᗮ.starProjection d ∈ Wᗮ := Submodule.starProjection_apply_mem Wᗮ d
    have h2 : W.starProjection d - v ∈ W :=
      W.sub_mem (Submodule.starProjection_apply_mem W d) hv
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal W _).mp h1 _ h2
  have hnorm : ‖d - v‖ ^ 2 = ‖Wᗮ.starProjection d‖ ^ 2 + ‖W.starProjection d - v‖ ^ 2 := by
    rw [hd, norm_add_sq_real, horth]
    ring
  rw [hcost, hnorm]
  unfold rotCost
  dsimp only [u, d]
  ring

private lemma part1 (n : ℕ) (hn : 1 ≤ n) (p q : Fin n → E3) (G : Set (E3 →ₗ[ℝ] E3))
    (W : Submodule ℝ E3) (R : E3 →ₗ[ℝ] E3) (hR : R ∈ G) (v : E3) (hv : v ∈ W) :
    (∀ R' ∈ G, ∀ v' ∈ W, cost p q R v ≤ cost p q R' v') ↔
      (v = W.starProjection (centroid q - R (centroid p)) ∧
        ∀ R' ∈ G, rotCost W p q R ≤ rotCost W p q R') := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  constructor
  · intro hmin
    have hv_eq : v = W.starProjection (centroid q - R (centroid p)) := by
      let v0 := W.starProjection (centroid q - R (centroid p))
      have hv0 : v0 ∈ W := Submodule.starProjection_apply_mem W _
      have hle := hmin R hR v0 hv0
      rw [cost_eq_rotCost_add hn p q W R v hv, cost_eq_rotCost_add hn p q W R v0 hv0] at hle
      have h0 : ‖v0 - v‖ ^ 2 ≤ 0 := by
        have : (n : ℝ) * ‖v0 - v‖ ^ 2 ≤ 0 := by
          simp only [v0, sub_self, norm_zero, sq, mul_zero, add_zero] at hle
          linarith
        nlinarith
      have hnorm0 : ‖v0 - v‖ = 0 := by nlinarith [sq_nonneg ‖v0 - v‖, norm_nonneg (v0 - v)]
      exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)).symm
    refine ⟨hv_eq, fun R' hR' => ?_⟩
    let v' := W.starProjection (centroid q - R' (centroid p))
    have hle := hmin R' hR' v' (Submodule.starProjection_apply_mem W _)
    rw [cost_eq_rotCost_add hn p q W R v hv, cost_eq_rotCost_add hn p q W R' v'
      (Submodule.starProjection_apply_mem W _)] at hle
    simp only [hv_eq, v', sub_self, norm_zero, sq, mul_zero, add_zero] at hle
    exact hle
  · rintro ⟨hv_eq, hRmin⟩ R' hR' v' hv'
    rw [cost_eq_rotCost_add hn p q W R v hv, cost_eq_rotCost_add hn p q W R' v' hv']
    simp only [hv_eq, sub_self, norm_zero, sq, mul_zero, add_zero]
    have h1 := hRmin R' hR'
    have h2 : 0 ≤ (n : ℝ) * ‖W.starProjection (centroid q - R' (centroid p)) - v'‖ ^ 2 := by
      positivity
    linarith

private noncomputable def rotZLin (θ : ℝ) : E3 →ₗ[ℝ] E3 where
  toFun := rotZ θ
  map_add' x y := by
    ext i
    fin_cases i <;> simp [rotZ] <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp [rotZ] <;> ring

private lemma rotZLin_apply (θ : ℝ) (x : E3) : rotZLin θ x = rotZ θ x := rfl

private lemma rotZ_norm_sq (θ : ℝ) (x : E3) : ‖rotZ θ x‖ ^ 2 = ‖x‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, rotZ,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  nlinarith [Real.sin_sq_add_cos_sq θ]

private lemma rotZ_inner (θ : ℝ) (x y : E3) : ⟪rotZ θ x, rotZ θ y⟫ = ⟪x, y⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three,
    rotZ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hsc := Real.sin_sq_add_cos_sq θ
  calc
    (Real.cos θ * y 0 - Real.sin θ * y 1) * (Real.cos θ * x 0 - Real.sin θ * x 1) +
        (Real.sin θ * y 0 + Real.cos θ * y 1) * (Real.sin θ * x 0 + Real.cos θ * x 1) +
        y 2 * x 2
      = (Real.sin θ ^ 2 + Real.cos θ ^ 2) * (y 0 * x 0 + y 1 * x 1) + y 2 * x 2 := by ring
    _ = y 0 * x 0 + y 1 * x 1 + y 2 * x 2 := by rw [hsc]; ring

private lemma rotZ_neg_rotZ (θ : ℝ) (x : E3) : rotZ (-θ) (rotZ θ x) = x := by
  ext i
  have hsc := Real.sin_sq_add_cos_sq θ
  fin_cases i <;>
    simp only [rotZ, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Real.cos_neg, Real.sin_neg]
  · calc
      Real.cos θ * (Real.cos θ * x 0 - Real.sin θ * x 1) -
          -Real.sin θ * (Real.sin θ * x 0 + Real.cos θ * x 1)
        = (Real.sin θ ^ 2 + Real.cos θ ^ 2) * x 0 := by ring
      _ = x 0 := by rw [hsc, one_mul]
  · calc
      -Real.sin θ * (Real.cos θ * x 0 - Real.sin θ * x 1) +
          Real.cos θ * (Real.sin θ * x 0 + Real.cos θ * x 1)
        = (Real.sin θ ^ 2 + Real.cos θ ^ 2) * x 1 := by ring
      _ = x 1 := by rw [hsc, one_mul]
  · rfl

private lemma rotZ_orth_mem (W : Submodule ℝ E3)
    (hW : ∀ (θ : ℝ), ∀ w ∈ W, rotZ θ w ∈ W) (θ : ℝ) (u : E3) (hu : u ∈ Wᗮ) :
    rotZ θ u ∈ Wᗮ := by
  rw [Submodule.mem_orthogonal]
  intro w hw
  have h1 : ⟪w, rotZ θ u⟫ = ⟪rotZ (-θ) w, rotZ (-θ) (rotZ θ u)⟫ :=
    (rotZ_inner (-θ) w (rotZ θ u)).symm
  rw [h1, rotZ_neg_rotZ]
  exact (Submodule.mem_orthogonal W u).mp hu (rotZ (-θ) w) (hW (-θ) w hw)

private lemma rotZ_comm_orthProj (W : Submodule ℝ E3)
    (hW : ∀ (θ : ℝ), ∀ w ∈ W, rotZ θ w ∈ W) (θ : ℝ) (x : E3) :
    Wᗮ.starProjection (rotZ θ x) = rotZ θ (Wᗮ.starProjection x) := by
  have hdecomp : rotZ θ x = rotZ θ (W.starProjection x) + rotZ θ (Wᗮ.starProjection x) := by
    rw [← rotZLin_apply, ← rotZLin_apply, ← rotZLin_apply, ← map_add,
      starProjection_add_orthogonal]
  rw [hdecomp, map_add]
  have h1 : Wᗮ.starProjection (rotZ θ (W.starProjection x)) = 0 :=
    starProjection_eq_zero_of_mem_orth Wᗮ (by
      rw [Submodule.orthogonal_orthogonal]
      exact hW θ _ (Submodule.starProjection_apply_mem W x))
  have h2 : Wᗮ.starProjection (rotZ θ (Wᗮ.starProjection x)) = rotZ θ (Wᗮ.starProjection x) :=
    Submodule.starProjection_eq_self_iff.mpr
      (rotZ_orth_mem W hW θ _ (Submodule.starProjection_apply_mem Wᗮ x))
  rw [h1, h2, zero_add]

private lemma rotCost_rotZ_eq {n : ℕ} (hn : 1 ≤ n) (p q : Fin n → E3) (W : Submodule ℝ E3)
    (hW : ∀ (θ : ℝ), ∀ w ∈ W, rotZ θ w ∈ W) (θ : ℝ) :
    rotCost W p q (rotZLin θ) =
      (∑ i : Fin n, (‖shifted W q i‖ ^ 2 + ‖shifted W p i‖ ^ 2 -
        2 * shifted W p i 2 * shifted W q i 2)) -
      2 * (sumC W p q * Real.cos θ + sumS W p q * Real.sin θ) := by
  let u : Fin n → E3 := fun i => (q i - centroid q) - rotZLin θ (p i - centroid p)
  let cvec : E3 := Wᗮ.starProjection (centroid q - rotZLin θ (centroid p))
  have hsum_u : ∑ i : Fin n, u i = 0 := by
    simp only [u, Finset.sum_sub_distrib, ← map_sum, sum_sub_centroid hn, map_zero, sub_self]
  have hshift_eq : ∀ i : Fin n, shifted W q i - rotZ θ (shifted W p i) = u i + cvec := by
    intro i
    have hq : shifted W q i = (q i - centroid q) + Wᗮ.starProjection (centroid q) := by
      unfold shifted
      have h : W.starProjection (centroid q) = centroid q - Wᗮ.starProjection (centroid q) :=
        eq_sub_of_add_eq (starProjection_add_orthogonal W (centroid q))
      rw [h]
      abel
    have hp : shifted W p i = (p i - centroid p) + Wᗮ.starProjection (centroid p) := by
      unfold shifted
      have h : W.starProjection (centroid p) = centroid p - Wᗮ.starProjection (centroid p) :=
        eq_sub_of_add_eq (starProjection_add_orthogonal W (centroid p))
      rw [h]
      abel
    rw [hq, hp, ← rotZLin_apply, map_add]
    simp only [rotZLin_apply]
    rw [← rotZ_comm_orthProj W hW θ]
    have hrot_sub : rotZ θ (p i - centroid p) = rotZ θ (p i) - rotZ θ (centroid p) :=
      (rotZLin θ).map_sub (p i) (centroid p)
    simp only [u, cvec, map_sub, rotZLin_apply, hrot_sub]
    abel
  have hrot : rotCost W p q (rotZLin θ) = ∑ i : Fin n, ‖shifted W q i - rotZ θ (shifted W p i)‖ ^ 2 := by
    simp_rw [hshift_eq, norm_add_sq_real]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hcross : ∑ i : Fin n, 2 * ⟪u i, cvec⟫ = 0 := by
      rw [← Finset.mul_sum, ← sum_inner, hsum_u, inner_zero_left, mul_zero]
    rw [hcross, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rfl
  rw [hrot]
  have hterm : ∀ i : Fin n, ‖shifted W q i - rotZ θ (shifted W p i)‖ ^ 2 =
      (‖shifted W q i‖ ^ 2 + ‖shifted W p i‖ ^ 2 - 2 * shifted W p i 2 * shifted W q i 2) -
      2 * ((shifted W p i 0 * shifted W q i 0 + shifted W p i 1 * shifted W q i 1) * Real.cos θ +
           (shifted W p i 0 * shifted W q i 1 - shifted W p i 1 * shifted W q i 0) * Real.sin θ) := by
    intro i
    rw [norm_sub_sq_real, rotZ_norm_sq]
    have hinner : ⟪shifted W q i, rotZ θ (shifted W p i)⟫ =
        (shifted W p i 0 * shifted W q i 0 + shifted W p i 1 * shifted W q i 1) * Real.cos θ +
        (shifted W p i 0 * shifted W q i 1 - shifted W p i 1 * shifted W q i 0) * Real.sin θ +
        shifted W p i 2 * shifted W q i 2 := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_three, rotZ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [hinner]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.sum_mul]
  rfl

private lemma cos_sin_max_iff (C S θ : ℝ) :
    (∀ θ' : ℝ, C * Real.cos θ' + S * Real.sin θ' ≤ C * Real.cos θ + S * Real.sin θ) ↔
      ((C, S) ≠ (0, 0) →
        ∃ k : ℤ, θ = Complex.arg ((C : ℂ) + (S : ℂ) * Complex.I) + (k : ℝ) * (2 * Real.pi)) := by
  by_cases hCS : (C, S) = (0, 0)
  · have hC : C = 0 := congrArg Prod.fst hCS
    have hS : S = 0 := congrArg Prod.snd hCS
    simp [hC, hS]
  · let z : ℂ := (C : ℂ) + (S : ℂ) * Complex.I
    have hz : z ≠ 0 := by
      intro h0
      apply hCS
      have hre : z.re = 0 := by rw [h0]; simp
      have him : z.im = 0 := by rw [h0]; simp
      simp [z] at hre him
      exact Prod.ext hre him
    have hz_norm : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hre : z.re = C := by simp [z]
    have him : z.im = S := by simp [z]
    have htrig : ∀ α : ℝ, C * Real.cos α + S * Real.sin α = ‖z‖ * Real.cos (α - z.arg) := by
      intro α
      have hcos : Real.cos z.arg = C / ‖z‖ := by
        rw [Complex.cos_arg hz, hre]
      have hsin : Real.sin z.arg = S / ‖z‖ := by
        rw [Complex.sin_arg, him]
      rw [Real.cos_sub, hcos, hsin]
      have hnz : ‖z‖ ≠ 0 := ne_of_gt hz_norm
      field_simp
    simp_rw [htrig]
    constructor
    · intro hmax _
      have hge1 : 1 ≤ Real.cos (θ - z.arg) := by
        have h := hmax z.arg
        rw [sub_self, Real.cos_zero, mul_one] at h
        exact (mul_le_mul_iff_right₀ hz_norm).mp (by simpa [mul_one] using h)
      have heq1 : Real.cos (θ - z.arg) = 1 := le_antisymm (Real.cos_le_one _) hge1
      rw [Real.cos_eq_one_iff] at heq1
      rcases heq1 with ⟨k, hk⟩
      exact ⟨k, by linarith⟩
    · intro h θ'
      rcases h hCS with ⟨k, hk⟩
      have h1 : Real.cos (θ - z.arg) = 1 := by
        rw [hk, add_sub_cancel_left, Real.cos_eq_one_iff]
        exact ⟨k, rfl⟩
      rw [h1, mul_one]
      exact mul_le_of_le_one_right (le_of_lt hz_norm) (Real.cos_le_one _)

lemma main_proof : type_of% @OMA.S_mo_220367.main := by
  refine ⟨part1, ?_⟩
  intro n hn p q W hW θ v hv
  let G : Set (E3 →ₗ[ℝ] E3) := Set.range rotZLin
  have h1 := part1 n hn p q G W (rotZLin θ) ⟨θ, rfl⟩ v hv
  have h_lhs : (∀ θ' : ℝ, ∀ v' ∈ W, cost p q (rotZ θ) v ≤ cost p q (rotZ θ') v') ↔
      (∀ R' ∈ G, ∀ v' ∈ W, cost p q (rotZLin θ) v ≤ cost p q R' v') := by
    constructor
    · rintro h _ ⟨θ', rfl⟩ v' hv'
      exact h θ' v' hv'
    · intro h θ' v' hv'
      exact h (rotZLin θ') ⟨θ', rfl⟩ v' hv'
  rw [h_lhs, h1]
  have h_rot : (∀ R' ∈ G, rotCost W p q (rotZLin θ) ≤ rotCost W p q R') ↔
      ((sumC W p q, sumS W p q) ≠ (0, 0) →
        ∃ k : ℤ, θ = Complex.arg ((sumC W p q : ℂ) + (sumS W p q : ℂ) * Complex.I) +
          (k : ℝ) * (2 * Real.pi)) := by
    rw [← cos_sin_max_iff (sumC W p q) (sumS W p q) θ]
    constructor
    · intro h θ'
      have hle := h (rotZLin θ') ⟨θ', rfl⟩
      rw [rotCost_rotZ_eq hn p q W hW θ, rotCost_rotZ_eq hn p q W hW θ'] at hle
      linarith
    · rintro h _ ⟨θ', rfl⟩
      rw [rotCost_rotZ_eq hn p q W hW θ, rotCost_rotZ_eq hn p q W hW θ']
      linarith [h θ']
  exact and_congr_right fun _ => h_rot

end OMA.P_mo_220367

theorem OMA.solution : type_of% @OMA.S_mo_220367.main := OMA.P_mo_220367.main_proof
