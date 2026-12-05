import OMAStatements.S_mo_151376

open Matrix OMA.S_mo_151376
open scoped Matrix.Norms.Frobenius

namespace OMA.CovExample

abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ
abbrev C := modelCovariances (0 : Matrix (Fin 4) (Fin 1) ℝ)

noncomputable def a : Mat :=
  !![4, 1/2, 1/4, 1/4; 1/2, 4, 1/4, 1/4; 1/4, 1/4, 1, 1/8; 1/4, 1/4, 1/8, 1]

noncomputable def s : Mat :=
  !![4, 33/64, 15/64, 15/64; 33/64, 4, 15/64, 15/64;
    15/64, 15/64, 1, 3/16; 15/64, 15/64, 3/16, 1]

noncomputable def p : Fin 4 → ℝ := ![2,2,1,1]

lemma ray_mem (t : ℝ) (ht : 0 < t) : t • a ∈ C := by
  let u : Fin 4 → ℝ := fun i => Real.sqrt t * p i
  have hu (i : Fin 4) (j : Fin 4) : u i * u j = t * (p i * p j) := by
    dsimp [u]
    calc
      Real.sqrt t * p i * (Real.sqrt t * p j) = (Real.sqrt t * Real.sqrt t) * (p i * p j) := by ring
      _ = _ := by rw [Real.mul_self_sqrt ht.le]
  have hm : t • a = (7/8 : ℝ) • diagonal (fun i => u i ^ 2) +
      (1/8 : ℝ) • vecMulVec u u := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [a, p, vecMulVec_apply, diagonal_apply, pow_two, hu] <;> ring
  refine ⟨?_, u, 1/8, 0, ?_⟩
  · rw [hm]
    have hd : (diagonal (fun i => u i ^ 2)).PosDef := by
      apply PosDef.diagonal
      intro i
      rw [pow_two, hu]
      fin_cases i <;> norm_num [p] <;> positivity
    have hv : (vecMulVec u u).PosSemidef := by
      simpa using posSemidef_vecMulVec_self_star u
    exact (hd.smul (by norm_num : (0:ℝ) < 7/8)).add_posSemidef
      (hv.smul (by norm_num : (0:ℝ) ≤ 1/8))
  · rw [hm]
    norm_num

lemma a_mem : a ∈ C := by simpa using ray_mem 1 one_pos

noncomputable def y : Matrix (Fin 10) (Fin 4) ℝ :=
  !![Real.sqrt 193, 0, 0, 0; 0, Real.sqrt 193, 0, 0;
    0, 0, Real.sqrt 22, 0; 0, 0, 0, Real.sqrt 22;
    Real.sqrt 33, Real.sqrt 33, 0, 0; 0, 0, Real.sqrt 12, Real.sqrt 12;
    Real.sqrt 15, 0, Real.sqrt 15, 0; Real.sqrt 15, 0, 0, Real.sqrt 15;
    0, Real.sqrt 15, Real.sqrt 15, 0; 0, Real.sqrt 15, 0, Real.sqrt 15]

noncomputable def x : Matrix (Fin 10) (Fin 4) ℝ := Real.sqrt (10/64) • y

lemma gram : (10 : ℝ)⁻¹ • (x.transpose * x) = s := by
  have hs (r : ℝ) (hr : 0 ≤ r) := Real.mul_self_sqrt hr
  have hy : (1/64 : ℝ) • (y.transpose * y) = s := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [y, s, Matrix.mul_apply, Fin.sum_univ_succ, hs 193 (by norm_num),
        hs 22 (by norm_num), hs 33 (by norm_num), hs 12 (by norm_num), hs 15 (by norm_num)]
  rw [x, transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul (Real.sqrt (10/64)), hs (10/64) (by norm_num), smul_smul]
  convert hy using 2 <;> norm_num

noncomputable def form (u : Fin 4 → ℝ) (r : ℝ) : Mat :=
  Matrix.of fun i j => if i = j then u i ^ 2 else r * u i * u j

lemma form_eq (u : Fin 4 → ℝ) (r : ℝ) :
    (1-r) • diagonal (fun i => u i ^ 2) + r • vecMulVec u u = form u r := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [form, vecMulVec_apply]
    ring
  · simp [form, vecMulVec_apply, h, mul_assoc]

lemma sum4 (f : Fin 4 → ℝ) : ∑ i, f i = f 0 + (f 1 + (f 2 + f 3)) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

lemma corr_bound {u : Fin 4 → ℝ} {r : ℝ} (h : (form u r).PosDef) : |r| ≤ 1 := by
  have h0 : u 0 ≠ 0 := by
    have hp : 0 < form u r 0 0 := h.diag_pos
    simp [form] at hp
    exact fun e => by simp [e] at hp
  have h1 : u 1 ≠ 0 := by
    have hp : 0 < form u r 1 1 := h.diag_pos
    simp [form] at hp
    exact fun e => by simp [e] at hp
  have test (e : ℝ) : 0 < (u 0)^2 * (u 1)^2 * (1 + e^2 + 2 * e * r) := by
    let v : Fin 4 → ℝ := ![u 1, e * u 0, 0, 0]
    have hv : v ≠ 0 := fun he => h1 (congr_fun he 0)
    have he : star v ⬝ᵥ (form u r).mulVec v =
        (u 0)^2 * (u 1)^2 * (1 + e^2 + 2 * e * r) := by
      simp only [Matrix.mulVec, dotProduct, sum4]
      norm_num [v, form, Pi.star_apply, cons_val_two, cons_val_three, vecHead, vecTail, Fin.ext_iff]
      ring
    have hh := h.dotProduct_mulVec_pos hv
    rw [he] at hh
    exact hh
  have hp : 0 < (u 0)^2 * (u 1)^2 := mul_pos (sq_pos_of_ne_zero h0) (sq_pos_of_ne_zero h1)
  have hp1 := (mul_pos_iff_of_pos_left hp).mp (test 1)
  have hm1 := (mul_pos_iff_of_pos_left hp).mp (test (-1))
  rw [abs_le]
  constructor <;> linarith

lemma abs_closer (z w : ℝ) (hz : 0 ≤ z) : (z - |w|)^2 ≤ (z-w)^2 := by
  by_cases hw : 0 ≤ w
  · rw [abs_of_nonneg hw]
  · rw [abs_of_nonpos (le_of_not_ge hw)]
    nlinarith only [mul_nonneg hz (neg_nonneg.mpr (le_of_not_ge hw))]

lemma frob_sq (b : Mat) : ‖b‖ ^ (2 : ℕ) = ∑ i, ∑ j, b i j ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · simp [Real.norm_eq_abs, sq_abs]
  · positivity

lemma nonneg_s (i j : Fin 4) : 0 ≤ s i j := by
  fin_cases i <;> fin_cases j <;> norm_num [s]

lemma abs_form_closer (u : Fin 4 → ℝ) (r : ℝ) :
    ‖s - form (fun i => |u i|) |r|‖ ^ (2:ℕ) ≤ ‖s - form u r‖ ^ (2:ℕ) := by
  rw [frob_sq, frob_sq]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  by_cases h : i = j
  · simp [form, h, sq_abs]
  · simpa [form, h, abs_mul] using abs_closer (s i j) (r * u i * u j) (nonneg_s i j)

lemma diag_bound (u p : ℝ) (hu : 0 ≤ u) (hp : 1 ≤ p) :
    (u - p)^2 ≤ (p^2 - u^2)^2 := by
  have h : 0 ≤ (u + p - 1) * (u + p + 1) := mul_nonneg (by linarith) (by linarith)
  nlinarith only [mul_nonneg (sq_nonneg (u-p)) h]

noncomputable def q (d₀ d₁ d₂ d₃ : ℝ) : ℝ :=
  d₀*d₁ - (d₀+d₁)*(d₂+d₃) + 4*d₂*d₃

lemma q_bound (d₀ d₁ d₂ d₃ : ℝ) : q d₀ d₁ d₂ d₃ ≤ 3*(d₀^2+d₁^2+d₂^2+d₃^2) := by
  unfold q
  nlinarith only [sq_nonneg (d₀-d₁), sq_nonneg (d₀+d₂), sq_nonneg (d₀+d₃),
    sq_nonneg (d₁+d₂), sq_nonneg (d₁+d₃), sq_nonneg (d₂-d₃), sq_nonneg d₀, sq_nonneg d₁]

lemma frob_expand (u : Fin 4 → ℝ) (r : ℝ) :
    ‖s - form u r‖ ^ (2:ℕ) - ‖s-a‖ ^ (2:ℕ) =
      ‖a - form u r‖ ^ (2:ℕ) - r / 16 * q (u 0-2) (u 1-2) (u 2-1) (u 3-1) := by
  simp only [frob_sq, sum4, Matrix.sub_apply]
  norm_num [s, a, form, q, cons_val_two, cons_val_three, vecHead, vecTail, Fin.ext_iff]
  ring

lemma frob_diag (u : Fin 4 → ℝ) (r : ℝ) :
    (4-u 0^2)^2 + (4-u 1^2)^2 + (1-u 2^2)^2 + (1-u 3^2)^2 ≤
      ‖a - form u r‖ ^ (2:ℕ) := by
  simp only [frob_sq, sum4, Matrix.sub_apply]
  norm_num [a, form, cons_val_two, cons_val_three, vecHead, vecTail, Fin.ext_iff]
  nlinarith only [sq_nonneg (1/2-r*u 0*u 1), sq_nonneg (1/2-r*u 1*u 0),
    sq_nonneg (1/4-r*u 0*u 2), sq_nonneg (1/4-r*u 0*u 3), sq_nonneg (1/4-r*u 1*u 2),
    sq_nonneg (1/4-r*u 1*u 3), sq_nonneg (1/4-r*u 2*u 0), sq_nonneg (1/4-r*u 2*u 1),
    sq_nonneg (1/4-r*u 3*u 0), sq_nonneg (1/4-r*u 3*u 1), sq_nonneg (1/8-r*u 2*u 3),
    sq_nonneg (1/8-r*u 3*u 2)]

lemma frob_positive (u : Fin 4 → ℝ) (r : ℝ) (hu : ∀ i, 0 ≤ u i) (hr : 0 ≤ r)
    (hr1 : r ≤ 1) : ‖s-a‖ ^ (2:ℕ) ≤ ‖s-form u r‖ ^ (2:ℕ) := by
  let z := (u 0-2)^2 + (u 1-2)^2 + (u 2-1)^2 + (u 3-1)^2
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hq : q (u 0-2) (u 1-2) (u 2-1) (u 3-1) ≤ 3*z := q_bound ..
  have hb : r/16 * q (u 0-2) (u 1-2) (u 2-1) (u 3-1) ≤ z := calc
    _ ≤ r/16 * (3*z) := mul_le_mul_of_nonneg_left hq (by positivity)
    _ ≤ 1/16 * (3*z) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ z := by linarith
  have hd : z ≤ (4-u 0^2)^2 + (4-u 1^2)^2 + (1-u 2^2)^2 + (1-u 3^2)^2 := by
    dsimp [z]
    have h0 := diag_bound (u 0) 2 (hu 0) (by norm_num)
    have h1 := diag_bound (u 1) 2 (hu 1) (by norm_num)
    have h2 := diag_bound (u 2) 1 (hu 2) (by norm_num)
    have h3 := diag_bound (u 3) 1 (hu 3) (by norm_num)
    norm_num at h0 h1 h2 h3
    linarith only [h0,h1,h2,h3]
  linarith only [frob_expand u r, hb, hd, frob_diag u r]

lemma frob_min : IsMinOn (fun b => ‖s - b‖ ^ (2 : ℕ)) C a := by
  intro b hb
  obtain ⟨hp, u, r, t, he⟩ := hb
  have he' : b = form u r := by
    simpa [form_eq] using he
  rw [he'] at hp ⊢
  exact (frob_positive (fun i => |u i|) |r| (fun _ => abs_nonneg _) (abs_nonneg _)
    (corr_bound hp)).trans (abs_form_closer u r)

noncomputable def ai : Mat :=
  !![20/77, -2/77, -4/77, -4/77; -2/77, 20/77, -4/77, -4/77;
    -4/77, -4/77, 80/77, -8/77; -4/77, -4/77, -8/77, 80/77]

lemma a_inverse : a⁻¹ = ai := by
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [a, ai, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

noncomputable def t : ℝ := 4919/4928

lemma t_pos : 0 < t := by norm_num [t]

lemma trace_a : (a⁻¹ * s).trace = 4 * t := by
  rw [a_inverse]
  norm_num [t, a, ai, s, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_succ]

lemma trace_x (b : Mat) : ((x * b⁻¹) * x.transpose).trace = 10 * (b⁻¹ * s).trace := by
  have hg : x.transpose * x = (10 : ℝ) • s := by
    rw [← gram, smul_smul]
    norm_num
  rw [Matrix.trace_mul_cycle, hg, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    Matrix.trace_mul_comm s]

lemma better : logLikelihood x a < logLikelihood x (t • a) := by
  have ht : t ≠ 0 := t_pos.ne'
  have ht1 : t ≠ 1 := by norm_num [t]
  have hpa : a.PosDef := a_mem.1
  have had : IsUnit a.det := isUnit_iff_ne_zero.mpr hpa.det_pos.ne'
  have hlog := Real.log_lt_sub_one_of_pos t_pos ht1
  let := invertibleOfNonzero ht
  have hh : ((t • a)⁻¹ * s).trace = 4 := by
    rw [Matrix.inv_smul _ _ had, invOf_eq_inv, Matrix.smul_mul, Matrix.trace_smul, trace_a, smul_eq_mul]
    norm_num [t]
  simp only [logLikelihood, trace_x, trace_a, hh, Matrix.det_smul, Fintype.card_fin,
    Real.log_mul (pow_ne_zero 4 ht) had.ne_zero, Real.log_pow, Nat.cast_ofNat]
  linarith only [hlog]

end OMA.CovExample

open OMA.CovExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_151376.main) := by
  intro h
  have he := h 10 4 1 x 0 (by norm_num)
  dsimp only at he
  simp only [Nat.cast_ofNat] at he
  rw [CovExample.gram] at he
  have hr : a ∈ {b | b ∈ C ∧ IsMinOn (fun b => ‖s - b‖ ^ (2 : ℕ)) C b} :=
    ⟨a_mem, frob_min⟩
  rw [← he] at hr
  exact (not_lt_of_ge (hr.2 (ray_mem t t_pos))) better
