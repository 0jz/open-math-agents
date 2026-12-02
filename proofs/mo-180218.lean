import OMAStatements.S_mo_180218

open Finset Set Filter MeasureTheory Metric
open scoped BigOperators ENNReal
namespace OMA.S_mo_180218

noncomputable def unitExp (x : ℝ) : ℂ := Complex.exp (Complex.ofReal (2 * Real.pi * x) * Complex.I)
noncomputable def chord (x : ℝ) : ℝ := ‖unitExp x - 1‖

lemma unitExp_add (x y : ℝ) : unitExp (x+y) = unitExp x * unitExp y := by
  simp only [unitExp, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
  congr 2
  ring

lemma unitExp_nat (x : ℝ) (n : ℕ) : unitExp ((n : ℝ)*x) = unitExp x ^ n := by
  induction n with
  | zero => simp [unitExp]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, unitExp_add, ih, pow_succ]

lemma unitExp_int (n : ℤ) : unitExp (n : ℝ) = 1 := by
  have h : Complex.ofReal (2 * Real.pi * (n : ℝ)) * Complex.I =
      (n : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [unitExp, h, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]

lemma unitExp_primitive (r : ℚ) : IsPrimitiveRoot (unitExp (r : ℝ)) r.den := by
  have h : Complex.ofReal (2 * Real.pi * (r : ℝ)) * Complex.I =
      2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) := by push_cast; ring
  simpa only [unitExp, h] using Complex.isPrimitiveRoot_exp_rat r

lemma chord_formula (x : ℝ) : chord x = 2 * |Real.sin (Real.pi * x)| := by
  have h (y : ℝ) : ‖Complex.exp (Complex.ofReal y * Complex.I)‖ = 1 := by simp [Complex.norm_exp]
  have h' : unitExp x - 1 = Complex.exp (Complex.ofReal (Real.pi * x) * Complex.I) *
      (Complex.exp (Complex.ofReal (Real.pi * x) * Complex.I) -
       Complex.exp (-(Complex.ofReal (Real.pi * x) * Complex.I))) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    congr 2
    simp only [unitExp]
    push_cast
    ring
  rw [chord, h', norm_mul, h, one_mul]
  have he : Complex.exp (Complex.ofReal (Real.pi * x) * Complex.I) -
       Complex.exp (-(Complex.ofReal (Real.pi * x) * Complex.I)) =
       Complex.ofReal (Real.sin (Real.pi * x)) * (2 * Complex.I) := by
    rw [Complex.ofReal_sin, Complex.sin, neg_mul]
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [he, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I]
  norm_num [mul_comm]

lemma chord_lipschitz (x y : ℝ) : |chord x-chord y| ≤ 8*|x-y| := by
  rw [chord_formula, chord_formula, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  calc
    _ ≤ 2 * |Real.sin (Real.pi*x) - Real.sin (Real.pi*y)| := mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub _ _) (by norm_num)
    _ ≤ 2 * |Real.pi*x - Real.pi*y| := mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le _ _) (by norm_num)
    _ ≤ _ := by rw [← mul_sub, abs_mul, abs_of_nonneg Real.pi_nonneg]; nlinarith [Real.pi_le_four, abs_nonneg (x-y)]

lemma chord_reflect (x : ℝ) : chord (1-x) = chord x := by
  rw [chord_formula, chord_formula, show Real.pi*(1-x) = Real.pi-Real.pi*x by ring, Real.sin_pi_sub]

lemma chord_lower_left (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1/2) : 4*x ≤ chord x := by
  have h := Real.le_sin_mul (x := 2*x) (by linarith) (by linarith)
  rw [show Real.pi / 2 * (2*x) = Real.pi*x by ring] at h
  rw [chord_formula]
  linarith [le_abs_self (Real.sin (Real.pi*x))]

lemma chord_lower (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) : 4*min x (1-x) ≤ chord x := by
  by_cases H : x ≤ 1/2
  · rw [min_eq_left (by linarith)]
    exact chord_lower_left x hx H
  · rw [min_eq_right (by linarith), ← chord_reflect x]
    exact chord_lower_left (1-x) (by linarith) (by linarith)

lemma chord_middle_left {x : ℝ} (hx : 1/4 ≤ x) (hx' : x ≤ 1/2) : 4/3 ≤ chord x := by
  have hp := Real.pi_pos
  have h := Real.sin_le_sin_of_le_of_le_pi_div_two (x := Real.pi / 4) (y := Real.pi*x)
      (by linarith) (by nlinarith) (by nlinarith)
  rw [Real.sin_pi_div_four] at h
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs' := Real.sqrt_nonneg 2
  have ht : (4/3 : ℝ) ≤ Real.sqrt 2 := by nlinarith [sq_nonneg (Real.sqrt 2 - 4/3)]
  rw [chord_formula]
  linarith [le_abs_self (Real.sin (Real.pi*x))]

lemma chord_middle {x : ℝ} (hx : 1/4 ≤ x) (hx' : x ≤ 3/4) : 4/3 ≤ chord x := by
  by_cases h : x ≤ 1/2
  · exact chord_middle_left hx h
  · rw [← chord_reflect x]
    exact chord_middle_left (by linarith) (by linarith)

lemma primitive_prod_norm {ζ z : ℂ} {q : ℕ} (hq : 0 < q) (hz : IsPrimitiveRoot ζ q) :
    (∏ i ∈ Finset.range q, ‖z * ζ^i - 1‖) = ‖z^q - 1‖ := by
  classical
  have h := hz.pow_sub_pow_eq_prod_sub_mul 1 z hq
  have hi : (Finset.range q).image (fun i => ζ^i) = Polynomial.nthRootsFinset q (1 : ℂ) := by
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
      apply (Polynomial.mem_nthRootsFinset hq 1).2
      rw [← pow_mul, mul_comm i q, pow_mul, hz.pow_eq_one, one_pow]
    · rw [hz.card_nthRootsFinset, Finset.card_image_of_injOn, Finset.card_range]
      intro i hi j hj he
      exact hz.pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) he
  rw [← hi, Finset.prod_image] at h
  · calc
      _ = ∏ i ∈ Finset.range q, ‖1 - ζ^i * z‖ := by
        apply Finset.prod_congr rfl
        intro i _
        rw [norm_sub_rev, mul_comm]
      _ = _ := by rw [← norm_prod, ← h, one_pow, norm_sub_rev]
  · intro i hi j hj he
    exact hz.pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) he

lemma rational_prod (r : ℚ) (z : ℝ) :
    (∏ i ∈ Finset.range r.den, chord ((i : ℝ)*(r : ℝ)+z)) = chord ((r.den : ℝ)*z) := by
  simp only [chord, add_comm _ z, unitExp_add, unitExp_nat]
  exact primitive_prod_norm r.den_pos (unitExp_primitive r)

lemma log_perturb {a b e : ℝ} (ha : 0 < a) (h0 : 0 ≤ e) (he : e ≤ a/2) (h : a-e ≤ b) :
    Real.log a - 2*(e/a) ≤ Real.log b := by
  have hb : 0 < b := by linarith
  have Hab := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne', div_sub_one hb.ne'] at Hab
  have H := calc
    (a-b)/b ≤ e/b := div_le_div_of_nonneg_right (by linarith) hb.le
    _ ≤ e/(a/2) := div_le_div_of_nonneg_left h0 (by positivity) (by linarith)
    _ = 2*(e/a) := by ring
  linarith

lemma rat_grid (r : ℚ) (z t : ℝ) (m : ℤ) (ht : (r.den : ℝ)*z = m+t) :
    ∃ f : ℕ → ℕ, (Finset.range r.den).image f = Finset.range r.den ∧ Set.InjOn f (Finset.range r.den : Set ℕ) ∧
      ∀ i : ℕ, unitExp ((i : ℝ)*(r : ℝ)+z) = unitExp (((f i : ℝ)+t)/r.den) := by
  classical
  have hq : 0 < (r.den : ℤ) := by exact_mod_cast r.den_pos
  have hqr : 0 < (r.den : ℝ) := by exact_mod_cast r.den_pos
  let v (i : ℕ) : ℤ := i*r.num+m
  let f (i : ℕ) : ℕ := ((v i) % (r.den : ℤ)).toNat
  have hf (i : ℕ) : (f i : ℤ) = v i % (r.den : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hq.ne')
  have hb (i : ℕ) : f i < r.den := by exact_mod_cast (hf i ▸ Int.emod_lt_of_pos (v i) hq : (f i : ℤ) < r.den)
  have he (i : ℕ) : (i : ℝ)*(r : ℝ)+z = ((f i : ℝ)+t)/r.den + ((v i / (r.den : ℤ) : ℤ) : ℝ) := by
    have hh : (f i : ℤ) + (r.den : ℤ) * (v i / (r.den : ℤ)) = v i := by rw [hf]; exact Int.emod_add_mul_ediv _ _
    have H := congrArg (fun x : ℤ => (x : ℝ)) hh
    change (((f i : ℤ) + (r.den : ℤ) * (v i / (r.den : ℤ)) : ℤ) : ℝ) = ((i*r.num+m : ℤ) : ℝ) at H
    push_cast at H
    rw [Rat.cast_def]
    field_simp
    nlinarith only [H, ht]
  have hp (i : ℕ) : unitExp ((i : ℝ)*(r : ℝ)+z) = unitExp (((f i : ℝ)+t)/r.den) := by
    rw [he, unitExp_add, unitExp_int, mul_one]
  have hi : Set.InjOn f (Finset.range r.den : Set ℕ) := by
    intro i hi j hj hij
    apply (unitExp_primitive r).pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
    have heq : unitExp ((i : ℝ)*(r : ℝ)+z) = unitExp ((j : ℝ)*(r : ℝ)+z) := by rw [hp, hp, hij]
    rw [unitExp_add, unitExp_add, unitExp_nat, unitExp_nat] at heq
    exact mul_right_cancel₀ (Complex.exp_ne_zero _) heq
  refine ⟨f, ?_, hi, hp⟩
  apply Finset.eq_of_subset_of_card_le
  · intro i hi'
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi'
    exact Finset.mem_range.mpr (hb j)
  · rw [Finset.card_image_of_injOn hi]

lemma harmonic_real (n : ℕ) : (harmonic n : ℝ) = ∑ i ∈ Finset.range n, ((i : ℝ)+1)⁻¹ := by simp [harmonic]

lemma grid_bounds (q : ℕ) (hq : 0 < q) (t : ℝ) (ht : 1/4 ≤ t) (ht' : t ≤ 3/4) :
    (∀ j ∈ Finset.range q, 1/(q : ℝ) ≤ chord (((j : ℝ)+t)/q)) ∧
    (∑ j ∈ Finset.range q, (chord (((j : ℝ)+t)/q))⁻¹) ≤ 2*(q : ℝ)*(1+Real.log q) := by
  have hQ : 0 < (q : ℝ) := by exact_mod_cast hq
  let g (j : ℕ) : ℝ := (j : ℝ)+1
  have hg (j : ℕ) : 1 ≤ g j := by dsimp [g]; exact le_add_of_nonneg_left (Nat.cast_nonneg j)
  have hL (j : ℕ) (hj : j ∈ Finset.range q) : min (g j) (g (q-1-j)) / q ≤ chord (((j : ℝ)+t)/q) := by
    have hj' : (j : ℝ)+1 ≤ q := by exact_mod_cast (Finset.mem_range.mp hj)
    have hr : g (q-1-j) = (q : ℝ)-j := by
      have he : q-1-j+1+j = q := by have := Finset.mem_range.mp hj; omega
      have he' := congrArg (fun n : ℕ => (n : ℝ)) he
      push_cast at he'
      dsimp [g]
      linarith
    rw [hr]
    apply le_trans _ (chord_lower _ (by positivity) ((div_le_iff₀ hQ).2 (by linarith)))
    have H : ∀ x y : ℝ, 4 * min x y = min (4*x) (4*y) := by
      intro x y
      rcases le_total x y with hh | hh
      · rw [min_eq_left hh, min_eq_left (by linarith : 4*x ≤ 4*y)]
      · rw [min_eq_right hh, min_eq_right (by linarith : 4*y ≤ 4*x)]
    rw [H, le_min_iff]
    constructor
    · rw [← mul_div_assoc]
      apply (div_le_div_iff_of_pos_right hQ).2
      linarith [min_le_left (g j) ((q : ℝ)-j), Nat.cast_nonneg (α := ℝ) j, show g j = (j : ℝ)+1 by rfl]
    · rw [show 1 - ((j : ℝ)+t)/q = ((q : ℝ)-j-t)/q by field_simp; ring, ← mul_div_assoc]
      apply (div_le_div_iff_of_pos_right hQ).2
      linarith [min_le_right (g j) ((q : ℝ)-j)]
  have hmin (j : ℕ) : 1 ≤ min (g j) (g (q-1-j)) := le_min (hg j) (hg _)
  refine ⟨fun j hj => ((div_le_div_iff_of_pos_right hQ).2 (hmin j)).trans (hL j hj), ?_⟩
  have hpoint (j : ℕ) (hj : j ∈ Finset.range q) :
      (chord (((j : ℝ)+t)/q))⁻¹ ≤ (q : ℝ)*((g j)⁻¹ + (g (q-1-j))⁻¹) := by
    refine (inv_anti₀ (div_pos (lt_of_lt_of_le zero_lt_one (hmin j)) hQ) (hL j hj)).trans ?_
    rw [inv_div, div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ hQ.le
    have H (i : ℕ) : 0 ≤ (g i)⁻¹ := inv_nonneg.mpr ((le_of_lt zero_lt_one).trans (hg i))
    rcases le_total (g j) (g (q-1-j)) with hh | hh
    · rw [min_eq_left hh]; exact le_add_of_nonneg_right (H _)
    · rw [min_eq_right hh]; exact le_add_of_nonneg_left (H _)
  calc
    _ ≤ ∑ j ∈ Finset.range q, (q : ℝ)*((g j)⁻¹ + (g (q-1-j))⁻¹) := Finset.sum_le_sum hpoint
    _ = 2*(q : ℝ)*(harmonic q : ℝ) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_range_reflect (fun j => (g j)⁻¹), harmonic_real]
      dsimp [g]
      ring
    _ ≤ _ := by gcongr; exact harmonic_le_one_add_log q

set_option maxHeartbeats 800000 in
lemma positive_block (r : ℚ) (θ z t e : ℝ) (m : ℤ)
    (ht : (r.den : ℝ)*z = m+t) (ht₁ : 1/4 ≤ t) (ht₂ : t ≤ 3/4)
    (he : 8*(r.den : ℝ)*|θ-(r : ℝ)| ≤ e) (he' : e ≤ 1/(2*(r.den : ℝ)))
    (he'' : 4*e*(r.den : ℝ)*(1+Real.log r.den) ≤ 1/8) :
    1/8 ≤ ∑ i ∈ Finset.range r.den, Real.log (chord ((i : ℝ)*θ+z)) := by
  classical
  obtain ⟨f,hf,hi,hφ⟩ := rat_grid r z t m ht
  have bounds := grid_bounds r.den r.den_pos t ht₁ ht₂
  let q := r.den
  let a (i : ℕ) := chord ((i : ℝ)*(r : ℝ)+z)
  let b (i : ℕ) := chord ((i : ℝ)*θ+z)
  let c (i : ℕ) := chord (((i : ℝ)+t)/r.den)
  have hp : 0 < (q : ℝ) := by dsimp [q]; exact_mod_cast r.den_pos
  have he0 : 0 ≤ e := le_trans (by positivity) he
  have ha (i : ℕ) : a i = c (f i) := by simp only [a,c,chord,hφ]
  have haq (i : ℕ) (h : i ∈ Finset.range q) : 1/(q : ℝ) ≤ a i := by
    rw [ha]
    apply bounds.1
    rw [← hf]
    exact Finset.mem_image.mpr ⟨i,h,rfl⟩
  have han (i : ℕ) (h : i ∈ Finset.range q) : 0 < a i := (one_div_pos.mpr hp).trans_le (haq i h)
  have hsum : (∑ i ∈ Finset.range q, (a i)⁻¹) ≤ 2*(q : ℝ)*(1+Real.log q) := by
    simp only [ha]
    change (∑ i ∈ Finset.range r.den, (c (f i))⁻¹) ≤ _
    rw [← Finset.sum_image (f := fun i => (c i)⁻¹) hi, hf]
    exact bounds.2
  have hlog : 1/4 ≤ ∑ i ∈ Finset.range q, Real.log (a i) := by
    rw [← Real.log_prod (fun i hi' => (han i hi').ne'), rational_prod r z]
    have H := Real.one_sub_inv_le_log_of_pos (x := 4/3) (by norm_num)
    have H' : 1/4 ≤ Real.log (4/3) := by norm_num at H ⊢; exact H
    apply H'.trans (Real.log_le_log (by norm_num) ?_)
    rw [ht, add_comm, chord, unitExp_add, unitExp_int, mul_one, ← chord]
    exact chord_middle ht₁ ht₂
  have hpr (i : ℕ) (h : i ∈ Finset.range q) : Real.log (a i) - (2*e)*(a i)⁻¹ ≤ Real.log (b i) := by
    rw [show (2*e)*(a i)⁻¹ = 2*(e/a i) by ring]
    apply log_perturb (han i h) he0
    · have H : 1/(2*(q : ℝ)) = (1/(q : ℝ))/2 := by ring
      calc
        _ ≤ 1/(2*(q : ℝ)) := he'
        _ = _ := H
        _ ≤ _ := div_le_div_of_nonneg_right (haq i h) (by norm_num)
    · have HL := chord_lipschitz ((i : ℝ)*(r : ℝ)+z) ((i : ℝ)*θ+z)
      change |a i-b i| ≤ _ at HL
      rw [show (i : ℝ)*(r : ℝ)+z-((i : ℝ)*θ+z) = (i : ℝ)*((r : ℝ)-θ) by ring,
        abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ i from Nat.cast_nonneg i), abs_sub_comm (r : ℝ) θ] at HL
      have hle : (i : ℝ) ≤ q := by exact_mod_cast (Finset.mem_range.mp h).le
      have H : a i-b i ≤ e := calc
        _ ≤ |a i-b i| := le_abs_self _
        _ ≤ _ := HL
        _ ≤ 8*((q : ℝ)*|θ-(r : ℝ)|) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle (abs_nonneg _)) (by norm_num)
        _ ≤ e := by rw [← mul_assoc]; exact he
      linarith
  have hs := Finset.sum_le_sum hpr
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hs
  have H := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2*e)
  change 1/8 ≤ ∑ i ∈ Finset.range q, Real.log (b i)
  linarith only [he'',hlog,hs,H]

lemma sum_blocks (f : ℕ → ℝ) (q M : ℕ) (h : ∀ j < M, (1/8 : ℝ) ≤ ∑ i ∈ Finset.range q, f (j*q+i)) :
    (M : ℝ)/8 ≤ ∑ i ∈ Finset.range (M*q), f i := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, Nat.cast_succ]
    have h₀ := ih (fun j hj => h j (by omega))
    have h₁ := h M (by omega)
    linarith

lemma shift_phase (θ z : ℝ) (r : ℚ) (j : ℕ) (m : ℤ)
    (hphase : 1/3 ≤ (r.den : ℝ)*z-m ∧ (r.den : ℝ)*z-m ≤ 2/3)
    (herr : (r.den : ℝ)*(j : ℝ)*(r.den : ℝ)*|θ-(r : ℝ)| ≤ 1/12) :
    ∃ m' : ℤ, ∃ t : ℝ, 1/4 ≤ t ∧ t ≤ 3/4 ∧ (r.den : ℝ)*((j : ℝ)*r.den*θ+z) = m'+t := by
  let q := r.den
  have hq : 0 < (q : ℝ) := by dsimp [q]; exact_mod_cast r.den_pos
  let t := (q : ℝ)*z-m + (q : ℝ)*(j : ℝ)*q*(θ-(r : ℝ))
  let m' := m+(q : ℤ)*(j : ℤ)*r.num
  have H : |(q : ℝ)*(j : ℝ)*q*(θ-(r : ℝ))| ≤ 1/12 := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact herr
  refine ⟨m', t, ?_,?_,?_⟩
  · dsimp [t]; linarith [(abs_le.mp H).1, hphase.1]
  · dsimp [t]; linarith [(abs_le.mp H).2, hphase.2]
  · dsimp [m',t,q]
    push_cast
    rw [Rat.cast_def]
    field_simp
    ring

lemma blocks_growth (θ φ : ℝ) (r : ℚ) (M : ℕ) (hM : 0 < M) (m : ℤ)
    (phase : 1/3 ≤ (r.den : ℝ)*φ-m ∧ (r.den : ℝ)*φ-m ≤ 2/3)
    (h1 : (r.den : ℝ)^2*(M : ℝ) * |θ-(r : ℝ)| ≤ 1/12)
    (h2 : 8*(r.den : ℝ)*|θ-(r : ℝ)| ≤ 1/(2*(r.den : ℝ)))
    (h3 : 32*(r.den : ℝ)^2 * |θ-(r : ℝ)| * (1+Real.log r.den) ≤ 1/8) :
    ∃ n : ℕ, n+1 = M*r.den ∧ (M : ℝ)/8 ≤ ergodicSum θ φ n := by
  let q := r.den
  let f (i : ℕ) := Real.log (chord ((i : ℝ)*θ+φ))
  have hsum := sum_blocks f q M (by
    intro j hj
    have hj' : (j : ℝ) ≤ M := by exact_mod_cast hj.le
    have hJ : (q : ℝ)*(j : ℝ)*q*|θ-(r : ℝ)| ≤ 1/12 := by
      calc
        _ = (q : ℝ)^2*(j : ℝ)*|θ-(r : ℝ)| := by ring
        _ ≤ (q : ℝ)^2*(M : ℝ)*|θ-(r : ℝ)| := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj' (sq_nonneg _)) (abs_nonneg _)
        _ ≤ _ := h1
    obtain ⟨a,t,ht,ht',he⟩ := shift_phase θ φ r j m phase hJ
    have H := positive_block r θ ((j : ℝ)*q*θ+φ) t (8*(q : ℝ)*|θ-(r : ℝ)|) a he ht ht' le_rfl h2 (by nlinarith only [h3])
    refine H.trans_eq (Finset.sum_congr rfl (fun i _ => ?_))
    dsimp [f]
    push_cast
    congr 2
    ring)
  have hp : 0 < M*q := Nat.mul_pos hM r.den_pos
  have hn : M*q-1+1 = M*q := by omega
  exact ⟨M*q-1,hn,by unfold ergodicSum; rw [hn]; exact hsum⟩

noncomputable def unitMeasure : Measure ℝ := volume.restrict (Set.Ico 0 1)
instance : IsFiniteMeasure unitMeasure := by unfold unitMeasure; infer_instance

noncomputable def ballUnion {ι : Type*} (s : Finset ι) (c r : ι → ℝ) : Set ℝ := ⋃ i ∈ s, ball (c i) (r i)
lemma mem_ballUnion {ι : Type*} {s : Finset ι} {c r : ι → ℝ} {x : ℝ} :
    x ∈ ballUnion s c r ↔ ∃ i ∈ s, dist x (c i) < r i := by simp [ballUnion, Metric.mem_ball]
lemma ball_fin (x r : ℝ) : volume (ball x r) ≠ ⊤ := by rw [Real.volume_ball]; exact ENNReal.ofReal_ne_top
lemma ballUnion_fin {ι : Type*} (s : Finset ι) (c r : ι → ℝ) : volume (ballUnion s c r) ≠ ⊤ := by
  apply measure_biUnion_ne_top s.finite_toSet
  intro i _
  exact ball_fin _ _
lemma ballUnion_meas {ι : Type*} (s : Finset ι) (c r : ι → ℝ) :
    MeasurableSet (ballUnion s c r) := s.finite_toSet.measurableSet_biUnion (fun _ _ => isOpen_ball.measurableSet)
lemma ballUnion_vol_le {ι : Type*} (s : Finset ι) (c : ι → ℝ) (r : ℝ) (hr : 0 ≤ r) :
    volume.real (ballUnion s c (fun _ => r)) ≤ (s.card : ℝ)*(2*r) := by
  unfold ballUnion
  refine (measureReal_biUnion_finset_le (μ := volume) s _).trans_eq ?_
  simp only [Real.volume_real_ball hr, Finset.sum_const, nsmul_eq_mul]
lemma ballUnion_vol {ι : Type*} (s : Finset ι) (c : ι → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 2*r ≤ dist (c i) (c j)) :
    volume.real (ballUnion s c (fun _ => r)) = (s.card : ℝ)*(2*r) := by
  unfold ballUnion
  rw [measureReal_biUnion_finset (fun i hi j hj hne => ?_) (fun _ _ => isOpen_ball.measurableSet) (fun _ _ => ball_fin _ _)]
  · simp only [Real.volume_real_ball hr, Finset.sum_const, nsmul_eq_mul]
  · apply Set.disjoint_left.mpr
    intro x hxi hxj
    have ha : dist (c i) x < r := by simpa only [dist_comm (c i) x] using (Metric.mem_ball.mp hxi)
    have hb : dist x (c j) < r := hxj
    linarith [h i hi j hj hne, dist_triangle (c i) x (c j)]

lemma volume_expand {ι : Type*} (s : Finset ι) (c r : ι → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hr : ∀ i ∈ s, 0 ≤ r i) :
    volume.real (ballUnion s c (fun i => r i+a)) ≤ volume.real (ballUnion s c r) + (s.card : ℝ)*(2*a) := by
  let A := ballUnion s c r
  let B := ballUnion s c (fun i => r i+a)
  let T i := ball (c i) (r i+a) \ ball (c i) (r i)
  have hT : ∀ i ∈ s, volume.real (T i) = 2*a := by
    intro i hi
    dsimp [T]
    rw [measureReal_sdiff (Metric.ball_subset_ball (le_add_of_nonneg_right ha))
      isOpen_ball.measurableSet (ball_fin _ _), Real.volume_real_ball (add_nonneg (hr i hi) ha), Real.volume_real_ball (hr i hi)]
    ring
  have hsub : B ⊆ A ∪ ⋃ i ∈ s, T i := by
    intro x hx
    by_cases h : x ∈ A
    · exact Or.inl h
    · right
      obtain ⟨i,hi,hxi⟩ := mem_ballUnion.mp hx
      exact mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨hi, hxi, fun hx' => h (mem_ballUnion.mpr ⟨i,hi,hx'⟩)⟩⟩
  have hh : volume (A ∪ ⋃ i ∈ s, T i) ≠ ⊤ := by
    apply measure_union_ne_top (ballUnion_fin s c r)
    exact measure_biUnion_ne_top s.finite_toSet (fun i _ => ne_top_of_le_ne_top (ball_fin (c i) (r i+a)) (measure_mono Set.sdiff_subset))
  calc
    _ ≤ volume.real (A ∪ ⋃ i ∈ s, T i) := measureReal_mono hsub hh
    _ ≤ volume.real A + volume.real (⋃ i ∈ s, T i) := measureReal_union_le _ _
    _ ≤ volume.real A + ∑ i ∈ s, volume.real (T i) := add_le_add le_rfl (measureReal_biUnion_finset_le s T)
    _ = _ := by rw [Finset.sum_congr rfl hT]; simp only [Finset.sum_const, nsmul_eq_mul]; rfl

lemma rat_separated {Q : ℕ} {a b : ℚ} (ha : a.den ≤ Q) (hb : b.den ≤ Q) (hne : a ≠ b) :
    1 / (Q : ℝ)^2 ≤ dist (a : ℝ) (b : ℝ) := by
  have hA : (0 : ℝ) < a.den := by exact_mod_cast a.den_pos
  have hB : (0 : ℝ) < b.den := by exact_mod_cast b.den_pos
  have hN : (a.num * (b.den : ℤ) - b.num * (a.den : ℤ)) ≠ 0 := by
    intro h
    apply hne
    have H := congrArg (fun z : ℤ => (z : ℚ)) h
    push_cast at H
    rw [← Rat.num_div_den a, ← Rat.num_div_den b]
    apply (div_eq_div_iff (by exact_mod_cast a.den_pos.ne') (by exact_mod_cast b.den_pos.ne')).2
    exact sub_eq_zero.mp H
  have hN' : (1 : ℤ) ≤ |a.num * (b.den : ℤ) - b.num * (a.den : ℤ)| := by
    rcases lt_or_gt_of_ne hN with h|h
    · rw [abs_of_neg h]; omega
    · rw [abs_of_pos h]; omega
  have hD : dist (a : ℝ) (b : ℝ) =
      |(a.num : ℝ)*(b.den : ℝ)-(b.num : ℝ)*(a.den : ℝ)| / ((a.den : ℝ)*(b.den : ℝ)) := by
    rw [Real.dist_eq, Rat.cast_def, Rat.cast_def, div_sub_div _ _ hA.ne' hB.ne', abs_div, abs_of_pos (mul_pos hA hB), mul_comm (a.den : ℝ) (b.num : ℝ)]
  rw [hD]
  calc
    _ ≤ 1 / ((a.den : ℝ)*(b.den : ℝ)) := by
      apply one_div_le_one_div_of_le (mul_pos hA hB)
      rw [pow_two]
      gcongr
    _ ≤ _ := by apply div_le_div_of_nonneg_right _ (by positivity); exact_mod_cast hN'

noncomputable def rationals (Q : ℕ) : Finset ℚ :=
  ((Finset.range (Q+1) ×ˢ Finset.range (Q+1)).image (fun i => (i.1 : ℚ) / (i.2 : ℚ))).filter
    (fun r => 0 < r ∧ r < 1 ∧ r.den ≤ Q ∧ Q < 32*r.den)
lemma rat_num_nonneg_le_den {r : ℚ} (h : 0 < r) (h' : r < 1) : 0 ≤ r.num ∧ r.num ≤ (r.den : ℤ) := by
  have hd : (0 : ℚ) < r.den := by exact_mod_cast r.den_pos
  have h1 : 0 < (r.num : ℚ)/(r.den : ℚ) := by simpa only [Rat.num_div_den] using h
  have h2 : (r.num : ℚ)/(r.den : ℚ) < 1 := by simpa only [Rat.num_div_den] using h'
  have J : 0 < (r.num : ℚ) := by simpa only [zero_mul] using (lt_div_iff₀ hd).1 h1
  have K : (r.num : ℚ) < r.den := by simpa only [one_mul] using (div_lt_iff₀ hd).1 h2
  exact ⟨by exact_mod_cast J.le, by exact_mod_cast K.le⟩
lemma mem_rationals {Q : ℕ} {r : ℚ} : r ∈ rationals Q ↔ 0 < r ∧ r < 1 ∧ r.den ≤ Q ∧ Q < 32*r.den := by
  classical
  rw [rationals, Finset.mem_filter]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  have h' := rat_num_nonneg_le_den h.1 h.2.1
  apply Finset.mem_image.mpr
  refine ⟨(r.num.toNat, r.den), ?_, ?_⟩
  · simp only [Finset.mem_product, Finset.mem_range]; omega
  · simp only
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h'.1, Rat.num_div_den]
lemma rationals_card (Q : ℕ) : (rationals Q).card ≤ (Q+1)^2 := by
  classical
  unfold rationals
  refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
  simp [pow_two]

set_option maxHeartbeats 800000 in
lemma rational_cover (Q : ℕ) (hQ : 32 ≤ Q) :
    1/4 ≤ volume.real (ballUnion (rationals Q) (fun r => (r : ℝ)) (fun _ => 64/(Q : ℝ)^2)) := by
  have hR : (32 : ℝ) ≤ Q := by exact_mod_cast hQ
  have h0 : 0 < (Q : ℝ) := by linarith
  let G := ballUnion (rationals Q) (fun r => (r : ℝ)) (fun _ => 64/(Q : ℝ)^2)
  let B (i : ℕ) := ballUnion (Finset.range (i+2)) (fun p => (p : ℝ)/(i+1)) (fun _ => 2/(((Q : ℝ)+1)*(i+1)))
  have hB (i : ℕ) : volume.real (B i) ≤ 8/((Q : ℝ)+1) := by
    have hh := ballUnion_vol_le (Finset.range (i+2)) (fun p => (p : ℝ)/(i+1)) (2/(((Q : ℝ)+1)*(i+1))) (by positivity)
    refine hh.trans ?_
    simp only [Finset.card_range, Nat.cast_add, Nat.cast_ofNat]
    have H : 0 < ((Q : ℝ)+1)*((i : ℝ)+1) := by positivity
    field_simp
    linarith [Nat.cast_nonneg (α := ℝ) i]
  let U := ⋃ i ∈ Finset.range (Q/32), B i
  have hU : volume.real U ≤ 1/4 := by
    apply (measureReal_biUnion_finset_le (μ := volume) _ B).trans
    apply (Finset.sum_le_sum (fun i _ => hB i)).trans
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have H : (↑(Q / 32) : ℝ) * 32 ≤ (Q : ℝ) := by exact_mod_cast (Nat.div_mul_le_self Q 32)
    field_simp
    linarith
  have sub : Set.Icc (1/4 : ℝ) (3/4) ⊆ G ∪ U := by
    intro x hx
    obtain ⟨r,he,hr⟩ := Real.exists_rat_abs_sub_le_and_den_le x (show 0 < Q by omega)
    have hd : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
    have hd1 : (1 : ℝ) ≤ r.den := by exact_mod_cast r.den_pos
    have H' : 1 / (((Q : ℝ)+1)*(r.den : ℝ)) < 1/4 := by
      apply (div_lt_iff₀ (by positivity)).mpr
      nlinarith [mul_nonneg (show 0 ≤ (Q : ℝ)+1 by positivity) (show 0 ≤ (r.den : ℝ)-1 by linarith)]
    have hI := abs_lt.mp (lt_of_le_of_lt he H')
    have hr0 : 0 < r := by exact_mod_cast (show (0 : ℝ) < r by linarith [hx.1, hI.2])
    have hr1 : r < 1 := by exact_mod_cast (show (r : ℝ) < 1 by linarith [hx.2, hI.1])
    by_cases Hden : Q < 32*r.den
    · left
      apply mem_ballUnion.mpr
      refine ⟨r, mem_rationals.mpr ⟨hr0,hr1,hr,Hden⟩, ?_⟩
      rw [Real.dist_eq]
      apply he.trans_lt
      have H2 : (Q : ℝ) < 32*(r.den : ℝ) := by exact_mod_cast Hden
      apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith [mul_pos h0 (sub_pos.mpr H2), mul_pos (show 0 < (Q : ℝ)+1 by positivity) hd]
    · right
      have hk : r.den-1 ∈ Finset.range (Q/32) := by
        apply Finset.mem_range.mpr
        have hh : r.den ≤ Q/32 := (Nat.le_div_iff_mul_le (by norm_num)).2 (by omega)
        have := r.den_pos
        omega
      refine mem_iUnion.2 ⟨r.den-1, mem_iUnion.2 ⟨hk, mem_ballUnion.mpr ?_⟩⟩
      have Hn := rat_num_nonneg_le_den hr0 hr1
      have hD : r.den-1+1 = r.den := by have := r.den_pos; omega
      refine ⟨r.num.toNat, Finset.mem_range.mpr (by omega), ?_⟩
      have hD' : ((r.den-1 : ℕ) : ℝ)+1 = (r.den : ℝ) := by exact_mod_cast hD
      rw [Real.dist_eq, hD', ← Int.cast_natCast, Int.toNat_of_nonneg Hn.1, ← Rat.cast_def]
      exact he.trans_lt (div_lt_div_of_pos_right (by norm_num) (by positivity))
  have hf : volume (G ∪ U) ≠ ⊤ := by
    apply measure_union_ne_top (ballUnion_fin _ _ _)
    exact measure_biUnion_ne_top (Finset.range (Q/32)).finite_toSet (fun _ _ => ballUnion_fin _ _ _)
  have hV := (measureReal_mono sub hf).trans (measureReal_union_le G U)
  norm_num at hV
  change 1/4 ≤ volume.real G
  linarith

lemma tail_measure {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    (E : ℕ → Set α) (hm : ∀ i, MeasurableSet (E i)) (d : ℝ≥0∞)
    (hd : ∀ N, d ≤ μ (⋃ j ≥ N, E j)) : d ≤ μ (⋂ N, ⋃ j ≥ N, E j) := by
  have hM (N : ℕ) : NullMeasurableSet (⋃ j ≥ N, E j) μ :=
    (MeasurableSet.iUnion (fun j => MeasurableSet.iUnion (fun _ => hm j))).nullMeasurableSet
  have hA : Antitone (fun N : ℕ => ⋃ j ≥ N, E j) := by
    intro a b h x hx
    simp only [Set.mem_iUnion] at hx ⊢
    obtain ⟨j,hj,hx⟩ := hx
    exact ⟨j,h.trans hj,hx⟩
  rw [hA.measure_iInter hM ⟨0, measure_ne_top μ _⟩]
  exact le_iInf hd

set_option maxHeartbeats 1000000 in
lemma greedy_tail (D : ℕ → Finset ℚ) (w R : ℕ → ℝ)
    (hw : ∀ i, 0 < w i) (hwr : ∀ i, w i ≤ R i)
    (cover : ∀ i, 1/4 ≤ volume.real (ballUnion (D i) (fun r => (r : ℝ)) (fun _ => R i)))
    (sep : ∀ i, ∀ x ∈ D i, ∀ y ∈ D i, x ≠ y → 2*w i ≤ dist (x : ℝ) (y : ℝ))
    (hb : ∀ i, ballUnion (D i) (fun r => (r : ℝ)) (fun _ => w i) ⊆ Set.Ico 0 1)
    (caps : ∀ N j, (((Finset.Ico N j).biUnion (fun i => (D i).image (fun r => (i,r)))).card : ℝ)*(4*R j) ≤ 1/16)
    (hdiv : ∀ N, ¬ Summable (fun i : ℕ => w (N+i)/(8*R (N+i)))) (N : ℕ) :
    1/16 ≤ volume.real (⋃ j ≥ N, ballUnion (D j) (fun r => (r : ℝ)) (fun _ => w j)) := by
  classical
  let E j := ballUnion (D j) (fun r => (r : ℝ)) (fun _ => w j)
  let U := ⋃ j ≥ N, E j
  change 1/16 ≤ volume.real U
  by_contra! H
  let P j := (Finset.Ico N j).biUnion (fun i => (D i).image (fun r => (i,r)))
  let O j := ballUnion (P j) (fun p => (p.2 : ℝ)) (fun p => w p.1)
  have p_mem (j : ℕ) (p : ℕ × ℚ) : p ∈ P j ↔ N ≤ p.1 ∧ p.1 < j ∧ p.2 ∈ D p.1 := by
    constructor
    · intro hp
      obtain ⟨i,hi,hp'⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hp'
      exact ⟨(Finset.mem_Ico.mp hi).1, (Finset.mem_Ico.mp hi).2, hr⟩
    · rintro ⟨h1,h2,h3⟩
      exact Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_Ico.mpr ⟨h1,h2⟩, Finset.mem_image.mpr ⟨p.2,h3,rfl⟩⟩
  have Eold {i j : ℕ} (hi : N ≤ i) (hj : i < j) : E i ⊆ O j := by
    intro x hx
    obtain ⟨r,hr,hx'⟩ := mem_ballUnion.mp hx
    exact mem_ballUnion.mpr ⟨(i,r), (p_mem j (i,r)).2 ⟨hi,hj,hr⟩, hx'⟩
  have OU (j : ℕ) : O j ⊆ U := by
    intro x hx
    obtain ⟨p,hp,hx'⟩ := mem_ballUnion.mp hx
    obtain ⟨hN,_,hr⟩ := (p_mem j p).1 hp
    exact mem_iUnion.mpr ⟨p.1, mem_iUnion.mpr ⟨hN,mem_ballUnion.mpr ⟨p.2,hr,hx'⟩⟩⟩
  have Usub : U ⊆ Set.Ico (0 : ℝ) 1 := by
    intro x hx
    obtain ⟨j,_,hx'⟩ := by simpa only [U, Set.mem_iUnion] using hx
    exact hb j hx'
  have Uf : volume U ≠ ⊤ := ne_top_of_le_ne_top (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top) (measure_mono Usub)
  let s (j : ℕ) : Finset ℚ := (D j).filter (fun (r : ℚ) => Disjoint (ball (r : ℝ) (w j)) (O j))
  let F j := ballUnion (s j) (fun r => (r : ℝ)) (fun _ => w j)
  have Fsub (j : ℕ) : F j ⊆ E j := fun _ hx => by
    obtain ⟨r,hr,hx'⟩ := mem_ballUnion.mp hx
    exact mem_ballUnion.mpr ⟨r,(Finset.mem_filter.mp hr).1,hx'⟩
  have Flarge (j : ℕ) : w j/(8*R j) ≤ volume.real (F j) := by
    let B := ballUnion (P j) (fun p => (p.2 : ℝ)) (fun p => w p.1+2*R j)
    let A := ballUnion (s j) (fun r => (r : ℝ)) (fun _ => R j)
    have Rpos : 0 < R j := (hw j).trans_le (hwr j)
    have sub : ballUnion (D j) (fun r => (r : ℝ)) (fun _ => R j) ⊆ A ∪ B := by
      intro x hx
      obtain ⟨r,hr,hx'⟩ := mem_ballUnion.mp hx
      by_cases hd : Disjoint (ball (r : ℝ) (w j)) (O j)
      · exact Or.inl (mem_ballUnion.mpr ⟨r, Finset.mem_filter.mpr ⟨hr,hd⟩,hx'⟩)
      · obtain ⟨y,hy,hy'⟩ := Set.not_disjoint_iff.mp hd
        obtain ⟨p,hp,hy''⟩ := mem_ballUnion.mp hy'
        right
        apply mem_ballUnion.mpr
        refine ⟨p,hp,?_⟩
        have h1 := dist_triangle x (r : ℝ) (p.2 : ℝ)
        have h2 := dist_triangle (r : ℝ) y (p.2 : ℝ)
        have h3 : dist (r : ℝ) y < w j := by simpa only [dist_comm (r : ℝ) y] using (Metric.mem_ball.mp hy)
        linarith [hwr j]
    have HB := (volume_expand (P j) (fun p => (p.2 : ℝ)) (fun p => w p.1) (2*R j) (by positivity) (fun p _ => (hw p.1).le)).trans
      (add_le_add (measureReal_mono (OU j) Uf) (by simpa only [show (2:ℝ)*(2*R j)=4*R j by ring] using caps N j))
    have HA := (cover j).trans ((measureReal_mono sub (measure_union_ne_top (ballUnion_fin _ _ _) (ballUnion_fin _ _ _))).trans (measureReal_union_le A B))
    have HA' : 1/8 ≤ ((s j).card : ℝ) * (2*R j) := by
      have H' := ballUnion_vol_le (s j) (fun r => (r : ℝ)) (R j) Rpos.le
      change volume.real A ≤ _ at H'
      change volume.real B ≤ _ at HB
      linarith
    rw [show volume.real (F j) = ((s j).card : ℝ)*(2*w j) from
      ballUnion_vol (s j) (fun r => (r : ℝ)) (w j) (hw j).le (fun x hx y hy hne => sep j x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hne)]
    apply (div_le_iff₀ (by positivity : 0 < 8*R j)).mpr
    have H' := mul_le_mul_of_nonneg_left HA' (hw j).le
    nlinarith only [H']
  have Fdis {i j : ℕ} (hi : N ≤ i) (hj : i < j) : Disjoint (F i) (F j) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨r,hr,hy'⟩ := mem_ballUnion.mp hy
    exact Set.disjoint_left.mp (Finset.mem_filter.mp hr).2 hy' (Eold hi hj (Fsub i hx))
  apply hdiv N
  apply summable_of_sum_range_le (c := 1) (fun i => div_nonneg (hw _).le (by linarith [hwr (N+i), hw (N+i)] : 0 ≤ 8*R (N+i)))
  intro k
  refine (Finset.sum_le_sum (fun i _ => Flarge (N+i))).trans ?_
  rw [← measureReal_biUnion_finset (f := fun i => F (N+i))
    (fun x _ y _ hxy => ?_) (fun _ _ => ballUnion_meas _ _ _) (fun _ _ => ballUnion_fin _ _ _)]
  · have hh : (⋃ i ∈ Finset.range k, F (N+i)) ⊆ Set.Ico 0 1 := by
      intro x hx
      obtain ⟨i,_,hx'⟩ := by simpa only [Set.mem_iUnion] using hx
      exact hb _ (Fsub _ hx')
    have H' := measureReal_mono (μ := volume) hh (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
    rw [Real.volume_real_Ico_of_le (by norm_num : (0:ℝ) ≤ 1), sub_zero] at H'
    exact H'
  · rcases lt_or_gt_of_ne hxy with h|h
    · exact Fdis (by omega) (by omega)
    · exact (Fdis (i := N+y) (j := N+x) (by omega) (by omega)).symm

def scaleQ (j : ℕ) : ℕ := 1024^(j+1)
noncomputable def width (K j : ℕ) : ℝ := 1/(10000*(K : ℝ)*((j : ℝ)+1)*(scaleQ j : ℝ)^2)
noncomputable def broad (j : ℕ) : ℝ := 64/(scaleQ j : ℝ)^2
noncomputable def approx (K j : ℕ) : Set ℝ := ballUnion (rationals (scaleQ j)) (fun r => (r : ℝ)) (fun _ => width K j)
noncomputable def infApprox (K : ℕ) : Set ℝ := ⋂ N, ⋃ j ≥ N, approx K j
lemma scaleQ_pos (j : ℕ) : 0 < scaleQ j := by unfold scaleQ; positivity
lemma scaleQ_ge (j : ℕ) : 1024 ≤ scaleQ j := by
  unfold scaleQ
  rw [pow_succ']
  have h : 0 < (1024 : ℕ)^j := by positivity
  omega
lemma width_pos {K j : ℕ} (hK : 0 < K) : 0 < width K j := by
  have hQ : 0 < (scaleQ j : ℝ) := by exact_mod_cast scaleQ_pos j
  unfold width
  positivity
lemma width_sep {K j : ℕ} (hK : 0 < K) : 2*width K j ≤ 1/(scaleQ j : ℝ)^2 := by
  have hQ : 0 < (scaleQ j : ℝ) := by exact_mod_cast scaleQ_pos j
  have h1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have h2 : (1 : ℝ) ≤ (j : ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg j)
  have h3 : (1 : ℝ) ≤ (K : ℝ)*((j : ℝ)+1) := by
    simpa only [one_mul] using mul_le_mul h1 h2 (by norm_num) (by positivity)
  unfold width
  have hh : (0 : ℝ) < 10000*(K : ℝ)*((j : ℝ)+1)*(scaleQ j : ℝ)^2 := by positivity
  rw [← mul_div_assoc, mul_one]
  apply (div_le_div_iff₀ hh (by positivity)).2
  nlinarith [mul_nonneg (sub_nonneg.mpr h3) (sq_nonneg (scaleQ j : ℝ))]
lemma approx_sub {K j : ℕ} (hK : 0 < K) : approx K j ⊆ Set.Ico 0 1 := by
  intro x hx
  obtain ⟨r,hr,hd⟩ := mem_ballUnion.mp hx
  obtain ⟨h0,h1,hq,_⟩ := mem_rationals.mp hr
  have HQ : 1 ≤ scaleQ j := scaleQ_pos j
  have H0 := rat_separated hq (b := 0) (by simpa using HQ) h0.ne'
  have H1 := rat_separated hq (b := 1) (by simpa using HQ) h1.ne
  have h0' : (0 : ℝ) < r := by exact_mod_cast h0
  have h1' : (r : ℝ) < 1 := by exact_mod_cast h1
  simp only [Real.dist_eq, Rat.cast_zero, Rat.cast_one, sub_zero, abs_of_pos h0', abs_of_neg (sub_neg.mpr h1')] at H0 H1
  have hh := abs_lt.mp (show |x-(r : ℝ)| < width K j by simpa only [Real.dist_eq] using hd)
  exact ⟨by linarith [hh.1, width_pos (j := j) hK, width_sep (j := j) hK], by linarith [hh.2, width_pos (j := j) hK, width_sep (j := j) hK]⟩

lemma sum_geometric_scale (j : ℕ) :
    (∑ i ∈ Finset.range j, 4*((1024 : ℝ)^(i+1))^2) ≤ 8*((1024 : ℝ)^j)^2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ]
    refine (add_le_add ih le_rfl).trans ?_
    simp only [pow_succ (1024:ℝ) j]
    nlinarith [sq_nonneg ((1024 : ℝ)^j)]
lemma prior_card (D : ℕ → Finset ℚ)
    (hD : ∀ i, ((D i).card : ℝ) ≤ 4*((1024 : ℝ)^(i+1))^2) (N j : ℕ) :
    (((Finset.Ico N j).biUnion (fun i => (D i).image (fun r => (i,r)))).card : ℝ) ≤ 8*((1024 : ℝ)^j)^2 := by
  classical
  apply le_trans _ (sum_geometric_scale j)
  have hh := Finset.card_biUnion_le (s := Finset.Ico N j) (t := fun i => (D i).image (fun r => (i,r)))
  have hh' : (((Finset.Ico N j).biUnion (fun i => (D i).image (fun r => (i,r)))).card : ℝ) ≤
      ∑ i ∈ Finset.Ico N j, (((D i).image (fun r => (i,r))).card : ℝ) := by exact_mod_cast hh
  refine hh'.trans (le_trans (b := ∑ i ∈ Finset.Ico N j, 4*((1024:ℝ)^(i+1))^2) ?_ ?_)
  · apply Finset.sum_le_sum
    intro i _
    have hle : (((D i).image (fun r => (i,r))).card : ℝ) ≤ ((D i).card : ℝ) := by exact_mod_cast Finset.card_image_le
    exact hle.trans (hD i)
  · exact Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2) (fun _ _ _ => by positivity)
lemma cap_bound (N j : ℕ) :
    (((Finset.Ico N j).biUnion (fun i => (rationals (scaleQ i)).image (fun r => (i,r)))).card : ℝ)*(4*broad j) ≤ 1/16 := by
  have hQ (i : ℕ) : 1 ≤ (scaleQ i : ℝ) := by exact_mod_cast scaleQ_pos i
  have H := prior_card (fun i => rationals (scaleQ i)) (fun i => by
    have h := rationals_card (scaleQ i)
    have h' : ((rationals (scaleQ i)).card : ℝ) ≤ ((scaleQ i : ℝ)+1)^2 := by exact_mod_cast h
    refine h'.trans ?_
    rw [show (1024:ℝ)^(i+1) = (scaleQ i : ℝ) by simp [scaleQ]]
    calc
      _ ≤ (2*(scaleQ i : ℝ))^2 := pow_le_pow_left₀ (by positivity) (by linarith [hQ i]) _
      _ = _ := by ring) N j
  refine (mul_le_mul_of_nonneg_right H (by unfold broad; positivity)).trans ?_
  rw [broad, scaleQ, Nat.cast_pow, Nat.cast_ofNat, pow_succ (1024:ℝ) j]
  have hp : (0 : ℝ) < (1024:ℝ)^j := by positivity
  field_simp
  nlinarith [sq_nonneg ((1024:ℝ)^j)]

set_option maxHeartbeats 1000000 in
lemma width_divergence (K : ℕ) (hK : 0 < K) (N : ℕ) :
    ¬ Summable (fun i : ℕ => width K (N+i)/(8*broad (N+i))) := by
  intro h
  let C : ℝ := 5120000*(K : ℝ)
  have hc : 0 < C := by dsimp [C]; positivity
  have H := h.mul_left C
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff (f := fun i : ℕ => 1/(i : ℝ)) (N+1)).mp
  refine H.congr (fun i => ?_)
  have hq : 0 < (scaleQ (N+i) : ℝ) := by exact_mod_cast scaleQ_pos (N+i)
  simp only [width,broad,C,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

lemma infApprox_meas (K : ℕ) : MeasurableSet (infApprox K) :=
  MeasurableSet.iInter (fun _ => MeasurableSet.iUnion (fun _ => MeasurableSet.iUnion (fun _ => ballUnion_meas _ _ _)))
lemma infApprox_large {K : ℕ} (hK : 0 < K) : ENNReal.ofReal (1/16) ≤ unitMeasure (infApprox K) := by
  apply tail_measure (approx K) (fun _ => ballUnion_meas _ _ _)
  intro N
  have h := greedy_tail (fun j => rationals (scaleQ j)) (width K) broad (fun _ => width_pos hK)
    (fun j => by
      unfold broad
      rw [show 64/(scaleQ j : ℝ)^2 = 64*(1/(scaleQ j : ℝ)^2) by ring]
      linarith [width_sep (j := j) hK, width_pos (j := j) hK, (show (0:ℝ) ≤ 1/(scaleQ j : ℝ)^2 by positivity)])
    (fun j => rational_cover _ ((by norm_num : 32 ≤ 1024).trans (scaleQ_ge j)))
    (fun j x hx y hy hne => (width_sep (j := j) hK).trans (rat_separated (mem_rationals.mp hx).2.2.1 (mem_rationals.mp hy).2.2.1 hne))
    (fun _ => approx_sub hK) cap_bound (width_divergence K hK) N
  let U := ⋃ j ≥ N, approx K j
  have hm : MeasurableSet U := MeasurableSet.iUnion (fun _ => MeasurableSet.iUnion (fun _ => ballUnion_meas _ _ _))
  have hb : U ⊆ Set.Ico 0 1 := by
    intro x hx
    obtain ⟨j,_,hJ⟩ := by simpa only [U,Set.mem_iUnion] using hx
    exact approx_sub (j := j) hK hJ
  change _ ≤ unitMeasure U
  rw [unitMeasure, Measure.restrict_apply hm, inter_eq_left.mpr hb]
  have hf : volume U ≠ ⊤ := ne_top_of_le_ne_top (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top) (measure_mono hb)
  rw [← ofReal_measureReal hf]
  exact ENNReal.ofReal_le_ofReal h

lemma log_scale (j : ℕ) : Real.log (scaleQ j : ℝ) ≤ 10*((j : ℝ)+1) := by
  rw [scaleQ, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_add, Nat.cast_one]
  have H : Real.log 1024 ≤ 10 := by
    rw [show (1024 : ℝ) = 2^10 by norm_num, Real.log_pow]
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    norm_num at *
    linarith
  nlinarith [mul_nonneg (show 0 ≤ (j : ℝ)+1 by positivity) (sub_nonneg.mpr H)]
lemma le_two_pow (m : ℕ) : m ≤ (2:ℕ)^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [pow_succ]
    have : 0 < (2:ℕ)^m := by positivity
    omega
lemma blocks_le_scale {K j : ℕ} (hK : K ≤ j+1) : K*(j+1) ≤ scaleQ j := by
  have H := le_two_pow (j+1)
  calc
    _ ≤ (j+1)*(j+1) := Nat.mul_le_mul_right _ hK
    _ ≤ 2^(j+1)*2^(j+1) := Nat.mul_le_mul H H
    _ = 4^(j+1) := by rw [← mul_pow]; norm_num
    _ ≤ _ := by unfold scaleQ; gcongr; norm_num

set_option maxHeartbeats 800000 in
lemma stage_growth (K j : ℕ) (hK : 0 < K) (hKj : K ≤ j+1) (θ φ : ℝ) (r : ℚ)
    (hq : scaleQ j < 32*r.den) (hq' : r.den ≤ scaleQ j)
    (hd : |θ-(r : ℝ)| ≤ width K j)
    (m : ℤ) (phase : 1/3 ≤ (r.den : ℝ)*φ-m ∧ (r.den : ℝ)*φ-m ≤ 2/3) :
    ∃ n ≥ j, (K : ℝ)/160 ≤ ergodicSum θ φ n / Real.log (n : ℝ) := by
  let M := K*(j+1)
  have hQ : (0 : ℝ) < (scaleQ j : ℝ) := by exact_mod_cast scaleQ_pos j
  have hq0 : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  have hq2 : 3 ≤ r.den := by have := scaleQ_ge j; omega
  have hk : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hj : (1 : ℝ) ≤ (j : ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hD : ((r.den : ℝ)^2) * |θ-(r : ℝ)| ≤ 1/(10000*(K : ℝ)*((j : ℝ)+1)) := by
    calc
      _ ≤ (scaleQ j : ℝ)^2*width K j := by
        have hqr : (r.den : ℝ) ≤ scaleQ j := by exact_mod_cast hq'
        gcongr
      _ = _ := by unfold width; field_simp
  have hD' : ((r.den : ℝ)^2) * |θ-(r : ℝ)| ≤ 1/(10000*((j : ℝ)+1)) := by
    refine hD.trans (one_div_le_one_div_of_le (by positivity) ?_)
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) (by positivity : 0 ≤ (j : ℝ)+1)]
  have hD'' : ((r.den : ℝ)^2) * |θ-(r : ℝ)| ≤ 1/10000 :=
    hD'.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hM : (M : ℝ) = (K : ℝ)*((j : ℝ)+1) := by simp [M]
  have H1 : ((r.den : ℝ)^2)*(M : ℝ) * |θ-(r : ℝ)| ≤ 1/12 := by
    have HH := mul_le_mul_of_nonneg_right hD (show 0 ≤ (M : ℝ) by positivity)
    rw [hM] at HH
    have HE : (1/(10000*(K : ℝ)*((j : ℝ)+1)))*((K : ℝ)*((j : ℝ)+1)) = 1/10000 := by field_simp
    rw [HE] at HH
    nlinarith
  have H2 : 8*(r.den : ℝ) * |θ-(r : ℝ)| ≤ 1/(2*(r.den : ℝ)) := by
    apply (le_div_iff₀ (by positivity)).2
    nlinarith only [hD'']
  have HL : Real.log (r.den : ℝ) ≤ 10*((j : ℝ)+1) :=
    (Real.log_le_log hq0 (by exact_mod_cast hq')).trans (log_scale j)
  have HL' : 0 ≤ Real.log (r.den : ℝ) := Real.log_natCast_nonneg _
  have H3 : 32*((r.den : ℝ)^2) * |θ-(r : ℝ)| * (1+Real.log r.den) ≤ 1/8 := by
    have hL : 1+Real.log (r.den : ℝ) ≤ 11*((j : ℝ)+1) := by linarith
    calc
      _ ≤ 32*(1/(10000*((j : ℝ)+1)))*(11*((j : ℝ)+1)) := by
        rw [mul_assoc (32:ℝ) ((r.den : ℝ)^2)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hD' (by norm_num : (0:ℝ) ≤ 32)) hL (by positivity) (by positivity)
      _ = 352/10000 := by field_simp <;> ring
      _ ≤ _ := by norm_num
  obtain ⟨n, hn, hn'⟩ := blocks_growth θ φ r M (by dsimp [M]; positivity) m phase H1 H2 H3
  have hjM : j+1 ≤ M := by simpa [M] using (Nat.mul_le_mul_right (j+1) (show 1 ≤ K by omega))
  have hMn : M ≤ n+1 := by rw [hn]; simpa using Nat.mul_le_mul_left M r.den_pos
  have hn2 : 1 < n := by
    have : r.den ≤ n+1 := by rw [hn]; simpa using Nat.mul_le_mul_right r.den (show 1 ≤ M by omega)
    omega
  refine ⟨n, by omega, ?_⟩
  have hnQ : n ≤ (scaleQ j)^2 := by
    rw [pow_two]
    exact (Nat.le_of_lt (show n < M*r.den by omega)).trans (Nat.mul_le_mul (blocks_le_scale hKj) hq')
  have hlog : Real.log (n : ℝ) ≤ 20*((j : ℝ)+1) := by
    have hnQ' : (n : ℝ) ≤ (scaleQ j : ℝ)^2 := by exact_mod_cast hnQ
    have hh := Real.log_le_log (by positivity : (0:ℝ) < n) hnQ'
    rw [Real.log_pow] at hh
    norm_num at hh
    linarith [log_scale j]
  apply (le_div_iff₀ (Real.log_pos (by exact_mod_cast hn2))).2
  have hprod := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (K : ℝ)/160 by positivity)
  rw [hM] at hn'
  nlinarith only [hprod, hn']

noncomputable def phases (q : ℕ) : Set ℝ :=
  ballUnion (Finset.range q) (fun i => ((i : ℝ)+1/2)/q) (fun _ => 1/(6*(q : ℝ)))
lemma phase_index {q : ℕ} (hq : 0 < q) {φ : ℝ} (hm : φ ∈ phases q) :
    ∃ i < q, 1/3 ≤ (q : ℝ)*φ-(i : ℝ) ∧ (q : ℝ)*φ-(i : ℝ) ≤ 2/3 := by
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  obtain ⟨i,hi,h⟩ := mem_ballUnion.mp hm
  rw [Real.dist_eq, show φ - ((i : ℝ)+1/2)/q = ((q : ℝ)*φ-((i : ℝ)+1/2))/q by field_simp <;> ring,
    abs_div, abs_of_pos hqr, show 1/(6*(q : ℝ)) = (1/6)/(q : ℝ) by ring] at h
  have H := abs_lt.mp ((div_lt_div_iff_of_pos_right hqr).mp h)
  exact ⟨i,Finset.mem_range.mp hi,by linarith [H.1],by linarith [H.2]⟩
lemma phase_volume (q : ℕ) (hq : 0 < q) : unitMeasure (phases q) = ENNReal.ofReal (1/3) := by
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  have hmeas : MeasurableSet (phases q) := ballUnion_meas _ _ _
  have hsub : phases q ⊆ Set.Ico 0 1 := by
    intro x hx
    obtain ⟨i,hi,hl,hh⟩ := phase_index hq hx
    have hi' : (i : ℝ)+1 ≤ q := by exact_mod_cast hi
    refine ⟨nonneg_of_mul_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) i]) hqr, ?_⟩
    change x < 1
    by_contra! h
    have H := mul_le_mul_of_nonneg_left h hqr.le
    rw [mul_one] at H
    linarith
  have H := ballUnion_vol (Finset.range q) (fun i => ((i : ℝ)+1/2)/q) (1/(6*(q : ℝ))) (by positivity)
  have H' := H (by
    intro i _ j _ hne
    rw [Real.dist_eq, ← sub_div, show (i : ℝ)+1/2-((j : ℝ)+1/2) = (i : ℝ)-j by ring,
      abs_div, abs_of_pos hqr, show 2*(1/(6*(q : ℝ))) = (1/3)/(q : ℝ) by ring]
    apply (div_le_div_iff_of_pos_right hqr).mpr
    rcases lt_or_gt_of_ne hne with h|h
    · have hi : (i : ℝ)+1 ≤ j := by exact_mod_cast h
      linarith [neg_abs_le ((i : ℝ)-j)]
    · have hi : (j : ℝ)+1 ≤ i := by exact_mod_cast h
      linarith [le_abs_self ((i : ℝ)-j)])
  have hf : volume (phases q) ≠ ⊤ := ballUnion_fin _ _ _
  rw [unitMeasure, Measure.restrict_apply hmeas, inter_eq_left.mpr hsub, ← ofReal_measureReal hf]
  rw [show volume.real (phases q) = (q : ℝ)*(2*(1/(6*(q : ℝ)))) by simpa only [phases, Finset.card_range] using H']
  congr 1
  field_simp <;> ring

noncomputable def ratio (p : ℝ × ℝ) (n : ℕ) : ℝ := ergodicSum p.1 p.2 n / Real.log (n : ℝ)
lemma ratio_meas (n : ℕ) : Measurable (fun p => ratio p n) := by
  unfold ratio ergodicSum
  apply Measurable.div _ measurable_const
  apply Finset.measurable_sum
  intro i _
  exact Real.measurable_log.comp ((Complex.continuous_exp.measurable.comp (by fun_prop)).sub measurable_const).norm
noncomputable def high (K n : ℕ) : Set (ℝ × ℝ) := {p | (K : ℝ)/160 ≤ ratio p n}
lemma high_meas (K n : ℕ) : MeasurableSet (high K n) := measurableSet_le measurable_const (ratio_meas n)
noncomputable def infHigh (K : ℕ) : Set (ℝ × ℝ) := ⋂ N, ⋃ n ≥ N, high K n
lemma infHigh_meas (K : ℕ) : NullMeasurableSet (infHigh K) (unitMeasure.prod unitMeasure) :=
  (MeasurableSet.iInter fun N => MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ : N ≤ n => high_meas K n).nullMeasurableSet

lemma high_measure (K : ℕ) (hK : 0 < K) :
    ENNReal.ofReal (1/16) * ENNReal.ofReal (1/3) ≤ (unitMeasure.prod unitMeasure) (infHigh K) := by
  apply tail_measure (high K) (high_meas K)
  intro N
  rw [Measure.prod_apply (MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ : N ≤ n => high_meas K n)]
  have H : ∀ θ, (infApprox K).indicator (fun _ => ENNReal.ofReal (1/3)) θ ≤ unitMeasure (Prod.mk θ ⁻¹' (⋃ n ≥ N, high K n)) := by
    intro θ
    by_cases h : θ ∈ infApprox K
    · rw [Set.indicator_of_mem h]
      have hh := Set.mem_iInter.mp h (max N K)
      obtain ⟨j,hj,hj'⟩ := by simpa only [Set.mem_iUnion] using hh
      obtain ⟨r,hr,hd⟩ := mem_ballUnion.mp hj'
      have hr' := mem_rationals.mp hr
      rw [← phase_volume r.den r.den_pos]
      apply measure_mono
      intro φ hφ
      obtain ⟨i,_,hl,hu⟩ := phase_index r.den_pos hφ
      have hph : 1/3 ≤ (r.den : ℝ)*φ-((i : ℤ) : ℝ) ∧ (r.den : ℝ)*φ-((i : ℤ) : ℝ) ≤ 2/3 := by simpa using And.intro hl hu
      obtain ⟨n,hn,hval⟩ := stage_growth K j hK (by omega) θ φ r hr'.2.2.2 hr'.2.2.1
        (by simpa only [Real.dist_eq] using hd.le) i hph
      exact Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr ⟨by omega,hval⟩⟩
    · rw [Set.indicator_of_notMem h]; exact bot_le
  calc
    _ ≤ ∫⁻ x, (infApprox K).indicator (fun _ => ENNReal.ofReal (1/3)) x ∂unitMeasure := by
      rw [lintegral_indicator (infApprox_meas K), setLIntegral_const, mul_comm (ENNReal.ofReal (1/3))]
      gcongr
      exact infApprox_large hK
    _ ≤ _ := lintegral_mono H

lemma false_of_infHigh (h : ∀ᵐ p ∂(unitMeasure.prod unitMeasure),
    ∃ c : ℝ, Filter.limsup (fun n => (ratio p n : EReal)) atTop = (c : EReal)) : False := by
  let B := ⋂ k : ℕ, infHigh (k+1)
  have Hant : Antitone (fun k : ℕ => infHigh (k+1)) := by
    intro a b hab p hp
    simp only [infHigh, Set.mem_iInter, Set.mem_iUnion] at hp ⊢
    intro N
    obtain ⟨n,hn,hp'⟩ := hp N
    refine ⟨n,hn,?_⟩
    change ((a+1 : ℕ) : ℝ)/160 ≤ ratio p n
    change ((b+1 : ℕ) : ℝ)/160 ≤ ratio p n at hp'
    exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hab) (by norm_num)) hp'
  have hb : ENNReal.ofReal (1/16) * ENNReal.ofReal (1/3) ≤ (unitMeasure.prod unitMeasure) B := by
    change _ ≤ (unitMeasure.prod unitMeasure) (⋂ k : ℕ, infHigh (k+1))
    rw [Hant.measure_iInter (fun k => infHigh_meas _) ⟨0, measure_ne_top _ _⟩]
    exact le_iInf fun k => high_measure _ (by omega)
  have hh : ∀ᵐ p ∂(unitMeasure.prod unitMeasure), p ∉ B := by
    filter_upwards [h] with p hp hpB
    obtain ⟨c,he⟩ := hp
    obtain ⟨k,hk⟩ := exists_nat_gt (160*c)
    have hc' : (c : EReal) < (((k+1 : ℕ) : ℝ)/160 : ℝ) := by
      exact EReal.coe_lt_coe_iff.mpr ((lt_div_iff₀ (by norm_num)).mpr (by push_cast; linarith))
    have hl : Filter.limsup (fun n => (ratio p n : EReal)) atTop < (((k+1 : ℕ) : ℝ)/160 : ℝ) := he ▸ hc'
    obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hl)
    have HP := mem_iInter.mp (mem_iInter.mp hpB k) N
    simp only [Set.mem_iUnion] at HP
    obtain ⟨n,hn,hpn⟩ := HP
    exact (not_lt_of_ge (EReal.coe_le_coe_iff.mpr hpn)) (hN n hn)
  have hz : (unitMeasure.prod unitMeasure) B = 0 := by simpa using (ae_iff.mp hh)
  rw [hz] at hb
  exact (not_le_of_gt (by positivity : (0 : ℝ≥0∞) < ENNReal.ofReal (1/16)*ENNReal.ofReal (1/3))) hb

end OMA.S_mo_180218
open OMA.S_mo_180218

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_180218.main) := by
  intro h
  have hμ : unitMeasure.prod unitMeasure = ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
      ((Set.Ico (0 : ℝ) 1).prod (Set.Ico (0 : ℝ) 1)) :=
    Measure.prod_restrict (μ := volume) (ν := volume) _ _
  rw [← hμ] at h
  apply false_of_infHigh
  filter_upwards [h] with p hp
  obtain ⟨c,_,hc⟩ := hp
  exact ⟨c,hc⟩
