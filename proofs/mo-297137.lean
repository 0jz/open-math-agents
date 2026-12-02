import OMAStatements.S_mo_297137

open Complex Real

namespace ProofMo297137

open OMA.S_mo_297137

private def toC (p : EuclideanSpace ℝ (Fin 2)) : ℂ := ⟨p 0, p 1⟩

private def ofC (z : ℂ) : EuclideanSpace ℝ (Fin 2) := !₂[z.re, z.im]

private lemma toC_ofC (z : ℂ) : toC (ofC z) = z := by
  apply Complex.ext <;> simp [toC, ofC]

private lemma ofC_toC (p : EuclideanSpace ℝ (Fin 2)) : ofC (toC p) = p := by
  ext i
  fin_cases i <;> simp [toC, ofC]

private lemma toC_injective : Function.Injective toC := by
  intro p q h
  rw [← ofC_toC p, ← ofC_toC q, h]

private lemma toC_sub (p q : EuclideanSpace ℝ (Fin 2)) : toC (p - q) = toC p - toC q := by
  apply Complex.ext <;> simp [toC]

private lemma toC_add (p q : EuclideanSpace ℝ (Fin 2)) : toC (p + q) = toC p + toC q := by
  apply Complex.ext <;> simp [toC]

private lemma toC_smul (r : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    toC (r • p) = (r : ℂ) * toC p := by
  apply Complex.ext <;> simp [toC]

private lemma inner_eq_re_mul (p q : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ p q = (toC p).re * (toC q).re + (toC p).im * (toC q).im := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [toC, mul_comm]

private lemma norm_toC (p : EuclideanSpace ℝ (Fin 2)) : ‖toC p‖ = ‖p‖ := by
  have h1 : ‖toC p‖ ^ 2 = (toC p).re ^ 2 + (toC p).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have h2 : ‖p‖ ^ 2 = (toC p).re ^ 2 + (toC p).im ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_re_mul]
    ring
  nlinarith [norm_nonneg (toC p), norm_nonneg p]

private lemma exp_I_re (x : ℝ) : (Complex.exp ((x : ℂ) * I)).re = Real.cos x := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private lemma exp_I_im (x : ℝ) : (Complex.exp ((x : ℂ) * I)).im = Real.sin x := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private lemma re_eq_norm_mul_cos_arg (z : ℂ) : z.re = ‖z‖ * Real.cos z.arg := by
  have h := congrArg Complex.re (Complex.norm_mul_exp_arg_mul_I z)
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, exp_I_re, exp_I_im] at h
  linarith

private lemma im_eq_norm_mul_sin_arg (z : ℂ) : z.im = ‖z‖ * Real.sin z.arg := by
  have h := congrArg Complex.im (Complex.norm_mul_exp_arg_mul_I z)
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, exp_I_re, exp_I_im] at h
  linarith

private lemma arg_of_polar {r θ : ℝ} (hr : 0 < r) (hlo : -Real.pi < θ) (hhi : θ ≤ Real.pi) :
    ((r : ℂ) * Complex.exp ((θ : ℂ) * I)).arg = θ := by
  set z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * I)
  have hnorm : ‖z‖ = r := by
    simp only [z, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have h1 : (r : ℂ) * Complex.exp ((z.arg : ℂ) * I) = (r : ℂ) * Complex.exp ((θ : ℂ) * I) :=
    calc (r : ℂ) * Complex.exp ((z.arg : ℂ) * I)
        = (‖z‖ : ℂ) * Complex.exp ((z.arg : ℂ) * I) := by rw [hnorm]
      _ = z := Complex.norm_mul_exp_arg_mul_I z
      _ = (r : ℂ) * Complex.exp ((θ : ℂ) * I) := rfl
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hexp : Complex.exp ((z.arg : ℂ) * I) = Complex.exp ((θ : ℂ) * I) :=
    mul_left_cancel₀ hr0 h1
  rw [Complex.exp_eq_exp_iff_exists_int] at hexp
  rcases hexp with ⟨k, hk⟩
  have him := congrArg Complex.im hk
  simp at him
  have hlo' : -Real.pi < z.arg := Complex.neg_pi_lt_arg z
  have hhi' : z.arg ≤ Real.pi := Complex.arg_le_pi z
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk_lt : (k : ℝ) < 1 := by nlinarith
  have hk_gt : (-1 : ℝ) < (k : ℝ) := by nlinarith
  have hk0 : k = 0 := by
    have h1' : k < 1 := by exact_mod_cast hk_lt
    have h2' : -1 < k := by exact_mod_cast hk_gt
    omega
  subst hk0
  simpa using him

private lemma arg_pos_real {r : ℝ} (hr : 0 < r) : (r : ℂ).arg = 0 := by
  have h := arg_of_polar hr (by linarith [Real.pi_pos]) Real.pi_pos.le
  simpa using h

private lemma arg_neg_real {r : ℝ} (hr : 0 < r) : (-(r : ℂ)).arg = Real.pi := by
  have h := arg_of_polar hr (by linarith [Real.pi_pos]) le_rfl
  rw [Complex.exp_pi_mul_I, mul_neg_one] at h
  exact h

private lemma arg_mem_Ioo_of_im_pos {z : ℂ} (hz : 0 < z.im) : 0 < z.arg ∧ z.arg < Real.pi := by
  have hne : z ≠ 0 := fun h => by simp [h] at hz
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hne
  have hsin : 0 < Real.sin z.arg := by
    rw [im_eq_norm_mul_sin_arg] at hz
    nlinarith
  have hlo := Complex.neg_pi_lt_arg z
  have hhi := Complex.arg_le_pi z
  constructor
  · by_contra hle
    push Not at hle
    have : Real.sin z.arg ≤ 0 := by
      rcases eq_or_lt_of_le hle with h0 | hlt
      · rw [h0]; simp
      · have hpos : 0 < Real.sin (-z.arg) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        rw [Real.sin_neg] at hpos
        linarith
    linarith
  · by_contra hge
    push Not at hge
    have heq : z.arg = Real.pi := le_antisymm hhi hge
    rw [heq, Real.sin_pi] at hsin
    linarith

private lemma angle_eq_abs_arg {a b c : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b) (hcb : c ≠ b) :
    EuclideanGeometry.angle a b c = |((toC a - toC b) / (toC c - toC b)).arg| := by
  rw [EuclideanGeometry.angle, InnerProductGeometry.angle, vsub_eq_sub, vsub_eq_sub]
  set u : ℂ := toC a - toC b
  set v : ℂ := toC c - toC b
  have hu : u ≠ 0 := sub_ne_zero.mpr fun h => hab (toC_injective h)
  have hv : v ≠ 0 := sub_ne_zero.mpr fun h => hcb (toC_injective h)
  have hnu : ‖a - b‖ = ‖u‖ := by rw [← norm_toC, toC_sub]
  have hnv : ‖c - b‖ = ‖v‖ := by rw [← norm_toC, toC_sub]
  have hnu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hnv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hinner : inner ℝ (a - b) (c - b) = u.re * v.re + u.im * v.im := by
    rw [inner_eq_re_mul, toC_sub, toC_sub]
  have hdiv_re : (u / v).re = (u.re * v.re + u.im * v.im) / ‖v‖ ^ 2 := by
    rw [Complex.div_re, Complex.normSq_eq_norm_sq]
    ring
  have hcos : (u / v).re = (‖u‖ / ‖v‖) * Real.cos (u / v).arg := by
    rw [re_eq_norm_mul_cos_arg (u / v), norm_div]
  have hratio : inner ℝ (a - b) (c - b) / (‖a - b‖ * ‖c - b‖) = Real.cos |(u / v).arg| := by
    rw [hinner, hnu, hnv, Real.cos_abs]
    have hmul : u.re * v.re + u.im * v.im = ‖u‖ * ‖v‖ * Real.cos (u / v).arg := by
      have h1 : (u.re * v.re + u.im * v.im) / ‖v‖ ^ 2 = (‖u‖ / ‖v‖) * Real.cos (u / v).arg :=
        hdiv_re.symm.trans hcos
      have hv2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 hnv_pos.ne'
      have := congrArg (· * ‖v‖ ^ 2) h1
      rw [div_mul_cancel₀ _ hv2] at this
      rw [this]
      field_simp [hnv_pos.ne']
    rw [hmul]
    field_simp [hnu_pos.ne', hnv_pos.ne']
  rw [hratio, Real.arccos_cos (abs_nonneg _)]
  rw [abs_le]
  exact ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩

private lemma exp_sub_one_eq (α : ℝ) :
    Complex.exp ((α : ℂ) * I) - 1 =
      (2 * Real.sin (α / 2) : ℝ) * I * Complex.exp (((α / 2 : ℝ) : ℂ) * I) := by
  have h1 : Complex.exp ((α : ℂ) * I) =
      Complex.exp (((α / 2 : ℝ) : ℂ) * I) * Complex.exp (((α / 2 : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h2 : (1 : ℂ) =
      Complex.exp (((-(α / 2) : ℝ) : ℂ) * I) * Complex.exp (((α / 2 : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]
    have : (((-(α / 2) : ℝ) : ℂ) * I + ((α / 2 : ℝ) : ℂ) * I) = 0 := by push_cast; ring
    rw [this, Complex.exp_zero]
  rw [h1, h2, ← sub_mul]
  congr 1
  rw [Complex.exp_mul_I, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg]
  push_cast
  ring

private lemma fin_diff_mod (n a b : ℕ) (ha : a < n) (hb : b < n) :
    ((a + n - b) % n = if b ≤ a then a - b else a + n - b) ∧
    ((a + n - b) / n = if b ≤ a then 1 else 0) := by
  by_cases h : b ≤ a
  · rw [if_pos h, if_pos h]
    have h1 : a + n - b = (a - b) + n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
      Nat.add_div_right _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
    exact ⟨rfl, rfl⟩
  · rw [if_neg h, if_neg h]
    exact ⟨Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)⟩

private lemma exists_regular_gon_smallestAngle {n : ℕ} (hn : 3 ≤ n) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin 2)), S.card = n ∧ smallestAngle S = Real.pi / n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let v : Fin n → EuclideanSpace ℝ (Fin 2) := fun k =>
    !₂[Real.cos (2 * Real.pi * (k : ℝ) / n), Real.sin (2 * Real.pi * (k : ℝ) / n)]
  have hv_toC : ∀ k : Fin n, toC (v k) = Complex.exp (((2 * Real.pi * (k : ℝ) / n : ℝ) : ℂ) * I) := by
    intro k
    apply Complex.ext
    · rw [exp_I_re]; simp [toC, v]
    · rw [exp_I_im]; simp [toC, v]
  have hv_inj : Function.Injective v := by
    intro j k hjk
    have hC := congrArg toC hjk
    rw [hv_toC, hv_toC, Complex.exp_eq_exp_iff_exists_int] at hC
    rcases hC with ⟨m, hm⟩
    have him := congrArg Complex.im hm
    simp at him
    have hsub : ((j : ℝ) - (k : ℝ)) = (m : ℝ) * (n : ℝ) := by
      have hne : (n : ℝ) ≠ 0 := hn_pos.ne'
      have h1 : 2 * Real.pi * ((j : ℝ) - (k : ℝ)) / (n : ℝ) = (m : ℝ) * (2 * Real.pi) :=
        calc 2 * Real.pi * ((j : ℝ) - (k : ℝ)) / (n : ℝ)
            = 2 * Real.pi * (j : ℝ) / (n : ℝ) - 2 * Real.pi * (k : ℝ) / (n : ℝ) := by ring
          _ = (m : ℝ) * (2 * Real.pi) := by linarith
      field_simp [hne] at h1
      nlinarith [Real.pi_pos]
    have hlt1 : (j : ℝ) < (n : ℝ) := by exact_mod_cast j.isLt
    have hlt2 : (k : ℝ) < (n : ℝ) := by exact_mod_cast k.isLt
    have hm_lt : (m : ℝ) < 1 := by nlinarith
    have hm_gt : (-1 : ℝ) < (m : ℝ) := by nlinarith
    have hm0 : m = 0 := by
      have h1 : m < 1 := by exact_mod_cast hm_lt
      have h2 : -1 < m := by exact_mod_cast hm_gt
      omega
    subst hm0
    have hjk_eq : (j : ℝ) = (k : ℝ) := by
      rw [Int.cast_zero, zero_mul] at hsub
      linarith
    exact Fin.ext (by exact_mod_cast hjk_eq)
  let S : Finset (EuclideanSpace ℝ (Fin 2)) := Finset.univ.image v
  have hcard : S.card = n := by
    rw [Finset.card_image_of_injective _ hv_inj, Finset.card_univ, Fintype.card_fin]
  have hangle : ∀ a b c : Fin n, a ≠ b → c ≠ b → a ≠ c →
      let da : ℕ := (a.1 + n - b.1) % n
      let dc : ℕ := (c.1 + n - b.1) % n
      EuclideanGeometry.angle (v a) (v b) (v c) =
        Real.pi * |((da : ℝ) - (dc : ℝ))| / n := by
    intro a b c hab hcb hac da dc
    have hda_pos : 0 < da := by
      dsimp only [da]
      have hne : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
      rw [(fin_diff_mod n a.1 b.1 a.isLt b.isLt).1]
      split_ifs <;> omega
    have hdc_pos : 0 < dc := by
      dsimp only [dc]
      have hne : c.1 ≠ b.1 := fun h => hcb (Fin.ext h)
      rw [(fin_diff_mod n c.1 b.1 c.isLt b.isLt).1]
      split_ifs <;> omega
    have hda_lt : da < n := Nat.mod_lt _ (by omega)
    have hdc_lt : dc < n := Nat.mod_lt _ (by omega)
    have hexp_shift : ∀ (x : Fin n),
        let dx : ℕ := (x.1 + n - b.1) % n
        Complex.exp (((2 * Real.pi * (x : ℝ) / n : ℝ) : ℂ) * I) =
          Complex.exp (((2 * Real.pi * (b : ℝ) / n : ℝ) : ℂ) * I) *
            Complex.exp (((2 * Real.pi * (dx : ℝ) / n : ℝ) : ℂ) * I) := by
      intro x dx
      rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
      have hx : x.1 < n := x.isLt
      have hb : b.1 < n := b.isLt
      let q : ℤ := ((x.1 + n - b.1) / n : ℕ) - 1
      refine ⟨q, ?_⟩
      have hmodZ : (x.1 : ℤ) - (b.1 : ℤ) - (dx : ℤ) = q * (n : ℤ) := by
        have hdm := fin_diff_mod n x.1 b.1 hx hb
        dsimp only [q, dx]
        rw [hdm.1, hdm.2]
        split_ifs <;> push_cast <;> omega
      have hcast : (x.1 : ℝ) - (b.1 : ℝ) - (dx : ℝ) = (q : ℝ) * (n : ℝ) := by
        exact_mod_cast hmodZ
      have hreal : 2 * Real.pi * (x : ℝ) / n =
          2 * Real.pi * (b : ℝ) / n + 2 * Real.pi * (dx : ℝ) / n + (q : ℝ) * (2 * Real.pi) := by
        have hne : (n : ℝ) ≠ 0 := hn_pos.ne'
        have hdiff : 2 * Real.pi * (x : ℝ) / n -
            (2 * Real.pi * (b : ℝ) / n + 2 * Real.pi * (dx : ℝ) / n) =
            2 * Real.pi * ((x.1 : ℝ) - (b.1 : ℝ) - (dx : ℝ)) / n := by ring
        rw [hcast] at hdiff
        have hsimp : 2 * Real.pi * ((q : ℝ) * (n : ℝ)) / (n : ℝ) = (q : ℝ) * (2 * Real.pi) := by
          field_simp [hne]
        linarith
      have hC : (((2 * Real.pi * (x : ℝ) / n : ℝ) : ℂ) * I) =
          (((2 * Real.pi * (b : ℝ) / n : ℝ) : ℂ) * I +
            ((2 * Real.pi * (dx : ℝ) / n : ℝ) : ℂ) * I) +
            (q : ℂ) * (2 * (Real.pi : ℂ) * I) := by
        have := congrArg (fun r : ℝ => (r : ℂ) * I) hreal
        push_cast at this ⊢
        linear_combination this
      exact hC
    rw [angle_eq_abs_arg (hv_inj.ne hab) (hv_inj.ne hcb), hv_toC, hv_toC, hv_toC]
    rw [hexp_shift a, hexp_shift c]
    set eb := Complex.exp (((2 * Real.pi * (b : ℝ) / n : ℝ) : ℂ) * I)
    set α : ℝ := 2 * Real.pi * (da : ℝ) / n
    set γ : ℝ := 2 * Real.pi * (dc : ℝ) / n
    have hnum : eb * Complex.exp ((α : ℂ) * I) - eb =
        eb * (Complex.exp ((α : ℂ) * I) - 1) := by ring
    have hden : eb * Complex.exp ((γ : ℂ) * I) - eb =
        eb * (Complex.exp ((γ : ℂ) * I) - 1) := by ring
    rw [hnum, hden, mul_div_mul_left _ _ (Complex.exp_ne_zero _)]
    rw [exp_sub_one_eq α, exp_sub_one_eq γ]
    have hsinα : 0 < Real.sin (α / 2) := by
      apply Real.sin_pos_of_pos_of_lt_pi
      · dsimp only [α]; positivity
      · dsimp only [α]
        have hlt : (da : ℝ) < (n : ℝ) := by exact_mod_cast hda_lt
        rw [div_div, div_lt_iff₀ (by positivity)]
        nlinarith [Real.pi_pos]
    have hsinγ : 0 < Real.sin (γ / 2) := by
      apply Real.sin_pos_of_pos_of_lt_pi
      · dsimp only [γ]; positivity
      · dsimp only [γ]
        have hlt : (dc : ℝ) < (n : ℝ) := by exact_mod_cast hdc_lt
        rw [div_div, div_lt_iff₀ (by positivity)]
        nlinarith [Real.pi_pos]
    have hratio :
        ((2 * Real.sin (α / 2) : ℝ) : ℂ) * I * Complex.exp (((α / 2 : ℝ) : ℂ) * I) /
          (((2 * Real.sin (γ / 2) : ℝ) : ℂ) * I * Complex.exp (((γ / 2 : ℝ) : ℂ) * I)) =
        ((Real.sin (α / 2) / Real.sin (γ / 2) : ℝ) : ℂ) *
          Complex.exp ((((α / 2 - γ / 2 : ℝ) : ℂ)) * I) := by
      have hI : (I : ℂ) ≠ 0 := Complex.I_ne_zero
      have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
      have hsγ : (Real.sin (γ / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsinγ.ne'
      have he : Complex.exp (((α / 2 : ℝ) : ℂ) * I) / Complex.exp (((γ / 2 : ℝ) : ℂ) * I) =
          Complex.exp ((((α / 2 - γ / 2 : ℝ) : ℂ)) * I) := by
        rw [← Complex.exp_sub]; congr 1; push_cast; ring
      rw [← he]
      push_cast
      field_simp [hI, h2, hsγ]
    rw [hratio]
    have hdiff_lo : -Real.pi < α / 2 - γ / 2 := by
      have h1 : 0 < α / 2 := by dsimp only [α]; positivity
      have h2 : γ / 2 < Real.pi := by
        dsimp only [γ]
        have hlt : (dc : ℝ) < (n : ℝ) := by exact_mod_cast hdc_lt
        rw [div_div, div_lt_iff₀ (by positivity)]
        nlinarith [Real.pi_pos]
      linarith
    have hdiff_hi : α / 2 - γ / 2 ≤ Real.pi := by
      have h1 : α / 2 < Real.pi := by
        dsimp only [α]
        have hlt : (da : ℝ) < (n : ℝ) := by exact_mod_cast hda_lt
        rw [div_div, div_lt_iff₀ (by positivity)]
        nlinarith [Real.pi_pos]
      have h2 : 0 < γ / 2 := by dsimp only [γ]; positivity
      linarith
    rw [arg_of_polar (div_pos hsinα hsinγ) hdiff_lo hdiff_hi]
    have heq : α / 2 - γ / 2 = Real.pi * ((da : ℝ) - (dc : ℝ)) / n := by
      dsimp only [α, γ]; ring
    rw [heq, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hn_pos]
  refine ⟨S, hcard, ?_⟩
  unfold smallestAngle
  let A : Set ℝ := {θ : ℝ | ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
    θ = EuclideanGeometry.angle a b c}
  have hmem : Real.pi / n ∈ A := by
    refine ⟨v ⟨1, by omega⟩, Finset.mem_image_of_mem v (Finset.mem_univ _),
            v ⟨0, by omega⟩, Finset.mem_image_of_mem v (Finset.mem_univ _),
            v ⟨2, by omega⟩, Finset.mem_image_of_mem v (Finset.mem_univ _),
            hv_inj.ne (by simp), hv_inj.ne (by simp), hv_inj.ne (by simp), ?_⟩
    have h := hangle ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp) (by simp) (by simp)
    dsimp only at h
    rw [h]
    have h1 : (1 + n - 0) % n = 1 := by
      rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : (2 + n - 0) % n = 2 := by
      rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2]
    norm_num
  have hlb : ∀ θ ∈ A, Real.pi / n ≤ θ := by
    rintro θ ⟨x, hx, y, hy, z, hz, hxy, hyz, hxz, rfl⟩
    rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨b, _, rfl⟩
    rcases Finset.mem_image.mp hz with ⟨c, _, rfl⟩
    have hab : a ≠ b := fun h => hxy (congrArg v h)
    have hcb : c ≠ b := fun h => hyz (congrArg v h.symm)
    have hac : a ≠ c := fun h => hxz (congrArg v h)
    rw [hangle a b c hab hcb hac]
    set da : ℕ := (a.1 + n - b.1) % n
    set dc : ℕ := (c.1 + n - b.1) % n
    have hne : da ≠ dc := by
      intro heq
      have hda := (fin_diff_mod n a.1 b.1 a.isLt b.isLt).1
      have hdc := (fin_diff_mod n c.1 b.1 c.isLt b.isLt).1
      have heq' : (if b.1 ≤ a.1 then a.1 - b.1 else a.1 + n - b.1) =
          (if b.1 ≤ c.1 then c.1 - b.1 else c.1 + n - b.1) := by
        simpa only [da, dc, hda, hdc] using heq
      have : a.1 = c.1 := by
        split_ifs at heq' <;> omega
      exact hac (Fin.ext this)
    have habs : (1 : ℝ) ≤ |((da : ℝ) - (dc : ℝ))| := by
      have hneZ : (da : ℤ) ≠ (dc : ℤ) := by exact_mod_cast hne
      have h1Z : (1 : ℤ) ≤ |(da : ℤ) - (dc : ℤ)| := by
        rcases lt_or_gt_of_ne hneZ with hlt | hgt
        · rw [abs_of_neg (by omega)]; omega
        · rw [abs_of_pos (by omega)]; omega
      exact_mod_cast h1Z
    calc Real.pi / n = Real.pi * 1 / n := by ring
      _ ≤ Real.pi * |((da : ℝ) - (dc : ℝ))| / n :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left habs Real.pi_pos.le) hn_pos.le
  exact le_antisymm (csInf_le ⟨Real.pi / n, hlb⟩ hmem) (le_csInf ⟨Real.pi / n, hmem⟩ hlb)

private lemma triangle_base_angles {L₁ L₂ β : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hβ0 : 0 < β) (hβpi : β < Real.pi) :
    let w : ℂ := (L₁ : ℂ) + (L₂ : ℂ) * Complex.exp ((β : ℂ) * I)
    w ≠ 0 ∧ 0 < w.arg ∧ w.arg < β ∧
    (w * Complex.exp (((-β : ℝ) : ℂ) * I)).arg = w.arg - β := by
  intro w
  have hsinβ : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ0 hβpi
  have hw_im : 0 < w.im := by
    simp only [w, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      exp_I_im, exp_I_re, zero_mul, add_zero, zero_add]
    positivity
  have hw_ne : w ≠ 0 := fun h => by simp [h] at hw_im
  have hw_arg := arg_mem_Ioo_of_im_pos hw_im
  have hrot_eq : w * Complex.exp (((-β : ℝ) : ℂ) * I) =
      ((‖w‖ : ℂ) * Complex.exp (((w.arg - β : ℝ) : ℂ) * I)) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast; ring
  have hrot_im : (w * Complex.exp (((-β : ℝ) : ℂ) * I)).im < 0 := by
    have hcalc : w * Complex.exp (((-β : ℝ) : ℂ) * I) =
        (L₁ : ℂ) * Complex.exp (((-β : ℝ) : ℂ) * I) + (L₂ : ℂ) := by
      dsimp only [w]
      rw [add_mul, mul_assoc, ← Complex.exp_add]
      have : ((β : ℂ) * I + ((-β : ℝ) : ℂ) * I) = 0 := by push_cast; ring
      rw [this, Complex.exp_zero, mul_one]
    rw [hcalc]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      exp_I_im, exp_I_re, Real.sin_neg, zero_mul, add_zero]
    nlinarith
  have hsin_neg : Real.sin (w.arg - β) < 0 := by
    rw [hrot_eq] at hrot_im
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, exp_I_im, exp_I_re,
      zero_mul, add_zero] at hrot_im
    have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    nlinarith
  have hltβ : w.arg < β := by
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · rw [← heq, sub_self, Real.sin_zero] at hsin_neg; linarith
    · have : 0 < Real.sin (w.arg - β) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      linarith
  refine ⟨hw_ne, hw_arg.1, hltβ, ?_⟩
  rw [hrot_eq]
  exact arg_of_polar (norm_pos_iff.mpr hw_ne) (by linarith) (by linarith)

private lemma eq_of_triangle_arg_half {L₁ L₂ β : ℝ} (hβ0 : 0 < β) (hβpi : β < Real.pi)
    (harg : ((L₁ : ℂ) + (L₂ : ℂ) * Complex.exp ((β : ℂ) * I)).arg = β / 2) :
    L₂ = L₁ := by
  set w : ℂ := (L₁ : ℂ) + (L₂ : ℂ) * Complex.exp ((β : ℂ) * I)
  have hrot1 : (w * Complex.exp (((-(β / 2) : ℝ) : ℂ) * I)).im = 0 := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w, harg]
    rw [mul_assoc, ← Complex.exp_add]
    have : (((β / 2 : ℝ) : ℂ) * I + ((-(β / 2) : ℝ) : ℂ) * I) = 0 := by push_cast; ring
    rw [this, Complex.exp_zero, mul_one]
    simp
  have hrot2 : (w * Complex.exp (((-(β / 2) : ℝ) : ℂ) * I)).im =
      (L₂ - L₁) * Real.sin (β / 2) := by
    have hcalc : w * Complex.exp (((-(β / 2) : ℝ) : ℂ) * I) =
        (L₁ : ℂ) * Complex.exp (((-(β / 2) : ℝ) : ℂ) * I) +
          (L₂ : ℂ) * Complex.exp (((β / 2 : ℝ) : ℂ) * I) := by
      dsimp only [w]
      rw [add_mul, mul_assoc, ← Complex.exp_add]
      congr 3
      push_cast; ring
    rw [hcalc]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      exp_I_im, exp_I_re, Real.sin_neg, zero_mul, add_zero]
    ring
  have hsin : 0 < Real.sin (β / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hprod : (L₂ - L₁) * Real.sin (β / 2) = 0 := hrot2.symm.trans hrot1
  have hdiff : L₂ - L₁ = 0 := (mul_eq_zero.mp hprod).resolve_right hsin.ne'
  linarith

private lemma regularPolygon_of_sides_and_angles {n : ℕ} (hn : 3 ≤ n)
    {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {v : ℕ → ℂ} {φ1 s : ℝ} (hs_pos : 0 < s)
    (hT_eq : (Finset.Icc 1 n).image v = S.image toC)
    (hv_n : v n = v 0)
    (hv_step : ∀ m < n, v (m + 1) - v m =
      (s : ℂ) * Complex.exp (((φ1 + (m : ℝ) * (2 * Real.pi / n) : ℝ) : ℂ) * I)) :
    IsRegularPolygon n S := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsin_pos : 0 < Real.sin (Real.pi / n) := by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ hn_pos]
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith [Real.pi_pos]
  let r : ℝ := s / (2 * Real.sin (Real.pi / n))
  have hr_pos : 0 < r := div_pos hs_pos (by positivity)
  let ψ : ℝ := φ1 - Real.pi / 2 - Real.pi / n
  let cC : ℂ := v 0 - (r : ℂ) * Complex.exp ((ψ : ℂ) * I)
  have hv_circle : ∀ m ≤ n,
      v m = cC + (r : ℂ) * Complex.exp (((ψ + 2 * Real.pi * (m : ℝ) / n : ℝ) : ℂ) * I) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp [cC]
    | succ m ih =>
      intro hm
      have hprev := ih (by omega)
      have hstep : v (m + 1) = v m + (s : ℂ) * Complex.exp (((φ1 + (m : ℝ) * (2 * Real.pi / n) : ℝ) : ℂ) * I) := by
        linear_combination hv_step m (by omega)
      rw [hstep, hprev]
      have hdiff : (r : ℂ) * Complex.exp (((ψ + 2 * Real.pi * ((m + 1 : ℕ) : ℝ) / n : ℝ) : ℂ) * I) -
          (r : ℂ) * Complex.exp (((ψ + 2 * Real.pi * (m : ℝ) / n : ℝ) : ℂ) * I) =
          (s : ℂ) * Complex.exp (((φ1 + (m : ℝ) * (2 * Real.pi / n) : ℝ) : ℂ) * I) := by
        have hfact : Complex.exp (((ψ + 2 * Real.pi * ((m + 1 : ℕ) : ℝ) / n : ℝ) : ℂ) * I) =
            Complex.exp (((ψ + 2 * Real.pi * (m : ℝ) / n : ℝ) : ℂ) * I) *
              Complex.exp (((2 * Real.pi / n : ℝ) : ℂ) * I) := by
          rw [← Complex.exp_add]
          congr 1; push_cast; ring
        rw [hfact, ← mul_sub_left_distrib,
          show Complex.exp (((ψ + 2 * Real.pi * (m : ℝ) / n : ℝ) : ℂ) * I) *
              Complex.exp (((2 * Real.pi / n : ℝ) : ℂ) * I) -
            Complex.exp (((ψ + 2 * Real.pi * (m : ℝ) / n : ℝ) : ℂ) * I) =
            Complex.exp (((ψ + 2 * Real.pi * (m : ℝ) / n : ℝ) : ℂ) * I) *
              (Complex.exp (((2 * Real.pi / n : ℝ) : ℂ) * I) - 1) by ring]
        rw [exp_sub_one_eq (2 * Real.pi / n)]
        have hhalf : (2 * Real.pi / n) / 2 = Real.pi / n := by ring
        rw [hhalf]
        have hI_exp : (I : ℂ) = Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * I) := by
          rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
            Real.cos_pi_div_two, Real.sin_pi_div_two]
          simp
        have hrs : (r : ℂ) * ((2 * Real.sin (Real.pi / n) : ℝ) : ℂ) = (s : ℂ) := by
          rw [← Complex.ofReal_mul]
          congr 1
          dsimp only [r]
          field_simp [(mul_pos two_pos hsin_pos).ne']
        have hexp_comb :
            Complex.exp (((ψ + 2 * Real.pi * (m : ℝ) / n : ℝ) : ℂ) * I) *
              (Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * I) *
                Complex.exp (((Real.pi / n : ℝ) : ℂ) * I)) =
            Complex.exp (((φ1 + (m : ℝ) * (2 * Real.pi / n) : ℝ) : ℂ) * I) := by
          rw [← Complex.exp_add, ← Complex.exp_add]
          congr 1
          dsimp only [ψ]
          push_cast; ring
        have hfactor : ((2 * Real.sin (Real.pi / n) : ℝ) : ℂ) * I =
            ((2 * Real.sin (Real.pi / n) : ℝ) : ℂ) * Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * I) :=
          congrArg (((2 * Real.sin (Real.pi / n) : ℝ) : ℂ) * ·) hI_exp
        calc (r : ℂ) * (Complex.exp (((ψ + 2 * Real.pi * (m : ℝ) / n : ℝ) : ℂ) * I) *
              (((2 * Real.sin (Real.pi / n) : ℝ) : ℂ) * I *
                Complex.exp (((Real.pi / n : ℝ) : ℂ) * I)))
            = (r : ℂ) * (Complex.exp (((ψ + 2 * Real.pi * (m : ℝ) / n : ℝ) : ℂ) * I) *
              ((((2 * Real.sin (Real.pi / n) : ℝ) : ℂ) *
                Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * I)) *
                Complex.exp (((Real.pi / n : ℝ) : ℂ) * I))) := by rw [hfactor]
          _ = ((r : ℂ) * ((2 * Real.sin (Real.pi / n) : ℝ) : ℂ)) *
              (Complex.exp (((ψ + 2 * Real.pi * (m : ℝ) / n : ℝ) : ℂ) * I) *
                (Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * I) *
                  Complex.exp (((Real.pi / n : ℝ) : ℂ) * I))) := by ring
          _ = (s : ℂ) * Complex.exp (((φ1 + (m : ℝ) * (2 * Real.pi / n) : ℝ) : ℂ) * I) := by
              rw [hrs, hexp_comb]
      linear_combination -hdiff
  refine ⟨ofC cC, r, ψ, hr_pos, ?_⟩
  ext p
  constructor
  · intro hp
    have hpT : toC p ∈ S.image toC := Finset.mem_image_of_mem toC hp
    rw [← hT_eq] at hpT
    rcases Finset.mem_image.mp hpT with ⟨m, hm, hvm⟩
    rw [Finset.mem_Icc] at hm
    by_cases hmn : m = n
    · refine ⟨⟨0, by omega⟩, ?_⟩
      apply toC_injective
      have hvm0 : v m = v 0 := by rw [hmn, hv_n]
      rw [toC_add, toC_smul, toC_ofC, ← hvm, hvm0, hv_circle 0 (by omega)]
      apply Complex.ext
      · rw [Complex.add_re, Complex.add_re, Complex.mul_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, exp_I_re, exp_I_im]
        simp [toC]
      · rw [Complex.add_im, Complex.add_im, Complex.mul_im, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, exp_I_re, exp_I_im]
        simp [toC]
    · refine ⟨⟨m, by omega⟩, ?_⟩
      apply toC_injective
      rw [toC_add, toC_smul, toC_ofC, ← hvm, hv_circle m hm.2]
      apply Complex.ext
      · rw [Complex.add_re, Complex.add_re, Complex.mul_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, exp_I_re, exp_I_im]
        simp [toC]
      · rw [Complex.add_im, Complex.add_im, Complex.mul_im, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, exp_I_re, exp_I_im]
        simp [toC]
  · rintro ⟨j, rfl⟩
    have htoC : toC (ofC cC + r • !₂[Real.cos (ψ + 2 * Real.pi * (j : ℝ) / n),
        Real.sin (ψ + 2 * Real.pi * (j : ℝ) / n)]) = v j.1 := by
      rw [toC_add, toC_smul, toC_ofC, hv_circle j.1 j.isLt.le]
      apply Complex.ext
      · rw [Complex.add_re, Complex.add_re, Complex.mul_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, exp_I_re, exp_I_im]
        simp [toC]
      · rw [Complex.add_im, Complex.add_im, Complex.mul_im, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, exp_I_re, exp_I_im]
        simp [toC]
    have hmemT : v j.1 ∈ S.image toC := by
      rw [← hT_eq]
      by_cases hj0 : j.1 = 0
      · rw [hj0, ← hv_n]
        exact Finset.mem_image_of_mem v (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      · exact Finset.mem_image_of_mem v (Finset.mem_Icc.mpr ⟨by omega, j.isLt.le⟩)
    rw [← htoC] at hmemT
    rcases Finset.mem_image.mp hmemT with ⟨q, hq, hqeq⟩
    dsimp only
    rwa [← toC_injective hqeq]

set_option maxHeartbeats 800000 in
private lemma upper_bound_and_rigidity {n : ℕ} (hn : 3 ≤ n)
    {S : Finset (EuclideanSpace ℝ (Fin 2))} (hS_card : S.card = n)
    (hθ_pos : 0 < smallestAngle S) :
    smallestAngle S ≤ Real.pi / n ∧
    (smallestAngle S = Real.pi / n → IsRegularPolygon n S) := by
  set θ := smallestAngle S
  let T : Finset ℂ := S.image toC
  have hT_card : T.card = n := by
    rw [Finset.card_image_of_injective _ toC_injective, hS_card]
  have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
  have hT_erase_ne : ∀ z : ℂ, (T.erase z).Nonempty := fun z => by
    have h1 : T.card - 1 ≤ (T.erase z).card := Finset.pred_card_le_card_erase
    exact Finset.card_pos.mp (by omega)
  -- Lower bound on angles of all distinct triples in T
  have hangle_ge : ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, a ≠ b → c ≠ b → a ≠ c →
      θ ≤ |((a - b) / (c - b)).arg| := by
    intro a ha b hb c hc hab hcb hac
    rcases Finset.mem_image.mp ha with ⟨a', ha', rfl⟩
    rcases Finset.mem_image.mp hb with ⟨b', hb', rfl⟩
    rcases Finset.mem_image.mp hc with ⟨c', hc', rfl⟩
    have hab' : a' ≠ b' := fun h => hab (congrArg toC h)
    have hbc' : b' ≠ c' := fun h => hcb (congrArg toC h.symm)
    have hac' : a' ≠ c' := fun h => hac (congrArg toC h)
    rw [← angle_eq_abs_arg hab' (Ne.symm hbc')]
    have hbdd : BddBelow {α : ℝ | ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
        α = EuclideanGeometry.angle x y z} := by
      refine ⟨0, ?_⟩
      rintro α ⟨x, _, y, _, z, _, _, _, _, rfl⟩
      exact EuclideanGeometry.angle_nonneg x y z
    exact csInf_le hbdd ⟨a', ha', b', hb', c', hc', hab', hbc', hac', rfl⟩
  have harg_ne_zero : ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, a ≠ b → c ≠ b → a ≠ c →
      ((a - b) / (c - b)).arg ≠ 0 := by
    intro a ha b hb c hc hab hcb hac h0
    have := hangle_ge a ha b hb c hc hab hcb hac
    rw [h0, abs_zero] at this
    linarith
  have harg_inj : ∀ b ∈ T, ∀ (u : ℂ), u ≠ 0 →
      Set.InjOn (fun p => ((p - b) / u).arg) (T.erase b : Set ℂ) := by
    intro b hb u hu p hp q hq heq
    by_contra hpq
    have hpT : p ∈ T := Finset.mem_of_mem_erase hp
    have hqT : q ∈ T := Finset.mem_of_mem_erase hq
    have hpb : p ≠ b := (Finset.mem_erase.mp hp).1
    have hqb : q ≠ b := (Finset.mem_erase.mp hq).1
    have h1 : (p - b) / u ≠ 0 := div_ne_zero (sub_ne_zero.mpr hpb) hu
    have h2 : (q - b) / u ≠ 0 := div_ne_zero (sub_ne_zero.mpr hqb) hu
    have hdiv : (p - b) / (q - b) = ((‖(p - b) / u‖ / ‖(q - b) / u‖ : ℝ) : ℂ) := by
      have hdiv0 : (p - b) / (q - b) = ((p - b) / u) / ((q - b) / u) := by
        field_simp [hu, sub_ne_zero.mpr hqb]
      rw [hdiv0]
      dsimp only at heq
      conv_lhs =>
        rw [← Complex.norm_mul_exp_arg_mul_I ((p - b) / u),
            ← Complex.norm_mul_exp_arg_mul_I ((q - b) / u), heq]
      rw [mul_div_mul_right _ _ (Complex.exp_ne_zero _)]
      push_cast; rfl
    have hpos : 0 < ‖(p - b) / u‖ / ‖(q - b) / u‖ :=
      div_pos (norm_pos_iff.mpr h1) (norm_pos_iff.mpr h2)
    have h0 : ((p - b) / (q - b)).arg = 0 := by rw [hdiv, arg_pos_real hpos]
    exact harg_ne_zero p hpT b hb q hqT hpb hqb hpq h0
  -- Choose v₀ minimizing (z.im, z.re) lexicographically
  let minIm := T.inf' hT_ne Complex.im
  let Tmin := T.filter fun z => z.im = minIm
  have hTmin_ne : Tmin.Nonempty := by
    rcases Finset.exists_mem_eq_inf' hT_ne Complex.im with ⟨z, hz, hzeq⟩
    exact ⟨z, Finset.mem_filter.mpr ⟨hz, hzeq.symm⟩⟩
  rcases Finset.exists_min_image Tmin Complex.re hTmin_ne with ⟨v₀, hv₀_min, hv₀_re⟩
  have hv₀_mem : v₀ ∈ T := (Finset.mem_filter.mp hv₀_min).1
  have hv₀_im : v₀.im = minIm := (Finset.mem_filter.mp hv₀_min).2
  have hv₀_lex : ∀ p ∈ T, p ≠ v₀ → v₀.im < p.im ∨ (v₀.im = p.im ∧ v₀.re < p.re) := by
    intro p hp hpne
    have him_le : v₀.im ≤ p.im := by rw [hv₀_im]; exact Finset.inf'_le Complex.im hp
    rcases lt_or_eq_of_le him_le with hlt | heq
    · exact Or.inl hlt
    · right
      refine ⟨heq, ?_⟩
      have hp_in : p ∈ Tmin := Finset.mem_filter.mpr ⟨hp, heq.symm.trans hv₀_im⟩
      have hre_le : v₀.re ≤ p.re := hv₀_re p hp_in
      rcases lt_or_eq_of_le hre_le with hlt' | heq'
      · exact hlt'
      · exact (hpne (Complex.ext heq'.symm heq.symm)).elim
  have hv₀_arg_bounds : ∀ p ∈ T, p ≠ v₀ → 0 ≤ (p - v₀).arg ∧ (p - v₀).arg < Real.pi := by
    intro p hp hpne
    rcases hv₀_lex p hp hpne with him | ⟨him, hre⟩
    · have h := arg_mem_Ioo_of_im_pos (show 0 < (p - v₀).im by simp; linarith)
      exact ⟨h.1.le, h.2⟩
    · have hpos : p - v₀ = ((p.re - v₀.re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [him]
      rw [hpos, arg_pos_real (by linarith)]
      exact ⟨le_rfl, Real.pi_pos⟩
  -- Define the Jarvis march step and abstract (v, φ) as opaque sequences
  obtain ⟨v, φ, hv0, hφ0, hφ_step_raw, hv_next_mem, hv_next_min_raw⟩ :
      ∃ (v : ℕ → ℂ) (φ : ℕ → ℝ),
        v 0 = v₀ ∧ φ 0 = 0 ∧
        (∀ m, φ (m + 1) = φ m + ((v (m + 1) - v m) / Complex.exp ((φ m : ℂ) * I)).arg) ∧
        (∀ m, v (m + 1) ∈ T.erase (v m)) ∧
        (∀ m, ∀ p ∈ T.erase (v m),
          ((v (m + 1) - v m) / Complex.exp ((φ m : ℂ) * I)).arg ≤
            ((p - v m) / Complex.exp ((φ m : ℂ) * I)).arg) := by
    let step : ℂ × ℝ → ℂ × ℝ := fun x =>
      let u := Complex.exp ((x.2 : ℂ) * I)
      let hmin := Finset.exists_min_image (T.erase x.1) (fun p => ((p - x.1) / u).arg) (hT_erase_ne x.1)
      let v' := hmin.choose
      (v', x.2 + ((v' - x.1) / u).arg)
    let seq : ℕ → ℂ × ℝ := fun m => Nat.rec (v₀, 0) (fun _ x => step x) m
    refine ⟨fun m => (seq m).1, fun m => (seq m).2, rfl, rfl, fun _ => rfl, ?_, ?_⟩
    · intro m
      exact (Finset.exists_min_image (T.erase (seq m).1)
        (fun p => ((p - (seq m).1) / Complex.exp (((seq m).2 : ℂ) * I)).arg)
        (hT_erase_ne (seq m).1)).choose_spec.1
    · intro m
      exact (Finset.exists_min_image (T.erase (seq m).1)
        (fun p => ((p - (seq m).1) / Complex.exp (((seq m).2 : ℂ) * I)).arg)
        (hT_erase_ne (seq m).1)).choose_spec.2
  let u : ℕ → ℂ := fun m => Complex.exp ((φ m : ℂ) * I)
  let β : ℕ → ℝ := fun m => ((v (m + 1) - v m) / u m).arg
  have hu0 : u 0 = 1 := by simp [u, hφ0]
  have hφ_step : ∀ m, φ (m + 1) = φ m + β m := hφ_step_raw
  have hv_next_min : ∀ m, ∀ p ∈ T.erase (v m), β m ≤ ((p - v m) / u m).arg := hv_next_min_raw
  have hv_mem : ∀ m, v m ∈ T := fun m => by
    cases m with
    | zero => rw [hv0]; exact hv₀_mem
    | succ k => exact Finset.mem_of_mem_erase (hv_next_mem k)
  have hv_ne_prev : ∀ m, v (m + 1) ≠ v m := fun m => (Finset.mem_erase.mp (hv_next_mem m)).1
  have hu_step : ∀ m, u (m + 1) = u m * Complex.exp ((β m : ℂ) * I) := fun m => by
    simp only [u, hφ_step, Complex.ofReal_add, add_mul, Complex.exp_add]
  have hv_vec : ∀ m, v (m + 1) - v m = (‖v (m + 1) - v m‖ : ℂ) * u (m + 1) := fun m => by
    have hnorm_u : ‖u m‖ = 1 := Complex.norm_exp_ofReal_mul_I (φ m)
    have h1 : (v (m + 1) - v m) / u m =
        (‖(v (m + 1) - v m) / u m‖ : ℂ) * Complex.exp ((β m : ℂ) * I) :=
      (Complex.norm_mul_exp_arg_mul_I _).symm
    rw [norm_div, hnorm_u, div_one] at h1
    have hmul := congrArg (u m * ·) h1
    rw [mul_div_cancel₀ _ (Complex.exp_ne_zero _)] at hmul
    rw [hu_step]
    calc v (m + 1) - v m
        = u m * ((‖v (m + 1) - v m‖ : ℂ) * Complex.exp ((β m : ℂ) * I)) := hmul
      _ = (‖v (m + 1) - v m‖ : ℂ) * (u m * Complex.exp ((β m : ℂ) * I)) := by ring
  -- Step 1: Inductive half-plane invariant for all m ≥ 1
  have hInv : ∀ m ≥ 1, ∀ p ∈ T, p ≠ v m → p ≠ v (m - 1) → 0 < ((p - v m) / u m).im := by
    intro m hm
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
    induction r with
    | zero =>
      intro p hp hp1 hp0
      simp only [Nat.add_sub_cancel] at hp0 ⊢
      have hβ0_bounds : 0 ≤ (v 1 - v 0).arg ∧ (v 1 - v 0).arg < Real.pi := by
        rw [hv0]; exact hv₀_arg_bounds (v 1) (hv_mem 1) (hv0 ▸ hv_ne_prev 0)
      have hp_bounds : 0 ≤ (p - v 0).arg ∧ (p - v 0).arg < Real.pi := by
        rw [hv0]; exact hv₀_arg_bounds p hp (hv0 ▸ hp0)
      have hβ0_eq : β 0 = (v 1 - v 0).arg := by simp [β, hu0]
      have hle : β 0 ≤ (p - v 0).arg := by
        have := hv_next_min 0 p (Finset.mem_erase.mpr ⟨hp0, hp⟩)
        simpa [hu0] using this
      have hne_arg : β 0 ≠ (p - v 0).arg := by
        intro heq
        have hinj := harg_inj (v 0) (hv_mem 0) (u 0) (Complex.exp_ne_zero _)
        have h1 : v 1 ∈ (T.erase (v 0) : Set ℂ) := hv_next_mem 0
        have h2 : p ∈ (T.erase (v 0) : Set ℂ) := Finset.mem_erase.mpr ⟨hp0, hp⟩
        exact hp1 (hinj h1 h2 (by simpa [β, hu0] using heq)).symm
      have hdiff_pos : 0 < (p - v 0).arg - β 0 := sub_pos.mpr (lt_of_le_of_ne hle hne_arg)
      have hdiff_lt : (p - v 0).arg - β 0 < Real.pi := by linarith [hp_bounds.2, hβ0_bounds.1]
      have hsub_u : (p - v 1) / u 1 = (p - v 0) / u 1 - (‖v 1 - v 0‖ : ℂ) := by
        have h1 : p - v 1 = (p - v 0) - (v 1 - v 0) := by ring
        conv_lhs => rw [h1, sub_div, hv_vec 0, mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]
      have hdiv_polar : (p - v 0) / u 1 =
          (‖p - v 0‖ : ℂ) * Complex.exp ((((p - v 0).arg - β 0 : ℝ) : ℂ) * I) := by
        conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (p - v 0)]
        have hu1 : u 1 = Complex.exp ((β 0 : ℂ) * I) := by simp [u, hφ_step, hφ0]
        rw [hu1, mul_div_assoc, ← Complex.exp_sub]
        congr 2; push_cast; ring
      rw [hsub_u, Complex.sub_im, Complex.ofReal_im, sub_zero, hdiv_polar,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, exp_I_im, exp_I_re, zero_mul, add_zero]
      exact mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hp0))
        (Real.sin_pos_of_pos_of_lt_pi hdiff_pos hdiff_lt)
    | succ k ih =>
      have hk_inv : ∀ p ∈ T, p ≠ v (k + 1) → p ≠ v k → 0 < ((p - v (k + 1)) / u (k + 1)).im :=
        ih (by omega)
      -- First show 0 < β (k + 1) < π
      have hprev_arg : ((v k - v (k + 1)) / u (k + 1)).arg = Real.pi := by
        have h1 : (v k - v (k + 1)) / u (k + 1) = -(‖v (k + 1) - v k‖ : ℂ) := by
          have : v k - v (k + 1) = -(v (k + 1) - v k) := by ring
          conv_lhs => rw [this, neg_div, hv_vec k, mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]
        rw [h1]
        exact arg_neg_real (norm_pos_iff.mpr (sub_ne_zero.mpr (hv_ne_prev k)))
      have hexists_other : ∃ q ∈ T, q ≠ v (k + 1) ∧ q ≠ v k := by
        have hcard2 : ((T.erase (v (k + 1))).erase (v k)).card ≥ 1 := by
          have h1 := Finset.pred_card_le_card_erase (s := T) (a := v (k + 1))
          have h2 := Finset.pred_card_le_card_erase (s := T.erase (v (k + 1))) (a := v k)
          omega
        rcases Finset.card_pos.mp (by omega : 0 < ((T.erase (v (k + 1))).erase (v k)).card) with ⟨q, hq⟩
        rw [Finset.mem_erase, Finset.mem_erase] at hq
        exact ⟨q, hq.2.2, hq.2.1, hq.1⟩
      have hβ_lt_pi : β (k + 1) < Real.pi := by
        rcases hexists_other with ⟨q, hqT, hq1, hq0⟩
        have hq_im := hk_inv q hqT hq1 hq0
        have hq_arg := arg_mem_Ioo_of_im_pos hq_im
        exact lt_of_le_of_lt (hv_next_min (k + 1) q (Finset.mem_erase.mpr ⟨hq1, hqT⟩)) hq_arg.2
      have hβ_pos : 0 < β (k + 1) := by
        by_cases heq : v (k + 2) = v k
        · have : β (k + 1) = Real.pi := by dsimp only [β]; rw [heq]; exact hprev_arg
          linarith
        · exact (arg_mem_Ioo_of_im_pos (hk_inv (v (k + 2)) (hv_mem (k + 2)) (hv_ne_prev (k + 1)) heq)).1
      intro p hp hp2 hp1
      simp only [Nat.add_sub_cancel] at hp1 ⊢
      have hle : β (k + 1) ≤ ((p - v (k + 1)) / u (k + 1)).arg :=
        hv_next_min (k + 1) p (Finset.mem_erase.mpr ⟨hp1, hp⟩)
      have hne_arg : β (k + 1) ≠ ((p - v (k + 1)) / u (k + 1)).arg := by
        intro heq
        have hinj := harg_inj (v (k + 1)) (hv_mem (k + 1)) (u (k + 1)) (Complex.exp_ne_zero _)
        exact hp2 (hinj (hv_next_mem (k + 1)) (Finset.mem_erase.mpr ⟨hp1, hp⟩) heq).symm
      have hdiff_pos : 0 < ((p - v (k + 1)) / u (k + 1)).arg - β (k + 1) :=
        sub_pos.mpr (lt_of_le_of_ne hle hne_arg)
      have hdiff_lt : ((p - v (k + 1)) / u (k + 1)).arg - β (k + 1) < Real.pi := by
        linarith [Complex.arg_le_pi ((p - v (k + 1)) / u (k + 1)), hβ_pos]
      have hsub_u : (p - v (k + 2)) / u (k + 2) =
          (p - v (k + 1)) / u (k + 2) - (‖v (k + 2) - v (k + 1)‖ : ℂ) := by
        have h1 : p - v (k + 2) = (p - v (k + 1)) - (v (k + 2) - v (k + 1)) := by ring
        conv_lhs => rw [h1, sub_div, hv_vec (k + 1), mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]
      have hdiv_polar : (p - v (k + 1)) / u (k + 2) =
          (‖(p - v (k + 1)) / u (k + 1)‖ : ℂ) *
            Complex.exp (((((p - v (k + 1)) / u (k + 1)).arg - β (k + 1) : ℝ) : ℂ) * I) := by
        rw [hu_step (k + 1), ← div_div]
        conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I ((p - v (k + 1)) / u (k + 1))]
        rw [mul_div_assoc, ← Complex.exp_sub]
        congr 2; push_cast; ring
      rw [hsub_u, Complex.sub_im, Complex.ofReal_im, sub_zero, hdiv_polar,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, exp_I_im, exp_I_re, zero_mul, add_zero]
      have hne0 : (p - v (k + 1)) / u (k + 1) ≠ 0 :=
        div_ne_zero (sub_ne_zero.mpr hp1) (Complex.exp_ne_zero _)
      exact mul_pos (norm_pos_iff.mpr hne0) (Real.sin_pos_of_pos_of_lt_pi hdiff_pos hdiff_lt)
  -- Helper properties for all m ≥ 1
  have hprev_arg : ∀ m ≥ 1, ((v (m - 1) - v m) / u m).arg = Real.pi := by
    intro m hm
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have h1 : (v r - v (r + 1)) / u (r + 1) = -(‖v (r + 1) - v r‖ : ℂ) := by
      have : v r - v (r + 1) = -(v (r + 1) - v r) := by ring
      conv_lhs => rw [this, neg_div, hv_vec r, mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]
    rw [h1]
    exact arg_neg_real (norm_pos_iff.mpr (sub_ne_zero.mpr (hv_ne_prev r)))
  have hβ_Ioo : ∀ m ≥ 1, 0 < β m ∧ β m < Real.pi := by
    intro m hm
    have hcard2 : 0 < ((T.erase (v m)).erase (v (m - 1))).card := by
      have h1 := Finset.pred_card_le_card_erase (s := T) (a := v m)
      have h2 := Finset.pred_card_le_card_erase (s := T.erase (v m)) (a := v (m - 1))
      omega
    rcases Finset.card_pos.mp hcard2 with ⟨q, hq⟩
    rw [Finset.mem_erase, Finset.mem_erase] at hq
    have hq_arg := arg_mem_Ioo_of_im_pos (hInv m hm q hq.2.2 hq.2.1 hq.1)
    have hlt : β m < Real.pi :=
      lt_of_le_of_lt (hv_next_min m q (Finset.mem_erase.mpr ⟨hq.2.1, hq.2.2⟩)) hq_arg.2
    have hpos : 0 < β m := by
      by_cases heq : v (m + 1) = v (m - 1)
      · have : β m = Real.pi := by dsimp only [β]; rw [heq]; exact hprev_arg m hm
        linarith
      · exact (arg_mem_Ioo_of_im_pos (hInv m hm (v (m + 1)) (hv_mem (m + 1)) (hv_ne_prev m) heq)).1
    exact ⟨hpos, hlt⟩
  have hv_ne_two : ∀ m ≥ 1, v (m + 1) ≠ v (m - 1) := by
    intro m hm heq
    have h1 : β m = Real.pi := by dsimp only [β]; rw [heq]; exact hprev_arg m hm
    linarith [(hβ_Ioo m hm).2]
  -- Triangle relation at step m ≥ 1: gives both 2θ ≤ β m and side equality when β m = 2θ
  have htri : ∀ m ≥ 1,
      let L₁ := ‖v m - v (m - 1)‖
      let L₂ := ‖v (m + 1) - v m‖
      let w : ℂ := (L₁ : ℂ) + (L₂ : ℂ) * Complex.exp ((β m : ℂ) * I)
      θ ≤ w.arg ∧ θ ≤ β m - w.arg ∧ 2 * θ ≤ β m := by
    intro m hm L₁ L₂ w
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
    have hL₁ : 0 < ‖v (r + 1) - v r‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hv_ne_prev r))
    have hL₂ : 0 < ‖v (r + 2) - v (r + 1)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hv_ne_prev (r + 1)))
    have hβ := hβ_Ioo (r + 1) (by omega)
    have htb := triangle_base_angles hL₁ hL₂ hβ.1 hβ.2
    have hL1_eq : L₁ = ‖v (r + 1) - v r‖ := by simp [L₁]
    have hL2_eq : L₂ = ‖v (r + 2) - v (r + 1)‖ := rfl
    have hw_def : w = (‖v (r + 1) - v r‖ : ℂ) + (‖v (r + 2) - v (r + 1)‖ : ℂ) * Complex.exp ((β (r + 1) : ℂ) * I) := by
      dsimp only [w]; rw [hL1_eq]
    dsimp only at htb
    rw [← hw_def] at htb
    have hw_eq : (v (r + 2) - v r) / u (r + 1) = w := by
      have h1 : v (r + 2) - v r = (v (r + 1) - v r) + (v (r + 2) - v (r + 1)) := by ring
      rw [h1, add_div, hv_vec r, hv_vec (r + 1), hu_step (r + 1), hw_def]
      have hu1 : u (r + 1) ≠ 0 := Complex.exp_ne_zero _
      field_simp [hu1]
    have hne_ac : v (r + 2) ≠ v r := hv_ne_two (r + 1) (by omega)
    have hratio1 : (v (r + 2) - v r) / (v (r + 1) - v r) = w / (L₁ : ℂ) := by
      rw [← hw_eq, hv_vec r, hL1_eq]
      have hu1 : u (r + 1) ≠ 0 := Complex.exp_ne_zero _
      have hL1C : (‖v (r + 1) - v r‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL₁.ne'
      field_simp [hu1, hL1C]
    have harg1 : ((v (r + 2) - v r) / (v (r + 1) - v r)).arg = w.arg := by
      rw [hratio1, hL1_eq]
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
      have : ((‖w‖ : ℂ) * Complex.exp ((w.arg : ℂ) * I)) / (‖v (r + 1) - v r‖ : ℂ) =
          ((‖w‖ / ‖v (r + 1) - v r‖ : ℝ) : ℂ) * Complex.exp ((w.arg : ℂ) * I) := by
        push_cast; ring
      rw [this]
      exact arg_of_polar (div_pos (norm_pos_iff.mpr htb.1) hL₁) (by linarith [Real.pi_pos, htb.2.1])
        (by linarith [hβ.2, htb.2.2.1])
    have hγ1 : θ ≤ w.arg := by
      have h := hangle_ge (v (r + 2)) (hv_mem (r + 2)) (v r) (hv_mem r) (v (r + 1)) (hv_mem (r + 1))
        hne_ac (hv_ne_prev r) (hv_ne_prev (r + 1))
      rw [harg1, abs_of_pos htb.2.1] at h
      exact h
    have hratio2 : (v r - v (r + 2)) / (v (r + 1) - v (r + 2)) =
        (w * Complex.exp (((-β (r + 1) : ℝ) : ℂ) * I)) / (L₂ : ℂ) := by
      have hnum : v r - v (r + 2) = -(v (r + 2) - v r) := by ring
      have hden : v (r + 1) - v (r + 2) = -(v (r + 2) - v (r + 1)) := by ring
      rw [hnum, hden, neg_div_neg_eq, ← hw_eq, hv_vec (r + 1), hu_step (r + 1)]
      have hu1 : u (r + 1) ≠ 0 := Complex.exp_ne_zero _
      have heβ : Complex.exp ((β (r + 1) : ℂ) * I) ≠ 0 := Complex.exp_ne_zero _
      have hL2C : (L₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL₂.ne'
      have hinv : Complex.exp (((-β (r + 1) : ℝ) : ℂ) * I) = (Complex.exp ((β (r + 1) : ℂ) * I))⁻¹ := by
        rw [← Complex.exp_neg]; congr 1; push_cast; ring
      rw [hinv]
      dsimp only [L₂]
      field_simp [hu1, heβ, hL2C]
    have harg2 : ((v r - v (r + 2)) / (v (r + 1) - v (r + 2))).arg = w.arg - β (r + 1) := by
      rw [hratio2]
      set w' := w * Complex.exp (((-β (r + 1) : ℝ) : ℂ) * I)
      have hw'_ne : w' ≠ 0 := mul_ne_zero htb.1 (Complex.exp_ne_zero _)
      have hw'_arg : w'.arg = w.arg - β (r + 1) := htb.2.2.2
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w', hw'_arg]
      have : ((‖w'‖ : ℂ) * Complex.exp (((w.arg - β (r + 1) : ℝ) : ℂ) * I)) / (L₂ : ℂ) =
          ((‖w'‖ / L₂ : ℝ) : ℂ) * Complex.exp (((w.arg - β (r + 1) : ℝ) : ℂ) * I) := by
        push_cast; ring
      rw [this]
      exact arg_of_polar (div_pos (norm_pos_iff.mpr hw'_ne) hL₂) (by linarith [htb.2.1, hβ.2])
        (by linarith [htb.2.2.1, Real.pi_pos])
    have hγ2 : θ ≤ β (r + 1) - w.arg := by
      have h := hangle_ge (v r) (hv_mem r) (v (r + 2)) (hv_mem (r + 2)) (v (r + 1)) (hv_mem (r + 1))
        hne_ac.symm (hv_ne_prev (r + 1)).symm (hv_ne_prev r).symm
      rw [harg2, abs_of_neg (by linarith [htb.2.2.1])] at h
      linarith
    exact ⟨hγ1, hγ2, by linarith⟩
  -- Step 2: Angle-sorting lower bound (n - 2) * θ ≤ π - β m for all m ≥ 1
  have hvertex_bound : ∀ m ≥ 1, ((n - 2 : ℕ) : ℝ) * θ ≤ Real.pi - β m := by
    intro m hm
    let f : ℂ → ℝ := fun p => ((p - v m) / u m).arg
    let A : Finset ℝ := (T.erase (v m)).image f
    have hinj : Set.InjOn f (T.erase (v m) : Set ℂ) := harg_inj (v m) (hv_mem m) (u m) (Complex.exp_ne_zero _)
    have hA_card : A.card = n - 1 := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem (hv_mem m), hT_card]
    let e : Fin (n - 1) ↪o ℝ := A.orderEmbOfFin hA_card
    have he_mem : ∀ i : Fin (n - 1), e i ∈ A := fun i => A.orderEmbOfFin_mem hA_card i
    have he_step : ∀ (r : ℕ) (hr : r + 1 < n - 1),
        θ ≤ e ⟨r + 1, hr⟩ - e ⟨r, by omega⟩ := by
      intro r hr
      rcases Finset.mem_image.mp (he_mem ⟨r, by omega⟩) with ⟨p₁, hp₁, hfp₁⟩
      rcases Finset.mem_image.mp (he_mem ⟨r + 1, hr⟩) with ⟨p₂, hp₂, hfp₂⟩
      have hlt : e ⟨r, by omega⟩ < e ⟨r + 1, hr⟩ := e.strictMono (by simp)
      have hp₁₂ : p₂ ≠ p₁ := fun heq => by subst heq; linarith
      have hp₁T : p₁ ∈ T := Finset.mem_of_mem_erase hp₁
      have hp₂T : p₂ ∈ T := Finset.mem_of_mem_erase hp₂
      have hp₁ne : p₁ ≠ v m := (Finset.mem_erase.mp hp₁).1
      have hp₂ne : p₂ ≠ v m := (Finset.mem_erase.mp hp₂).1
      have hlo1 : β m ≤ f p₁ := hv_next_min m p₁ hp₁
      have hhi2 : f p₂ ≤ Real.pi := Complex.arg_le_pi _
      have hβ_pos := (hβ_Ioo m hm).1
      have hdiff_pos : 0 < f p₂ - f p₁ := by linarith
      have hdiff_lt : f p₂ - f p₁ < Real.pi := by linarith
      have hdiv : (p₂ - v m) / (p₁ - v m) =
          ((‖(p₂ - v m) / u m‖ / ‖(p₁ - v m) / u m‖ : ℝ) : ℂ) *
            Complex.exp (((f p₂ - f p₁ : ℝ) : ℂ) * I) := by
        have h0 : (p₂ - v m) / (p₁ - v m) = ((p₂ - v m) / u m) / ((p₁ - v m) / u m) := by
          have hum : u m ≠ 0 := Complex.exp_ne_zero _
          field_simp [hum, sub_ne_zero.mpr hp₁ne]
        rw [h0]
        conv_lhs =>
          rw [← Complex.norm_mul_exp_arg_mul_I ((p₂ - v m) / u m),
              ← Complex.norm_mul_exp_arg_mul_I ((p₁ - v m) / u m)]
        have h1 : Complex.exp (((f p₂ : ℝ) : ℂ) * I) / Complex.exp (((f p₁ : ℝ) : ℂ) * I) =
            Complex.exp (((f p₂ - f p₁ : ℝ) : ℂ) * I) := by
          rw [← Complex.exp_sub]; congr 1; push_cast; ring
        dsimp only [f] at h1 ⊢
        rw [mul_div_mul_comm, h1]
        push_cast; rfl
      have hpos : 0 < ‖(p₂ - v m) / u m‖ / ‖(p₁ - v m) / u m‖ :=
        div_pos (norm_pos_iff.mpr (div_ne_zero (sub_ne_zero.mpr hp₂ne) (Complex.exp_ne_zero _)))
          (norm_pos_iff.mpr (div_ne_zero (sub_ne_zero.mpr hp₁ne) (Complex.exp_ne_zero _)))
      have harg : ((p₂ - v m) / (p₁ - v m)).arg = f p₂ - f p₁ := by
        rw [hdiv]
        exact arg_of_polar hpos (by linarith [Real.pi_pos]) hdiff_lt.le
      have hge := hangle_ge p₂ hp₂T (v m) (hv_mem m) p₁ hp₁T hp₂ne hp₁ne hp₁₂
      rw [harg, abs_of_pos hdiff_pos] at hge
      linarith
    have hind : ∀ (r : ℕ) (hr : r < n - 1), e ⟨0, by omega⟩ + (r : ℝ) * θ ≤ e ⟨r, hr⟩ := by
      intro r
      induction r with
      | zero => intro _; simp
      | succ r ih =>
        intro hr
        have h1 := ih (by omega)
        have h2 := he_step r hr
        push_cast
        linarith
    have h0_ge : β m ≤ e ⟨0, by omega⟩ := by
      rcases Finset.mem_image.mp (he_mem ⟨0, by omega⟩) with ⟨p, hp, hfp⟩
      rw [← hfp]
      exact hv_next_min m p hp
    have hlast_le : e ⟨n - 2, by omega⟩ ≤ Real.pi := by
      rcases Finset.mem_image.mp (he_mem ⟨n - 2, by omega⟩) with ⟨p, _, hfp⟩
      rw [← hfp]
      exact Complex.arg_le_pi _
    have hfinal := hind (n - 2) (by omega)
    linarith
  -- Step 3: Find the unique k ≥ 1 with φ k < 2π ≤ φ (k + 1)
  have hφ_grow : ∀ m ≥ 1, φ 1 + ((m - 1 : ℕ) : ℝ) * (2 * θ) ≤ φ m := by
    intro m hm
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    induction r with
    | zero => simp
    | succ r ih =>
      have h1 := ih (by omega)
      have h2 := (htri (r + 1) (by omega)).2.2
      rw [hφ_step (r + 1)]
      push_cast
      linarith
  have hφ1_bounds : 0 ≤ φ 1 ∧ φ 1 < Real.pi := by
    have h := hv₀_arg_bounds (v 1) (hv_mem 1) (hv0 ▸ hv_ne_prev 0)
    rw [hφ_step 0, hφ0, zero_add]
    dsimp only [β]
    rw [hu0, div_one, hv0]
    exact h
  have hex_k : ∃ m : ℕ, 1 ≤ m ∧ 2 * Real.pi ≤ φ (m + 1) := by
    rcases exists_nat_gt (2 * Real.pi / (2 * θ)) with ⟨M, hM⟩
    refine ⟨M + 1, by omega, ?_⟩
    have h1 := hφ_grow (M + 2) (by omega)
    have h2 : 2 * Real.pi < (M : ℝ) * (2 * θ) := (div_lt_iff₀ (by linarith)).mp hM
    have h3 : ((M + 2 - 1 : ℕ) : ℝ) = (M : ℝ) + 1 := by
      have : M + 2 - 1 = M + 1 := by omega
      rw [this]; push_cast; rfl
    rw [h3] at h1
    linarith
  classical
  let k := Nat.find hex_k
  have hk_spec : 1 ≤ k ∧ 2 * Real.pi ≤ φ (k + 1) := Nat.find_spec hex_k
  have hk_ge1 : 1 ≤ k := hk_spec.1
  have hφk1_ge : 2 * Real.pi ≤ φ (k + 1) := hk_spec.2
  have hφk_lt : φ k < 2 * Real.pi := by
    by_cases hk1 : k = 1
    · rw [hk1]; linarith [hφ1_bounds.2, Real.pi_pos]
    · have hmin := Nat.find_min hex_k (show k - 1 < k by omega)
      push Not at hmin
      have h := hmin (by omega)
      rwa [show k - 1 + 1 = k by omega] at h
  -- Step 4: Prove v k = v 0, φ (k + 1) = φ 1 + 2π, and v (k + 1) = v 1
  have hvk_eq : v k = v 0 := by
    by_contra hne
    set α := ((v 0 - v k) / u k).arg
    have hβle : β k ≤ α := hv_next_min k (v 0) (Finset.mem_erase.mpr ⟨Ne.symm hne, hv_mem 0⟩)
    have hαle : α ≤ Real.pi := Complex.arg_le_pi _
    set ψ := φ k + α - 2 * Real.pi
    have hψ_lo : 0 ≤ ψ := by dsimp only [ψ]; rw [hφ_step] at hφk1_ge; linarith
    have hψ_hi : ψ < Real.pi := by dsimp only [ψ]; linarith
    have hvec : v 0 - v k = (‖v 0 - v k‖ : ℂ) * Complex.exp ((ψ : ℂ) * I) := by
      have h1 : (v 0 - v k) / u k = (‖(v 0 - v k) / u k‖ : ℂ) * Complex.exp ((α : ℂ) * I) :=
        (Complex.norm_mul_exp_arg_mul_I _).symm
      rw [norm_div, Complex.norm_exp_ofReal_mul_I, div_one] at h1
      have h2 : u k * ((v 0 - v k) / u k) = u k * ((‖v 0 - v k‖ : ℂ) * Complex.exp ((α : ℂ) * I)) :=
        congrArg (u k * ·) h1
      rw [mul_div_cancel₀ _ (Complex.exp_ne_zero _)] at h2
      conv_lhs => rw [h2]
      have heq : u k * Complex.exp ((α : ℂ) * I) = Complex.exp ((ψ : ℂ) * I) := by
        dsimp only [u, ψ]
        rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
        refine ⟨1, ?_⟩
        push_cast; ring
      rw [← heq]; ring
    have hnorm_pos : 0 < ‖v 0 - v k‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
    have hre_eq : (v 0 - v k).re = ‖v 0 - v k‖ * Real.cos ψ := by
      conv_lhs => rw [hvec]
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, exp_I_re, exp_I_im]; ring
    have him_eq : (v 0 - v k).im = ‖v 0 - v k‖ * Real.sin ψ := by
      conv_lhs => rw [hvec]
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, exp_I_re, exp_I_im]; ring
    rcases eq_or_lt_of_le hψ_lo with hψ0 | hψ_pos
    · have him0 : (v 0 - v k).im = 0 := by rw [him_eq, ← hψ0, Real.sin_zero, mul_zero]
      have hre_pos : 0 < (v 0 - v k).re := by rw [hre_eq, ← hψ0, Real.cos_zero, mul_one]; exact hnorm_pos
      rcases hv₀_lex (v k) (hv_mem k) (hv0 ▸ hne) with him' | ⟨_, hre'⟩
      · simp only [hv0, Complex.sub_im] at him0; linarith
      · simp only [hv0, Complex.sub_re] at hre_pos; linarith
    · have him_pos : 0 < (v 0 - v k).im := by
        rw [him_eq]; exact mul_pos hnorm_pos (Real.sin_pos_of_pos_of_lt_pi hψ_pos hψ_hi)
      rcases hv₀_lex (v k) (hv_mem k) (hv0 ▸ hne) with him' | ⟨him', _⟩
      · simp only [hv0, Complex.sub_im] at him_pos; linarith
      · simp only [hv0, Complex.sub_im] at him_pos; linarith
  have hφk1_eq : φ (k + 1) = φ 1 + 2 * Real.pi := by
    -- Upper bound: compare β k with α₁ = arg((v 1 - v 0) / u k)
    set α₁ := ((v 1 - v k) / u k).arg
    have hβle : β k ≤ α₁ := hv_next_min k (v 1) (Finset.mem_erase.mpr ⟨by rw [hvk_eq]; exact hv_ne_prev 0, hv_mem 1⟩)
    have hα₁_le : α₁ ≤ Real.pi := Complex.arg_le_pi _
    have h1_lo : 2 * Real.pi ≤ φ k + α₁ := by rw [hφ_step] at hφk1_ge; linarith
    have h1_hi : φ k + α₁ < 3 * Real.pi := by linarith
    have hexp1 : Complex.exp (((φ k + α₁ - 2 * Real.pi : ℝ) : ℂ) * I) = Complex.exp ((φ 1 : ℂ) * I) := by
      have hv1_a : v 1 - v k = (‖v 1 - v k‖ : ℂ) * Complex.exp (((φ k + α₁ - 2 * Real.pi : ℝ) : ℂ) * I) := by
        have h1 : (v 1 - v k) / u k = (‖(v 1 - v k) / u k‖ : ℂ) * Complex.exp ((α₁ : ℂ) * I) :=
          (Complex.norm_mul_exp_arg_mul_I _).symm
        rw [norm_div, Complex.norm_exp_ofReal_mul_I, div_one] at h1
        have h2 : u k * ((v 1 - v k) / u k) = u k * ((‖v 1 - v k‖ : ℂ) * Complex.exp ((α₁ : ℂ) * I)) :=
          congrArg (u k * ·) h1
        rw [mul_div_cancel₀ _ (Complex.exp_ne_zero _)] at h2
        conv_lhs => rw [h2]
        have heq : u k * Complex.exp ((α₁ : ℂ) * I) =
            Complex.exp (((φ k + α₁ - 2 * Real.pi : ℝ) : ℂ) * I) := by
          dsimp only [u]
          rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
          refine ⟨1, ?_⟩
          push_cast; ring
        rw [← heq]; ring
      have hv1_b : v 1 - v k = (‖v 1 - v k‖ : ℂ) * Complex.exp ((φ 1 : ℂ) * I) := by
        rw [hvk_eq]; exact hv_vec 0
      have hne0 : (‖v 1 - v k‖ : ℂ) ≠ 0 := by
        rw [hvk_eq]
        exact Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr (hv_ne_prev 0))).ne'
      exact mul_left_cancel₀ hne0 (hv1_a.symm.trans hv1_b)
    have hα₁_eq : φ k + α₁ - 2 * Real.pi = φ 1 := by
      rw [Complex.exp_eq_exp_iff_exists_int] at hexp1
      rcases hexp1 with ⟨m, hm⟩
      have him := congrArg Complex.im hm
      simp at him
      have hpi := Real.pi_pos
      have hm_lt : (m : ℝ) < 1 := by nlinarith [hφ1_bounds.1]
      have hm_gt : (-1 : ℝ) < (m : ℝ) := by nlinarith [hφ1_bounds.2]
      have hm0 : m = 0 := by
        have h1 : m < 1 := by exact_mod_cast hm_lt
        have h2 : -1 < m := by exact_mod_cast hm_gt
        omega
      subst hm0; simpa using him
    have hupper : φ (k + 1) ≤ φ 1 + 2 * Real.pi := by rw [hφ_step]; linarith
    -- Lower bound: arg(v (k + 1) - v 0) = φ (k + 1) - 2π ≥ β 0 = φ 1
    set ψ' := φ (k + 1) - 2 * Real.pi
    have hψ'_lo : 0 ≤ ψ' := by dsimp only [ψ']; linarith
    have hψ'_hi : ψ' < Real.pi := by dsimp only [ψ']; linarith [hφ1_bounds.2]
    have hvec' : v (k + 1) - v 0 = (‖v (k + 1) - v 0‖ : ℂ) * Complex.exp ((ψ' : ℂ) * I) := by
      rw [← hvk_eq]
      conv_lhs => rw [hv_vec k]
      congr 1
      dsimp only [u, ψ']
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨1, ?_⟩
      push_cast; ring
    have harg' : (v (k + 1) - v 0).arg = ψ' := by
      rw [hvec']
      have hne : v (k + 1) ≠ v 0 := by rw [← hvk_eq]; exact hv_ne_prev k
      exact arg_of_polar (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) (by linarith [Real.pi_pos]) hψ'_hi.le
    have hlower : φ 1 ≤ ψ' := by
      have hne : v (k + 1) ≠ v 0 := by rw [← hvk_eq]; exact hv_ne_prev k
      have hmin := hv_next_min 0 (v (k + 1)) (Finset.mem_erase.mpr ⟨hne, hv_mem (k + 1)⟩)
      simp only [hu0, div_one, harg'] at hmin
      have : φ 1 = β 0 := by simp [hφ_step, hφ0]
      linarith
    linarith
  have hvk1_eq : v (k + 1) = v 1 := by
    have hinj := harg_inj (v 0) (hv_mem 0) (u 0) (Complex.exp_ne_zero _)
    have hne : v (k + 1) ≠ v 0 := by rw [← hvk_eq]; exact hv_ne_prev k
    have h1 : v (k + 1) ∈ (T.erase (v 0) : Set ℂ) := Finset.mem_erase.mpr ⟨hne, hv_mem (k + 1)⟩
    have h2 : v 1 ∈ (T.erase (v 0) : Set ℂ) := hv_next_mem 0
    apply hinj h1 h2
    simp only [hu0, div_one]
    have hvec1 : v (k + 1) - v 0 = (‖v (k + 1) - v 0‖ : ℂ) * Complex.exp ((φ 1 : ℂ) * I) := by
      rw [← hvk_eq]
      conv_lhs => rw [hv_vec k]
      congr 1
      dsimp only [u]
      rw [hφk1_eq, Complex.exp_eq_exp_iff_exists_int]
      refine ⟨1, ?_⟩
      push_cast; ring
    have hvec2 : v 1 - v 0 = (‖v 1 - v 0‖ : ℂ) * Complex.exp ((φ 1 : ℂ) * I) := hv_vec 0
    rw [hvec1, hvec2]
    rw [arg_of_polar (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) (by linarith [Real.pi_pos, hφ1_bounds.1]) hφ1_bounds.2.le,
        arg_of_polar (norm_pos_iff.mpr (sub_ne_zero.mpr (hv_ne_prev 0))) (by linarith [Real.pi_pos, hφ1_bounds.1]) hφ1_bounds.2.le]
  -- Telescoping sum of β m for m = 1..k equals 2π
  have hsum_β : ∑ m ∈ Finset.Icc 1 k, β m = 2 * Real.pi := by
    have htele : ∀ r : ℕ, ∑ m ∈ Finset.Icc 1 r, β m = φ (r + 1) - φ 1 := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ih, hφ_step (r + 1)]
        ring
    rw [htele k, hφk1_eq]
    ring
  -- Step 5: k ≥ 3 and v 1, ..., v k are pairwise distinct (hence k ≤ n)
  have hk_ge3 : 3 ≤ k := by
    have hlt : ∑ m ∈ Finset.Icc 1 k, β m < ∑ _m ∈ Finset.Icc 1 k, Real.pi := by
      refine Finset.sum_lt_sum_of_nonempty ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk_ge1⟩⟩ ?_
      intro m hm
      exact (hβ_Ioo m (Finset.mem_Icc.mp hm).1).2
    rw [hsum_β, Finset.sum_const, Nat.card_Icc, show k + 1 - 1 = k by omega, nsmul_eq_mul] at hlt
    have hk_gt2 : (2 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos]
    have : 2 < k := by exact_mod_cast hk_gt2
    omega
  have hφ_strictMono : ∀ a b, 1 ≤ a → a < b → φ a < φ b := by
    intro a b ha hab
    obtain ⟨d, rfl⟩ : ∃ d, b = a + d + 1 := ⟨b - a - 1, by omega⟩
    induction d with
    | zero =>
      rw [add_zero, hφ_step]
      linarith [(hβ_Ioo a ha).1]
    | succ d ih =>
      have h1 := ih (by omega)
      rw [show a + (d + 1) + 1 = (a + d + 1) + 1 by omega, hφ_step]
      linarith [(hβ_Ioo (a + d + 1) (by omega)).1]
  have hφ_mono : ∀ a b, 1 ≤ a → a ≤ b → φ a ≤ φ b := fun a b ha hab => by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact (hφ_strictMono a b ha hlt).le
  have hv_inj_Icc : Set.InjOn v (Finset.Icc 1 k : Set ℕ) := by
    have hlt_ne : ∀ i j, 1 ≤ i → i < j → j ≤ k → v i ≠ v j := by
      intro i j hi hij hjk heq
      have hji1 : j ≠ i + 1 := fun h => hv_ne_prev i (h ▸ heq.symm)
      have hi1_lt_j : i + 1 < j := by omega
      have hφ_i1_lt_j : φ (i + 1) < φ j := hφ_strictMono (i + 1) j (by omega) hi1_lt_j
      have hnot_1k : ¬ (i = 1 ∧ j = k) := by
        rintro ⟨rfl, rfl⟩
        rw [hvk_eq] at heq
        exact hv_ne_prev 0 heq
      have hφ_gap_lt : φ (j + 1) - φ i < 2 * Real.pi := by
        by_cases hi1 : i = 1
        · have hj_lt_k : j < k := by omega
          have h1 : φ (j + 1) < φ (k + 1) := hφ_strictMono (j + 1) (k + 1) (by omega) (by omega)
          rw [hφk1_eq] at h1
          rw [hi1]
          linarith
        · have h1 : φ 1 < φ i := hφ_strictMono 1 i le_rfl (by omega)
          have h2 : φ (j + 1) ≤ φ (k + 1) := hφ_mono (j + 1) (k + 1) (by omega) (by omega)
          rw [hφk1_eq] at h2
          linarith
      -- Half-plane at step j applied to v (i + 1)
      have him_j_nn : 0 ≤ ((v (i + 1) - v j) / u j).im := by
        by_cases hprev : v (i + 1) = v (j - 1)
        · rw [hprev]
          obtain ⟨r, hr⟩ : ∃ r, j = r + 1 := ⟨j - 1, by omega⟩
          rw [hr]
          simp only [Nat.add_sub_cancel]
          have h1 : (v r - v (r + 1)) / u (r + 1) = -(‖v (r + 1) - v r‖ : ℂ) := by
            have : v r - v (r + 1) = -(v (r + 1) - v r) := by ring
            conv_lhs => rw [this, neg_div, hv_vec r, mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]
          rw [h1]; simp
        · exact (hInv j (by omega) (v (i + 1)) (hv_mem (i + 1)) (by rw [← heq]; exact hv_ne_prev i) hprev).le
      have hsin1_nn : 0 ≤ Real.sin (φ (i + 1) - φ j) := by
        have h1 : (v (i + 1) - v j) / u j =
            (‖v (i + 1) - v i‖ : ℂ) * Complex.exp (((φ (i + 1) - φ j : ℝ) : ℂ) * I) := by
          conv_lhs => rw [← heq, hv_vec i, mul_div_assoc]
          congr 1
          dsimp only [u]
          rw [← Complex.exp_sub]; congr 1; push_cast; ring
        rw [h1, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, exp_I_im, exp_I_re,
          zero_mul, add_zero] at him_j_nn
        have hpos : 0 < ‖v (i + 1) - v i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hv_ne_prev i))
        nlinarith
      have hφj_ge : φ (i + 1) + Real.pi ≤ φ j := by
        by_contra hlt
        push Not at hlt
        have hpos : 0 < Real.sin (φ j - φ (i + 1)) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        have hneg : Real.sin (φ (i + 1) - φ j) = -Real.sin (φ j - φ (i + 1)) := by
          rw [← Real.sin_neg]; congr 1; ring
        linarith
      -- Half-plane at step i applied to v (j + 1)
      have him_i_nn : 0 ≤ ((v (j + 1) - v i) / u i).im := by
        by_cases hprev : v (j + 1) = v (i - 1)
        · rw [hprev]
          obtain ⟨r, hr⟩ : ∃ r, i = r + 1 := ⟨i - 1, by omega⟩
          rw [hr]
          simp only [Nat.add_sub_cancel]
          have h1 : (v r - v (r + 1)) / u (r + 1) = -(‖v (r + 1) - v r‖ : ℂ) := by
            have : v r - v (r + 1) = -(v (r + 1) - v r) := by ring
            conv_lhs => rw [this, neg_div, hv_vec r, mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]
          rw [h1]; simp
        · exact (hInv i hi (v (j + 1)) (hv_mem (j + 1)) (by rw [heq]; exact hv_ne_prev j) hprev).le
      have hsin2_nn : 0 ≤ Real.sin (φ (j + 1) - φ i) := by
        have h1 : (v (j + 1) - v i) / u i =
            (‖v (j + 1) - v j‖ : ℂ) * Complex.exp (((φ (j + 1) - φ i : ℝ) : ℂ) * I) := by
          conv_lhs => rw [heq, hv_vec j, mul_div_assoc]
          congr 1
          dsimp only [u]
          rw [← Complex.exp_sub]; congr 1; push_cast; ring
        rw [h1, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, exp_I_im, exp_I_re,
          zero_mul, add_zero] at him_i_nn
        have hpos : 0 < ‖v (j + 1) - v j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hv_ne_prev j))
        nlinarith
      have hφ_gt_pi : Real.pi < φ (j + 1) - φ i := by
        have h1 : φ i < φ (i + 1) := hφ_strictMono i (i + 1) hi (by omega)
        have h2 : φ j < φ (j + 1) := hφ_strictMono j (j + 1) (by omega) (by omega)
        linarith
      have hpos_sin : 0 < Real.sin (φ (j + 1) - φ i - Real.pi) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hneg_sin : Real.sin (φ (j + 1) - φ i) = -Real.sin (φ (j + 1) - φ i - Real.pi) := by
        have := Real.sin_add_pi (φ (j + 1) - φ i - Real.pi)
        rw [sub_add_cancel] at this
        exact this
      linarith
    intro i hi j hj heq
    simp only [Finset.coe_Icc, Set.mem_Icc] at hi hj
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact (hlt_ne i j hi.1 hlt hj.2 heq).elim
    · rfl
    · exact (hlt_ne j i hj.1 hgt hi.2 heq.symm).elim
  have himg_sub : (Finset.Icc 1 k).image v ⊆ T := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨m, _, rfl⟩
    exact hv_mem m
  have himg_card : ((Finset.Icc 1 k).image v).card = k := by
    rw [Finset.card_image_of_injOn hv_inj_Icc, Nat.card_Icc]
    omega
  have hk_le_n : k ≤ n := by
    rw [← hT_card, ← himg_card]
    exact Finset.card_le_card himg_sub
  -- Step 6: Sum vertex bounds over m = 1..k to prove θ ≤ π / n
  have hsum_bound : (k : ℝ) * ((n - 2 : ℕ) : ℝ) * θ ≤ ((k : ℝ) - 2) * Real.pi := by
    have h1 : ∑ _m ∈ Finset.Icc 1 k, ((n - 2 : ℕ) : ℝ) * θ ≤
        ∑ m ∈ Finset.Icc 1 k, (Real.pi - β m) := by
      refine Finset.sum_le_sum fun m hm => hvertex_bound m (Finset.mem_Icc.mp hm).1
    rw [Finset.sum_const, Nat.card_Icc, show k + 1 - 1 = k by omega, nsmul_eq_mul,
        Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, show k + 1 - 1 = k by omega,
        nsmul_eq_mul, hsum_β] at h1
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hθ_le : θ ≤ Real.pi / n := by
    have hn2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    rw [hn2] at hsum_bound
    have hk_le_nR : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_le_n
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have h1 : ((k : ℝ) - 2) * (n : ℝ) ≤ (k : ℝ) * ((n : ℝ) - 2) := by nlinarith
    have h2 : (k : ℝ) * ((n : ℝ) - 2) * θ ≤ (k : ℝ) * ((n : ℝ) - 2) * (Real.pi / n) := by
      have h3 : ((k : ℝ) - 2) * Real.pi ≤ (k : ℝ) * ((n : ℝ) - 2) * (Real.pi / n) := by
        rw [mul_div_assoc', le_div_iff₀ hn_pos]
        nlinarith [Real.pi_pos]
      linarith
    have hkn_pos : 0 < (k : ℝ) * ((n : ℝ) - 2) := mul_pos hk_pos hn2_pos
    nlinarith
  refine ⟨hθ_le, ?_⟩
  -- Step 7: Rigidity when θ = π / n
  intro hθ_eq
  have hn2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have hk_eq_n : k = n := by
    rw [hθ_eq, hn2] at hsum_bound
    have hmul : (k : ℝ) * ((n : ℝ) - 2) * Real.pi ≤ ((k : ℝ) - 2) * Real.pi * (n : ℝ) := by
      have := mul_le_mul_of_nonneg_right hsum_bound hn_pos.le
      have hne : (n : ℝ) ≠ 0 := hn_pos.ne'
      have hsimp : (k : ℝ) * ((n : ℝ) - 2) * (Real.pi / n) * n =
          (k : ℝ) * ((n : ℝ) - 2) * Real.pi := by field_simp [hne]
      linarith
    have hge : (n : ℝ) ≤ (k : ℝ) := by nlinarith [Real.pi_pos]
    have hgeN : n ≤ k := by exact_mod_cast hge
    omega
  have hT_eq_img : (Finset.Icc 1 n).image v = T := by
    apply Finset.eq_of_subset_of_card_le
    · rw [← hk_eq_n]; exact himg_sub
    · rw [← hk_eq_n, himg_card, hT_card, hk_eq_n]
  have hβ_eq : ∀ m ∈ Finset.Icc 1 n, β m = 2 * Real.pi / n := by
    have hβ_le : ∀ m ∈ Finset.Icc 1 n, β m ≤ 2 * Real.pi / n := by
      intro m hm
      have hb := hvertex_bound m (Finset.mem_Icc.mp hm).1
      rw [hθ_eq, hn2] at hb
      have hne : (n : ℝ) ≠ 0 := hn_pos.ne'
      have : ((n : ℝ) - 2) * (Real.pi / n) = Real.pi - 2 * Real.pi / n := by
        field_simp [hne]
      linarith
    have hsum_zero : ∑ m ∈ Finset.Icc 1 n, (2 * Real.pi / n - β m) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, show n + 1 - 1 = n by omega,
        nsmul_eq_mul, ← hk_eq_n, hsum_β, hk_eq_n]
      have hne : (n : ℝ) ≠ 0 := hn_pos.ne'
      field_simp [hne]; ring
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun m hm => sub_nonneg.mpr (hβ_le m hm))).mp hsum_zero
    intro m hm
    linarith [hall m hm]
  -- Equal side lengths
  have hside_step : ∀ m ∈ Finset.Icc 1 n, ‖v (m + 1) - v m‖ = ‖v m - v (m - 1)‖ := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have ht := htri m hm1
    have hβm := hβ_eq m hm
    dsimp only at ht
    rw [hθ_eq, hβm] at ht
    have harg_half :
        ((‖v m - v (m - 1)‖ : ℂ) +
          (‖v (m + 1) - v m‖ : ℂ) * Complex.exp (((2 * Real.pi / n : ℝ) : ℂ) * I)).arg =
        (2 * Real.pi / n) / 2 := by
      have h1 : Real.pi / n ≤ ((‖v m - v (m - 1)‖ : ℂ) +
          (‖v (m + 1) - v m‖ : ℂ) * Complex.exp (((2 * Real.pi / n : ℝ) : ℂ) * I)).arg := ht.1
      have h2 : Real.pi / n ≤ 2 * Real.pi / n - ((‖v m - v (m - 1)‖ : ℂ) +
          (‖v (m + 1) - v m‖ : ℂ) * Complex.exp (((2 * Real.pi / n : ℝ) : ℂ) * I)).arg := ht.2.1
      have hdiv : (2 * Real.pi / (n : ℝ)) / 2 = Real.pi / (n : ℝ) := by ring
      linarith
    have hβ0 : 0 < 2 * Real.pi / n := by positivity
    have hβpi : 2 * Real.pi / n < Real.pi := by
      rw [div_lt_iff₀ hn_pos]
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith [Real.pi_pos]
    exact eq_of_triangle_arg_half hβ0 hβpi harg_half
  set s := ‖v 1 - v 0‖
  have hs_pos : 0 < s := norm_pos_iff.mpr (sub_ne_zero.mpr (hv_ne_prev 0))
  have hside_all : ∀ m ≤ n, ‖v (m + 1) - v m‖ = s := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      have h1 := hside_step (m + 1) (Finset.mem_Icc.mpr ⟨by omega, hm⟩)
      simp only [Nat.add_sub_cancel] at h1
      rw [h1, ih (by omega)]
  have hφ_all : ∀ m ≤ n, φ (m + 1) = φ 1 + (m : ℝ) * (2 * Real.pi / n) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [hφ_step (m + 1), ih (by omega), hβ_eq (m + 1) (Finset.mem_Icc.mpr ⟨by omega, hm⟩)]
      push_cast; ring
  -- Place vertices on the circle via standalone helper lemma
  exact regularPolygon_of_sides_and_angles (φ1 := φ 1) hn hs_pos hT_eq_img (hk_eq_n ▸ hvk_eq) fun m hm => by
    have h1 := hv_vec m
    rw [hside_all m hm.le] at h1
    have h2 : u (m + 1) = Complex.exp (((φ 1 + (m : ℝ) * (2 * Real.pi / n) : ℝ) : ℂ) * I) := by
      dsimp only [u]; rw [hφ_all m hm.le]
    rwa [h2] at h1

end ProofMo297137

theorem OMA.solution : type_of% @OMA.S_mo_297137.main := by
  open OMA.S_mo_297137 ProofMo297137 in
  intro n hn
  have hpi_pos : 0 < Real.pi / n := div_pos Real.pi_pos (Nat.cast_pos.mpr (by omega))
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rcases exists_regular_gon_smallestAngle hn with ⟨S, hcard, hval⟩
    exact ⟨S, hcard, hval.symm⟩
  · rintro θ ⟨S, hcard, rfl⟩
    by_cases hpos : 0 < smallestAngle S
    · exact (upper_bound_and_rigidity hn hcard hpos).1
    · push Not at hpos
      exact hpos.trans hpi_pos.le
  · intro S hcard hval
    have hpos : 0 < smallestAngle S := hval.symm ▸ hpi_pos
    exact (upper_bound_and_rigidity hn hcard hpos).2 hval
