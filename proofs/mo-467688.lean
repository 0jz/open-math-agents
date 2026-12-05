import OMAStatements.S_mo_467688
import Mathlib

namespace OMA.Aux467688

open Set OMA.S_mo_467688

lemma gain_nonneg (c k x : ℝ) (hc : 0 ≤ c) (hk : 0 < k) (hx : 0 ≤ x) : 0 ≤ gain c k x := by
  unfold gain
  have h1 : (1 : ℝ) ≤ 1 + c * x := by nlinarith [mul_nonneg hc hx]
  have := Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith : -k ≤ 0)
  linarith

lemma gain_hasDerivAt (c k x : ℝ) (hu : 0 < 1 + c * x) :
    HasDerivAt (fun y => gain c k y) (c * k * (1 + c * x) ^ (-k - 1)) x := by
  have h1 : HasDerivAt (fun y : ℝ => 1 + c * y) c x := by
    simpa using ((hasDerivAt_id x).const_mul c).const_add 1
  have h2 := h1.rpow_const (p := -k) (Or.inl hu.ne')
  have h3 := h2.const_sub 1
  unfold gain
  exact h3.congr_deriv (by ring)

lemma score_hasDerivAt (a d g c k x : ℝ) (hd : 0 < d) (hg : 0 ≤ g) (hc : 0 ≤ c) (hk : 0 < k)
    (hx : 0 ≤ x) :
    HasDerivAt (fun y => score a d g c k y)
      (-(residual a d g c k x) / (d + g * gain c k x) ^ 2) x := by
  have hu : 0 < 1 + c * x := by nlinarith [mul_nonneg hc hx]
  have hG := gain_hasDerivAt c k x hu
  have hG0 : 0 ≤ gain c k x := gain_nonneg c k x hc hk hx
  have hD : 0 < d + g * gain c k x := by nlinarith [mul_nonneg hg hG0]
  have h1 := (hG.const_mul a).div ((hG.const_mul g).const_add d) hD.ne'
  have h2 := h1.sub (hasDerivAt_id x)
  unfold score
  refine h2.congr_deriv ?_
  unfold OMA.S_mo_467688.residual
  field_simp
  ring

lemma residual_lt (a d g c k x y : ℝ) (ha : 0 < a) (hd : 0 < d) (hg : 0 ≤ g) (hc : 0 < c)
    (hk : 0 < k) (hx : 0 ≤ x) (hxy : x < y) :
    residual a d g c k x < residual a d g c k y := by
  have hux : 0 < 1 + c * x := by nlinarith [mul_nonneg hc.le hx]
  have huxy : 1 + c * x < 1 + c * y := by nlinarith [mul_lt_mul_of_pos_left hxy hc]
  have h1 : gain c k x ≤ gain c k y := by
    unfold gain
    have := Real.rpow_le_rpow_of_nonpos hux huxy.le (by linarith : -k ≤ 0)
    linarith
  have h0 : 0 ≤ gain c k x := gain_nonneg c k x hc.le hk hx
  have h2 : (1 + c * y) ^ (-k - 1) < (1 + c * x) ^ (-k - 1) :=
    Real.rpow_lt_rpow_of_neg hux huxy (by linarith)
  have h3 : (d + g * gain c k x) ^ 2 ≤ (d + g * gain c k y) ^ 2 := by
    apply pow_le_pow_left₀
    · nlinarith [mul_nonneg hg h0]
    · nlinarith [mul_le_mul_of_nonneg_left h1 hg]
  have h4 : a * d * c * k * (1 + c * y) ^ (-k - 1) < a * d * c * k * (1 + c * x) ^ (-k - 1) :=
    mul_lt_mul_of_pos_left h2 (by positivity)
  unfold OMA.S_mo_467688.residual
  linarith

lemma residual_continuousOn (a d g c k X : ℝ) (hc : 0 ≤ c) :
    ContinuousOn (fun y => residual a d g c k y) (Icc 0 X) := by
  unfold OMA.S_mo_467688.residual gain
  have hu : ContinuousOn (fun y : ℝ => 1 + c * y) (Icc 0 X) := by fun_prop
  have hne : ∀ p : ℝ, ∀ y ∈ Icc (0 : ℝ) X, 1 + c * y ≠ 0 ∨ 0 ≤ p := by
    intro p y hy
    left
    have := mul_nonneg hc hy.1
    linarith
  have h1 : ContinuousOn (fun y : ℝ => (1 + c * y) ^ (-k)) (Icc 0 X) := hu.rpow_const (hne _)
  have h2 : ContinuousOn (fun y : ℝ => (1 + c * y) ^ (-k - 1)) (Icc 0 X) :=
    hu.rpow_const (hne _)
  exact ((continuousOn_const.add (continuousOn_const.mul (continuousOn_const.sub h1))).pow 2).sub
    (continuousOn_const.mul h2)

lemma max_of_deriv_sign (f f' : ℝ → ℝ) (x : ℝ) (hf : ∀ z, 0 < z → HasDerivAt f (f' z) z)
    (h1 : ∀ z, 0 < z → z < x → 0 ≤ f' z) (h2 : ∀ z, x < z → f' z ≤ 0) (hx : 0 < x) :
    ∀ y, 0 < y → f y ≤ f x := by
  intro y hy
  rcases le_total y x with h | h
  · have hm : MonotoneOn f (Icc y x) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc y x)
      · intro z hz
        exact (hf z (lt_of_lt_of_le hy hz.1)).continuousAt.continuousWithinAt
      · intro z hz
        rw [interior_Icc] at hz
        exact (hf z (lt_trans hy hz.1)).differentiableAt.differentiableWithinAt
      · intro z hz
        rw [interior_Icc] at hz
        rw [(hf z (lt_trans hy hz.1)).deriv]
        exact h1 z (lt_trans hy hz.1) hz.2
    exact hm (left_mem_Icc.2 h) (right_mem_Icc.2 h) h
  · have hm : AntitoneOn f (Icc x y) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc x y)
      · intro z hz
        exact (hf z (lt_of_lt_of_le hx hz.1)).continuousAt.continuousWithinAt
      · intro z hz
        rw [interior_Icc] at hz
        exact (hf z (lt_trans hx hz.1)).differentiableAt.differentiableWithinAt
      · intro z hz
        rw [interior_Icc] at hz
        rw [(hf z (lt_trans hx hz.1)).deriv]
        exact h2 z hz.1
    exact hm (left_mem_Icc.2 h) (right_mem_Icc.2 h) h

lemma residual_zero (a d g c k : ℝ) : residual a d g c k 0 = d ^ 2 - a * d * c * k := by
  simp [OMA.S_mo_467688.residual, gain]

lemma residual_pos_far (a d g c k : ℝ) (ha : 0 < a) (hd : 0 < d) (hg : 0 ≤ g) (hc : 0 < c)
    (hk : 0 < k) : 0 < residual a d g c k (a * k / d) := by
  have hXpos : 0 < a * k / d := by positivity
  have hG0 : 0 ≤ gain c k (a * k / d) := gain_nonneg c k _ hc.le hk hXpos.le
  have hu : 1 + c * (a * k / d) = (d + a * c * k) / d := by
    field_simp
  have hu1 : (1 : ℝ) ≤ 1 + c * (a * k / d) := by
    have := mul_pos hc hXpos
    linarith
  have hle : (1 + c * (a * k / d)) ^ (-k - 1) ≤ (1 + c * (a * k / d)) ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
  have hinv : (1 + c * (a * k / d)) ^ (-1 : ℝ) = d / (d + a * c * k) := by
    rw [Real.rpow_neg_one, hu, inv_div]
  have hlt : a * d * c * k * (d / (d + a * c * k)) < d ^ 2 := by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith [pow_pos hd 3]
  have hsq : d ^ 2 ≤ (d + g * gain c k (a * k / d)) ^ 2 := by
    apply pow_le_pow_left₀ hd.le
    nlinarith [mul_nonneg hg hG0]
  have hmul : a * d * c * k * (1 + c * (a * k / d)) ^ (-k - 1)
      ≤ a * d * c * k * (d / (d + a * c * k)) := by
    rw [← hinv]
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  unfold OMA.S_mo_467688.residual
  linarith

end OMA.Aux467688

open Set OMA.S_mo_467688 OMA.Aux467688 in
theorem OMA.solution : type_of% @OMA.S_mo_467688.main := by
  intro a d g c k ha hd hg hc hk
  rcases hc.eq_or_lt with hc0 | hc
  · subst hc0
    have hs : ∀ x, score a d g 0 k x = -x := by
      intro x
      simp [score, gain]
    have hr : ∀ x, residual a d g 0 k x = d ^ 2 := by
      intro x
      simp [OMA.S_mo_467688.residual, gain]
    have hd2 : d ^ 2 ≠ 0 := by positivity
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rw [hr]
      constructor
      · intro h
        have h' := h (x / 2) (by positivity)
        rw [hs, hs] at h'
        linarith
      · intro h
        exact absurd h hd2
    · constructor
      · rintro ⟨x, ⟨hx, h⟩, -⟩
        rw [hr] at h
        exact absurd h hd2
      · intro h
        have : a * 0 * k = 0 := by ring
        rw [this] at h
        linarith
    · intro h
      exact absurd h (lt_irrefl _)
  · refine ⟨?_, ?_, ?_⟩
    · intro x hx
      constructor
      · intro h
        have hder := score_hasDerivAt a d g c k x hd hg hc.le hk hx.le
        have hmax : IsLocalMax (fun y => score a d g c k y) x := by
          filter_upwards [Ioi_mem_nhds hx] with y hy using h y hy
        have h0 := hmax.hasDerivAt_eq_zero hder
        have hG0 : 0 ≤ gain c k x := gain_nonneg c k x hc.le hk hx.le
        have hD : 0 < d + g * gain c k x := by nlinarith [mul_nonneg hg hG0]
        rw [div_eq_zero_iff] at h0
        rcases h0 with h0 | h0
        · linarith
        · exact absurd h0 (by positivity)
      · intro h
        apply max_of_deriv_sign (fun y => score a d g c k y)
          (fun z => -(residual a d g c k z) / (d + g * gain c k z) ^ 2) x
        · intro z hz
          exact score_hasDerivAt a d g c k z hd hg hc.le hk hz.le
        · intro z hz hzx
          have := residual_lt a d g c k z x ha hd hg hc hk hz.le hzx
          apply div_nonneg
          · linarith
          · positivity
        · intro z hxz
          have := residual_lt a d g c k x z ha hd hg hc hk hx.le hxz
          apply div_nonpos_of_nonpos_of_nonneg
          · linarith
          · positivity
        · exact hx
    · constructor
      · rintro ⟨x, ⟨hx, h⟩, -⟩
        have h1 := residual_lt a d g c k 0 x ha hd hg hc hk le_rfl hx
        rw [h, residual_zero] at h1
        nlinarith
      · intro h
        have h0 : residual a d g c k 0 < 0 := by
          rw [residual_zero]
          nlinarith
        have hXpos : 0 < a * k / d := by positivity
        have hX1 := residual_pos_far a d g c k ha hd hg hc hk
        have hcont := residual_continuousOn a d g c k (a * k / d) hc.le
        obtain ⟨x, hx, hx0⟩ := intermediate_value_Ioo hXpos.le hcont ⟨h0, hX1⟩
        refine ⟨x, ⟨hx.1, hx0⟩, ?_⟩
        rintro y ⟨hy, hy0⟩
        by_contra hne
        rcases lt_or_gt_of_ne hne with h1 | h1
        · have := residual_lt a d g c k y x ha hd hg hc hk hy.le h1
          simp only at hx0
          linarith
        · have := residual_lt a d g c k x y ha hd hg hc hk hx.1.le h1
          simp only at hx0
          linarith
    · intro _ x hx
      have hu1 : (1 : ℝ) < 1 + c * x := by
        have := mul_pos hc hx
        linarith
      have hu0 : (0 : ℝ) < 1 + c * x := by linarith
      have hp : ∀ n : ℕ, ((1 + c * x) ^ (-(1 / 4 : ℝ))) ^ n
          = (1 + c * x) ^ (-(1 / 4 : ℝ) * n) := by
        intro n
        rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
      refine ⟨(1 + c * x) ^ (-(1 / 4 : ℝ)), ⟨Real.rpow_pos_of_pos hu0 _,
        Real.rpow_lt_one_of_one_lt_of_neg hu1 (by norm_num)⟩, ?_, ?_, ?_⟩
      · rw [hp]
        have : (-(1 / 4 : ℝ) * ((4 : ℕ) : ℝ)) = -1 := by norm_num
        rw [this, Real.rpow_neg_one]
        exact inv_mul_cancel₀ hu0.ne'
      · have h5 : ((1 + c * x) ^ (-(1 / 4 : ℝ))) ^ 5 = (1 + c * x) ^ (-(1 / 4 : ℝ) - 1) := by
          rw [hp]
          congr 1
          norm_num
        unfold OMA.S_mo_467688.residual gain
        rw [h5]
        ring
      · have h16 : ((1 + c * x) ^ (-(1 / 4 : ℝ))) ^ 16 = (1 + c * x) ^ (-(4 : ℝ)) := by
          rw [hp]
          congr 1
          norm_num
        have h20 : ((1 + c * x) ^ (-(1 / 4 : ℝ))) ^ 20 = (1 + c * x) ^ (-(4 : ℝ) - 1) := by
          rw [hp]
          congr 1
          norm_num
        unfold OMA.S_mo_467688.residual gain
        rw [h16, h20]
