import OMAStatements.S_arxiv_2004_12025

open OMA.S_arxiv_2004_12025

namespace OMA.Arxiv200412025

variable {χ : ℝ → ℝ} {a b c z : ℝ}

lemma regularize_diagonal (χ : ℝ → ℝ) (a : ℝ) : regularize χ a a = a := by
  simp only [regularize, sub_self, zero_div, zero_mul, add_zero]
  ring

lemma regularize_nonnegative (hone : ∀ s ≥ 1, χ s = 1) (ha : 0 ≤ a) (hab : a ≤ b) :
    regularize χ a b = b := by
  rcases hab.eq_or_lt with rfl | hab
  · exact regularize_diagonal χ a
  have hratio : 1 ≤ (b + a) / (b - a) :=
    (le_div_iff₀ (sub_pos.mpr hab)).2 (by linarith)
  rw [regularize, hone _ hratio]
  ring

lemma regularize_reflect (hodd : Function.Odd χ) (a b : ℝ) :
    regularize χ (-b) (-a) = -regularize χ a b := by
  have hsum : -a + -b = -(b + a) := by ring
  have hsub : -a - -b = b - a := by ring
  simp only [regularize, hsum, hsub, neg_div, hodd ((b + a) / (b - a))]
  ring

lemma regularize_nonpositive (hodd : Function.Odd χ) (hone : ∀ s ≥ 1, χ s = 1)
    (hab : a ≤ b) (hb : b ≤ 0) : regularize χ a b = a := by
  have h := regularize_nonnegative hone (neg_nonneg.mpr hb) (neg_le_neg hab)
  rw [regularize_reflect hodd] at h
  exact neg_injective h

lemma regularize_clip (hodd : Function.Odd χ) (hone : ∀ s ≥ 1, χ s = 1) (hab : a ≤ b) :
    regularize χ a b = regularize χ (min a 0) (max b 0) := by
  rcases le_total 0 a with ha | ha
  · have hb := ha.trans hab
    rw [min_eq_right ha, max_eq_left hb, regularize_nonnegative hone ha hab,
      regularize_nonnegative hone le_rfl hb]
  · rcases le_total b 0 with hb | hb
    · rw [min_eq_left ha, max_eq_right hb, regularize_nonpositive hodd hone hab hb,
        regularize_nonpositive hodd hone (hab.trans hb) le_rfl]
    · rw [min_eq_left ha, max_eq_left hb]

lemma regularize_increase (hdiff : Differentiable ℝ χ)
    (hrange : ∀ s, χ s ∈ Set.Icc (-1) 1) (hone : ∀ s ≥ 1, χ s = 1)
    (hderiv : ∀ s, deriv χ s ∈ Set.Icc 0 2)
    (hleft : ∀ s ∈ Set.Icc (-1) 0, χ s ≤ s)
    (ha : a ≤ 0) (hb : 0 ≤ b) (hbc : b ≤ c) :
    |regularize χ a c - regularize χ a b| ≤ 2 * (c - b) := by
  by_cases hba : b ≤ a
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst a
    subst b
    simp only [regularize_nonnegative hone le_rfl hbc, regularize_diagonal, sub_zero,
      abs_of_nonneg hbc]
    linarith
  have hab : a < b := lt_of_not_ge hba
  have hd : 0 < b - a := sub_pos.mpr hab
  have he : 0 < c - a := sub_pos.mpr (hab.trans_le hbc)
  have hdelta : 0 ≤ c - b := sub_nonneg.mpr hbc
  let s := (b + a) / (b - a)
  let t := (c + a) / (c - a)
  have hs_lower : -1 ≤ s := (le_div_iff₀ hd).2 (by linarith)
  have hs_upper : s ≤ 1 := (div_le_iff₀ hd).2 (by linarith)
  have hs_mul : s * (b - a) = b + a := div_mul_cancel₀ _ hd.ne'
  have ht_mul : t * (c - a) = c + a := div_mul_cancel₀ _ he.ne'
  -- Cancel the denominator in the change of the normalized argument.
  have hratio : (c - a) * (t - s) = (c - b) * (1 - s) := by
    linear_combination ht_mul - hs_mul
  have hst : s ≤ t := by
    apply sub_nonneg.mp
    apply (mul_nonneg_iff_of_pos_left he).mp
    rw [hratio]
    exact mul_nonneg hdelta (sub_nonneg.mpr hs_upper)
  have hχdiff : 0 ≤ χ t - χ s :=
    sub_nonneg.mpr (monotone_of_deriv_nonneg hdiff (fun u => (hderiv u).1) hst)
  have hχslope : χ t - χ s ≤ 2 * (t - s) :=
    image_sub_le_mul_sub_of_deriv_le hdiff (fun u => (hderiv u).2) hst
  have hχs : 1 + χ s ≤ 2 * (1 + s) := by
    by_cases hs : s ≤ 0
    · linarith [hleft s ⟨hs_lower, hs⟩]
    · linarith [(hrange s).2, le_of_not_ge hs]
  have hχs_nonneg : 0 ≤ 1 + χ s := by linarith [(hrange s).1]
  have hsplit : regularize χ a c - regularize χ a b =
      (c - b) * (1 + χ s) / 2 + (c - a) * (χ t - χ s) / 2 := by
    change (c + a) / 2 + (c - a) / 2 * χ t - ((b + a) / 2 + (b - a) / 2 * χ s) = _
    ring
  rw [hsplit, abs_of_nonneg (add_nonneg (div_nonneg (mul_nonneg hdelta hχs_nonneg) (by norm_num))
    (div_nonneg (mul_nonneg he.le hχdiff) (by norm_num)))]
  calc
    _ ≤ (c - b) * (2 * (1 + s)) / 2 + (c - a) * (2 * (t - s)) / 2 :=
      add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hχs hdelta) (by norm_num))
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hχslope he.le) (by norm_num))
    _ = (c - b) * (1 + s) + (c - a) * (t - s) := by ring
    _ = 2 * (c - b) := by rw [hratio]; ring

lemma regularize_insert_nonnegative (hdiff : Differentiable ℝ χ) (hodd : Function.Odd χ)
    (hrange : ∀ s, χ s ∈ Set.Icc (-1) 1) (hone : ∀ s ≥ 1, χ s = 1)
    (hderiv : ∀ s, deriv χ s ∈ Set.Icc 0 2)
    (hleft : ∀ s ∈ Set.Icc (-1) 0, χ s ≤ s) (hab : a ≤ b) (hz : 0 ≤ z) :
    |regularize χ (min z a) (max z b) - regularize χ a b| ≤ 2 * z := by
  rw [regularize_clip hodd hone ((min_le_left z a).trans (le_max_left z b)),
    regularize_clip hodd hone hab, min_comm z a, min_assoc, min_eq_right hz, max_assoc]
  refine (regularize_increase hdiff hrange hone hderiv hleft (min_le_right a 0)
    (le_max_right b 0) (le_max_right z (max b 0))).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sub_le_iff_le_add.mpr
  exact max_le (by linarith [le_max_right b (0 : ℝ)]) (by linarith)

lemma regularize_insert (hdiff : Differentiable ℝ χ) (hodd : Function.Odd χ)
    (hrange : ∀ s, χ s ∈ Set.Icc (-1) 1) (hone : ∀ s ≥ 1, χ s = 1)
    (hderiv : ∀ s, deriv χ s ∈ Set.Icc 0 2)
    (hleft : ∀ s ∈ Set.Icc (-1) 0, χ s ≤ s) (hab : a ≤ b) :
    |regularize χ (min z a) (max z b) - regularize χ a b| ≤ 2 * |z| := by
  rcases le_total 0 z with hz | hz
  · rw [abs_of_nonneg hz]
    exact regularize_insert_nonnegative hdiff hodd hrange hone hderiv hleft hab hz
  · have h := regularize_insert_nonnegative hdiff hodd hrange hone hderiv hleft
      (neg_le_neg hab) (neg_nonneg.mpr hz)
    rw [min_neg_neg, max_neg_neg, regularize_reflect hodd, regularize_reflect hodd,
      neg_sub_neg, abs_sub_comm] at h
    simpa only [abs_of_nonpos hz] using h

end OMA.Arxiv200412025

open OMA.Arxiv200412025

theorem OMA.solution : type_of% @OMA.S_arxiv_2004_12025.main := by
  intro χ hχ hodd hrange _ hone hderiv hleft _ z xs
  have hdiff : Differentiable ℝ χ := hχ.differentiable (by simp)
  cases ha : xs.min? with
  | none =>
    have hnil := List.min?_eq_none_iff.mp ha
    subst xs
    simp only [multiplier, List.min?_singleton, List.max?_singleton, List.min?_nil,
      List.max?_nil, regularize_diagonal, sub_zero]
    linarith [abs_nonneg z]
  | some a =>
    cases hb : xs.max? with
    | none =>
      have hnil := List.max?_eq_none_iff.mp hb
      simp [hnil] at ha
    | some b =>
      have hab : a ≤ b := (List.max?_le_iff hb).mp le_rfl a (List.min?_mem ha)
      simpa only [multiplier, List.min?_cons, List.max?_cons, ha, hb, Option.elim_some] using
        regularize_insert (z := z) hdiff hodd hrange hone hderiv hleft hab
