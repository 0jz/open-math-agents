import OMAStatements.S_mo_438057
import Mathlib

namespace OMA.P_mo_438057

open OMA.S_mo_438057

private lemma profile_mono {c r₁ r₂ : ℝ} (hc : 0 < c) (hr₁ : 0 ≤ r₁) (hle : r₁ ≤ r₂) :
    profile c r₁ ≤ profile c r₂ := by
  unfold profile
  have h1 : 0 < c + 2 * r₁ := by linarith
  have h2 : 0 < c + 2 * r₂ := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hdiff : c * r₂ ^ 2 * (2 * (c + 2 * r₁)) - c * r₁ ^ 2 * (2 * (c + 2 * r₂)) =
      2 * c * (r₂ - r₁) * (c * (r₁ + r₂) + 2 * r₁ * r₂) := by ring
  have hr₂ : 0 ≤ r₂ := le_trans hr₁ hle
  have hsub : 0 ≤ r₂ - r₁ := sub_nonneg.mpr hle
  have hnn : 0 ≤ 2 * c * (r₂ - r₁) * (c * (r₁ + r₂) + 2 * r₁ * r₂) := by positivity
  linarith

private lemma profile_convex {c r₁ r₂ a b : ℝ} (hc : 0 < c)
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    profile c (a * r₁ + b * r₂) ≤ a * profile c r₁ + b * profile c r₂ := by
  unfold profile
  have h1 : 0 < c + 2 * r₁ := by linarith
  have h2 : 0 < c + 2 * r₂ := by linarith
  have hr : 0 ≤ a * r₁ + b * r₂ := by nlinarith
  have hd : 0 < c + 2 * (a * r₁ + b * r₂) := by linarith
  have hdiff :
      a * (c * r₁ ^ 2 / (2 * (c + 2 * r₁))) + b * (c * r₂ ^ 2 / (2 * (c + 2 * r₂))) -
        c * (a * r₁ + b * r₂) ^ 2 / (2 * (c + 2 * (a * r₁ + b * r₂))) =
      c ^ 3 * a * b * (r₁ - r₂) ^ 2 /
        (2 * (c + 2 * r₁) * (c + 2 * r₂) * (c + 2 * (a * r₁ + b * r₂))) := by
    have h1' : (c + 2 * r₁) ≠ 0 := ne_of_gt h1
    have h2' : (c + 2 * r₂) ≠ 0 := ne_of_gt h2
    have hd' : (c + 2 * (a * r₁ + b * r₂)) ≠ 0 := ne_of_gt hd
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq
    field_simp
    ring
  have hnn : 0 ≤ c ^ 3 * a * b * (r₁ - r₂) ^ 2 /
      (2 * (c + 2 * r₁) * (c + 2 * r₂) * (c + 2 * (a * r₁ + b * r₂))) := by
    positivity
  linarith

end OMA.P_mo_438057

theorem OMA.solution : type_of% @OMA.S_mo_438057.main := by
  intro n A c V hc hA hV0 hVconv hVlb
  constructor
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    have hnorm : ‖A (a • x + b • y)‖ ≤ a * ‖A x‖ + b * ‖A y‖ := by
      rw [map_add, map_smul, map_smul]
      calc ‖a • A x + b • A y‖
          ≤ ‖a • A x‖ + ‖b • A y‖ := norm_add_le _ _
        _ = a * ‖A x‖ + b * ‖A y‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    calc OMA.S_mo_438057.profile c ‖A (a • x + b • y)‖
        ≤ OMA.S_mo_438057.profile c (a * ‖A x‖ + b * ‖A y‖) :=
          OMA.P_mo_438057.profile_mono hc (norm_nonneg _) hnorm
      _ ≤ a * OMA.S_mo_438057.profile c ‖A x‖ + b * OMA.S_mo_438057.profile c ‖A y‖ :=
          OMA.P_mo_438057.profile_convex hc (norm_nonneg _) (norm_nonneg _) ha hb hab
  · intro y
    set r : ℝ := ‖A y‖
    have hr : 0 ≤ r := norm_nonneg _
    have hsec : ∀ t : ℝ, 0 < t → t ≤ 1 →
        t * r ^ 2 / 2 - t ^ 2 * r ^ 3 / (6 * c) ≤ V y := by
      intro t ht ht1
      have hconv := hVconv.2 (Set.mem_univ (0 : EuclideanSpace ℝ (Fin n)))
        (Set.mem_univ y) (by linarith : 0 ≤ 1 - t) (le_of_lt ht) (by ring)
      simp only [smul_zero, zero_add, hV0, mul_zero, smul_eq_mul] at hconv
      have hlb := hVlb (t • y)
      rw [map_smul, norm_smul, norm_smul, Real.norm_of_nonneg (le_of_lt ht)] at hlb
      have hy3 : ‖y‖ ^ 3 ≤ r ^ 3 / c := by
        rw [le_div_iff₀ hc]
        linarith [hA y]
      have h1 : t ^ 2 * r ^ 2 / 2 - t ^ 3 * (r ^ 3 / c) / 6 ≤ t * V y := by
        have ht3 : 0 ≤ t ^ 3 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hy3 ht3]
      have h2 : t * (t * r ^ 2 / 2 - t ^ 2 * r ^ 3 / (6 * c)) ≤ t * V y := by
        have : t * (t * r ^ 2 / 2 - t ^ 2 * r ^ 3 / (6 * c)) =
            t ^ 2 * r ^ 2 / 2 - t ^ 3 * (r ^ 3 / c) / 6 := by ring
        linarith
      exact le_of_mul_le_mul_left h2 ht
    unfold OMA.S_mo_438057.profile
    have hden : 0 < c + 2 * r := by linarith
    by_cases hcase : 2 * r ≤ 3 * c
    · have h1 := hsec 1 (by norm_num) (le_refl 1)
      have hgap : (1 * r ^ 2 / 2 - 1 ^ 2 * r ^ 3 / (6 * c)) -
          c * r ^ 2 / (2 * (c + 2 * r)) =
          r ^ 3 * (5 * c - 2 * r) / (6 * c * (c + 2 * r)) := by
        have hc' : c ≠ 0 := ne_of_gt hc
        have hd' : c + 2 * r ≠ 0 := ne_of_gt hden
        field_simp
        ring
      have hnn : 0 ≤ r ^ 3 * (5 * c - 2 * r) / (6 * c * (c + 2 * r)) := by
        have h5 : 0 ≤ 5 * c - 2 * r := by linarith
        positivity
      linarith
    · have hcase' : 3 * c < 2 * r := lt_of_not_ge hcase
      have hr_pos : 0 < r := by linarith
      set t : ℝ := 3 * c / (2 * r)
      have ht_pos : 0 < t := by positivity
      have ht_le : t ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      have h1 := hsec t ht_pos ht_le
      have hgap : (t * r ^ 2 / 2 - t ^ 2 * r ^ 3 / (6 * c)) -
          c * r ^ 2 / (2 * (c + 2 * r)) =
          c * r * (3 * c + 2 * r) / (8 * (c + 2 * r)) := by
        dsimp [t]
        have hc' : c ≠ 0 := ne_of_gt hc
        have hr' : r ≠ 0 := ne_of_gt hr_pos
        have hd' : c + 2 * r ≠ 0 := ne_of_gt hden
        field_simp
        ring
      have hnn : 0 ≤ c * r * (3 * c + 2 * r) / (8 * (c + 2 * r)) := by
        positivity
      linarith
