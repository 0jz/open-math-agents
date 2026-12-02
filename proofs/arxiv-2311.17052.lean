import OMAStatements.S_arxiv_2311_17052
import Mathlib

namespace Ax231117052

open OMA.S_arxiv_2311_17052

theorem L_neg (ζ : ℝ) (hζ : ζ < 1) : L (-ζ) = 1 / (1 - ζ) := by
  unfold L
  have h : ∀ x : ℝ, Real.exp (-(-ζ) * x) * Real.exp (-x) = Real.exp ((ζ - 1) * x) := by
    intro x
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [h]
  rw [integral_exp_mul_Ioi (by linarith) 0, mul_zero, Real.exp_zero]
  have h1 : ζ - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hζ)
  have h2 : 1 - ζ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hζ)
  rw [div_eq_div_iff h1 h2]
  ring

theorem v_eq (lam ζ : ℝ) (h0 : 0 < ζ) (h1 : ζ < 1) : v lam ζ = lam / (1 - ζ) + 1 / ζ := by
  unfold v
  rw [L_neg ζ h1]
  have hz : ζ ≠ 0 := ne_of_gt h0
  have hz1 : 1 - ζ ≠ 0 := sub_ne_zero.mpr (ne_of_gt h1)
  field_simp
  ring

theorem key (lam c ζ : ℝ) (h0 : 0 < ζ) (h1 : ζ < 1) :
    v lam ζ - c = (c * ζ ^ 2 - (1 + c - lam) * ζ + 1) / (ζ * (1 - ζ)) := by
  rw [v_eq lam ζ h0 h1]
  have hz : ζ ≠ 0 := ne_of_gt h0
  have hz1 : 1 - ζ ≠ 0 := sub_ne_zero.mpr (ne_of_gt h1)
  field_simp
  ring

theorem v_eq_iff (lam c ζ : ℝ) (h0 : 0 < ζ) (h1 : ζ < 1) :
    v lam ζ = c ↔ c * ζ ^ 2 - (1 + c - lam) * ζ + 1 = 0 := by
  have hden : ζ * (1 - ζ) ≠ 0 := mul_ne_zero (ne_of_gt h0) (sub_ne_zero.mpr (ne_of_gt h1))
  constructor
  · intro h
    have h2 := key lam c ζ h0 h1
    rw [h, sub_self] at h2
    exact (div_eq_zero_iff.mp h2.symm).resolve_right hden
  · intro h
    have h2 := key lam c ζ h0 h1
    rw [h, zero_div] at h2
    linarith

end Ax231117052

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_17052.main := by
  intro lam hlam
  obtain ⟨s, hs, hs2, hsq⟩ : ∃ s : ℝ, 0 < s ∧ s ^ 2 = lam ∧ Real.sqrt lam = s :=
    ⟨Real.sqrt lam, Real.sqrt_pos.mpr hlam, Real.sq_sqrt hlam.le, rfl⟩
  rw [hsq]
  have h1s : (0 : ℝ) < 1 + s := by linarith
  have h1sne : (1 + s) ≠ 0 := ne_of_gt h1s
  have hζ0 : (0 : ℝ) < 1 / (1 + s) := by positivity
  have hζ1 : 1 / (1 + s) < 1 := by
    rw [div_lt_one h1s]
    linarith
  have hmul : (1 + s) * (1 / (1 + s)) = 1 := by
    field_simp
  have hsq' : ∀ ζ : ℝ, (1 + s) ^ 2 * ζ ^ 2 - (1 + (1 + s) ^ 2 - lam) * ζ + 1
      = ((1 + s) * ζ - 1) ^ 2 := by
    intro ζ
    rw [← hs2]
    ring
  refine ⟨fun ζ hζ => Ax231117052.v_eq lam ζ hζ.1 hζ.2, ⟨?_, ?_⟩, ?_, ?_⟩
  · refine ⟨1 / (1 + s), ⟨hζ0, hζ1⟩, ?_⟩
    rw [Ax231117052.v_eq_iff lam _ _ hζ0 hζ1, hsq', hmul]
    ring
  · rintro y ⟨ζ, hζ, rfl⟩
    have h := Ax231117052.key lam ((1 + s) ^ 2) ζ hζ.1 hζ.2
    rw [hsq'] at h
    have hpos : 0 ≤ ((1 + s) * ζ - 1) ^ 2 / (ζ * (1 - ζ)) :=
      div_nonneg (sq_nonneg _) (mul_pos hζ.1 (by linarith [hζ.2])).le
    linarith
  · intro ζ hζ
    rw [Ax231117052.v_eq_iff lam _ _ hζ.1 hζ.2, hsq']
    constructor
    · intro h
      have h3 : (1 + s) * ζ - 1 = 0 := (pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)).mp h
      rw [eq_div_iff h1sne]
      linarith
    · intro h
      rw [h, hmul]
      ring
  · intro w hw
    have hwpos : 0 < w := lt_of_lt_of_le (by positivity) hw
    have hwne : w ≠ 0 := ne_of_gt hwpos
    have h2w : 0 < 2 * w := by positivity
    have hfac : (1 + w - lam) ^ 2 - 4 * w = (w - (1 + s) ^ 2) * (w - (1 - s) ^ 2) := by
      rw [← hs2]
      ring
    have hw2 : 0 ≤ w - (1 - s) ^ 2 := by nlinarith
    have hdisc : 0 ≤ (1 + w - lam) ^ 2 - 4 * w := by
      rw [hfac]
      exact mul_nonneg (by linarith) hw2
    obtain ⟨D, hD0, hD2, hDdef⟩ : ∃ D : ℝ, 0 ≤ D ∧ D ^ 2 = (1 + w - lam) ^ 2 - 4 * w ∧
        Real.sqrt ((1 + w - lam) ^ 2 - 4 * w) = D :=
      ⟨_, Real.sqrt_nonneg _, Real.sq_sqrt hdisc, rfl⟩
    have hA : 0 < 1 + w - lam := by nlinarith
    have hDA : D < 1 + w - lam := by
      by_contra hcon
      have h1 : 1 + w - lam ≤ D := not_lt.mp hcon
      have h2 : (1 + w - lam) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ hA.le h1 2
      linarith
    have hz2' : 2 * w * OMA.S_arxiv_2311_17052.zetaInv lam w = (1 + w - lam) - D := by
      unfold OMA.S_arxiv_2311_17052.zetaInv
      rw [hDdef]
      field_simp
    obtain ⟨z, hzdef⟩ : ∃ z : ℝ, OMA.S_arxiv_2311_17052.zetaInv lam w = z := ⟨_, rfl⟩
    rw [hzdef] at hz2' ⊢
    have hz2 : 2 * w * z = (1 + w - lam) - D := hz2'
    have hfact : ∀ ζ : ℝ, 4 * w * (w * ζ ^ 2 - (1 + w - lam) * ζ + 1) =
        (2 * w * ζ - ((1 + w - lam) - D)) * (2 * w * ζ - ((1 + w - lam) + D)) := by
      intro ζ
      linear_combination hD2
    have hzroot : w * z ^ 2 - (1 + w - lam) * z + 1 = 0 := by
      have h4 := hfact z
      rw [hz2, sub_self, zero_mul] at h4
      exact (mul_eq_zero.mp h4).resolve_left (by positivity)
    have hzpos : 0 < z := by
      have h5 : 0 < 2 * w * z := by rw [hz2]; linarith
      nlinarith [h5, h2w]
    have he : w * (1 / (1 + s)) ^ 2 - (1 + w - lam) * (1 / (1 + s)) + 1
        = s * ((1 + s) ^ 2 - w) / (1 + s) ^ 2 := by
      rw [← hs2]
      field_simp
      ring
    have hq0 : w * (1 / (1 + s)) ^ 2 - (1 + w - lam) * (1 / (1 + s)) + 1 ≤ 0 := by
      rw [he]
      apply div_nonpos_of_nonpos_of_nonneg
      · nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hw)]
      · positivity
    have hprod : (2 * w * (1 / (1 + s)) - ((1 + w - lam) - D)) *
        (2 * w * (1 / (1 + s)) - ((1 + w - lam) + D)) ≤ 0 := by
      rw [← hfact (1 / (1 + s))]
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * w) (neg_nonneg.mpr hq0)]
    have hle1 : (1 + w - lam) - D ≤ 2 * w * (1 / (1 + s)) := by
      by_contra hcon
      have h1 : 2 * w * (1 / (1 + s)) - ((1 + w - lam) - D) < 0 := by linarith [not_le.mp hcon]
      have h2 : 2 * w * (1 / (1 + s)) - ((1 + w - lam) + D) < 0 := by linarith
      have h3 := mul_pos_of_neg_of_neg h1 h2
      linarith
    have hle2 : 2 * w * (1 / (1 + s)) ≤ (1 + w - lam) + D := by
      by_contra hcon
      have h2 : 0 < 2 * w * (1 / (1 + s)) - ((1 + w - lam) + D) := by linarith [not_le.mp hcon]
      have h1 : 0 < 2 * w * (1 / (1 + s)) - ((1 + w - lam) - D) := by linarith
      have h3 := mul_pos h1 h2
      linarith
    have hzle : z ≤ 1 / (1 + s) := by
      have h5 : 2 * w * z ≤ 2 * w * (1 / (1 + s)) := by rw [hz2]; exact hle1
      exact le_of_mul_le_mul_left h5 h2w
    refine ⟨⟨hzpos, hzle⟩, ?_⟩
    intro ζ hζ
    have hζlt : ζ < 1 := lt_of_le_of_lt hζ.2 hζ1
    rw [Ax231117052.v_eq_iff lam w ζ hζ.1 hζlt]
    constructor
    · intro h
      have h5 := hfact ζ
      rw [h, mul_zero] at h5
      rcases mul_eq_zero.mp h5.symm with h6 | h6
      · have h7 : 2 * w * ζ = 2 * w * z := by rw [hz2]; linarith
        exact mul_left_cancel₀ (ne_of_gt h2w) h7
      · have h7 : 2 * w * ζ ≤ 2 * w * (1 / (1 + s)) := mul_le_mul_of_nonneg_left hζ.2 h2w.le
        have h8 : 2 * w * (1 / (1 + s)) = (1 + w - lam) + D := by linarith
        have h9 : w * (1 / (1 + s)) ^ 2 - (1 + w - lam) * (1 / (1 + s)) + 1 = 0 := by
          have h10 := hfact (1 / (1 + s))
          rw [h8, sub_self, mul_zero] at h10
          exact (mul_eq_zero.mp h10).resolve_left (by positivity)
        have hw_eq : w = (1 + s) ^ 2 := by
          rw [he] at h9
          have h11 : s * ((1 + s) ^ 2 - w) = 0 := by
            rcases div_eq_zero_iff.mp h9 with h | h
            · exact h
            · exact absurd h (by positivity)
          rcases mul_eq_zero.mp h11 with h | h
          · exact absurd h (ne_of_gt hs)
          · linarith
        have hD0' : D = 0 := by
          have h12 : D ^ 2 = 0 := by
            rw [hD2, hfac, hw_eq]
            ring
          exact (pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)).mp h12
        have h13 : 2 * w * ζ = 2 * w * z := by rw [hz2]; linarith
        exact mul_left_cancel₀ (ne_of_gt h2w) h13
    · intro h
      rw [h]
      exact hzroot
