import OMAStatements.S_mo_66796

theorem OMA.solution : type_of% @OMA.S_mo_66796.main := by
  intro α β γ θ₁ θ₂ A Q u v p q hα hβ hγ hu hQ h1 h2 hq1 hqQ h4 h3
  have hq : (0:ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hA : 0 ≤ A := le_trans (abs_nonneg _) hu
  have hQ2 : (q:ℝ) ^ 2 ≤ Q ^ 2 := by
    exact pow_le_pow_left₀ hq.le hqQ 2
  set M : ℝ := (u:ℝ) * p + (q:ℝ) * v with hM
  have hround : |(q:ℝ) * θ₂ - round ((q:ℝ) * θ₂)| ≤ |(q:ℝ) * θ₂ + M| := by
    have := round_le ((q:ℝ) * θ₂) (-(u * p + (q:ℤ) * v))
    push_cast at this
    rw [sub_neg_eq_add] at this
    exact this
  have hmain : (q:ℝ) * |(q:ℝ) * θ₂ + M| ≥ 1.01 * A + 2 :=
    le_trans h3 (mul_le_mul_of_nonneg_left hround hq.le)
  set E1 : ℝ := (u:ℝ) * q * (α / β - θ₁) with hE1
  set E2 : ℝ := (u:ℝ) * q * (θ₁ - p / q) with hE2
  set E3 : ℝ := (q:ℝ) * (γ / β - θ₂) with hE3
  set Λ : ℝ := (u : ℝ) * α + (v : ℝ) * β + γ with hΛ
  have hid : (q:ℝ) ^ 2 * Λ / β = q * ((q:ℝ) * θ₂ + M) + q * (E1 + E2 + E3) := by
    rw [hΛ, hM, hE1, hE2, hE3]
    field_simp
    ring
  have d1 : |α / β - θ₁| * (100 * Q ^ 2) < 1 := by
    rw [abs_sub_comm]
    rwa [lt_div_iff₀ (by positivity)] at h1
  have d2 : |θ₁ - p / q| * (q:ℝ) ^ 2 < 1 := by
    rwa [lt_div_iff₀ (by positivity)] at h4
  have d3 : |γ / β - θ₂| * Q ^ 2 < 1 := by
    rw [abs_sub_comm]
    rwa [lt_div_iff₀ (by positivity)] at h2
  have b1 : (q:ℝ) * |E1| ≤ A / 100 := by
    have e : (q:ℝ) * |E1| = |(u:ℝ)| * (|α / β - θ₁| * (q:ℝ) ^ 2) := by
      rw [hE1, abs_mul, abs_mul, abs_of_pos hq]; ring
    have k : |α / β - θ₁| * (q:ℝ) ^ 2 ≤ 1 / 100 := by
      have := abs_nonneg (α / β - θ₁)
      nlinarith
    rw [e]
    calc |(u:ℝ)| * (|α / β - θ₁| * (q:ℝ) ^ 2) ≤ A * (1 / 100) :=
          mul_le_mul hu k (by positivity) hA
      _ = A / 100 := by ring
  have b2 : (q:ℝ) * |E2| ≤ A := by
    have e : (q:ℝ) * |E2| = |(u:ℝ)| * (|θ₁ - p / q| * (q:ℝ) ^ 2) := by
      rw [hE2, abs_mul, abs_mul, abs_of_pos hq]; ring
    rw [e]
    calc |(u:ℝ)| * (|θ₁ - p / q| * (q:ℝ) ^ 2) ≤ A * 1 :=
          mul_le_mul hu d2.le (by positivity) hA
      _ = A := by ring
  have b3 : (q:ℝ) * |E3| < 1 := by
    have e : (q:ℝ) * |E3| = |γ / β - θ₂| * (q:ℝ) ^ 2 := by
      rw [hE3, abs_mul, abs_of_pos hq]; ring
    rw [e]
    have := abs_nonneg (γ / β - θ₂)
    nlinarith
  have tri : |E1 + E2 + E3| ≤ |E1| + |E2| + |E3| := abs_add_three _ _ _
  have rev : |(q:ℝ) * ((q:ℝ) * θ₂ + M)| ≤ |(q:ℝ) ^ 2 * Λ / β| + |(q:ℝ) * (E1 + E2 + E3)| := by
    have := abs_add_le ((q:ℝ) ^ 2 * Λ / β) (-((q:ℝ) * (E1 + E2 + E3)))
    rw [abs_neg, hid, add_neg_cancel_right] at this
    rwa [← hid] at this
  rw [abs_mul, abs_of_pos hq, abs_mul, abs_of_pos hq] at rev
  have big : 1 < |(q:ℝ) ^ 2 * Λ / β| := by
    have := mul_le_mul_of_nonneg_left tri hq.le
    nlinarith
  have hb : 0 < |β| := abs_pos.mpr hβ
  rw [abs_div, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (q:ℝ) ^ 2), lt_div_iff₀ hb,
    one_mul] at big
  have hq2 : (0:ℝ) < (q:ℝ) ^ 2 := by positivity
  have : |β| / (q:ℝ) ^ 2 ≤ |Λ| := by
    rw [div_le_iff₀ hq2]; linarith
  have : |β| / Q ^ 2 ≤ |β| / (q:ℝ) ^ 2 :=
    div_le_div_of_nonneg_left hb.le hq2 hQ2
  show |β| / Q ^ 2 ≤ |Λ|
  linarith
