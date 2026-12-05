import OMAStatements.S_mo_281057
import Mathlib

open OMA.S_mo_281057

theorem OMA.alg1 (a b h1 h2 d n D : ℝ) (hh1 : 0 < h1) (hh2 : 0 < h2) (hn : 0 < n)
    (hDpos : 0 < D) (hD : D = a * h2 + b * h1)
    (hn2 : n ^ 2 = a ^ 2 + 2 * a * b * ((d ^ 2 + h1 ^ 2 + h2 ^ 2) / (2 * h1 * h2)) + b ^ 2) :
    ((b * h1 / D * d) ^ 2 + h1 ^ 2 + (n * h1 * h2 / D) ^ 2) / (2 * h1 * (n * h1 * h2 / D)) * n =
      a + b * ((d ^ 2 + h1 ^ 2 + h2 ^ 2) / (2 * h1 * h2)) := by
  have e1 : ((b * h1 / D * d) ^ 2 + h1 ^ 2 + (n * h1 * h2 / D) ^ 2) /
      (2 * h1 * (n * h1 * h2 / D)) * n
      = (b ^ 2 * d ^ 2 + D ^ 2 + n ^ 2 * h2 ^ 2) / (2 * h2 * D) := by
    field_simp
  rw [e1, hn2, div_eq_iff (by positivity), hD]
  field_simp
  ring

theorem OMA.alg2 (a b h1 h2 d n D : ℝ) (hh1 : 0 < h1) (hh2 : 0 < h2) (hn : 0 < n)
    (hDpos : 0 < D) (hD : D = a * h2 + b * h1)
    (hn2 : n ^ 2 = a ^ 2 + 2 * a * b * ((d ^ 2 + h1 ^ 2 + h2 ^ 2) / (2 * h1 * h2)) + b ^ 2) :
    ((a * h2 / D * d) ^ 2 + h2 ^ 2 + (n * h1 * h2 / D) ^ 2) / (2 * h2 * (n * h1 * h2 / D)) * n =
      a * ((d ^ 2 + h1 ^ 2 + h2 ^ 2) / (2 * h1 * h2)) + b := by
  have e1 : ((a * h2 / D * d) ^ 2 + h2 ^ 2 + (n * h1 * h2 / D) ^ 2) /
      (2 * h2 * (n * h1 * h2 / D)) * n
      = (a ^ 2 * d ^ 2 + D ^ 2 + n ^ 2 * h1 ^ 2) / (2 * h1 * D) := by
    field_simp
  rw [e1, hn2, div_eq_iff (by positivity), hD]
  field_simp
  ring

theorem OMA.alg3 (a b h1 h2 h3 d x y n D : ℝ) (hh1 : 0 < h1) (hh2 : 0 < h2) (hh3 : 0 < h3)
    (hn : 0 < n) (hDpos : 0 < D) (hD : D = a * h2 + b * h1)
    (hn2 : n ^ 2 = a ^ 2 + 2 * a * b * ((d ^ 2 + h1 ^ 2 + h2 ^ 2) / (2 * h1 * h2)) + b ^ 2) :
    (a * h2 / D * x ^ 2 + b * h1 / D * y ^ 2 - b * h1 / D * (a * h2 / D) * d ^ 2 + h3 ^ 2 +
      (n * h1 * h2 / D) ^ 2) / (2 * h3 * (n * h1 * h2 / D)) * n =
      a * ((x ^ 2 + h3 ^ 2 + h1 ^ 2) / (2 * h3 * h1)) +
        b * ((y ^ 2 + h3 ^ 2 + h2 ^ 2) / (2 * h3 * h2)) := by
  have e1 : (a * h2 / D * x ^ 2 + b * h1 / D * y ^ 2 - b * h1 / D * (a * h2 / D) * d ^ 2 + h3 ^ 2 +
      (n * h1 * h2 / D) ^ 2) / (2 * h3 * (n * h1 * h2 / D)) * n
      = ((a * h2 * x ^ 2 + b * h1 * y ^ 2) * D - a * b * h1 * h2 * d ^ 2 + h3 ^ 2 * D ^ 2 +
        n ^ 2 * h1 ^ 2 * h2 ^ 2) / (2 * h3 * h1 * h2 * D) := by
    field_simp
  rw [e1, hn2, div_eq_iff (by positivity), hD]
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_281057.main := by
  rintro Z _ hcat ⟨z1, h1, hh1⟩ ⟨z2, h2, hh2⟩ a b ha hb hab
  intro n
  have hR : 0 < a ^ 2 + 2 * a * b * ((dist z1 z2 ^ 2 + h1 ^ 2 + h2 ^ 2) / (2 * h1 * h2)) +
      b ^ 2 := by
    have h' : 0 ≤ 2 * a * b * ((dist z1 z2 ^ 2 + h1 ^ 2 + h2 ^ 2) / (2 * h1 * h2)) := by
      positivity
    nlinarith [sq_nonneg (a - b), mul_pos hab hab]
  have hn2 : n ^ 2 = a ^ 2 + 2 * a * b * ((dist z1 z2 ^ 2 + h1 ^ 2 + h2 ^ 2) / (2 * h1 * h2)) +
      b ^ 2 := Real.sq_sqrt hR.le
  have hnpos : 0 < n := Real.sqrt_pos.2 hR
  clear_value n
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = a * h2 + b * h1 := ⟨_, rfl⟩
  have hDpos : 0 < D := by
    rw [hD]
    rcases ha.lt_or_eq with ha' | ha'
    · have := mul_pos ha' hh2
      have := mul_nonneg hb hh1.le
      linarith
    · have hb' : 0 < b := by linarith
      have := mul_pos hb' hh1
      have := mul_nonneg ha hh2.le
      linarith
  have ht0 : 0 ≤ b * h1 / D := by positivity
  have ht1 : b * h1 / D ≤ 1 := by
    rw [div_le_one hDpos, hD]
    have := mul_nonneg ha hh2.le
    linarith
  have h1t : 1 - b * h1 / D = a * h2 / D := by
    rw [eq_div_iff hDpos.ne', sub_mul, div_mul_cancel₀ _ hDpos.ne', hD]
    ring
  obtain ⟨m, hm1, hm2, hm3⟩ := hcat z1 z2 (b * h1 / D) ht0 ht1
  rw [h1t] at hm2 hm3
  refine ⟨(m, ⟨n * h1 * h2 / D, by positivity⟩), ?_, ?_, ?_⟩
  · rw [eq_div_iff hnpos.ne']
    show (dist z1 m ^ 2 + h1 ^ 2 + (n * h1 * h2 / D) ^ 2) / (2 * h1 * (n * h1 * h2 / D)) * n =
      a + b * ((dist z1 z2 ^ 2 + h1 ^ 2 + h2 ^ 2) / (2 * h1 * h2))
    rw [hm1]
    exact OMA.alg1 a b h1 h2 (dist z1 z2) n D hh1 hh2 hnpos hDpos hD hn2
  · rw [eq_div_iff hnpos.ne']
    show (dist z2 m ^ 2 + h2 ^ 2 + (n * h1 * h2 / D) ^ 2) / (2 * h2 * (n * h1 * h2 / D)) * n =
      a * ((dist z1 z2 ^ 2 + h1 ^ 2 + h2 ^ 2) / (2 * h1 * h2)) + b
    rw [hm2]
    exact OMA.alg2 a b h1 h2 (dist z1 z2) n D hh1 hh2 hnpos hDpos hD hn2
  · rintro ⟨z3, h3, hh3⟩
    rw [le_div_iff₀ hnpos]
    show (dist z3 m ^ 2 + h3 ^ 2 + (n * h1 * h2 / D) ^ 2) / (2 * h3 * (n * h1 * h2 / D)) * n ≤
      a * ((dist z3 z1 ^ 2 + h3 ^ 2 + h1 ^ 2) / (2 * h3 * h1)) +
        b * ((dist z3 z2 ^ 2 + h3 ^ 2 + h2 ^ 2) / (2 * h3 * h2))
    rw [← OMA.alg3 a b h1 h2 h3 (dist z1 z2) (dist z3 z1) (dist z3 z2) n D hh1 hh2 hh3 hnpos
      hDpos hD hn2]
    have hB := hm3 z3
    gcongr
