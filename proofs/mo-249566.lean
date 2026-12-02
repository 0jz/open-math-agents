import OMAStatements.S_mo_249566
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_249566.main := by
  refine ⟨?_, ?_⟩
  · intro x y F G hx hy hF hG
    have hr0 : 0 ≤ x ^ 2 + y ^ 2 := by positivity
    have hr2 : Real.sqrt (x ^ 2 + y ^ 2) ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt hr0
    have hrx : x < Real.sqrt (x ^ 2 + y ^ 2) := by
      apply Real.lt_sqrt_of_sq_lt
      nlinarith [sq_pos_of_pos hy]
    simp only [OMA.S_mo_249566.fSol]
    generalize Real.sqrt (x ^ 2 + y ^ 2) = r at hr2 hrx
    constructor
    · rintro ⟨h1, h2⟩
      have hGy : G = y ^ 2 := by
        have : G * (G - y ^ 2) = 0 := by ring_nf; ring_nf at h2; linarith
        rcases mul_eq_zero.1 this with h | h
        · exact absurd h hG.ne'
        · linarith
      refine ⟨hGy, ?_⟩
      subst hGy
      have : (F - x * (x + r)) * (F - x * (x - r)) = 0 := by
        ring_nf; ring_nf at h1; nlinarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · have : x * (x - r) < 0 := mul_neg_of_pos_of_neg hx (by linarith)
        linarith
    · rintro ⟨h1, h2⟩
      subst h1 h2
      constructor
      · have : (x * (x + r)) ^ 2 - x ^ 2 * (2 * (x * (x + r)) + y ^ 2)
            = x ^ 2 * (r ^ 2 - (x ^ 2 + y ^ 2)) := by ring
        rw [hr2] at this; linarith
      · ring
  · intro h
    have hc := h 2
    have hP : ((1 : ℝ), (2 / 15 : ℝ)) ∈ {p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) |
        2 ≤ OMA.S_mo_249566.fSol p} := by
      refine ⟨⟨by simp, by simp⟩, ?_⟩
      simp only [OMA.S_mo_249566.fSol]
      have : (1 : ℝ) ≤ Real.sqrt (1 ^ 2 + (2 / 15) ^ 2) := Real.le_sqrt_of_sq_le (by norm_num)
      linarith
    have hQ : ((3 / 5 : ℝ), (8 / 3 : ℝ)) ∈ {p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) |
        2 ≤ OMA.S_mo_249566.fSol p} := by
      refine ⟨⟨by simp, by simp⟩, ?_⟩
      simp only [OMA.S_mo_249566.fSol]
      have : (41 / 15 : ℝ) ≤ Real.sqrt ((3 / 5) ^ 2 + (8 / 3) ^ 2) :=
        Real.le_sqrt_of_sq_le (by norm_num)
      linarith
    have hm := hc hP hQ (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    have hmid : (1 / 2 : ℝ) • ((1 : ℝ), (2 / 15 : ℝ)) + (1 / 2 : ℝ) • ((3 / 5 : ℝ), (8 / 3 : ℝ))
        = ((4 / 5 : ℝ), (7 / 5 : ℝ)) := by
      ext <;> simp <;> norm_num
    rw [hmid] at hm
    have h2 := hm.2
    simp only [OMA.S_mo_249566.fSol] at h2
    have : Real.sqrt ((4 / 5 : ℝ) ^ 2 + (7 / 5) ^ 2) < 17 / 10 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
