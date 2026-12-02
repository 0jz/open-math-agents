import OMAStatements.S_mo_438941
import Mathlib

namespace OMA.W257

theorem lemA (k1 m1 l1 k2 m2 l2 : ℝ) (hk1 : k1 ≠ 0) (hk2 : k2 ≠ 0)
    (t1 y1 z1 t2 y2 z2 t3 y3 z3 : ℝ)
    (e11 : k1 * y1 = m1 + l1 * t1) (e12 : k2 * z1 = m2 + l2 * t1) (s1 : t1 ^ 2 + y1 ^ 2 + z1 ^ 2 = 1)
    (e21 : k1 * y2 = m1 + l1 * t2) (e22 : k2 * z2 = m2 + l2 * t2) (s2 : t2 ^ 2 + y2 ^ 2 + z2 ^ 2 = 1)
    (e31 : k1 * y3 = m1 + l1 * t3) (e32 : k2 * z3 = m2 + l2 * t3) (s3 : t3 ^ 2 + y3 ^ 2 + z3 ^ 2 = 1) :
    (t1 = t2 ∧ y1 = y2 ∧ z1 = z2) ∨ (t1 = t3 ∧ y1 = y3 ∧ z1 = z3) ∨
      (t2 = t3 ∧ y2 = y3 ∧ z2 = z3) := by
  have det : ∀ t y z t' y' z' : ℝ, k1 * y = m1 + l1 * t → k2 * z = m2 + l2 * t →
      k1 * y' = m1 + l1 * t' → k2 * z' = m2 + l2 * t' → t = t' → (t = t' ∧ y = y' ∧ z = z') := by
    intro t y z t' y' z' h1 h2 h3 h4 h
    subst h
    exact ⟨rfl, mul_left_cancel₀ hk1 (h1.trans h3.symm), mul_left_cancel₀ hk2 (h2.trans h4.symm)⟩
  have Q : ∀ t y z : ℝ, k1 * y = m1 + l1 * t → k2 * z = m2 + l2 * t → t ^ 2 + y ^ 2 + z ^ 2 = 1 →
      (k1 ^ 2 * k2 ^ 2 + k2 ^ 2 * l1 ^ 2 + k1 ^ 2 * l2 ^ 2) * t ^ 2
        + (2 * k2 ^ 2 * m1 * l1 + 2 * k1 ^ 2 * m2 * l2) * t
        + (k2 ^ 2 * m1 ^ 2 + k1 ^ 2 * m2 ^ 2 - k1 ^ 2 * k2 ^ 2) = 0 := by
    intro t y z h1 h2 hs
    have e : k1 ^ 2 * k2 ^ 2 * t ^ 2 + k2 ^ 2 * (m1 + l1 * t) ^ 2 + k1 ^ 2 * (m2 + l2 * t) ^ 2
        - k1 ^ 2 * k2 ^ 2 = 0 := by
      rw [← h1, ← h2]
      linear_combination k1 ^ 2 * k2 ^ 2 * hs
    linear_combination e
  by_cases h12 : t1 = t2
  · exact Or.inl (det _ _ _ _ _ _ e11 e12 e21 e22 h12)
  by_cases h13 : t1 = t3
  · exact Or.inr (Or.inl (det _ _ _ _ _ _ e11 e12 e31 e32 h13))
  by_cases h23 : t2 = t3
  · exact Or.inr (Or.inr (det _ _ _ _ _ _ e21 e22 e31 e32 h23))
  exfalso
  have Q1 := Q t1 y1 z1 e11 e12 s1
  have Q2 := Q t2 y2 z2 e21 e22 s2
  have Q3 := Q t3 y3 z3 e31 e32 s3
  set α := k1 ^ 2 * k2 ^ 2 + k2 ^ 2 * l1 ^ 2 + k1 ^ 2 * l2 ^ 2 with hα
  set β := 2 * k2 ^ 2 * m1 * l1 + 2 * k1 ^ 2 * m2 * l2 with hβ
  have hαpos : 0 < α := by
    have : 0 < k1 ^ 2 * k2 ^ 2 := by positivity
    have h2 : 0 ≤ k2 ^ 2 * l1 ^ 2 := by positivity
    have h3 : 0 ≤ k1 ^ 2 * l2 ^ 2 := by positivity
    rw [hα]
    linarith
  have A12 : α * (t1 + t2) + β = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h12)
    linear_combination Q1 - Q2
  have A13 : α * (t1 + t3) + β = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h13)
    linear_combination Q1 - Q3
  have : α * (t2 - t3) = 0 := by linear_combination A12 - A13
  rcases mul_eq_zero.mp this with h | h
  · exact hαpos.ne' h
  · exact h23 (sub_eq_zero.mp h)

theorem alg (a b c : ℝ) (hn : a ^ 2 + b ^ 2 + c ^ 2 = 1)
    (p0 p1 p2 q0 q1 q2 r0 r1 r2 : ℝ)
    (sp : p0 ^ 2 + p1 ^ 2 + p2 ^ 2 = 1) (ip : a * p0 + b * p1 + c * p2 = 0)
    (dp : a + b + c + 2 * p1 * b + 4 * p2 * c = 0)
    (sq : q0 ^ 2 + q1 ^ 2 + q2 ^ 2 = 1) (iq : a * q0 + b * q1 + c * q2 = 0)
    (dq : a + b + c + 2 * q1 * b + 4 * q2 * c = 0)
    (sr : r0 ^ 2 + r1 ^ 2 + r2 ^ 2 = 1) (ir : a * r0 + b * r1 + c * r2 = 0)
    (dr : a + b + c + 2 * r1 * b + 4 * r2 * c = 0) :
    (p0 = q0 ∧ p1 = q1 ∧ p2 = q2) ∨ (p0 = r0 ∧ p1 = r1 ∧ p2 = r2) ∨
      (q0 = r0 ∧ q1 = r1 ∧ q2 = r2) := by
  by_cases hb : b = 0
  · subst hb
    by_cases ha : a = 0
    · subst ha
      exfalso
      have h1 : c * p2 = 0 := by linarith
      have h2 : c = 0 := by linarith
      subst h2
      norm_num at hn
    by_cases hc : c = 0
    · subst hc
      exfalso
      have : a = 0 := by linarith
      exact ha this
    have := lemA (4 * a) (a + c) 0 (4 * c) (-(a + c)) 0 (by simpa using ha) (by simpa using hc)
      p1 p0 p2 q1 q0 q2 r1 r0 r2
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
    rcases this with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h2, h1, h3⟩
    · exact Or.inr (Or.inl ⟨h2, h1, h3⟩)
    · exact Or.inr (Or.inr ⟨h2, h1, h3⟩)
  by_cases hc : c = 0
  · subst hc
    by_cases ha : a = 0
    · subst ha
      exfalso
      have h1 : b * p1 = 0 := by linarith
      have h2 : b = 0 := by linarith
      exact hb h2
    have := lemA (2 * a) (a + b) 0 (2 * b) (-(a + b)) 0 (by simpa using ha) (by simpa using hb)
      p2 p0 p1 q2 q0 q1 r2 r0 r1
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
    rcases this with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h2, h3, h1⟩
    · exact Or.inr (Or.inl ⟨h2, h3, h1⟩)
    · exact Or.inr (Or.inr ⟨h2, h3, h1⟩)
  exact lemA (2 * b) (a + b + c) (-4 * a) (2 * c) (-(a + b + c)) (2 * a)
    (by simpa using hb) (by simpa using hc) p0 p1 p2 q0 q1 q2 r0 r1 r2
    (by linarith) (by linarith) sp (by linarith) (by linarith) sq
    (by linarith) (by linarith) sr

open OMA.S_mo_438941

noncomputable def UU (y : Ambient) : ℝ := y 0 + y 1 + y 2 + y 1 ^ 2 + 2 * y 2 ^ 2

noncomputable def uu (x : S2) : ℝ := UU (x : Ambient)

open scoped Manifold ContDiff EuclideanSpace in
theorem uu_smooth : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ uu := by
  have hU : ContDiff ℝ ∞ UU := by
    unfold UU
    fun_prop
  exact hU.contMDiff.comp contMDiff_coe_sphere

theorem nd (x n : S2) (h : inner ℝ (n : Ambient) (x : Ambient) = 0) :
    normalDerivative uu x n h
      = (n : Ambient) 0 + (n : Ambient) 1 + (n : Ambient) 2
        + 2 * (x : Ambient) 1 * (n : Ambient) 1 + 4 * (x : Ambient) 2 * (n : Ambient) 2 := by
  unfold normalDerivative
  have hc : HasDerivAt Real.cos (-Real.sin 0) 0 := Real.hasDerivAt_cos 0
  have hs : HasDerivAt Real.sin (Real.cos 0) 0 := Real.hasDerivAt_sin 0
  have hi : ∀ i : Fin 3, HasDerivAt
      (fun t : ℝ => Real.cos t * (x : Ambient) i + Real.sin t * (n : Ambient) i)
      (-Real.sin 0 * (x : Ambient) i + Real.cos 0 * (n : Ambient) i) 0 :=
    fun i => (hc.mul_const _).add (hs.mul_const _)
  have H := ((((hi 0).add (hi 1)).add (hi 2)).add ((hi 1).pow 2)).add (((hi 2).pow 2).const_mul 2)
  have hf : (fun t : ℝ => uu (normalCurve x n h t)) = fun t : ℝ =>
      (Real.cos t * (x : Ambient) 0 + Real.sin t * (n : Ambient) 0)
      + (Real.cos t * (x : Ambient) 1 + Real.sin t * (n : Ambient) 1)
      + (Real.cos t * (x : Ambient) 2 + Real.sin t * (n : Ambient) 2)
      + (Real.cos t * (x : Ambient) 1 + Real.sin t * (n : Ambient) 1) ^ 2
      + 2 * (Real.cos t * (x : Ambient) 2 + Real.sin t * (n : Ambient) 2) ^ 2 := by
    funext t
    simp [uu, UU, normalCurve]
  rw [hf]
  have H2 : HasDerivAt (fun t : ℝ =>
      (Real.cos t * (x : Ambient) 0 + Real.sin t * (n : Ambient) 0)
      + (Real.cos t * (x : Ambient) 1 + Real.sin t * (n : Ambient) 1)
      + (Real.cos t * (x : Ambient) 2 + Real.sin t * (n : Ambient) 2)
      + (Real.cos t * (x : Ambient) 1 + Real.sin t * (n : Ambient) 1) ^ 2
      + 2 * (Real.cos t * (x : Ambient) 2 + Real.sin t * (n : Ambient) 2) ^ 2) _ 0 := H
  rw [H2.deriv]
  simp
  ring

theorem sph (x : S2) : (x : Ambient) 0 ^ 2 + (x : Ambient) 1 ^ 2 + (x : Ambient) 2 ^ 2 = 1 := by
  have h := x.2
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three] at h
  simpa using h

theorem inn (n x : Ambient) : inner ℝ n x = n 0 * x 0 + n 1 * x 1 + n 2 * x 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

theorem pt_ext (x y : S2) (h : (x : Ambient) 0 = (y : Ambient) 0 ∧
    (x : Ambient) 1 = (y : Ambient) 1 ∧ (x : Ambient) 2 = (y : Ambient) 2) : x = y := by
  apply Subtype.ext
  ext i
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2

end OMA.W257

open OMA.W257 OMA.S_mo_438941 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_438941.main) := by
  intro hmain
  obtain ⟨n, x1, x2, x3, h12, h13, h23, h1, h2, h3, d1, d2, d3⟩ := hmain uu uu_smooth
  rw [nd] at d1 d2 d3
  rw [inn] at h1 h2 h3
  have := alg _ _ _ (sph n) _ _ _ _ _ _ _ _ _ (sph x1) h1 d1 (sph x2) h2 d2 (sph x3) h3 d3
  rcases this with h | h | h
  · exact h12 (pt_ext _ _ h)
  · exact h13 (pt_ext _ _ h)
  · exact h23 (pt_ext _ _ h)
