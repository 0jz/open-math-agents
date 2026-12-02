import OMAStatements.S_mo_154103
import Mathlib

namespace OMA.W241

open Real

theorem cdist (c v w : Circle) : dist (c * v) (c * w) = dist v w := by
  change dist ((c * v : Circle) : ℂ) ((c * w : Circle) : ℂ) = dist (v : ℂ) (w : ℂ)
  rw [Circle.coe_mul, Circle.coe_mul, Complex.dist_eq,
    Complex.dist_eq, ← mul_sub, norm_mul, Circle.norm_coe, one_mul]

theorem cpi (q : Circle) : dist (Circle.exp π * q) q = 2 := by
  change dist ((Circle.exp π * q : Circle) : ℂ) (q : ℂ) = 2
  rw [Circle.coe_mul, Complex.dist_eq, Circle.coe_exp, Complex.exp_pi_mul_I]
  have : (-1 * (q : ℂ) - q) = (-2 : ℂ) * q := by ring
  rw [this, norm_mul, Circle.norm_coe]
  simp

theorem bd (h : ℝ → ℝ) (hc : Continuous h) (p q : Circle)
    (H : ∀ t, dist (Circle.exp (h t) * p) q ≤ 1) : ∀ t, |h t - h 0| < 2 * π := by
  intro t
  by_contra hcon
  rw [not_lt] at hcon
  obtain ⟨u0, hu0⟩ := Circle.exp_surjective (Circle.exp π * q * p⁻¹)
  set m := min (h 0) (h t) with hm
  set M := max (h 0) (h t) with hM
  have hMm : 2 * π ≤ M - m := by
    rw [hm, hM, max_sub_min_eq_abs]
    exact hcon
  have hpi : 0 < 2 * π := by positivity
  set k : ℤ := ⌈(m - u0) / (2 * π)⌉ with hk
  have k1 : (m - u0) / (2 * π) ≤ k := Int.le_ceil _
  have k2 : (k : ℝ) < (m - u0) / (2 * π) + 1 := Int.ceil_lt_add_one _
  have k1' : m - u0 ≤ k * (2 * π) := by
    rwa [div_le_iff₀ hpi] at k1
  have k2' : k * (2 * π) < m - u0 + 2 * π := by
    have := mul_lt_mul_of_pos_right k2 hpi
    rw [add_mul, div_mul_cancel₀ _ hpi.ne', one_mul] at this
    exact this
  have hu : u0 + k * (2 * π) ∈ Set.uIcc (h 0) (h t) := by
    rw [Set.uIcc, Set.mem_Icc]
    constructor <;> linarith
  obtain ⟨t', -, ht'⟩ := intermediate_value_uIcc (hc.continuousOn (s := Set.uIcc 0 t)) hu
  have h2 := H t'
  rw [ht', Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one, hu0] at h2
  have e : Circle.exp π * q * p⁻¹ * p = Circle.exp π * q := by
    rw [mul_assoc, inv_mul_cancel, mul_one]
  rw [e, cpi] at h2
  linarith

noncomputable def fl : Flow ℝ (Set.Icc (1 : ℝ) 2 × Circle) where
  toFun t x := (x.1, Circle.exp ((x.1 : ℝ) * t) * x.2)
  cont' := by
    unfold Function.uncurry
    fun_prop
  map_add' := by
    intro t₁ t₂ x
    refine Prod.ext rfl ?_
    show Circle.exp ((x.1 : ℝ) * (t₁ + t₂)) * x.2 =
      Circle.exp ((x.1 : ℝ) * t₁) * (Circle.exp ((x.1 : ℝ) * t₂) * x.2)
    rw [mul_add, Circle.exp_add, mul_assoc]
  map_zero' := by
    intro x
    simp

theorem fl_apply (t : ℝ) (x : Set.Icc (1 : ℝ) 2 × Circle) :
    fl t x = (x.1, Circle.exp ((x.1 : ℝ) * t) * x.2) := rfl

theorem shift (u v : ℝ) (z w : Circle) (h : dist (Circle.exp u * z) (Circle.exp v * w) ≤ 1) :
    dist (Circle.exp (u - v) * z) w ≤ 1 := by
  have := cdist (Circle.exp (-v)) (Circle.exp u * z) (Circle.exp v * w)
  rw [← mul_assoc, ← mul_assoc, ← Circle.exp_add, ← Circle.exp_add, neg_add_cancel,
    Circle.exp_zero, one_mul] at this
  have e : -v + u = u - v := by ring
  rw [e] at this
  rw [this]
  exact h

open OMA.S_mo_154103 in
theorem kh : KatokHasselblattAsQuoted fl := by
  refine ⟨1, one_pos, ?_⟩
  rintro ⟨a, z⟩ ⟨b, w⟩ s hs hs0 H1 H2
  have a1 : (1 : ℝ) ≤ a := a.2.1
  have a2 : (a : ℝ) ≤ 2 := a.2.2
  have b1 : (1 : ℝ) ≤ b := b.2.1
  have b2 : (b : ℝ) ≤ 2 := b.2.2
  have B1 := bd (fun t => (a : ℝ) * t - a * s t) (by fun_prop) z z (by
    intro t
    have := H1 t
    rw [fl_apply, fl_apply, Prod.dist_eq] at this
    exact shift _ _ _ _ ((le_max_right _ _).trans this))
  have B2 := bd (fun t => (a : ℝ) * t - b * s t) (by fun_prop) z w (by
    intro t
    have := H2 t
    rw [fl_apply, fl_apply, Prod.dist_eq] at this
    exact shift _ _ _ _ ((le_max_right _ _).trans this))
  simp only [hs0, mul_zero, sub_zero] at B1 B2
  have hab : (a : ℝ) = b := by
    by_contra hne
    have hd : (a : ℝ) - b ≠ 0 := sub_ne_zero.mpr hne
    have ha0 : (a : ℝ) ≠ 0 := by linarith
    set t := 8 * π / (a * (a - b)) with ht
    have b1' := B1 t
    have b2' := B2 t
    have key : (a : ℝ) * (a * t - b * s t) - b * (a * t - a * s t) = 8 * π := by
      rw [ht]
      field_simp
      ring
    have hp : 0 < π := Real.pi_pos
    have e1 : |(a : ℝ) * (a * t - b * s t)| < 2 * (2 * π) := by
      rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < a)]
      nlinarith [abs_nonneg ((a : ℝ) * t - b * s t)]
    have e2 : |(b : ℝ) * (a * t - a * s t)| < 2 * (2 * π) := by
      rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < b)]
      nlinarith [abs_nonneg ((a : ℝ) * t - a * s t)]
    have e3 := abs_sub ((a : ℝ) * (a * t - b * s t)) (b * (a * t - a * s t))
    rw [key, abs_of_pos (by positivity)] at e3
    linarith
  have hab' : a = b := Subtype.ext hab
  subst hab'
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective (w * z⁻¹)
  refine ⟨θ / a, ?_⟩
  rw [fl_apply]
  refine Prod.ext rfl ?_
  show w = Circle.exp ((a : ℝ) * (θ / a)) * z
  have ha0 : (a : ℝ) ≠ 0 := by linarith
  rw [mul_div_cancel₀ _ ha0, hθ, mul_assoc, inv_mul_cancel, mul_one]

open OMA.S_mo_154103 in
theorem nbw : ¬ BowenWalters fl := by
  intro hBW
  obtain ⟨δ, hδ, H⟩ := hBW 1 one_pos
  set η := min δ 1 with hη
  have η0 : 0 < η := lt_min hδ one_pos
  have η1 : η ≤ 1 := min_le_right _ _
  have ηδ : η ≤ δ := min_le_left _ _
  obtain ⟨t₀, -, h⟩ := H (⟨1, by norm_num⟩, 1) (⟨1 + η, by constructor <;> linarith⟩, 1)
    (fun t => t / (1 + η)) (by fun_prop) (by simp) (by
      intro t
      rw [fl_apply, fl_apply, Prod.dist_eq]
      have e : (1 + η) * (t / (1 + η)) = t := by field_simp
      simp only [one_mul, mul_one, e, dist_self]
      rw [Subtype.dist_eq, Real.dist_eq]
      simp only [sub_add_cancel_left, abs_neg, abs_of_pos η0]
      simpa using ⟨ηδ, hδ.le⟩)
  rw [fl_apply] at h
  have := congrArg (fun p => (p.1 : ℝ)) h
  simp at this
  linarith

end OMA.W241

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_154103.main) := by
  intro h
  exact OMA.W241.nbw ((h _ OMA.W241.fl).mpr OMA.W241.kh)

