import OMAStatements.S_mo_382896
import Mathlib

namespace W264M382

theorem lin_zero {s : ℝ} (hs : Irrational s) (P Q : ℤ) (h : (P : ℝ) + (Q : ℝ) * s = 0) :
    P = 0 ∧ Q = 0 := by
  have hQ : Q = 0 := by
    by_contra hQ
    have hQ' : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ
    apply (irrational_iff_ne_rational s).1 hs (-P) Q hQ
    field_simp
    push_cast
    linarith
  subst hQ
  refine ⟨?_, rfl⟩
  simpa using h

theorem bezout3 (a b c : ℤ) (hg : Int.gcd a (Int.gcd b c) = 1) (m : ℤ)
    (h1 : a ∣ m * b) (h2 : a ∣ m * c) : a ∣ m := by
  have e1 := Int.gcd_eq_gcd_ab a (Int.gcd b c : ℤ)
  have e2 := Int.gcd_eq_gcd_ab b c
  rw [hg, Nat.cast_one] at e1
  have heq : m = m * a * Int.gcdA a (Int.gcd b c) +
      (m * b * Int.gcdA b c + m * c * Int.gcdB b c) * Int.gcdB a (Int.gcd b c) := by
    linear_combination m * e1 + m * Int.gcdB a (Int.gcd b c) * e2
  have hd : a ∣ m * a * Int.gcdA a (Int.gcd b c) +
      (m * b * Int.gcdA b c + m * c * Int.gcdB b c) * Int.gcdB a (Int.gcd b c) := by
    apply dvd_add
    · exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_refl a) m) _
    · exact Dvd.dvd.mul_right (dvd_add (Dvd.dvd.mul_right h1 _) (Dvd.dvd.mul_right h2 _)) _
  rwa [← heq] at hd

end W264M382

open W264M382 in
theorem OMA.solution : type_of% @OMA.S_mo_382896.main := by
  intro a b c ha hg hD hns D θ S U φ
  have hDz : D = b ^ 2 - 4 * a * c := rfl
  have hDr : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hss : Real.sqrt (D : ℝ) * Real.sqrt (D : ℝ) = (D : ℝ) := Real.mul_self_sqrt hDr.le
  have hDe : (D : ℝ) = (b : ℝ) ^ 2 - 4 * a * c := by
    rw [hDz]; push_cast; ring
  have hirr : Irrational (Real.sqrt (D : ℝ)) :=
    (irrational_sqrt_intCast_iff_of_nonneg hD.le).2 hns
  have har : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  have hθ : θ = ((b : ℝ) + Real.sqrt (D : ℝ)) / (2 * a) := rfl
  have h2a : θ * (2 * a) = b + Real.sqrt (D : ℝ) := by
    rw [hθ]; field_simp
  have hq : (a : ℝ) * θ ^ 2 = b * θ - c := by
    have h4 : (4 * (a : ℝ)) * (a * θ ^ 2 - (b * θ - c)) = 0 := by
      linear_combination (2 * a * θ + Real.sqrt (D : ℝ) - b) * h2a + hss + hDe
    rcases mul_eq_zero.1 h4 with h | h
    · exfalso; apply har; linarith
    · linarith
  have fixiff : ∀ k l m n : ℤ, ((k : ℝ) * θ + l = θ * ((m : ℝ) * θ + n)) ↔
      (a * k = m * b + a * n ∧ a * l = -(m * c)) := by
    intro k l m n
    constructor
    · intro h
      have h' : ((a * k - m * b - a * n : ℤ) : ℝ) * θ + ((a * l + m * c : ℤ) : ℝ) = 0 := by
        push_cast
        linear_combination (a : ℝ) * h + (m : ℝ) * hq
      have h2 : (((a * k - m * b - a * n) * b + 2 * a * (a * l + m * c) : ℤ) : ℝ)
          + ((a * k - m * b - a * n : ℤ) : ℝ) * Real.sqrt (D : ℝ) = 0 := by
        have := h'
        push_cast at this ⊢
        linear_combination 2 * (a : ℝ) * this - ((a : ℝ) * k - m * b - a * n) * h2a
      obtain ⟨h3, h4⟩ := lin_zero hirr _ _ h2
      have h5 : a * k = m * b + a * n := by linarith
      rw [h4, zero_mul, zero_add] at h3
      have h6 : a * (2 * (a * l + m * c)) = 0 := by linear_combination h3
      rcases mul_eq_zero.1 h6 with h7 | h7
      · exact absurd h7 ha
      · exact ⟨h5, by linarith⟩
    · rintro ⟨h1, h2⟩
      have h1' : (a : ℝ) * k = m * b + a * n := by exact_mod_cast h1
      have h2' : (a : ℝ) * l = -(m * c) := by exact_mod_cast h2
      have h3 : (a : ℝ) * ((k : ℝ) * θ + l - θ * ((m : ℝ) * θ + n)) = 0 := by
        linear_combination θ * h1' + h2' - (m : ℝ) * hq
      rcases mul_eq_zero.1 h3 with h | h
      · exact absurd h har
      · linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro g ⟨hdet, hfix⟩
    obtain ⟨h1, h2⟩ := (fixiff _ _ _ _).1 hfix
    have hdv : a ∣ g 1 0 := by
      apply bezout3 a b c hg
      · exact ⟨g 0 0 - g 1 1, by linarith⟩
      · exact ⟨-(g 0 1), by linarith⟩
    obtain ⟨v, hv⟩ := hdv
    have hk : g 0 0 = v * b + g 1 1 := by
      have : a * (g 0 0 - (v * b + g 1 1)) = 0 := by rw [hv] at h1; linear_combination h1
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h ha
      · linarith
    have hl : g 0 1 = -(v * c) := by
      have : a * (g 0 1 + v * c) = 0 := by rw [hv] at h2; linear_combination h2
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h ha
      · linarith
    have hvr : ((g 1 0 : ℤ) : ℝ) = a * v := by rw [hv]; push_cast; ring
    refine ⟨2 * g 1 1 + b * v, v, ?_, ?_⟩
    · rw [Matrix.det_fin_two, Int.isUnit_iff] at hdet
      rw [hk, hl, hv] at hdet
      rcases hdet with h | h
      · left; linear_combination 4 * h - v ^ 2 * hDz
      · right; linear_combination 4 * h - v ^ 2 * hDz
    · show (g 1 0 : ℝ) * θ + (g 1 1 : ℝ) = _
      rw [hvr]; push_cast
      linear_combination ((v : ℝ) / 2) * h2a
  · rintro g ⟨hdg, fg⟩ h ⟨hdh, fh⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [Matrix.det_mul]; exact hdg.mul hdh
    · simp only [Matrix.mul_apply, Fin.sum_univ_two]
      push_cast
      linear_combination ((g 0 0 : ℝ) - θ * g 1 0) * fh + ((h 1 0 : ℝ) * θ + h 1 1) * fg
    · show ((g * h) 1 0 : ℝ) * θ + ((g * h) 1 1 : ℝ) =
        ((g 1 0 : ℝ) * θ + g 1 1) * ((h 1 0 : ℝ) * θ + h 1 1)
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      push_cast
      linear_combination (g 1 0 : ℝ) * fh
  · rintro g ⟨_, fg⟩ h ⟨_, fh⟩ hgh
    have hgh' : (g 1 0 : ℝ) * θ + g 1 1 = (h 1 0 : ℝ) * θ + h 1 1 := hgh
    have h2 : (((g 1 0 - h 1 0) * b + 2 * a * (g 1 1 - h 1 1) : ℤ) : ℝ)
        + ((g 1 0 - h 1 0 : ℤ) : ℝ) * Real.sqrt (D : ℝ) = 0 := by
      push_cast
      linear_combination 2 * (a : ℝ) * hgh' - ((g 1 0 : ℝ) - h 1 0) * h2a
    obtain ⟨h3, h4⟩ := lin_zero hirr _ _ h2
    have e10 : g 1 0 = h 1 0 := by linarith
    rw [h4, zero_mul, zero_add] at h3
    have e11 : g 1 1 = h 1 1 := by
      have : a * (2 * (g 1 1 - h 1 1)) = 0 := by linear_combination h3
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h ha
      · linarith
    obtain ⟨g1, g2⟩ := (fixiff _ _ _ _).1 fg
    obtain ⟨k1, k2⟩ := (fixiff _ _ _ _).1 fh
    have e00 : g 0 0 = h 0 0 := by
      have : a * (g 0 0 - h 0 0) = 0 := by rw [e10, e11] at g1; linear_combination g1 - k1
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h ha
      · linarith
    have e01 : g 0 1 = h 0 1 := by
      have : a * (g 0 1 - h 0 1) = 0 := by rw [e10] at g2; linear_combination g2 - k2
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h ha
      · linarith
    ext i j
    fin_cases i <;> fin_cases j
    · exact e00
    · exact e01
    · exact e10
    · exact e11
  · intro u v huv
    rcases Int.even_or_odd (u - b * v) with ⟨w, hw⟩ | ⟨t, ht⟩
    · refine ⟨!![w + b * v, -(c * v); a * v, w], ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Matrix.det_fin_two, Int.isUnit_iff]
        simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.empty_val', Matrix.cons_val_fin_one]
        rcases huv with h | h
        · left
          have : 4 * ((w + b * v) * w - -(c * v) * (a * v)) = 4 := by
            have hu : u = 2 * w + b * v := by linarith
            rw [hu, hDz] at h; linear_combination h
          omega
        · right
          have : 4 * ((w + b * v) * w - -(c * v) * (a * v)) = -4 := by
            have hu : u = 2 * w + b * v := by linarith
            rw [hu, hDz] at h; linear_combination h
          omega
      · rw [fixiff]
        simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.empty_val', Matrix.cons_val_fin_one]
        constructor <;> ring
      · show ((a * v : ℤ) : ℝ) * θ + ((w : ℤ) : ℝ) = _
        have hu : (u : ℝ) = 2 * w + b * v := by
          have : u = 2 * w + b * v := by linarith
          exact_mod_cast this
        rw [hu]; push_cast
        linear_combination ((v : ℝ) / 2) * h2a
      · simp; linarith
      · simp
      · simp
      · simp; linarith
    · exfalso
      have hu : u = b * v + 2 * t + 1 := by linarith
      rcases huv with h | h
      · have : 2 * (2 * t * b * v + 2 * t ^ 2 + 2 * t + b * v + 2 * a * c * v ^ 2) + 1 = 4 := by
          rw [hu, hDz] at h; linear_combination h
        omega
      · have : 2 * (2 * t * b * v + 2 * t ^ 2 + 2 * t + b * v + 2 * a * c * v ^ 2) + 1 = -4 := by
          rw [hu, hDz] at h; linear_combination h
        omega
