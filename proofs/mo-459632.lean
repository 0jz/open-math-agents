import OMAStatements.S_mo_459632
import Mathlib

namespace OMA.P_mo_459632

open MvPolynomial

abbrev P3 := MvPolynomial (Fin 3) ℚ

theorem single_eq (d : Fin 3 →₀ ℕ) (i : Fin 3) :
    Finsupp.single i 1 = d ↔ (d 0 = if i = 0 then 1 else 0) ∧ (d 1 = if i = 1 then 1 else 0) ∧
      (d 2 = if i = 2 then 1 else 0) := by
  constructor
  · rintro rfl
    fin_cases i <;> simp
  · intro h
    ext j
    fin_cases j <;> simp [Finsupp.single_apply] <;> fin_cases i <;> simp_all

theorem zero_eq (d : Fin 3 →₀ ℕ) : (0 : Fin 3 →₀ ℕ) = d ↔ d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 0 := by
  constructor
  · rintro rfl; simp
  · intro h
    ext j
    fin_cases j <;> simp_all

theorem zne (i : Fin 3) : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single i 1 := by
  intro h
  have := congrArg (fun x : Fin 3 →₀ ℕ => x i) h
  simp at this

theorem degsum (d : Fin 3 →₀ ℕ) : ∑ i ∈ d.support, d i = d 0 + d 1 + d 2 := by
  rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simpa using hi)]
  simp [Fin.sum_univ_three]

theorem lin (f : P3) (hf : f.totalDegree ≤ 1) :
    f = C (coeff 0 f) + ∑ i, C (coeff (Finsupp.single i 1) f) * X i := by
  ext d
  simp only [coeff_add, coeff_C, coeff_sum, coeff_C_mul, coeff_X', Fin.sum_univ_three]
  by_cases hd : 2 ≤ d 0 + d 1 + d 2
  · rw [coeff_eq_zero_of_totalDegree_lt (by rw [degsum]; omega)]
    have n0 : ¬ (0 : Fin 3 →₀ ℕ) = d := fun h => by rw [zero_eq] at h; omega
    have n1 : ¬ Finsupp.single (0 : Fin 3) 1 = d := fun h => by rw [single_eq] at h; simp at h; omega
    have n2 : ¬ Finsupp.single (1 : Fin 3) 1 = d := fun h => by rw [single_eq] at h; simp at h; omega
    have n3 : ¬ Finsupp.single (2 : Fin 3) 1 = d := fun h => by rw [single_eq] at h; simp at h; omega
    simp [n0, n1, n2, n3]
  · have h0 := zero_eq d
    have h1 := single_eq d 0
    have h2 := single_eq d 1
    have h3 := single_eq d 2
    simp only [Fin.isValue, Fin.reduceEq, if_true, if_false] at h1 h2 h3
    rcases Nat.lt_or_ge (d 0 + d 1 + d 2) 1 with hs | hs
    · have : d = 0 := (h0.mpr (by omega)).symm
      subst this
      simp
    · by_cases e0 : d 0 = 1
      · have : d = Finsupp.single 0 1 := (h1.mpr (by omega)).symm
        subst this
        simp [zne, Finsupp.single_eq_single_iff]
      · by_cases e1 : d 1 = 1
        · have : d = Finsupp.single 1 1 := (h2.mpr (by omega)).symm
          subst this
          simp [zne, Finsupp.single_eq_single_iff]
        · have : d = Finsupp.single 2 1 := (h3.mpr (by omega)).symm
          subst this
          simp [zne, Finsupp.single_eq_single_iff]

theorem evalf (f : P3) (hf : f.totalDegree ≤ 1) (v : Fin 3 → ℚ) :
    eval v f = coeff 0 f + coeff (Finsupp.single 0 1) f * v 0 + coeff (Finsupp.single 1 1) f * v 1
      + coeff (Finsupp.single 2 1) f * v 2 := by
  conv_lhs => rw [lin f hf]
  simp [Fin.sum_univ_three]
  ring

theorem key (f g : P3) (hs : f.IsSymmetric) (hfg : f * g = X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3)
    (h1 : f.totalDegree = 1) : False := by
  have hf : f.totalDegree ≤ 1 := h1.le
  set c0 := coeff 0 f
  set a := coeff (Finsupp.single 0 1) f
  have hsym : ∀ (σ : Equiv.Perm (Fin 3)) (v : Fin 3 → ℚ), eval (v ∘ σ) f = eval v f := by
    intro σ v
    rw [← eval_rename, hs σ]
  have hb : coeff (Finsupp.single 1 1) f = a := by
    have := hsym (Equiv.swap 0 1) ![1, 0, 0]
    rw [evalf f hf, evalf f hf] at this
    simp [Equiv.swap_apply_of_ne_of_ne] at this
    linarith
  have hc : coeff (Finsupp.single 2 1) f = a := by
    have := hsym (Equiv.swap 0 2) ![1, 0, 0]
    rw [evalf f hf, evalf f hf] at this
    simp [Equiv.swap_apply_of_ne_of_ne] at this
    linarith
  have hev : ∀ v, eval v f = c0 + a * (v 0 + v 1 + v 2) := by
    intro v; rw [evalf f hf, hb, hc]; ring
  have hp : ∀ v, eval v f * eval v g = v 0 ^ 3 + v 1 ^ 3 + v 2 ^ 3 := by
    intro v
    have := congrArg (eval v) hfg
    simpa using this
  have ha : a ≠ 0 := by
    intro ha0
    have : f = C c0 := by
      conv_lhs => rw [lin f hf]
      simp [Fin.sum_univ_three, hb, hc, ha0, c0]
      exact ha0
    rw [this, totalDegree_C] at h1
    exact absurd h1 (by norm_num)
  have hc0 : c0 = 0 := by
    have := hp (fun i => if i = 0 then -c0 / a else 0)
    rw [hev] at this
    simp at this
    field_simp at this
    have h3 : c0 ^ 3 = 0 := by nlinarith [this]
    exact pow_eq_zero_iff (by norm_num) |>.mp h3
  have := hp (fun i => if i = 2 then -2 else 1)
  rw [hev, hc0] at this
  norm_num [Fin.ext_iff] at this

end OMA.P_mo_459632

open MvPolynomial OMA.P_mo_459632 in
theorem OMA.solution : type_of% @OMA.S_mo_459632.main := by
  intro f g hf hg hfg
  have e : OMA.S_mo_459632.s3 - OMA.S_mo_459632.s21 + OMA.S_mo_459632.s111
      = (X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3 : P3) := by
    simp only [OMA.S_mo_459632.s3, OMA.S_mo_459632.s21, OMA.S_mo_459632.s111]; ring
  rw [e] at hfg
  by_contra hne
  push Not at hne
  obtain ⟨hf0, hg0⟩ := hne
  have fne : f ≠ 0 := by rintro rfl; simp at hf0
  have gne : g ≠ 0 := by rintro rfl; simp at hg0
  have hdeg := totalDegree_mul_of_isDomain fne gne
  have hle : (X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3 : P3).totalDegree ≤ 3 := by
    have h : (X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3 : P3).IsHomogeneous 3 :=
      (((isHomogeneous_X_pow _ _).add (isHomogeneous_X_pow _ _)).add (isHomogeneous_X_pow _ _))
    exact h.totalDegree_le
  rw [hfg] at hdeg
  rcases Nat.lt_or_ge f.totalDegree 2 with h | h
  · exact key f g hf hfg (by omega)
  · exact key g f hg (by rw [mul_comm]; exact hfg) (by omega)
