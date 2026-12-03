import OMAReductions.R_oeis_a052281_R1

/-!
# Reduction `oeis-a052281.R1.H2.R1`

Partitions the boundary set `B n` of `oeis-a052281.R1.H2` by row-0 tie pattern into five disjoint
strata:
- `H1`: `x 0 = 0`
- `H2`: `0 < x 0 < x 1 < x 2` (with at least one zero in the lower-right 3x3 block)
- `H3`: `0 < x 0 = x 1 < x 2`
- `H4`: `0 < x 0 < x 1 = x 2`
- Stratum E (`0 < x 0 = x 1 = x 2`), which is proved directly inside this reduction, completely
  eliminating the period-9 factor `1 + X^3 + X^6` from the remaining four subgoals.
-/

namespace OMA.R_oeis_a052281_R1_H2_R1
open OMA.S_oeis_a052281
noncomputable section

/-- Boundary stratum with `x 0 = 0`. -/
def H1 : Prop :=
  let M (x : Fin 6 → ℕ) : Fin 4 → Fin 4 → ℕ :=
    ![![0, x 0, x 1, x 2],
    ![x 0, x 1 + x 2 - (x 3 + x 4), x 3, x 4],
    ![x 1, x 3, x 0 + x 2 - (x 3 + x 5), x 5],
    ![x 2, x 4, x 5, x 0 + x 1 - (x 4 + x 5)]]
  let A (n : ℕ) := {x : Fin 6 → ℕ | (x 3+x 4 ≤ x 1+x 2 ∧ x 3+x 5 ≤ x 0+x 2 ∧ x 4+x 5 ≤ x 0+x 1 ∧ ∀ s t : Equiv.Perm (Fin 4), ¬flat (fun i j => M x (s i) (t j)) < flat (M x)) ∧ x 0+x 1+x 2=n ∧ x 0 = 0}
  let X := (PowerSeries.X : PowerSeries ℤ)
  (PowerSeries.mk fun n : ℕ => ((A n).ncard : ℤ)) * ((1-X)^5*(1+X)^2*(1+X^2)*(1+X+X^2)) =
    (1 - X + X^2 + 2*X^4 + X^5 + 3*X^6 - X^8 + X^9 - X^10)

/-- Boundary stratum with `0 < x 0 < x 1 < x 2` and at least one lower-right zero. -/
def H2 : Prop :=
  let M (x : Fin 6 → ℕ) : Fin 4 → Fin 4 → ℕ :=
    ![![0, x 0, x 1, x 2],
    ![x 0, x 1 + x 2 - (x 3 + x 4), x 3, x 4],
    ![x 1, x 3, x 0 + x 2 - (x 3 + x 5), x 5],
    ![x 2, x 4, x 5, x 0 + x 1 - (x 4 + x 5)]]
  let S (n : ℕ) := {x : Fin 6 → ℕ | (x 3+x 4 ≤ x 1+x 2 ∧ x 3+x 5 ≤ x 0+x 2 ∧ x 4+x 5 ≤ x 0+x 1 ∧ ∀ s t : Equiv.Perm (Fin 4), ¬flat (fun i j => M x (s i) (t j)) < flat (M x)) ∧ x 0+x 1+x 2=n ∧ 0 < x 0 ∧ x 0 < x 1 ∧ x 1 < x 2 ∧ ¬(0 < x 3 ∧ 0 < x 4 ∧ 0 < x 5 ∧ x 3+x 4 < x 1+x 2 ∧ x 3+x 5 < x 0+x 2 ∧ x 4+x 5 < x 0+x 1)}
  let X := (PowerSeries.X : PowerSeries ℤ)
  (PowerSeries.mk fun n : ℕ => ((S n).ncard : ℤ)) * ((1-X)^5*(1+X)^3*(1+X+X^2)^2) =
    X^6 * (15 + 19*X + 6*X^2 - 4*X^3 - 2*X^4)

/-- Boundary stratum with `0 < x 0 = x 1 < x 2`. -/
def H3 : Prop :=
  let M (x : Fin 6 → ℕ) : Fin 4 → Fin 4 → ℕ :=
    ![![0, x 0, x 1, x 2],
    ![x 0, x 1 + x 2 - (x 3 + x 4), x 3, x 4],
    ![x 1, x 3, x 0 + x 2 - (x 3 + x 5), x 5],
    ![x 2, x 4, x 5, x 0 + x 1 - (x 4 + x 5)]]
  let C (n : ℕ) := {x : Fin 6 → ℕ | (x 3+x 4 ≤ x 1+x 2 ∧ x 3+x 5 ≤ x 0+x 2 ∧ x 4+x 5 ≤ x 0+x 1 ∧ ∀ s t : Equiv.Perm (Fin 4), ¬flat (fun i j => M x (s i) (t j)) < flat (M x)) ∧ x 0+x 1+x 2=n ∧ 0 < x 0 ∧ x 0 = x 1 ∧ x 1 < x 2}
  let X := (PowerSeries.X : PowerSeries ℤ)
  (PowerSeries.mk fun n : ℕ => ((C n).ncard : ℤ)) * ((1-X)^5*(1+X)^2*(1+X^2)*(1-X+X^2)*(1+X+X^2)^4) =
    X^4 * (4 + 4*X + 5*X^2 + X^3 + X^4 - X^5 + 5*X^6 + 2*X^7 + 5*X^8 + 6*X^9 + 8*X^10 + 6*X^11 + 5*X^12 - X^13 - X^14 - X^15)

/-- Boundary stratum with `0 < x 0 < x 1 = x 2`. -/
def H4 : Prop :=
  let M (x : Fin 6 → ℕ) : Fin 4 → Fin 4 → ℕ :=
    ![![0, x 0, x 1, x 2],
    ![x 0, x 1 + x 2 - (x 3 + x 4), x 3, x 4],
    ![x 1, x 3, x 0 + x 2 - (x 3 + x 5), x 5],
    ![x 2, x 4, x 5, x 0 + x 1 - (x 4 + x 5)]]
  let D (n : ℕ) := {x : Fin 6 → ℕ | (x 3+x 4 ≤ x 1+x 2 ∧ x 3+x 5 ≤ x 0+x 2 ∧ x 4+x 5 ≤ x 0+x 1 ∧ ∀ s t : Equiv.Perm (Fin 4), ¬flat (fun i j => M x (s i) (t j)) < flat (M x)) ∧ x 0+x 1+x 2=n ∧ 0 < x 0 ∧ x 0 < x 1 ∧ x 1 = x 2}
  let X := (PowerSeries.X : PowerSeries ℤ)
  (PowerSeries.mk fun n : ℕ => ((D n).ncard : ℤ)) * ((1-X)^5*(1+X)^4*(1+X^2)*(1-X+X^2)*(1+X+X^2)^4) =
    X^5 * (6 + 12*X + 19*X^2 + 23*X^3 + 26*X^4 + 25*X^5 + 30*X^6 + 30*X^7 + 27*X^8 + 30*X^9 + 31*X^10 + 25*X^11 + 21*X^12 + 11*X^13 + 2*X^14)

end
end OMA.R_oeis_a052281_R1_H2_R1

namespace OMA.R_oeis_a052281_R1_H2_R1

open Finset PowerSeries OMA.S_oeis_a052281

private def M_of (x : Fin 6 → ℕ) : Fin 4 → Fin 4 → ℕ :=
  ![![0, x 0, x 1, x 2],
    ![x 0, x 1 + x 2 - (x 3 + x 4), x 3, x 4],
    ![x 1, x 3, x 0 + x 2 - (x 3 + x 5), x 5],
    ![x 2, x 4, x 5, x 0 + x 1 - (x 4 + x 5)]]

private def M_eval (x0 x1 x2 x3 x4 x5 : ℕ) : Fin 4 → Fin 4 → ℕ
  | 0, 0 => 0
  | 0, 1 => x0
  | 0, 2 => x1
  | 0, 3 => x2
  | 1, 0 => x0
  | 1, 1 => x1 + x2 - (x3 + x4)
  | 1, 2 => x3
  | 1, 3 => x4
  | 2, 0 => x1
  | 2, 1 => x3
  | 2, 2 => x0 + x2 - (x3 + x5)
  | 2, 3 => x5
  | 3, 0 => x2
  | 3, 1 => x4
  | 3, 2 => x5
  | 3, 3 => x0 + x1 - (x4 + x5)

private lemma M_of_eq_eval (x0 x1 x2 x3 x4 x5 : ℕ) :
    M_of ![x0, x1, x2, x3, x4, x5] = M_eval x0 x1 x2 x3 x4 x5 := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

private def lexMin (x : Fin 6 → ℕ) : Prop :=
  x 3 + x 4 ≤ x 1 + x 2 ∧ x 3 + x 5 ≤ x 0 + x 2 ∧ x 4 + x 5 ≤ x 0 + x 1 ∧
  ∀ s t : Equiv.Perm (Fin 4), ¬flat (fun i j => M_of x (s i) (t j)) < flat (M_of x)

private lemma flat_eq (M : Fin 4 → Fin 4 → ℕ) :
    flat M = [M 0 0, M 0 1, M 0 2, M 0 3, M 1 0, M 1 1, M 1 2, M 1 3,
              M 2 0, M 2 1, M 2 2, M 2 3, M 3 0, M 3 1, M 3 2, M 3 3] := rfl

private lemma not_cons_lt_of_ge {a b : ℕ} {l r : List ℕ}
    (hle : b ≤ a) (htail : a = b → ¬ l < r) : ¬ (a :: l) < (b :: r) := by
  rw [List.cons_lt_cons_iff]
  rintro (h | ⟨heq, hlt⟩)
  · omega
  · exact htail heq hlt

private lemma not_lex_of_lt_00 {M : Fin 4 → Fin 4 → ℕ} {s t : Equiv.Perm (Fin 4)}
    (h00 : M 0 0 = 0) (h : 0 < M (s 0) (t 0)) :
    ¬flat (fun i j => M (s i) (t j)) < flat M := by
  rw [flat_eq, flat_eq, h00, List.cons_lt_cons_iff]
  omega

private lemma perm_at0_0 (p : Equiv.Perm (Fin 4)) (h0 : p 0 = 0) :
    (p 1 = 1 ∧ p 2 = 2 ∧ p 3 = 3) ∨ (p 1 = 1 ∧ p 2 = 3 ∧ p 3 = 2) ∨
    (p 1 = 2 ∧ p 2 = 1 ∧ p 3 = 3) ∨ (p 1 = 2 ∧ p 2 = 3 ∧ p 3 = 1) ∨
    (p 1 = 3 ∧ p 2 = 1 ∧ p 3 = 2) ∨ (p 1 = 3 ∧ p 2 = 2 ∧ p 3 = 1) := by
  have h1 : (p 1 : ℕ) ≠ 0 := fun h => p.injective.ne (show (1 : Fin 4) ≠ 0 by decide) ((Fin.ext h).trans h0.symm)
  have h2 : (p 2 : ℕ) ≠ 0 := fun h => p.injective.ne (show (2 : Fin 4) ≠ 0 by decide) ((Fin.ext h).trans h0.symm)
  have h3 : (p 3 : ℕ) ≠ 0 := fun h => p.injective.ne (show (3 : Fin 4) ≠ 0 by decide) ((Fin.ext h).trans h0.symm)
  have h12 : (p 1 : ℕ) ≠ p 2 := fun h => p.injective.ne (show (1 : Fin 4) ≠ 2 by decide) (Fin.ext h)
  have h13 : (p 1 : ℕ) ≠ p 3 := fun h => p.injective.ne (show (1 : Fin 4) ≠ 3 by decide) (Fin.ext h)
  have h23 : (p 2 : ℕ) ≠ p 3 := fun h => p.injective.ne (show (2 : Fin 4) ≠ 3 by decide) (Fin.ext h)
  have ha := (p 1).isLt; have hb := (p 2).isLt; have hc := (p 3).isLt
  by_cases a1 : (p 1 : ℕ) = 1
  · by_cases b2 : (p 2 : ℕ) = 2
    · left; exact ⟨Fin.ext a1, Fin.ext b2, Fin.ext (by omega)⟩
    · right; left; exact ⟨Fin.ext a1, Fin.ext (by omega), Fin.ext (by omega)⟩
  · by_cases a2 : (p 1 : ℕ) = 2
    · by_cases b1 : (p 2 : ℕ) = 1
      · right; right; left; exact ⟨Fin.ext a2, Fin.ext b1, Fin.ext (by omega)⟩
      · right; right; right; left; exact ⟨Fin.ext a2, Fin.ext (by omega), Fin.ext (by omega)⟩
    · by_cases b1 : (p 2 : ℕ) = 1
      · right; right; right; right; left; exact ⟨Fin.ext (by omega), Fin.ext b1, Fin.ext (by omega)⟩
      · right; right; right; right; right; exact ⟨Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega)⟩

private lemma lexMin_row0_sorted {x : Fin 6 → ℕ} (hx : lexMin x) :
    x 0 ≤ x 1 ∧ x 1 ≤ x 2 := by
  rcases hx with ⟨_, _, _, hlex⟩
  constructor
  · have h := hlex (Equiv.refl _) (Equiv.swap 1 2)
    rw [flat_eq, flat_eq] at h
    simp [Equiv.swap_apply_def, M_of, List.cons_lt_cons_self] at h
    by_contra hlt
    exact not_le_of_gt (List.cons_lt_cons_iff.mpr (Or.inl (by omega))) h
  · have h := hlex (Equiv.refl _) (Equiv.swap 2 3)
    rw [flat_eq, flat_eq] at h
    simp [Equiv.swap_apply_def, M_of, List.cons_lt_cons_self] at h
    by_contra hlt
    exact not_le_of_gt (List.cons_lt_cons_iff.mpr (Or.inl (by omega))) h

private noncomputable def B (d i : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => if d ∣ n then ((n / d).choose i : ℤ) else 0

private lemma coeff_B (d i n : ℕ) :
    PowerSeries.coeff n (B d i) = if d ∣ n then ((n / d).choose i : ℤ) else 0 := by
  simp [B]

private lemma B_zero_mul (d : ℕ) (hd : 0 < d) :
    B d 0 * (1 - (PowerSeries.X : PowerSeries ℤ) ^ d) = 1 := by
  ext n
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_one, mul_comm (B d 0),
    PowerSeries.coeff_X_pow_mul']
  by_cases hn0 : n = 0
  · subst hn0
    have hnd : ¬ d ≤ 0 := by omega
    simp [coeff_B, hnd]
  · simp only [hn0, ↓reduceIte]
    by_cases hdn : d ≤ n
    · simp only [hdn, ↓reduceIte, coeff_B]
      have hdvd : d ∣ n ↔ d ∣ n - d := by
        constructor
        · intro h; exact Nat.dvd_sub h (dvd_refl d)
        · intro h
          have : n = (n - d) + d := by omega
          rw [this]
          exact dvd_add h (dvd_refl d)
      by_cases h : d ∣ n
      · simp [h, hdvd.mp h]
      · have h' : ¬ d ∣ n - d := fun hh => h (hdvd.mpr hh)
        simp [h, h']
    · have hnd : ¬ d ∣ n := fun h => hdn (Nat.le_of_dvd (by omega) h)
      simp [hdn, coeff_B, hnd]

private lemma B_succ_mul (d i : ℕ) (hd : 0 < d) :
    B d (i + 1) * (1 - (PowerSeries.X : PowerSeries ℤ) ^ d) =
      (PowerSeries.X : PowerSeries ℤ) ^ d * B d i := by
  ext n
  rw [mul_sub, mul_one, map_sub, mul_comm (B d (i + 1)),
    PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
  by_cases hdn : d ≤ n
  · simp only [hdn, ↓reduceIte, coeff_B]
    have hdvd : d ∣ n ↔ d ∣ n - d := by
      constructor
      · intro h; exact Nat.dvd_sub h (dvd_refl d)
      · intro h
        have : n = (n - d) + d := by omega
        rw [this]
        exact dvd_add h (dvd_refl d)
    by_cases h : d ∣ n
    · simp only [h, hdvd.mp h, ↓reduceIte]
      have hdiv : n / d = (n - d) / d + 1 := by
        have h1 : n = (n - d) + d := by omega
        conv_lhs => rw [h1]
        rw [Nat.add_div_right _ hd]
      rw [hdiv, Nat.choose_succ_succ]
      push_cast
      ring
    · have h' : ¬ d ∣ n - d := fun hh => h (hdvd.mpr hh)
      simp [h, h']
  · simp only [hdn, ↓reduceIte, sub_zero, coeff_B]
    by_cases hn0 : n = 0
    · subst hn0; simp
    · have hnd : ¬ d ∣ n := fun h => hdn (Nat.le_of_dvd (by omega) h)
      simp [hnd]

private lemma B_mul_pow (d i : ℕ) (hd : 0 < d) :
    B d i * (1 - (PowerSeries.X : PowerSeries ℤ) ^ d) ^ (i + 1) =
      (PowerSeries.X : PowerSeries ℤ) ^ (d * i) := by
  induction i with
  | zero => simpa using B_zero_mul d hd
  | succ i ih =>
    calc
      B d (i + 1) * (1 - (PowerSeries.X : PowerSeries ℤ) ^ d) ^ (i + 2)
          = (B d (i + 1) * (1 - (PowerSeries.X : PowerSeries ℤ) ^ d)) *
              (1 - (PowerSeries.X : PowerSeries ℤ) ^ d) ^ (i + 1) := by ring
      _ = (PowerSeries.X : PowerSeries ℤ) ^ d *
            (B d i * (1 - (PowerSeries.X : PowerSeries ℤ) ^ d) ^ (i + 1)) := by
            rw [B_succ_mul d i hd]; ring
      _ = (PowerSeries.X : PowerSeries ℤ) ^ d * (PowerSeries.X : PowerSeries ℤ) ^ (d * i) := by
            rw [ih]
      _ = (PowerSeries.X : PowerSeries ℤ) ^ (d * (i + 1)) := by
            rw [← pow_add]; congr 1; ring

private def E_set (n : ℕ) : Set (Fin 6 → ℕ) :=
  {x | lexMin x ∧ x 0 + x 1 + x 2 = n ∧ 0 < x 0 ∧ x 0 = x 1 ∧ x 1 = x 2}

private def E_pred (a x3 x4 x5 : ℕ) : Prop :=
  x3 + x4 ≤ 2 * a ∧ x3 + x5 ≤ 2 * a ∧ x4 + x5 ≤ 2 * a ∧
  ((x3 + x4 = 2 * a ∧ x3 = a ∧ x4 = a ∧ a ≤ 2 * x5 ∧ x5 ≤ a) ∨
   (x3 + x4 < 2 * a ∧ 2 * a - x3 - x4 ≤ x5 ∧ x5 ≤ x3 ∧ x3 ≤ x4 ∧
    (x3 = x4 → 2 * a ≤ x3 + 2 * x5)))

set_option maxHeartbeats 800000 in
private lemma E_d1_zero_lexMin (a x5 : ℕ) (ha : 0 < a) (h5lo : a ≤ 2 * x5) (h5hi : x5 ≤ a)
    (s t : Equiv.Perm (Fin 4)) :
    ¬flat (fun i j => M_eval a a a a a x5 (s i) (t j)) < flat (M_eval a a a a a x5) := by
  by_cases h00 : 0 < M_eval a a a a a x5 (s 0) (t 0)
  · exact not_lex_of_lt_00 rfl h00
  · have h00z : M_eval a a a a a x5 (s 0) (t 0) = 0 := by omega
    have hdiag : ∀ i j : Fin 4, M_eval a a a a a x5 i j = 0 → i = j := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp only [M_eval] at hij <;> omega
    have hst0 : s 0 = t 0 := hdiag _ _ h00z
    have hrow0 : ∀ j : Fin 4, j ≠ s 0 → M_eval a a a a a x5 (s 0) j = a := by
      intro j hj
      have h0 : M_eval a a a a a x5 (s 0) (s 0) = 0 := hst0 ▸ h00z
      generalize hi : s 0 = i at h0 hj ⊢
      fin_cases i <;> fin_cases j <;> simp only [M_eval] at h0 ⊢ <;>
        (try exact absurd rfl hj) <;> omega
    have hcol0 : ∀ i : Fin 4, i ≠ s 0 → M_eval a a a a a x5 i (t 0) = a := by
      intro i hi
      rw [← hst0]
      have h0 : M_eval a a a a a x5 (s 0) (s 0) = 0 := hst0 ▸ h00z
      generalize hj : s 0 = j at h0 hi ⊢
      fin_cases i <;> fin_cases j <;> simp only [M_eval] at h0 ⊢ <;>
        (try exact absurd rfl hi) <;> omega
    have hr01 : M_eval a a a a a x5 (s 0) (t 1) = a := hrow0 (t 1) (by rw [hst0]; exact t.injective.ne (by decide))
    have hr02 : M_eval a a a a a x5 (s 0) (t 2) = a := hrow0 (t 2) (by rw [hst0]; exact t.injective.ne (by decide))
    have hr03 : M_eval a a a a a x5 (s 0) (t 3) = a := hrow0 (t 3) (by rw [hst0]; exact t.injective.ne (by decide))
    have hc10 : M_eval a a a a a x5 (s 1) (t 0) = a := hcol0 (s 1) (s.injective.ne (by decide))
    have hc20 : M_eval a a a a a x5 (s 2) (t 0) = a := hcol0 (s 2) (s.injective.ne (by decide))
    have hc30 : M_eval a a a a a x5 (s 3) (t 0) = a := hcol0 (s 3) (s.injective.ne (by decide))
    have hflat_rhs : flat (M_eval a a a a a x5) =
        [0, a, a, a, a, 0, a, a, a, a, a - x5, x5, a, a, x5, a - x5] := by
      rw [flat_eq]; dsimp only [M_eval]
      have h1 : a + a - (a + a) = 0 := by omega
      have h2 : a + a - (a + x5) = a - x5 := by omega
      rw [h1, h2]
    rw [hflat_rhs, flat_eq, h00z, hr01, hr02, hr03, hc10, hc20, hc30]
    simp only [List.cons_lt_cons_self]
    refine not_cons_lt_of_ge (by omega) (fun h11z => ?_)
    have h11z' : M_eval a a a a a x5 (s 1) (t 1) = 0 := h11z
    have hst1 : s 1 = t 1 := hdiag _ _ h11z'
    have hrow1 : ∀ j : Fin 4, j ≠ s 1 → M_eval a a a a a x5 (s 1) j = a := by
      intro j hj
      have h1 : M_eval a a a a a x5 (s 1) (s 1) = 0 := hst1 ▸ h11z'
      generalize hi : s 1 = i at h1 hj ⊢
      fin_cases i <;> fin_cases j <;> simp only [M_eval] at h1 ⊢ <;>
        (try exact absurd rfl hj) <;> omega
    have hcol1 : ∀ i : Fin 4, i ≠ s 1 → M_eval a a a a a x5 i (t 1) = a := by
      intro i hi
      rw [← hst1]
      have h1 : M_eval a a a a a x5 (s 1) (s 1) = 0 := hst1 ▸ h11z'
      generalize hj : s 1 = j at h1 hi ⊢
      fin_cases i <;> fin_cases j <;> simp only [M_eval] at h1 ⊢ <;>
        (try exact absurd rfl hi) <;> omega
    have hr12 : M_eval a a a a a x5 (s 1) (t 2) = a := hrow1 (t 2) (by rw [hst1]; exact t.injective.ne (by decide))
    have hr13 : M_eval a a a a a x5 (s 1) (t 3) = a := hrow1 (t 3) (by rw [hst1]; exact t.injective.ne (by decide))
    have hc21 : M_eval a a a a a x5 (s 2) (t 1) = a := hcol1 (s 2) (s.injective.ne (by decide))
    have hc31 : M_eval a a a a a x5 (s 3) (t 1) = a := hcol1 (s 3) (s.injective.ne (by decide))
    rw [hr12, hr13, hc21, hc31]
    simp only [List.cons_lt_cons_self]
    have hpair : ∀ i j : Fin 4, i ≠ s 0 → i ≠ s 1 → j ≠ s 0 → j ≠ s 1 →
        (i = j ∧ M_eval a a a a a x5 i j = a - x5) ∨
        (i ≠ j ∧ M_eval a a a a a x5 i j = x5) := by
      intro i j hi0 hi1 hj0 hj1
      have h0 : M_eval a a a a a x5 (s 0) (s 0) = 0 := hst0 ▸ h00z
      have h1 : M_eval a a a a a x5 (s 1) (s 1) = 0 := hst1 ▸ h11z'
      have hne01 : s 0 ≠ s 1 := s.injective.ne (by decide)
      -- If x5 < a, then s 0, s 1 ∈ {0, 1}, so i, j ∈ {2, 3}. If x5 = a, all off-diag are a and all diag are 0!
      by_cases hx5a : x5 = a
      · subst hx5a
        by_cases hij : i = j
        · left; subst hij; refine ⟨rfl, ?_⟩; fin_cases i <;> simp [M_eval]
        · right; refine ⟨hij, ?_⟩
          fin_cases i <;> fin_cases j <;> simp only [M_eval] <;>
            (try exact absurd rfl hij) <;> omega
      · have hs0_01 : s 0 = 0 ∨ s 0 = 1 := by
          generalize hu : s 0 = u at h0 ⊢
          fin_cases u <;> simp only [M_eval] at h0 <;>
            first | exact Or.inl rfl | exact Or.inr rfl | omega
        have hs1_01 : s 1 = 0 ∨ s 1 = 1 := by
          generalize hu : s 1 = u at h1 ⊢
          fin_cases u <;> simp only [M_eval] at h1 <;>
            first | exact Or.inl rfl | exact Or.inr rfl | omega
        have hi_23 : i = 2 ∨ i = 3 := by
          rcases hs0_01 with h0' | h0' <;> rcases hs1_01 with h1' | h1'
          · exact absurd (h0'.trans h1'.symm) hne01
          · rw [h0'] at hi0; rw [h1'] at hi1
            fin_cases i <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd rfl hi0 | exact absurd rfl hi1
          · rw [h0'] at hi0; rw [h1'] at hi1
            fin_cases i <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd rfl hi0 | exact absurd rfl hi1
          · exact absurd (h0'.trans h1'.symm) hne01
        have hj_23 : j = 2 ∨ j = 3 := by
          rcases hs0_01 with h0' | h0' <;> rcases hs1_01 with h1' | h1'
          · exact absurd (h0'.trans h1'.symm) hne01
          · rw [h0'] at hj0; rw [h1'] at hj1
            fin_cases j <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd rfl hj0 | exact absurd rfl hj1
          · rw [h0'] at hj0; rw [h1'] at hj1
            fin_cases j <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd rfl hj0 | exact absurd rfl hj1
          · exact absurd (h0'.trans h1'.symm) hne01
        rcases hi_23 with rfl | rfl <;> rcases hj_23 with rfl | rfl
        · left; exact ⟨rfl, by simp only [M_eval]; omega⟩
        · right; exact ⟨by decide, rfl⟩
        · right; exact ⟨by decide, rfl⟩
        · left; exact ⟨rfl, by simp only [M_eval]; omega⟩
    have hp22 := hpair (s 2) (t 2) (s.injective.ne (by decide)) (s.injective.ne (by decide))
      (hst0 ▸ t.injective.ne (by decide)) (hst1 ▸ t.injective.ne (by decide))
    have hp23 := hpair (s 2) (t 3) (s.injective.ne (by decide)) (s.injective.ne (by decide))
      (hst0 ▸ t.injective.ne (by decide)) (hst1 ▸ t.injective.ne (by decide))
    have hp32 := hpair (s 3) (t 2) (s.injective.ne (by decide)) (s.injective.ne (by decide))
      (hst0 ▸ t.injective.ne (by decide)) (hst1 ▸ t.injective.ne (by decide))
    have hp33 := hpair (s 3) (t 3) (s.injective.ne (by decide)) (s.injective.ne (by decide))
      (hst0 ▸ t.injective.ne (by decide)) (hst1 ▸ t.injective.ne (by decide))
    rcases hp22 with ⟨heq22, hm22⟩ | ⟨hne22, hm22⟩ <;>
    rcases hp23 with ⟨heq23, hm23⟩ | ⟨hne23, hm23⟩ <;>
    rcases hp32 with ⟨heq32, hm32⟩ | ⟨hne32, hm32⟩ <;>
    rcases hp33 with ⟨heq33, hm33⟩ | ⟨hne33, hm33⟩
    · exact absurd (heq22.symm.trans heq23) (t.injective.ne (by decide))
    · exact absurd (heq22.symm.trans heq23) (t.injective.ne (by decide))
    · exact absurd (heq22.symm.trans heq23) (t.injective.ne (by decide))
    · exact absurd (heq22.symm.trans heq23) (t.injective.ne (by decide))
    · exact absurd (heq22.trans heq32.symm) (s.injective.ne (by decide))
    · exact absurd (heq22.trans heq32.symm) (s.injective.ne (by decide))
    · rw [hm22, hm23, hm32, hm33]; repeat (first | exact List.not_lt_nil _ | (rw [List.cons_lt_cons_self]) | (refine not_cons_lt_of_ge (by omega) (fun _ => ?_); try (exfalso; omega)))
    · rw [hm22, hm23, hm32, hm33]; repeat (first | exact List.not_lt_nil _ | (rw [List.cons_lt_cons_self]) | (refine not_cons_lt_of_ge (by omega) (fun _ => ?_); try (exfalso; omega)))
    · exact absurd (heq23.trans heq33.symm) (s.injective.ne (by decide))
    · rw [hm22, hm23, hm32, hm33]; repeat (first | exact List.not_lt_nil _ | (rw [List.cons_lt_cons_self]) | (refine not_cons_lt_of_ge (by omega) (fun _ => ?_); try (exfalso; omega)))
    · exact absurd (heq23.trans heq33.symm) (s.injective.ne (by decide))
    · rw [hm22, hm23, hm32, hm33]; repeat (first | exact List.not_lt_nil _ | (rw [List.cons_lt_cons_self]) | (refine not_cons_lt_of_ge (by omega) (fun _ => ?_); try (exfalso; omega)))
    · exact absurd (heq32.symm.trans heq33) (t.injective.ne (by decide))
    · rw [hm22, hm23, hm32, hm33]; repeat (first | exact List.not_lt_nil _ | (rw [List.cons_lt_cons_self]) | (refine not_cons_lt_of_ge (by omega) (fun _ => ?_); try (exfalso; omega)))
    · rw [hm22, hm23, hm32, hm33]; repeat (first | exact List.not_lt_nil _ | (rw [List.cons_lt_cons_self]) | (refine not_cons_lt_of_ge (by omega) (fun _ => ?_); try (exfalso; omega)))
    · rw [hm22, hm23, hm32, hm33]; repeat (first | exact List.not_lt_nil _ | (rw [List.cons_lt_cons_self]) | (refine not_cons_lt_of_ge (by omega) (fun _ => ?_); try (exfalso; omega)))

private lemma E_lexMin_iff (a x3 x4 x5 : ℕ) (ha : 0 < a) :
    lexMin ![a, a, a, x3, x4, x5] ↔ E_pred a x3 x4 x5 := by
  unfold lexMin
  rw [M_of_eq_eval]
  constructor
  · rintro ⟨h1, h2, h3, hlex⟩
    have h1' : x3 + x4 ≤ 2 * a := by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1; omega
    have h2' : x3 + x5 ≤ 2 * a := by
      simp only [Matrix.cons_val_zero, Matrix.cons_val] at h2; omega
    have h3' : x4 + x5 ≤ 2 * a := by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h3; omega
    refine ⟨h1', h2', h3', ?_⟩
    have h_c23 : x3 ≤ x4 ∧ (x3 = x4 → 2 * a - x3 - x5 ≤ x5) := by
      have h := hlex (Equiv.refl _) (Equiv.swap 2 3)
      rw [flat_eq, flat_eq] at h
      simp only [Equiv.refl_apply, Equiv.swap_apply_def, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        M_eval, List.cons_lt_cons_self] at h
      constructor
      · by_contra hlt; apply h; rw [List.cons_lt_cons_iff]; left; omega
      · intro heq; by_contra hlt; apply h
        rw [List.cons_lt_cons_iff]; right; refine ⟨by omega, ?_⟩
        rw [List.cons_lt_cons_iff]; right; refine ⟨by omega, ?_⟩
        rw [List.cons_lt_cons_self, List.cons_lt_cons_iff]; right; refine ⟨by omega, ?_⟩
        rw [List.cons_lt_cons_iff]; left; omega
    have h_c12 : 2 * a - x3 - x4 ≤ x3 := by
      have h := hlex (Equiv.refl _) (Equiv.swap 1 2)
      rw [flat_eq, flat_eq] at h
      simp only [Equiv.refl_apply, Equiv.swap_apply_def, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        M_eval, List.cons_lt_cons_self] at h
      by_contra hlt; apply h; rw [List.cons_lt_cons_iff]; left; omega
    have h_b12 : 2 * a - x3 - x4 ≤ 2 * a - x3 - x5 := by
      have h := hlex (Equiv.swap 1 2) (Equiv.swap 1 2)
      rw [flat_eq, flat_eq] at h
      simp only [Equiv.swap_apply_def, Fin.isValue, Fin.reduceEq, ↓reduceIte, M_eval,
        List.cons_lt_cons_self] at h
      by_contra hlt; apply h; rw [List.cons_lt_cons_iff]; left; omega
    have h_b13 : 2 * a - x3 - x4 ≤ 2 * a - x4 - x5 := by
      have h := hlex (Equiv.swap 1 3) (Equiv.swap 1 3)
      rw [flat_eq, flat_eq] at h
      simp only [Equiv.swap_apply_def, Fin.isValue, Fin.reduceEq, ↓reduceIte, M_eval,
        List.cons_lt_cons_self] at h
      by_contra hlt; apply h; rw [List.cons_lt_cons_iff]; left; omega
    have h_r12_c13 : 2 * a - x3 - x4 ≤ x5 := by
      have h := hlex (Equiv.swap 1 2) (Equiv.swap 1 3)
      rw [flat_eq, flat_eq] at h
      simp only [Equiv.swap_apply_def, Fin.isValue, Fin.reduceEq, ↓reduceIte, M_eval,
        List.cons_lt_cons_self] at h
      by_contra hlt; apply h; rw [List.cons_lt_cons_iff]; left; omega
    by_cases hd1 : x3 + x4 = 2 * a
    · left
      have h_b01 : a ≤ x3 := by
        have h := hlex (Equiv.swap 0 1) (Equiv.swap 0 1)
        rw [flat_eq, flat_eq] at h
        simp only [Equiv.swap_apply_def, Fin.isValue, Fin.reduceEq, ↓reduceIte, M_eval] at h
        by_contra hlt; apply h
        rw [List.cons_lt_cons_iff]; right; refine ⟨by omega, ?_⟩
        rw [List.cons_lt_cons_self, List.cons_lt_cons_iff]; left; omega
      have hx3a : x3 = a := by omega
      have hx4a : x4 = a := by omega
      have h5 : 2 * a - x3 - x5 ≤ x5 := h_c23.2 (hx3a.trans hx4a.symm)
      refine ⟨hd1, hx3a, hx4a, by omega, by omega⟩
    · right
      refine ⟨by omega, by omega, by omega, by omega, ?_⟩
      intro heq
      have := h_c23.2 heq
      omega
  · rintro ⟨h1, h2, h3, hcases⟩
    refine ⟨by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega,
            by simp only [Matrix.cons_val_zero, Matrix.cons_val]; omega,
            by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega, ?_⟩
    intro s t
    rcases hcases with ⟨hd1, hx3a, hx4a, h5lo, h5hi⟩ | ⟨hd1, hd1_le_x5, hx5_le_x3, hx3_le_x4, heq_cond⟩
    · rw [hx3a, hx4a]
      exact E_d1_zero_lexMin a x5 ha h5lo h5hi s t
    · by_cases h00 : 0 < M_eval a a a x3 x4 x5 (s 0) (t 0)
      · exact not_lex_of_lt_00 rfl h00
      · have h00z : M_eval a a a x3 x4 x5 (s 0) (t 0) = 0 := by omega
        have hst0 : s 0 = 0 ∧ t 0 = 0 := by
          generalize hs : s 0 = i at h00z ⊢
          generalize ht : t 0 = j at h00z ⊢
          fin_cases i <;> fin_cases j <;> simp only [M_eval] at h00z <;>
            first | exact ⟨rfl, rfl⟩ | omega
        rcases hst0 with ⟨hs0, ht0⟩
        have heq' : x3 < x4 ∨ (x3 = x4 ∧ 2 * a ≤ x3 + 2 * x5) := by
          by_cases h : x3 = x4
          · exact Or.inr ⟨h, heq_cond h⟩
          · exact Or.inl (by omega)
        rcases heq' with hlt | ⟨rfl, h2a⟩
        · rcases perm_at0_0 s hs0 with ⟨hs1, hs2, hs3⟩ | ⟨hs1, hs2, hs3⟩ | ⟨hs1, hs2, hs3⟩ | ⟨hs1, hs2, hs3⟩ | ⟨hs1, hs2, hs3⟩ | ⟨hs1, hs2, hs3⟩ <;>
          rcases perm_at0_0 t ht0 with ⟨ht1, ht2, ht3⟩ | ⟨ht1, ht2, ht3⟩ | ⟨ht1, ht2, ht3⟩ | ⟨ht1, ht2, ht3⟩ | ⟨ht1, ht2, ht3⟩ | ⟨ht1, ht2, ht3⟩ <;>
          (rw [flat_eq, flat_eq, hs0, hs1, hs2, hs3, ht0, ht1, ht2, ht3]; dsimp only [M_eval];
            repeat (first | exact List.not_lt_nil _ | (rw [List.cons_lt_cons_self]) | (refine not_cons_lt_of_ge (by omega) (fun _ => ?_))))
        · rcases perm_at0_0 s hs0 with ⟨hs1, hs2, hs3⟩ | ⟨hs1, hs2, hs3⟩ | ⟨hs1, hs2, hs3⟩ | ⟨hs1, hs2, hs3⟩ | ⟨hs1, hs2, hs3⟩ | ⟨hs1, hs2, hs3⟩ <;>
          rcases perm_at0_0 t ht0 with ⟨ht1, ht2, ht3⟩ | ⟨ht1, ht2, ht3⟩ | ⟨ht1, ht2, ht3⟩ | ⟨ht1, ht2, ht3⟩ | ⟨ht1, ht2, ht3⟩ | ⟨ht1, ht2, ht3⟩ <;>
          (rw [flat_eq, flat_eq, hs0, hs1, hs2, hs3, ht0, ht1, ht2, ht3]; dsimp only [M_eval];
            repeat (first | exact List.not_lt_nil _ | (rw [List.cons_lt_cons_self]) | (refine not_cons_lt_of_ge (by omega) (fun _ => ?_))))

private def c0 (a : ℕ) : ℕ := a / 2 + 1

private def c1_eq (a : ℕ) : ℕ :=
  ∑ x3 ∈ Icc 1 (a - 1), (x3 + 1 - (2 * a - x3 + 1) / 2)

private def c1_lt (a : ℕ) : ℕ :=
  ∑ x3 ∈ Icc 1 (a - 1),
    ∑ x4 ∈ Icc (max (x3 + 1) (2 * a - 2 * x3)) (2 * a - 1 - x3),
      (2 * x3 + x4 + 1 - 2 * a)

private def countE (a : ℕ) : ℕ := c0 a + c1_eq a + c1_lt a

private lemma c0_shift (a : ℕ) : c0 (a + 6) = c0 a + 3 := by
  unfold c0; omega

private lemma c1_eq_shift (a : ℕ) (ha : 1 ≤ a) :
    c1_eq (a + 6) = c1_eq a + a + 3 := by
  unfold c1_eq
  have hsplit : Icc 1 (a + 6 - 1) =
      Icc 1 4 ∪ (Icc 5 (a + 3) ∪ ({a + 4, a + 5} : Finset ℕ)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hsplit, Finset.sum_union, Finset.sum_union]
  · have hlow : ∑ x3 ∈ Icc 1 4, (x3 + 1 - (2 * (a + 6) - x3 + 1) / 2) = 0 := by
      apply Finset.sum_eq_zero
      intro x3 hx3; simp only [Finset.mem_Icc] at hx3; omega
    have hmid : ∑ x3 ∈ Icc 5 (a + 3), (x3 + 1 - (2 * (a + 6) - x3 + 1) / 2) =
        ∑ u ∈ Icc 1 (a - 1), (u + 1 - (2 * a - u + 1) / 2) := by
      refine Finset.sum_bij (fun x3 _ => x3 - 4) ?_ ?_ ?_ ?_
      · intro x3 hx3; simp only [Finset.mem_Icc] at hx3 ⊢; omega
      · intro x1 hx1 x2 hx2 h; simp only [Finset.mem_Icc] at hx1 hx2; omega
      · intro u hu; simp only [Finset.mem_Icc] at hu
        exact ⟨u + 4, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro x3 hx3; simp only [Finset.mem_Icc] at hx3; omega
    have htop : ∑ x3 ∈ ({a + 4, a + 5} : Finset ℕ), (x3 + 1 - (2 * (a + 6) - x3 + 1) / 2) = a + 3 := by
      rw [Finset.sum_pair (by omega)]
      omega
    rw [hlow, hmid, htop]
    omega
  · rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2; omega
  · rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2; omega

private lemma sum_Icc_linear (n : ℕ) :
    ∑ u ∈ Icc 1 n, (4 * u + 10) = 2 * n * (n + 1) + 10 * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih]
    ring

private lemma c1_lt_shift (a : ℕ) (ha : 1 ≤ a) :
    c1_lt (a + 6) = c1_lt a + 2 * a * a + 12 * a + 24 := by
  unfold c1_lt
  have hsplit : Icc 1 (a + 6 - 1) =
      Icc 1 4 ∪ (Icc 5 (a + 3) ∪ ({a + 4, a + 5} : Finset ℕ)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hsplit, Finset.sum_union, Finset.sum_union]
  · have hlow :
        ∑ x3 ∈ Icc 1 4,
          ∑ x4 ∈ Icc (max (x3 + 1) (2 * (a + 6) - 2 * x3)) (2 * (a + 6) - 1 - x3),
            (2 * x3 + x4 + 1 - 2 * (a + 6)) = 20 := by
      have h14 : Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) := by decide
      rw [h14, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      have s1 : ∑ x4 ∈ Icc (max (1 + 1) (2 * (a + 6) - 2 * 1)) (2 * (a + 6) - 1 - 1),
          (2 * 1 + x4 + 1 - 2 * (a + 6)) = 1 := by
        have hI : Icc (max (1 + 1) (2 * (a + 6) - 2 * 1)) (2 * (a + 6) - 1 - 1) = {2 * a + 10} := by
          ext y; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
        rw [hI, Finset.sum_singleton]; omega
      have s2 : ∑ x4 ∈ Icc (max (2 + 1) (2 * (a + 6) - 2 * 2)) (2 * (a + 6) - 1 - 2),
          (2 * 2 + x4 + 1 - 2 * (a + 6)) = 3 := by
        have hI : Icc (max (2 + 1) (2 * (a + 6) - 2 * 2)) (2 * (a + 6) - 1 - 2) = {2 * a + 8, 2 * a + 9} := by
          ext y; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
        rw [hI, Finset.sum_pair (by omega)]; omega
      have s3 : ∑ x4 ∈ Icc (max (3 + 1) (2 * (a + 6) - 2 * 3)) (2 * (a + 6) - 1 - 3),
          (2 * 3 + x4 + 1 - 2 * (a + 6)) = 6 := by
        have hI : Icc (max (3 + 1) (2 * (a + 6) - 2 * 3)) (2 * (a + 6) - 1 - 3) = {2 * a + 6, 2 * a + 7, 2 * a + 8} := by
          ext y; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
        rw [hI, Finset.sum_insert (by simp), Finset.sum_pair (by omega)]; omega
      have s4 : ∑ x4 ∈ Icc (max (4 + 1) (2 * (a + 6) - 2 * 4)) (2 * (a + 6) - 1 - 4),
          (2 * 4 + x4 + 1 - 2 * (a + 6)) = 10 := by
        have hI : Icc (max (4 + 1) (2 * (a + 6) - 2 * 4)) (2 * (a + 6) - 1 - 4) = {2 * a + 4, 2 * a + 5, 2 * a + 6, 2 * a + 7} := by
          ext y; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
        rw [hI, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
          Finset.sum_pair (by omega)]; omega
      rw [s1, s2, s3, s4]
      rfl
    have htop :
        ∑ x3 ∈ ({a + 4, a + 5} : Finset ℕ),
          ∑ x4 ∈ Icc (max (x3 + 1) (2 * (a + 6) - 2 * x3)) (2 * (a + 6) - 1 - x3),
            (2 * x3 + x4 + 1 - 2 * (a + 6)) = 4 * a + 14 := by
      rw [Finset.sum_pair (by omega)]
      have sa4 : ∑ x4 ∈ Icc (max (a + 4 + 1) (2 * (a + 6) - 2 * (a + 4))) (2 * (a + 6) - 1 - (a + 4)),
          (2 * (a + 4) + x4 + 1 - 2 * (a + 6)) = 3 * a + 9 := by
        have hI : Icc (max (a + 4 + 1) (2 * (a + 6) - 2 * (a + 4))) (2 * (a + 6) - 1 - (a + 4)) =
            {a + 5, a + 6, a + 7} := by
          ext y; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
        rw [hI, Finset.sum_insert (by simp), Finset.sum_pair (by omega)]; omega
      have sa5 : ∑ x4 ∈ Icc (max (a + 5 + 1) (2 * (a + 6) - 2 * (a + 5))) (2 * (a + 6) - 1 - (a + 5)),
          (2 * (a + 5) + x4 + 1 - 2 * (a + 6)) = a + 5 := by
        have hI : Icc (max (a + 5 + 1) (2 * (a + 6) - 2 * (a + 5))) (2 * (a + 6) - 1 - (a + 5)) = {a + 6} := by
          ext y; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
        rw [hI, Finset.sum_singleton]; omega
      rw [sa4, sa5]; omega
    have hmid :
        ∑ x3 ∈ Icc 5 (a + 3),
          ∑ x4 ∈ Icc (max (x3 + 1) (2 * (a + 6) - 2 * x3)) (2 * (a + 6) - 1 - x3),
            (2 * x3 + x4 + 1 - 2 * (a + 6)) =
        (∑ u ∈ Icc 1 (a - 1),
          ∑ v ∈ Icc (max (u + 1) (2 * a - 2 * u)) (2 * a - 1 - u), (2 * u + v + 1 - 2 * a)) +
        ∑ u ∈ Icc 1 (a - 1), (4 * u + 10) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_bij (fun x3 _ => x3 - 4) ?_ ?_ ?_ ?_
      · intro x3 hx3; simp only [Finset.mem_Icc] at hx3 ⊢; omega
      · intro x1 hx1 x2 hx2 h; simp only [Finset.mem_Icc] at hx1 hx2; omega
      · intro u hu; simp only [Finset.mem_Icc] at hu
        exact ⟨u + 4, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro x3 hx3
        simp only [Finset.mem_Icc] at hx3
        set u := x3 - 4
        have hu1 : 1 ≤ u := by omega
        have hua : u ≤ a - 1 := by omega
        have hx3u : x3 = u + 4 := by omega
        have hIsplit :
            Icc (max (x3 + 1) (2 * (a + 6) - 2 * x3)) (2 * (a + 6) - 1 - x3) =
            Icc (max (u + 1) (2 * a - 2 * u) + 4) (2 * a - 1 - u + 4) ∪
            {2 * a - u + 4, 2 * a - u + 5, 2 * a - u + 6, 2 * a - u + 7} := by
          ext y; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          omega
        rw [hIsplit, Finset.sum_union]
        · congr 1
          · refine Finset.sum_bij (fun x4 _ => x4 - 4) ?_ ?_ ?_ ?_
            · intro y hy; simp only [Finset.mem_Icc] at hy ⊢; omega
            · intro y1 hy1 y2 hy2 h; simp only [Finset.mem_Icc] at hy1 hy2; omega
            · intro v hv; simp only [Finset.mem_Icc] at hv
              exact ⟨v + 4, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro y hy; simp only [Finset.mem_Icc] at hy; omega
          · rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp),
              Finset.sum_pair (by omega)]
            omega
        · rw [Finset.disjoint_left]; intro y hy1 hy2
          simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hy1 hy2; omega
    rw [hlow, hmid, htop, sum_Icc_linear (a - 1)]
    zify [ha]
    ring
  · rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2; omega
  · rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2; omega

private lemma countE_shift (a : ℕ) (ha : 1 ≤ a) :
    countE (a + 6) = countE a + 2 * a * a + 13 * a + 30 := by
  unfold countE
  rw [c0_shift, c1_eq_shift a ha, c1_lt_shift a ha]
  omega

private lemma card_E_set (n : ℕ) :
    (E_set n).ncard = if 3 ∣ n ∧ 0 < n then countE (n / 3) else 0 := by
  by_cases h3 : 3 ∣ n ∧ 0 < n
  · simp only [h3]
    set a := n / 3
    have ha : 0 < a := by omega
    have hna : n = 3 * a := by omega
    let S0 : Finset (ℕ × ℕ × ℕ) := (Icc ((a + 1) / 2) a).image fun x5 => (a, a, x5)
    let S1 : Finset (ℕ × ℕ × ℕ) :=
      (Icc 1 (a - 1)).biUnion fun x3 =>
        (Icc ((2 * a - x3 + 1) / 2) x3).image fun x5 => (x3, x3, x5)
    let S2 : Finset (ℕ × ℕ × ℕ) :=
      (Icc 1 (a - 1)).biUnion fun x3 =>
        (Icc (max (x3 + 1) (2 * a - 2 * x3)) (2 * a - 1 - x3)).biUnion fun x4 =>
          (Icc (2 * a - x3 - x4) x3).image fun x5 => (x3, x4, x5)
    let enc : ℕ × ℕ × ℕ → (Fin 6 → ℕ) := fun p => ![a, a, a, p.1, p.2.1, p.2.2]
    have hdis01 : Disjoint S0 S1 := by
      rw [Finset.disjoint_left]
      intro p hp0 hp1
      simp only [S0, S1, Finset.mem_image, Finset.mem_biUnion, Finset.mem_Icc] at hp0 hp1
      rcases hp0 with ⟨x5, _, rfl⟩
      rcases hp1 with ⟨x3, hx3, y5, _, heq⟩
      have : x3 = a := congrArg Prod.fst heq
      omega
    have hdis02 : Disjoint S0 S2 := by
      rw [Finset.disjoint_left]
      intro p hp0 hp2
      simp only [S0, S2, Finset.mem_image, Finset.mem_biUnion, Finset.mem_Icc] at hp0 hp2
      rcases hp0 with ⟨x5, _, rfl⟩
      rcases hp2 with ⟨x3, hx3, x4, _, y5, _, heq⟩
      have : x3 = a := congrArg Prod.fst heq
      omega
    have hdis12 : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [S1, S2, Finset.mem_image, Finset.mem_biUnion, Finset.mem_Icc] at hp1 hp2
      rcases hp1 with ⟨x3, _, y5, _, rfl⟩
      rcases hp2 with ⟨u3, _, u4, hu4, z5, _, heq⟩
      have h1 : u3 = x3 := congrArg Prod.fst heq
      have h2 : u4 = x3 := congrArg (fun q => q.2.1) heq
      omega
    have hcard0 : S0.card = c0 a := by
      unfold S0 c0
      rw [Finset.card_image_of_injective]
      · simp [Nat.card_Icc]; omega
      · intro x y h; exact congrArg (fun q => q.2.2) h
    have hcard1 : S1.card = c1_eq a := by
      unfold S1 c1_eq
      rw [Finset.card_biUnion]
      · apply Finset.sum_congr rfl
        intro x3 hx3
        rw [Finset.card_image_of_injective]
        · simp only [Nat.card_Icc]
        · intro x y h; exact congrArg (fun q => q.2.2) h
      · intro u _ v _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Finset.mem_image] at hp1 hp2
        rcases hp1 with ⟨_, _, rfl⟩
        rcases hp2 with ⟨_, _, heq⟩
        exact hne (congrArg Prod.fst heq).symm
    have hcard2 : S2.card = c1_lt a := by
      unfold S2 c1_lt
      rw [Finset.card_biUnion]
      · apply Finset.sum_congr rfl
        intro x3 hx3
        rw [Finset.card_biUnion]
        · apply Finset.sum_congr rfl
          intro x4 hx4
          rw [Finset.card_image_of_injective]
          · simp only [Nat.card_Icc]; simp only [Finset.mem_Icc] at hx3 hx4; omega
          · intro x y h; exact congrArg (fun q => q.2.2) h
        · intro u _ v _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [Finset.mem_image] at hp1 hp2
          rcases hp1 with ⟨_, _, rfl⟩
          rcases hp2 with ⟨_, _, heq⟩
          exact hne (congrArg (fun q => q.2.1) heq).symm
      · intro u _ v _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Finset.mem_biUnion, Finset.mem_image] at hp1 hp2
        rcases hp1 with ⟨_, _, _, _, rfl⟩
        rcases hp2 with ⟨_, _, _, _, heq⟩
        exact hne (congrArg Prod.fst heq).symm
    have hinj : Function.Injective enc := by
      rintro ⟨u1, v1, w1⟩ ⟨u2, v2, w2⟩ h
      have h3 := congrFun h 3
      have h4 := congrFun h 4
      have h5 := congrFun h 5
      simp only [enc, Matrix.cons_val] at h3 h4 h5
      subst h3; subst h4; subst h5; rfl
    have himage : (((S0 ∪ S1 ∪ S2).image enc) : Set (Fin 6 → ℕ)) = E_set n := by
      ext x
      simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_union]
      change (∃ p, ((p ∈ S0 ∨ p ∈ S1) ∨ p ∈ S2) ∧ enc p = x) ↔
        lexMin x ∧ x 0 + x 1 + x 2 = n ∧ 0 < x 0 ∧ x 0 = x 1 ∧ x 1 = x 2
      constructor
      · rintro ⟨⟨x3, x4, x5⟩, hp, rfl⟩
        have hpred : E_pred a x3 x4 x5 := by
          rcases hp with (hp | hp) | hp
          · simp only [S0, Finset.mem_image, Finset.mem_Icc] at hp
            rcases hp with ⟨y5, hy5, heq⟩
            have : x3 = a := (congrArg Prod.fst heq).symm
            have : x4 = a := (congrArg (fun q => q.2.1) heq).symm
            have : x5 = y5 := (congrArg (fun q => q.2.2) heq).symm
            refine ⟨by omega, by omega, by omega, Or.inl ⟨by omega, by omega, by omega, by omega, by omega⟩⟩
          · simp only [S1, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc] at hp
            rcases hp with ⟨u3, hu3, y5, hy5, heq⟩
            have : x3 = u3 := (congrArg Prod.fst heq).symm
            have : x4 = u3 := (congrArg (fun q => q.2.1) heq).symm
            have : x5 = y5 := (congrArg (fun q => q.2.2) heq).symm
            refine ⟨by omega, by omega, by omega, Or.inr ⟨by omega, by omega, by omega, by omega, by omega⟩⟩
          · simp only [S2, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc] at hp
            rcases hp with ⟨u3, hu3, u4, hu4, y5, hy5, heq⟩
            have : x3 = u3 := (congrArg Prod.fst heq).symm
            have : x4 = u4 := (congrArg (fun q => q.2.1) heq).symm
            have : x5 = y5 := (congrArg (fun q => q.2.2) heq).symm
            refine ⟨by omega, by omega, by omega, Or.inr ⟨by omega, by omega, by omega, by omega, by omega⟩⟩
        refine ⟨(E_lexMin_iff a x3 x4 x5 ha).mpr hpred, ?_, ?_, ?_, ?_⟩ <;>
          simp only [enc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> omega
      · rintro ⟨hlex, hsum, hx0pos, hx01, hx12⟩
        have hxa0 : x 0 = a := by omega
        have hxa1 : x 1 = a := by omega
        have hxa2 : x 2 = a := by omega
        have hxeq : x = ![a, a, a, x 3, x 4, x 5] := by
          funext i; fin_cases i <;> simp [hxa0, hxa1, hxa2]
        rw [hxeq] at hlex
        have hpred := (E_lexMin_iff a (x 3) (x 4) (x 5) ha).mp hlex
        refine ⟨(x 3, x 4, x 5), ?_, hxeq.symm⟩
        rcases hpred with ⟨h1, h2, h3, hcases⟩
        rcases hcases with ⟨hd1, hx3a, hx4a, h5lo, h5hi⟩ | ⟨hd1, hd1_le_x5, hx5_le_x3, hx3_le_x4, heq_cond⟩
        · left; left
          simp only [S0, Finset.mem_image, Finset.mem_Icc]
          exact ⟨x 5, ⟨by omega, by omega⟩, by simp [hx3a, hx4a]⟩
        · by_cases h34 : x 3 = x 4
          · left; right
            have h2a := heq_cond h34
            simp only [S1, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc]
            exact ⟨x 3, ⟨by omega, by omega⟩, x 5, ⟨by omega, by omega⟩, by simp [h34]⟩
          · right
            simp only [S2, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc]
            exact ⟨x 3, ⟨by omega, by omega⟩, x 4, ⟨by omega, by omega⟩, x 5, ⟨by omega, by omega⟩, rfl⟩
    rw [← himage, Set.ncard_coe_finset, Finset.card_image_of_injective _ hinj,
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdis02, hdis12⟩),
      Finset.card_union_of_disjoint hdis01, hcard0, hcard1, hcard2]
    rfl
  · simp only [h3, ↓reduceIte]
    have hempty : E_set n = ∅ := by
      ext x
      simp only [E_set, Set.mem_empty_iff_false, iff_false]
      change ¬(lexMin x ∧ x 0 + x 1 + x 2 = n ∧ 0 < x 0 ∧ x 0 = x 1 ∧ x 1 = x 2)
      rintro ⟨_, hsum, hpos, h01, h12⟩
      apply h3
      exact ⟨⟨x 0, by omega⟩, by omega⟩
    rw [hempty, Set.ncard_empty]

private lemma gf_E :
    (PowerSeries.mk fun n : ℕ => ((E_set n).ncard : ℤ)) *
      ((1 - (PowerSeries.X : PowerSeries ℤ) ^ 3) ^ 2 *
        (1 - (PowerSeries.X : PowerSeries ℤ) ^ 6) *
        (1 - (PowerSeries.X : PowerSeries ℤ) ^ 9)) =
    (PowerSeries.X : PowerSeries ℤ) ^ 3 + X ^ 6 + X ^ 15 + 2 * X ^ 18 - X ^ 21 := by
  have hEeq : (PowerSeries.mk fun n : ℕ => ((E_set n).ncard : ℤ)) =
      PowerSeries.mk fun n : ℕ => if 3 ∣ n ∧ 0 < n then (countE (n / 3) : ℤ) else 0 := by
    ext n; simp only [PowerSeries.coeff_mk, card_E_set]; split_ifs <;> simp
  rw [hEeq]
  set X : PowerSeries ℤ := PowerSeries.X
  set E : PowerSeries ℤ := PowerSeries.mk fun n : ℕ => if 3 ∣ n ∧ 0 < n then (countE (n / 3) : ℤ) else 0
  have hE1 : countE 1 = 1 := by decide
  have hE2 : countE 2 = 3 := by decide
  have hE3 : countE 3 = 6 := by decide
  have hE4 : countE 4 = 11 := by decide
  have hE5 : countE 5 = 19 := by decide
  have hE6 : countE 6 = 31 := by decide
  have hshift : E * (1 - X ^ 18) =
      X ^ 3 + PowerSeries.C 3 * X ^ 6 + PowerSeries.C 6 * X ^ 9 + PowerSeries.C 11 * X ^ 12 +
      PowerSeries.C 19 * X ^ 15 + PowerSeries.C 31 * X ^ 18 +
      X ^ 21 * (PowerSeries.C 45 * B 3 0 + PowerSeries.C 19 * B 3 1 + PowerSeries.C 4 * B 3 2) := by
    ext n
    rw [mul_sub, mul_one, map_sub, mul_comm E, PowerSeries.coeff_X_pow_mul']
    simp only [E, X, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow,
      PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_C_mul, coeff_B]
    by_cases h21 : 21 ≤ n
    · have h18 : 18 ≤ n := by omega
      have hne3 : n ≠ 3 := by omega
      have hne6 : n ≠ 6 := by omega
      have hne9 : n ≠ 9 := by omega
      have hne12 : n ≠ 12 := by omega
      have hne15 : n ≠ 15 := by omega
      have hne18 : n ≠ 18 := by omega
      simp only [h18, h21, ↓reduceIte, hne3, hne6, hne9, hne12, hne15, hne18, mul_zero, add_zero, zero_add]
      by_cases h3 : 3 ∣ n
      · have h3_18 : 3 ∣ n - 18 := by omega
        have h3_21 : 3 ∣ n - 21 := by omega
        have hpos : 0 < n := by omega
        have hpos18 : 0 < n - 18 := by omega
        simp only [h3, h3_18, h3_21, hpos, hpos18, and_self, ↓reduceIte]
        set q := (n - 21) / 3
        have ha1 : (n - 18) / 3 = q + 1 := by omega
        have ha2 : n / 3 = (q + 1) + 6 := by omega
        rw [ha1, ha2, countE_shift (q + 1) (by omega)]
        have hc2 : 2 * q.choose 2 + q = q * q := by
          rw [Nat.choose_two_right]
          have hdiv : 2 ∣ q * (q - 1) := Nat.even_mul_pred_self q |>.two_dvd
          have hmul := Nat.mul_div_cancel' hdiv
          rcases q with _ | q
          · simp
          · simp only [Nat.add_sub_cancel] at hmul ⊢; nlinarith
        simp only [Nat.choose_zero_right, Nat.choose_one_right]
        zify at hc2 ⊢
        linear_combination -2 * hc2
      · have h3_18 : ¬ 3 ∣ n - 18 := by omega
        have h3_21 : ¬ 3 ∣ n - 21 := by omega
        simp [h3, h3_18, h3_21]
    · have hlt : n < 21 := by omega
      interval_cases n <;> simp [hE1, hE2, hE3, hE4, hE5, hE6]
  have hmul : E * ((1 - X ^ 3) ^ 2 * (1 - X ^ 6) * (1 - X ^ 9)) * ((1 + X ^ 9) * (1 - X ^ 3)) =
      (X ^ 3 + X ^ 6 + X ^ 15 + 2 * X ^ 18 - X ^ 21) * ((1 + X ^ 9) * (1 - X ^ 3)) := by
    have hfac : ((1 - X ^ 3) ^ 2 * (1 - X ^ 6) * (1 - X ^ 9)) * ((1 + X ^ 9) * (1 - X ^ 3)) =
        (1 - X ^ 18) * ((1 - X ^ 3) ^ 3 * (1 - X ^ 6)) := by ring
    have hB0 : B 3 0 * (1 - X ^ 3) = 1 := by simpa [X] using B_mul_pow 3 0 (by omega)
    have hB1 : B 3 1 * (1 - X ^ 3) ^ 2 = X ^ 3 := by simpa [X] using B_mul_pow 3 1 (by omega)
    have hB2 : B 3 2 * (1 - X ^ 3) ^ 3 = X ^ 6 := by simpa [X] using B_mul_pow 3 2 (by omega)
    calc
      E * ((1 - X ^ 3) ^ 2 * (1 - X ^ 6) * (1 - X ^ 9)) * ((1 + X ^ 9) * (1 - X ^ 3))
          = (E * (1 - X ^ 18)) * ((1 - X ^ 3) ^ 3 * (1 - X ^ 6)) := by rw [mul_assoc, hfac]; ring
      _ = (X ^ 3 + PowerSeries.C 3 * X ^ 6 + PowerSeries.C 6 * X ^ 9 + PowerSeries.C 11 * X ^ 12 +
            PowerSeries.C 19 * X ^ 15 + PowerSeries.C 31 * X ^ 18 +
            X ^ 21 * (PowerSeries.C 45 * B 3 0 + PowerSeries.C 19 * B 3 1 + PowerSeries.C 4 * B 3 2)) *
            ((1 - X ^ 3) ^ 3 * (1 - X ^ 6)) := by rw [hshift]
      _ = (X ^ 3 + 3 * X ^ 6 + 6 * X ^ 9 + 11 * X ^ 12 + 19 * X ^ 15 + 31 * X ^ 18) *
            ((1 - X ^ 3) ^ 3 * (1 - X ^ 6)) +
          X ^ 21 * (1 - X ^ 6) *
            (45 * (B 3 0 * (1 - X ^ 3)) * (1 - X ^ 3) ^ 2 +
             19 * (B 3 1 * (1 - X ^ 3) ^ 2) * (1 - X ^ 3) +
             4 * (B 3 2 * (1 - X ^ 3) ^ 3)) := by
            simp only [map_ofNat]; ring
      _ = (X ^ 3 + 3 * X ^ 6 + 6 * X ^ 9 + 11 * X ^ 12 + 19 * X ^ 15 + 31 * X ^ 18) *
            ((1 - X ^ 3) ^ 3 * (1 - X ^ 6)) +
          X ^ 21 * (1 - X ^ 6) *
            (45 * 1 * (1 - X ^ 3) ^ 2 + 19 * X ^ 3 * (1 - X ^ 3) + 4 * X ^ 6) := by
            rw [hB0, hB1, hB2]
      _ = _ := by ring
  have hnz : (1 + X ^ 9) * (1 - X ^ 3) ≠ 0 := by
    intro h
    have hh := congrArg (PowerSeries.constantCoeff (R := ℤ)) h
    simp [X] at hh
  exact mul_right_cancel₀ hnz hmul

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a052281_R1.H2 := by
  intro h1 h2 h3 h4
  unfold H1 at h1
  unfold H2 at h2
  unfold H3 at h3
  unfold H4 at h4
  unfold OMA.R_oeis_a052281_R1.H2
  dsimp only at h1 h2 h3 h4 ⊢
  set X : PowerSeries ℤ := PowerSeries.X
  let A_set (n : ℕ) : Set (Fin 6 → ℕ) := {x | lexMin x ∧ x 0 + x 1 + x 2 = n ∧ x 0 = 0}
  let S_set (n : ℕ) : Set (Fin 6 → ℕ) := {x | lexMin x ∧ x 0 + x 1 + x 2 = n ∧ 0 < x 0 ∧ x 0 < x 1 ∧ x 1 < x 2 ∧ ¬(0 < x 3 ∧ 0 < x 4 ∧ 0 < x 5 ∧ x 3+x 4 < x 1+x 2 ∧ x 3+x 5 < x 0+x 2 ∧ x 4+x 5 < x 0+x 1)}
  let C_set (n : ℕ) : Set (Fin 6 → ℕ) := {x | lexMin x ∧ x 0 + x 1 + x 2 = n ∧ 0 < x 0 ∧ x 0 = x 1 ∧ x 1 < x 2}
  let D_set (n : ℕ) : Set (Fin 6 → ℕ) := {x | lexMin x ∧ x 0 + x 1 + x 2 = n ∧ 0 < x 0 ∧ x 0 < x 1 ∧ x 1 = x 2}
  let B_set (n : ℕ) : Set (Fin 6 → ℕ) := {x | lexMin x ∧ x 0 + x 1 + x 2 = n ∧ ¬(0 < x 0 ∧ x 0 < x 1 ∧ x 1 < x 2 ∧ 0 < x 3 ∧ 0 < x 4 ∧ 0 < x 5 ∧ x 3+x 4 < x 1+x 2 ∧ x 3+x 5 < x 0+x 2 ∧ x 4+x 5 < x 0+x 1)}
  change (PowerSeries.mk fun n : ℕ => ((A_set n).ncard : ℤ)) * _ = _ at h1
  change (PowerSeries.mk fun n : ℕ => ((S_set n).ncard : ℤ)) * _ = _ at h2
  change (PowerSeries.mk fun n : ℕ => ((C_set n).ncard : ℤ)) * _ = _ at h3
  change (PowerSeries.mk fun n : ℕ => ((D_set n).ncard : ℤ)) * _ = _ at h4
  change (PowerSeries.mk fun n : ℕ => ((B_set n).ncard : ℤ)) * _ = _
  have hfin : ∀ n, (B_set n).Finite := by
    intro n
    apply (Set.finite_range (fun f : Fin 6 → Fin (n + 1) => fun i => (f i).val)).subset
    intro x hx
    rcases hx with ⟨⟨h34, h35, h45, _⟩, hsum, _⟩
    refine ⟨fun i => ⟨x i, ?_⟩, rfl⟩
    fin_cases i <;> simp <;> omega
  have hpart : ∀ n, (B_set n).ncard =
      (A_set n).ncard + (S_set n).ncard + (C_set n).ncard + (D_set n).ncard + (E_set n).ncard := by
    intro n
    have hA : A_set n ⊆ B_set n := fun x ⟨hl, hs, h0⟩ => ⟨hl, hs, by omega⟩
    have hS : S_set n ⊆ B_set n := fun x ⟨hl, hs, _, _, _, hnr⟩ => ⟨hl, hs, fun h => hnr ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩⟩
    have hC : C_set n ⊆ B_set n := fun x ⟨hl, hs, _, h01, _⟩ => ⟨hl, hs, by omega⟩
    have hD : D_set n ⊆ B_set n := fun x ⟨hl, hs, _, _, h12⟩ => ⟨hl, hs, by omega⟩
    have hE : E_set n ⊆ B_set n := fun x ⟨hl, hs, _, h01, _⟩ => ⟨hl, hs, by omega⟩
    have hunion : B_set n = (((A_set n ∪ S_set n) ∪ C_set n) ∪ D_set n) ∪ E_set n := by
      ext x
      constructor
      · rintro ⟨hl, hs, hnr⟩
        have ⟨h01, h12⟩ := lexMin_row0_sorted hl
        by_cases hx0 : x 0 = 0
        · left; left; left; left; exact ⟨hl, hs, hx0⟩
        · by_cases h01eq : x 0 = x 1
          · by_cases h12eq : x 1 = x 2
            · right; exact ⟨hl, hs, by omega, h01eq, h12eq⟩
            · left; left; right; exact ⟨hl, hs, by omega, h01eq, by omega⟩
          · by_cases h12eq : x 1 = x 2
            · left; right; exact ⟨hl, hs, by omega, by omega, h12eq⟩
            · left; left; left; right
              refine ⟨hl, hs, by omega, by omega, by omega, ?_⟩
              intro hpos
              exact hnr ⟨by omega, by omega, by omega, hpos.1, hpos.2.1, hpos.2.2.1, hpos.2.2.2.1, hpos.2.2.2.2.1, hpos.2.2.2.2.2⟩
      · rintro ((((h | h) | h) | h) | h)
        · exact hA h
        · exact hS h
        · exact hC h
        · exact hD h
        · exact hE h
    have hfA := (hfin n).subset hA
    have hfS := (hfin n).subset hS
    have hfC := (hfin n).subset hC
    have hfD := (hfin n).subset hD
    have hfE := (hfin n).subset hE
    rw [hunion]
    rw [Set.ncard_union_eq (by
      rw [Set.disjoint_left]; rintro x (((hx | hx) | hx) | hx) ⟨_, _, _, _, _⟩
      · rcases hx with ⟨_, _, _⟩; omega
      · rcases hx with ⟨_, _, _, _, _, _⟩; omega
      · rcases hx with ⟨_, _, _, _, _⟩; omega
      · rcases hx with ⟨_, _, _, _, _⟩; omega)
      (((hfA.union hfS).union hfC).union hfD) hfE]
    rw [Set.ncard_union_eq (by
      rw [Set.disjoint_left]; rintro x ((hx | hx) | hx) ⟨_, _, _, _, _⟩
      · rcases hx with ⟨_, _, _⟩; omega
      · rcases hx with ⟨_, _, _, _, _, _⟩; omega
      · rcases hx with ⟨_, _, _, _, _⟩; omega)
      ((hfA.union hfS).union hfC) hfD]
    rw [Set.ncard_union_eq (by
      rw [Set.disjoint_left]; rintro x (hx | hx) ⟨_, _, _, _, _⟩
      · rcases hx with ⟨_, _, _⟩; omega
      · rcases hx with ⟨_, _, _, _, _, _⟩; omega)
      (hfA.union hfS) hfC]
    rw [Set.ncard_union_eq (by
      rw [Set.disjoint_left]; rintro x ⟨_, _, _⟩ ⟨_, _, _, _, _, _⟩; omega)
      hfA hfS]
  set GA : PowerSeries ℤ := PowerSeries.mk fun n => ((A_set n).ncard : ℤ)
  set GS : PowerSeries ℤ := PowerSeries.mk fun n => ((S_set n).ncard : ℤ)
  set GC : PowerSeries ℤ := PowerSeries.mk fun n => ((C_set n).ncard : ℤ)
  set GD : PowerSeries ℤ := PowerSeries.mk fun n => ((D_set n).ncard : ℤ)
  set GE : PowerSeries ℤ := PowerSeries.mk fun n => ((E_set n).ncard : ℤ)
  set GB : PowerSeries ℤ := PowerSeries.mk fun n => ((B_set n).ncard : ℤ)
  have hsumG : GB = GA + GS + GC + GD + GE := by
    ext n
    simp only [GB, GA, GS, GC, GD, GE, map_add, PowerSeries.coeff_mk, hpart n]
    push_cast
    ring
  have hE := gf_E
  change GE * ((1 - X ^ 3) ^ 2 * (1 - X ^ 6) * (1 - X ^ 9)) =
    X ^ 3 + X ^ 6 + X ^ 15 + 2 * X ^ 18 - X ^ 21 at hE
  rw [hsumG]
  have hdenE : (1 - X) ^ 5 * (1 + X) ^ 4 * (1 + X ^ 2) * (1 - X + X ^ 2) *
      (1 + X + X ^ 2) ^ 4 * (1 + X ^ 3 + X ^ 6) =
      ((1 - X ^ 3) ^ 2 * (1 - X ^ 6) * (1 - X ^ 9)) *
        ((1 - X) * (1 + X) ^ 3 * (1 + X ^ 2)) := by ring
  calc
    (GA + GS + GC + GD + GE) *
        ((1 - X) ^ 5 * (1 + X) ^ 4 * (1 + X ^ 2) * (1 - X + X ^ 2) *
          (1 + X + X ^ 2) ^ 4 * (1 + X ^ 3 + X ^ 6))
        = (GA * ((1 - X) ^ 5 * (1 + X) ^ 2 * (1 + X ^ 2) * (1 + X + X ^ 2))) *
            ((1 + X) ^ 2 * (1 - X + X ^ 2) * (1 + X + X ^ 2) ^ 3 * (1 + X ^ 3 + X ^ 6)) +
          (GS * ((1 - X) ^ 5 * (1 + X) ^ 3 * (1 + X + X ^ 2) ^ 2)) *
            ((1 + X) * (1 + X ^ 2) * (1 - X + X ^ 2) * (1 + X + X ^ 2) ^ 2 * (1 + X ^ 3 + X ^ 6)) +
          (GC * ((1 - X) ^ 5 * (1 + X) ^ 2 * (1 + X ^ 2) * (1 - X + X ^ 2) * (1 + X + X ^ 2) ^ 4)) *
            ((1 + X) ^ 2 * (1 + X ^ 3 + X ^ 6)) +
          (GD * ((1 - X) ^ 5 * (1 + X) ^ 4 * (1 + X ^ 2) * (1 - X + X ^ 2) * (1 + X + X ^ 2) ^ 4)) *
            (1 + X ^ 3 + X ^ 6) +
          (GE * ((1 - X ^ 3) ^ 2 * (1 - X ^ 6) * (1 - X ^ 9))) *
            ((1 - X) * (1 + X) ^ 3 * (1 + X ^ 2)) := by ring
    _ = _ := by rw [h1, h2, h3, h4, hE]; ring

end OMA.R_oeis_a052281_R1_H2_R1
