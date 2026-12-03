import OMAReductions.R_oeis_a052281_R1
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-!
# Proof of `oeis-a052281.R1.H1`

We prove the exact generating function of the strictly positive off-diagonal chamber `R n`
for OEIS A052281 via the change of variables `x₀ = a + 1`, `x₁ = a + b + 2`, `x₂ = a + b + c + 3`
(`n = 3a + 2b + c + 6`). For each `(a, b, c)`, the inner count of `(x₃, x₄, x₅)` is an exact
piece-free cubic polynomial in `(a, b, c)` expressed in the binomial basis `C(a, i) * C(b, j) * C(c, k)`
with 16 positive integer coefficients. Multiplying by `(1 - X)^4` clears all denominators using
`B d i * (1 - X ^ d) ^ (i + 1) = X ^ (d * i)`, and cancelling the unit `(1 - X)^4` yields `H1`.
-/

namespace OMA.Proof_oeis_a052281_R1_H1

open Finset PowerSeries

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
      · have h' : d ∣ n - d := hdvd.mp h
        simp [h, h']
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
    · have h' : d ∣ n - d := hdvd.mp h
      simp only [h, h', ↓reduceIte]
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
  | zero =>
    simpa using B_zero_mul d hd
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

private lemma coeff_B_eq_sum (d i n m : ℕ) (hd : 0 < d) (hnm : n ≤ m) :
    PowerSeries.coeff n (B d i) =
      ∑ a ∈ range (m + 1), if d * a = n then (a.choose i : ℤ) else 0 := by
  rw [coeff_B]
  by_cases h : d ∣ n
  · simp only [h, ↓reduceIte]
    have hmem : n / d ∈ range (m + 1) := by
      rw [Finset.mem_range]
      have : n / d ≤ n := Nat.div_le_self n d
      omega
    rw [Finset.sum_eq_single (n / d)]
    · have hmul : d * (n / d) = n := Nat.mul_div_cancel' h
      simp [hmul]
    · intro a _ hne
      have hne' : d * a ≠ n := by
        intro heq
        apply hne
        have : a = (d * a) / d := (Nat.mul_div_right a hd).symm
        rw [this, heq]
      simp [hne']
    · intro hnot; exact absurd hmem hnot
  · simp only [h, ↓reduceIte]
    symm
    apply Finset.sum_eq_zero
    intro a _
    have hne : d * a ≠ n := fun heq => h ⟨a, heq.symm⟩
    simp [hne]

private lemma coeff_B3_B2 (i j p m : ℕ) (hpm : p ≤ m) :
    PowerSeries.coeff p (B 3 i * B 2 j) =
      ∑ a ∈ range (m + 1), ∑ b ∈ range (m + 1),
        if 3 * a + 2 * b = p then (a.choose i : ℤ) * (b.choose j : ℤ) else 0 := by
  rw [PowerSeries.coeff_mul]
  have h1 :
      (∑ x ∈ Finset.HasAntidiagonal.antidiagonal p,
        PowerSeries.coeff x.1 (B 3 i) * PowerSeries.coeff x.2 (B 2 j)) =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal p,
        ∑ a ∈ range (m + 1), ∑ b ∈ range (m + 1),
          if x = (3 * a, 2 * b) then (a.choose i : ℤ) * (b.choose j : ℤ) else 0 := by
    apply Finset.sum_congr rfl
    intro x hx
    simp at hx
    rw [coeff_B_eq_sum 3 i x.1 m (by omega) (by omega),
      coeff_B_eq_sum 2 j x.2 m (by omega) (by omega)]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    by_cases ha : 3 * a = x.1
    · by_cases hb : 2 * b = x.2
      · have hxeq : x = (3 * a, 2 * b) := Prod.ext ha.symm hb.symm
        rw [if_pos ha, if_pos hb, if_pos hxeq]
      · have hxeq : x ≠ (3 * a, 2 * b) := fun h => hb (congrArg Prod.snd h).symm
        rw [if_pos ha, if_neg hb, if_neg hxeq, mul_zero]
    · have hxeq : x ≠ (3 * a, 2 * b) := fun h => ha (congrArg Prod.fst h).symm
      rw [if_neg ha, if_neg hxeq, zero_mul]
  rw [h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  simp [Finset.sum_ite_eq']

private lemma coeff_B3_B2_B1 (i j k m : ℕ) :
    PowerSeries.coeff m (B 3 i * B 2 j * B 1 k) =
      ∑ a ∈ range (m + 1), ∑ b ∈ range (m + 1), ∑ c ∈ range (m + 1),
        if 3 * a + 2 * b + c = m then
          (a.choose i : ℤ) * (b.choose j : ℤ) * (c.choose k : ℤ)
        else 0 := by
  rw [PowerSeries.coeff_mul]
  have h1 :
      (∑ x ∈ Finset.HasAntidiagonal.antidiagonal m,
        PowerSeries.coeff x.1 (B 3 i * B 2 j) * PowerSeries.coeff x.2 (B 1 k)) =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal m,
        ∑ a ∈ range (m + 1), ∑ b ∈ range (m + 1), ∑ c ∈ range (m + 1),
          if x = (3 * a + 2 * b, c) then
            (a.choose i : ℤ) * (b.choose j : ℤ) * (c.choose k : ℤ)
          else 0 := by
    apply Finset.sum_congr rfl
    intro x hx
    simp at hx
    rw [coeff_B3_B2 i j x.1 m (by omega), coeff_B_eq_sum 1 k x.2 m (by omega) (by omega)]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    simp only [one_mul]
    by_cases hab : 3 * a + 2 * b = x.1
    · by_cases hc : c = x.2
      · have hxeq : x = (3 * a + 2 * b, c) := Prod.ext hab.symm hc.symm
        rw [if_pos hab, if_pos hc, if_pos hxeq]
      · have hxeq : x ≠ (3 * a + 2 * b, c) := fun h => hc (congrArg Prod.snd h).symm
        rw [if_pos hab, if_neg hc, if_neg hxeq, mul_zero]
    · have hxeq : x ≠ (3 * a + 2 * b, c) := fun h => hab (congrArg Prod.fst h).symm
      rw [if_neg hab, if_neg hxeq, zero_mul]
  rw [h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  simp [Finset.sum_ite_eq']

private def fBinom (a b c : ℕ) : ℕ :=
  2 + c + 6 * b + 2 * b * c + 6 * b.choose 2 + b.choose 2 * c + 2 * b.choose 3 +
  17 * a + 5 * a * c + 14 * a * b + 2 * a * b * c + 4 * a * b.choose 2 +
  27 * a.choose 2 + 4 * a.choose 2 * c + 8 * a.choose 2 * b +
  12 * a.choose 3

private lemma sum_tri_const (K : ℕ) :
    2 * (∑ v ∈ Icc 1 K, ∑ _w ∈ Icc 1 (K + 1 - v), (1 : ℕ)) = K * (K + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hsplit : ∑ v ∈ Icc 1 (K + 1), ∑ _w ∈ Icc 1 (K + 2 - v), (1 : ℕ) =
        (∑ v ∈ Icc 1 K, ∑ _w ∈ Icc 1 (K + 1 - v), (1 : ℕ)) + (K + 1) := by
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ K + 1)]
      have hlast : ∑ _w ∈ Icc 1 (K + 2 - (K + 1)), (1 : ℕ) = 1 := by simp
      rw [hlast]
      have hterm : ∀ v ∈ Icc 1 K,
          (∑ _w ∈ Icc 1 (K + 2 - v), (1 : ℕ)) = (∑ _w ∈ Icc 1 (K + 1 - v), (1 : ℕ)) + 1 := by
        intro v hv
        simp only [Finset.mem_Icc] at hv
        have h1 : K + 2 - v = (K + 1 - v) + 1 := by omega
        rw [h1, Finset.sum_Icc_succ_top (by omega)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      simp [Nat.card_Icc]
      omega
    rw [hsplit, mul_add, ih]
    ring

private lemma sum_tri_w (K : ℕ) :
    6 * (∑ v ∈ Icc 1 K, ∑ w ∈ Icc 1 (K + 1 - v), w) = K * (K + 1) * (K + 2) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hsum1 : ∀ m : ℕ, 2 * (∑ w ∈ Icc 1 m, w) = m * (m + 1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), mul_add, ihm]
        ring
    have hsplit : ∑ v ∈ Icc 1 (K + 1), ∑ w ∈ Icc 1 (K + 2 - v), w =
        (∑ v ∈ Icc 1 K, ∑ w ∈ Icc 1 (K + 1 - v), w) + ∑ j ∈ Icc 1 (K + 1), j := by
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ K + 1)]
      have hlast : ∑ w ∈ Icc 1 (K + 2 - (K + 1)), w = 1 := by simp
      rw [hlast]
      have hterm : ∀ v ∈ Icc 1 K,
          (∑ w ∈ Icc 1 (K + 2 - v), w) = (∑ w ∈ Icc 1 (K + 1 - v), w) + (K + 2 - v) := by
        intro v hv
        simp only [Finset.mem_Icc] at hv
        have h1 : K + 2 - v = (K + 1 - v) + 1 := by omega
        rw [h1, Finset.sum_Icc_succ_top (by omega)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      have hrev : (∑ v ∈ Icc 1 K, (K + 2 - v)) + 1 = ∑ j ∈ Icc 1 (K + 1), j := by
        have hbij : ∑ v ∈ Icc 1 K, (K + 2 - v) = ∑ j ∈ Icc 2 (K + 1), j := by
          refine Finset.sum_bij (fun v _ => K + 2 - v) ?_ ?_ ?_ ?_
          · intro v hv; simp only [Finset.mem_Icc] at hv ⊢; omega
          · intro v₁ hv₁ v₂ hv₂ h; simp only [Finset.mem_Icc] at hv₁ hv₂; omega
          · intro j hj; simp only [Finset.mem_Icc] at hj
            exact ⟨K + 2 - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro _ _; rfl
        rw [hbij]
        have h1 : Icc 1 (K + 1) = insert 1 (Icc 2 (K + 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [h1, Finset.sum_insert (by simp)]
        omega
      omega
    rw [hsplit, mul_add, ih]
    have hs := hsum1 (K + 1)
    nlinarith

private def T (m : ℕ) : ℕ :=
  ∑ u ∈ Icc 1 m, ∑ w ∈ Icc 1 (m + 1 - u), (u - w)

private lemma T_succ (m : ℕ) :
    T (m + 1) = T m + m + ∑ u ∈ Icc 1 m, (2 * u - (m + 2)) := by
  unfold T
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
  have hlast : ∑ w ∈ Icc 1 (m + 1 + 1 - (m + 1)), (m + 1 - w) = m := by
    have : m + 1 + 1 - (m + 1) = 1 := by omega
    rw [this]; simp
  rw [hlast]
  have hterm : ∀ u ∈ Icc 1 m,
      (∑ w ∈ Icc 1 (m + 1 + 1 - u), (u - w)) =
        (∑ w ∈ Icc 1 (m + 1 - u), (u - w)) + (2 * u - (m + 2)) := by
    intro u hu
    simp only [Finset.mem_Icc] at hu
    have h1 : m + 1 + 1 - u = (m + 1 - u) + 1 := by omega
    rw [h1, Finset.sum_Icc_succ_top (by omega)]
    congr 1
    omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  omega

private lemma sum_tail_even (a : ℕ) :
    (∑ u ∈ Icc 1 (2 * a), (2 * u - (2 * a + 2))) + a = a * a := by
  have hsplit : ∑ u ∈ Icc 1 (2 * a), (2 * u - (2 * a + 2)) =
      ∑ u ∈ Icc (a + 2) (2 * a), (2 * u - (2 * a + 2)) := by
    symm
    apply Finset.sum_subset
    · intro u hu; simp only [Finset.mem_Icc] at hu ⊢; omega
    · intro u hu hnot; simp only [Finset.mem_Icc] at hu hnot; omega
  rw [hsplit]
  clear hsplit
  induction a with
  | zero => simp
  | succ a ih =>
    have hbij : ∑ u ∈ Icc (a + 1 + 2) (2 * (a + 1)), (2 * u - (2 * (a + 1) + 2)) =
        (∑ u ∈ Icc (a + 2) (2 * a), (2 * u - (2 * a + 2))) + 2 * a := by
      by_cases ha : a = 0
      · subst ha; simp
      · have h1 : Icc (a + 1 + 2) (2 * (a + 1)) =
            insert (2 * a + 2) (Icc (a + 3) (2 * a + 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [h1, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
        have hshift : ∑ u ∈ Icc (a + 3) (2 * a + 1), (2 * u - (2 * (a + 1) + 2)) =
            ∑ u ∈ Icc (a + 2) (2 * a), (2 * u - (2 * a + 2)) := by
          refine Finset.sum_bij (fun u _ => u - 1) ?_ ?_ ?_ ?_
          · intro u hu; simp only [Finset.mem_Icc] at hu ⊢; omega
          · intro u₁ hu₁ u₂ hu₂ h; simp only [Finset.mem_Icc] at hu₁ hu₂; omega
          · intro v hv; simp only [Finset.mem_Icc] at hv
            exact ⟨v + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro u hu; simp only [Finset.mem_Icc] at hu; omega
        rw [hshift]
        omega
    rw [hbij]
    nlinarith

private lemma sum_tail_odd (a : ℕ) :
    ∑ u ∈ Icc 1 (2 * a + 1), (2 * u - (2 * a + 3)) = a * a := by
  have hsplit : ∑ u ∈ Icc 1 (2 * a + 1), (2 * u - (2 * a + 3)) =
      ∑ u ∈ Icc (a + 2) (2 * a + 1), (2 * u - (2 * a + 3)) := by
    symm
    apply Finset.sum_subset
    · intro u hu; simp only [Finset.mem_Icc] at hu ⊢; omega
    · intro u hu hnot; simp only [Finset.mem_Icc] at hu hnot; omega
  rw [hsplit]
  clear hsplit
  induction a with
  | zero => simp
  | succ a ih =>
    have h1 : Icc (a + 1 + 2) (2 * (a + 1) + 1) =
        insert (2 * a + 3) (Icc (a + 3) (2 * a + 2)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    have hshift : ∑ u ∈ Icc (a + 3) (2 * a + 2), (2 * u - (2 * (a + 1) + 3)) =
        ∑ u ∈ Icc (a + 2) (2 * a + 1), (2 * u - (2 * a + 3)) := by
      refine Finset.sum_bij (fun u _ => u - 1) ?_ ?_ ?_ ?_
      · intro u hu; simp only [Finset.mem_Icc] at hu ⊢; omega
      · intro u₁ hu₁ u₂ hu₂ h; simp only [Finset.mem_Icc] at hu₁ hu₂; omega
      · intro v hv; simp only [Finset.mem_Icc] at hv
        exact ⟨v + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro u hu; simp only [Finset.mem_Icc] at hu; omega
    rw [hshift, ih]
    have htop : 2 * (2 * a + 3) - (2 * (a + 1) + 3) = 2 * a + 1 := by omega
    rw [htop]
    ring

private lemma T_two_mul (a : ℕ) :
    6 * T (2 * a) + a * (a + 1) = 4 * a * a * (a + 1) := by
  induction a with
  | zero => simp [T]
  | succ a ih =>
    have hstep1 := T_succ (2 * a)
    have hstep2 := T_succ (2 * a + 1)
    have heven := sum_tail_even a
    have hodd := sum_tail_odd a
    have h2 : 2 * (a + 1) = (2 * a + 1) + 1 := by ring
    rw [h2, hstep2, hstep1, hodd]
    nlinarith

private lemma sum_part2 (a b : ℕ) :
    ∑ v ∈ Icc 1 (2 * a + b + 1), ∑ w ∈ Icc 1 (2 * a + b + 2 - v), (v - (w + b + 1)) = T (2 * a) := by
  have hsplit : ∑ v ∈ Icc 1 (2 * a + b + 1), ∑ w ∈ Icc 1 (2 * a + b + 2 - v), (v - (w + b + 1)) =
      ∑ v ∈ Icc (b + 2) (2 * a + b + 1), ∑ w ∈ Icc 1 (2 * a + b + 2 - v), (v - (w + b + 1)) := by
    symm
    apply Finset.sum_subset
    · intro v hv; simp only [Finset.mem_Icc] at hv ⊢; omega
    · intro v hv hnot
      simp only [Finset.mem_Icc] at hv hnot
      apply Finset.sum_eq_zero
      intro w _
      omega
  rw [hsplit]
  unfold T
  refine Finset.sum_bij (fun v _ => v - (b + 1)) ?_ ?_ ?_ ?_
  · intro v hv; simp only [Finset.mem_Icc] at hv ⊢; omega
  · intro v₁ hv₁ v₂ hv₂ h; simp only [Finset.mem_Icc] at hv₁ hv₂; omega
  · intro u hu; simp only [Finset.mem_Icc] at hu
    exact ⟨u + b + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro v hv
    simp only [Finset.mem_Icc] at hv
    have hbound : 2 * a + b + 2 - v = 2 * a + 1 - (v - (b + 1)) := by omega
    rw [hbound]
    apply Finset.sum_congr rfl
    intro w _
    omega

private lemma choose_two_eq (n : ℕ) : 2 * n.choose 2 + n = n * n := by
  rw [Nat.choose_two_right]
  have hdiv : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
  have hmul := Nat.mul_div_cancel' hdiv
  rcases n with _ | n
  · simp
  · simp only [Nat.add_sub_cancel] at hmul ⊢; nlinarith

private lemma choose_three_eq (n : ℕ) : 6 * n.choose 3 + 3 * n * n = n * n * n + 2 * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ]
    have h2 := choose_two_eq n
    nlinarith

private lemma innerCount_eq_fBinom (a b c : ℕ) :
    (∑ v ∈ Icc 1 (2 * a + b + 1), ∑ w ∈ Icc 1 (2 * a + b + 2 - v),
      min (2 * a + 2 * b + c + 4 - v) (2 * a + b + c + 3 - w)) = fBinom a b c := by
  set K := 2 * a + b + 1
  set Bval := 2 * a + b + c + 4
  have hpoint : ∀ v ∈ Icc 1 K, ∀ w ∈ Icc 1 (K + 1 - v),
      min (2 * a + 2 * b + c + 4 - v) (2 * a + b + c + 3 - w) + w + (v - (w + b + 1)) =
        (Bval - 1) * 1 := by
    intro v hv w hw
    simp only [Finset.mem_Icc] at hv hw
    omega
  have hsum :
      (∑ v ∈ Icc 1 K, ∑ w ∈ Icc 1 (K + 1 - v),
        min (2 * a + 2 * b + c + 4 - v) (2 * a + b + c + 3 - w)) +
      (∑ v ∈ Icc 1 K, ∑ w ∈ Icc 1 (K + 1 - v), w) +
      (∑ v ∈ Icc 1 K, ∑ w ∈ Icc 1 (K + 1 - v), (v - (w + b + 1))) =
      (Bval - 1) * (∑ v ∈ Icc 1 K, ∑ _w ∈ Icc 1 (K + 1 - v), (1 : ℕ)) := by
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v hv
    apply Finset.sum_congr rfl
    intro w hw
    exact hpoint v hv w hw
  have h1 := sum_tri_const K
  have h2 := sum_tri_w K
  have h3 : ∑ v ∈ Icc 1 K, ∑ w ∈ Icc 1 (K + 1 - v), (v - (w + b + 1)) = T (2 * a) := by
    simpa [K] using sum_part2 a b
  have h4 := T_two_mul a
  have hc2a := choose_two_eq a
  have hc2b := choose_two_eq b
  have hc3a := choose_three_eq a
  have hc3b := choose_three_eq b
  have hBval : Bval - 1 = 2 * a + b + c + 3 := by omega
  rw [hBval, h3] at hsum
  unfold fBinom
  have h6 : 6 * (∑ v ∈ Icc 1 K, ∑ w ∈ Icc 1 (K + 1 - v),
      min (2 * a + 2 * b + c + 4 - v) (2 * a + b + c + 3 - w)) =
      6 * (2 + c + 6 * b + 2 * b * c + 6 * b.choose 2 + b.choose 2 * c + 2 * b.choose 3 +
        17 * a + 5 * a * c + 14 * a * b + 2 * a * b * c + 4 * a * b.choose 2 +
        27 * a.choose 2 + 4 * a.choose 2 * c + 8 * a.choose 2 * b + 12 * a.choose 3) := by
    have hK : (K : ℤ) = 2 * (a : ℤ) + (b : ℤ) + 1 := by omega
    zify at hsum h1 h2 h4 hc2a hc2b hc3a hc3b ⊢
    rw [hK] at h1 h2
    linear_combination
      6 * hsum + 3 * (2 * (a : ℤ) + (b : ℤ) + (c : ℤ) + 3) * h1 - h2 - h4 -
      (81 + 12 * (c : ℤ) + 24 * (b : ℤ)) * hc2a -
      (18 + 3 * (c : ℤ) + 12 * (a : ℤ)) * hc2b -
      12 * hc3a - 2 * hc3b
  have hres := Nat.mul_left_cancel (by omega : 0 < 6) h6
  simpa [K] using hres

private def chamber (n : ℕ) : Set (Fin 6 → ℕ) :=
  {x : Fin 6 → ℕ | (0 < x 0 ∧ x 0 < x 1 ∧ x 1 < x 2 ∧ 0 < x 3 ∧ 0 < x 4 ∧ 0 < x 5 ∧
    x 3 + x 4 < x 1 + x 2 ∧ x 3 + x 5 < x 0 + x 2 ∧ x 4 + x 5 < x 0 + x 1) ∧
    x 0 + x 1 + x 2 = n}

private lemma card_chamber_lt_six (n : ℕ) (hn : n < 6) : (chamber n).ncard = 0 := by
  have hempty : chamber n = ∅ := by
    ext x
    simp only [chamber, Set.mem_empty_iff_false, iff_false]
    change ¬((0 < x 0 ∧ x 0 < x 1 ∧ x 1 < x 2 ∧ 0 < x 3 ∧ 0 < x 4 ∧ 0 < x 5 ∧
      x 3 + x 4 < x 1 + x 2 ∧ x 3 + x 5 < x 0 + x 2 ∧ x 4 + x 5 < x 0 + x 1) ∧
      x 0 + x 1 + x 2 = n)
    omega
  rw [hempty, Set.ncard_empty]

private lemma card_chamber_ge_six (m : ℕ) :
    (chamber (m + 6)).ncard =
      ∑ a ∈ range (m + 1), ∑ b ∈ range (m + 1), ∑ c ∈ range (m + 1),
        if 3 * a + 2 * b + c = m then fBinom a b c else 0 := by
  let S_abc : Finset (ℕ × ℕ × ℕ) :=
    ((range (m + 1) ×ˢ range (m + 1)) ×ˢ range (m + 1)).filter
      (fun p => 3 * p.1.1 + 2 * p.1.2 + p.2 = m) |>.image (fun p => (p.1.1, p.1.2, p.2))
  let S_inner (a b c : ℕ) : Finset (ℕ × ℕ × ℕ) :=
    (Icc 1 (2 * a + b + 1)).biUnion fun v =>
      (Icc 1 (2 * a + b + 2 - v)).biUnion fun w =>
        (Icc 1 (min (2 * a + 2 * b + c + 4 - v) (2 * a + b + c + 3 - w))).image fun u => (u, v, w)
  have hcard_inner : ∀ a b c : ℕ, (S_inner a b c).card = fBinom a b c := by
    intro a b c
    rw [← innerCount_eq_fBinom a b c]
    unfold S_inner
    rw [Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro v hv
      rw [Finset.card_biUnion]
      · apply Finset.sum_congr rfl
        intro w hw
        rw [Finset.card_image_of_injective]
        · simp [Nat.card_Icc]
        · intro u₁ u₂ h; exact congrArg Prod.fst h
      · intro w₁ _ w₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro t ht₁ ht₂
        simp only [Finset.mem_image] at ht₁ ht₂
        rcases ht₁ with ⟨u₁, _, rfl⟩
        rcases ht₂ with ⟨u₂, _, heq⟩
        exact hne (congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) heq).symm
    · intro v₁ _ v₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro t ht₁ ht₂
      simp only [Finset.mem_biUnion, Finset.mem_image] at ht₁ ht₂
      rcases ht₁ with ⟨w₁, _, u₁, _, rfl⟩
      rcases ht₂ with ⟨w₂, _, u₂, _, heq⟩
      exact hne (congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) heq).symm
  let encode : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) → (Fin 6 → ℕ) := fun p =>
    let a := p.1.1
    let b := p.1.2.1
    let c := p.1.2.2
    let u := p.2.1
    let v := p.2.2.1
    let w := p.2.2.2
    ![a + 1, a + b + 2, a + b + c + 3, u, v, w]
  let totalFinset : Finset ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) :=
    S_abc.biUnion fun p => (S_inner p.1 p.2.1 p.2.2).image fun q => (p, q)
  have hmem_S_abc : ∀ a b c : ℕ, (a, b, c) ∈ S_abc ↔ 3 * a + 2 * b + c = m := by
    intro a b c
    simp only [S_abc, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨⟨⟨a', b'⟩, c'⟩, ⟨_, hsum⟩, heq⟩
      dsimp only at hsum heq
      have ha : a' = a := congrArg Prod.fst heq
      have hb : b' = b := congrArg (fun p => p.2.1) heq
      have hc : c' = c := congrArg (fun p => p.2.2) heq
      omega
    · intro hsum
      refine ⟨((a, b), c), ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, rfl⟩ <;> dsimp only <;> omega
  have hmem_S_inner : ∀ a b c u v w : ℕ,
      (u, v, w) ∈ S_inner a b c ↔
        1 ≤ u ∧ 1 ≤ v ∧ 1 ≤ w ∧
        u + v < 2 * a + 2 * b + c + 5 ∧
        u + w < 2 * a + b + c + 4 ∧
        v + w < 2 * a + b + 3 := by
    intro a b c u v w
    simp only [S_inner, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨v', hv', w', hw', u', hu', heq⟩
      have hu : u' = u := congrArg Prod.fst heq
      have hv : v' = v := congrArg (fun p => p.2.1) heq
      have hw : w' = w := congrArg (fun p => p.2.2) heq
      subst hu; subst hv; subst hw
      omega
    · rintro ⟨hu, hv, hw, huv, huw, hvw⟩
      refine ⟨v, ⟨by omega, by omega⟩, w, ⟨by omega, by omega⟩, u, ⟨by omega, ?_⟩, rfl⟩
      omega
  have himage : (totalFinset.image encode : Set (Fin 6 → ℕ)) = chamber (m + 6) := by
    ext x
    simp only [Finset.mem_coe, Finset.mem_image, totalFinset, Finset.mem_biUnion]
    change (∃ y, (∃ p ∈ S_abc, ∃ q ∈ S_inner p.1 p.2.1 p.2.2, (p, q) = y) ∧ encode y = x) ↔
      (0 < x 0 ∧ x 0 < x 1 ∧ x 1 < x 2 ∧ 0 < x 3 ∧ 0 < x 4 ∧ 0 < x 5 ∧
        x 3 + x 4 < x 1 + x 2 ∧ x 3 + x 5 < x 0 + x 2 ∧ x 4 + x 5 < x 0 + x 1) ∧
        x 0 + x 1 + x 2 = m + 6
    constructor
    · rintro ⟨⟨⟨a, b, c⟩, ⟨u, v, w⟩⟩, ⟨⟨a', b', c'⟩, hp, ⟨u', v', w'⟩, hq, heq⟩, rfl⟩
      have ha : a' = a := congrArg (fun p => p.1.1) heq
      have hb : b' = b := congrArg (fun p => p.1.2.1) heq
      have hc : c' = c := congrArg (fun p => p.1.2.2) heq
      have hu : u' = u := congrArg (fun p => p.2.1) heq
      have hv : v' = v := congrArg (fun p => p.2.2.1) heq
      have hw : w' = w := congrArg (fun p => p.2.2.2) heq
      subst ha; subst hb; subst hc; subst hu; subst hv; subst hw
      dsimp only at hp hq
      rw [hmem_S_abc] at hp
      rw [hmem_S_inner] at hq
      simp only [encode, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      omega
    · rintro ⟨⟨hx0, hx1, hx2, hx3, hx4, hx5, h34, h35, h45⟩, hsum⟩
      let a := x 0 - 1
      let b := x 1 - x 0 - 1
      let c := x 2 - x 1 - 1
      refine ⟨((a, b, c), (x 3, x 4, x 5)), ?_, ?_⟩
      · refine ⟨(a, b, c), (hmem_S_abc a b c).mpr (by omega), (x 3, x 4, x 5),
          (hmem_S_inner a b c (x 3) (x 4) (x 5)).mpr (by omega), rfl⟩
      · funext i
        fin_cases i <;> simp [encode, a, b, c] <;> omega
  have hinj : Function.Injective encode := by
    rintro ⟨⟨a₁, b₁, c₁⟩, ⟨u₁, v₁, w₁⟩⟩ ⟨⟨a₂, b₂, c₂⟩, ⟨u₂, v₂, w₂⟩⟩ h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    have h3 := congrFun h 3
    have h4 := congrFun h 4
    have h5 := congrFun h 5
    simp only [encode, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3 h4 h5
    have ha : a₁ = a₂ := by omega
    have hb : b₁ = b₂ := by omega
    have hc : c₁ = c₂ := by omega
    have hu : u₁ = u₂ := by omega
    have hv : v₁ = v₂ := by omega
    have hw : w₁ = w₂ := by omega
    subst ha; subst hb; subst hc; subst hu; subst hv; subst hw; rfl
  rw [← himage, Set.ncard_coe_finset, Finset.card_image_of_injective _ hinj]
  have hcard_total : totalFinset.card = ∑ p ∈ S_abc, fBinom p.1 p.2.1 p.2.2 := by
    unfold totalFinset
    rw [Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro p _
      rw [Finset.card_image_of_injective]
      · exact hcard_inner p.1 p.2.1 p.2.2
      · intro q₁ q₂ h; exact congrArg Prod.snd h
    · intro p₁ _ p₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro t ht₁ ht₂
      simp only [Finset.mem_image] at ht₁ ht₂
      rcases ht₁ with ⟨q₁, _, rfl⟩
      rcases ht₂ with ⟨q₂, _, heq⟩
      exact hne (congrArg Prod.fst heq).symm
  rw [hcard_total]
  have hsum_eq :
      ∑ p ∈ S_abc, fBinom p.1 p.2.1 p.2.2 =
        ∑ a ∈ range (m + 1), ∑ b ∈ range (m + 1), ∑ c ∈ range (m + 1),
          if 3 * a + 2 * b + c = m then fBinom a b c else 0 := by
    have hprod :
        ∑ a ∈ range (m + 1), ∑ b ∈ range (m + 1), ∑ c ∈ range (m + 1),
          (if 3 * a + 2 * b + c = m then fBinom a b c else 0) =
        ∑ p ∈ ((range (m + 1) ×ˢ range (m + 1)) ×ˢ range (m + 1)).filter
            (fun p => 3 * p.1.1 + 2 * p.1.2 + p.2 = m),
          fBinom p.1.1 p.1.2 p.2 := by
      rw [Finset.sum_filter, Finset.sum_product, Finset.sum_product]
    rw [hprod]
    unfold S_abc
    rw [Finset.sum_image]
    rintro ⟨⟨a₁, b₁⟩, c₁⟩ _ ⟨⟨a₂, b₂⟩, c₂⟩ _ h
    simp only [Prod.mk.injEq] at h ⊢
    tauto
  exact hsum_eq

private noncomputable def F_series : PowerSeries ℤ :=
  PowerSeries.C 2 * (B 3 0 * B 2 0 * B 1 0) +
  PowerSeries.C 1 * (B 3 0 * B 2 0 * B 1 1) +
  PowerSeries.C 6 * (B 3 0 * B 2 1 * B 1 0) +
  PowerSeries.C 2 * (B 3 0 * B 2 1 * B 1 1) +
  PowerSeries.C 6 * (B 3 0 * B 2 2 * B 1 0) +
  PowerSeries.C 1 * (B 3 0 * B 2 2 * B 1 1) +
  PowerSeries.C 2 * (B 3 0 * B 2 3 * B 1 0) +
  PowerSeries.C 17 * (B 3 1 * B 2 0 * B 1 0) +
  PowerSeries.C 5 * (B 3 1 * B 2 0 * B 1 1) +
  PowerSeries.C 14 * (B 3 1 * B 2 1 * B 1 0) +
  PowerSeries.C 2 * (B 3 1 * B 2 1 * B 1 1) +
  PowerSeries.C 4 * (B 3 1 * B 2 2 * B 1 0) +
  PowerSeries.C 27 * (B 3 2 * B 2 0 * B 1 0) +
  PowerSeries.C 4 * (B 3 2 * B 2 0 * B 1 1) +
  PowerSeries.C 8 * (B 3 2 * B 2 1 * B 1 0) +
  PowerSeries.C 12 * (B 3 3 * B 2 0 * B 1 0)

private lemma series_eq_X6_mul_F :
    (PowerSeries.mk fun n : ℕ => ((chamber n).ncard : ℤ)) =
      (PowerSeries.X : PowerSeries ℤ) ^ 6 * F_series := by
  ext n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul']
  by_cases hn : 6 ≤ n
  · simp only [hn, ↓reduceIte]
    set m := n - 6
    have hnm : n = m + 6 := by omega
    rw [hnm, card_chamber_ge_six m]
    simp only [F_series, map_add, PowerSeries.coeff_C_mul, coeff_B3_B2_B1]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    push_cast
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro c _
    by_cases hsum : 3 * a + 2 * b + c = m
    · simp only [hsum, ↓reduceIte, fBinom, Nat.choose_zero_right, Nat.choose_one_right]
      push_cast
      ring
    · simp [hsum]
  · simp only [hn, ↓reduceIte]
    rw [card_chamber_lt_six n (by omega)]
    rfl

private lemma F_mul_denom :
    F_series * ((1 - (PowerSeries.X : PowerSeries ℤ) ^ 3) ^ 4 *
      (1 - (PowerSeries.X : PowerSeries ℤ) ^ 2) ^ 4 *
      (1 - (PowerSeries.X : PowerSeries ℤ)) ^ 2) =
    (2 + 7 * X + 16 * X ^ 2 + 40 * X ^ 3 + 81 * X ^ 4 + 104 * X ^ 5 + 100 * X ^ 6 +
      85 * X ^ 7 + 60 * X ^ 8 + 29 * X ^ 9 + 11 * X ^ 10 + 4 * X ^ 11 + X ^ 12) *
      (1 - X) ^ 4 := by
  have hterm : ∀ (c : ℤ) (i j k : ℕ) (hi : i ≤ 3) (hj : j ≤ 3) (hk : k ≤ 1),
      (PowerSeries.C c * (B 3 i * B 2 j * B 1 k)) *
        ((1 - (X : PowerSeries ℤ) ^ 3) ^ 4 * (1 - (X : PowerSeries ℤ) ^ 2) ^ 4 *
          (1 - (X : PowerSeries ℤ)) ^ 2) =
      PowerSeries.C c *
        ((X : PowerSeries ℤ) ^ (3 * i + 2 * j + k) *
          (1 - (X : PowerSeries ℤ) ^ 3) ^ (3 - i) *
          (1 - (X : PowerSeries ℤ) ^ 2) ^ (3 - j) *
          (1 - (X : PowerSeries ℤ)) ^ (1 - k)) := by
    intro c i j k hi hj hk
    have h3 : (1 - (X : PowerSeries ℤ) ^ 3) ^ 4 =
        (1 - (X : PowerSeries ℤ) ^ 3) ^ (i + 1) * (1 - (X : PowerSeries ℤ) ^ 3) ^ (3 - i) := by
      rw [← pow_add]; congr 1; omega
    have h2 : (1 - (X : PowerSeries ℤ) ^ 2) ^ 4 =
        (1 - (X : PowerSeries ℤ) ^ 2) ^ (j + 1) * (1 - (X : PowerSeries ℤ) ^ 2) ^ (3 - j) := by
      rw [← pow_add]; congr 1; omega
    have h1 : (1 - (X : PowerSeries ℤ)) ^ 2 =
        (1 - (X : PowerSeries ℤ)) ^ (k + 1) * (1 - (X : PowerSeries ℤ)) ^ (1 - k) := by
      rw [← pow_add]; congr 1; omega
    rw [h3, h2, h1]
    have h3m := B_mul_pow 3 i (by omega)
    have h2m := B_mul_pow 2 j (by omega)
    have h1m := B_mul_pow 1 k (by omega)
    simp only [pow_one, one_mul] at h1m
    calc
      PowerSeries.C c * (B 3 i * B 2 j * B 1 k) *
          ((1 - X ^ 3) ^ (i + 1) * (1 - X ^ 3) ^ (3 - i) *
            ((1 - X ^ 2) ^ (j + 1) * (1 - X ^ 2) ^ (3 - j)) *
            ((1 - X) ^ (k + 1) * (1 - X) ^ (1 - k)))
          = PowerSeries.C c *
              ((B 3 i * (1 - X ^ 3) ^ (i + 1)) * (B 2 j * (1 - X ^ 2) ^ (j + 1)) *
                (B 1 k * (1 - X) ^ (k + 1)) *
                (1 - X ^ 3) ^ (3 - i) * (1 - X ^ 2) ^ (3 - j) * (1 - X) ^ (1 - k)) := by ring
      _ = PowerSeries.C c *
              (X ^ (3 * i) * X ^ (2 * j) * X ^ k *
                (1 - X ^ 3) ^ (3 - i) * (1 - X ^ 2) ^ (3 - j) * (1 - X) ^ (1 - k)) := by
            rw [h3m, h2m, h1m]
      _ = PowerSeries.C c *
              (X ^ (3 * i + 2 * j + k) *
                (1 - X ^ 3) ^ (3 - i) * (1 - X ^ 2) ^ (3 - j) * (1 - X) ^ (1 - k)) := by
            rw [pow_add, pow_add]
  unfold F_series
  simp only [add_mul]
  rw [hterm 2 0 0 0 (by omega) (by omega) (by omega),
    hterm 1 0 0 1 (by omega) (by omega) (by omega),
    hterm 6 0 1 0 (by omega) (by omega) (by omega),
    hterm 2 0 1 1 (by omega) (by omega) (by omega),
    hterm 6 0 2 0 (by omega) (by omega) (by omega),
    hterm 1 0 2 1 (by omega) (by omega) (by omega),
    hterm 2 0 3 0 (by omega) (by omega) (by omega),
    hterm 17 1 0 0 (by omega) (by omega) (by omega),
    hterm 5 1 0 1 (by omega) (by omega) (by omega),
    hterm 14 1 1 0 (by omega) (by omega) (by omega),
    hterm 2 1 1 1 (by omega) (by omega) (by omega),
    hterm 4 1 2 0 (by omega) (by omega) (by omega),
    hterm 27 2 0 0 (by omega) (by omega) (by omega),
    hterm 4 2 0 1 (by omega) (by omega) (by omega),
    hterm 8 2 1 0 (by omega) (by omega) (by omega),
    hterm 12 3 0 0 (by omega) (by omega) (by omega)]
  simp only [map_ofNat, map_one]
  ring

end OMA.Proof_oeis_a052281_R1_H1

theorem OMA.solution : OMA.R_oeis_a052281_R1.H1 := by
  unfold OMA.R_oeis_a052281_R1.H1
  dsimp only
  change (PowerSeries.mk fun n : ℕ => ((OMA.Proof_oeis_a052281_R1_H1.chamber n).ncard : ℤ)) *
      ((1 - PowerSeries.X) ^ 6 * (1 + PowerSeries.X) ^ 4 *
        (1 + PowerSeries.X + PowerSeries.X ^ 2) ^ 4) =
    PowerSeries.X ^ 6 *
      (2 + 7 * PowerSeries.X + 16 * PowerSeries.X ^ 2 + 40 * PowerSeries.X ^ 3 +
        81 * PowerSeries.X ^ 4 + 104 * PowerSeries.X ^ 5 + 100 * PowerSeries.X ^ 6 +
        85 * PowerSeries.X ^ 7 + 60 * PowerSeries.X ^ 8 + 29 * PowerSeries.X ^ 9 +
        11 * PowerSeries.X ^ 10 + 4 * PowerSeries.X ^ 11 + PowerSeries.X ^ 12)
  set X : PowerSeries ℤ := PowerSeries.X
  have hinv : OMA.Proof_oeis_a052281_R1_H1.B 1 0 * (1 - X) = 1 := by
    simpa [X, pow_one] using OMA.Proof_oeis_a052281_R1_H1.B_zero_mul 1 (by omega)
  have hmul :
      (PowerSeries.mk fun n : ℕ => ((OMA.Proof_oeis_a052281_R1_H1.chamber n).ncard : ℤ)) *
        ((1 - X) ^ 6 * (1 + X) ^ 4 * (1 + X + X ^ 2) ^ 4) * (1 - X) ^ 4 =
      X ^ 6 *
        (2 + 7 * X + 16 * X ^ 2 + 40 * X ^ 3 + 81 * X ^ 4 + 104 * X ^ 5 + 100 * X ^ 6 +
          85 * X ^ 7 + 60 * X ^ 8 + 29 * X ^ 9 + 11 * X ^ 10 + 4 * X ^ 11 + X ^ 12) *
        (1 - X) ^ 4 := by
    rw [OMA.Proof_oeis_a052281_R1_H1.series_eq_X6_mul_F]
    have hfac :
        ((1 - X) ^ 6 * (1 + X) ^ 4 * (1 + X + X ^ 2) ^ 4) * (1 - X) ^ 4 =
          (1 - X ^ 3) ^ 4 * (1 - X ^ 2) ^ 4 * (1 - X) ^ 2 := by ring
    calc
      X ^ 6 * OMA.Proof_oeis_a052281_R1_H1.F_series *
          ((1 - X) ^ 6 * (1 + X) ^ 4 * (1 + X + X ^ 2) ^ 4) * (1 - X) ^ 4
          = X ^ 6 * (OMA.Proof_oeis_a052281_R1_H1.F_series *
              ((1 - X ^ 3) ^ 4 * (1 - X ^ 2) ^ 4 * (1 - X) ^ 2)) := by
            rw [mul_assoc, mul_assoc, hfac]
      _ = X ^ 6 *
            ((2 + 7 * X + 16 * X ^ 2 + 40 * X ^ 3 + 81 * X ^ 4 + 104 * X ^ 5 + 100 * X ^ 6 +
              85 * X ^ 7 + 60 * X ^ 8 + 29 * X ^ 9 + 11 * X ^ 10 + 4 * X ^ 11 + X ^ 12) *
              (1 - X) ^ 4) := by
            rw [OMA.Proof_oeis_a052281_R1_H1.F_mul_denom]
      _ = _ := by ring
  have hcancel : ∀ a b : PowerSeries ℤ, a * (1 - X) ^ 4 = b * (1 - X) ^ 4 → a = b := by
    intro a b hab
    have h4 : (OMA.Proof_oeis_a052281_R1_H1.B 1 0) ^ 4 * (1 - X) ^ 4 = 1 := by
      rw [← mul_pow, hinv, one_pow]
    calc
      a = a * 1 := (mul_one a).symm
      _ = a * ((OMA.Proof_oeis_a052281_R1_H1.B 1 0) ^ 4 * (1 - X) ^ 4) := by rw [h4]
      _ = (a * (1 - X) ^ 4) * (OMA.Proof_oeis_a052281_R1_H1.B 1 0) ^ 4 := by ring
      _ = (b * (1 - X) ^ 4) * (OMA.Proof_oeis_a052281_R1_H1.B 1 0) ^ 4 := by rw [hab]
      _ = b * ((OMA.Proof_oeis_a052281_R1_H1.B 1 0) ^ 4 * (1 - X) ^ 4) := by ring
      _ = b * 1 := by rw [h4]
      _ = b := mul_one b
  exact hcancel _ _ hmul
