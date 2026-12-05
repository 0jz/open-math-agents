import OMAStatements.S_arxiv_2101_01674
import Mathlib

namespace OMAaux210101674

open Finset

theorem parity_sum (h : ℕ → ℂ) (s : ℕ) (hs : s ≤ 1) (n : ℕ) :
    ∑ m ∈ range (2 * n), (if m % 2 = s then h m else 0) = ∑ k ∈ range n, h (2 * k + s) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    have h0 : (2 * n) % 2 = 0 := by omega
    have h1 : (2 * n + 1) % 2 = 1 := by omega
    rw [h0, h1]
    interval_cases s <;> simp

theorem reflect_sum (F : ℕ → ℂ) (p : ℕ) (hp : 1 ≤ p) (h0 : F 0 = 0) (hpp : F p = 0)
    (hsym : ∀ m, 1 ≤ m → m < p → F (2 * p - m) = F m) :
    ∑ m ∈ range (2 * p), F m = 2 * ∑ m ∈ Icc 1 (p - 1), F m := by
  have hIcc : Icc 1 (p - 1) = Ico 1 p := by
    ext x
    simp only [mem_Icc, mem_Ico]
    omega
  rw [hIcc, range_eq_Ico, ← sum_Ico_consecutive F (Nat.zero_le p) (by omega : p ≤ 2 * p),
    sum_eq_sum_Ico_succ_bot (by omega : 0 < p), sum_eq_sum_Ico_succ_bot (by omega : p < 2 * p),
    h0, hpp, zero_add]
  have hrefl := sum_Ico_reflect F 1 (m := p) (n := 2 * p) (by omega)
  have e1 : 2 * p + 1 - p = p + 1 := by omega
  have e2 : 2 * p + 1 - 1 = 2 * p := by omega
  rw [e1, e2] at hrefl
  rw [← hrefl]
  have hc : ∑ j ∈ Ico 1 p, F (2 * p - j) = ∑ j ∈ Ico 1 p, F j := by
    apply sum_congr rfl
    intro m hm
    rw [mem_Ico] at hm
    exact hsym m hm.1 hm.2
  rw [hc]
  ring

theorem zpow_per (ζ : ℂ) (n : ℕ) (hζ : IsPrimitiveRoot ζ n) (hn : n ≠ 0) (x y : ℤ)
    (h : (n : ℤ) ∣ x - y) : ζ ^ x = ζ ^ y := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hn
  have h1 : ζ ^ (x - y) = 1 := (hζ.zpow_eq_one_iff_dvd _).mpr h
  rw [zpow_sub₀ hζ0] at h1
  exact (div_eq_one_iff_eq (zpow_ne_zero _ hζ0)).mp h1

theorem geom (ζ : ℂ) (p : ℕ) (hp : 1 ≤ p) (hζ : IsPrimitiveRoot ζ (2 * p)) (c : ℤ) (s : ℕ) :
    ∑ k ∈ range p, ζ ^ (c * ((2 * k + s : ℕ) : ℤ)) =
      if (p : ℤ) ∣ c then (p : ℂ) * ζ ^ (c * (s : ℤ)) else 0 := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have hterm : ∀ k : ℕ,
      ζ ^ (c * ((2 * k + s : ℕ) : ℤ)) = ζ ^ (c * (s : ℤ)) * (ζ ^ (2 * c)) ^ k := by
    intro k
    rw [← zpow_natCast (ζ ^ (2 * c)) k, ← zpow_mul, ← zpow_add₀ hζ0]
    congr 1
    push_cast
    ring
  simp_rw [hterm]
  rw [← mul_sum]
  have hq : ζ ^ (2 * c) = 1 ↔ (p : ℤ) ∣ c := by
    rw [hζ.zpow_eq_one_iff_dvd]
    push_cast
    exact mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)
  by_cases hc : (p : ℤ) ∣ c
  · rw [if_pos hc, hq.mpr hc]
    simp [mul_comm]
  · rw [if_neg hc]
    have hne : ζ ^ (2 * c) ≠ 1 := fun h => hc (hq.mp h)
    have hpow : (ζ ^ (2 * c)) ^ p = 1 := by
      rw [← zpow_natCast, ← zpow_mul,
        show 2 * c * (p : ℤ) = ((2 * p : ℕ) : ℤ) * c by push_cast; ring, zpow_mul, zpow_natCast,
        hζ.pow_eq_one, one_zpow]
    rw [geom_sum_eq hne, hpow]
    simp

theorem core (ζ : ℂ) (p : ℕ) (hp : 1 ≤ p) (hζ : IsPrimitiveRoot ζ (2 * p)) (a b : ℤ)
    (hab : (2 : ℤ) ∣ a - b) (s : ℕ) (hs : s ≤ 1) :
    2 * ∑ m ∈ Icc 1 (p - 1), (if m % 2 = s then
        (ζ ^ (a * (m : ℤ)) - ζ ^ (b * (m : ℤ)) - ζ ^ (-b * (m : ℤ)) + ζ ^ (-a * (m : ℤ)))
          else 0) =
      (if (p : ℤ) ∣ a then (p : ℂ) * ζ ^ (a * (s : ℤ)) else 0)
        - (if (p : ℤ) ∣ b then (p : ℂ) * ζ ^ (b * (s : ℤ)) else 0)
        - (if (p : ℤ) ∣ -b then (p : ℂ) * ζ ^ (-b * (s : ℤ)) else 0)
        + (if (p : ℤ) ∣ -a then (p : ℂ) * ζ ^ (-a * (s : ℤ)) else 0) := by
  have hn : 2 * p ≠ 0 := by omega
  have hper := zpow_per ζ (2 * p) hζ hn
  rw [← geom ζ p hp hζ a s, ← geom ζ p hp hζ b s, ← geom ζ p hp hζ (-b) s,
    ← geom ζ p hp hζ (-a) s, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  have key := parity_sum (fun m : ℕ => ζ ^ (a * (m : ℤ)) - ζ ^ (b * (m : ℤ))
    - ζ ^ (-b * (m : ℤ)) + ζ ^ (-a * (m : ℤ))) s hs p
  beta_reduce at key
  rw [← key]
  symm
  apply reflect_sum _ p hp
  · simp
  · have e1 : ζ ^ (a * (p : ℤ)) = ζ ^ (b * (p : ℤ)) := by
      apply hper
      obtain ⟨k, hk⟩ := hab
      refine ⟨k, ?_⟩
      push_cast
      linear_combination (p : ℤ) * hk
    have e2 : ζ ^ (-b * (p : ℤ)) = ζ ^ (-a * (p : ℤ)) := by
      apply hper
      obtain ⟨k, hk⟩ := hab
      refine ⟨k, ?_⟩
      push_cast
      linear_combination (p : ℤ) * hk
    simp only [e1, e2]
    split_ifs <;> ring
  · intro m hm1 hmp
    have hmod : (2 * p - m) % 2 = m % 2 := by omega
    have hcast : ((2 * p - m : ℕ) : ℤ) = 2 * (p : ℤ) - m := by omega
    have hneg : ∀ c : ℤ, ζ ^ (c * ((2 * p - m : ℕ) : ℤ)) = ζ ^ (-c * (m : ℤ)) := by
      intro c
      apply hper
      refine ⟨c, ?_⟩
      rw [hcast]
      push_cast
      ring
    simp only [hmod, hneg, neg_neg]
    split_ifs <;> ring

theorem Tsum_formula (p r j l s : ℕ) (hp : 2 ≤ p) (hr : Odd r) (hrp : Nat.Coprime r p)
    (hj1 : 1 ≤ j) (hj : j ≤ p - 1) (hl1 : 1 ≤ l) (hl : l ≤ p - 1) (hs : s ≤ 1) :
    OMA.S_arxiv_2101_01674.Tsum p r j l s =
      (if j + l = p then (-1 : ℂ) ^ s * p else 0) - (if j = l then (p : ℂ) else 0) := by
  have hp0 : (p : ℂ) ≠ 0 := by
    have : p ≠ 0 := by omega
    exact_mod_cast this
  have hcop : Nat.Coprime r (2 * p) := Nat.Coprime.mul_right (Nat.coprime_two_right.mpr hr) hrp
  obtain ⟨ζ, hζdef⟩ : ∃ ζ : ℂ,
      ζ = Complex.exp (2 * Real.pi * Complex.I * ((r : ℂ) / ((2 * p : ℕ) : ℂ))) := ⟨_, rfl⟩
  have hζ : IsPrimitiveRoot ζ (2 * p) := by
    rw [hζdef]
    exact Complex.isPrimitiveRoot_exp_of_coprime r (2 * p) (by omega) hcop
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have hterm : ∀ (c : ℤ) (m : ℕ),
      Complex.exp ((c : ℂ) * m * r * Real.pi / p * Complex.I) = ζ ^ (c * (m : ℤ)) := by
    intro c m
    rw [hζdef, ← Complex.exp_int_mul]
    congr 1
    push_cast
    field_simp
  obtain ⟨a, ha⟩ : ∃ a : ℤ, a = (j : ℤ) + l := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, b = (j : ℤ) - l := ⟨_, rfl⟩
  have hT : OMA.S_arxiv_2101_01674.Tsum p r j l s =
      ∑ m ∈ Finset.Icc 1 (p - 1), (if m % 2 = s then
        (ζ ^ (a * (m : ℤ)) - ζ ^ (b * (m : ℤ)) - ζ ^ (-b * (m : ℤ)) + ζ ^ (-a * (m : ℤ)))
          else 0) := by
    unfold OMA.S_arxiv_2101_01674.Tsum
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro m _
    have e1 : ((j : ℂ) + l) = ((a : ℤ) : ℂ) := by rw [ha]; push_cast; ring
    have e2 : ((j : ℂ) - l) = ((b : ℤ) : ℂ) := by rw [hb]; push_cast; ring
    have e3 : (-(j : ℂ) + l) = ((-b : ℤ) : ℂ) := by rw [hb]; push_cast; ring
    have e4 : (-(j : ℂ) - l) = ((-a : ℤ) : ℂ) := by rw [ha]; push_cast; ring
    rw [e1, e2, e3, e4, hterm, hterm, hterm, hterm]
  have hab : (2 : ℤ) ∣ a - b := ⟨l, by rw [ha, hb]; ring⟩
  have hcore := core ζ p (by omega) hζ a b hab s hs
  rw [← hT] at hcore
  have hda : (p : ℤ) ∣ a ↔ j + l = p := by
    rw [ha]
    constructor
    · intro h
      have h' : p ∣ j + l := by exact_mod_cast h
      exact Nat.eq_of_dvd_of_lt_two_mul (by omega) h' (by omega)
    · intro h
      exact ⟨1, by rw [← h]; push_cast; ring⟩
  have hdna : (p : ℤ) ∣ -a ↔ j + l = p := by rw [dvd_neg]; exact hda
  have hdb : (p : ℤ) ∣ b ↔ j = l := by
    rw [hb]
    constructor
    · intro h
      have h0 : (j : ℤ) - l = 0 := by
        apply Int.eq_zero_of_abs_lt_dvd h
        rw [abs_lt]
        constructor <;> omega
      omega
    · intro h
      rw [h]
      simp
  have hdnb : (p : ℤ) ∣ -b ↔ j = l := by rw [dvd_neg]; exact hdb
  have hζp : ζ ^ (p : ℤ) = -1 := by
    have h1 : ζ ^ p * ζ ^ p = 1 := by
      rw [← pow_add, ← two_mul]
      exact hζ.pow_eq_one
    rcases mul_self_eq_one_iff.mp h1 with h | h
    · exact absurd h (hζ.pow_ne_one_of_pos_of_lt (by omega) (by omega))
    · rw [zpow_natCast]
      exact h
  have hneg1 : ((-1 : ℂ) ^ s)⁻¹ = (-1 : ℂ) ^ s := by
    interval_cases s <;> norm_num
  simp only [hda, hdna, hdb, hdnb] at hcore
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  apply mul_left_cancel₀ h2
  rw [hcore]
  by_cases h1 : j + l = p
  · have ea : a = (p : ℤ) := by
      rw [ha]
      exact_mod_cast h1
    have z1 : ζ ^ (a * (s : ℤ)) = (-1) ^ s := by rw [ea, zpow_mul, hζp, zpow_natCast]
    have z2 : ζ ^ (-a * (s : ℤ)) = (-1) ^ s := by rw [neg_mul, zpow_neg, z1, hneg1]
    by_cases h3 : j = l
    · have eb : b = 0 := by rw [hb, h3]; ring
      simp only [if_pos h1, if_pos h3, z1, z2, eb, neg_zero, zero_mul, zpow_zero]
      ring
    · simp only [if_pos h1, if_neg h3, z1, z2]
      ring
  · by_cases h3 : j = l
    · have eb : b = 0 := by rw [hb, h3]; ring
      simp only [if_neg h1, if_pos h3, eb, neg_zero, zero_mul, zpow_zero]
      ring
    · simp only [if_neg h1, if_neg h3]
      ring

end OMAaux210101674

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_01674.main := by
  intro p r j l s hp hr hrp hj1 hj hl1 hl hs
  have hT := OMAaux210101674.Tsum_formula p r j l s hp hr hrp hj1 hj hl1 hl hs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hpo hjl hodd
    rw [hT, if_neg hjl, sub_zero]
  · intro hpo hjl hev
    have hne : j + l ≠ p := by
      intro h
      rw [h] at hev
      exact (Nat.not_even_iff_odd.mpr hpo) hev
    rw [hT, if_neg hne, if_neg hjl, sub_zero]
  · intro hpo hjl
    have hne : j + l ≠ p := by
      intro h
      rw [Nat.odd_iff] at hpo
      omega
    rw [hT, if_neg hne, if_pos hjl, zero_sub]
  · intro hpe hjl hodd
    have hne : j + l ≠ p := by
      intro h
      rw [h] at hodd
      exact (Nat.not_even_iff_odd.mpr hodd) hpe
    rw [hT, if_neg hne, if_neg hjl, sub_zero]
  · intro hpe hjl hev
    rw [hT, if_neg hjl, sub_zero]
  · intro hpe hjl hs0
    rw [hT, if_pos hjl, hs0]
    split_ifs <;> simp
  · intro hpe hjl hs1
    rw [hT, if_pos hjl, hs1]
    split_ifs <;> ring
