import OMAReductions.R_Erdos396_erdos_396_R2_H2_R5_H2_R3_H1_R2

/-!
# Proof of `Erdos396.erdos_396.R2.H2.R5.H2.R3.H1.R2.H1`

Proves positive density (`A = 40`) of `t ∈ range T` for which every prime `p ∣ M * (t + 1) - 1 - i`
satisfies `p ^ 2 ≤ 2 * (M * (t + 1) - 1)`.

We establish completely elementary two-sided Mertens estimates for `∑_{p ≤ X} (log p) / p`:
- `∏_{p ≤ X} p ≤ 4 ^ X` by strong induction via `(2m + 1).choose m ≤ 4 ^ m`,
- `∑_{p ≤ X} (log p) / p ≤ log X + log 4` from `∏_{p ≤ X} p ^ (X / p) ∣ X! ≤ X ^ X`,
- `log X - 9 ≤ ∑_{p ≤ X} (log p) / p` from `(p - 1) * v_p(X!) ≤ X` and `X log X - X ≤ log (X!)`.

Splitting `(√(M T), T / 2]` at `√(√(M T) * (T / 2))` bounds `∑_{√(M T) < p ≤ T / 2} 1 / p ≤ 9 / 10`
for `T ≥ max (2 ^ 2000) (2 ^ (400 * M))`, while primes `p ∈ (√(M T), M T]` contribute at most
`π(√(M T), M T) ≤ (21 / 1000) * T` boundary hits, leaving at least `T / 40` good `t ∈ [T / 2, T)`.
-/

namespace OMA.E396R2H2R5H2R3H1R2H1

open Finset

private lemma log_two_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  rw [one_div, Real.log_inv] at h
  linarith

private lemma log_four_le_two : Real.log 4 ≤ 2 := by
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  linarith

private lemma prod_dvd_of_natCoprime {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℕ) (n : ℕ)
    (hcop : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Nat.Coprime (f a) (f b))
    (hdvd : ∀ a ∈ s, f a ∣ n) :
    (∏ a ∈ s, f a) ∣ n := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : f a ∣ n := hdvd a (Finset.mem_insert_self a s)
    have h2 : (∏ b ∈ s, f b) ∣ n :=
      ih (fun x hx y hy hxy => hcop x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy)
         (fun x hx => hdvd x (Finset.mem_insert_of_mem hx))
    have hc : Nat.Coprime (f a) (∏ b ∈ s, f b) :=
      Nat.Coprime.prod_right fun b hb =>
        hcop a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb) (fun h => ha (h ▸ hb))
    exact hc.mul_dvd_of_dvd_of_dvd h1 h2

private lemma primorial_le_four_pow :
    ∀ X : ℕ, ∏ p ∈ (Finset.Icc 2 X).filter Nat.Prime, p ≤ 4 ^ X := by
  intro X
  induction X using Nat.strong_induction_on with
  | h X ih =>
    match X with
    | 0 => simp
    | 1 => simp
    | 2 =>
      have hset : (Finset.Icc 2 2).filter Nat.Prime = {2} := by decide
      rw [hset, Finset.prod_singleton]
      norm_num
    | n + 3 =>
      by_cases heven : Even (n + 3)
      · have hnotp : ¬ Nat.Prime (n + 3) := by
          obtain ⟨k, hk⟩ := heven
          intro hp
          have h2dvd : 2 ∣ n + 3 := ⟨k, by omega⟩
          rcases hp.eq_one_or_self_of_dvd 2 h2dvd with h | h <;> omega
        have heq : (Finset.Icc 2 (n + 3)).filter Nat.Prime =
            (Finset.Icc 2 (n + 2)).filter Nat.Prime := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hp⟩
            refine ⟨⟨h1, ?_⟩, hp⟩
            by_contra hgt
            have : p = n + 3 := by omega
            exact hnotp (this ▸ hp)
          · rintro ⟨⟨h1, h2⟩, hp⟩
            exact ⟨⟨h1, by omega⟩, hp⟩
        rw [heq]
        exact (ih (n + 2) (by omega)).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      · set m := (n + 2) / 2
        have hm1 : 1 ≤ m := by omega
        have hodd : n + 3 = 2 * m + 1 := by
          rw [Nat.not_even_iff_odd] at heven
          obtain ⟨k, hk⟩ := heven
          omega
        rw [hodd]
        set P1 := (Finset.Icc 2 (m + 1)).filter Nat.Prime
        set P2 := (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime
        have hunion : (Finset.Icc 2 (2 * m + 1)).filter Nat.Prime = P1 ∪ P2 := by
          ext p
          simp only [P1, P2, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hp⟩
            by_cases hle : p ≤ m + 1
            · exact Or.inl ⟨⟨h1, hle⟩, hp⟩
            · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
          · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩
        have hdisj : Disjoint P1 P2 := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
          have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1
          omega
        rw [hunion, Finset.prod_union hdisj]
        have hP1 : ∏ p ∈ P1, p ≤ 4 ^ (m + 1) := ih (m + 1) (by omega)
        have hP2_dvd : (∏ p ∈ P2, p) ∣ (2 * m + 1).choose m := by
          refine prod_dvd_of_natCoprime P2 id ((2 * m + 1).choose m) ?_ ?_
          · intro p hp q hq hpq
            exact (Nat.coprime_primes (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2).mpr hpq
          · intro p hp
            have hpI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
            have hpP := (Finset.mem_filter.mp hp).2
            have hfac := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m + 1)
            rw [show 2 * m + 1 - m = m + 1 by omega] at hfac
            have hdvd_tot : p ∣ (2 * m + 1).factorial := Nat.dvd_factorial hpP.pos hpI.2
            rw [← hfac] at hdvd_tot
            have hnd1 : ¬ p ∣ m.factorial := by
              rw [hpP.dvd_factorial]; omega
            have hnd2 : ¬ p ∣ (m + 1).factorial := by
              rw [hpP.dvd_factorial]; omega
            have h1 := (hpP.dvd_mul.mp hdvd_tot).resolve_right hnd2
            exact (hpP.dvd_mul.mp h1).resolve_right hnd1
        have hchoose_le : (2 * m + 1).choose m ≤ 4 ^ m := by
          have hsymm : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
            have := Nat.choose_symm (by omega : m ≤ 2 * m + 1)
            rwa [show 2 * m + 1 - m = m + 1 by omega] at this
          have hsum_le : (2 * m + 1).choose m + (2 * m + 1).choose (m + 1) ≤
              ∑ k ∈ Finset.range (2 * m + 2), (2 * m + 1).choose k := by
            have hsub : ({m, m + 1} : Finset ℕ) ⊆ Finset.range (2 * m + 2) := by
              intro k hk
              simp only [Finset.mem_insert, Finset.mem_singleton] at hk
              exact Finset.mem_range.mpr (by omega)
            have h2 := Finset.sum_le_sum_of_subset (f := fun k => (2 * m + 1).choose k) hsub
            rw [Finset.sum_pair (by omega : m ≠ m + 1)] at h2
            exact h2
          rw [Nat.sum_range_choose, hsymm] at hsum_le
          have hpow : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by
            rw [pow_succ, pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num]
            ring
          omega
        have hP2 : ∏ p ∈ P2, p ≤ 4 ^ m :=
          (Nat.le_of_dvd (Nat.choose_pos (by omega)) hP2_dvd).trans hchoose_le
        calc (∏ p ∈ P1, p) * (∏ p ∈ P2, p)
            ≤ 4 ^ (m + 1) * 4 ^ m := Nat.mul_le_mul hP1 hP2
          _ = 4 ^ (2 * m + 1) := by rw [← pow_add]; congr 1; omega

private lemma sum_log_prime_le (X : ℕ) :
    ∑ p ∈ (Finset.Icc 2 X).filter Nat.Prime, Real.log (p : ℝ) ≤ (X : ℝ) * Real.log 4 := by
  set P := (Finset.Icc 2 X).filter Nat.Prime
  have hle_nat : ∏ p ∈ P, p ≤ 4 ^ X := primorial_le_four_pow X
  have hle : (∏ p ∈ P, (p : ℝ)) ≤ (4 : ℝ) ^ X := by
    have h1 : ((∏ p ∈ P, p : ℕ) : ℝ) ≤ ((4 ^ X : ℕ) : ℝ) := Nat.cast_le.mpr hle_nat
    simpa only [Nat.cast_prod, Nat.cast_pow, Nat.cast_ofNat] using h1
  have hpos : (0 : ℝ) < ∏ p ∈ P, (p : ℝ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast (Finset.mem_filter.mp hp).2.pos
  have hlog := Real.log_le_log hpos hle
  rw [Real.log_prod (fun p hp => by exact_mod_cast (Finset.mem_filter.mp hp).2.ne_zero),
    Real.log_pow] at hlog
  exact hlog

private lemma card_primes_Ioc_le (a b : ℕ) (ha : 2 ≤ a) :
    (((Finset.Ioc a b).filter Nat.Prime).card : ℝ) ≤ (b : ℝ) * Real.log 4 / Real.log (a : ℝ) := by
  set S := (Finset.Ioc a b).filter Nat.Prime
  have hsub : S ⊆ (Finset.Icc 2 b).filter Nat.Prime := by
    intro p hp
    obtain ⟨hpI, hpP⟩ := Finset.mem_filter.mp hp
    have := Finset.mem_Ioc.mp hpI
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, this.2⟩, hpP⟩
  have hlog_a : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < a))
  have hsum_lo : (S.card : ℝ) * Real.log (a : ℝ) ≤ ∑ p ∈ S, Real.log (p : ℝ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun p hp => ?_
    have hlt := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
    exact Real.log_le_log (by positivity) (by exact_mod_cast hlt.le)
  have hsum_hi : ∑ p ∈ S, Real.log (p : ℝ) ≤ (b : ℝ) * Real.log 4 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_).trans (sum_log_prime_le b)
    intro p hp _
    have hpI := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
    exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
  rw [le_div_iff₀ hlog_a]
  exact hsum_lo.trans hsum_hi

private lemma pow_div_dvd_factorial (p : ℕ) (hp : 0 < p) :
    ∀ X : ℕ, p ^ (X / p) ∣ X.factorial
  | 0 => by simp
  | X + 1 => by
    rw [Nat.factorial_succ]
    by_cases h : p ∣ X + 1
    · obtain ⟨q, hq⟩ := h
      have hq0 : 0 < q := by
        rcases Nat.eq_zero_or_pos q with rfl | hpos
        · simp at hq
        · exact hpos
      have hX : X = p * (q - 1) + (p - 1) := by
        have : p * q = p * (q - 1) + p := by
          conv_lhs => rw [show q = (q - 1) + 1 by omega]
          rw [mul_add, mul_one]
        omega
      have hdiv : (X + 1) / p = X / p + 1 := by
        have h1 : (X + 1) / p = q := by rw [hq, Nat.mul_div_cancel_left q hp]
        have h2 : X / p = q - 1 := by
          rw [hX, Nat.mul_add_div hp, Nat.div_eq_of_lt (by omega : p - 1 < p), add_zero]
        omega
      rw [hdiv, pow_succ, mul_comm (X + 1)]
      exact mul_dvd_mul (pow_div_dvd_factorial p hp X) ⟨q, hq⟩
    · have hdiv : (X + 1) / p = X / p := by
        have hmod : (X + 1) % p ≠ 0 := fun hz => h (Nat.dvd_of_mod_eq_zero hz)
        have hp1 : 1 < p := by
          rcases eq_or_lt_of_le (by omega : 1 ≤ p) with rfl | hgt
          · exact absurd (one_dvd _) h
          · exact hgt
        have hlt : X % p + 1 < p := by
          have h1 : (X + 1) % p = (X % p + 1) % p := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt hp1]
          have h2 : X % p < p := Nat.mod_lt X hp
          by_contra hge
          have heq : X % p + 1 = p := by omega
          rw [heq, Nat.mod_self] at h1
          exact hmod h1
        have hX : X + 1 = p * (X / p) + (X % p + 1) := by
          have := Nat.div_add_mod X p; omega
        rw [hX, Nat.mul_add_div hp, Nat.div_eq_of_lt hlt, add_zero]
      rw [hdiv]
      exact dvd_mul_of_dvd_right (pow_div_dvd_factorial p hp X) (X + 1)

private lemma sum_log_div_prime_le (X : ℕ) (hX : 1 ≤ X) :
    ∑ p ∈ (Finset.Icc 2 X).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤
      Real.log (X : ℝ) + Real.log 4 := by
  set P := (Finset.Icc 2 X).filter Nat.Prime
  have hprod_dvd : (∏ p ∈ P, p ^ (X / p)) ∣ X.factorial := by
    refine prod_dvd_of_natCoprime P (fun p => p ^ (X / p)) X.factorial ?_ ?_
    · intro p hp q hq hpq
      exact ((Nat.coprime_primes (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2).mpr hpq).pow _ _
    · intro p hp
      exact pow_div_dvd_factorial p (Finset.mem_filter.mp hp).2.pos X
  have hprod_le_nat : ∏ p ∈ P, p ^ (X / p) ≤ X ^ X :=
    (Nat.le_of_dvd (Nat.factorial_pos X) hprod_dvd).trans (Nat.factorial_le_pow X)
  have hprod_le : (∏ p ∈ P, (p : ℝ) ^ (X / p)) ≤ (X : ℝ) ^ X := by
    have h1 : ((∏ p ∈ P, p ^ (X / p) : ℕ) : ℝ) ≤ ((X ^ X : ℕ) : ℝ) := Nat.cast_le.mpr hprod_le_nat
    simpa only [Nat.cast_prod, Nat.cast_pow] using h1
  have hprod_pos : (0 : ℝ) < ∏ p ∈ P, (p : ℝ) ^ (X / p) :=
    Finset.prod_pos fun p hp => pow_pos (by exact_mod_cast (Finset.mem_filter.mp hp).2.pos) _
  have hlog := Real.log_le_log hprod_pos hprod_le
  rw [Real.log_prod (fun p hp => pow_ne_zero _ (by exact_mod_cast (Finset.mem_filter.mp hp).2.ne_zero)),
    Real.log_pow] at hlog
  have hlog_lhs : ∑ p ∈ P, Real.log ((p : ℝ) ^ (X / p)) =
      ∑ p ∈ P, ((X / p : ℕ) : ℝ) * Real.log (p : ℝ) :=
    Finset.sum_congr rfl fun p _ => Real.log_pow (p : ℝ) (X / p)
  rw [hlog_lhs] at hlog
  have hterm : ∀ p ∈ P, ((X : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) ≤
      ((X / p : ℕ) : ℝ) * Real.log (p : ℝ) := by
    intro p hp
    have hpP := (Finset.mem_filter.mp hp).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpP.pos
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpP.one_lt.le)
    have hnat : X ≤ (X / p + 1) * p := by
      have hdm := Nat.div_add_mod X p
      have hmod := Nat.mod_lt X hpP.pos
      nlinarith
    have hrat : (X : ℝ) / (p : ℝ) - 1 ≤ ((X / p : ℕ) : ℝ) := by
      rw [sub_le_iff_le_add, div_le_iff₀ hp_pos]
      have : (X : ℝ) ≤ (((X / p : ℕ) : ℝ) + 1) * (p : ℝ) := by exact_mod_cast hnat
      linarith
    exact mul_le_mul_of_nonneg_right hrat hlog_nn
  have hcomb : (X : ℝ) * (∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ)) -
      (∑ p ∈ P, Real.log (p : ℝ)) ≤ (X : ℝ) * Real.log (X : ℝ) := by
    have heq : (X : ℝ) * (∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ)) - (∑ p ∈ P, Real.log (p : ℝ)) =
        ∑ p ∈ P, ((X : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [heq]
    exact (Finset.sum_le_sum hterm).trans hlog
  have hprim := sum_log_prime_le X
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  nlinarith

private lemma log_factorial_ge (X : ℕ) (hX : 1 ≤ X) :
    (X : ℝ) * Real.log (X : ℝ) - (X : ℝ) ≤ Real.log (X.factorial : ℝ) := by
  induction X, hX using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hstep : Real.log (((k + 1).factorial : ℕ) : ℝ) =
        Real.log ((k : ℝ) + 1) + Real.log (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        Real.log_mul hk1_pos.ne' hfac_pos.ne']
    have hdiff : (k : ℝ) * (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ)) ≤ 1 := by
      rw [← Real.log_div hk1_pos.ne' hk_pos.ne']
      have h1 := Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
      have h2 : ((k : ℝ) + 1) / (k : ℝ) - 1 = 1 / (k : ℝ) := by field_simp; ring
      rw [h2] at h1
      have h3 := mul_le_mul_of_nonneg_left h1 hk_pos.le
      rw [mul_one_div_cancel hk_pos.ne'] at h3
      exact h3
    rw [hstep]
    push_cast
    linarith

private lemma factorization_factorial_rec (p : ℕ) (hp : p.Prime) :
    ∀ X : ℕ, X.factorial.factorization p = X / p + (X / p).factorial.factorization p
  | 0 => by simp
  | X + 1 => by
    rw [Nat.factorial_succ, Nat.factorization_mul (by positivity) (Nat.factorial_ne_zero X),
      Finsupp.add_apply, factorization_factorial_rec p hp X]
    by_cases h : p ∣ X + 1
    · obtain ⟨q, hq⟩ := h
      have hq0 : 0 < q := by
        rcases Nat.eq_zero_or_pos q with rfl | hpos
        · simp at hq
        · exact hpos
      have hp_pos : 0 < p := hp.pos
      have hX : X = p * (q - 1) + (p - 1) := by
        have : p * q = p * (q - 1) + p := by
          conv_lhs => rw [show q = (q - 1) + 1 by omega]
          rw [mul_add, mul_one]
        omega
      have hdiv1 : (X + 1) / p = q := by rw [hq, Nat.mul_div_cancel_left q hp.pos]
      have hdiv0 : X / p = q - 1 := by
        rw [hX, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by omega : p - 1 < p), add_zero]
      have hq_fac : (q.factorial).factorization p =
          q.factorization p + (q - 1).factorial.factorization p := by
        conv_lhs => rw [show q = (q - 1) + 1 by omega, Nat.factorial_succ]
        rw [Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _), Finsupp.add_apply,
          show q - 1 + 1 = q by omega]
      have hpq_fac : (X + 1).factorization p = 1 + q.factorization p := by
        rw [hq, Nat.factorization_mul hp.ne_zero hq0.ne', Finsupp.add_apply,
          hp.factorization_self]
      rw [hdiv1, hdiv0, hq_fac, hpq_fac]
      omega
    · have hdiv : (X + 1) / p = X / p := by
        have hmod : (X + 1) % p ≠ 0 := fun hz => h (Nat.dvd_of_mod_eq_zero hz)
        have hlt : X % p + 1 < p := by
          have h1 : (X + 1) % p = (X % p + 1) % p := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt hp.one_lt]
          have h2 : X % p < p := Nat.mod_lt X hp.pos
          by_contra hge
          have heq : X % p + 1 = p := by omega
          rw [heq, Nat.mod_self] at h1
          exact hmod h1
        have hX : X + 1 = p * (X / p) + (X % p + 1) := by
          have := Nat.div_add_mod X p; omega
        rw [hX, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hlt, add_zero]
      have hzero : (X + 1).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd h
      rw [hdiv, hzero, zero_add]

private lemma mul_factorization_factorial_le (p : ℕ) (hp : p.Prime) :
    ∀ X : ℕ, (p - 1) * X.factorial.factorization p ≤ X := by
  intro X
  induction X using Nat.strong_induction_on with
  | h X ih =>
    by_cases hlt : X < p
    · have hnd : ¬ p ∣ X.factorial := by rw [hp.dvd_factorial]; omega
      rw [Nat.factorization_eq_zero_of_not_dvd hnd, mul_zero]
      exact Nat.zero_le _
    · have hp_pos : 0 < p := hp.pos
      have hdiv_lt : X / p < X := Nat.div_lt_self (by omega) hp.one_lt
      have hih := ih (X / p) hdiv_lt
      rw [factorization_factorial_rec p hp X, mul_add]
      have hmul : (p - 1) * (X / p) + (X / p) = p * (X / p) := by
        have := hp.two_le
        calc (p - 1) * (X / p) + (X / p) = (p - 1 + 1) * (X / p) := by ring
          _ = p * (X / p) := by rw [Nat.sub_add_cancel (by omega)]
      have hdiv_le : p * (X / p) ≤ X := Nat.mul_div_le X p
      omega

private lemma sum_log_div_p_sub_one_le (X : ℕ) :
    ∑ p ∈ (Finset.Icc 2 X).filter Nat.Prime, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 8 := by
  have hsub : (Finset.Icc 2 X).filter Nat.Prime ⊆ Finset.Icc 2 X := Finset.filter_subset _ _
  have hnonneg : ∀ m ∈ Finset.Icc 2 X, 0 ≤ Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) := by
    intro m hm
    have hm2 := (Finset.mem_Icc.mp hm).1
    have hlog : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
    have hden : 0 ≤ (m : ℝ) * ((m : ℝ) - 1) := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      nlinarith
    exact div_nonneg hlog hden
  have h1 : ∑ p ∈ (Finset.Icc 2 X).filter Nat.Prime,
        Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
      ∑ m ∈ Finset.Icc 2 X, Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun m hm _ => hnonneg m hm
  have hterm : ∀ m ∈ Finset.Icc 2 X,
      Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤
        8 * (1 / Real.sqrt ((m : ℝ) - 1) - 1 / Real.sqrt (m : ℝ)) := by
    intro m hm
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    have hs_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
    have hs1_pos : 0 < Real.sqrt ((m : ℝ) - 1) := Real.sqrt_pos.mpr hm1_pos
    have hlog_le : Real.log (m : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := by
      have hsq : Real.log (Real.sqrt (m : ℝ)) ≤ Real.sqrt (m : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos hs_pos
      rw [Real.log_sqrt hm_pos.le] at hsq
      linarith
    have hstep1 : Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤
        4 / ((m : ℝ) * Real.sqrt (m : ℝ)) := by
      rw [div_le_div_iff₀ (mul_pos hm_pos hm1_pos) (mul_pos hm_pos hs_pos)]
      have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
      nlinarith [mul_le_mul_of_nonneg_right hlog_le (mul_pos hm_pos hs_pos).le]
    have hdiff_ge : 1 / (2 * (m : ℝ) * Real.sqrt (m : ℝ)) ≤
        1 / Real.sqrt ((m : ℝ) - 1) - 1 / Real.sqrt (m : ℝ) := by
      have hs_le : Real.sqrt ((m : ℝ) - 1) ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt (by linarith)
      have hsq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
      have hsq1 : Real.sqrt ((m : ℝ) - 1) ^ 2 = (m : ℝ) - 1 := Real.sq_sqrt hm1_pos.le
      have hsub_mul : (Real.sqrt (m : ℝ) - Real.sqrt ((m : ℝ) - 1)) *
          (Real.sqrt (m : ℝ) + Real.sqrt ((m : ℝ) - 1)) = 1 := by nlinarith
      have hsub_ge : 1 ≤ (Real.sqrt (m : ℝ) - Real.sqrt ((m : ℝ) - 1)) * (2 * Real.sqrt (m : ℝ)) := by
        have hsum_le : Real.sqrt (m : ℝ) + Real.sqrt ((m : ℝ) - 1) ≤ 2 * Real.sqrt (m : ℝ) := by linarith
        nlinarith [sub_nonneg.mpr hs_le]
      have hsub_frac : 1 / Real.sqrt ((m : ℝ) - 1) - 1 / Real.sqrt (m : ℝ) =
          (Real.sqrt (m : ℝ) - Real.sqrt ((m : ℝ) - 1)) /
            (Real.sqrt ((m : ℝ) - 1) * Real.sqrt (m : ℝ)) := by
        field_simp [hs1_pos.ne', hs_pos.ne']
      rw [hsub_frac, div_le_div_iff₀ (by positivity) (mul_pos hs1_pos hs_pos)]
      have hprod_le : Real.sqrt ((m : ℝ) - 1) * Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
        calc Real.sqrt ((m : ℝ) - 1) * Real.sqrt (m : ℝ)
            ≤ Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) :=
              mul_le_mul_of_nonneg_right hs_le hs_pos.le
          _ = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
      calc 1 * (Real.sqrt ((m : ℝ) - 1) * Real.sqrt (m : ℝ))
          ≤ (m : ℝ) * 1 := by linarith
        _ ≤ (m : ℝ) * ((Real.sqrt (m : ℝ) - Real.sqrt ((m : ℝ) - 1)) * (2 * Real.sqrt (m : ℝ))) :=
            mul_le_mul_of_nonneg_left hsub_ge hm_pos.le
        _ = (Real.sqrt (m : ℝ) - Real.sqrt ((m : ℝ) - 1)) * (2 * (m : ℝ) * Real.sqrt (m : ℝ)) := by
            ring
    have h4eq : 4 / ((m : ℝ) * Real.sqrt (m : ℝ)) =
        8 * (1 / (2 * (m : ℝ) * Real.sqrt (m : ℝ))) := by
      field_simp [hm_pos.ne', hs_pos.ne']
      ring
    linarith
  have htel : ∀ n : ℕ, ∑ m ∈ Finset.Icc 2 n,
      (1 / Real.sqrt ((m : ℝ) - 1) - 1 / Real.sqrt (m : ℝ)) ≤ 1 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      by_cases hk : 2 ≤ k + 1
      · have hsum_eq : ∀ r : ℕ, 2 ≤ r →
            ∑ m ∈ Finset.Icc 2 r, (1 / Real.sqrt ((m : ℝ) - 1) - 1 / Real.sqrt (m : ℝ)) =
              1 - 1 / Real.sqrt (r : ℝ) := by
          intro r
          induction r with
          | zero => intro h; omega
          | succ j ihj =>
            intro hj
            by_cases hj2 : 2 ≤ j
            · rw [Finset.sum_Icc_succ_top hj, ihj hj2]
              push_cast
              rw [add_sub_cancel_right]
              ring
            · have hjeq : j + 1 = 2 := by omega
              rw [hjeq, Finset.Icc_self, Finset.sum_singleton]
              norm_num
        rw [hsum_eq (k + 1) hk]
        have : 0 ≤ 1 / Real.sqrt ((k + 1 : ℕ) : ℝ) := by positivity
        linarith
      · rw [Finset.Icc_eq_empty hk, Finset.sum_empty]
        norm_num
  have h2 : ∑ m ∈ Finset.Icc 2 X, Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤ 8 := by
    calc ∑ m ∈ Finset.Icc 2 X, Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1))
        ≤ ∑ m ∈ Finset.Icc 2 X, 8 * (1 / Real.sqrt ((m : ℝ) - 1) - 1 / Real.sqrt (m : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = 8 * ∑ m ∈ Finset.Icc 2 X, (1 / Real.sqrt ((m : ℝ) - 1) - 1 / Real.sqrt (m : ℝ)) := by
          rw [← Finset.mul_sum]
      _ ≤ 8 * 1 := mul_le_mul_of_nonneg_left (htel X) (by norm_num)
      _ = 8 := mul_one 8
  exact h1.trans h2

private lemma sum_log_div_prime_ge (X : ℕ) (hX : 1 ≤ X) :
    Real.log (X : ℝ) - 9 ≤
      ∑ p ∈ (Finset.Icc 2 X).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by
  set P := (Finset.Icc 2 X).filter Nat.Prime
  have hfac_eq : (X.factorial : ℝ) =
      ∏ p ∈ X.factorial.primeFactors, (p : ℝ) ^ (X.factorial.factorization p) := by
    exact_mod_cast (Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero X)).symm
  have hlog_fac : Real.log (X.factorial : ℝ) =
      ∑ p ∈ X.factorial.primeFactors, ((X.factorial.factorization p : ℕ) : ℝ) * Real.log (p : ℝ) := by
    rw [hfac_eq, Real.log_prod]
    · refine Finset.sum_congr rfl fun p _ => Real.log_pow (p : ℝ) _
    · intro p hp
      exact pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)
  have hsub : X.factorial.primeFactors ⊆ P := by
    intro p hp
    have hpP := Nat.prime_of_mem_primeFactors hp
    have hpdvd := Nat.dvd_of_mem_primeFactors hp
    have hple : p ≤ X := hpP.dvd_factorial.mp hpdvd
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpP.two_le, hple⟩, hpP⟩
  have hlog_le : Real.log (X.factorial : ℝ) ≤
      (X : ℝ) * (∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ)) +
        (X : ℝ) * (∑ p ∈ P, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [hlog_fac]
    have hsum1 : ∑ p ∈ X.factorial.primeFactors,
          ((X.factorial.factorization p : ℕ) : ℝ) * Real.log (p : ℝ) ≤
        ∑ p ∈ P, ((X.factorial.factorization p : ℕ) : ℝ) * Real.log (p : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => ?_
      have hpP := (Finset.mem_filter.mp hp).2
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hpP.one_lt.le))
    have hsum2 : ∑ p ∈ P, ((X.factorial.factorization p : ℕ) : ℝ) * Real.log (p : ℝ) ≤
        ∑ p ∈ P, ((X : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) +
          (X : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hpP := (Finset.mem_filter.mp hp).2
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpP.pos
      have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpP.two_le
        linarith
      have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpP.one_lt.le)
      have hv : ((X.factorial.factorization p : ℕ) : ℝ) ≤ (X : ℝ) / ((p : ℝ) - 1) := by
        rw [le_div_iff₀ hp1_pos]
        have hnat := mul_factorization_factorial_le p hpP X
        have hcast : (((p - 1 : ℕ) : ℝ)) * ((X.factorial.factorization p : ℕ) : ℝ) ≤ (X : ℝ) := by
          exact_mod_cast hnat
        have hsub_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
          rw [Nat.cast_sub hpP.one_lt.le]; simp
        rw [hsub_cast] at hcast
        linarith
      have hsplit : (X : ℝ) / ((p : ℝ) - 1) * Real.log (p : ℝ) =
          (X : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) +
            (X : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
        field_simp [hp_pos.ne', hp1_pos.ne']
        ring
      rw [← hsplit]
      exact mul_le_mul_of_nonneg_right hv hlog_nn
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum2
    exact hsum1.trans hsum2
  have hge := log_factorial_ge X hX
  have htail := sum_log_div_p_sub_one_le X
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  nlinarith

private lemma sum_inv_primes_Ioc_le (a b : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) :
    ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 / (p : ℝ)) ≤
      (Real.log (b : ℝ) - Real.log (a : ℝ) + 11) / Real.log (a : ℝ) := by
  set S := (Finset.Ioc a b).filter Nat.Prime
  set Pa := (Finset.Icc 2 a).filter Nat.Prime
  set Pb := (Finset.Icc 2 b).filter Nat.Prime
  have hlog_a : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < a))
  have hunion : Pb = Pa ∪ S := by
    ext p
    simp only [Pb, Pa, S, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases hle : p ≤ a
      · exact Or.inl ⟨⟨h1, hle⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
    · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩
  have hdisj : Disjoint Pa S := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
    have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1
    omega
  have hsum_split : ∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ) =
      (∑ p ∈ Pb, Real.log (p : ℝ) / (p : ℝ)) - (∑ p ∈ Pa, Real.log (p : ℝ) / (p : ℝ)) := by
    rw [hunion, Finset.sum_union hdisj]
    ring
  have hhi := sum_log_div_prime_le b (by omega)
  have hlo := sum_log_div_prime_ge a (by omega)
  have h4 := log_four_le_two
  have hbound : ∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ) ≤ Real.log (b : ℝ) - Real.log (a : ℝ) + 11 := by
    linarith
  have hmul_le : Real.log (a : ℝ) * ∑ p ∈ S, (1 / (p : ℝ)) ≤
      ∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hpP := (Finset.mem_filter.mp hp).2
    have hlt := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
    have hle : Real.log (a : ℝ) ≤ Real.log (p : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hlt.le)
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpP.pos
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right hle hp_pos.le
  rw [le_div_iff₀ hlog_a]
  linarith

private lemma card_affine_div_le (i M p a b : ℕ) (hiM : i + 1 < M)
    (hp : p.Prime) (hMp : M < p) (hab : a ≤ b) :
    ((Finset.Ico a b).filter (fun t => p ∣ M * (t + 1) - 1 - i)).card ≤ (b - a) / p + 1 := by
  have hcop : Nat.Coprime p M :=
    hp.coprime_iff_not_dvd.mpr fun hd => by
      have := Nat.le_of_dvd (by omega) hd; omega
  have hinj : ((Finset.Ico a b).filter (fun t => p ∣ M * (t + 1) - 1 - i)).card ≤
      (Finset.range ((b - a) / p + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun t => (t - a) / p) ?_ ?_
    · intro t ht
      have htI := Finset.mem_Ico.mp (Finset.mem_filter.mp ht).1
      have hle : (t - a) / p ≤ (b - a) / p := Nat.div_le_div_right (by omega)
      dsimp only
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
    · intro t1 ht1 t2 ht2 heq
      have h1I := Finset.mem_Ico.mp (Finset.mem_filter.mp ht1).1
      have h2I := Finset.mem_Ico.mp (Finset.mem_filter.mp ht2).1
      have hd1 : p ∣ M * (t1 + 1) - 1 - i := (Finset.mem_filter.mp ht1).2
      have hd2 : p ∣ M * (t2 + 1) - 1 - i := (Finset.mem_filter.mp ht2).2
      wlog hle : t1 ≤ t2 generalizing t1 t2
      · exact (this ht2 ht1 heq.symm h2I h1I hd2 hd1 (by omega)).symm
      have hdiff_lt : t2 - t1 < p := by
        have heq' : (t1 - a) / p = (t2 - a) / p := heq
        have hdm1 := Nat.div_add_mod (t1 - a) p
        have hdm2 := Nat.div_add_mod (t2 - a) p
        rw [heq'] at hdm1
        have hm1 := Nat.mod_lt (t1 - a) hp.pos
        have hm2 := Nat.mod_lt (t2 - a) hp.pos
        omega
      have hsub_eq : (M * (t2 + 1) - 1 - i) - (M * (t1 + 1) - 1 - i) = M * (t2 - t1) := by
        have hge1 : i + 1 ≤ M * (t1 + 1) := by nlinarith
        have hge2 : M * (t1 + 1) ≤ M * (t2 + 1) := Nat.mul_le_mul_left M (by omega)
        have hmul_sub : M * (t2 + 1) - M * (t1 + 1) = M * (t2 - t1) := by
          rw [← Nat.mul_sub_left_distrib, show t2 + 1 - (t1 + 1) = t2 - t1 by omega]
        omega
      have hdvd_diff : p ∣ M * (t2 - t1) := by
        rw [← hsub_eq]
        exact Nat.dvd_sub hd2 hd1
      have hdvd_t : p ∣ t2 - t1 := hcop.dvd_of_dvd_mul_left hdvd_diff
      rcases Nat.eq_zero_or_pos (t2 - t1) with hz | hpos
      · omega
      · have := Nat.le_of_dvd hpos hdvd_t; omega
  rwa [Finset.card_range] at hinj

end OMA.E396R2H2R5H2R3H1R2H1

open OMA.E396R2H2R5H2R3H1R2H1 in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R5_H2_R3_H1_R2.H1 := by
  classical
  intro i
  refine ⟨40, by norm_num, fun M hiM => ?_⟩
  have hM2 : 2 ≤ M := by omega
  refine ⟨max (2 ^ 2000) (2 ^ (400 * M)), fun T hT => ?_⟩
  have hT_pow1 : 2 ^ 2000 ≤ T := (le_max_left _ _).trans hT
  have hT_powM : 2 ^ (400 * M) ≤ T := (le_max_right _ _).trans hT
  have hT_pos : 0 < T := lt_of_lt_of_le (pow_pos (by decide : 0 < 2) 2000) hT_pow1
  have hlogT_ge1000 : (1000 : ℝ) ≤ Real.log (T : ℝ) := by
    have hcast : ((2 : ℝ) ^ 2000) ≤ (T : ℝ) := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hT_pow1
    have h1 : Real.log ((2 : ℝ) ^ 2000) ≤ Real.log (T : ℝ) :=
      Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) 2000) hcast
    rw [Real.log_pow] at h1
    push_cast at h1
    have h2 := log_two_ge_half
    linarith only [h1, h2]
  clear hT hT_pow1
  have hlogT_geM : 200 * (M : ℝ) ≤ Real.log (T : ℝ) := by
    have hcast : ((2 : ℝ) ^ (400 * M)) ≤ (T : ℝ) := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hT_powM
    have h1 : Real.log ((2 : ℝ) ^ (400 * M)) ≤ Real.log (T : ℝ) :=
      Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) (400 * M)) hcast
    rw [Real.log_pow] at h1
    push_cast at h1
    have h2 := log_two_ge_half
    have h3 : 200 * (M : ℝ) ≤ 400 * (M : ℝ) * Real.log 2 := by
      have := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 400 * (M : ℝ) by positivity)
      linarith only [this]
    linarith only [h1, h3]
  have hlogM_le : Real.log (M : ℝ) ≤ (1 / 200 : ℝ) * Real.log (T : ℝ) := by
    have h1 : Real.log (M : ℝ) ≤ (M : ℝ) := by
      have := Real.log_le_sub_one_of_pos (by exact_mod_cast (by omega : 0 < M) : (0 : ℝ) < M)
      linarith
    linarith
  have hM_lt_T : 16 * M ^ 4 < T := by
    have h2m : M < 2 ^ M := Nat.lt_two_pow_self
    have h4 : 16 * M ^ 4 < 2 ^ (4 + 4 * M) := by
      calc 16 * M ^ 4 < 16 * (2 ^ M) ^ 4 :=
            Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h2m (by norm_num)) (by norm_num)
        _ = 2 ^ (4 + 4 * M) := by rw [pow_add, ← pow_mul, mul_comm M 4]; norm_num
    have hle : 2 ^ (4 + 4 * M) ≤ 2 ^ (400 * M) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact lt_of_lt_of_le h4 (hle.trans hT_powM)
  clear hT_powM
  set a0 := Nat.sqrt (M * T)
  set b0 := T - T / 2
  set c0 := Nat.sqrt (a0 * b0)
  have ha0_sq : a0 ^ 2 ≤ M * T := by rw [sq]; exact Nat.sqrt_le (M * T)
  have ha0_succ : M * T < (a0 + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt (M * T)
  have ha0_gt_M : M < a0 := by
    have hsq : (M + 1) ^ 2 ≤ M * T := by
      have h1 : (M + 1) ^ 2 ≤ 4 * M ^ 2 := by
        calc (M + 1) ^ 2 ≤ (2 * M) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ = 4 * M ^ 2 := by ring
      have h2 : 4 * M ^ 2 ≤ M * (16 * M ^ 4) := by
        have hM1 : 1 ≤ M ^ 3 := Nat.one_le_pow 3 M (by omega)
        calc 4 * M ^ 2 = 4 * M ^ 2 * 1 := (mul_one _).symm
          _ ≤ 4 * M ^ 2 * (4 * M ^ 3) := Nat.mul_le_mul_left _ (by omega)
          _ = M * (16 * M ^ 4) := by ring
      exact h1.trans (h2.trans (Nat.mul_le_mul_left M hM_lt_T.le))
    have hle : M + 1 ≤ a0 := Nat.le_sqrt.mpr (by rw [← sq]; exact hsq)
    omega
  have ha0_le_b0 : a0 ≤ b0 := by
    have hb0_ge : T ≤ 2 * b0 := by omega
    have h4M_le_T : 4 * M ≤ T := by
      have hM1 : 1 ≤ M ^ 3 := Nat.one_le_pow 3 M (by omega)
      have h1 : 4 * M ≤ 16 * M ^ 4 := by
        calc 4 * M = 4 * M * 1 := (mul_one _).symm
          _ ≤ 4 * M * (4 * M ^ 3) := Nat.mul_le_mul_left _ (by omega)
          _ = 16 * M ^ 4 := by ring
      exact h1.trans hM_lt_T.le
    have h4sq : 4 * (M * T) ≤ 4 * b0 ^ 2 := by
      calc 4 * (M * T) = (4 * M) * T := by ring
        _ ≤ T * T := Nat.mul_le_mul_right T h4M_le_T
        _ ≤ (2 * b0) * (2 * b0) := Nat.mul_le_mul hb0_ge hb0_ge
        _ = 4 * b0 ^ 2 := by ring
    have hsq : M * T ≤ b0 ^ 2 := Nat.le_of_mul_le_mul_left h4sq (by decide : 0 < 4)
    exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (ha0_sq.trans hsq)
  have hc0_ge_a0 : a0 ≤ c0 := by
    refine Nat.le_sqrt.mpr ?_
    exact Nat.mul_le_mul_left a0 ha0_le_b0
  have hc0_le_b0 : c0 ≤ b0 := by
    have hc0_sq : c0 ^ 2 ≤ a0 * b0 := by rw [sq]; exact Nat.sqrt_le (a0 * b0)
    have hle : c0 ^ 2 ≤ b0 ^ 2 := hc0_sq.trans (by rw [sq]; exact Nat.mul_le_mul_right b0 ha0_le_b0)
    exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hle
  have hT_le_MT : T ≤ M * T := Nat.le_mul_of_pos_left T (by omega)
  -- Partition [T/2, T) into Good and Bad
  set I := Finset.Ico (T / 2) T
  set Good := I.filter (fun t => ∀ p : ℕ, p.Prime → p ∣ M * (t + 1) - 1 - i →
    p * p ≤ 2 * (M * (t + 1) - 1))
  set Bad := I.filter (fun t => ¬ ∀ p : ℕ, p.Prime → p ∣ M * (t + 1) - 1 - i →
    p * p ≤ 2 * (M * (t + 1) - 1))
  have hBad_sub : Bad ⊆ ((Finset.Ioc a0 (M * T)).filter Nat.Prime).biUnion
      (fun p => I.filter (fun t => p ∣ M * (t + 1) - 1 - i)) := by
    intro t ht
    obtain ⟨htI, hnot⟩ := Finset.mem_filter.mp ht
    push Not at hnot
    obtain ⟨p, hp, hpdvd, hpgt⟩ := hnot
    have ht_lo : T / 2 ≤ t := (Finset.mem_Ico.mp htI).1
    have ht_hi : t < T := (Finset.mem_Ico.mp htI).2
    have hMT_lt : M * T < p * p := by
      have hT2t : T ≤ 2 * t + 1 := by omega
      have hMT1 : M * T ≤ M * (2 * t + 1) := Nat.mul_le_mul_left M hT2t
      have hMT2 : M * (2 * t + 1) = 2 * (M * t) + M := by ring
      have hMt1 : M * (t + 1) = M * t + M := by ring
      have : M * T ≤ 2 * (M * (t + 1) - 1) := by omega
      omega
    have ha0_lt_p : a0 < p := by
      by_contra hle
      have : p * p ≤ a0 ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
      omega
    have hp_le_MT : p ≤ M * T := by
      have hMt_ge : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
      have hpos_val : 0 < M * (t + 1) - 1 - i := by omega
      have hle1 : p ≤ M * (t + 1) - 1 - i := Nat.le_of_dvd hpos_val hpdvd
      have hle2 : M * (t + 1) ≤ M * T := Nat.mul_le_mul_left M (by omega)
      omega
    refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨ha0_lt_p, hp_le_MT⟩, hp⟩,
      Finset.mem_filter.mpr ⟨htI, hpdvd⟩⟩
  have hBad_card : (Bad.card : ℝ) ≤
      ∑ p ∈ (Finset.Ioc a0 (M * T)).filter Nat.Prime,
        ((I.filter (fun t => p ∣ M * (t + 1) - 1 - i)).card : ℝ) := by
    have h1 := (Finset.card_le_card hBad_sub).trans Finset.card_biUnion_le
    exact_mod_cast h1
  -- Split primes in (a0, M*T] into (a0, c0], (c0, b0], and (b0, M*T]
  set P1 := (Finset.Ioc a0 c0).filter Nat.Prime
  set P2 := (Finset.Ioc c0 b0).filter Nat.Prime
  set P3 := (Finset.Ioc b0 (M * T)).filter Nat.Prime
  have hP_split : (Finset.Ioc a0 (M * T)).filter Nat.Prime = P1 ∪ (P2 ∪ P3) := by
    ext p
    simp only [P1, P2, P3, Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases hc : p ≤ c0
      · exact Or.inl ⟨⟨h1, hc⟩, hp⟩
      · by_cases hb : p ≤ b0
        · exact Or.inr (Or.inl ⟨⟨by omega, hb⟩, hp⟩)
        · exact Or.inr (Or.inr ⟨⟨by omega, h2⟩, hp⟩)
    · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;>
        exact ⟨⟨by omega, by omega⟩, hp⟩
  have hBad_split : (Bad.card : ℝ) ≤
      ((T - T / 2 : ℕ) : ℝ) * (∑ p ∈ P1, (1 / (p : ℝ)) + ∑ p ∈ P2, (1 / (p : ℝ))) +
        (((Finset.Ioc a0 (M * T)).filter Nat.Prime).card : ℝ) := by
    have hterm : ∀ p ∈ (Finset.Ioc a0 (M * T)).filter Nat.Prime,
        ((I.filter (fun t => p ∣ M * (t + 1) - 1 - i)).card : ℝ) ≤
          (if p ≤ b0 then ((T - T / 2 : ℕ) : ℝ) * (1 / (p : ℝ)) else 0) + 1 := by
      intro p hp
      obtain ⟨hpI, hpP⟩ := Finset.mem_filter.mp hp
      have hp_gt : a0 < p := (Finset.mem_Ioc.mp hpI).1
      have hcard := card_affine_div_le i M p (T / 2) T hiM hpP (by omega) (by omega)
      have hcast : ((I.filter (fun t => p ∣ M * (t + 1) - 1 - i)).card : ℝ) ≤
          (((T - T / 2) / p : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
      split_ifs with hpb
      · have hdiv_le : (((T - T / 2) / p : ℕ) : ℝ) ≤ ((T - T / 2 : ℕ) : ℝ) * (1 / (p : ℝ)) := by
          rw [mul_one_div, le_div_iff₀ (by exact_mod_cast hpP.pos)]
          exact_mod_cast Nat.div_mul_le_self (T - T / 2) p
        linarith
      · have hp_ge : T - T / 2 < p := by omega
        have hzero : (T - T / 2) / p = 0 := Nat.div_eq_of_lt hp_ge
        rw [hzero] at hcast
        simpa using hcast
    have hsum := hBad_card.trans (Finset.sum_le_sum hterm)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
    have hpart : ∑ p ∈ (Finset.Ioc a0 (M * T)).filter Nat.Prime,
        (if p ≤ b0 then ((T - T / 2 : ℕ) : ℝ) * (1 / (p : ℝ)) else 0) =
        ((T - T / 2 : ℕ) : ℝ) * (∑ p ∈ P1, (1 / (p : ℝ)) + ∑ p ∈ P2, (1 / (p : ℝ))) := by
      have hdisj1 : Disjoint P1 (P2 ∪ P3) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp23
        have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp1).1).2
        rcases Finset.mem_union.mp hp23 with hp2 | hp3
        · have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1; omega
        · have h3 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp3).1).1; omega
      have hdisj2 : Disjoint P2 P3 := by
        rw [Finset.disjoint_left]
        intro p hp2 hp3
        have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).2
        have h3 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp3).1).1; omega
      rw [hP_split, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
      have hP1_eq : ∑ p ∈ P1, (if p ≤ b0 then ((T - T / 2 : ℕ) : ℝ) * (1 / (p : ℝ)) else 0) =
          ∑ p ∈ P1, ((T - T / 2 : ℕ) : ℝ) * (1 / (p : ℝ)) := by
        refine Finset.sum_congr rfl fun p hp => if_pos ?_
        have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2; omega
      have hP2_eq : ∑ p ∈ P2, (if p ≤ b0 then ((T - T / 2 : ℕ) : ℝ) * (1 / (p : ℝ)) else 0) =
          ∑ p ∈ P2, ((T - T / 2 : ℕ) : ℝ) * (1 / (p : ℝ)) := by
        refine Finset.sum_congr rfl fun p hp => if_pos (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
      have hP3_eq : ∑ p ∈ P3, (if p ≤ b0 then ((T - T / 2 : ℕ) : ℝ) * (1 / (p : ℝ)) else 0) = 0 := by
        refine Finset.sum_eq_zero fun p hp => if_neg ?_
        have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1; omega
      rw [hP1_eq, hP2_eq, hP3_eq, add_zero, ← Finset.mul_sum, ← Finset.mul_sum, mul_add]
    linarith
  -- Quantitative log estimates for a0, c0, b0:
  have hM_rpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hT_rpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT_pos
  have ha0_rpos : (0 : ℝ) < (a0 : ℝ) := by exact_mod_cast (by omega : 0 < a0)
  have hb0_rpos : (0 : ℝ) < (b0 : ℝ) := by exact_mod_cast (by omega : 0 < b0)
  have hc0_rpos : (0 : ℝ) < (c0 : ℝ) := by exact_mod_cast (by omega : 0 < c0)
  have hlog_a0_lo : (1 / 2 : ℝ) * Real.log (T : ℝ) - 1 ≤ Real.log (a0 : ℝ) := by
    have h1 : (T : ℝ) ≤ (2 * (a0 : ℝ)) ^ 2 := by
      have ha0_pos : 1 ≤ a0 := by omega
      have : T ≤ (2 * a0) ^ 2 := by nlinarith only [hT_le_MT, ha0_succ, ha0_pos]
      exact_mod_cast this
    have hlog := Real.log_le_log hT_rpos h1
    rw [Real.log_pow, Real.log_mul (by norm_num) ha0_rpos.ne'] at hlog
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    norm_num at hlog
    linarith
  have hlog_a0_hi : Real.log (a0 : ℝ) ≤ (505 / 1000 : ℝ) * Real.log (T : ℝ) := by
    have h1 : ((a0 : ℝ) ^ 2) ≤ (M : ℝ) * (T : ℝ) := by exact_mod_cast ha0_sq
    have hlog := Real.log_le_log (pow_pos ha0_rpos 2) h1
    rw [Real.log_pow, Real.log_mul hM_rpos.ne' hT_rpos.ne'] at hlog
    norm_num at hlog
    linarith
  have hlog_b0_hi : Real.log (b0 : ℝ) ≤ Real.log (T : ℝ) :=
    Real.log_le_log hb0_rpos (by exact_mod_cast (by omega : b0 ≤ T))
  have hlog_b0_lo : Real.log (T : ℝ) - 2 ≤ Real.log (b0 : ℝ) := by
    have h1 : (T : ℝ) ≤ 4 * (b0 : ℝ) := by exact_mod_cast (by omega : T ≤ 4 * b0)
    have hlog := Real.log_le_log hT_rpos h1
    rw [Real.log_mul (by norm_num) hb0_rpos.ne'] at hlog
    have h4 := log_four_le_two
    linarith
  have hlog_c0_hi : Real.log (c0 : ℝ) ≤ (753 / 1000 : ℝ) * Real.log (T : ℝ) := by
    have h1 : (c0 : ℝ) ^ 2 ≤ (a0 : ℝ) * (b0 : ℝ) := by
      exact_mod_cast (show c0 ^ 2 ≤ a0 * b0 by rw [sq]; exact Nat.sqrt_le (a0 * b0))
    have hlog := Real.log_le_log (pow_pos hc0_rpos 2) h1
    rw [Real.log_pow, Real.log_mul ha0_rpos.ne' hb0_rpos.ne'] at hlog
    norm_num at hlog
    linarith
  have hlog_c0_lo : (3 / 4 : ℝ) * Real.log (T : ℝ) - 3 ≤ Real.log (c0 : ℝ) := by
    have h1 : (a0 : ℝ) * (b0 : ℝ) ≤ (2 * (c0 : ℝ)) ^ 2 := by
      have : a0 * b0 ≤ (2 * c0) ^ 2 := by
        have hlt := Nat.lt_succ_sqrt (a0 * b0)
        have hc1 : 1 ≤ c0 := by omega
        nlinarith only [hlt, hc1]
      exact_mod_cast this
    have hlog := Real.log_le_log (mul_pos ha0_rpos hb0_rpos) h1
    rw [Real.log_mul ha0_rpos.ne' hb0_rpos.ne',
      Real.log_pow, Real.log_mul (by norm_num) hc0_rpos.ne'] at hlog
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    norm_num at hlog
    linarith
  have hP1_bound : ∑ p ∈ P1, (1 / (p : ℝ)) ≤ 54 / 100 := by
    have h := sum_inv_primes_Ioc_le a0 c0 (by omega) hc0_ge_a0
    have hlog_a0_pos : 0 < Real.log (a0 : ℝ) := by linarith
    have hnum : (Real.log (c0 : ℝ) - Real.log (a0 : ℝ) + 11) / Real.log (a0 : ℝ) ≤ 54 / 100 := by
      rw [div_le_iff₀ hlog_a0_pos]
      linarith
    exact h.trans hnum
  have hP2_bound : ∑ p ∈ P2, (1 / (p : ℝ)) ≤ 36 / 100 := by
    have h := sum_inv_primes_Ioc_le c0 b0 (by omega) hc0_le_b0
    have hlog_c0_pos : 0 < Real.log (c0 : ℝ) := by linarith
    have hnum : (Real.log (b0 : ℝ) - Real.log (c0 : ℝ) + 11) / Real.log (c0 : ℝ) ≤ 36 / 100 := by
      rw [div_le_iff₀ hlog_c0_pos]
      linarith
    exact h.trans hnum
  have hpi_bound : (((Finset.Ioc a0 (M * T)).filter Nat.Prime).card : ℝ) ≤ (21 / 1000 : ℝ) * (T : ℝ) := by
    have h := card_primes_Ioc_le a0 (M * T) (by omega)
    have hlog_a0_pos : 0 < Real.log (a0 : ℝ) := by linarith
    have h4 := log_four_le_two
    have hden : 99 * (M : ℝ) ≤ Real.log (a0 : ℝ) := by linarith
    have hstep : ((M * T : ℕ) : ℝ) * Real.log 4 / Real.log (a0 : ℝ) ≤ (21 / 1000 : ℝ) * (T : ℝ) := by
      rw [div_le_iff₀ hlog_a0_pos, Nat.cast_mul]
      calc (M : ℝ) * (T : ℝ) * Real.log 4
          ≤ (M : ℝ) * (T : ℝ) * 2 := mul_le_mul_of_nonneg_left h4 (by positivity)
        _ ≤ (21 / 1000 : ℝ) * (T : ℝ) * (99 * (M : ℝ)) := by
            have hMT_nn : (0 : ℝ) ≤ (M : ℝ) * (T : ℝ) := by positivity
            nlinarith only [hMT_nn]
        _ ≤ (21 / 1000 : ℝ) * (T : ℝ) * Real.log (a0 : ℝ) :=
            mul_le_mul_of_nonneg_left hden (by positivity)
    exact h.trans hstep
  have hGood_I : Good.card + Bad.card = T - T / 2 := by
    have h1 := Finset.sum_filter_add_sum_filter_not I
      (fun t => ∀ p : ℕ, p.Prime → p ∣ M * (t + 1) - 1 - i → p * p ≤ 2 * (M * (t + 1) - 1))
      (fun _ => (1 : ℕ))
    simpa [Good, Bad, I, Nat.card_Ico] using h1
  have hGood_sub : Good ⊆ (Finset.range T).filter (fun t =>
      ∀ p : ℕ, p.Prime → p ∣ M * (t + 1) - 1 - i → p * p ≤ 2 * (M * (t + 1) - 1)) := by
    intro t ht
    obtain ⟨htI, hcond⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Finset.mem_Ico.mp htI).2, hcond⟩
  have hGood_le : (Good.card : ℝ) ≤
      (((Finset.range T).filter (fun t =>
        ∀ p : ℕ, p.Prime → p ∣ M * (t + 1) - 1 - i → p * p ≤ 2 * (M * (t + 1) - 1))).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hGood_sub
  have hI_half : (T : ℝ) / 2 ≤ ((T - T / 2 : ℕ) : ℝ) := by
    have : T ≤ 2 * (T - T / 2) := by omega
    have hcast : (T : ℝ) ≤ 2 * ((T - T / 2 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hGood_cast : (Good.card : ℝ) + (Bad.card : ℝ) = ((T - T / 2 : ℕ) : ℝ) := by
    exact_mod_cast hGood_I
  have hfinal_real : (T : ℝ) ≤ 40 * (((Finset.range T).filter (fun t =>
      ∀ p : ℕ, p.Prime → p ∣ M * (t + 1) - 1 - i → p * p ≤ 2 * (M * (t + 1) - 1))).card : ℝ) := by
    have hbad_le : (Bad.card : ℝ) ≤
        ((T - T / 2 : ℕ) : ℝ) * (90 / 100 : ℝ) + (21 / 1000 : ℝ) * (T : ℝ) := by
      have hnn : (0 : ℝ) ≤ ((T - T / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith only [hBad_split, hP1_bound, hP2_bound, hpi_bound, hnn]
    linarith
  exact_mod_cast hfinal_real
