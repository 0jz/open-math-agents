import OMAReductions.R_Erdos396_erdos_396_R3_H2_R4_H3_R2_H2_R2

/-!
# Proof of `Erdos396.erdos_396.R3.H2.R4.H3.R2.H2.R2.H2`

Given `k B : ℕ` with `2 * (k + 1) ≤ B`, let `M = B.factorial ^ 2`, `s = max 1 (48 * B)`,
`d₀ = 2 * s + 1`, `d = 2 * d₀`, and `L = max (2 * M) (2 * B)`.
For any `T ≥ L` and any prime `p > B` with `p ^ d ≤ 2 * M * T`:
1. Since `2 * M ≤ T`, we have `(p ^ d₀) ^ 2 ≤ T ^ 2`, hence `p ^ d₀ ≤ T` and `r := Nat.log p T ≥ d₀`.
2. Since `p` is prime and `B < p`, `Nat.Coprime (p ^ r) M`. For fixed `i ≤ k` and `t < T`,
   putting `n = M * (t + 1) - 1`, the carry-free hypothesis `2 * (n % p ^ j) < p ^ j` for all
   `1 ≤ j < 2 * n + 1` extends to all `j ≥ 1` (since `p ≥ 3`), while `p ∣ n - i` fixes `n % p = i`.
   Thus `(n % p ^ r) / p` has all `r - 1` base-`p` digits `< p / 2` (at most `((p + 1) / 2) ^ (r - 1)`
   choices), and coprimality of `M` and `p ^ r` makes `t ↦ ((n % p ^ r) / p, t / p ^ r)` injective.
   This yields at most `2 * T * (2 / 3) ^ (r - 1) / p` exceptional `t < T` for each `(i, p)`.
3. Grouping primes by `r = Nat.log p T ∈ [d₀, Nat.log 2 T]` and using the elementary Chebyshev
   bound `∑_{Nat.log p T = r} (1 / p) ≤ 4` gives at most `24 * T * (2 / 3) ^ (2 * s) ≤ T / (2 * B) ≤ T / B`
   exceptional `t` per `i ≤ k`, hence `E.card ≤ (k + 1) * (T / B)` overall.
-/

namespace OMA.E396R3H2R4H3R2H2R2H2

open Finset
open scoped Classical

private lemma mem_filter_any {α : Type*} {s : Finset α} {p : α → Prop}
    {inst : DecidablePred p} {a : α} :
    a ∈ @Finset.filter α p inst s ↔ a ∈ s ∧ p a :=
  @Finset.mem_filter α p inst s a

private lemma pow_div_dvd_factorial (p : ℕ) (hp : 0 < p) :
    ∀ X : ℕ, p ^ (X / p) ∣ X.factorial
  | 0 => by simp
  | X + 1 => by
    rw [Nat.factorial_succ]
    by_cases h : p ∣ X + 1
    · have hdiv : (X + 1) / p = X / p + 1 := by
        obtain ⟨q, hq⟩ := h
        have hq0 : 0 < q := by
          rcases Nat.eq_zero_or_pos q with rfl | hpos
          · simp at hq
          · exact hpos
        have hX : X = p * (q - 1) + (p - 1) := by
          have : p * q = p * (q - 1) + p := by
            conv_lhs => rw [show q = (q - 1) + 1 by omega, mul_add, mul_one]
          omega
        have h1 : (X + 1) / p = q := by rw [hq, Nat.mul_div_cancel_left q hp]
        have h2 : X / p = q - 1 := by
          rw [hX, Nat.mul_add_div hp, Nat.div_eq_of_lt (by omega : p - 1 < p), add_zero]
        omega
      rw [hdiv, pow_succ, mul_comm (X + 1)]
      exact mul_dvd_mul (pow_div_dvd_factorial p hp X) h
    · have hdiv : (X + 1) / p = X / p := by
        have hmod : (X + 1) % p ≠ 0 := fun hz => h (Nat.dvd_of_mod_eq_zero hz)
        have hp1 : 1 < p := by
          by_contra hle
          have hp_eq : p = 1 := by omega
          subst hp_eq
          exact h (one_dvd _)
        have hlt : X % p + 1 < p := by
          have h1 : (X + 1) % p = (X % p + 1) % p := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt hp1]
          have h2 : X % p < p := Nat.mod_lt X hp
          by_contra hge
          have heq : X % p + 1 = p := by omega
          rw [heq, Nat.mod_self] at h1
          exact hmod h1
        have hX : X + 1 = p * (X / p) + (X % p + 1) := by
          have := Nat.div_add_mod X p
          omega
        rw [hX, Nat.mul_add_div hp, Nat.div_eq_of_lt hlt, add_zero]
      rw [hdiv]
      exact dvd_mul_of_dvd_right (pow_div_dvd_factorial p hp X) (X + 1)

private lemma prod_dvd_of_natCoprime {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℕ) (m : ℕ)
    (hcop : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Nat.Coprime (f a) (f b))
    (hdvd : ∀ a ∈ s, f a ∣ m) :
    (∏ a ∈ s, f a) ∣ m := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hca : Nat.Coprime (f a) (∏ b ∈ s, f b) :=
      Nat.Coprime.prod_right fun b hb =>
        hcop a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb)
          (fun heq => ha (heq ▸ hb))
    exact hca.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s))
      (ih (fun x hx y hy hxy => hcop x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy)
        (fun x hx => hdvd x (Finset.mem_insert_of_mem hx)))

private lemma sum_log_div_prime_le (X : ℕ) (hX : 1 ≤ X) :
    ∑ p ∈ (Finset.Icc 2 X).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤
      2 * Real.log (X : ℝ) := by
  set P := (Finset.Icc 2 X).filter Nat.Prime
  have hprod_dvd : (∏ p ∈ P, p ^ (X / p)) ∣ X.factorial := by
    refine prod_dvd_of_natCoprime P (fun p => p ^ (X / p)) X.factorial ?_ ?_
    · intro p hp q hq hpq
      have hp' := (Finset.mem_filter.mp hp).2
      have hq' := (Finset.mem_filter.mp hq).2
      exact ((Nat.coprime_primes hp' hq').mpr hpq).pow _ _
    · intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      exact pow_div_dvd_factorial p hp'.pos X
  have hprod_le : ∏ p ∈ P, p ^ (X / p) ≤ X ^ X :=
    (Nat.le_of_dvd (Nat.factorial_pos X) hprod_dvd).trans (Nat.factorial_le_pow X)
  have hprod_pos : (0 : ℝ) < ∏ p ∈ P, (p : ℝ) ^ (X / p) := by
    refine Finset.prod_pos fun p hp => ?_
    have hp' := (Finset.mem_filter.mp hp).2
    have hpr : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp'.pos
    exact pow_pos hpr _
  have hprod_le_real : (∏ p ∈ P, (p : ℝ) ^ (X / p)) ≤ (X : ℝ) ^ X := by
    exact_mod_cast hprod_le
  have hlog_le : Real.log (∏ p ∈ P, (p : ℝ) ^ (X / p)) ≤ Real.log ((X : ℝ) ^ X) :=
    Real.log_le_log hprod_pos hprod_le_real
  have hlog_lhs : Real.log (∏ p ∈ P, (p : ℝ) ^ (X / p)) =
      ∑ p ∈ P, ((X / p : ℕ) : ℝ) * Real.log (p : ℝ) := by
    rw [Real.log_prod]
    · refine Finset.sum_congr rfl fun p _ => Real.log_pow (p : ℝ) (X / p)
    · intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      exact pow_ne_zero _ (by exact_mod_cast hp'.ne_zero)
  rw [hlog_lhs, Real.log_pow] at hlog_le
  have hterm : ∀ p ∈ P, ((X : ℝ) / 2) * (Real.log (p : ℝ) / (p : ℝ)) ≤
      ((X / p : ℕ) : ℝ) * Real.log (p : ℝ) := by
    intro p hp
    have hpI := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hlog_nn : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
    have hdiv_ge1 : 1 ≤ X / p := Nat.div_pos hpI.2 (by omega)
    have hnat_ineq : X ≤ 2 * (X / p) * p := by
      have hdm := Nat.div_add_mod X p
      have hmod := Nat.mod_lt X (by omega : 0 < p)
      nlinarith
    have hrat : (X : ℝ) / (2 * (p : ℝ)) ≤ ((X / p : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have : (X : ℝ) ≤ 2 * ((X / p : ℕ) : ℝ) * (p : ℝ) := by exact_mod_cast hnat_ineq
      linarith
    have heq : ((X : ℝ) / 2) * (Real.log (p : ℝ) / (p : ℝ)) =
        ((X : ℝ) / (2 * (p : ℝ))) * Real.log (p : ℝ) := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hrat hlog_nn
  have hsum_le : ((X : ℝ) / 2) * ∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ) ≤ (X : ℝ) * Real.log (X : ℝ) := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum hterm).trans hlog_le
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  nlinarith

private lemma sum_inv_prime_log_eq_le (T r : ℕ) (hT : 2 ≤ T) (hr : 1 ≤ r) :
    ∑ p ∈ (Finset.Icc 2 T).filter (fun p => p.Prime ∧ Nat.log p T = r), (1 / (p : ℝ)) ≤ 4 := by
  set PL := (Finset.Icc 2 T).filter (fun p => p.Prime ∧ Nat.log p T = r)
  by_cases hne : PL.Nonempty
  · obtain ⟨X, hXmem, hXsup⟩ := Finset.exists_mem_eq_sup PL hne id
    have hXI := Finset.mem_Icc.mp (Finset.mem_filter.mp hXmem).1
    have hXlog : Nat.log X T = r := (Finset.mem_filter.mp hXmem).2.2
    have hXL_le : X ^ r ≤ T := hXlog ▸ Nat.pow_log_le_self X (by omega)
    have hXlog_le : (r : ℝ) * Real.log (X : ℝ) ≤ Real.log (T : ℝ) := by
      have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
      have h1 : Real.log ((X : ℝ) ^ r) ≤ Real.log (T : ℝ) :=
        Real.log_le_log (pow_pos hXpos r) (by exact_mod_cast hXL_le)
      rwa [Real.log_pow] at h1
    have hsub : PL ⊆ (Finset.Icc 2 X).filter Nat.Prime := by
      intro p hp
      have hpI := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
      have hpP := (Finset.mem_filter.mp hp).2.1
      have hle : p ≤ X := by
        simpa [hXsup] using (Finset.le_sup (f := id) hp)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpI.1, hle⟩, hpP⟩
    have hcheb : ∑ p ∈ PL, Real.log (p : ℝ) / (p : ℝ) ≤ 2 * Real.log (X : ℝ) := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_).trans
        (sum_log_div_prime_le X (by omega))
      intro p hp _
      have hpI := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
      have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
      exact div_nonneg hlog_nn (by positivity)
    have hterm : ∀ p ∈ PL, (Real.log (T : ℝ) / ((r : ℝ) + 1)) * (1 / (p : ℝ)) ≤
        Real.log (p : ℝ) / (p : ℝ) := by
      intro p hp
      have hpP := (Finset.mem_filter.mp hp).2.1
      have hplog : Nat.log p T = r := (Finset.mem_filter.mp hp).2.2
      have hlt : T < p ^ (r + 1) := hplog ▸ Nat.lt_pow_succ_log_self hpP.one_lt T
      have hlog_lt : Real.log (T : ℝ) ≤ ((r : ℝ) + 1) * Real.log (p : ℝ) := by
        have h1 : Real.log (T : ℝ) ≤ Real.log ((p : ℝ) ^ (r + 1)) :=
          Real.log_le_log (by positivity) (by exact_mod_cast hlt.le)
        rw [Real.log_pow] at h1
        push_cast at h1
        exact h1
      have hdiv : Real.log (T : ℝ) / ((r : ℝ) + 1) ≤ Real.log (p : ℝ) :=
        (div_le_iff₀ (by positivity)).mpr (by linarith)
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpP.pos
      calc (Real.log (T : ℝ) / ((r : ℝ) + 1)) * (1 / (p : ℝ))
          = (Real.log (T : ℝ) / ((r : ℝ) + 1)) / (p : ℝ) := by ring
        _ ≤ Real.log (p : ℝ) / (p : ℝ) := div_le_div_of_nonneg_right hdiv hp_pos.le
    have hsum_lo : (Real.log (T : ℝ) / ((r : ℝ) + 1)) * ∑ p ∈ PL, (1 / (p : ℝ)) ≤
        2 * Real.log (X : ℝ) := by
      rw [Finset.mul_sum]
      exact (Finset.sum_le_sum hterm).trans hcheb
    have hlogT_pos : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
    have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hX_bound : 2 * Real.log (X : ℝ) ≤ 2 * Real.log (T : ℝ) / (r : ℝ) := by
      rw [le_div_iff₀ hrpos]
      linarith
    have hcomb : (Real.log (T : ℝ) / ((r : ℝ) + 1)) * ∑ p ∈ PL, (1 / (p : ℝ)) ≤
        2 * Real.log (T : ℝ) / (r : ℝ) := hsum_lo.trans hX_bound
    have hfinal : (∑ p ∈ PL, (1 / (p : ℝ))) ≤ 2 * ((r : ℝ) + 1) / (r : ℝ) := by
      have h1 : Real.log (T : ℝ) * (∑ p ∈ PL, (1 / (p : ℝ))) ≤
          Real.log (T : ℝ) * (2 * ((r : ℝ) + 1) / (r : ℝ)) := by
        have hpos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
        have hmul := mul_le_mul_of_nonneg_left hcomb hpos.le
        have hlhs : ((r : ℝ) + 1) * (Real.log (T : ℝ) / ((r : ℝ) + 1) * ∑ p ∈ PL, (1 / (p : ℝ))) =
            Real.log (T : ℝ) * ∑ p ∈ PL, (1 / (p : ℝ)) := by field_simp
        have hrhs : ((r : ℝ) + 1) * (2 * Real.log (T : ℝ) / (r : ℝ)) =
            Real.log (T : ℝ) * (2 * ((r : ℝ) + 1) / (r : ℝ)) := by ring
        linarith
      exact le_of_mul_le_mul_left h1 hlogT_pos
    have hle4 : 2 * ((r : ℝ) + 1) / (r : ℝ) ≤ 4 := by
      rw [div_le_iff₀ hrpos]
      linarith
    exact hfinal.trans hle4
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    norm_num

private lemma digit_mod_pow_eq (p u j r : ℕ) (hp : 0 < p) (hjr : j < r) :
    ((u % p ^ r) / p ^ j) % p = (u / p ^ j) % p := by
  have hdiv_pow : p ^ j * p ∣ p ^ r := by
    have hle : j + 1 ≤ r := hjr
    rw [← pow_succ]
    exact Nat.pow_dvd_pow p hle
  obtain ⟨k, hk⟩ := hdiv_pow
  have hu : u = (u / p ^ r) * p ^ r + u % p ^ r := by
    have := Nat.div_add_mod u (p ^ r)
    linarith
  have hquot : u / p ^ j = (u / p ^ r) * k * p + (u % p ^ r) / p ^ j := by
    have hrew : u = p ^ j * ((u / p ^ r) * k * p) + u % p ^ r := by
      calc u = (u / p ^ r) * (p ^ j * p * k) + u % p ^ r := by rw [← hk]; exact hu
        _ = p ^ j * ((u / p ^ r) * k * p) + u % p ^ r := by ring
    conv_lhs => rw [hrew]
    rw [Nat.mul_add_div (pow_pos hp j)]
  rw [hquot, mul_comm ((u / p ^ r) * k) p, Nat.mul_add_mod]

private lemma card_goodMod_le (p : ℕ) (hp : 2 ≤ p) :
    ∀ r : ℕ, ((Finset.range (p ^ r)).filter (fun w => ∀ j < r, 2 * ((w / p ^ j) % p) < p)).card ≤
      ((p + 1) / 2) ^ r
  | 0 => by
    simp only [pow_zero]
    exact (Finset.card_filter_le _ _).trans (by simp)
  | r + 1 => by
    set S1 := (Finset.range (p ^ (r + 1))).filter (fun w => ∀ j < r + 1, 2 * ((w / p ^ j) % p) < p)
    set S0 := (Finset.range (p ^ r)).filter (fun w => ∀ j < r, 2 * ((w / p ^ j) % p) < p)
    have hcard : S1.card ≤ (S0 ×ˢ Finset.range ((p + 1) / 2)).card := by
      refine Finset.card_le_card_of_injOn (fun w => (w % p ^ r, w / p ^ r)) ?_ ?_
      · intro w hw
        obtain ⟨hwR, hwD⟩ := Finset.mem_filter.mp hw
        have hw_lt : w < p ^ (r + 1) := Finset.mem_range.mp hwR
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
          (Nat.mod_lt w (pow_pos (by omega : 0 < p) r)), ?_⟩, ?_⟩
        · intro j hj
          rw [digit_mod_pow_eq p w j r (by omega) hj]
          exact hwD j (by omega)
        · have hq_lt : w / p ^ r < p := by
            rw [Nat.div_lt_iff_lt_mul (pow_pos (by omega : 0 < p) r)]
            rwa [← pow_succ']
          have htop := hwD r (Nat.lt_succ_self r)
          rw [Nat.mod_eq_of_lt hq_lt] at htop
          dsimp only
          exact Finset.mem_range.mpr (by omega)
      · intro w₁ _ w₂ _ heq
        have h1 : w₁ % p ^ r = w₂ % p ^ r := congrArg Prod.fst heq
        have h2 : w₁ / p ^ r = w₂ / p ^ r := congrArg Prod.snd heq
        rw [← Nat.div_add_mod w₁ (p ^ r), ← Nat.div_add_mod w₂ (p ^ r), h1, h2]
    rw [Finset.card_product, Finset.card_range] at hcard
    rw [pow_succ]
    exact hcard.trans (Nat.mul_le_mul_right _ (card_goodMod_le p hp r))

private lemma lt_three_pow : ∀ m : ℕ, m < 3 ^ m
  | 0 => by decide
  | m + 1 => by
    have ih := lt_three_pow m
    rw [pow_succ]
    omega

private lemma geom_two_thirds_sum_le (a b : ℕ) (ha : 1 ≤ a) :
    ∑ L ∈ Finset.Icc a b, (2 / 3 : ℝ) ^ (L - 1) ≤ 3 * (2 / 3 : ℝ) ^ (a - 1) := by
  induction b with
  | zero =>
    have hempty : Finset.Icc a 0 = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty]
    positivity
  | succ b _ =>
    by_cases hle : a ≤ b + 1
    · have htel : ∀ n : ℕ, a ≤ n →
          ∑ L ∈ Finset.Icc a n, (2 / 3 : ℝ) ^ (L - 1) =
            3 * ((2 / 3 : ℝ) ^ (a - 1) - (2 / 3 : ℝ) ^ n) := by
        intro n
        induction n with
        | zero => intro h; omega
        | succ m ihm =>
          intro h
          by_cases ham : a ≤ m
          · rw [Finset.sum_Icc_succ_top h, ihm ham]
            have hm1 : m + 1 - 1 = m := by omega
            rw [hm1, pow_succ]
            ring
          · have hmeq : a = m + 1 := by omega
            subst hmeq
            rw [Finset.Icc_self, Finset.sum_singleton]
            have hm1 : m + 1 - 1 = m := by omega
            rw [hm1, pow_succ]
            ring
      rw [htel (b + 1) hle]
      have hnn : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ (b + 1) := by positivity
      linarith
    · have hempty : Finset.Icc a (b + 1) = ∅ := Finset.Icc_eq_empty hle
      rw [hempty, Finset.sum_empty]
      positivity

private lemma bad_prog_card_le (B T i p : ℕ) (hB : 2 ≤ B) (hiB : i < B)
    (hp : p.Prime) (hBp : B < p) (hr : 2 ≤ Nat.log p T) :
    let M := B.factorial ^ 2
    (((Finset.range T).filter (fun t =>
      p ∣ (M * (t + 1) - 1) - i ∧
      ∀ j ∈ Finset.Ico 1 (2 * (M * (t + 1) - 1) + 1),
        2 * ((M * (t + 1) - 1) % p ^ j) < p ^ j)).card : ℝ) ≤
      2 * (T : ℝ) * (2 / 3 : ℝ) ^ (Nat.log p T - 1) * (1 / (p : ℝ)) := by
  intro M
  set r := Nat.log p T
  set Bad := (Finset.range T).filter (fun t =>
    p ∣ (M * (t + 1) - 1) - i ∧
    ∀ j ∈ Finset.Ico 1 (2 * (M * (t + 1) - 1) + 1),
      2 * ((M * (t + 1) - 1) % p ^ j) < p ^ j)
  set Good := (Finset.range (p ^ (r - 1))).filter (fun u => ∀ j < r - 1, 2 * ((u / p ^ j) % p) < p)
  have hp2 : 2 ≤ p := hp.two_le
  have hp3 : 3 ≤ p := by omega
  have hp_pos : 0 < p := hp.pos
  have hT_nz : T ≠ 0 := by
    intro h0; subst h0; simp [r] at hr
  have hpowr : p ^ r ≤ T := Nat.pow_log_le_self p hT_nz
  have hB_le_fac : B ≤ B.factorial := Nat.self_le_factorial B
  have hM_ge : B ≤ M := by
    calc B ≤ B.factorial := hB_le_fac
      _ ≤ B.factorial * B.factorial := Nat.le_mul_self _
      _ = M := (sq B.factorial).symm
  have hM_pos : 0 < M := by omega
  have hcop_p_fac : Nat.Coprime p B.factorial :=
    hp.coprime_iff_not_dvd.mpr (fun hd => by
      have := hp.dvd_factorial.mp hd
      omega)
  have hcop_pr_M : Nat.Coprime (p ^ r) M := (hcop_p_fac.pow_right 2).pow_left r
  have hmod_i : ∀ t ∈ Bad, (M * (t + 1) - 1) % p = i := by
    intro t ht
    dsimp only [Bad] at ht
    obtain ⟨_, hdvd, _⟩ := mem_filter_any.mp ht
    set n := M * (t + 1) - 1
    have hni : i ≤ n := by
      have hMt : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
      omega
    obtain ⟨q, hq⟩ := hdvd
    have hn_eq : n = i + p * q := by omega
    rw [hn_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : i < p)]
  have hcard_nat : Bad.card ≤ Good.card * (T / p ^ r + 1) := by
    have hcard_prod : Bad.card ≤ (Good ×ˢ Finset.range (T / p ^ r + 1)).card := by
      refine Finset.card_le_card_of_injOn (fun t => (((M * (t + 1) - 1) % p ^ r) / p, t / p ^ r)) ?_ ?_
      · intro t ht
        have ht' : t ∈ Bad := Finset.mem_coe.mp ht
        dsimp only [Bad] at ht'
        obtain ⟨htT, _, hcarry⟩ := mem_filter_any.mp ht'
        have ht_lt : t < T := Finset.mem_range.mp htT
        set n := M * (t + 1) - 1
        set w := n % p ^ r
        have hall : ∀ j : ℕ, 1 ≤ j → 2 * (n % p ^ j) < p ^ j := by
          intro j hj
          by_cases hlt : j < 2 * n + 1
          · exact hcarry j (Finset.mem_Ico.mpr ⟨hj, hlt⟩)
          · have h1 : 2 * (n % p ^ j) ≤ 2 * n :=
              Nat.mul_le_mul_left 2 (Nat.mod_le n (p ^ j))
            have h2 : 2 * n + 1 < 3 ^ (2 * n + 1) := lt_three_pow (2 * n + 1)
            have h3 : 3 ^ (2 * n + 1) ≤ p ^ (2 * n + 1) := Nat.pow_le_pow_left hp3 _
            have h4 : p ^ (2 * n + 1) ≤ p ^ j := Nat.pow_le_pow_right hp_pos (by omega)
            omega
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, ?_⟩
        · rw [Nat.div_lt_iff_lt_mul hp_pos, ← pow_succ, show r - 1 + 1 = r by omega]
          exact Nat.mod_lt n (pow_pos hp_pos r)
        · intro j hj
          have hdiv_w : (w / p) / p ^ j = w / p ^ (j + 1) := by
            rw [Nat.div_div_eq_div_mul, ← pow_succ']
          rw [hdiv_w, digit_mod_pow_eq p n (j + 1) r hp_pos (by omega)]
          have hdiv_eq : (n % p ^ (j + 2)) / p ^ (j + 1) = (n / p ^ (j + 1)) % p := by
            have h1 := digit_mod_pow_eq p n (j + 1) (j + 2) hp_pos (Nat.lt_succ_self (j + 1))
            have hlt : (n % p ^ (j + 2)) / p ^ (j + 1) < p := by
              rw [Nat.div_lt_iff_lt_mul (pow_pos hp_pos (j + 1)), ← pow_succ']
              exact Nat.mod_lt n (pow_pos hp_pos (j + 2))
            rwa [Nat.mod_eq_of_lt hlt] at h1
          have hle_rem : ((n / p ^ (j + 1)) % p) * p ^ (j + 1) ≤ n % p ^ (j + 2) := by
            rw [← hdiv_eq]
            exact Nat.div_mul_le_self _ _
          have hlt_j2 := hall (j + 2) (by omega)
          rw [show j + 2 = (j + 1) + 1 by omega] at hlt_j2 hle_rem
          rw [pow_succ' p (j + 1)] at hlt_j2 hle_rem
          have hmul : 2 * ((n / p ^ (j + 1)) % p) * p ^ (j + 1) < p * p ^ (j + 1) := by
            calc 2 * ((n / p ^ (j + 1)) % p) * p ^ (j + 1)
                = 2 * (((n / p ^ (j + 1)) % p) * p ^ (j + 1)) := by ring
              _ ≤ 2 * (n % (p * p ^ (j + 1))) := Nat.mul_le_mul_left 2 hle_rem
              _ < p * p ^ (j + 1) := hlt_j2
          exact Nat.lt_of_mul_lt_mul_right hmul
        · dsimp only
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right ht_lt.le))
      · intro t₁ ht₁ t₂ ht₂ heq
        have hfst : ((M * (t₁ + 1) - 1) % p ^ r) / p = ((M * (t₂ + 1) - 1) % p ^ r) / p :=
          congrArg Prod.fst heq
        have hsnd : t₁ / p ^ r = t₂ / p ^ r := congrArg Prod.snd heq
        have hp_dvd_pr : p ∣ p ^ r := dvd_pow_self p (by omega)
        have hmod1 : ((M * (t₁ + 1) - 1) % p ^ r) % p = i := by
          rw [Nat.mod_mod_of_dvd _ hp_dvd_pr]
          exact hmod_i t₁ ht₁
        have hmod2 : ((M * (t₂ + 1) - 1) % p ^ r) % p = i := by
          rw [Nat.mod_mod_of_dvd _ hp_dvd_pr]
          exact hmod_i t₂ ht₂
        have hw_eq : (M * (t₁ + 1) - 1) % p ^ r = (M * (t₂ + 1) - 1) % p ^ r := by
          rw [← Nat.div_add_mod ((M * (t₁ + 1) - 1) % p ^ r) p,
            ← Nat.div_add_mod ((M * (t₂ + 1) - 1) % p ^ r) p, hfst, hmod1, hmod2]
        have hM1 : 1 ≤ M * (t₁ + 1) := Nat.mul_pos hM_pos (Nat.succ_pos t₁)
        have hM2 : 1 ≤ M * (t₂ + 1) := Nat.mul_pos hM_pos (Nat.succ_pos t₂)
        have hmul_mod : M * (t₁ + 1) % p ^ r = M * (t₂ + 1) % p ^ r := by
          have e1 : M * (t₁ + 1) = (M * (t₁ + 1) - 1) + 1 := by omega
          have e2 : M * (t₂ + 1) = (M * (t₂ + 1) - 1) + 1 := by omega
          calc M * (t₁ + 1) % p ^ r
              = ((M * (t₁ + 1) - 1) + 1) % p ^ r := by rw [← e1]
            _ = ((M * (t₁ + 1) - 1) % p ^ r + 1 % p ^ r) % p ^ r := Nat.add_mod _ _ _
            _ = ((M * (t₂ + 1) - 1) % p ^ r + 1 % p ^ r) % p ^ r := by rw [hw_eq]
            _ = ((M * (t₂ + 1) - 1) + 1) % p ^ r := (Nat.add_mod _ _ _).symm
            _ = M * (t₂ + 1) % p ^ r := by rw [← e2]
        have hstep : ∀ a b : ℕ, a ≤ b → a / p ^ r = b / p ^ r →
            M * (a + 1) % p ^ r = M * (b + 1) % p ^ r → a = b := by
          intro a b hab hdiv hmod
          have hsub_dvd : p ^ r ∣ M * (b - a) := by
            have hmodEq : M * (a + 1) ≡ M * (b + 1) [MOD p ^ r] := hmod
            have hleM : M * (a + 1) ≤ M * (b + 1) := Nat.mul_le_mul_left M (by omega)
            have hd := (Nat.modEq_iff_dvd' hleM).mp hmodEq
            have hrew : M * (b + 1) - M * (a + 1) = M * (b - a) := by
              rw [← Nat.mul_sub_left_distrib]
              congr 1; omega
            rwa [hrew] at hd
          have hdvd_ba : p ^ r ∣ b - a := hcop_pr_M.dvd_of_dvd_mul_left hsub_dvd
          have hlt_ba : b - a < p ^ r := by
            have da := Nat.div_add_mod a (p ^ r)
            have db := Nat.div_add_mod b (p ^ r)
            rw [hdiv] at da
            have mb := Nat.mod_lt b (pow_pos hp_pos r)
            calc b - a
                = (p ^ r * (b / p ^ r) + b % p ^ r) - (p ^ r * (b / p ^ r) + a % p ^ r) := by
                    rw [da, db]
              _ = b % p ^ r - a % p ^ r := Nat.add_sub_add_left _ _ _
              _ ≤ b % p ^ r := Nat.sub_le _ _
              _ < p ^ r := mb
          have hzero : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_ba hlt_ba
          omega
        rcases le_total t₁ t₂ with hle | hle
        · exact hstep t₁ t₂ hle hsnd hmul_mod
        · exact (hstep t₂ t₁ hle hsnd.symm hmul_mod.symm).symm
    rwa [Finset.card_product, Finset.card_range] at hcard_prod
  have hgood := card_goodMod_le p hp2 (r - 1)
  have hdiv_ge1 : 1 ≤ T / p ^ r := Nat.div_pos hpowr (pow_pos hp_pos r)
  have hbad_le_nat : Bad.card ≤ ((p + 1) / 2) ^ (r - 1) * (2 * (T / p ^ r)) := by
    calc Bad.card ≤ Good.card * (T / p ^ r + 1) := hcard_nat
      _ ≤ ((p + 1) / 2) ^ (r - 1) * (2 * (T / p ^ r)) :=
        Nat.mul_le_mul hgood (by omega)
  have hratio : (((p + 1) / 2 : ℕ) : ℝ) / (p : ℝ) ≤ 2 / 3 := by
    have hnat : ((p + 1) / 2) * 3 ≤ 2 * p := by omega
    rw [div_le_div_iff₀ (by exact_mod_cast hp_pos) (by norm_num : (0 : ℝ) < 3)]
    exact_mod_cast hnat
  have hdiv_real : ((T / p ^ r : ℕ) : ℝ) ≤ (T : ℝ) / (p : ℝ) ^ r := by
    rw [le_div_iff₀ (by positivity)]
    have : (T / p ^ r) * p ^ r ≤ T := Nat.div_mul_le_self T (p ^ r)
    exact_mod_cast this
  have hcast : (Bad.card : ℝ) ≤ ((((p + 1) / 2 : ℕ) : ℝ) ^ (r - 1)) * (2 * ((T / p ^ r : ℕ) : ℝ)) := by
    exact_mod_cast hbad_le_nat
  have hp_rpos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
  have hpow_split : (p : ℝ) ^ r = (p : ℝ) * (p : ℝ) ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
  calc (Bad.card : ℝ)
      ≤ ((((p + 1) / 2 : ℕ) : ℝ) ^ (r - 1)) * (2 * ((T : ℝ) / (p : ℝ) ^ r)) := by
        refine hcast.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        linarith
    _ = 2 * (T : ℝ) * ((((p + 1) / 2 : ℕ) : ℝ) / (p : ℝ)) ^ (r - 1) * (1 / (p : ℝ)) := by
        rw [div_pow, hpow_split]
        field_simp [hp_rpos.ne']
    _ ≤ 2 * (T : ℝ) * (2 / 3 : ℝ) ^ (r - 1) * (1 / (p : ℝ)) := by
        have hpow_le : ((((p + 1) / 2 : ℕ) : ℝ) / (p : ℝ)) ^ (r - 1) ≤ (2 / 3 : ℝ) ^ (r - 1) :=
          pow_le_pow_left₀ (by positivity) hratio (r - 1)
        have h1 : 2 * (T : ℝ) * ((((p + 1) / 2 : ℕ) : ℝ) / (p : ℝ)) ^ (r - 1) ≤
            2 * (T : ℝ) * (2 / 3 : ℝ) ^ (r - 1) := mul_le_mul_of_nonneg_left hpow_le (by positivity)
        exact mul_le_mul_of_nonneg_right h1 (by positivity)

end OMA.E396R3H2R4H3R2H2R2H2

open OMA.E396R3H2R4H3R2H2R2H2 in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R4_H3_R2_H2_R2.H2 := by
  classical
  intro k B hB
  let M : ℕ := B.factorial ^ 2
  let s : ℕ := max 1 (48 * B)
  let d₀ : ℕ := 2 * s + 1
  let d : ℕ := 2 * d₀
  let L : ℕ := max (2 * M) (2 * B)
  refine ⟨d, L, fun T hT => ?_⟩
  change ∃ E : Finset ℕ, E.card ≤ (k + 1) * (T / B) ∧
    ∀ t < T, ∀ i ≤ k, ∀ p : ℕ, p.Prime → B < p →
      let n := M * (t + 1) - 1
      p ^ d ≤ 2 * M * T → p ∣ n - i →
        (∀ j ∈ Finset.Ico 1 (2 * n + 1), 2 * (n % p ^ j) < p ^ j) → t ∈ E
  have hB2 : 2 ≤ B := by omega
  have hT_ge_2M : 2 * M ≤ T := (le_max_left (2 * M) (2 * B)).trans hT
  have hT_ge_2B : 2 * B ≤ T := (le_max_right (2 * M) (2 * B)).trans hT
  have hT2 : 2 ≤ T := by omega
  let Bad : ℕ → ℕ → Finset ℕ := fun i p =>
    (Finset.range T).filter (fun t =>
      p ∣ (M * (t + 1) - 1) - i ∧
      ∀ j ∈ Finset.Ico 1 (2 * (M * (t + 1) - 1) + 1),
        2 * ((M * (t + 1) - 1) % p ^ j) < p ^ j)
  let Primes := (Finset.Icc 2 T).filter (fun p => p.Prime ∧ B < p ∧ p ^ d₀ ≤ T)
  let E := (Finset.range (k + 1)).biUnion (fun i => Primes.biUnion (Bad i))
  refine ⟨E, ?_, ?_⟩
  · have hE_le : (E.card : ℝ) ≤
        ∑ i ∈ Finset.range (k + 1), ((Primes.biUnion (Bad i)).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    let PL : ℕ → Finset ℕ := fun r =>
      (Finset.Icc 2 T).filter (fun p => p.Prime ∧ Nat.log p T = r)
    have hPrimes_sub : Primes ⊆ (Finset.Icc d₀ (Nat.log 2 T)).biUnion PL := by
      intro p hp
      obtain ⟨hpI, hpP, _, hpd⟩ := Finset.mem_filter.mp hp
      refine Finset.mem_biUnion.mpr ⟨Nat.log p T, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Nat.le_log_of_pow_le hpP.one_lt hpd
      · refine Nat.le_log_of_pow_le (by norm_num : 1 < 2) ?_
        exact (Nat.pow_le_pow_left hpP.two_le _).trans (Nat.pow_log_le_self p (by omega))
      · exact Finset.mem_filter.mpr ⟨hpI, hpP, rfl⟩
    have hi_bound : ∀ i ∈ Finset.range (k + 1),
        ((Primes.biUnion (Bad i)).card : ℝ) ≤ ((T / B : ℕ) : ℝ) := by
      intro i hi
      have hiB : i < B := by have := Finset.mem_range.mp hi; omega
      have hbi_le : ((Primes.biUnion (Bad i)).card : ℝ) ≤
          ∑ p ∈ Primes, ((Bad i p).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      have hPL_disj : Set.PairwiseDisjoint (Finset.Icc d₀ (Nat.log 2 T) : Set ℕ) PL := by
        intro r₁ _ r₂ _ hne
        change Disjoint (PL r₁) (PL r₂)
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact hne ((Finset.mem_filter.mp hp1).2.2.symm.trans (Finset.mem_filter.mp hp2).2.2)
      have hsum_part : ∑ p ∈ Primes, ((Bad i p).card : ℝ) ≤
          ∑ r ∈ Finset.Icc d₀ (Nat.log 2 T), ∑ p ∈ PL r,
            (if B < p then ((Bad i p).card : ℝ) else 0) := by
        have hstep1 : ∑ p ∈ Primes, ((Bad i p).card : ℝ) =
            ∑ p ∈ Primes, (if B < p then ((Bad i p).card : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [if_pos (Finset.mem_filter.mp hp).2.2.1]
        rw [hstep1]
        calc ∑ p ∈ Primes, (if B < p then ((Bad i p).card : ℝ) else 0)
            ≤ ∑ p ∈ (Finset.Icc d₀ (Nat.log 2 T)).biUnion PL,
                (if B < p then ((Bad i p).card : ℝ) else 0) :=
              Finset.sum_le_sum_of_subset_of_nonneg hPrimes_sub (fun _ _ _ => by split_ifs <;> positivity)
          _ = ∑ r ∈ Finset.Icc d₀ (Nat.log 2 T), ∑ p ∈ PL r,
                (if B < p then ((Bad i p).card : ℝ) else 0) :=
              Finset.sum_biUnion hPL_disj
      have hr_bound : ∀ r ∈ Finset.Icc d₀ (Nat.log 2 T),
          ∑ p ∈ PL r, (if B < p then ((Bad i p).card : ℝ) else 0) ≤
            8 * (T : ℝ) * (2 / 3 : ℝ) ^ (r - 1) := by
        intro r hr
        have hrd : d₀ ≤ r := (Finset.mem_Icc.mp hr).1
        have hr2 : 2 ≤ r := by omega
        calc ∑ p ∈ PL r, (if B < p then ((Bad i p).card : ℝ) else 0)
            ≤ ∑ p ∈ PL r, (2 * (T : ℝ) * (2 / 3 : ℝ) ^ (r - 1) * (1 / (p : ℝ))) := by
              refine Finset.sum_le_sum fun p hp => ?_
              obtain ⟨_, hpP, hplog⟩ := Finset.mem_filter.mp hp
              split_ifs with hBp
              · have := bad_prog_card_le B T i p hB2 hiB hpP hBp (hplog.symm ▸ hr2)
                rwa [hplog] at this
              · positivity
          _ = (2 * (T : ℝ) * (2 / 3 : ℝ) ^ (r - 1)) * ∑ p ∈ PL r, (1 / (p : ℝ)) := by
              rw [Finset.mul_sum]
          _ ≤ (2 * (T : ℝ) * (2 / 3 : ℝ) ^ (r - 1)) * 4 := by
              exact mul_le_mul_of_nonneg_left (sum_inv_prime_log_eq_le T r hT2 (by omega))
                (by positivity)
          _ = 8 * (T : ℝ) * (2 / 3 : ℝ) ^ (r - 1) := by ring
      have hbi_bound : ((Primes.biUnion (Bad i)).card : ℝ) ≤
          24 * (T : ℝ) * (2 / 3 : ℝ) ^ (2 * s) := by
        calc ((Primes.biUnion (Bad i)).card : ℝ)
            ≤ ∑ r ∈ Finset.Icc d₀ (Nat.log 2 T), ∑ p ∈ PL r,
                (if B < p then ((Bad i p).card : ℝ) else 0) := hbi_le.trans hsum_part
          _ ≤ ∑ r ∈ Finset.Icc d₀ (Nat.log 2 T), 8 * (T : ℝ) * (2 / 3 : ℝ) ^ (r - 1) :=
              Finset.sum_le_sum hr_bound
          _ = 8 * (T : ℝ) * ∑ r ∈ Finset.Icc d₀ (Nat.log 2 T), (2 / 3 : ℝ) ^ (r - 1) := by
              rw [Finset.mul_sum]
          _ ≤ 8 * (T : ℝ) * (3 * (2 / 3 : ℝ) ^ (d₀ - 1)) :=
              mul_le_mul_of_nonneg_left (geom_two_thirds_sum_le d₀ (Nat.log 2 T) (by omega))
                (by positivity)
          _ = 24 * (T : ℝ) * (2 / 3 : ℝ) ^ (2 * s) := by
              rw [show d₀ - 1 = 2 * s by omega]; ring
      have hpow_nat : 48 * B * 2 ^ (2 * s) ≤ 3 ^ (2 * s) := by
        have hsB : 48 * B ≤ s := le_max_right 1 (48 * B)
        have hs2 : s ≤ 2 ^ s := Nat.lt_two_pow_self.le
        calc 48 * B * 2 ^ (2 * s)
            ≤ s * 2 ^ (2 * s) := Nat.mul_le_mul_right _ hsB
          _ ≤ 2 ^ s * 2 ^ (2 * s) := Nat.mul_le_mul_right _ hs2
          _ = 8 ^ s := by rw [pow_mul, ← mul_pow]; norm_num
          _ ≤ 9 ^ s := Nat.pow_le_pow_left (by norm_num) s
          _ = 3 ^ (2 * s) := by rw [pow_mul]; norm_num
      have hpow_real : (2 * (B : ℝ)) * (24 * (2 / 3 : ℝ) ^ (2 * s)) ≤ 1 := by
        rw [div_pow, show (2 * (B : ℝ)) * (24 * ((2 : ℝ) ^ (2 * s) / (3 : ℝ) ^ (2 * s))) =
          ((48 * B * 2 ^ (2 * s) : ℕ) : ℝ) / ((3 ^ (2 * s) : ℕ) : ℝ) by push_cast; ring]
        rw [div_le_one (by positivity)]
        exact_mod_cast hpow_nat
      have hTB_nat : T ≤ 2 * B * (T / B) := by
        have hdm := Nat.div_add_mod T B
        have hmod := Nat.mod_lt T (by omega : 0 < B)
        have hdiv1 : 1 ≤ T / B := Nat.div_pos (by omega : B ≤ T) (by omega : 0 < B)
        nlinarith
      have hTB_real : (T : ℝ) ≤ (2 * (B : ℝ)) * ((T / B : ℕ) : ℝ) := by exact_mod_cast hTB_nat
      have hBpos : (0 : ℝ) < 2 * (B : ℝ) := by positivity
      have hscaled : (2 * (B : ℝ)) * (24 * (T : ℝ) * (2 / 3 : ℝ) ^ (2 * s)) ≤
          (2 * (B : ℝ)) * ((T / B : ℕ) : ℝ) := by
        calc (2 * (B : ℝ)) * (24 * (T : ℝ) * (2 / 3 : ℝ) ^ (2 * s))
            = (T : ℝ) * ((2 * (B : ℝ)) * (24 * (2 / 3 : ℝ) ^ (2 * s))) := by ring
          _ ≤ (T : ℝ) * 1 := mul_le_mul_of_nonneg_left hpow_real (Nat.cast_nonneg T)
          _ = (T : ℝ) := mul_one _
          _ ≤ (2 * (B : ℝ)) * ((T / B : ℕ) : ℝ) := hTB_real
      exact hbi_bound.trans (le_of_mul_le_mul_left hscaled hBpos)
    have hE_real : (E.card : ℝ) ≤ (((k + 1) * (T / B) : ℕ) : ℝ) := by
      calc (E.card : ℝ)
          ≤ ∑ i ∈ Finset.range (k + 1), ((Primes.biUnion (Bad i)).card : ℝ) := hE_le
        _ ≤ ∑ _i ∈ Finset.range (k + 1), ((T / B : ℕ) : ℝ) := Finset.sum_le_sum hi_bound
        _ = ((k + 1 : ℕ) : ℝ) * ((T / B : ℕ) : ℝ) := by simp
        _ = (((k + 1) * (T / B) : ℕ) : ℝ) := by push_cast; ring
    exact_mod_cast hE_real
  · intro t ht i hi p hp hBp n hpd hdvd hcarry
    have hsq_le : (p ^ d₀) ^ 2 ≤ T ^ 2 := by
      have h1 : (p ^ d₀) ^ 2 = p ^ d := by rw [← pow_mul, mul_comm d₀ 2]
      have h2 : 2 * M * T ≤ T ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right T hT_ge_2M
      calc (p ^ d₀) ^ 2 = p ^ d := h1
        _ ≤ 2 * M * T := hpd
        _ ≤ T ^ 2 := h2
    have hpd₀ : p ^ d₀ ≤ T := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hsq_le
    have hp_le_T : p ≤ T := (le_self_pow₀ hp.one_lt.le (by omega : d₀ ≠ 0)).trans hpd₀
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), ?_⟩
    refine Finset.mem_biUnion.mpr ⟨p, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hp_le_T⟩, hp, hBp, hpd₀⟩
    · dsimp only [Bad]
      exact mem_filter_any.mpr ⟨Finset.mem_range.mpr ht, hdvd, hcarry⟩
