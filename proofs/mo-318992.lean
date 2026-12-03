import OMAStatements.S_mo_318992

namespace OMA.X_mo_318992
open Finset

/-- one prime-power factor: `k + 1 ≤ M p^{kε}` with `M = 1 + 2/ε`, and `≤ p^{kε}` once `p^ε ≥ 2`. -/
lemma fac_le (ε : ℝ) (hε : 0 < ε) (p k : ℕ) (hp : 2 ≤ p) :
    ((k : ℝ) + 1) ≤ (1 + 2 / ε) * ((p : ℝ) ^ ε) ^ k := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) ^ ε := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ p)) hε.le
  have h1 : (1 : ℝ) ≤ ((p : ℝ) ^ ε) ^ k := one_le_pow₀ hp1
  have h2 : (2 : ℝ) ^ ε ≤ (p : ℝ) ^ ε :=
    Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp) hε.le
  have h3 : ((2 : ℝ) ^ ε) ^ k = Real.exp (k * ε * Real.log 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Real.rpow_def_of_pos (by norm_num)]
    ring_nf
  have hl : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have h4 : (k : ℝ) * ε / 2 ≤ ((p : ℝ) ^ ε) ^ k := by
    calc (k : ℝ) * ε / 2 ≤ k * ε * Real.log 2 + 1 := by
          have : 0 ≤ (k : ℝ) * ε := by positivity
          nlinarith
      _ ≤ Real.exp (k * ε * Real.log 2) := by linarith [Real.add_one_le_exp (k * ε * Real.log 2)]
      _ = ((2 : ℝ) ^ ε) ^ k := h3.symm
      _ ≤ ((p : ℝ) ^ ε) ^ k := pow_le_pow_left₀ (by positivity) h2 k
  have h5 : (k : ℝ) ≤ 2 / ε * ((p : ℝ) ^ ε) ^ k := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hε]; nlinarith
  nlinarith

lemma fac_le' (ε : ℝ) (hε : 0 < ε) (p k : ℕ) (hp : 2 ^ (1 / ε) ≤ (p : ℝ)) :
    ((k : ℝ) + 1) ≤ ((p : ℝ) ^ ε) ^ k := by
  have h2 : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
    calc (2 : ℝ) = (2 ^ (1 / ε)) ^ ε := by
          rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one]
      _ ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) hp hε.le
  calc ((k : ℝ) + 1) ≤ 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self
    _ ≤ ((p : ℝ) ^ ε) ^ k := pow_le_pow_left₀ (by norm_num) h2 k

/-- The divisor bound `τ(n) ≤ C_ε n^ε`. -/
lemma tau_le (ε : ℝ) (hε : 0 < ε) : ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, n ≠ 0 →
    (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  set M : ℝ := 1 + 2 / ε
  set P : ℕ := ⌈(2 : ℝ) ^ (1 / ε)⌉₊
  have hM : 1 ≤ M := by have : 0 ≤ 2 / ε := by positivity
                        linarith
  refine ⟨M ^ P, one_le_pow₀ hM, fun n hn => ?_⟩
  rw [Nat.card_divisors hn]
  have hn' : ((n : ℝ)) ^ ε = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ (n.factorization p) := by
    have e : (n : ℝ) = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p)) := by
      exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn)
    rw [e]
    rw [← Real.finsetProd_rpow n.primeFactors (fun p => (p : ℝ) ^ n.factorization p) (fun i _ => by positivity)]
    refine prod_congr rfl fun p _ => ?_
    rw [Real.rpow_pow_comm (by positivity)]
  rw [hn']
  have key : ∀ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) ≤
      (if p < P then M else 1) * ((p : ℝ) ^ ε) ^ (n.factorization p) := by
    intro p hp
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    push_cast
    split_ifs with h
    · exact fac_le ε hε p _ hp2
    · rw [one_mul]; apply fac_le' ε hε
      have : (P : ℝ) ≤ p := by exact_mod_cast not_lt.mp h
      exact (Nat.le_ceil _).trans this
  push_cast
  calc ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1)
      ≤ ∏ p ∈ n.primeFactors, ((if p < P then M else 1) * ((p : ℝ) ^ ε) ^ (n.factorization p)) := by
        apply prod_le_prod (fun i _ => by positivity)
        intro p hp; have := key p hp; push_cast at this; exact this
    _ = (∏ p ∈ n.primeFactors, (if p < P then M else 1)) *
          ∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ (n.factorization p) := prod_mul_distrib
    _ ≤ M ^ P * ∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ (n.factorization p) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [prod_ite, prod_const_one, mul_one, prod_const]
        apply pow_le_pow_right₀ hM
        calc (n.primeFactors.filter (· < P)).card ≤ (range P).card := by
              apply card_le_card; intro x hx; simp at hx ⊢; exact hx.2
          _ = P := card_range P

lemma reindex (N c : ℕ) (hc : 1 ≤ c) (G : ℕ → ℝ) (hG : ∀ n, N < n → G n = 0) :
    ∑ r ∈ Icc 1 N, G (c * r) = ∑ n ∈ (Icc 1 N).filter (c ∣ ·), G n := by
  apply sum_bij_ne_zero (fun r _ _ => c * r)
  · intro r hr hne
    simp only [mem_filter, mem_Icc] at hr ⊢
    refine ⟨⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩, dvd_mul_right c r⟩
    by_contra h; exact hne (hG _ (by omega))
  · intro r₁ _ _ r₂ _ _ h
    exact Nat.eq_of_mul_eq_mul_left (by omega) h
  · intro n hn hne
    simp only [mem_filter, mem_Icc] at hn
    obtain ⟨⟨h1, h2⟩, k, rfl⟩ := hn
    have hk : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; simp at h1
      · exact h
    refine ⟨k, ?_, ?_, rfl⟩
    · simp only [mem_Icc]; refine ⟨hk, ?_⟩; nlinarith
    · exact hne
  · intro r _ _; rfl

lemma swap (N : ℕ) (g G : ℕ → ℝ) (hG : ∀ n, N < n → G n = 0) :
    ∑ c ∈ Icc 1 N, g c * ∑ r ∈ Icc 1 N, G (c * r) =
      ∑ n ∈ Icc 1 N, G n * ∑ c ∈ n.divisors, g c := by
  have h1 : ∀ c ∈ Icc 1 N, g c * ∑ r ∈ Icc 1 N, G (c * r) =
      ∑ n ∈ (Icc 1 N).filter (c ∣ ·), g c * G n := by
    intro c hc
    rw [reindex N c (mem_Icc.mp hc).1 G hG, mul_sum]
  rw [sum_congr rfl h1]
  simp_rw [mul_sum]
  rw [sum_comm' (t' := Icc 1 N) (s' := fun n => n.divisors)]
  · refine sum_congr rfl fun n _ => sum_congr rfl fun c _ => by ring
  · intro c n
    simp only [mem_Icc, mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩; exact ⟨⟨h5, by omega⟩, h3, h4⟩
    · rintro ⟨⟨h5, h6⟩, h3, h4⟩
      have := Nat.le_of_dvd (by omega) h5
      have : 1 ≤ c := Nat.pos_of_dvd_of_pos h5 (by omega)
      exact ⟨⟨this, by omega⟩, ⟨h3, h4⟩, h5⟩

lemma coef_sum (A B E C₁ : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hE : 0 ≤ E) (c : ℕ) (hc : 1 ≤ c)
    (hC : (c.divisors.card : ℝ) ≤ C₁ * (c : ℝ) ^ (1 / 2 : ℝ)) :
    ∑ m ∈ c.divisors, (A / Real.sqrt ((c : ℝ) * m) + B * m / ((c : ℝ) * Real.sqrt c) + E) ≤
      (A + B) * C₁ + E * c.divisors.card := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hs : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc'
  have hterm : ∀ m ∈ c.divisors,
      A / Real.sqrt ((c : ℝ) * m) + B * m / ((c : ℝ) * Real.sqrt c) + E ≤
        (A + B) / Real.sqrt c + E := by
    intro m hm
    have hmc : m ∣ c := Nat.dvd_of_mem_divisors hm
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.pos_of_dvd_of_pos hmc hc
    have hmc' : (m : ℝ) ≤ c := by exact_mod_cast Nat.le_of_dvd hc hmc
    have h1 : A / Real.sqrt ((c : ℝ) * m) ≤ A / Real.sqrt c := by
      apply div_le_div_of_nonneg_left hA hs
      apply Real.sqrt_le_sqrt; nlinarith
    have h2 : B * m / ((c : ℝ) * Real.sqrt c) ≤ B / Real.sqrt c := by
      rw [div_le_div_iff₀ (by positivity) hs]
      have : B * m ≤ B * c := mul_le_mul_of_nonneg_left hmc' hB
      nlinarith
    rw [add_div]; linarith
  calc _ ≤ ∑ m ∈ c.divisors, ((A + B) / Real.sqrt c + E) := sum_le_sum hterm
    _ = (A + B) * ((c.divisors.card : ℝ) / Real.sqrt c) + E * c.divisors.card := by
        rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ (A + B) * C₁ + E * c.divisors.card := by
        have h : (c.divisors.card : ℝ) / Real.sqrt c ≤ C₁ := by
          rw [div_le_iff₀ hs, Real.sqrt_eq_rpow]; exact hC
        have hAB : 0 ≤ A + B := by linarith
        nlinarith

end OMA.X_mo_318992

open OMA.X_mo_318992 ArithmeticFunction Finset in
theorem OMA.solution : type_of% @OMA.S_mo_318992.main := by
  intro ε hε
  obtain ⟨C₁, hC₁, hτ₁⟩ := tau_le (1 / 2) (by norm_num)
  obtain ⟨Cε, hCε, hτε⟩ := tau_le ε hε
  refine ⟨C₁ + Cε, ?_⟩
  intro R T α V A B E hA hB hE hα hV
  set N := 2 * R with hN
  set G : ℕ → ℝ := fun n => ∑ s ∈ T, ‖α n s‖ ^ 2 with hGdef
  have hG0 : ∀ n, ¬ (R ≤ n ∧ n ≤ N) → G n = 0 := by
    intro n hn
    apply sum_eq_zero; intro s _
    by_cases h : α n s = 0
    · simp [h]
    · exact absurd (hα n s h) hn
  have hGN : ∀ n, N < n → G n = 0 := fun n hn => hG0 n (by omega)
  have hGnn : ∀ n, 0 ≤ G n := fun n => sum_nonneg fun s _ => by positivity
  set g : ℕ → ℝ := fun c => (A + B) * C₁ + E * c.divisors.card with hgdef
  -- step a and b
  have hb : ∀ c ∈ Icc 1 N, ∑ m ∈ c.divisors, ‖V c m‖ ≤ g c * ∑ r ∈ Icc 1 N, G (c * r) := by
    intro c hc
    have hc1 := (mem_Icc.mp hc).1
    have hW : 0 ≤ ∑ r ∈ Icc 1 N, G (c * r) := sum_nonneg fun r _ => hGnn _
    calc ∑ m ∈ c.divisors, ‖V c m‖
        ≤ ∑ m ∈ c.divisors, (A / Real.sqrt ((c : ℝ) * m) + B * m / ((c : ℝ) * Real.sqrt c) + E) *
            ∑ r ∈ Icc 1 N, G (c * r) := sum_le_sum fun m hm => hV c hc m hm
      _ = (∑ m ∈ c.divisors, (A / Real.sqrt ((c : ℝ) * m) + B * m / ((c : ℝ) * Real.sqrt c) + E)) *
            ∑ r ∈ Icc 1 N, G (c * r) := (sum_mul _ _ _).symm
      _ ≤ g c * ∑ r ∈ Icc 1 N, G (c * r) := by
          apply mul_le_mul_of_nonneg_right _ hW
          exact coef_sum A B E C₁ hA hB hE c hc1 (hτ₁ c (by omega))
  have ha : ‖∑ c ∈ Icc 1 N, ∑ m ∈ c.divisors, (moebius m : ℂ) * V c m‖ ≤
      ∑ c ∈ Icc 1 N, ∑ m ∈ c.divisors, ‖V c m‖ := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun c _ => (norm_sum_le _ _).trans
      (sum_le_sum fun m _ => ?_))
    rw [norm_mul]
    have hμ : ‖(moebius m : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]; exact_mod_cast abs_moebius_le_one
    have := norm_nonneg (V c m)
    nlinarith
  -- step d
  have hd : ∀ n ∈ Icc 1 N, ∑ c ∈ n.divisors, g c ≤
      (n.divisors.card : ℝ) * ((C₁ + Cε) * (A + B + E * (2 * R : ℝ) ^ ε)) := by
    intro n hn
    obtain ⟨hn1, hnN⟩ := mem_Icc.mp hn
    have hτc : ∀ c ∈ n.divisors, (c.divisors.card : ℝ) ≤ n.divisors.card := by
      intro c hc
      exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd (by omega) (Nat.dvd_of_mem_divisors hc))
    have hnε : (n : ℝ) ^ ε ≤ (2 * R : ℝ) ^ ε := by
      apply Real.rpow_le_rpow (by positivity) _ hε.le
      have : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
      simpa [hN] using this
    have hτn := hτε n (by omega)
    have hpow : 0 ≤ (2 * R : ℝ) ^ ε := by positivity
    have hτ0 : (0 : ℝ) ≤ n.divisors.card := by positivity
    calc ∑ c ∈ n.divisors, g c
        ≤ ∑ c ∈ n.divisors, ((A + B) * C₁ + E * n.divisors.card) :=
          sum_le_sum fun c hc => by
            simp only [hgdef]; have := hτc c hc; nlinarith
      _ = (n.divisors.card : ℝ) * ((A + B) * C₁ + E * n.divisors.card) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (n.divisors.card : ℝ) * ((C₁ + Cε) * (A + B + E * (2 * R : ℝ) ^ ε)) := by
          apply mul_le_mul_of_nonneg_left _ hτ0
          have e1 : E * (n.divisors.card : ℝ) ≤ E * (Cε * (2 * R : ℝ) ^ ε) :=
            mul_le_mul_of_nonneg_left (hτn.trans (mul_le_mul_of_nonneg_left hnε (by linarith))) hE
          have e2 : (A + B) * C₁ ≤ (A + B) * (C₁ + Cε) := by
            apply mul_le_mul_of_nonneg_left _ (by linarith); linarith
          have e3 : E * (Cε * (2 * R : ℝ) ^ ε) ≤ E * ((C₁ + Cε) * (2 * R : ℝ) ^ ε) := by
            apply mul_le_mul_of_nonneg_left _ hE
            apply mul_le_mul_of_nonneg_right _ hpow; linarith
          nlinarith
  calc _ ≤ ∑ c ∈ Icc 1 N, ∑ m ∈ c.divisors, ‖V c m‖ := ha
    _ ≤ ∑ c ∈ Icc 1 N, g c * ∑ r ∈ Icc 1 N, G (c * r) := sum_le_sum hb
    _ = ∑ n ∈ Icc 1 N, G n * ∑ c ∈ n.divisors, g c := swap N g G hGN
    _ ≤ ∑ n ∈ Icc 1 N, G n * ((n.divisors.card : ℝ) * ((C₁ + Cε) * (A + B + E * (2 * R : ℝ) ^ ε))) :=
        sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (hd n hn) (hGnn n)
    _ = (C₁ + Cε) * (A + B + E * (2 * R : ℝ) ^ ε) * ∑ n ∈ Icc 1 N, (n.divisors.card : ℝ) * G n := by
        rw [mul_sum]; refine sum_congr rfl fun n _ => by ring
    _ = (C₁ + Cε) * (A + B + E * (2 * R : ℝ) ^ ε) *
          ∑ r ∈ Icc R (2 * R), ∑ s ∈ T, (r.divisors.card : ℝ) * ‖α r s‖ ^ 2 := by
        congr 1
        simp_rw [← mul_sum]
        have hz : ∀ n, (n.divisors.card : ℝ) * G n ≠ 0 → 1 ≤ n ∧ R ≤ n ∧ n ≤ N := by
          intro n hne
          have h1 : G n ≠ 0 := right_ne_zero_of_mul hne
          have h2 : (n.divisors.card : ℝ) ≠ 0 := left_ne_zero_of_mul hne
          have : n ≠ 0 := by rintro rfl; simp at h2
          by_contra h
          exact h1 (hG0 n (by omega))
        rw [← sum_subset (s₁ := (Icc 1 N).filter (fun n => R ≤ n)) (filter_subset _ _)
          (fun n hn hn' => by
            by_contra hne; have := hz n hne; simp at hn'; omega)]
        refine sum_subset (fun n hn => ?_) (fun n hn hn' => ?_)
        · simp only [mem_filter, mem_Icc] at hn ⊢; omega
        · by_contra hne; have := hz n hne; simp at hn'; simp [mem_Icc] at hn; omega
