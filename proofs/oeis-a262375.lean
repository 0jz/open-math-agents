import OMAStatements.S_oeis_a262375
import Mathlib

namespace OMA.S_oeis_a262375

private def powMod4 (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel + 1, e =>
    if e = 0 then 1 % m
    else
      let h := powMod4 a m fuel (e / 4)
      let h2 := (h * h) % m
      let h4 := (h2 * h2) % m
      let r := e % 4
      if r = 0 then h4
      else if r = 1 then (h4 * a) % m
      else if r = 2 then (h4 * ((a * a) % m)) % m
      else (h4 * (((a * a) % m * a) % m)) % m

private lemma powMod4_eq (a m : ℕ) :
    ∀ fuel e : ℕ, e < 4 ^ fuel → powMod4 a m fuel e = a ^ e % m
  | 0, e, he => by
    have he0 : e = 0 := by omega
    subst he0
    simp [powMod4]
  | fuel + 1, e, he => by
    unfold powMod4
    by_cases he0 : e = 0
    · subst he0; simp
    · rw [if_neg he0]
      have hdiv : e / 4 < 4 ^ fuel := by
        have : 4 ^ (fuel + 1) = 4 * 4 ^ fuel := by rw [pow_succ]; ring
        omega
      have ih := powMod4_eq a m fuel (e / 4) hdiv
      dsimp only
      rw [ih]
      have hsq2 : ((a ^ (e / 4) % m) * (a ^ (e / 4) % m)) % m = a ^ (2 * (e / 4)) % m := by
        rw [← Nat.mul_mod, ← pow_add, two_mul]
      have hsq4 : (((a ^ (e / 4) % m * (a ^ (e / 4) % m)) % m) *
          ((a ^ (e / 4) % m * (a ^ (e / 4) % m)) % m)) % m = a ^ (4 * (e / 4)) % m := by
        rw [hsq2, ← Nat.mul_mod, ← pow_add]
        congr 2; ring
      rw [hsq4]
      by_cases hr0 : e % 4 = 0
      · rw [if_pos hr0]
        have heq : 4 * (e / 4) = e := by omega
        rw [heq]
      · rw [if_neg hr0]
        by_cases hr1 : e % 4 = 1
        · rw [if_pos hr1, Nat.mod_mul_mod, ← pow_succ]
          have heq : 4 * (e / 4) + 1 = e := by omega
          rw [heq]
        · rw [if_neg hr1]
          by_cases hr2 : e % 4 = 2
          · rw [if_pos hr2, ← Nat.mul_mod, ← sq, ← pow_add]
            have heq : 4 * (e / 4) + 2 = e := by omega
            rw [heq]
          · rw [if_neg hr2]
            have hr3 : e % 4 = 3 := by omega
            have ha3 : ((a * a) % m * a) % m = a ^ 3 % m := by
              rw [Nat.mod_mul_mod]
              congr 1; ring
            rw [ha3, ← Nat.mul_mod, ← pow_add]
            have heq : 4 * (e / 4) + 3 = e := by omega
            rw [heq]

private def powModBig (a m e : ℕ) : ℕ :=
  let b := powMod4 a m 14 (2 ^ 26)
  (powMod4 b m 14 (e / 2 ^ 26) * powMod4 a m 14 (e % 2 ^ 26)) % m

private lemma powModBig_eq (a m e : ℕ) (he : e < 2 ^ 52) :
    powModBig a m e = a ^ e % m := by
  unfold powModBig
  have h1 : 2 ^ 26 < 4 ^ 14 := by norm_num
  have h2 : e / 2 ^ 26 < 4 ^ 14 := by
    have : 2 ^ 52 = 2 ^ 26 * 2 ^ 26 := by norm_num
    have : 2 ^ 26 < 4 ^ 14 := by norm_num
    omega
  have h3 : e % 2 ^ 26 < 4 ^ 14 := by
    have : e % 2 ^ 26 < 2 ^ 26 := Nat.mod_lt e (by norm_num)
    omega
  dsimp only
  rw [powMod4_eq a m 14 (2 ^ 26) h1,
    powMod4_eq (a ^ 2 ^ 26 % m) m 14 (e / 2 ^ 26) h2,
    powMod4_eq a m 14 (e % 2 ^ 26) h3]
  have hpow : (a ^ 2 ^ 26 % m) ^ (e / 2 ^ 26) % m = (a ^ 2 ^ 26) ^ (e / 2 ^ 26) % m :=
    (Nat.pow_mod _ _ _).symm
  rw [hpow, ← Nat.mul_mod, ← pow_mul, ← pow_add]
  have hdiv : 2 ^ 26 * (e / 2 ^ 26) + e % 2 ^ 26 = e := Nat.div_add_mod e (2 ^ 26)
  rw [hdiv]

private lemma zmod_pow_eq_one_of_powMod {p a e : ℕ} (hp : 1 < p) (he : e < 2 ^ 52)
    (h : powModBig a p e = 1) : ((a : ZMod p) ^ e) = 1 := by
  have : NeZero p := ⟨by omega⟩
  rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff']
  rw [← powModBig_eq a p e he, h, Nat.mod_eq_of_lt hp]

private lemma zmod_pow_ne_one_of_powMod {p a e : ℕ} (hp : 1 < p) (he : e < 2 ^ 52)
    (h : powModBig a p e ≠ 1) : ((a : ZMod p) ^ e) ≠ 1 := by
  have : NeZero p := ⟨by omega⟩
  intro heq
  rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff'] at heq
  rw [← powModBig_eq a p e he, Nat.mod_eq_of_lt hp] at heq
  exact h heq

private lemma prime_p25 : Nat.Prime 61651424911 := by
  have hp1 : 1 < 61651424911 := by norm_num
  have h9181 : Nat.Prime 9181 := by norm_num
  have h223837 : Nat.Prime 223837 := by norm_num
  refine lucas_primality 61651424911 (3 : ZMod 61651424911)
    (zmod_pow_eq_one_of_powMod hp1 (by norm_num) (by decide)) ?_
  intro q hq hqdvd
  have hfac : 61651424911 - 1 = 2 * 3 * 5 * 9181 * 223837 := by norm_num
  rw [hfac] at hqdvd
  have hmem : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 9181 ∨ q = 223837 := by
    rcases hq.dvd_mul.mp hqdvd with h1 | h2
    · rcases hq.dvd_mul.mp h1 with h1 | h3
      · rcases hq.dvd_mul.mp h1 with h1 | h4
        · rcases hq.dvd_mul.mp h1 with h5 | h6
          · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h5)
          · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h6))
        · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_five).mp h4)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq h9181).mp h3))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq h223837).mp h2))))
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · exact zmod_pow_ne_one_of_powMod hp1 (by norm_num) (by decide)
  · exact zmod_pow_ne_one_of_powMod hp1 (by norm_num) (by decide)
  · exact zmod_pow_ne_one_of_powMod hp1 (by norm_num) (by decide)
  · exact zmod_pow_ne_one_of_powMod hp1 (by norm_num) (by decide)
  · exact zmod_pow_ne_one_of_powMod hp1 (by norm_num) (by decide)

private lemma prime_q25 : Nat.Prime 1006381284177809 := by
  have hq1 : 1 < 1006381284177809 := by norm_num
  have h7 : Nat.Prime 7 := by norm_num
  have h11 : Nat.Prime 11 := by norm_num
  have h47 : Nat.Prime 47 := by norm_num
  have h157 : Nat.Prime 157 := by norm_num
  have h8219 : Nat.Prime 8219 := by norm_num
  have h13469 : Nat.Prime 13469 := by norm_num
  refine lucas_primality 1006381284177809 (3 : ZMod 1006381284177809)
    (zmod_pow_eq_one_of_powMod hq1 (by norm_num) (by decide)) ?_
  intro q hq hqdvd
  have hfac : 1006381284177809 - 1 = 2 ^ 4 * 7 * 11 * 47 * 157 * 8219 * 13469 := by norm_num
  rw [hfac] at hqdvd
  have hmem : q = 2 ∨ q = 7 ∨ q = 11 ∨ q = 47 ∨ q = 157 ∨ q = 8219 ∨ q = 13469 := by
    rcases hq.dvd_mul.mp hqdvd with h1 | h2
    · rcases hq.dvd_mul.mp h1 with h1 | h3
      · rcases hq.dvd_mul.mp h1 with h1 | h4
        · rcases hq.dvd_mul.mp h1 with h1 | h5
          · rcases hq.dvd_mul.mp h1 with h1 | h6
            · rcases hq.dvd_mul.mp h1 with h7' | h8'
              · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
                  (hq.dvd_of_dvd_pow h7'))
              · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq h7).mp h8'))
            · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq h11).mp h6)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq h47).mp h5))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ((Nat.prime_dvd_prime_iff_eq hq h157).mp h4)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ((Nat.prime_dvd_prime_iff_eq hq h8219).mp h3))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ((Nat.prime_dvd_prime_iff_eq hq h13469).mp h2))))))
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact zmod_pow_ne_one_of_powMod hq1 (by norm_num) (by decide)
  · exact zmod_pow_ne_one_of_powMod hq1 (by norm_num) (by decide)
  · exact zmod_pow_ne_one_of_powMod hq1 (by norm_num) (by decide)
  · exact zmod_pow_ne_one_of_powMod hq1 (by norm_num) (by decide)
  · exact zmod_pow_ne_one_of_powMod hq1 (by norm_num) (by decide)
  · exact zmod_pow_ne_one_of_powMod hq1 (by norm_num) (by decide)
  · exact zmod_pow_ne_one_of_powMod hq1 (by norm_num) (by decide)

private lemma value_25_eq : value 25 = 61651424911 * 1006381284177809 := by
  unfold value
  decide

private lemma term_25_eq : term 25 = 61651424911 := by
  unfold term
  rw [value_25_eq]
  have hle : (61651424911 * 1006381284177809).minFac ≤ 61651424911 :=
    Nat.minFac_le_of_dvd (by norm_num) (dvd_mul_right _ _)
  have hge : 61651424911 ≤ (61651424911 * 1006381284177809).minFac := by
    have hmpr : (61651424911 * 1006381284177809).minFac.Prime :=
      Nat.minFac_prime (by norm_num)
    have hmdvd : (61651424911 * 1006381284177809).minFac ∣ 61651424911 * 1006381284177809 :=
      Nat.minFac_dvd _
    rcases hmpr.dvd_mul.mp hmdvd with h1 | h2
    · have := (Nat.prime_dvd_prime_iff_eq hmpr prime_p25).mp h1
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hmpr prime_q25).mp h2
      omega
  omega

private lemma term_lt_25_le (k : ℕ) (hk : k < 25) : term k ≤ 61651424911 := by
  by_cases h11 : k ≤ 11
  · have hfact : k.factorial ≤ (11 : ℕ).factorial := Nat.factorial_le h11
    have hval_pos : 0 < value k := by
      unfold value
      have := Nat.factorial_pos k
      omega
    have hval_le : value k ≤ 4 * (11 : ℕ).factorial - 1 := by
      unfold value; omega
    have hmf : term k ≤ value k := Nat.minFac_le hval_pos
    have h11v : 4 * (11 : ℕ).factorial - 1 ≤ 61651424911 := by decide
    omega
  · have hcases : k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨
        k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 := by omega
    have hdvd_le : ∀ d : ℕ, 2 ≤ d → d ≤ 61651424911 → d ∣ value k → term k ≤ 61651424911 :=
      fun d hd2 hdle hdvd => le_trans (Nat.minFac_le_of_dvd hd2 hdvd) hdle
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hdvd_le 73 (by norm_num) (by norm_num) (by unfold value; decide)
    · exact hdvd_le 47 (by norm_num) (by norm_num) (by unfold value; decide)
    · exact hdvd_le 61 (by norm_num) (by norm_num) (by unfold value; decide)
    · exact hdvd_le 4993 (by norm_num) (by norm_num) (by unfold value; decide)
    · exact hdvd_le 43 (by norm_num) (by norm_num) (by unfold value; decide)
    · exact hdvd_le 455999 (by norm_num) (by norm_num) (by unfold value; decide)
    · exact hdvd_le 409 (by norm_num) (by norm_num) (by unfold value; decide)
    · exact hdvd_le 1562713 (by norm_num) (by norm_num) (by unfold value; decide)
    · exact hdvd_le 1249 (by norm_num) (by norm_num) (by unfold value; decide)
    · exact hdvd_le 59 (by norm_num) (by norm_num) (by unfold value; decide)
    · exact hdvd_le 50207 (by norm_num) (by norm_num) (by unfold value; decide)
    · exact hdvd_le 29 (by norm_num) (by norm_num) (by unfold value; decide)
    · exact hdvd_le 71 (by norm_num) (by norm_num) (by unfold value; decide)

private lemma not_prime_value_25 : ¬ (value 25).Prime := by
  rw [value_25_eq]
  intro hpr
  rcases hpr.eq_one_or_self_of_dvd 61651424911 (dvd_mul_right _ _) with h | h <;> omega

end OMA.S_oeis_a262375

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a262375.main) := by
  intro hmain
  have h25 := (hmain 25).mp (fun k hk => by
    rw [OMA.S_oeis_a262375.term_25_eq]
    exact OMA.S_oeis_a262375.term_lt_25_le k hk)
  exact OMA.S_oeis_a262375.not_prime_value_25 h25
