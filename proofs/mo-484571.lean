import OMAStatements.S_mo_484571
import Mathlib

namespace OMA.S_mo_484571

private def powMod (a m : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | k + 1 => (a * powMod a m k) % m

private lemma powMod_eq (a m : ℕ) : ∀ k : ℕ, powMod a m k = a ^ k % m := by
  intro k
  induction k with
  | zero => simp [powMod]
  | succ k ih =>
    simp only [powMod, ih, pow_succ', Nat.mul_mod, Nat.mod_mod]

private def sumPowMod (m e : ℕ) : ℕ :=
  ((List.range 24).map fun n => powMod (n + 1) m e).sum % m

private lemma sumPowMod_eq (m e : ℕ) :
    sumPowMod m e = (∑ n ∈ Finset.Icc (1 : ℕ) 24, n ^ e) % m := by
  have hIcc : Finset.Icc (1 : ℕ) 24 = ((List.range 24).map (· + 1)).toFinset := by decide
  have hnodup : ((List.range 24).map (· + 1)).Nodup := by decide
  rw [hIcc, List.sum_toFinset _ hnodup, List.map_map, sumPowMod]
  have hlist : ∀ l : List ℕ, (l.map fun n => powMod (n + 1) m e).sum % m =
      (l.map fun n => (n + 1) ^ e).sum % m := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Nat.add_mod, powMod_eq,
        Nat.mod_mod, ih, ← Nat.add_mod]
  simpa [Function.comp_def] using hlist (List.range 24)

private lemma prime_sq_pow_periodic {q per : ℕ} (hq : q.Prime) (hphi : Nat.totient (q ^ 2) = 2 * per)
    (n : ℕ) : n ^ (2 * per + 2) % q ^ 2 = n ^ 2 % q ^ 2 := by
  by_cases hd : q ∣ n
  · obtain ⟨c, rfl⟩ := hd
    have h1 : q ^ 2 ∣ (q * c) ^ 2 := ⟨c ^ 2, by ring⟩
    have h2 : q ^ 2 ∣ (q * c) ^ (2 * per + 2) := by
      rw [pow_add]
      exact dvd_mul_of_dvd_right h1 _
    rw [Nat.mod_eq_zero_of_dvd h2, Nat.mod_eq_zero_of_dvd h1]
  · have hcop1 : Nat.Coprime n q := (hq.coprime_iff_not_dvd.2 hd).symm
    have hcop2 : Nat.Coprime n (q ^ 2) := hcop1.pow_right 2
    have heuler : n ^ (2 * per) ≡ 1 [MOD q ^ 2] := by
      rw [← hphi]
      exact Nat.ModEq.pow_totient hcop2
    have hmul : n ^ (2 * per) * n ^ 2 ≡ 1 * n ^ 2 [MOD q ^ 2] := heuler.mul_right (n ^ 2)
    simpa [pow_add, one_mul, Nat.ModEq] using hmul

private lemma pow_mod_periodic {m per n : ℕ} (hper : n ^ (2 * per + 2) % m = n ^ 2 % m) :
    ∀ k : ℕ, 1 ≤ k → n ^ (2 * (k + per)) % m = n ^ (2 * k) % m := by
  intro k hk
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  have heq : 2 * (1 + r + per) = (2 * per + 2) + 2 * r := by ring
  have heq2 : 2 * (1 + r) = 2 + 2 * r := by ring
  rw [heq, heq2, pow_add n (2 * per + 2), pow_add n 2, Nat.mul_mod, hper, ← Nat.mul_mod]

private lemma pow_mod_add_mul {m per n : ℕ} (hper : n ^ (2 * per + 2) % m = n ^ 2 % m) :
    ∀ r q : ℕ, 1 ≤ r → n ^ (2 * (r + per * q)) % m = n ^ (2 * r) % m := by
  intro r q hr
  induction q with
  | zero => simp
  | succ q ih =>
    have hrew : r + per * (q + 1) = (r + per * q) + per := by ring
    rw [hrew, pow_mod_periodic hper _ (by omega)]
    exact ih

private lemma sum_mod_reduce {m per : ℕ}
    (hall : ∀ n : ℕ, n ^ (2 * per + 2) % m = n ^ 2 % m)
    {p : ℕ} (hp : 1 ≤ p) :
    (∑ n ∈ Finset.Icc (1 : ℕ) 24, n ^ (2 * p)) % m =
      (∑ n ∈ Finset.Icc (1 : ℕ) 24, n ^ (2 * ((p - 1) % per + 1))) % m := by
  have hdiv : p = (p - 1) % per + 1 + per * ((p - 1) / per) := by
    have := Nat.mod_add_div (p - 1) per
    omega
  rw [Finset.sum_nat_mod, Eq.comm, Finset.sum_nat_mod, Eq.comm]
  refine congrArg (· % m) (Finset.sum_congr rfl fun n _ => ?_)
  conv_lhs => rw [hdiv]
  exact pow_mod_add_mul (hall n) ((p - 1) % per + 1) ((p - 1) / per) (by omega)

private lemma mod4_base : sumPowMod 4 2 = 0 := by decide

private lemma mod25_base :
    (List.range 10).all (fun k =>
      if (k + 1) % 2 == 1 then sumPowMod 25 (2 * (k + 1)) == 0 else true) = true := by
  decide

private lemma mod49_base_a1 :
    (List.range 6).all (fun k =>
      if (k + 1) % 3 != 0 then sumPowMod 49 (2 * (k + 1)) == 0 else true) = true := by
  decide

private lemma mod49_base_a2 :
    (List.range 5).all (fun k =>
      if (k + 7) % 3 != 0 then sumPowMod 49 (2 * (k + 7)) == 0 else true) = true := by
  decide

private lemma mod49_base_b1 :
    (List.range 5).all (fun k =>
      if (k + 12) % 3 != 0 then sumPowMod 49 (2 * (k + 12)) == 0 else true) = true := by
  decide

private lemma mod49_base_b2 :
    (List.range 5).all (fun k =>
      if (k + 17) % 3 != 0 then sumPowMod 49 (2 * (k + 17)) == 0 else true) = true := by
  decide

private theorem w_main :
    70 ^ 2 ∣ ∑ n ∈ Finset.Icc 1 24, n ^ (2 * 1) ∧
      ∀ p : ℕ, p.Prime → 3 < p → 70 ^ 2 ∣ ∑ n ∈ Finset.Icc 1 24, n ^ (2 * p) := by
  refine ⟨?_, fun p hp hp3 => ?_⟩
  · have hsum : ∑ n ∈ Finset.Icc (1 : ℕ) 24, n ^ (2 * 1) = 4900 := by decide
    rw [hsum]
    norm_num
  · have hp1 : 1 ≤ p := by omega
    have hp_odd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with rfl | hodd
      · omega
      · exact hodd
    have hp_not3 : p % 3 ≠ 0 := by
      intro h3
      have hdvd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h3
      rcases (Nat.dvd_prime hp).1 hdvd with h1 | h1 <;> omega
    have h4 : 4 ∣ ∑ n ∈ Finset.Icc 1 24, n ^ (2 * p) := by
      have hper4 : ∀ n : ℕ, n ^ (2 * 1 + 2) % 4 = n ^ 2 % 4 :=
        prime_sq_pow_periodic (q := 2) (per := 1) (by decide) (by decide)
      rw [Nat.dvd_iff_mod_eq_zero, sum_mod_reduce hper4 hp1]
      have h1 : (p - 1) % 1 + 1 = 1 := by omega
      rw [h1]
      have hb := mod4_base
      rw [sumPowMod_eq] at hb
      exact hb
    have h25 : 25 ∣ ∑ n ∈ Finset.Icc 1 24, n ^ (2 * p) := by
      have hper25 : ∀ n : ℕ, n ^ (2 * 10 + 2) % 25 = n ^ 2 % 25 :=
        prime_sq_pow_periodic (q := 5) (per := 10) (by decide) (by decide)
      rw [Nat.dvd_iff_mod_eq_zero, sum_mod_reduce hper25 hp1]
      have hmem : (p - 1) % 10 ∈ List.range 10 := List.mem_range.2 (by omega)
      have hitem := (List.all_eq_true.1 mod25_base) ((p - 1) % 10) hmem
      have hodd' : ((p - 1) % 10 + 1) % 2 = 1 := by omega
      have hcond : (((p - 1) % 10 + 1) % 2 == 1) = true := beq_iff_eq.2 hodd'
      rw [hcond, if_pos rfl, beq_iff_eq, sumPowMod_eq] at hitem
      exact hitem
    have h49 : 49 ∣ ∑ n ∈ Finset.Icc 1 24, n ^ (2 * p) := by
      have hper49 : ∀ n : ℕ, n ^ (2 * 21 + 2) % 49 = n ^ 2 % 49 :=
        prime_sq_pow_periodic (q := 7) (per := 21) (by decide) (by decide)
      rw [Nat.dvd_iff_mod_eq_zero, sum_mod_reduce hper49 hp1]
      set r := (p - 1) % 21
      have hr21 : r < 21 := Nat.mod_lt _ (by decide)
      have hnot3' : (r + 1) % 3 ≠ 0 := by omega
      by_cases hlt : r < 11
      · by_cases hlt1 : r < 6
        · have hmem : r ∈ List.range 6 := List.mem_range.2 hlt1
          have hitem := (List.all_eq_true.1 mod49_base_a1) r hmem
          have hcond : ((r + 1) % 3 != 0) = true := bne_iff_ne.2 hnot3'
          rw [hcond, if_pos rfl, beq_iff_eq, sumPowMod_eq] at hitem
          exact hitem
        · have hmem : r - 6 ∈ List.range 5 := List.mem_range.2 (by omega)
          have hitem := (List.all_eq_true.1 mod49_base_a2) (r - 6) hmem
          have hr_eq : r - 6 + 7 = r + 1 := by omega
          rw [hr_eq] at hitem
          have hcond : ((r + 1) % 3 != 0) = true := bne_iff_ne.2 hnot3'
          rw [hcond, if_pos rfl, beq_iff_eq, sumPowMod_eq] at hitem
          exact hitem
      · by_cases hlt2 : r < 16
        · have hmem : r - 11 ∈ List.range 5 := List.mem_range.2 (by omega)
          have hitem := (List.all_eq_true.1 mod49_base_b1) (r - 11) hmem
          have hr_eq : r - 11 + 12 = r + 1 := by omega
          rw [hr_eq] at hitem
          have hcond : ((r + 1) % 3 != 0) = true := bne_iff_ne.2 hnot3'
          rw [hcond, if_pos rfl, beq_iff_eq, sumPowMod_eq] at hitem
          exact hitem
        · have hmem : r - 16 ∈ List.range 5 := List.mem_range.2 (by omega)
          have hitem := (List.all_eq_true.1 mod49_base_b2) (r - 16) hmem
          have hr_eq : r - 16 + 17 = r + 1 := by omega
          rw [hr_eq] at hitem
          have hcond : ((r + 1) % 3 != 0) = true := bne_iff_ne.2 hnot3'
          rw [hcond, if_pos rfl, beq_iff_eq, sumPowMod_eq] at hitem
          exact hitem
    have h100 : 4 * 25 ∣ ∑ n ∈ Finset.Icc 1 24, n ^ (2 * p) :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h4 h25
    have h4900 : (4 * 25) * 49 ∣ ∑ n ∈ Finset.Icc 1 24, n ^ (2 * p) :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h100 h49
    simpa using h4900

end OMA.S_mo_484571

theorem OMA.solution : type_of% @OMA.S_mo_484571.main := OMA.S_mo_484571.w_main
