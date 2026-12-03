import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H2_R3

/-! A bound on Fermat divisors compatible with the successor ledger. -/

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R3.H1.R1.H2.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R3.H1.R1.H2.R3
-- Credit: @asieke
-- H1 := ∀ (P : Finset ℕ) (a q t : ℕ),   (∀ p ∈ P, p.Prime) → 137 ∈ P →   (∏ p ∈ P, (p+1)) ∣ 2^a * 3^7 * ∏ p ∈ P.erase 547, p →   q ∈ P → q%3=2 → q%2097152=1 → 20 ≤ t → q ∣ 2^(2^t)+1 → 2^38 < q

namespace FermatSeedBound

open Finset

private def fermatResidue (q : ℕ) : ℕ → ℕ
  | 0 => 2 % q
  | t + 1 =>
    let r := fermatResidue q t
    r * r % q

private theorem fermatResidue_eq (q t : ℕ) :
    fermatResidue q t = 2 ^ (2 ^ t) % q := by
  induction t with
  | zero => simp [fermatResidue]
  | succ t ih =>
    rw [fermatResidue, ih, Nat.mod_mul_mod, Nat.mul_mod_mod,
      pow_succ (2 : ℕ) t, pow_mul, pow_two]

private theorem residue_of_cast {q n : ℕ} (hq : 1 < q)
    (h : (2 : ZMod q) ^ n = 1) : 2 ^ n % q = 1 := by
  have hv : ((↑(2 ^ n : ℕ) : ZMod q)).val = (1 : ZMod q).val := by
    rw [Nat.cast_pow, Nat.cast_ofNat, h]
  rwa [ZMod.val_natCast, ZMod.val_one'' hq.ne'] at hv

private theorem residue_of_dvd {q t : ℕ} (hq : 1 < q) (ht : t < 36)
    (hd : q ∣ 2 ^ (2 ^ t) + 1) : fermatResidue q 36 = 1 := by
  have hzero : (2 : ZMod q) ^ (2 ^ t) + 1 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hneg : (2 : ZMod q) ^ (2 ^ t) = -1 := eq_neg_of_add_eq_zero_left hzero
  have hstep : (2 : ZMod q) ^ (2 ^ (t + 1)) = 1 := by
    rw [pow_succ (2 : ℕ) t, pow_mul, hneg, neg_one_sq]
  obtain ⟨d, heq⟩ := Nat.exists_eq_add_of_le ht
  have hlast : (2 : ZMod q) ^ (2 ^ 36) = 1 := by
    rw [heq, pow_add, pow_mul, hstep, one_pow]
  rw [fermatResidue_eq]
  exact residue_of_cast hq hlast

-- A balanced traversal keeps the reduction depth logarithmic in the block size.
private def checkBlock (test : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, start => test start
  | n + 1, start => checkBlock test n start && checkBlock test n (start + 2 ^ n)

private theorem checkBlock_sound {test : ℕ → Bool} {n start i : ℕ}
    (h : checkBlock test n start = true)
    (hstart : start ≤ i) (hend : i < start + 2 ^ n) : test i = true := by
  induction n generalizing start with
  | zero =>
    simp only [pow_zero] at hend
    have : i = start := by omega
    simpa only [this, checkBlock] using h
  | succ n ih =>
    simp only [checkBlock, Bool.and_eq_true] at h
    rw [pow_succ] at hend
    by_cases hi : i < start + 2 ^ n
    · exact ih h.1 hstart hi
    · exact ih h.2 (by omega) (by omega)

private def candidate (i : ℕ) : ℕ := 4194304 * (3 * i + 1) + 1

-- The residue test leaves indices 13 and 341. Index 341 gives a composite.
private def checkCandidate (i : ℕ) : Bool :=
  decide (i = 13 ∨ i = 341 ∨ fermatResidue (candidate i) 36 ≠ 1)

-- These blocks cover all indices below 21845.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem check_block_0 : checkBlock checkCandidate 12 0 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem check_block_1 : checkBlock checkCandidate 12 4096 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem check_block_2 : checkBlock checkCandidate 12 8192 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem check_block_3 : checkBlock checkCandidate 12 12288 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem check_block_4 : checkBlock checkCandidate 12 16384 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem check_block_5 : checkBlock checkCandidate 12 20480 = true := by
  decide +kernel

private theorem check_candidates {i : ℕ} (hi : i < 21845) :
    i = 13 ∨ i = 341 ∨ fermatResidue (candidate i) 36 ≠ 1 := by
  apply of_decide_eq_true
  by_cases h0 : i < 4096
  · exact checkBlock_sound check_block_0 (Nat.zero_le _) h0
  by_cases h1 : i < 8192
  · exact checkBlock_sound check_block_1 (by omega) h1
  by_cases h2 : i < 12288
  · exact checkBlock_sound check_block_2 (by omega) h2
  by_cases h3 : i < 16384
  · exact checkBlock_sound check_block_3 (by omega) h3
  by_cases h4 : i < 20480
  · exact checkBlock_sound check_block_4 (by omega) h4
  exact checkBlock_sound check_block_5 (by omega) (by omega)

private theorem index_of_mod {q : ℕ} (hthree : q % 3 = 2) (hphase : q % 4194304 = 1)
    (hbound : q ≤ 274877906944) : ∃ i < 21845, q = candidate i := by
  obtain ⟨k, hq⟩ : ∃ k : ℕ, q = 4194304 * k + 1 := ⟨q / 4194304, by
    rw [Nat.add_comm, ← hphase, Nat.mod_add_div]⟩
  have hcong : q % 3 = (k % 3 + 1) % 3 := by
    rw [hq, Nat.add_mod, Nat.mul_mod]
    simp [show (4194304 : ℕ) % 3 = 1 by decide]
  have hmod : k % 3 = 1 := by
    have h : (k % 3 + 1) % 3 = 2 := hcong.symm.trans hthree
    clear hthree hphase hbound hq hcong
    omega
  have hmul : 4194304 * k < q := by
    rw [hq]
    exact Nat.lt_succ_self _
  have hlimit : k < 65536 := Nat.lt_of_mul_lt_mul_left (hmul.trans_le hbound)
  have hi : k / 3 < 21845 := by
    clear hthree hphase hbound hq hcong hmul
    omega
  have hk : k = 3 * (k / 3) + 1 := by
    rw [Nat.add_comm, ← hmod, Nat.mod_add_div]
  exact ⟨k / 3, hi, hq.trans (congrArg (fun n : ℕ => 4194304 * n + 1) hk)⟩

private theorem seed_index {q t : ℕ} (prime : q.Prime) (hthree : q % 3 = 2)
    (hlevel : 20 ≤ t) (hfermat : q ∣ 2 ^ (2 ^ t) + 1) (hbound : q ≤ 2 ^ 38) :
    ∃ i < 21845, q = candidate i ∧ t < 36 := by
  obtain ⟨k, hk⟩ := Nat.fermat_primeFactors_one_lt t q
    ((by decide : 1 < 20).trans_le hlevel) prime hfermat
  have hkpos : 1 ≤ k := by
    cases k with
    | zero => simp at hk; exact (prime.ne_one hk).elim
    | succ k => exact Nat.succ_pos k
  have hscale : 2 ^ (t + 2) ≤ k * 2 ^ (t + 2) := by
    simpa using Nat.mul_le_mul_right (2 ^ (t + 2)) hkpos
  have ht : t < 36 := by
    apply lt_of_not_ge
    intro h
    have hp := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.add_le_add_right h 2)
    apply (not_lt_of_ge hbound)
    rw [hk]
    exact (hp.trans hscale).trans_lt (Nat.lt_succ_self _)
  have hphase : q % 4194304 = 1 := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.add_le_add_right hlevel 2)
    rw [hk, hd, pow_add, mul_left_comm]
    change (4194304 * (k * 2 ^ d) + 1) % 4194304 = 1
    simp
  obtain ⟨i, hi, hq⟩ := index_of_mod hthree hphase hbound
  exact ⟨i, hi, hq, ht⟩

private theorem member_of_successor_dvd {P : Finset ℕ} {a p r : ℕ}
    (pr : ∀ s ∈ P, s.Prime)
    (ledger : (∏ s ∈ P, (s + 1)) ∣ 2 ^ a * 3 ^ 7 * ∏ s ∈ P.erase 547, s)
    (hr : r ∈ P) (pp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) (hd : p ∣ r + 1) :
    p ∈ P := by
  have h := hd.trans ((Finset.dvd_prod_of_mem (fun s : ℕ => s + 1) hr).trans ledger)
  rcases pp.dvd_mul.mp h with h | h
  · rcases pp.dvd_mul.mp h with h | h
    · exact (h2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow h))).elim
    · exact (h3 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).mp (pp.dvd_of_dvd_pow h))).elim
  · obtain ⟨s, hs, hps⟩ := (pp.prime.dvd_finsetProd_iff (fun s : ℕ => s)).mp h
    have hs' := mem_of_mem_erase hs
    have hEq := (Nat.prime_dvd_prime_iff_eq pp (pr s hs')).mp hps
    simpa only [hEq] using hs'

private theorem seven_square_not_dvd {P : Finset ℕ} {a : ℕ}
    (pr : ∀ s ∈ P, s.Prime) : ¬ 49 ∣ 2 ^ a * 3 ^ 7 * ∏ s ∈ P.erase 547, s := by
  let S := P.erase 547
  have p7 : Nat.Prime 7 := by decide
  have hconst : ¬ 7 ∣ 2 ^ a * 3 ^ 7 :=
    p7.not_dvd_mul (fun h => (by decide : ¬ 7 ∣ 2) (p7.dvd_of_dvd_pow h)) (by decide)
  have hprod {T : Finset ℕ} (hT : T ⊆ P) (h7 : 7 ∉ T) : ¬ 7 ∣ ∏ s ∈ T, s := by
    apply p7.prime.not_dvd_finsetProd
    intro s hs h
    have he := (Nat.prime_dvd_prime_iff_eq p7 (pr s (hT hs))).mp h
    exact h7 (he.symm ▸ hs)
  intro hd
  change 49 ∣ 2 ^ a * 3 ^ 7 * ∏ s ∈ S, s at hd
  by_cases h7 : 7 ∈ S
  · have hprod' := hprod ((erase_subset 7 S).trans (erase_subset 547 P)) (notMem_erase 7 S)
    rw [← mul_prod_erase S (fun s : ℕ => s) h7, mul_left_comm (2 ^ a * 3 ^ 7)] at hd
    exact p7.not_dvd_mul hconst hprod' (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 7) hd)
  · exact p7.not_dvd_mul hconst (hprod (erase_subset 547 P) h7) ((by decide : 7 ∣ 49).trans hd)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem check_supplier :
    checkBlock (fun i => decide (27962027 % (i + 2) ≠ 0)) 13 0 = true := by
  decide +kernel

private theorem supplier_prime : Nat.Prime 27962027 := by
  rw [Nat.prime_def_le_sqrt]
  refine ⟨by decide, ?_⟩
  intro m hm hmax hd
  have hsqrt : Nat.sqrt 27962027 < 8194 := Nat.sqrt_lt.mpr (by decide)
  have hupper : m - 2 < 0 + 2 ^ 13 := by
    change m - 2 < 8192
    omega
  have hcheck := checkBlock_sound check_supplier (Nat.zero_le _) hupper
  exact (of_decide_eq_true hcheck) (by rw [Nat.sub_add_cancel hm]; exact Nat.mod_eq_zero_of_dvd hd)

private theorem exclude_candidate {P : Finset ℕ} {a : ℕ}
    (pr : ∀ s ∈ P, s.Prime)
    (ledger : (∏ s ∈ P, (s + 1)) ∣ 2 ^ a * 3 ^ 7 * ∏ s ∈ P.erase 547, s)
    (hq : 167772161 ∈ P) : False := by
  have force {p r : ℕ} := member_of_successor_dvd (p := p) (r := r) pr ledger
  have hfirst : 27962027 ∈ P := force hq supplier_prime (by decide) (by decide) (by decide)
  have h7541 : 7541 ∈ P := force hfirst (by norm_num1) (by decide) (by decide) (by decide)
  have h103 : 103 ∈ P := force hfirst (by norm_num1) (by decide) (by decide) (by decide)
  have h419 : 419 ∈ P := force h7541 (by norm_num1) (by decide) (by decide) (by decide)
  have h13 : 13 ∈ P := force h103 (by norm_num1) (by decide) (by decide) (by decide)
  have h13' : 13 ∈ P.erase 419 := mem_erase.mpr ⟨by decide, h13⟩
  have h49 : 49 ∣ ∏ s ∈ P, (s + 1) := by
    rw [← mul_prod_erase P (fun s : ℕ => s + 1) h419]
    exact mul_dvd_mul (by decide : 7 ∣ 419 + 1)
      ((by decide : 7 ∣ 13 + 1).trans (dvd_prod_of_mem (fun s : ℕ => s + 1) h13'))
  exact seven_square_not_dvd pr (h49.trans ledger)

private theorem only_candidate {q t : ℕ} (prime : q.Prime) (hthree : q % 3 = 2)
    (hlevel : 20 ≤ t) (hfermat : q ∣ 2 ^ (2 ^ t) + 1) (hbound : q ≤ 2 ^ 38) :
    q = 167772161 := by
  obtain ⟨i, hi, rfl, ht⟩ := seed_index prime hthree hlevel hfermat hbound
  rcases check_candidates hi with rfl | rfl | hn
  · rfl
  · have hdiv : 641 ∣ candidate 341 := by decide
    have he := prime.eq_one_or_self_of_dvd 641 hdiv
    exact ((by decide : 641 ≠ candidate 341) (he.resolve_left (by decide))).elim
  · exact (hn (residue_of_dvd prime.one_lt ht hfermat)).elim

end FermatSeedBound

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H2_R3.H1 := by
  intro P a q t pr _ ledger hq hthree _ hlevel hfermat
  by_contra! hbound
  have he := FermatSeedBound.only_candidate (pr q hq) hthree hlevel hfermat hbound
  exact FermatSeedBound.exclude_candidate pr ledger (he ▸ hq)
