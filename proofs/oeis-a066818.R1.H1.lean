import OMAReductions.R_oeis_a066818_R1
import Mathlib

/-! Step H1 of oeis-a066818.R1: for `0 < n ≤ 2000` some `n + Σ_{i<k} sg i` (`k > 0`) is prime.
The first 51 Sophie Germain primes (up to 1511) are certified as `Nat.nth` values by a chain check
(trial division; `Nat.count_add`, `Nat.nth_count`, as for the `n`-th prime but with the predicate
`p.Prime ∧ (2 p + 1).Prime`). For each `n` the file lists `k ≤ 51` (found by a computer search); the
sums are below 32010 and are checked prime by trial division. -/

namespace OMA.A066818H1

open OMA.S_oeis_a066818

def isPB (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range' 2 (Nat.sqrt n - 1)).all (fun d => n % d != 0)

theorem isPB_iff (n : ℕ) : isPB n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [isPB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range'_1,
    bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m hm hms hdvd => h m ⟨hm, by omega⟩ (Nat.mod_eq_zero_of_dvd hdvd)⟩
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m ⟨hm, hm2⟩ hmod => h m hm (by omega) (Nat.dvd_of_mod_eq_zero hmod)⟩

def SGp (p : ℕ) : Prop := p.Prime ∧ (2 * p + 1).Prime

instance : DecidablePred SGp := fun p => inferInstanceAs (Decidable (p.Prime ∧ (2 * p + 1).Prime))

def isSG (n : ℕ) : Bool := isPB n && isPB (2 * n + 1)

theorem isSG_iff (n : ℕ) : isSG n = true ↔ SGp n := by
  simp only [isSG, Bool.and_eq_true, isPB_iff, SGp]

def gapOk (a b : ℕ) : Bool :=
  decide (a < b) && isSG b && (List.range' (a + 1) (b - a - 1)).all (fun k => !isSG k)

theorem gap_sound (a b : ℕ) (ha : SGp a) (h : gapOk a b = true) :
    SGp b ∧ Nat.count SGp b = Nat.count SGp a + 1 := by
  simp only [gapOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range'_1,
    Bool.not_eq_true'] at h
  obtain ⟨⟨hab, hb⟩, hgap⟩ := h
  refine ⟨(isSG_iff b).mp hb, ?_⟩
  have hc := Nat.count_add (p := SGp) (a + 1) (b - a - 1)
  rw [show a + 1 + (b - a - 1) = b by omega, Nat.count_succ, if_pos ha] at hc
  have h0 : Nat.count (fun k => SGp (a + 1 + k)) (b - a - 1) = 0 := by
    rw [Nat.count_eq_card_filter_range, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx hp
    have := hgap (a + 1 + x) ⟨by omega, by simp at hx; omega⟩
    rw [(isSG_iff _).mpr hp] at this
    exact Bool.noConfusion this
  omega

def chain : ℕ → List ℕ → Bool
  | _, [] => true
  | a, b :: bs => gapOk a b && chain b bs

theorem chain_sound : ∀ (bs : List ℕ) (a i : ℕ), SGp a → Nat.count SGp a = i →
    chain a bs = true → ∀ j, j < bs.length → Nat.nth SGp (i + 1 + j) = bs.getD j 0 := by
  intro bs
  induction bs with
  | nil => intro a i _ _ _ j hj; simp at hj
  | cons b bs ih =>
    intro a i ha hc h j hj
    simp only [chain, Bool.and_eq_true] at h
    obtain ⟨hb, hcb⟩ := gap_sound a b ha h.1
    rcases j with _ | j
    · simp only [List.getD_cons_zero, Nat.add_zero]
      rw [← hc, ← hcb]
      exact Nat.nth_count hb
    · simp only [List.getD_cons_succ]
      rw [show i + 1 + (j + 1) = (i + 1) + 1 + j by omega]
      exact ih b (i + 1) hb (by omega) h.2 j (by simp at hj; omega)

theorem sg2 : SGp 2 := by norm_num [SGp]

theorem count_two : Nat.count SGp 2 = 0 := by
  rw [Nat.count_succ, Nat.count_succ, Nat.count_zero]
  simp [SGp, Nat.not_prime_zero, Nat.not_prime_one]

def ps : List ℕ := [3, 5, 11, 23, 29, 41, 53, 83, 89, 113, 131, 173, 179, 191, 233, 239, 251, 281, 293, 359, 419, 431, 443, 491, 509, 593, 641, 653, 659, 683, 719, 743, 761, 809, 911, 953, 1013, 1019, 1031, 1049, 1103, 1223, 1229, 1289, 1409, 1439, 1451, 1481, 1499, 1511]

theorem ps_len : ps.length = 50 := rfl

theorem chain_ok : chain 2 ps = true := by decide +kernel

def L : List ℕ := 2 :: ps

theorem sg_eq (j : ℕ) (hj : j ≤ 50) : sg j = L.getD j 0 := by
  show Nat.nth SGp j = L.getD j 0
  rcases j with _ | j
  · simp only [L, List.getD_cons_zero]
    rw [← count_two]
    exact Nat.nth_count sg2
  · simp only [L, List.getD_cons_succ]
    have := chain_sound ps 2 0 sg2 count_two chain_ok j (by rw [ps_len]; omega)
    rw [show 0 + 1 + j = j + 1 by omega] at this
    exact this

theorem sum_eq : ∀ k, k ≤ 51 → ∑ i ∈ Finset.range k, sg i = (L.take k).sum := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hl : k < L.length := by simp only [L, List.length_cons, ps_len]; omega
    rw [Finset.sum_range_succ, ih (by omega), List.sum_take_succ _ _ hl, sg_eq k (by omega),
      List.getD_eq_getElem _ _ hl]

def ok (n k : ℕ) : Bool := decide (0 < k) && decide (k ≤ 51) && isPB (n + (L.take k).sum)

theorem ok_sound (n k : ℕ) (h : ok n k = true) :
    ∃ k : ℕ, 0 < k ∧ (n + ∑ i ∈ Finset.range k, sg i).Prime := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact ⟨k, h1, by rw [sum_eq k h2]; exact (isPB_iff _).mp h3⟩

def chk : ℕ → List ℕ → Bool
  | _, [] => true
  | n, k :: ks => ok n k && chk (n + 1) ks

theorem chk_sound : ∀ (ks : List ℕ) (n : ℕ), chk n ks = true → ∀ m, n ≤ m → m < n + ks.length →
    ∃ k : ℕ, 0 < k ∧ (m + ∑ i ∈ Finset.range k, sg i).Prime := by
  intro ks
  induction ks with
  | nil => intro n _ m h1 h2; simp at h2; omega
  | cons k ks ih =>
    intro n h m h1 h2
    simp only [chk, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with e | e
    · subst e; exact ok_sound _ k h.1
    · exact ih (n + 1) h.2 m (by omega) (by simp at h2; omega)

set_option maxRecDepth 100000 in
def o0 : List ℕ :=
  [1, 2, 1, 12, 1, 2, 3, 2, 1, 4, 1, 2, 3, 2, 1, 4, 1, 2, 3, 4, 1, 4, 5, 2, 7, 2, 1, 6, 1, 6, 3, 2, 3, 6, 1, 2, 3, 2, 1, 4, 1, 2, 3, 8, 1, 4, 11, 2, 3, 4, 1, 4, 5, 2, 13, 2, 1, 4, 1, 8, 3, 2, 3, 6, 1, 2, 7, 2, 1, 10, 1, 8, 3, 2, 15, 4, 1, 2, 3, 4, 1, 4, 5, 2, 7, 4, 1, 4, 11, 6, 3, 2, 3, 6, 1, 2, 3, 2, 1, 6, 1, 2, 3, 2, 1, 4, 1, 2, 7, 4, 1, 16, 5, 8, 7, 4, 3, 4, 5, 6, 3, 2, 5, 6, 1, 2, 3, 4, 1, 4, 13, 2, 9, 2, 1, 4, 1, 6, 3, 8, 3, 4, 7, 2, 21, 2, 1, 10, 1, 6, 9, 2, 3, 6, 1, 6, 3, 2, 9, 4, 1, 2, 3, 8, 1, 6, 5, 2, 3, 4, 1, 4, 13, 2, 15, 2, 1, 4, 1, 8, 3, 8, 3, 6, 5, 2, 3, 2, 1, 4, 1, 2, 7, 2, 1, 6, 1, 6, 7, 8, 3, 4, 7, 6, 43, 2, 5, 4, 1, 6, 9, 4, 3, 12, 13, 8, 3, 2, 3, 4, 1, 2, 3, 2, 1, 12, 1, 2, 3, 4, 1, 10, 5, 2, 7, 2, 1, 6, 1, 6, 3, 4, 33, 6, 7, 2, 3, 4, 1, 4, 19, 2, 3, 8, 1, 4, 11, 2, 3, 4, 1, 4, 5, 2, 7, 2, 1, 10, 1, 12, 3, 2, 3, 6, 1, 2, 13, 2, 1, 6, 1, 8, 3, 20, 21, 4, 5, 2, 43, 4, 1, 4, 5, 6, 7, 4, 3, 12, 11, 6, 3, 2, 3, 10, 1, 2, 3, 2, 1, 4, 1, 2, 9, 10, 1, 4, 7, 20, 7, 8, 3, 10, 5, 6, 7, 2, 3, 4, 1, 18, 13, 2, 15, 10, 1, 6, 3, 4, 3, 16, 13, 2, 3, 2, 1, 4, 1, 2, 3, 16, 1, 4, 5, 2, 15, 8, 1, 4, 11, 6, 13, 2, 3, 12, 1, 6, 9, 2, 3, 6, 1, 14, 3, 2, 5, 4, 1, 2, 3, 4, 1, 16, 35, 2, 7, 14, 1, 4, 5, 6, 3, 2, 9, 6, 1, 2, 9, 4, 1, 4, 11, 8, 9, 2, 5, 6, 1, 12, 3, 4, 3, 4, 5, 2, 13, 2, 1, 4, 1, 8, 3, 4, 3, 16, 11, 2, 7, 2, 1, 6, 1, 8, 3, 2, 5, 4, 1, 2, 3, 4, 1, 4, 5, 2, 13, 4, 1, 6, 7, 6, 3, 2, 3, 28, 1, 2, 3, 2, 1, 18, 1, 2, 7, 8, 1, 4, 11, 6, 3, 4, 15, 10, 7, 2, 13, 8, 1, 4, 5, 8, 3, 2, 9, 6, 1, 2, 7, 4, 1, 6, 17, 8, 3, 2, 11, 6, 1, 2, 3, 4]

set_option maxRecDepth 100000 in
theorem len0 : o0.length = 500 := rfl

set_option maxRecDepth 100000 in
theorem k0 : chk 1 o0 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
def o1 : List ℕ :=
  [1, 4, 5, 2, 7, 8, 1, 12, 37, 8, 3, 14, 3, 6, 11, 2, 7, 2, 1, 4, 1, 18, 9, 8, 5, 4, 5, 6, 7, 16, 3, 18, 5, 6, 13, 2, 3, 10, 1, 6, 13, 2, 5, 6, 1, 6, 3, 4, 5, 4, 13, 2, 3, 14, 1, 4, 5, 2, 3, 8, 1, 18, 5, 2, 13, 2, 1, 6, 1, 6, 9, 2, 5, 6, 1, 8, 3, 4, 9, 4, 11, 2, 3, 8, 1, 4, 5, 2, 3, 8, 1, 4, 43, 2, 7, 2, 1, 4, 1, 6, 19, 2, 3, 6, 1, 8, 3, 2, 3, 4, 1, 2, 7, 2, 1, 24, 1, 6, 7, 4, 3, 4, 17, 14, 7, 2, 9, 6, 1, 8, 3, 4, 3, 12, 11, 2, 3, 2, 1, 4, 1, 2, 3, 8, 1, 6, 5, 2, 3, 22, 1, 4, 13, 2, 7, 2, 1, 10, 1, 6, 9, 4, 3, 36, 5, 6, 3, 2, 9, 4, 1, 2, 3, 10, 1, 12, 11, 2, 9, 4, 1, 10, 5, 6, 15, 2, 9, 4, 1, 8, 3, 8, 27, 10, 5, 2, 7, 4, 1, 6, 11, 14, 9, 2, 15, 4, 1, 12, 3, 8, 11, 4, 5, 2, 7, 8, 1, 4, 11, 8, 9, 2, 3, 6, 1, 24, 9, 2, 3, 4, 1, 14, 3, 2, 11, 4, 1, 2, 7, 4, 1, 18, 5, 8, 7, 2, 3, 4, 1, 6, 3, 2, 5, 6, 1, 2, 19, 10, 1, 18, 11, 8, 3, 2, 5, 4, 1, 2, 7, 8, 1, 16, 7, 8, 13, 4, 3, 10, 5, 6, 9, 2, 5, 6, 1, 6, 3, 4, 9, 4, 17, 2, 7, 16, 1, 24, 7, 12, 3, 4, 3, 4, 13, 2, 7, 2, 1, 4, 1, 6, 3, 10, 3, 6, 5, 2, 3, 2, 1, 16, 1, 2, 7, 2, 1, 12, 1, 18, 3, 8, 11, 4, 5, 2, 21, 4, 1, 4, 5, 12, 9, 4, 3, 12, 11, 6, 3, 2, 3, 12, 1, 2, 3, 2, 1, 4, 1, 2, 9, 4, 1, 4, 5, 6, 13, 4, 3, 6, 7, 12, 3, 2, 3, 6, 1, 2, 3, 2, 1, 6, 1, 2, 7, 8, 1, 4, 23, 12, 19, 4, 15, 10, 5, 6, 7, 8, 3, 4, 7, 12, 3, 2, 5, 6, 1, 2, 7, 4, 1, 6, 13, 14, 9, 2, 11, 4, 1, 6, 3, 4, 9, 16, 5, 2, 7, 4, 1, 12, 11, 8, 3, 2, 5, 16, 1, 2, 3, 10, 1, 6, 13, 2, 3, 10, 1, 4, 5, 2, 7, 4, 1, 10, 5, 14, 7, 4, 3, 6, 17, 6, 3, 2, 9, 10, 1, 2, 3, 10, 1, 4, 11, 2, 3, 16, 1, 4, 5, 2, 7, 10, 1, 10, 7, 8, 13, 2, 3, 4, 1, 6, 13, 2, 17, 18, 1, 6, 13, 4, 3, 4]

set_option maxRecDepth 100000 in
theorem len1 : o1.length = 500 := rfl

set_option maxRecDepth 100000 in
theorem k1 : chk 501 o1 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
def o2 : List ℕ :=
  [11, 18, 3, 2, 5, 24, 1, 2, 3, 4, 1, 4, 47, 2, 7, 2, 1, 4, 1, 6, 3, 10, 3, 6, 5, 2, 9, 2, 1, 4, 1, 24, 9, 2, 11, 6, 1, 12, 3, 4, 3, 4, 5, 2, 13, 2, 1, 4, 1, 6, 3, 14, 3, 12, 13, 2, 7, 2, 1, 10, 1, 8, 51, 2, 5, 4, 1, 14, 9, 4, 9, 4, 5, 12, 13, 4, 3, 6, 5, 6, 3, 2, 3, 10, 1, 2, 3, 2, 1, 6, 1, 2, 3, 10, 1, 4, 11, 2, 3, 10, 1, 4, 7, 2, 13, 20, 1, 4, 5, 8, 9, 2, 3, 6, 1, 8, 7, 2, 3, 6, 1, 8, 7, 2, 15, 12, 1, 6, 19, 4, 9, 4, 13, 8, 7, 8, 5, 12, 29, 6, 3, 4, 3, 6, 7, 2, 15, 2, 1, 4, 1, 8, 3, 8, 11, 6, 5, 2, 9, 4, 1, 16, 7, 6, 7, 2, 11, 28, 1, 12, 3, 4, 5, 18, 7, 2, 3, 14, 1, 4, 23, 2, 3, 10, 1, 6, 5, 2, 7, 16, 1, 4, 5, 8, 13, 2, 9, 16, 1, 8, 9, 4, 3, 6, 5, 6, 3, 2, 9, 4, 1, 2, 3, 8, 1, 4, 11, 2, 3, 10, 1, 22, 13, 2, 15, 2, 1, 4, 1, 6, 9, 2, 5, 6, 1, 20, 9, 4, 3, 10, 11, 8, 9, 2, 5, 6, 1, 6, 3, 16, 15, 28, 5, 2, 13, 4, 1, 4, 5, 8, 9, 4, 5, 12, 35, 8, 3, 4, 3, 4, 11, 2, 3, 2, 1, 4, 1, 2, 3, 4, 1, 4, 5, 2, 7, 2, 1, 6, 1, 12, 3, 2, 3, 6, 1, 2, 3, 2, 1, 4, 1, 2, 9, 8, 1, 4, 11, 6, 3, 20, 3, 16, 7, 2, 7, 2, 1, 10, 1, 8, 9, 2, 5, 10, 1, 6, 13, 10, 5, 10, 11, 8, 7, 14, 11, 6, 5, 14, 7, 4, 15, 18, 13, 8, 7, 4, 9, 12, 11, 6, 3, 4, 33, 6, 5, 2, 3, 10, 1, 4, 19, 2, 3, 8, 1, 6, 7, 2, 7, 10, 1, 16, 7, 6, 7, 2, 9, 4, 1, 6, 13, 8, 5, 10, 5, 6, 9, 4, 3, 12, 23, 8, 31, 2, 5, 12, 1, 6, 3, 8, 17, 4, 5, 2, 13, 4, 1, 4, 5, 6, 19, 4, 3, 6, 5, 6, 3, 2, 3, 6, 1, 2, 3, 2, 1, 4, 1, 2, 3, 4, 1, 4, 37, 2, 7, 14, 1, 4, 5, 8, 3, 2, 3, 10, 1, 2, 9, 2, 1, 4, 1, 8, 7, 2, 5, 12, 1, 6, 9, 4, 3, 4, 17, 14, 7, 2, 5, 4, 1, 6, 3, 4, 3, 16, 23, 2, 3, 2, 1, 6, 1, 2, 3, 2, 1, 6, 1, 2, 3, 4, 1, 10, 7, 2, 7, 8, 1, 6, 5, 8]

set_option maxRecDepth 100000 in
theorem len2 : o2.length = 500 := rfl

set_option maxRecDepth 100000 in
theorem k2 : chk 1001 o2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
def o3 : List ℕ :=
  [3, 4, 9, 12, 5, 2, 7, 10, 1, 4, 13, 14, 3, 28, 5, 12, 13, 2, 27, 16, 1, 4, 5, 6, 13, 2, 5, 4, 1, 8, 13, 4, 3, 6, 5, 6, 9, 2, 3, 6, 1, 8, 3, 2, 11, 4, 1, 2, 3, 4, 1, 30, 5, 2, 7, 8, 1, 4, 11, 12, 3, 2, 5, 6, 1, 2, 15, 10, 1, 12, 17, 24, 3, 2, 5, 4, 1, 2, 7, 4, 1, 22, 5, 6, 7, 4, 3, 4, 17, 6, 3, 2, 5, 6, 1, 2, 3, 4, 1, 4, 11, 2, 3, 2, 1, 4, 1, 2, 3, 8, 1, 10, 5, 2, 13, 2, 1, 18, 1, 6, 9, 2, 5, 6, 1, 6, 3, 20, 9, 12, 11, 2, 7, 8, 1, 4, 11, 12, 7, 10, 15, 4, 13, 8, 7, 4, 3, 4, 5, 6, 9, 2, 3, 10, 1, 8, 3, 2, 3, 6, 1, 2, 7, 2, 1, 24, 1, 6, 7, 20, 15, 4, 7, 6, 7, 4, 5, 4, 5, 6, 9, 14, 3, 12, 11, 6, 3, 2, 3, 10, 1, 2, 15, 2, 1, 40, 1, 12, 3, 4, 9, 4, 5, 2, 25, 8, 1, 16, 5, 6, 3, 4, 3, 6, 5, 2, 7, 2, 1, 4, 1, 8, 3, 10, 15, 4, 11, 2, 9, 10, 1, 4, 5, 8, 15, 2, 3, 4, 1, 8, 21, 2, 3, 10, 1, 8, 7, 2, 3, 6, 1, 14, 7, 2, 11, 4, 1, 6, 7, 10, 9, 4, 7, 8, 7, 4, 3, 4, 11, 30, 15, 2, 3, 6, 1, 14, 3, 2, 3, 4, 1, 2, 13, 2, 1, 22, 1, 6, 9, 4, 3, 10, 7, 6, 13, 2, 39, 6, 1, 6, 3, 4, 5, 6, 23, 2, 25, 16, 1, 4, 23, 8, 3, 10, 11, 6, 5, 2, 7, 8, 1, 10, 5, 18, 45, 2, 5, 6, 1, 8, 9, 8, 5, 6, 5, 8, 3, 20, 9, 4, 11, 2, 15, 8, 1, 4, 23, 18, 9, 4, 3, 4, 13, 12, 21, 2, 3, 4, 1, 6, 3, 2, 3, 10, 1, 2, 3, 2, 1, 16, 1, 2, 7, 2, 1, 6, 1, 6, 3, 4, 9, 10, 7, 2, 7, 4, 1, 46, 5, 12, 3, 4, 9, 12, 11, 2, 3, 10, 1, 6, 13, 2, 3, 10, 1, 6, 5, 2, 21, 4, 1, 4, 7, 6, 7, 8, 47, 18, 11, 6, 3, 8, 3, 6, 7, 2, 13, 2, 1, 4, 1, 8, 13, 10, 5, 24, 11, 6, 3, 16, 3, 10, 5, 2, 49, 2, 1, 10, 1, 20, 13, 4, 5, 6, 5, 6, 9, 4, 5, 12, 17, 8, 3, 8, 11, 4, 5, 2, 3, 8, 1, 4, 5, 2, 7, 4, 1, 4, 29, 6, 19, 2, 3, 16, 1, 8, 3, 2, 3, 4, 1, 2, 3, 2, 1, 4, 1, 2, 7, 10]

set_option maxRecDepth 100000 in
theorem len3 : o3.length = 500 := rfl

set_option maxRecDepth 100000 in
theorem k3 : chk 1501 o3 = true := by
  decide +kernel

theorem step : OMA.R_oeis_a066818_R1.H1 := by
  intro n h1 h2
  by_cases e0 : n < 501
  · exact chk_sound o0 1 k0 n (by omega) (by rw [len0]; omega)
  by_cases e1 : n < 1001
  · exact chk_sound o1 501 k1 n (by omega) (by rw [len1]; omega)
  by_cases e2 : n < 1501
  · exact chk_sound o2 1001 k2 n (by omega) (by rw [len2]; omega)
  by_cases e3 : n < 2001
  · exact chk_sound o3 1501 k3 n (by omega) (by rw [len3]; omega)
  omega

end OMA.A066818H1

theorem OMA.solution : OMA.R_oeis_a066818_R1.H1 := OMA.A066818H1.step
