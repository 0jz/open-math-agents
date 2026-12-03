import OMAReductions.R_oeis_a238643_R1
import Mathlib

/-! Step H1 of oeis-a238643.R1: for `2 < n ≤ 3000` some prime `p ≤ n` has `2 π(p) + 2 (n % 2) - 1`
and `p n - (1 + n % 2)` prime.
For each `n` the file gives the index `j` of such a prime `p` (found by a computer search). The first
131 primes are listed and certified by a chain check (trial division `isPB` ↔ `Nat.Prime` via
`Nat.prime_def_le_sqrt`; no prime strictly between consecutive listed primes), so
`Nat.count Nat.Prime` equals the index at each listed prime and `π(p) = j + 1`. The value
`p n - (1 + n % 2) < 1502 ^ 2` is proved prime by `Nat.gcd v M = 1` with `M` the least common
multiple of `1, …, 1501`, or by `isPB` when `v ≤ 1501`. -/

namespace OMA.A238643H1

open OMA.S_oeis_a238643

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

def gapOk (a b : ℕ) : Bool :=
  decide (a < b) && isPB b && (List.range' (a + 1) (b - a - 1)).all (fun k => !isPB k)

theorem gap_sound (a b : ℕ) (ha : a.Prime) (h : gapOk a b = true) :
    b.Prime ∧ Nat.count Nat.Prime b = Nat.count Nat.Prime a + 1 := by
  simp only [gapOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range'_1,
    Bool.not_eq_true'] at h
  obtain ⟨⟨hab, hb⟩, hgap⟩ := h
  refine ⟨(isPB_iff b).mp hb, ?_⟩
  have hc := Nat.count_add (p := Nat.Prime) (a + 1) (b - a - 1)
  rw [show a + 1 + (b - a - 1) = b by omega, Nat.count_succ, if_pos ha] at hc
  have h0 : Nat.count (fun k => Nat.Prime (a + 1 + k)) (b - a - 1) = 0 := by
    rw [Nat.count_eq_card_filter_range, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx hp
    have := hgap (a + 1 + x) ⟨by omega, by simp at hx; omega⟩
    rw [(isPB_iff _).mpr hp] at this
    exact Bool.noConfusion this
  omega

def chain : ℕ → List ℕ → Bool
  | _, [] => true
  | a, b :: bs => gapOk a b && chain b bs

theorem chain_sound : ∀ (bs : List ℕ) (a i : ℕ), a.Prime → Nat.count Nat.Prime a = i →
    chain a bs = true → ∀ j, j < bs.length → Nat.nth Nat.Prime (i + 1 + j) = bs.getD j 0 := by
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

theorem count_two : Nat.count Nat.Prime 2 = 0 := by
  rw [Nat.count_succ, Nat.count_succ, Nat.count_zero]
  simp [Nat.not_prime_zero, Nat.not_prime_one]

theorem chain_cnt : ∀ (bs : List ℕ) (a i : ℕ), a.Prime → Nat.count Nat.Prime a = i →
    chain a bs = true → ∀ j, j < bs.length →
      Nat.count Nat.Prime (bs.getD j 0) = i + 1 + j ∧ (bs.getD j 0).Prime := by
  intro bs
  induction bs with
  | nil => intro a i _ _ _ j hj; simp at hj
  | cons b bs ih =>
    intro a i ha hc h j hj
    simp only [chain, Bool.and_eq_true] at h
    obtain ⟨hb, hcb⟩ := gap_sound a b ha h.1
    rcases j with _ | j
    · simp only [List.getD_cons_zero]
      exact ⟨by omega, hb⟩
    · simp only [List.getD_cons_succ]
      have := ih b (i + 1) hb (by omega) h.2 j (by simp at hj; omega)
      exact ⟨by omega, this.2⟩

/-- The least common multiple of `1, …, 1501`. -/
def M : ℕ := 29624700107079403239939671090855245405428253708334123936884433394671847955832402940434967763863964580896771403542887148249735169575960007893309528380985868506787490837515044547921105784056567134800405453416017961233535609290939648587236328298376716600460522284167460646137678363369366636731805489788075124101176782253079325355360116169928370377113738679501866127044023504569235482489004821343347172004271309265160939179230771845091966228361886289608549236882159812762235132054997682277408757139648016529317029436455949511846685264795644201850393421695814321964476609453294481882769261464867635020517679716307416807108627595788529273912342954823186906240000

set_option maxRecDepth 100000 in
theorem M_dvd_check : (List.range' 1 1501).all (fun q => M % q == 0) = true := by
  decide +kernel

theorem dvd_M (q : ℕ) (h1 : 1 ≤ q) (h2 : q ≤ 1501) : q ∣ M := by
  have h := List.all_eq_true.mp M_dvd_check q (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [beq_iff_eq] at h
  exact Nat.dvd_of_mod_eq_zero h

theorem prime_of_gcd (p : ℕ) (h2 : 2 ≤ p) (hlt : p < 1502 ^ 2) (hg : Nat.gcd p M = 1) :
    p.Prime := by
  by_contra hp
  have hm : p.minFac.Prime := Nat.minFac_prime (by omega)
  have hsq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hp
  have hle : p.minFac ≤ 1501 := by
    by_contra hc
    push Not at hc
    have : 1502 ^ 2 ≤ p.minFac ^ 2 := Nat.pow_le_pow_left hc 2
    omega
  have hd : p.minFac ∣ Nat.gcd p M :=
    Nat.dvd_gcd (Nat.minFac_dvd p) (dvd_M _ hm.one_lt.le hle)
  rw [hg] at hd
  exact hm.one_lt.ne' (Nat.dvd_one.mp hd)


set_option maxRecDepth 100000 in
def ps : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739]

set_option maxRecDepth 100000 in
theorem ps_len : ps.length = 130 := rfl

set_option maxRecDepth 100000 in
theorem chain_ok : chain 2 ps = true := by
  decide +kernel

theorem cnt (j : ℕ) (hj : j ≤ 130) :
    Nat.count Nat.Prime ((2 :: ps).getD j 0) = j ∧ ((2 :: ps).getD j 0).Prime := by
  rcases j with _ | j
  · exact ⟨count_two, Nat.prime_two⟩
  · simp only [List.getD_cons_succ]
    have := chain_cnt ps 2 0 Nat.prime_two count_two chain_ok j (by rw [ps_len]; omega)
    exact ⟨by omega, this.2⟩

theorem pi_at (j : ℕ) (hj : j ≤ 130) : Nat.primeCounting ((2 :: ps).getD j 0) = j + 1 := by
  unfold Nat.primeCounting Nat.primeCounting'
  obtain ⟨c1, p1⟩ := cnt j hj
  rw [Nat.count_succ, if_pos p1, c1]

def bigP (v : ℕ) : Bool :=
  (decide (2 ≤ v) && decide (v < 1502 ^ 2) && Nat.gcd v M == 1) || (decide (v ≤ 1501) && isPB v)

theorem bigP_sound (v : ℕ) (h : bigP v = true) : v.Prime := by
  simp only [bigP, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨h2, hlt⟩, hg⟩ | ⟨_, h⟩
  · exact prime_of_gcd v h2 hlt hg
  · exact (isPB_iff v).mp h

def ok (n j : ℕ) : Bool :=
  decide (j ≤ 130) && decide ((2 :: ps).getD j 0 ≤ n) &&
    isPB (2 * (j + 1) + 2 * (n % 2) - 1) && bigP ((2 :: ps).getD j 0 * n - (1 + n % 2))

def chk : ℕ → List ℕ → Bool
  | _, [] => true
  | n, j :: js => ok n j && chk (n + 1) js

theorem ok_sound (n j : ℕ) (h : ok n j = true) : 0 < a n := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hj, hle⟩, h1⟩, h2⟩ := h
  unfold a
  have hfin : Set.Finite {p : ℕ | p.Prime ∧ p ≤ n ∧ (2 * Nat.primeCounting p + 2 * (n % 2) - 1).Prime ∧
      (p * n - (1 + n % 2)).Prime} :=
    (Set.finite_Iic n).subset (fun x hx => hx.2.1)
  refine (Set.ncard_pos hfin).mpr ⟨(2 :: ps).getD j 0, (cnt j hj).2, hle, ?_, bigP_sound _ h2⟩
  rw [pi_at j hj]
  exact (isPB_iff _).mp h1

theorem chk_sound : ∀ (js : List ℕ) (n : ℕ), chk n js = true → ∀ m, n ≤ m → m < n + js.length →
    0 < a m := by
  intro js
  induction js with
  | nil => intro n _ m h1 h2; simp at h2; omega
  | cons j js ih =>
    intro n h m h1 h2
    simp only [chk, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with e | e
    · subst e; exact ok_sound _ j h.1
    · exact ih (n + 1) h.2 m (by omega) (by simp at h2; omega)

set_option maxRecDepth 100000 in
def o0 : List ℕ :=
  [1, 1, 1, 1, 1, 1, 2, 1, 1, 2, 1, 1, 1, 1, 2, 1, 7, 1, 1, 2, 1, 1, 1, 3, 1, 1, 4, 1, 5, 3, 1, 1, 1, 1, 1, 1, 2, 2, 4, 3, 1, 1, 2, 1, 1, 2, 7, 1, 1, 6, 1, 2, 1, 1, 2, 1, 2, 1, 1, 3, 2, 1, 1, 1, 1, 5, 4, 2, 1, 2, 5, 18, 1, 1, 1, 1, 7, 1, 1, 2, 4, 1, 5, 1, 2, 1, 2, 1, 1, 3, 1, 1, 1, 2, 5, 1, 4, 2, 2, 2, 1, 1, 1, 1, 8, 20, 7, 3, 1, 23, 1, 2, 5, 1, 1, 1, 2, 1, 5, 3, 1, 2, 1, 3, 1, 1, 2, 1, 2, 2, 1, 1, 2, 6, 1, 9, 28, 1, 1, 2, 4, 1, 1, 3, 1, 1, 2, 1, 10, 3, 1, 1, 1, 1, 5, 5, 4, 1, 8, 2, 1, 1, 2, 2, 1, 1, 7, 1, 2, 2, 2, 1, 1, 3, 2, 8, 25, 3, 1, 11, 1, 2, 8, 1, 13, 1, 10, 1, 1, 11, 1, 5, 4, 1, 2, 1, 7, 1, 1, 2, 1, 2, 1, 1, 1, 2, 4, 2, 1, 3, 2, 1, 1, 1, 5, 1, 2, 1, 1, 2, 5, 3, 1, 1, 14, 1, 7, 3, 1, 6, 2, 1, 7, 5, 1, 15, 2, 1, 17, 3, 1, 14, 1, 2, 1, 1, 7, 2, 1, 2, 1, 1, 4, 2, 1, 1, 7, 11, 2, 44, 1, 2, 13, 1, 5, 8, 4, 1, 1, 18, 4, 1, 1, 1, 1, 5, 4, 1, 4, 2, 5, 3, 1, 1, 1, 1, 17, 3, 2, 2, 1, 1, 1, 1, 2, 2, 2, 2, 5, 3, 1, 1, 2, 3, 1, 5, 2, 1, 2, 2, 1, 1, 4, 1, 2, 1, 10, 3, 4, 2, 1, 1, 7, 1, 7, 1, 4, 3, 1, 21, 1, 2, 8, 3, 1, 1, 2, 1, 1, 2, 5, 1, 1, 6, 1, 5, 28, 1, 1, 2, 4, 1, 1, 11, 1, 2, 4, 5, 5, 21, 1, 1, 1, 1, 7, 1, 4, 1, 4, 6, 1, 3, 1, 2, 1, 2, 17, 3, 5, 23, 2, 1, 1, 11, 2, 1, 19, 2, 1, 11, 5, 1, 2, 1, 7, 1, 2, 2, 1, 6, 5, 11, 1, 1, 29, 1, 28, 1, 1, 44, 1, 2, 5, 5, 1, 2, 53, 1, 5, 3, 2, 6, 4, 1, 1, 1, 2, 1, 1, 3, 1, 1, 1, 1, 22, 5, 17, 1, 1, 14, 1, 6, 5, 3, 13, 2, 2, 5, 5, 3, 13, 1, 2, 1, 5, 1, 2, 9, 1, 2, 20, 11, 4, 9, 1, 2, 10, 1, 4, 9, 14, 14, 1, 1, 1, 1, 2, 1, 7, 3, 1, 1, 1, 5, 1, 5, 28, 6, 1, 2, 17, 1, 1, 1, 1, 1, 7, 1, 2, 9]

set_option maxRecDepth 100000 in
theorem len0 : o0.length = 500 := rfl

set_option maxRecDepth 100000 in
theorem k0 : chk 3 o0 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
def o1 : List ℕ :=
  [4, 1, 5, 3, 7, 1, 2, 2, 1, 3, 4, 6, 1, 2, 1, 1, 2, 1, 8, 2, 1, 1, 5, 6, 1, 1, 49, 3, 4, 2, 1, 1, 7, 1, 1, 1, 2, 1, 1, 3, 1, 2, 19, 1, 5, 21, 4, 2, 2, 3, 1, 3, 1, 1, 1, 2, 10, 3, 2, 53, 14, 2, 1, 1, 1, 8, 2, 1, 7, 3, 4, 1, 1, 2, 5, 1, 4, 6, 1, 2, 1, 5, 1, 8, 1, 2, 10, 3, 2, 9, 1, 2, 1, 1, 1, 9, 14, 2, 1, 11, 10, 1, 2, 3, 13, 1, 14, 2, 1, 3, 10, 3, 4, 1, 2, 2, 62, 3, 1, 2, 1, 1, 1, 1, 1, 9, 4, 1, 7, 3, 2, 1, 4, 1, 7, 1, 4, 44, 2, 2, 13, 1, 1, 2, 8, 5, 7, 1, 1, 2, 8, 5, 5, 3, 5, 1, 4, 1, 28, 35, 1, 2, 1, 1, 1, 1, 2, 9, 1, 2, 1, 5, 2, 1, 1, 2, 7, 1, 4, 6, 2, 3, 1, 3, 2, 1, 4, 1, 7, 11, 2, 1, 1, 1, 1, 33, 4, 1, 53, 6, 5, 1, 1, 2, 2, 2, 7, 1, 1, 2, 1, 1, 1, 3, 2, 1, 2, 3, 1, 11, 2, 8, 2, 3, 1, 5, 2, 6, 4, 2, 10, 18, 1, 1, 22, 1, 10, 3, 1, 2, 4, 2, 7, 1, 1, 1, 4, 5, 1, 11, 5, 2, 25, 1, 1, 1, 2, 6, 1, 3, 1, 3, 1, 1, 2, 9, 52, 1, 1, 44, 2, 3, 7, 3, 5, 1, 32, 1, 1, 11, 1, 1, 2, 1, 7, 5, 2, 8, 1, 6, 1, 1, 1, 8, 1, 1, 10, 1, 2, 6, 2, 1, 5, 1, 7, 1, 25, 2, 13, 3, 1, 1, 2, 1, 13, 21, 2, 1, 4, 18, 1, 5, 1, 1, 2, 2, 7, 5, 2, 2, 4, 6, 1, 3, 7, 8, 4, 3, 1, 11, 5, 1, 4, 2, 1, 1, 2, 1, 1, 2, 1, 26, 2, 6, 2, 2, 7, 1, 8, 6, 4, 1, 1, 5, 40, 2, 14, 1, 5, 35, 1, 1, 2, 3, 5, 1, 7, 15, 4, 2, 1, 5, 2, 1, 1, 1, 7, 3, 1, 9, 1, 3, 1, 1, 1, 1, 2, 1, 7, 21, 1, 1, 1, 5, 1, 26, 25, 1, 1, 14, 5, 1, 7, 8, 1, 1, 28, 5, 2, 9, 1, 5, 7, 1, 5, 2, 2, 1, 1, 11, 1, 1, 1, 2, 13, 20, 7, 1, 2, 14, 10, 3, 1, 1, 2, 1, 49, 11, 1, 2, 1, 1, 5, 3, 2, 2, 2, 1, 5, 3, 1, 8, 4, 1, 5, 1, 4, 1, 29, 3, 1, 11, 4, 1, 8, 2, 10, 1, 2, 2, 14, 2, 1, 1, 2, 1, 2, 1, 1, 18, 5, 2, 2, 3, 5, 5, 2, 1, 1, 2]

set_option maxRecDepth 100000 in
theorem len1 : o1.length = 500 := rfl

set_option maxRecDepth 100000 in
theorem k1 : chk 503 o1 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
def o2 : List ℕ :=
  [5, 1, 2, 9, 1, 1, 10, 3, 4, 2, 1, 1, 20, 11, 1, 51, 53, 2, 1, 11, 1, 2, 4, 5, 1, 1, 4, 1, 2, 9, 13, 3, 4, 2, 1, 2, 7, 1, 1, 2, 4, 3, 7, 1, 2, 8, 32, 3, 10, 11, 5, 14, 1, 1, 1, 41, 25, 8, 1, 2, 1, 1, 2, 6, 2, 1, 52, 1, 4, 6, 1, 1, 49, 18, 1, 8, 2, 2, 5, 3, 2, 1, 1, 1, 1, 5, 2, 2, 1, 3, 5, 5, 4, 2, 2, 8, 7, 1, 1, 9, 1, 2, 1, 3, 1, 1, 4, 1, 1, 11, 2, 2, 1, 1, 5, 5, 10, 1, 1, 3, 17, 1, 1, 6, 8, 2, 28, 1, 1, 2, 32, 2, 5, 1, 2, 1, 2, 6, 5, 3, 14, 6, 1, 5, 67, 5, 2, 1, 4, 6, 1, 1, 1, 1, 1, 5, 52, 18, 5, 6, 2, 1, 7, 3, 1, 2, 2, 2, 1, 33, 1, 2, 4, 1, 1, 1, 4, 1, 1, 3, 1, 3, 2, 1, 1, 2, 10, 3, 1, 23, 4, 1, 1, 21, 5, 1, 4, 6, 7, 33, 1, 8, 1, 1, 13, 1, 2, 9, 1, 11, 1, 11, 1, 2, 22, 2, 7, 1, 7, 6, 2, 1, 1, 1, 2, 29, 2, 3, 1, 3, 1, 1, 2, 5, 1, 20, 4, 1, 2, 3, 1, 3, 1, 2, 1, 5, 28, 5, 4, 6, 2, 1, 10, 1, 1, 8, 19, 1, 7, 41, 5, 6, 1, 1, 7, 1, 2, 6, 2, 2, 5, 1, 1, 2, 14, 1, 17, 21, 5, 48, 1, 1, 1, 3, 5, 1, 4, 2, 7, 3, 1, 1, 2, 6, 1, 35, 14, 9, 8, 6, 1, 1, 5, 1, 1, 1, 10, 1, 1, 6, 2, 2, 1, 1, 13, 8, 14, 2, 7, 35, 1, 2, 14, 3, 13, 21, 25, 1, 2, 2, 5, 1, 1, 1, 22, 1, 7, 1, 1, 2, 1, 2, 5, 3, 2, 15, 25, 1, 1, 3, 1, 6, 29, 2, 47, 1, 2, 1, 2, 3, 20, 1, 1, 2, 1, 5, 10, 69, 1, 14, 2, 2, 13, 1, 1, 1, 14, 1, 7, 11, 5, 15, 1, 1, 1, 5, 4, 2, 4, 2, 1, 5, 5, 9, 2, 15, 35, 5, 1, 6, 2, 1, 7, 1, 1, 2, 2, 1, 1, 3, 4, 1, 1, 2, 7, 1, 4, 1, 1, 2, 10, 1, 1, 2, 32, 1, 62, 1, 4, 2, 1, 3, 10, 18, 5, 8, 2, 3, 5, 3, 1, 2, 19, 1, 1, 26, 2, 1, 2, 3, 1, 3, 1, 8, 2, 1, 17, 5, 4, 2, 4, 1, 10, 1, 2, 9, 19, 1, 5, 3, 13, 1, 1, 3, 49, 5, 2, 8, 1, 11, 1, 1, 4, 1, 2, 1, 7, 3, 5, 2, 4, 1, 1, 5, 8, 1, 4, 2, 7, 3]

set_option maxRecDepth 100000 in
theorem len2 : o2.length = 500 := rfl

set_option maxRecDepth 100000 in
theorem k2 : chk 1003 o2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
def o3 : List ℕ :=
  [1, 8, 1, 1, 1, 1, 7, 2, 4, 2, 10, 3, 2, 1, 1, 2, 7, 3, 1, 6, 1, 3, 20, 18, 22, 1, 2, 2, 1, 3, 1, 2, 1, 6, 5, 5, 4, 2, 1, 36, 13, 5, 2, 1, 1, 1, 7, 1, 1, 2, 1, 5, 1, 3, 7, 1, 2, 1, 13, 11, 4, 1, 2, 2, 5, 1, 4, 8, 2, 3, 10, 1, 1, 2, 1, 1, 10, 3, 4, 6, 29, 1, 7, 18, 1, 8, 4, 2, 5, 18, 2, 15, 1, 1, 1, 1, 2, 1, 1, 2, 13, 18, 1, 1, 14, 2, 10, 5, 1, 2, 8, 2, 35, 3, 5, 2, 2, 5, 1, 3, 4, 1, 2, 1, 5, 5, 7, 1, 4, 3, 5, 3, 1, 2, 1, 9, 7, 1, 4, 2, 25, 1, 1, 1, 2, 1, 2, 3, 1, 33, 1, 2, 2, 1, 1, 1, 2, 6, 4, 3, 1, 18, 1, 2, 1, 1, 17, 1, 1, 9, 2, 1, 1, 3, 5, 2, 34, 1, 5, 11, 8, 1, 2, 2, 1, 5, 2, 6, 8, 11, 1, 1, 7, 1, 14, 5, 10, 1, 1, 6, 1, 3, 1, 3, 1, 2, 2, 3, 7, 33, 2, 6, 2, 1, 7, 1, 25, 2, 8, 2, 1, 1, 2, 2, 1, 9, 10, 1, 5, 6, 1, 2, 10, 5, 1, 2, 2, 2, 13, 11, 1, 1, 1, 1, 5, 26, 4, 44, 2, 3, 5, 1, 7, 2, 2, 1, 35, 1, 1, 14, 4, 2, 5, 1, 8, 1, 4, 1, 5, 11, 2, 8, 1, 5, 5, 1, 2, 6, 8, 3, 1, 1, 2, 2, 2, 20, 10, 5, 4, 14, 2, 1, 5, 1, 7, 1, 14, 1, 7, 3, 1, 8, 1, 1, 1, 41, 2, 2, 1, 2, 1, 1, 1, 6, 1, 5, 35, 3, 2, 2, 4, 1, 7, 1, 1, 1, 4, 3, 5, 3, 4, 1, 1, 1, 5, 5, 7, 1, 1, 2, 1, 1, 7, 8, 34, 2, 7, 5, 4, 86, 1, 6, 1, 18, 1, 1, 2, 5, 1, 3, 10, 1, 2, 6, 13, 21, 2, 2, 22, 3, 10, 11, 1, 6, 29, 5, 17, 1, 1, 9, 1, 1, 1, 1, 1, 2, 25, 1, 20, 11, 2, 14, 1, 2, 1, 1, 4, 6, 1, 3, 10, 1, 5, 1, 2, 2, 7, 20, 4, 6, 1, 1, 1, 3, 1, 9, 4, 8, 5, 36, 2, 2, 2, 2, 1, 1, 2, 2, 1, 3, 5, 1, 4, 1, 8, 1, 10, 5, 1, 6, 1, 2, 10, 20, 1, 1, 2, 1, 1, 11, 1, 1, 4, 1, 1, 5, 10, 1, 1, 6, 13, 26, 4, 1, 2, 1, 7, 3, 5, 2, 4, 11, 1, 1, 2, 23, 4, 1, 10, 3, 10, 8, 1, 2, 13, 21, 10, 2, 19, 6, 10, 1, 2, 1, 22, 8, 10, 3, 8, 2]

set_option maxRecDepth 100000 in
theorem len3 : o3.length = 500 := rfl

set_option maxRecDepth 100000 in
theorem k3 : chk 1503 o3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
def o4 : List ℕ :=
  [1, 1, 43, 18, 14, 2, 14, 1, 5, 3, 1, 2, 1, 1, 7, 1, 2, 2, 2, 3, 1, 11, 1, 15, 1, 2, 10, 1, 1, 2, 2, 1, 17, 3, 5, 1, 2, 6, 1, 3, 5, 1, 1, 3, 7, 1, 2, 6, 1, 2, 5, 5, 1, 8, 8, 1, 7, 3, 2, 6, 2, 3, 7, 1, 1, 1, 2, 3, 1, 3, 1, 1, 14, 5, 1, 20, 7, 2, 22, 6, 1, 5, 5, 1, 2, 1, 28, 1, 1, 2, 1, 3, 28, 1, 5, 29, 4, 1, 1, 3, 2, 1, 8, 1, 7, 1, 4, 1, 22, 2, 1, 3, 1, 9, 14, 1, 10, 1, 1, 6, 1, 3, 1, 21, 1, 2, 4, 1, 5, 3, 1, 6, 8, 3, 5, 5, 7, 54, 1, 2, 1, 20, 2, 2, 2, 2, 7, 1, 1, 6, 22, 3, 28, 3, 1, 1, 4, 2, 1, 36, 8, 1, 4, 3, 13, 5, 4, 9, 2, 2, 35, 1, 8, 8, 1, 2, 7, 3, 2, 2, 1, 1, 1, 26, 5, 1, 4, 1, 1, 33, 1, 1, 2, 2, 5, 5, 2, 1, 2, 3, 1, 3, 5, 6, 1, 5, 7, 5, 10, 2, 1, 2, 5, 3, 2, 1, 2, 1, 1, 18, 2, 2, 1, 3, 1, 41, 4, 1, 1, 2, 5, 1, 1, 6, 1, 8, 74, 1, 5, 6, 2, 14, 1, 1, 5, 2, 2, 3, 7, 18, 4, 1, 1, 2, 5, 35, 4, 1, 1, 6, 17, 1, 1, 2, 22, 1, 17, 3, 2, 14, 85, 2, 1, 1, 1, 1, 2, 2, 1, 3, 4, 14, 2, 1, 7, 1, 2, 1, 1, 9, 10, 3, 1, 8, 2, 2, 17, 1, 2, 6, 1, 1, 7, 1, 5, 9, 34, 2, 13, 3, 8, 39, 4, 1, 1, 5, 2, 1, 1, 3, 1, 1, 5, 1, 2, 1, 7, 11, 1, 23, 1, 1, 10, 5, 28, 1, 53, 1, 5, 18, 1, 2, 4, 3, 1, 1, 2, 8, 19, 6, 1, 3, 4, 2, 1, 2, 7, 1, 4, 6, 2, 3, 13, 3, 2, 1, 14, 1, 17, 3, 2, 1, 8, 1, 1, 21, 28, 6, 2, 2, 5, 1, 2, 8, 1, 2, 7, 3, 2, 2, 1, 2, 7, 1, 5, 1, 4, 11, 28, 11, 1, 1, 1, 5, 1, 20, 2, 1, 19, 3, 1, 11, 1, 1, 8, 1, 7, 30, 8, 2, 2, 2, 7, 3, 8, 1, 2, 2, 5, 11, 1, 15, 4, 1, 1, 21, 35, 6, 1, 3, 10, 1, 1, 44, 34, 2, 52, 1, 1, 23, 2, 2, 7, 3, 1, 2, 14, 9, 5, 18, 4, 6, 1, 2, 5, 5, 2, 8, 1, 6, 1, 3, 2, 2, 22, 1, 10, 3, 5, 2, 2, 1, 5, 1, 1, 8, 14, 5, 5, 3, 1, 1, 2, 1, 1, 20, 4, 1, 2, 6]

set_option maxRecDepth 100000 in
theorem len4 : o4.length = 500 := rfl

set_option maxRecDepth 100000 in
theorem k4 : chk 2003 o4 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
def o5 : List ℕ :=
  [1, 11, 5, 1, 29, 1, 62, 1, 2, 6, 1, 1, 5, 1, 1, 2, 38, 1, 1, 30, 2, 2, 1, 1, 43, 1, 4, 1, 1, 2, 13, 3, 1, 1, 14, 2, 7, 11, 1, 48, 2, 3, 5, 11, 1, 1, 2, 1, 5, 3, 2, 8, 8, 3, 1, 1, 7, 2, 1, 2, 1, 1, 2, 2, 1, 1, 7, 3, 2, 9, 1, 5, 1, 1, 29, 2, 2, 2, 1, 18, 4, 2, 1, 1, 1, 33, 4, 6, 2, 2, 13, 5, 2, 2, 1, 1, 10, 3, 2, 2, 4, 5, 5, 1, 2, 1, 2, 1, 5, 11, 2, 1, 25, 3, 5, 1, 2, 2, 2, 2, 1, 3, 1, 1, 1, 1, 17, 21, 10, 2, 2, 1, 5, 1, 2, 15, 4, 1, 7, 3, 1, 2, 1, 1, 7, 41, 4, 1, 1, 2, 5, 5, 1, 9, 22, 9, 35, 11, 4, 2, 2, 5, 1, 3, 7, 2, 14, 1, 1, 128, 1, 44, 4, 3, 28, 20, 10, 1, 95, 3, 5, 3, 1, 9, 1, 9, 10, 1, 4, 6, 2, 1, 7, 1, 1, 1, 14, 2, 1, 3, 2, 1, 2, 1, 7, 1, 14, 15, 2, 6, 5, 5, 4, 1, 22, 20, 7, 18, 1, 6, 1, 1, 5, 3, 1, 8, 19, 2, 1, 21, 5, 2, 8, 2, 1, 5, 2, 1, 1, 2, 20, 1, 1, 1, 8, 1, 35, 3, 4, 2, 2, 5, 1, 18, 1, 1, 4, 2, 7, 3, 1, 1, 1, 1, 5, 5, 7, 8, 1, 2, 1, 3, 2, 2, 1, 23, 28, 11, 2, 6, 2, 5, 1, 3, 2, 1, 4, 1, 13, 3, 1, 6, 8, 1, 1, 5, 10, 2, 4, 2, 35, 5, 4, 2, 1, 1, 35, 1, 1, 9, 4, 3, 1, 1, 2, 56, 14, 3, 1, 3, 1, 8, 19, 8, 5, 41, 2, 2, 2, 2, 20, 1, 2, 39, 14, 1, 7, 5, 1, 6, 1, 11, 17, 1, 1, 1, 2, 2, 5, 3, 5, 29, 1, 3, 5, 1, 2, 6, 1, 9, 5, 3, 2, 1, 1, 8, 10, 1, 5, 6, 4, 2, 1, 1, 1, 2, 4, 8, 1, 3, 1, 2, 2, 3, 5, 1, 14, 1, 4, 18, 1, 1, 5, 2, 1, 1, 7, 1, 2, 6, 1, 2, 1, 3, 1, 8, 2, 2, 1, 18, 1, 1, 4, 1, 13, 1, 2, 6, 1, 9, 5, 5, 4, 2, 1, 1, 28, 3, 2, 6, 4, 2, 1, 1, 2, 9, 4, 1, 1, 3, 2, 1, 2, 1, 1, 21, 32, 1, 2, 2, 10, 1, 1, 1, 2, 5, 17, 3, 4, 56, 1, 3, 1, 5, 5, 15, 2, 3, 28, 36, 13, 2, 1, 2, 1, 1, 7, 8, 1, 3, 35, 1, 2, 2, 8, 1, 10, 1, 1, 9, 19, 2, 5, 18, 2, 23, 4, 1]

set_option maxRecDepth 100000 in
theorem len5 : o5.length = 498 := rfl

set_option maxRecDepth 100000 in
theorem k5 : chk 2503 o5 = true := by
  decide +kernel

theorem step : OMA.R_oeis_a238643_R1.H1 := by
  intro n h1 h2
  by_cases e0 : n < 503
  · exact chk_sound o0 3 k0 n (by omega) (by rw [len0]; omega)
  by_cases e1 : n < 1003
  · exact chk_sound o1 503 k1 n (by omega) (by rw [len1]; omega)
  by_cases e2 : n < 1503
  · exact chk_sound o2 1003 k2 n (by omega) (by rw [len2]; omega)
  by_cases e3 : n < 2003
  · exact chk_sound o3 1503 k3 n (by omega) (by rw [len3]; omega)
  by_cases e4 : n < 2503
  · exact chk_sound o4 2003 k4 n (by omega) (by rw [len4]; omega)
  by_cases e5 : n < 3001
  · exact chk_sound o5 2503 k5 n (by omega) (by rw [len5]; omega)
  omega

end OMA.A238643H1

theorem OMA.solution : OMA.R_oeis_a238643_R1.H1 := OMA.A238643H1.step
