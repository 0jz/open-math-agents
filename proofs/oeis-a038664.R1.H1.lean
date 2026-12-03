import OMAReductions.R_oeis_a038664_R1
import Mathlib

/-! Step H1 of oeis-a038664.R1: for `1 ≤ n ≤ 40` there are consecutive primes `p`, `p + 2 n`; the file
gives `p`, and trial division (`isPB`, sound by `Nat.prime_def_le_sqrt`) checks `p`, `p + 2 n` prime
and every number strictly between them composite. -/

namespace OMA.A038664H1

open OMA.S_oeis_a038664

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

def ok (n p : ℕ) : Bool :=
  isPB p && isPB (p + 2 * n) && (List.range' (p + 1) (2 * n - 1)).all (fun q => !isPB q)

theorem ok_sound (n p : ℕ) (h : ok n p = true) : 1 ≤ n → ∃ p : ℕ, Nat.Prime p ∧
    Nat.Prime (p + 2 * n) ∧ ∀ q : ℕ, p < q → q < p + 2 * n → ¬Nat.Prime q := by
  intro hn
  simp only [ok, Bool.and_eq_true, List.all_eq_true, List.mem_range'_1, Bool.not_eq_true'] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨p, (isPB_iff _).mp h1, (isPB_iff _).mp h2, fun q hq1 hq2 hq => ?_⟩
  have := h3 q ⟨by omega, by omega⟩
  rw [(isPB_iff q).mpr hq] at this
  exact absurd this (by decide)

def chk : ℕ → List (ℕ) → Bool
  | _, [] => true
  | n, w :: ws => ok n w && chk (n + 1) ws

theorem chk_sound : ∀ (ws : List (ℕ)) (n : ℕ), chk n ws = true → ∀ m, n ≤ m →
    m < n + ws.length → 1 ≤ m → ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 2 * m) ∧ ∀ q : ℕ, p < q → q < p + 2 * m → ¬Nat.Prime q := by
  intro ws
  induction ws with
  | nil => intro n _ m h1 h2; simp at h2; omega
  | cons w ws ih =>
    intro n h m h1 h2
    simp only [chk, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with e | e
    · subst e; exact ok_sound _ w h.1
    · exact ih (n + 1) h.2 m (by omega) (by simp at h2; omega)

set_option maxRecDepth 100000 in
def o : List (ℕ) :=
  [3, 7, 23, 89, 139, 199, 113, 1831, 523, 887, 1129, 1669, 2477, 2971, 4297, 5591, 1327, 9551, 30593, 19333, 16141, 15683, 81463, 28229, 31907, 19609, 35617, 82073, 44293, 43331, 34061, 89689, 162143, 134513, 173359, 31397, 404597, 212701, 188029, 542603]

set_option maxRecDepth 100000 in
theorem len : o.length = 40 := rfl

set_option maxRecDepth 100000 in
theorem k : chk 1 o = true := by
  decide +kernel

theorem step : OMA.R_oeis_a038664_R1.H1 := by
  intro n h1 h2
  exact chk_sound o 1 k n h1 (by rw [len]; omega) h1

end OMA.A038664H1

theorem OMA.solution : OMA.R_oeis_a038664_R1.H1 := OMA.A038664H1.step
