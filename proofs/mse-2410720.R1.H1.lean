import OMAReductions.R_mse_2410720_R1
import Mathlib

-- Step mse-2410720.R1.H1: for each m <= 2000 the kernel finds e < m with m^2+e^2 prime (trial division up to the square root, in chunks).

namespace OMAHelp_np
def noDiv (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | f + 1, m => if n < m * m then true else if n % m = 0 then false else noDiv n f (m + 1)
lemma noDiv_spec (n : ℕ) : ∀ f m, noDiv n f m = true → n < (m + f) * (m + f) →
    ∀ d, m ≤ d → d * d ≤ n → ¬ d ∣ n := by
  intro f
  induction f with
  | zero =>
    intro m _ h d hd hdd _
    have : m * m ≤ d * d := Nat.mul_le_mul hd hd
    simp at h
    omega
  | succ f ih =>
    intro m hnd h d hd hdd hdvd
    simp only [noDiv] at hnd
    by_cases h1 : n < m * m
    · have : m * m ≤ d * d := Nat.mul_le_mul hd hd
      omega
    · rw [if_neg h1] at hnd
      by_cases h2 : n % m = 0
      · rw [if_pos h2] at hnd; exact Bool.noConfusion hnd
      · rw [if_neg h2] at hnd
        rcases Nat.eq_or_lt_of_le hd with h3 | h3
        · subst h3; exact h2 (Nat.mod_eq_zero_of_dvd hdvd)
        · exact ih (m + 1) hnd (by rw [show m + 1 + f = m + (f + 1) by omega]; exact h) d h3 hdd hdvd
def isP (n : ℕ) : Bool := decide (2 ≤ n) && noDiv n n 2
lemma prime_of_isP {n : ℕ} (h : isP n = true) : n.Prime := by
  simp only [isP, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, h⟩ := h
  by_contra hp
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  have hpr := Nat.minFac_prime (show n ≠ 1 by omega)
  refine noDiv_spec n n 2 h (by nlinarith) n.minFac hpr.two_le (by rw [← sq]; exact hsq) (Nat.minFac_dvd n)
lemma noDiv_of_prime {n : ℕ} (hp : n.Prime) : ∀ f m, 2 ≤ m → noDiv n f m = true := by
  intro f
  induction f with
  | zero => intro m _; rfl
  | succ f ih =>
    intro m hm
    simp only [noDiv]
    by_cases h1 : n < m * m
    · rw [if_pos h1]
    · rw [if_neg h1]
      by_cases h2 : n % m = 0
      · exfalso
        have hmn : m < n := by nlinarith
        rcases hp.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero h2) with h | h <;> omega
      · rw [if_neg h2]; exact ih (m + 1) (by omega)
lemma isP_of_prime {n : ℕ} (hp : n.Prime) : isP n = true := by
  simp only [isP, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hp.two_le, noDiv_of_prime hp n 2 le_rfl⟩
lemma prime_iff_isP (n : ℕ) : n.Prime ↔ isP n = true := ⟨isP_of_prime, prime_of_isP⟩
end OMAHelp_np
namespace OMAHelp_np
lemma ext_range (Q : ℕ → Prop) (a C : ℕ) (h1 : ∀ n < a, Q n) (h2 : ∀ i < C, Q (a + i)) :
    ∀ n < a + C, Q n := by
  intro n hn
  by_cases h : n < a
  · exact h1 n h
  · have := h2 (n - a) (by omega)
    rwa [show a + (n - a) = n by omega] at this
end OMAHelp_np

open OMAHelp_np in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mse_2410720_R1.H1 := by
  have r0 : ∀ n < 0, (fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true) n := fun n h => absurd h (by omega)
  have r1 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 0 165 r0 (by decide +kernel)
  have r2 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 165 73 r1 (by decide +kernel)
  have r3 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 238 52 r2 (by decide +kernel)
  have r4 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 290 49 r3 (by decide +kernel)
  have r5 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 339 42 r4 (by decide +kernel)
  have r6 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 381 38 r5 (by decide +kernel)
  have r7 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 419 37 r6 (by decide +kernel)
  have r8 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 456 33 r7 (by decide +kernel)
  have r9 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 489 30 r8 (by decide +kernel)
  have r10 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 519 27 r9 (by decide +kernel)
  have r11 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 546 25 r10 (by decide +kernel)
  have r12 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 571 23 r11 (by decide +kernel)
  have r13 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 594 27 r12 (by decide +kernel)
  have r14 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 621 22 r13 (by decide +kernel)
  have r15 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 643 21 r14 (by decide +kernel)
  have r16 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 664 23 r15 (by decide +kernel)
  have r17 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 687 24 r16 (by decide +kernel)
  have r18 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 711 21 r17 (by decide +kernel)
  have r19 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 732 21 r18 (by decide +kernel)
  have r20 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 753 19 r19 (by decide +kernel)
  have r21 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 772 20 r20 (by decide +kernel)
  have r22 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 792 18 r21 (by decide +kernel)
  have r23 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 810 16 r22 (by decide +kernel)
  have r24 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 826 19 r23 (by decide +kernel)
  have r25 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 845 17 r24 (by decide +kernel)
  have r26 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 862 14 r25 (by decide +kernel)
  have r27 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 876 16 r26 (by decide +kernel)
  have r28 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 892 18 r27 (by decide +kernel)
  have r29 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 910 14 r28 (by decide +kernel)
  have r30 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 924 14 r29 (by decide +kernel)
  have r31 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 938 17 r30 (by decide +kernel)
  have r32 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 955 15 r31 (by decide +kernel)
  have r33 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 970 16 r32 (by decide +kernel)
  have r34 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 986 16 r33 (by decide +kernel)
  have r35 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1002 16 r34 (by decide +kernel)
  have r36 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1018 13 r35 (by decide +kernel)
  have r37 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1031 13 r36 (by decide +kernel)
  have r38 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1044 14 r37 (by decide +kernel)
  have r39 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1058 14 r38 (by decide +kernel)
  have r40 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1072 14 r39 (by decide +kernel)
  have r41 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1086 13 r40 (by decide +kernel)
  have r42 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1099 13 r41 (by decide +kernel)
  have r43 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1112 14 r42 (by decide +kernel)
  have r44 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1126 12 r43 (by decide +kernel)
  have r45 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1138 14 r44 (by decide +kernel)
  have r46 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1152 10 r45 (by decide +kernel)
  have r47 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1162 10 r46 (by decide +kernel)
  have r48 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1172 11 r47 (by decide +kernel)
  have r49 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1183 13 r48 (by decide +kernel)
  have r50 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1196 12 r49 (by decide +kernel)
  have r51 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1208 11 r50 (by decide +kernel)
  have r52 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1219 9 r51 (by decide +kernel)
  have r53 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1228 13 r52 (by decide +kernel)
  have r54 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1241 10 r53 (by decide +kernel)
  have r55 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1251 14 r54 (by decide +kernel)
  have r56 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1265 14 r55 (by decide +kernel)
  have r57 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1279 10 r56 (by decide +kernel)
  have r58 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1289 11 r57 (by decide +kernel)
  have r59 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1300 13 r58 (by decide +kernel)
  have r60 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1313 11 r59 (by decide +kernel)
  have r61 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1324 8 r60 (by decide +kernel)
  have r62 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1332 12 r61 (by decide +kernel)
  have r63 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1344 13 r62 (by decide +kernel)
  have r64 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1357 12 r63 (by decide +kernel)
  have r65 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1369 11 r64 (by decide +kernel)
  have r66 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1380 11 r65 (by decide +kernel)
  have r67 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1391 12 r66 (by decide +kernel)
  have r68 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1403 11 r67 (by decide +kernel)
  have r69 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1414 12 r68 (by decide +kernel)
  have r70 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1426 10 r69 (by decide +kernel)
  have r71 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1436 10 r70 (by decide +kernel)
  have r72 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1446 11 r71 (by decide +kernel)
  have r73 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1457 11 r72 (by decide +kernel)
  have r74 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1468 10 r73 (by decide +kernel)
  have r75 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1478 10 r74 (by decide +kernel)
  have r76 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1488 9 r75 (by decide +kernel)
  have r77 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1497 8 r76 (by decide +kernel)
  have r78 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1505 9 r77 (by decide +kernel)
  have r79 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1514 11 r78 (by decide +kernel)
  have r80 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1525 10 r79 (by decide +kernel)
  have r81 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1535 9 r80 (by decide +kernel)
  have r82 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1544 9 r81 (by decide +kernel)
  have r83 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1553 9 r82 (by decide +kernel)
  have r84 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1562 9 r83 (by decide +kernel)
  have r85 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1571 8 r84 (by decide +kernel)
  have r86 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1579 11 r85 (by decide +kernel)
  have r87 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1590 8 r86 (by decide +kernel)
  have r88 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1598 7 r87 (by decide +kernel)
  have r89 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1605 9 r88 (by decide +kernel)
  have r90 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1614 10 r89 (by decide +kernel)
  have r91 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1624 9 r90 (by decide +kernel)
  have r92 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1633 10 r91 (by decide +kernel)
  have r93 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1643 11 r92 (by decide +kernel)
  have r94 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1654 9 r93 (by decide +kernel)
  have r95 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1663 9 r94 (by decide +kernel)
  have r96 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1672 10 r95 (by decide +kernel)
  have r97 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1682 8 r96 (by decide +kernel)
  have r98 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1690 5 r97 (by decide +kernel)
  have r99 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1695 8 r98 (by decide +kernel)
  have r100 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1703 10 r99 (by decide +kernel)
  have r101 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1713 8 r100 (by decide +kernel)
  have r102 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1721 8 r101 (by decide +kernel)
  have r103 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1729 9 r102 (by decide +kernel)
  have r104 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1738 8 r103 (by decide +kernel)
  have r105 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1746 8 r104 (by decide +kernel)
  have r106 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1754 9 r105 (by decide +kernel)
  have r107 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1763 10 r106 (by decide +kernel)
  have r108 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1773 10 r107 (by decide +kernel)
  have r109 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1783 10 r108 (by decide +kernel)
  have r110 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1793 9 r109 (by decide +kernel)
  have r111 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1802 6 r110 (by decide +kernel)
  have r112 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1808 7 r111 (by decide +kernel)
  have r113 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1815 9 r112 (by decide +kernel)
  have r114 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1824 8 r113 (by decide +kernel)
  have r115 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1832 7 r114 (by decide +kernel)
  have r116 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1839 8 r115 (by decide +kernel)
  have r117 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1847 7 r116 (by decide +kernel)
  have r118 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1854 9 r117 (by decide +kernel)
  have r119 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1863 8 r118 (by decide +kernel)
  have r120 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1871 6 r119 (by decide +kernel)
  have r121 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1877 9 r120 (by decide +kernel)
  have r122 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1886 7 r121 (by decide +kernel)
  have r123 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1893 7 r122 (by decide +kernel)
  have r124 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1900 7 r123 (by decide +kernel)
  have r125 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1907 7 r124 (by decide +kernel)
  have r126 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1914 8 r125 (by decide +kernel)
  have r127 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1922 8 r126 (by decide +kernel)
  have r128 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1930 6 r127 (by decide +kernel)
  have r129 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1936 7 r128 (by decide +kernel)
  have r130 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1943 7 r129 (by decide +kernel)
  have r131 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1950 7 r130 (by decide +kernel)
  have r132 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1957 8 r131 (by decide +kernel)
  have r133 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1965 8 r132 (by decide +kernel)
  have r134 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1973 8 r133 (by decide +kernel)
  have r135 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1981 7 r134 (by decide +kernel)
  have r136 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1988 8 r135 (by decide +kernel)
  have r137 := ext_range ((fun m => 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true)) 1996 5 r136 (by decide +kernel)
  have key : ∀ m < 2001, 2 ≤ m → ∃ e < m, 0 < e ∧ isP (m ^ 2 + e ^ 2) = true := fun n hn => r137 n (by omega)
  intro m h2 hm
  obtain ⟨e, he, he0, hp⟩ := key m (by omega) h2
  exact ⟨e, he0, he, prime_of_isP hp⟩
