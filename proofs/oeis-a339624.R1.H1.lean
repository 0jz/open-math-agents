import OMAReductions.R_oeis_a339624_R1
import Mathlib

/-!
Step `oeis-a339624.R1.H1`.

The Simmons palindrome conjecture on the box `n ∈ [2, 25]`, `k ∈ [5, 12]`: none of the 192 powers
`n ^ k` is a base-10 palindrome (the largest is `25 ^ 12 < 6 * 10 ^ 13`). `Pal` unfolds to an
equality of digit lists, which `decide` evaluates literally in every case.

-/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_oeis_a339624_R1.H1 := by
  intro n hn k hk
  obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
  obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
  interval_cases n
  · interval_cases k
    · show ¬ ((Nat.digits 10 (2 ^ 5)).reverse = Nat.digits 10 (2 ^ 5))
      decide
    · show ¬ ((Nat.digits 10 (2 ^ 6)).reverse = Nat.digits 10 (2 ^ 6))
      decide
    · show ¬ ((Nat.digits 10 (2 ^ 7)).reverse = Nat.digits 10 (2 ^ 7))
      decide
    · show ¬ ((Nat.digits 10 (2 ^ 8)).reverse = Nat.digits 10 (2 ^ 8))
      decide
    · show ¬ ((Nat.digits 10 (2 ^ 9)).reverse = Nat.digits 10 (2 ^ 9))
      decide
    · show ¬ ((Nat.digits 10 (2 ^ 10)).reverse = Nat.digits 10 (2 ^ 10))
      decide
    · show ¬ ((Nat.digits 10 (2 ^ 11)).reverse = Nat.digits 10 (2 ^ 11))
      decide
    · show ¬ ((Nat.digits 10 (2 ^ 12)).reverse = Nat.digits 10 (2 ^ 12))
      decide
  · interval_cases k
    · show ¬ ((Nat.digits 10 (3 ^ 5)).reverse = Nat.digits 10 (3 ^ 5))
      decide
    · show ¬ ((Nat.digits 10 (3 ^ 6)).reverse = Nat.digits 10 (3 ^ 6))
      decide
    · show ¬ ((Nat.digits 10 (3 ^ 7)).reverse = Nat.digits 10 (3 ^ 7))
      decide
    · show ¬ ((Nat.digits 10 (3 ^ 8)).reverse = Nat.digits 10 (3 ^ 8))
      decide
    · show ¬ ((Nat.digits 10 (3 ^ 9)).reverse = Nat.digits 10 (3 ^ 9))
      decide
    · show ¬ ((Nat.digits 10 (3 ^ 10)).reverse = Nat.digits 10 (3 ^ 10))
      decide
    · show ¬ ((Nat.digits 10 (3 ^ 11)).reverse = Nat.digits 10 (3 ^ 11))
      decide
    · show ¬ ((Nat.digits 10 (3 ^ 12)).reverse = Nat.digits 10 (3 ^ 12))
      decide
  · interval_cases k
    · show ¬ ((Nat.digits 10 (4 ^ 5)).reverse = Nat.digits 10 (4 ^ 5))
      decide
    · show ¬ ((Nat.digits 10 (4 ^ 6)).reverse = Nat.digits 10 (4 ^ 6))
      decide
    · show ¬ ((Nat.digits 10 (4 ^ 7)).reverse = Nat.digits 10 (4 ^ 7))
      decide
    · show ¬ ((Nat.digits 10 (4 ^ 8)).reverse = Nat.digits 10 (4 ^ 8))
      decide
    · show ¬ ((Nat.digits 10 (4 ^ 9)).reverse = Nat.digits 10 (4 ^ 9))
      decide
    · show ¬ ((Nat.digits 10 (4 ^ 10)).reverse = Nat.digits 10 (4 ^ 10))
      decide
    · show ¬ ((Nat.digits 10 (4 ^ 11)).reverse = Nat.digits 10 (4 ^ 11))
      decide
    · show ¬ ((Nat.digits 10 (4 ^ 12)).reverse = Nat.digits 10 (4 ^ 12))
      decide
  · interval_cases k
    · show ¬ ((Nat.digits 10 (5 ^ 5)).reverse = Nat.digits 10 (5 ^ 5))
      decide
    · show ¬ ((Nat.digits 10 (5 ^ 6)).reverse = Nat.digits 10 (5 ^ 6))
      decide
    · show ¬ ((Nat.digits 10 (5 ^ 7)).reverse = Nat.digits 10 (5 ^ 7))
      decide
    · show ¬ ((Nat.digits 10 (5 ^ 8)).reverse = Nat.digits 10 (5 ^ 8))
      decide
    · show ¬ ((Nat.digits 10 (5 ^ 9)).reverse = Nat.digits 10 (5 ^ 9))
      decide
    · show ¬ ((Nat.digits 10 (5 ^ 10)).reverse = Nat.digits 10 (5 ^ 10))
      decide
    · show ¬ ((Nat.digits 10 (5 ^ 11)).reverse = Nat.digits 10 (5 ^ 11))
      decide
    · show ¬ ((Nat.digits 10 (5 ^ 12)).reverse = Nat.digits 10 (5 ^ 12))
      decide
  · interval_cases k
    · show ¬ ((Nat.digits 10 (6 ^ 5)).reverse = Nat.digits 10 (6 ^ 5))
      decide
    · show ¬ ((Nat.digits 10 (6 ^ 6)).reverse = Nat.digits 10 (6 ^ 6))
      decide
    · show ¬ ((Nat.digits 10 (6 ^ 7)).reverse = Nat.digits 10 (6 ^ 7))
      decide
    · show ¬ ((Nat.digits 10 (6 ^ 8)).reverse = Nat.digits 10 (6 ^ 8))
      decide
    · show ¬ ((Nat.digits 10 (6 ^ 9)).reverse = Nat.digits 10 (6 ^ 9))
      decide
    · show ¬ ((Nat.digits 10 (6 ^ 10)).reverse = Nat.digits 10 (6 ^ 10))
      decide
    · show ¬ ((Nat.digits 10 (6 ^ 11)).reverse = Nat.digits 10 (6 ^ 11))
      decide
    · show ¬ ((Nat.digits 10 (6 ^ 12)).reverse = Nat.digits 10 (6 ^ 12))
      decide
  · interval_cases k
    · show ¬ ((Nat.digits 10 (7 ^ 5)).reverse = Nat.digits 10 (7 ^ 5))
      decide
    · show ¬ ((Nat.digits 10 (7 ^ 6)).reverse = Nat.digits 10 (7 ^ 6))
      decide
    · show ¬ ((Nat.digits 10 (7 ^ 7)).reverse = Nat.digits 10 (7 ^ 7))
      decide
    · show ¬ ((Nat.digits 10 (7 ^ 8)).reverse = Nat.digits 10 (7 ^ 8))
      decide
    · show ¬ ((Nat.digits 10 (7 ^ 9)).reverse = Nat.digits 10 (7 ^ 9))
      decide
    · show ¬ ((Nat.digits 10 (7 ^ 10)).reverse = Nat.digits 10 (7 ^ 10))
      decide
    · show ¬ ((Nat.digits 10 (7 ^ 11)).reverse = Nat.digits 10 (7 ^ 11))
      decide
    · show ¬ ((Nat.digits 10 (7 ^ 12)).reverse = Nat.digits 10 (7 ^ 12))
      decide
  · interval_cases k
    · show ¬ ((Nat.digits 10 (8 ^ 5)).reverse = Nat.digits 10 (8 ^ 5))
      decide
    · show ¬ ((Nat.digits 10 (8 ^ 6)).reverse = Nat.digits 10 (8 ^ 6))
      decide
    · show ¬ ((Nat.digits 10 (8 ^ 7)).reverse = Nat.digits 10 (8 ^ 7))
      decide
    · show ¬ ((Nat.digits 10 (8 ^ 8)).reverse = Nat.digits 10 (8 ^ 8))
      decide
    · show ¬ ((Nat.digits 10 (8 ^ 9)).reverse = Nat.digits 10 (8 ^ 9))
      decide
    · show ¬ ((Nat.digits 10 (8 ^ 10)).reverse = Nat.digits 10 (8 ^ 10))
      decide
    · show ¬ ((Nat.digits 10 (8 ^ 11)).reverse = Nat.digits 10 (8 ^ 11))
      decide
    · show ¬ ((Nat.digits 10 (8 ^ 12)).reverse = Nat.digits 10 (8 ^ 12))
      decide
  · interval_cases k
    · show ¬ ((Nat.digits 10 (9 ^ 5)).reverse = Nat.digits 10 (9 ^ 5))
      decide
    · show ¬ ((Nat.digits 10 (9 ^ 6)).reverse = Nat.digits 10 (9 ^ 6))
      decide
    · show ¬ ((Nat.digits 10 (9 ^ 7)).reverse = Nat.digits 10 (9 ^ 7))
      decide
    · show ¬ ((Nat.digits 10 (9 ^ 8)).reverse = Nat.digits 10 (9 ^ 8))
      decide
    · show ¬ ((Nat.digits 10 (9 ^ 9)).reverse = Nat.digits 10 (9 ^ 9))
      decide
    · show ¬ ((Nat.digits 10 (9 ^ 10)).reverse = Nat.digits 10 (9 ^ 10))
      decide
    · show ¬ ((Nat.digits 10 (9 ^ 11)).reverse = Nat.digits 10 (9 ^ 11))
      decide
    · show ¬ ((Nat.digits 10 (9 ^ 12)).reverse = Nat.digits 10 (9 ^ 12))
      decide
  · interval_cases k
    · show ¬ ((Nat.digits 10 (10 ^ 5)).reverse = Nat.digits 10 (10 ^ 5))
      decide
    · show ¬ ((Nat.digits 10 (10 ^ 6)).reverse = Nat.digits 10 (10 ^ 6))
      decide
    · show ¬ ((Nat.digits 10 (10 ^ 7)).reverse = Nat.digits 10 (10 ^ 7))
      decide
    · show ¬ ((Nat.digits 10 (10 ^ 8)).reverse = Nat.digits 10 (10 ^ 8))
      decide
    · show ¬ ((Nat.digits 10 (10 ^ 9)).reverse = Nat.digits 10 (10 ^ 9))
      decide
    · show ¬ ((Nat.digits 10 (10 ^ 10)).reverse = Nat.digits 10 (10 ^ 10))
      decide
    · show ¬ ((Nat.digits 10 (10 ^ 11)).reverse = Nat.digits 10 (10 ^ 11))
      decide
    · show ¬ ((Nat.digits 10 (10 ^ 12)).reverse = Nat.digits 10 (10 ^ 12))
      decide
  · interval_cases k
    · show ¬ ((Nat.digits 10 (11 ^ 5)).reverse = Nat.digits 10 (11 ^ 5))
      decide
    · show ¬ ((Nat.digits 10 (11 ^ 6)).reverse = Nat.digits 10 (11 ^ 6))
      decide
    · show ¬ ((Nat.digits 10 (11 ^ 7)).reverse = Nat.digits 10 (11 ^ 7))
      decide
    · show ¬ ((Nat.digits 10 (11 ^ 8)).reverse = Nat.digits 10 (11 ^ 8))
      decide
    · show ¬ ((Nat.digits 10 (11 ^ 9)).reverse = Nat.digits 10 (11 ^ 9))
      decide
    · show ¬ ((Nat.digits 10 (11 ^ 10)).reverse = Nat.digits 10 (11 ^ 10))
      decide
    · show ¬ ((Nat.digits 10 (11 ^ 11)).reverse = Nat.digits 10 (11 ^ 11))
      decide
    · show ¬ ((Nat.digits 10 (11 ^ 12)).reverse = Nat.digits 10 (11 ^ 12))
      decide
  · interval_cases k
    · show ¬ ((Nat.digits 10 (12 ^ 5)).reverse = Nat.digits 10 (12 ^ 5))
      decide
    · show ¬ ((Nat.digits 10 (12 ^ 6)).reverse = Nat.digits 10 (12 ^ 6))
      decide
    · show ¬ ((Nat.digits 10 (12 ^ 7)).reverse = Nat.digits 10 (12 ^ 7))
      decide
    · show ¬ ((Nat.digits 10 (12 ^ 8)).reverse = Nat.digits 10 (12 ^ 8))
      decide
    · show ¬ ((Nat.digits 10 (12 ^ 9)).reverse = Nat.digits 10 (12 ^ 9))
      decide
    · show ¬ ((Nat.digits 10 (12 ^ 10)).reverse = Nat.digits 10 (12 ^ 10))
      decide
    · show ¬ ((Nat.digits 10 (12 ^ 11)).reverse = Nat.digits 10 (12 ^ 11))
      decide
    · show ¬ ((Nat.digits 10 (12 ^ 12)).reverse = Nat.digits 10 (12 ^ 12))
      decide
  · interval_cases k
    · show ¬ ((Nat.digits 10 (13 ^ 5)).reverse = Nat.digits 10 (13 ^ 5))
      decide
    · show ¬ ((Nat.digits 10 (13 ^ 6)).reverse = Nat.digits 10 (13 ^ 6))
      decide
    · show ¬ ((Nat.digits 10 (13 ^ 7)).reverse = Nat.digits 10 (13 ^ 7))
      decide
    · show ¬ ((Nat.digits 10 (13 ^ 8)).reverse = Nat.digits 10 (13 ^ 8))
      decide
    · show ¬ ((Nat.digits 10 (13 ^ 9)).reverse = Nat.digits 10 (13 ^ 9))
      decide
    · show ¬ ((Nat.digits 10 (13 ^ 10)).reverse = Nat.digits 10 (13 ^ 10))
      decide
    · show ¬ ((Nat.digits 10 (13 ^ 11)).reverse = Nat.digits 10 (13 ^ 11))
      decide
    · show ¬ ((Nat.digits 10 (13 ^ 12)).reverse = Nat.digits 10 (13 ^ 12))
      decide
  · interval_cases k
    · show ¬ ((Nat.digits 10 (14 ^ 5)).reverse = Nat.digits 10 (14 ^ 5))
      decide
    · show ¬ ((Nat.digits 10 (14 ^ 6)).reverse = Nat.digits 10 (14 ^ 6))
      decide
    · show ¬ ((Nat.digits 10 (14 ^ 7)).reverse = Nat.digits 10 (14 ^ 7))
      decide
    · show ¬ ((Nat.digits 10 (14 ^ 8)).reverse = Nat.digits 10 (14 ^ 8))
      decide
    · show ¬ ((Nat.digits 10 (14 ^ 9)).reverse = Nat.digits 10 (14 ^ 9))
      decide
    · show ¬ ((Nat.digits 10 (14 ^ 10)).reverse = Nat.digits 10 (14 ^ 10))
      decide
    · show ¬ ((Nat.digits 10 (14 ^ 11)).reverse = Nat.digits 10 (14 ^ 11))
      decide
    · show ¬ ((Nat.digits 10 (14 ^ 12)).reverse = Nat.digits 10 (14 ^ 12))
      decide
  · interval_cases k
    · show ¬ ((Nat.digits 10 (15 ^ 5)).reverse = Nat.digits 10 (15 ^ 5))
      decide
    · show ¬ ((Nat.digits 10 (15 ^ 6)).reverse = Nat.digits 10 (15 ^ 6))
      decide
    · show ¬ ((Nat.digits 10 (15 ^ 7)).reverse = Nat.digits 10 (15 ^ 7))
      decide
    · show ¬ ((Nat.digits 10 (15 ^ 8)).reverse = Nat.digits 10 (15 ^ 8))
      decide
    · show ¬ ((Nat.digits 10 (15 ^ 9)).reverse = Nat.digits 10 (15 ^ 9))
      decide
    · show ¬ ((Nat.digits 10 (15 ^ 10)).reverse = Nat.digits 10 (15 ^ 10))
      decide
    · show ¬ ((Nat.digits 10 (15 ^ 11)).reverse = Nat.digits 10 (15 ^ 11))
      decide
    · show ¬ ((Nat.digits 10 (15 ^ 12)).reverse = Nat.digits 10 (15 ^ 12))
      decide
  · interval_cases k
    · show ¬ ((Nat.digits 10 (16 ^ 5)).reverse = Nat.digits 10 (16 ^ 5))
      decide
    · show ¬ ((Nat.digits 10 (16 ^ 6)).reverse = Nat.digits 10 (16 ^ 6))
      decide
    · show ¬ ((Nat.digits 10 (16 ^ 7)).reverse = Nat.digits 10 (16 ^ 7))
      decide
    · show ¬ ((Nat.digits 10 (16 ^ 8)).reverse = Nat.digits 10 (16 ^ 8))
      decide
    · show ¬ ((Nat.digits 10 (16 ^ 9)).reverse = Nat.digits 10 (16 ^ 9))
      decide
    · show ¬ ((Nat.digits 10 (16 ^ 10)).reverse = Nat.digits 10 (16 ^ 10))
      decide
    · show ¬ ((Nat.digits 10 (16 ^ 11)).reverse = Nat.digits 10 (16 ^ 11))
      decide
    · show ¬ ((Nat.digits 10 (16 ^ 12)).reverse = Nat.digits 10 (16 ^ 12))
      decide
  · interval_cases k
    · show ¬ ((Nat.digits 10 (17 ^ 5)).reverse = Nat.digits 10 (17 ^ 5))
      decide
    · show ¬ ((Nat.digits 10 (17 ^ 6)).reverse = Nat.digits 10 (17 ^ 6))
      decide
    · show ¬ ((Nat.digits 10 (17 ^ 7)).reverse = Nat.digits 10 (17 ^ 7))
      decide
    · show ¬ ((Nat.digits 10 (17 ^ 8)).reverse = Nat.digits 10 (17 ^ 8))
      decide
    · show ¬ ((Nat.digits 10 (17 ^ 9)).reverse = Nat.digits 10 (17 ^ 9))
      decide
    · show ¬ ((Nat.digits 10 (17 ^ 10)).reverse = Nat.digits 10 (17 ^ 10))
      decide
    · show ¬ ((Nat.digits 10 (17 ^ 11)).reverse = Nat.digits 10 (17 ^ 11))
      decide
    · show ¬ ((Nat.digits 10 (17 ^ 12)).reverse = Nat.digits 10 (17 ^ 12))
      decide
  · interval_cases k
    · show ¬ ((Nat.digits 10 (18 ^ 5)).reverse = Nat.digits 10 (18 ^ 5))
      decide
    · show ¬ ((Nat.digits 10 (18 ^ 6)).reverse = Nat.digits 10 (18 ^ 6))
      decide
    · show ¬ ((Nat.digits 10 (18 ^ 7)).reverse = Nat.digits 10 (18 ^ 7))
      decide
    · show ¬ ((Nat.digits 10 (18 ^ 8)).reverse = Nat.digits 10 (18 ^ 8))
      decide
    · show ¬ ((Nat.digits 10 (18 ^ 9)).reverse = Nat.digits 10 (18 ^ 9))
      decide
    · show ¬ ((Nat.digits 10 (18 ^ 10)).reverse = Nat.digits 10 (18 ^ 10))
      decide
    · show ¬ ((Nat.digits 10 (18 ^ 11)).reverse = Nat.digits 10 (18 ^ 11))
      decide
    · show ¬ ((Nat.digits 10 (18 ^ 12)).reverse = Nat.digits 10 (18 ^ 12))
      decide
  · interval_cases k
    · show ¬ ((Nat.digits 10 (19 ^ 5)).reverse = Nat.digits 10 (19 ^ 5))
      decide
    · show ¬ ((Nat.digits 10 (19 ^ 6)).reverse = Nat.digits 10 (19 ^ 6))
      decide
    · show ¬ ((Nat.digits 10 (19 ^ 7)).reverse = Nat.digits 10 (19 ^ 7))
      decide
    · show ¬ ((Nat.digits 10 (19 ^ 8)).reverse = Nat.digits 10 (19 ^ 8))
      decide
    · show ¬ ((Nat.digits 10 (19 ^ 9)).reverse = Nat.digits 10 (19 ^ 9))
      decide
    · show ¬ ((Nat.digits 10 (19 ^ 10)).reverse = Nat.digits 10 (19 ^ 10))
      decide
    · show ¬ ((Nat.digits 10 (19 ^ 11)).reverse = Nat.digits 10 (19 ^ 11))
      decide
    · show ¬ ((Nat.digits 10 (19 ^ 12)).reverse = Nat.digits 10 (19 ^ 12))
      decide
  · interval_cases k
    · show ¬ ((Nat.digits 10 (20 ^ 5)).reverse = Nat.digits 10 (20 ^ 5))
      decide
    · show ¬ ((Nat.digits 10 (20 ^ 6)).reverse = Nat.digits 10 (20 ^ 6))
      decide
    · show ¬ ((Nat.digits 10 (20 ^ 7)).reverse = Nat.digits 10 (20 ^ 7))
      decide
    · show ¬ ((Nat.digits 10 (20 ^ 8)).reverse = Nat.digits 10 (20 ^ 8))
      decide
    · show ¬ ((Nat.digits 10 (20 ^ 9)).reverse = Nat.digits 10 (20 ^ 9))
      decide
    · show ¬ ((Nat.digits 10 (20 ^ 10)).reverse = Nat.digits 10 (20 ^ 10))
      decide
    · show ¬ ((Nat.digits 10 (20 ^ 11)).reverse = Nat.digits 10 (20 ^ 11))
      decide
    · show ¬ ((Nat.digits 10 (20 ^ 12)).reverse = Nat.digits 10 (20 ^ 12))
      decide
  · interval_cases k
    · show ¬ ((Nat.digits 10 (21 ^ 5)).reverse = Nat.digits 10 (21 ^ 5))
      decide
    · show ¬ ((Nat.digits 10 (21 ^ 6)).reverse = Nat.digits 10 (21 ^ 6))
      decide
    · show ¬ ((Nat.digits 10 (21 ^ 7)).reverse = Nat.digits 10 (21 ^ 7))
      decide
    · show ¬ ((Nat.digits 10 (21 ^ 8)).reverse = Nat.digits 10 (21 ^ 8))
      decide
    · show ¬ ((Nat.digits 10 (21 ^ 9)).reverse = Nat.digits 10 (21 ^ 9))
      decide
    · show ¬ ((Nat.digits 10 (21 ^ 10)).reverse = Nat.digits 10 (21 ^ 10))
      decide
    · show ¬ ((Nat.digits 10 (21 ^ 11)).reverse = Nat.digits 10 (21 ^ 11))
      decide
    · show ¬ ((Nat.digits 10 (21 ^ 12)).reverse = Nat.digits 10 (21 ^ 12))
      decide
  · interval_cases k
    · show ¬ ((Nat.digits 10 (22 ^ 5)).reverse = Nat.digits 10 (22 ^ 5))
      decide
    · show ¬ ((Nat.digits 10 (22 ^ 6)).reverse = Nat.digits 10 (22 ^ 6))
      decide
    · show ¬ ((Nat.digits 10 (22 ^ 7)).reverse = Nat.digits 10 (22 ^ 7))
      decide
    · show ¬ ((Nat.digits 10 (22 ^ 8)).reverse = Nat.digits 10 (22 ^ 8))
      decide
    · show ¬ ((Nat.digits 10 (22 ^ 9)).reverse = Nat.digits 10 (22 ^ 9))
      decide
    · show ¬ ((Nat.digits 10 (22 ^ 10)).reverse = Nat.digits 10 (22 ^ 10))
      decide
    · show ¬ ((Nat.digits 10 (22 ^ 11)).reverse = Nat.digits 10 (22 ^ 11))
      decide
    · show ¬ ((Nat.digits 10 (22 ^ 12)).reverse = Nat.digits 10 (22 ^ 12))
      decide
  · interval_cases k
    · show ¬ ((Nat.digits 10 (23 ^ 5)).reverse = Nat.digits 10 (23 ^ 5))
      decide
    · show ¬ ((Nat.digits 10 (23 ^ 6)).reverse = Nat.digits 10 (23 ^ 6))
      decide
    · show ¬ ((Nat.digits 10 (23 ^ 7)).reverse = Nat.digits 10 (23 ^ 7))
      decide
    · show ¬ ((Nat.digits 10 (23 ^ 8)).reverse = Nat.digits 10 (23 ^ 8))
      decide
    · show ¬ ((Nat.digits 10 (23 ^ 9)).reverse = Nat.digits 10 (23 ^ 9))
      decide
    · show ¬ ((Nat.digits 10 (23 ^ 10)).reverse = Nat.digits 10 (23 ^ 10))
      decide
    · show ¬ ((Nat.digits 10 (23 ^ 11)).reverse = Nat.digits 10 (23 ^ 11))
      decide
    · show ¬ ((Nat.digits 10 (23 ^ 12)).reverse = Nat.digits 10 (23 ^ 12))
      decide
  · interval_cases k
    · show ¬ ((Nat.digits 10 (24 ^ 5)).reverse = Nat.digits 10 (24 ^ 5))
      decide
    · show ¬ ((Nat.digits 10 (24 ^ 6)).reverse = Nat.digits 10 (24 ^ 6))
      decide
    · show ¬ ((Nat.digits 10 (24 ^ 7)).reverse = Nat.digits 10 (24 ^ 7))
      decide
    · show ¬ ((Nat.digits 10 (24 ^ 8)).reverse = Nat.digits 10 (24 ^ 8))
      decide
    · show ¬ ((Nat.digits 10 (24 ^ 9)).reverse = Nat.digits 10 (24 ^ 9))
      decide
    · show ¬ ((Nat.digits 10 (24 ^ 10)).reverse = Nat.digits 10 (24 ^ 10))
      decide
    · show ¬ ((Nat.digits 10 (24 ^ 11)).reverse = Nat.digits 10 (24 ^ 11))
      decide
    · show ¬ ((Nat.digits 10 (24 ^ 12)).reverse = Nat.digits 10 (24 ^ 12))
      decide
  · interval_cases k
    · show ¬ ((Nat.digits 10 (25 ^ 5)).reverse = Nat.digits 10 (25 ^ 5))
      decide
    · show ¬ ((Nat.digits 10 (25 ^ 6)).reverse = Nat.digits 10 (25 ^ 6))
      decide
    · show ¬ ((Nat.digits 10 (25 ^ 7)).reverse = Nat.digits 10 (25 ^ 7))
      decide
    · show ¬ ((Nat.digits 10 (25 ^ 8)).reverse = Nat.digits 10 (25 ^ 8))
      decide
    · show ¬ ((Nat.digits 10 (25 ^ 9)).reverse = Nat.digits 10 (25 ^ 9))
      decide
    · show ¬ ((Nat.digits 10 (25 ^ 10)).reverse = Nat.digits 10 (25 ^ 10))
      decide
    · show ¬ ((Nat.digits 10 (25 ^ 11)).reverse = Nat.digits 10 (25 ^ 11))
      decide
    · show ¬ ((Nat.digits 10 (25 ^ 12)).reverse = Nat.digits 10 (25 ^ 12))
      decide
