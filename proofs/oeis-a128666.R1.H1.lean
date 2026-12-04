import OMAReductions.R_oeis_a128666_R1
import Mathlib

/-!
Step `oeis-a128666.R1.H1`.
A128666 asks for a generalized Wilson prime of every order `n`: a prime `p ≥ n` with
`p ^ 2 ∣ (n - 1)! * (p - n)! - (-1) ^ n`. For `n ≤ 7` explicit primes exist —
`5, 2, 7, 10429, 5, 11, 17` for `n = 1, …, 7` — and for each of them primality, the bound `n ≤ p`
and the integer divisibility (the largest factorial involved is `10425!`) are literal kernel
computations, so every case is closed by `decide`.

-/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_oeis_a128666_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · exact ⟨5, by decide, by decide, by decide⟩
  · exact ⟨2, by decide, by decide, by decide⟩
  · exact ⟨7, by decide, by decide, by decide⟩
  · exact ⟨10429, by decide, by decide, by decide⟩
  · exact ⟨5, by decide, by decide, by decide⟩
  · exact ⟨11, by decide, by decide, by decide⟩
  · exact ⟨17, by decide, by decide, by decide⟩
