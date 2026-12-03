import OMAReductions.R_oeis_a007356_R1

/-!
Kernel-checked finite interval certificate for A007356.
Overlapping decimal windows detect three consecutive sixes.
-/

namespace A007356RangeProof

open OMA.S_oeis_a007356

private def Has (n : ℕ) : Prop :=
  ∃ j : ℕ, n / 10^j % 1000 = 666

private def head4 (n : ℕ) : Bool :=
  let r := n % 1000000
  (r % 1000 == 666) ||
    ((r / 10 % 1000 == 666) ||
      ((r / 100 % 1000 == 666) ||
        (r / 1000 % 1000 == 666)))

private theorem head_spec (n : ℕ) :
    head4 n = true ↔
      n % 1000 = 666 ∨
      n / 10 % 1000 = 666 ∨
      n / 100 % 1000 = 666 ∨
      n / 1000 % 1000 = 666 := by
  have h0 : n % 1000000 % 1000 = n % 1000 :=
    Nat.mod_mul_right_mod n 1000 1000
  have h1 : n % 1000000 / 10 % 1000 =
      n / 10 % 1000 :=
    (congrArg (fun x : ℕ => x % 1000)
      (Nat.mod_mul_right_div_self n 10 100000)).trans
      (Nat.mod_mul_right_mod (n / 10) 1000 100)
  have h2 : n % 1000000 / 100 % 1000 =
      n / 100 % 1000 :=
    (congrArg (fun x : ℕ => x % 1000)
      (Nat.mod_mul_right_div_self n 100 10000)).trans
      (Nat.mod_mul_right_mod (n / 100) 1000 10)
  have h3 : n % 1000000 / 1000 % 1000 =
      n / 1000 % 1000 :=
    (congrArg (fun x : ℕ => x % 1000)
      (Nat.mod_mul_right_div_self n 1000 1000)).trans
      (Nat.mod_mul_right_mod (n / 1000) 1000 1)
  simp only [head4, Bool.or_eq_true, beq_iff_eq,
    h0, h1, h2, h3]

private theorem shift4 (n j : ℕ) :
    n / 10000 / 10^j = n / 10^(j+4) := by
  rw [Nat.div_div_eq_div_mul, pow_add]
  rw [show (10 : ℕ)^4 = 10000 by decide,
    Nat.mul_comm 10000 (10^j)]

private theorem head_sound (n : ℕ)
    (h : head4 n = true) : Has n := by
  rw [head_spec] at h
  rcases h with h | h | h | h
  · exact ⟨0, by simpa using h⟩
  · exact ⟨1, by simpa using h⟩
  · exact ⟨2, by
      simpa only [show (10 : ℕ)^2 = 100 by decide]
        using h⟩
  · exact ⟨3, by
      simpa only [show (10 : ℕ)^3 = 1000 by decide]
        using h⟩

private def scan : ℕ → ℕ → Bool
  | 0, _ => false
  | f+1, n =>
      if n < 666 then false
      else head4 n || scan f (n / 10000)

private theorem scan_sound (f n : ℕ) :
    scan f n = true → Has n := by
  induction f generalizing n with
  | zero =>
      simp [scan]
  | succ f ih =>
      intro h
      by_cases hn : n < 666
      · simp [scan, hn] at h
      have hh : head4 n = true ∨
          scan f (n / 10000) = true := by
        simpa only [scan, if_neg hn, Bool.or_eq_true]
          using h
      rcases hh with hh | hh
      · exact head_sound n hh
      · obtain ⟨j, hj⟩ := ih _ hh
        exact ⟨j+4, by rwa [← shift4]⟩

private theorem p_of_has (k : ℕ) :
    Has (2^k) → P k := by
  first
  | exact id
  | simpa only [P, Has, eq_comm]
  | simpa only [P, Has, pow_add,
      Nat.mod_mul_right_div_self]
  | have prefix_spec (n : ℕ) :
        List.IsPrefix [6, 6, 6] (Nat.digits 10 n) ↔
          n % 1000 = 666 := by
      by_cases h0 : n = 0
      · subst n
        simp
      rw [Nat.digits_of_two_le_of_pos
        (by decide : 2 ≤ 10) (by omega : 0 < n)]
      by_cases h1 : n / 10 = 0
      · simp [h1] <;> omega
      rw [Nat.digits_of_two_le_of_pos
        (by decide : 2 ≤ 10)
        (by omega : 0 < n / 10)]
      by_cases h2 : n / 10 / 10 = 0
      · simp [h2] <;> omega
      rw [Nat.digits_of_two_le_of_pos
        (by decide : 2 ≤ 10)
        (by omega : 0 < n / 10 / 10)]
      simp only [List.cons_prefix_cons,
        List.nil_prefix, and_true]
      omega
    have digits_sound (n : ℕ) :
        Has n →
          List.IsInfix [6, 6, 6] (Nat.digits 10 n) := by
      induction n using Nat.strong_induction_on with
      | h n ih =>
          rintro ⟨j, hj⟩
          have hn : 0 < n := by
            have h1 := Nat.div_le_self n (10^j)
            have h2 := Nat.mod_le (n / 10^j) 1000
            omega
          have hd : Nat.digits 10 n =
              n % 10 :: Nat.digits 10 (n / 10) :=
            Nat.digits_of_two_le_of_pos
              (by decide : 2 ≤ 10) hn
          have hs :
              List.IsInfix [6, 6, 6] (Nat.digits 10 n) ↔
                List.IsPrefix [6, 6, 6] (Nat.digits 10 n) ∨
                List.IsInfix [6, 6, 6]
                  (Nat.digits 10 (n / 10)) := by
            rw [hd, List.infix_cons_iff]
          rw [hs, prefix_spec]
          cases j with
          | zero =>
              exact Or.inl (by simpa using hj)
          | succ j =>
              right
              apply ih _
                (Nat.div_lt_self hn (by decide : 1 < 10))
              refine ⟨j, ?_⟩
              rw [Nat.div_div_eq_div_mul, ← pow_succ']
              exact hj
    exact digits_sound _

private def test (k : ℕ) : Bool :=
  scan (k+1) (2^k)

private theorem test_sound (k : ℕ) :
    test k = true → P k := by
  intro h
  exact p_of_has k (scan_sound (k+1) (2^k) h)

private def blockAll (a : ℕ) : ℕ → Bool
  | 0 => true
  | l+1 => test (a+l) && blockAll a l

private theorem blockAll_sound (a l k : ℕ)
    (ha : a ≤ k) (hk : k < a+l)
    (h : blockAll a l = true) :
    test k = true := by
  induction l with
  | zero =>
      omega
  | succ l ih =>
      have hh : test (a+l) = true ∧
          blockAll a l = true := by
        simpa only [blockAll, Bool.and_eq_true] using h
      by_cases he : k = a+l
      · simpa [he] using hh.1
      · exact ih (by omega) hh.2

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem verify0 (b : ℕ) (hb : b < 8) :
    blockAll (29785+256*b) 256 = true := by
  interval_cases b <;> decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem verify1 (b : ℕ)
    (ha : 8 ≤ b) (hb : b < 16) :
    blockAll (29785+256*b) 256 = true := by
  interval_cases b <;> decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem verify2 (b : ℕ)
    (ha : 16 ≤ b) (hb : b < 24) :
    blockAll (29785+256*b) 256 = true := by
  interval_cases b <;> decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem verify3 (b : ℕ)
    (ha : 24 ≤ b) (hb : b < 32) :
    blockAll (29785+256*b) 256 = true := by
  interval_cases b <;> decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem verify4 (b : ℕ)
    (ha : 32 ≤ b) (hb : b < 39) :
    blockAll (29785+256*b) 256 = true := by
  interval_cases b <;> decide +kernel

private theorem verify (b : ℕ) (hb : b < 39) :
    blockAll (29785+256*b) 256 = true := by
  by_cases h0 : b < 8
  · exact verify0 b h0
  by_cases h1 : b < 16
  · exact verify1 b (by omega) h1
  by_cases h2 : b < 24
  · exact verify2 b (by omega) h2
  by_cases h3 : b < 32
  · exact verify3 b (by omega) h3
  exact verify4 b (by omega) hb

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem verifyTail :
    blockAll 39769 232 = true := by
  decide +kernel

theorem finish :
    OMA.R_oeis_a007356_R1.H2 := by
  intro k hlo hhi
  let b := (k-29785)/256
  apply test_sound
  by_cases hb : b < 39
  · apply blockAll_sound
      (29785+256*b) 256 k
    · dsimp [b]
      omega
    · dsimp [b]
      omega
    · exact verify b hb
  · apply blockAll_sound 39769 232 k
    · dsimp [b] at hb
      omega
    · omega
    · exact verifyTail

end A007356RangeProof

theorem OMA.solution :
    OMA.R_oeis_a007356_R1.H2 :=
  A007356RangeProof.finish
