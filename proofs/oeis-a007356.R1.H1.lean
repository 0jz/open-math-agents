import OMAReductions.R_oeis_a007356_R1

/-!
Finite counting certificate for A007356.

The search recursively splits decimal windows into two halves.
Each leaf examines fifteen possible starting positions.
A necessary middle digit condition eliminates most candidate windows.
All numerical certificates are checked by kernel reduction.

The head3 correctness proof explicitly separates Boolean evaluation
from the arithmetic implication, avoiding mismatched simp normal forms.
-/

namespace A007356FastCount

open OMA.S_oeis_a007356

private def Has (n : ℕ) : Prop :=
  ∃ j : ℕ, n / 10^j % 1000 = 666

private def W (n l : ℕ) : Prop :=
  ∃ j : ℕ, j < l ∧ n / 10^j % 1000 = 666

private theorem shift (n a j : ℕ) :
    n / 10^a / 10^j = n / 10^(a+j) := by
  rw [Nat.div_div_eq_div_mul, ← pow_add]

private theorem W_add (n a b : ℕ) :
    W n (a+b) ↔ W n a ∨ W (n / 10^a) b := by
  constructor
  · rintro ⟨j, hj, h⟩
    by_cases ha : j < a
    · exact Or.inl ⟨j, ha, h⟩
    · right
      refine ⟨j-a, by omega, ?_⟩
      rw [shift, show a+(j-a) = j by omega]
      exact h
  · rintro (⟨j, hj, h⟩ | ⟨j, hj, h⟩)
    · exact ⟨j, by omega, h⟩
    · refine ⟨a+j, by omega, ?_⟩
      rwa [← shift]

private theorem truncate_digit (n l j : ℕ)
    (hj : j < l) :
    (n % 10^(l+2)) / 10^j % 1000 =
      n / 10^j % 1000 := by
  have he : l+2 = j+3+(l-j-1) := by omega
  have hp :
      (10 : ℕ)^(l+2) =
        10^j * (1000 * 10^(l-j-1)) := by
    rw [he, pow_add, pow_add]
    norm_num [Nat.mul_assoc]
  rw [hp, Nat.mod_mul_right_div_self,
    Nat.mod_mul_right_mod]

private theorem truncate_W (n l : ℕ) :
    W (n % 10^(l+2)) l ↔ W n l := by
  constructor
  · rintro ⟨j, hj, h⟩
    exact ⟨j, hj, (truncate_digit n l j hj).symm ▸ h⟩
  · rintro ⟨j, hj, h⟩
    refine ⟨j, hj, ?_⟩
    rwa [truncate_digit n l j hj]

private theorem W_zero (l : ℕ) :
    ¬ W 0 l := by
  simp [W]

private theorem W_three (n : ℕ) :
    W n 3 ↔
      n % 1000 = 666 ∨
      n / 10 % 1000 = 666 ∨
      n / 100 % 1000 = 666 := by
  constructor
  · rintro ⟨j, hj, h⟩
    interval_cases j <;> norm_num at h <;> tauto
  · rintro (h | h | h)
    · exact ⟨0, by decide, by simpa using h⟩
    · exact ⟨1, by decide, by simpa using h⟩
    · exact ⟨2, by decide, by
        simpa only [show (10 : ℕ)^2 = 100 by decide]
          using h⟩

private theorem middle_digit (n : ℕ) :
    (n % 1000 = 666 ∨
      n / 10 % 1000 = 666 ∨
      n / 100 % 1000 = 666) →
      n / 100 % 10 = 6 := by
  rintro (h | h | h)
  · have he : n % 1000 / 100 = n / 100 % 10 :=
      Nat.mod_mul_right_div_self n 100 10
    rw [h] at he
    exact he.symm
  · have he :
        (n / 10) % 1000 / 10 =
          (n / 10) / 10 % 100 :=
      Nat.mod_mul_right_div_self (n / 10) 10 100
    have hd : n / 10 / 10 = n / 100 := by
      rw [Nat.div_div_eq_div_mul]
    rw [h, hd] at he
    have hx : n / 100 % 100 = 66 := he.symm
    have hy : n / 100 % 100 % 10 =
        n / 100 % 10 :=
      Nat.mod_mul_right_mod (n / 100) 10 10
    rw [hx] at hy
    exact hy.symm
  · have he : n / 100 % 1000 % 10 =
        n / 100 % 10 :=
      Nat.mod_mul_right_mod (n / 100) 10 100
    rw [h] at he
    exact he.symm

private def head3 (n : ℕ) : Bool :=
  if Nat.beq (Nat.mod (Nat.div n 100) 10) 6 then
    Nat.beq (Nat.mod n 1000) 666 ||
      (Nat.beq (Nat.mod (Nat.div n 10) 1000) 666 ||
        Nat.beq (Nat.mod (Nat.div n 100) 1000) 666)
  else false

private theorem head3_spec (n : ℕ) :
    head3 n = true ↔ W n 3 := by
  have htest :
      head3 n = true ↔
        Nat.mod (Nat.div n 100) 10 = 6 ∧
          (Nat.mod n 1000 = 666 ∨
            Nat.mod (Nat.div n 10) 1000 = 666 ∨
            Nat.mod (Nat.div n 100) 1000 = 666) := by
    simp [head3, Bool.or_eq_true]
  rw [W_three]
  constructor
  · intro h
    exact (htest.mp h).2
  · intro h
    exact htest.mpr ⟨middle_digit n h, h⟩

/-!
The match on the numerical argument forces evaluation
before passing it to the next recursive call.
-/

private def leafScan : ℕ → ℕ → Bool
  | 0, _ => false
  | _+1, 0 => false
  | f+1, n+1 =>
      head3 (n+1) ||
        leafScan f (Nat.div (n+1) 1000)

private theorem leafScan_spec (f n : ℕ) :
    leafScan f n = true ↔ W n (3*f) := by
  induction f generalizing n with
  | zero =>
      simp [leafScan, W]
  | succ f ih =>
      cases n with
      | zero =>
          simp [leafScan, W_zero]
      | succ n =>
          change
            (head3 (n+1) ||
              leafScan f ((n+1)/1000)) = true ↔
                W (n+1) (3*(f+1))
          rw [Bool.or_eq_true, head3_spec, ih]
          rw [show 3*(f+1) = 3+3*f by omega,
            W_add] <;> norm_num

private def width (d : ℕ) : ℕ :=
  15 * 2^d

private theorem width_zero :
    width 0 = 15 := by
  decide

private theorem width_succ (d : ℕ) :
    width (d+1) = width d + width d := by
  unfold width
  rw [pow_succ]
  ring

private def fastScan : ℕ → ℕ → Bool
  | 0, n => leafScan 5 n
  | _+1, 0 => false
  | d+1, n+1 =>
      let w := width d
      fastScan d
        (Nat.mod (n+1) (Nat.pow 10 (w+2))) ||
        fastScan d
          (Nat.div (n+1) (Nat.pow 10 w))

private theorem fastScan_spec (d n : ℕ) :
    fastScan d n = true ↔ W n (width d) := by
  induction d generalizing n with
  | zero =>
      rw [fastScan, leafScan_spec, width_zero]
  | succ d ih =>
      cases n with
      | zero =>
          simp [fastScan, W_zero]
      | succ n =>
          change
            (fastScan d ((n+1) % 10^(width d+2)) ||
              fastScan d ((n+1) / 10^(width d))) = true ↔
                W (n+1) (width (d+1))
          rw [Bool.or_eq_true,
            ih ((n+1) % 10^(width d+2)),
            ih ((n+1) / 10^(width d)),
            truncate_W, width_succ, W_add]

private theorem W_complete (n l : ℕ)
    (hn : n < 10^l) :
    W n l ↔ Has n := by
  constructor
  · rintro ⟨j, _, h⟩
    exact ⟨j, h⟩
  · rintro ⟨j, h⟩
    have hj : j < l := by
      by_contra hbad
      have hp : (10 : ℕ)^l ≤ 10^j :=
        Nat.pow_le_pow_right
          (by decide : 0 < (10 : ℕ))
          (by omega)
      have hd : n / 10^j = 0 :=
        Nat.div_eq_of_lt (lt_of_lt_of_le hn hp)
      simp [hd] at h
    exact ⟨j, hj, h⟩

private theorem Has_small (n : ℕ) (hn : n < 666) :
    ¬ Has n := by
  rintro ⟨j, h⟩
  have h1 := Nat.div_le_self n (10^j)
  have h2 := Nat.mod_le (n / 10^j) 1000
  omega

private theorem Has_step (n : ℕ) :
    Has n ↔ n % 1000 = 666 ∨ Has (n / 10) := by
  constructor
  · rintro ⟨j, h⟩
    cases j with
    | zero =>
        exact Or.inl (by simpa using h)
    | succ j =>
        right
        refine ⟨j, ?_⟩
        have he := shift n 1 j
        change n / 10 / 10^j =
          n / 10^(1+j) at he
        rw [he, Nat.add_comm 1 j]
        exact h
  · rintro (h | ⟨j, h⟩)
    · exact ⟨0, by simpa using h⟩
    · refine ⟨1+j, ?_⟩
      rw [← shift]
      simpa using h

private theorem p_spec (k : ℕ) :
    P k ↔ Has (2^k) := by
  first
  | rfl
  | simpa only [P, Has, eq_comm]
  | simpa only [P, Has, pow_add,
      Nat.mod_mul_right_div_self]
  | have prefix_spec (n : ℕ) :
        List.IsPrefix [6, 6, 6] (Nat.digits 10 n) ↔
          n % 1000 = 666 := by
      by_cases hz : n = 0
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
    have digits_spec (n : ℕ) :
        List.IsInfix [6, 6, 6] (Nat.digits 10 n) ↔
          Has n := by
      induction n using Nat.strong_induction_on with
      | h n ih =>
          by_cases hz : n = 0
          · subst n
            simp [Has_small 0 (by decide)]
          have hp : 0 < n := by omega
          have hd : Nat.digits 10 n =
              n % 10 :: Nat.digits 10 (n / 10) :=
            Nat.digits_of_two_le_of_pos
              (by decide : 2 ≤ 10) hp
          have hs :
              List.IsInfix [6, 6, 6] (Nat.digits 10 n) ↔
                List.IsPrefix [6, 6, 6] (Nat.digits 10 n) ∨
                List.IsInfix [6, 6, 6]
                  (Nat.digits 10 (n / 10)) := by
            rw [hd, List.infix_cons_iff]
          rw [hs, prefix_spec,
            ih _ (Nat.div_lt_self hp
              (by decide : 1 < 10)), ← Has_step]
    simpa only [P] using digits_spec (2^k)

private def test (k : ℕ) : Bool :=
  fastScan 10 (Nat.pow 2 k)

set_option maxHeartbeats 1000000 in
private theorem max_bound :
    (2 : ℕ)^29784 < 10^(width 10) := by
  decide +kernel

private theorem test_spec (k : ℕ)
    (hk : k < 29785) :
    test k = true ↔ P k := by
  have hp : (2 : ℕ)^k ≤ 2^29784 :=
    Nat.pow_le_pow_right
      (by decide : 0 < (2 : ℕ))
      (by omega)
  have hb : (2 : ℕ)^k < 10^(width 10) :=
    lt_of_le_of_lt hp max_bound
  change fastScan 10 (2^k) = true ↔ P k
  rw [fastScan_spec, W_complete _ _ hb, ← p_spec]

/-!
The block length is limited to 128.
Only closed arithmetic computations are used in the certificates.
-/

private def blockCount (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | l+1 =>
      match test (a+l) with
      | true => blockCount a l + 1
      | false => blockCount a l

open Classical in
private theorem count_step (a l : ℕ)
    (hb : a+l ≤ 29785) :
    Nat.count P (a+l) =
      Nat.count P a + blockCount a l := by
  classical
  induction l with
  | zero =>
      simp [blockCount]
  | succ l ih =>
      have hk : a+l < 29785 := by omega
      rw [Nat.add_succ, Nat.count_succ, ih (by omega)]
      by_cases hp : P (a+l)
      · have ht : test (a+l) = true :=
          (test_spec (a+l) hk).mpr hp
        simp [blockCount, hp, ht, Nat.add_assoc]
      · have ht : test (a+l) = false := by
          cases h : test (a+l) with
          | false => rfl
          | true =>
              exact False.elim
                (hp ((test_spec (a+l) hk).mp h))
        simp [blockCount, hp, ht]

private def certificate : List ℕ :=
  [0, 11, 9, 11, 16, 25, 34, 23,
   27, 36, 34, 46, 46, 41, 59, 43,
   55, 68, 72, 48, 64, 61, 80, 74,
   72, 84, 77, 73, 70, 80, 94, 83,
   86, 93, 82, 88, 102, 94, 88, 85,
   95, 103, 106, 103, 94, 97, 96, 105,
   95, 110, 102, 104, 107, 102, 108, 101,
   108, 105, 110, 108, 107, 110, 120, 117,
   120, 114, 109, 110, 114, 110, 112, 117,
   113, 122, 123, 123, 117, 122, 119, 120,
   117, 122, 121, 120, 124, 123, 119, 124,
   123, 127, 127, 120, 125, 124, 125, 126,
   123, 125, 127, 125, 128, 126, 124, 124,
   126, 127, 125, 125, 123, 125, 127, 128,
   127, 127, 126, 126, 127, 127, 127, 126,
   126, 127, 124, 128, 124, 128, 128, 126,
   125, 126, 128, 125, 126, 128, 127, 128,
   128, 127, 127, 124, 128, 127, 128, 127,
   128, 128, 127, 127, 128, 126, 128, 128,
   128, 128, 128, 128, 128, 128, 126, 128,
   127, 126, 128, 128, 127, 128, 128, 128,
   126, 128, 128, 128, 128, 128, 128, 127,
   128, 127, 128, 128, 127, 127, 128, 128,
   128, 128, 128, 128, 128, 128, 126, 128,
   128, 128, 128, 127, 128, 128, 127, 128,
   128, 128, 127, 127, 128, 128, 128, 128,
   127, 128, 128, 128, 128, 128, 128, 128,
   128, 128, 128, 128, 128, 128, 128, 128,
   128, 128, 128, 128, 128, 128, 128, 128]

private def certAt (b : ℕ) : ℕ :=
  (certificate[b]?).getD 0

private def certSum : ℕ → ℕ
  | 0 => 0
  | b+1 => certSum b + certAt b

private def Valid (b : ℕ) : Prop :=
  blockCount (128*b) 128 = certAt b

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem verify00 (b : ℕ) (hb : b < 16) :
    Valid b := by
  unfold Valid
  interval_cases b <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem verify01 (b : ℕ)
    (ha : 16 ≤ b) (hb : b < 32) :
    Valid b := by
  unfold Valid
  interval_cases b <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem verify02 (b : ℕ)
    (ha : 32 ≤ b) (hb : b < 48) :
    Valid b := by
  unfold Valid
  interval_cases b <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem verify03 (b : ℕ)
    (ha : 48 ≤ b) (hb : b < 64) :
    Valid b := by
  unfold Valid
  interval_cases b <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem verify04 (b : ℕ)
    (ha : 64 ≤ b) (hb : b < 80) :
    Valid b := by
  unfold Valid
  interval_cases b <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem verify05 (b : ℕ)
    (ha : 80 ≤ b) (hb : b < 96) :
    Valid b := by
  unfold Valid
  interval_cases b <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem verify06 (b : ℕ)
    (ha : 96 ≤ b) (hb : b < 112) :
    Valid b := by
  unfold Valid
  interval_cases b <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem verify07 (b : ℕ)
    (ha : 112 ≤ b) (hb : b < 128) :
    Valid b := by
  unfold Valid
  interval_cases b <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem verify08 (b : ℕ)
    (ha : 128 ≤ b) (hb : b < 144) :
    Valid b := by
  unfold Valid
  interval_cases b <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem verify09 (b : ℕ)
    (ha : 144 ≤ b) (hb : b < 160) :
    Valid b := by
  unfold Valid
  interval_cases b <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem verify10 (b : ℕ)
    (ha : 160 ≤ b) (hb : b < 176) :
    Valid b := by
  unfold Valid
  interval_cases b <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem verify11 (b : ℕ)
    (ha : 176 ≤ b) (hb : b < 192) :
    Valid b := by
  unfold Valid
  interval_cases b <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem verify12 (b : ℕ)
    (ha : 192 ≤ b) (hb : b < 208) :
    Valid b := by
  unfold Valid
  interval_cases b <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem verify13 (b : ℕ)
    (ha : 208 ≤ b) (hb : b < 224) :
    Valid b := by
  unfold Valid
  interval_cases b <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem verify14 (b : ℕ)
    (ha : 224 ≤ b) (hb : b < 232) :
    Valid b := by
  unfold Valid
  interval_cases b <;> decide +kernel

private theorem verify (b : ℕ) (hb : b < 232) :
    blockCount (128*b) 128 = certAt b := by
  by_cases h0 : b < 16
  · exact verify00 b h0
  by_cases h1 : b < 32
  · exact verify01 b (by omega) h1
  by_cases h2 : b < 48
  · exact verify02 b (by omega) h2
  by_cases h3 : b < 64
  · exact verify03 b (by omega) h3
  by_cases h4 : b < 80
  · exact verify04 b (by omega) h4
  by_cases h5 : b < 96
  · exact verify05 b (by omega) h5
  by_cases h6 : b < 112
  · exact verify06 b (by omega) h6
  by_cases h7 : b < 128
  · exact verify07 b (by omega) h7
  by_cases h8 : b < 144
  · exact verify08 b (by omega) h8
  by_cases h9 : b < 160
  · exact verify09 b (by omega) h9
  by_cases h10 : b < 176
  · exact verify10 b (by omega) h10
  by_cases h11 : b < 192
  · exact verify11 b (by omega) h11
  by_cases h12 : b < 208
  · exact verify12 b (by omega) h12
  by_cases h13 : b < 224
  · exact verify13 b (by omega) h13
  exact verify14 b (by omega) hb

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem verifyTail :
    blockCount 29696 89 = 88 := by
  decide +kernel

open Classical in
private theorem count_prefix (b : ℕ)
    (hb : b ≤ 232) :
    Nat.count P (128*b) = certSum b := by
  classical
  induction b with
  | zero =>
      simp [certSum]
  | succ b ih =>
      have hlt : b < 232 := by omega
      calc
        Nat.count P (128*(b+1)) =
            Nat.count P (128*b) +
              blockCount (128*b) 128 := by
          rw [show 128*(b+1) = 128*b+128 by omega,
            count_step _ _ (by omega)]
        _ = certSum (b+1) := by
          rw [ih (by omega), verify b hlt, certSum]

set_option maxRecDepth 4096 in
private theorem certificate_total :
    certSum 232 = 25981 := by
  decide +kernel

theorem finish :
    OMA.R_oeis_a007356_R1.H1 := by
  classical
  unfold OMA.R_oeis_a007356_R1.H1
  change Nat.count P (29696+89) = 26069
  rw [count_step _ _ (by decide)]
  have h := count_prefix 232 (by decide)
  change Nat.count P 29696 = certSum 232 at h
  rw [h, certificate_total, verifyTail]

end A007356FastCount

theorem OMA.solution :
    OMA.R_oeis_a007356_R1.H1 :=
  A007356FastCount.finish
