import OMAReductions.R_oeis_a172125_R1
import Mathlib

/- The 100 explicit block lengths are independently found by testing successive
products. The reduction by @goldjoshua81-dev reports a search through n=533.
The Lucas verifier is adapted from reductions/oeis-a113890.R1.H1.R1.lean
and the A088104 proof, crediting @KoaOkano's PR #121585. -/
namespace BlockPrimeCert
open OMA.S_oeis_a172125
private lemma binaryPower (p f a e : ℕ) :
    Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun b j => b^j%p)
      (fun _ recur b j =>
        if j = 0 then 1%p
        else if j%2 = 0 then recur (b*b%p) (j/2)
        else b * recur (b*b%p) (j/2) % p) f a e = a^e%p := by
  induction f generalizing a e with
  | zero => rfl
  | succ f ih =>
    dsimp only
    split_ifs with zero even
    · subst e; simp
    · rw [ih, ← Nat.pow_mod, ← pow_two, ← pow_mul]
      congr 2
      omega
    · rw [ih, Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← pow_two,
        ← pow_mul, ← pow_succ']
      congr 2
      omega

private lemma listPrimeFactor {q : ℕ} (prime : q.Prime) (fs : List (ℕ × ℕ))
    (known : ∀ x ∈ fs, x.1.Prime)
    (divides : q ∣ (fs.map fun x => x.1 ^ x.2).prod) :
    ∃ x ∈ fs, q = x.1 := by
  induction fs with
  | nil => simp at divides; exact (prime.ne_one divides).elim
  | cons z zs ih =>
    simp only [List.map_cons, List.prod_cons] at divides
    rcases prime.dvd_mul.mp divides with left | right
    · exact ⟨z, by simp, (Nat.prime_dvd_prime_iff_eq prime
        (known z (by simp))).mp (prime.dvd_of_dvd_pow left)⟩
    · obtain ⟨w, hw, he⟩ := ih (fun x hx => known x (List.mem_cons_of_mem _ hx)) right
      exact ⟨w, List.mem_cons_of_mem _ hw, he⟩

/-- Lucas primality with a complete factorization of p - 1 and binary modular powers. -/
private theorem prime_of_binary_lucas_certificate (p a : ℕ) (fs : List (ℕ × ℕ)) (hp : 2 ≤ p)
    (prod : (fs.map fun x => x.1 ^ x.2).prod = p-1)
    (known : ∀ x ∈ fs, x.1.Prime)
    (checked :
      let power := fun e : ℕ => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun b j => b^j%p)
          (fun _ recur b j => if j = 0 then 1%p
            else if j%2 = 0 then recur (b*b%p) (j/2)
            else b * recur (b*b%p) (j/2) % p) (e.log2+1) a e
      power (p-1) = 1 ∧ fs.all (fun x => decide (power ((p-1)/x.1) ≠ 1)) = true) :
    p.Prime := by
  have : NeZero p := ⟨by omega⟩
  apply lucas_primality p (a : ZMod p)
  · have one : a^(p-1)%p = 1 := (binaryPower p ((p-1).log2+1) a (p-1)).symm.trans checked.1
    have castOne : ((a^(p-1) : ℕ) : ZMod p) = 1 := by
      rw [← ZMod.natCast_mod, one, Nat.cast_one]
    simpa only [Nat.cast_pow] using castOne
  · intro q hq hd
    obtain ⟨x,hx,rfl⟩ := listPrimeFactor hq fs known (prod.symm ▸ hd)
    intro bad
    have one : a^((p-1)/x.1)%p = 1%p := by
      rw [← ZMod.natCast_eq_natCast_iff']
      simpa only [Nat.cast_pow, Nat.cast_one] using bad
    rw [Nat.mod_eq_of_lt (by omega : 1 < p)] at one
    exact (of_decide_eq_true (List.all_eq_true.mp checked.2 x hx))
      ((binaryPower p (((p-1)/x.1).log2+1) a ((p-1)/x.1)).trans one)



set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime2 : Nat.Prime 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime3 : Nat.Prime 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime5 : Nat.Prime 5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime7 : Nat.Prime 7 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime11 : Nat.Prime 11 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime13 : Nat.Prime 13 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime17 : Nat.Prime 17 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime19 : Nat.Prime 19 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime23 : Nat.Prime 23 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime29 : Nat.Prime 29 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime31 : Nat.Prime 31 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime37 : Nat.Prime 37 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime41 : Nat.Prime 41 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime43 : Nat.Prime 43 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime47 : Nat.Prime 47 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime53 : Nat.Prime 53 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime59 : Nat.Prime 59 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime61 : Nat.Prime 61 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime67 : Nat.Prime 67 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime71 : Nat.Prime 71 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime73 : Nat.Prime 73 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime79 : Nat.Prime 79 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime83 : Nat.Prime 83 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime89 : Nat.Prime 89 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime97 : Nat.Prime 97 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime101 : Nat.Prime 101 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime103 : Nat.Prime 103 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime107 : Nat.Prime 107 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime109 : Nat.Prime 109 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime113 : Nat.Prime 113 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime131 : Nat.Prime 131 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime149 : Nat.Prime 149 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime151 : Nat.Prime 151 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime163 : Nat.Prime 163 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime181 : Nat.Prime 181 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime193 : Nat.Prime 193 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime199 : Nat.Prime 199 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime223 : Nat.Prime 223 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime229 : Nat.Prime 229 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime239 : Nat.Prime 239 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime251 : Nat.Prime 251 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime257 : Nat.Prime 257 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime269 : Nat.Prime 269 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime271 : Nat.Prime 271 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime313 : Nat.Prime 313 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime347 : Nat.Prime 347 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime379 : Nat.Prime 379 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime409 : Nat.Prime 409 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime421 : Nat.Prime 421 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime431 : Nat.Prime 431 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime439 : Nat.Prime 439 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime457 : Nat.Prime 457 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime461 : Nat.Prime 461 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime467 : Nat.Prime 467 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime487 : Nat.Prime 487 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime503 : Nat.Prime 503 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime587 : Nat.Prime 587 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime607 : Nat.Prime 607 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime677 : Nat.Prime 677 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime683 : Nat.Prime 683 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime701 : Nat.Prime 701 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime709 : Nat.Prime 709 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime727 : Nat.Prime 727 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime757 : Nat.Prime 757 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime773 : Nat.Prime 773 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime811 : Nat.Prime 811 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime829 : Nat.Prime 829 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime863 : Nat.Prime 863 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime887 : Nat.Prime 887 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime983 : Nat.Prime 983 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime991 : Nat.Prime 991 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime1009 : Nat.Prime 1009 := by
  apply prime_of_binary_lucas_certificate 1009 11 [(2, 4), (3, 2), (7, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime1213 : Nat.Prime 1213 := by
  apply prime_of_binary_lucas_certificate 1213 2 [(2, 2), (3, 1), (101, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime101
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime1259 : Nat.Prime 1259 := by
  apply prime_of_binary_lucas_certificate 1259 2 [(2, 1), (17, 1), (37, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime17
    · exact prime37
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime1373 : Nat.Prime 1373 := by
  apply prime_of_binary_lucas_certificate 1373 2 [(2, 2), (7, 3)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime2
    · exact prime7
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime1453 : Nat.Prime 1453 := by
  apply prime_of_binary_lucas_certificate 1453 2 [(2, 2), (3, 1), (11, 2)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime11
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime1471 : Nat.Prime 1471 := by
  apply prime_of_binary_lucas_certificate 1471 6 [(2, 1), (3, 1), (5, 1), (7, 2)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime7
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime1549 : Nat.Prime 1549 := by
  apply prime_of_binary_lucas_certificate 1549 2 [(2, 2), (3, 2), (43, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime43
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime1559 : Nat.Prime 1559 := by
  apply prime_of_binary_lucas_certificate 1559 19 [(2, 1), (19, 1), (41, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime19
    · exact prime41
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime1583 : Nat.Prime 1583 := by
  apply prime_of_binary_lucas_certificate 1583 5 [(2, 1), (7, 1), (113, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime7
    · exact prime113
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime1721 : Nat.Prime 1721 := by
  apply prime_of_binary_lucas_certificate 1721 3 [(2, 3), (5, 1), (43, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime43
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime1877 : Nat.Prime 1877 := by
  apply prime_of_binary_lucas_certificate 1877 2 [(2, 2), (7, 1), (67, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime7
    · exact prime67
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime1973 : Nat.Prime 1973 := by
  apply prime_of_binary_lucas_certificate 1973 2 [(2, 2), (17, 1), (29, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime17
    · exact prime29
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime2011 : Nat.Prime 2011 := by
  apply prime_of_binary_lucas_certificate 2011 3 [(2, 1), (3, 1), (5, 1), (67, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime67
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime2069 : Nat.Prime 2069 := by
  apply prime_of_binary_lucas_certificate 2069 2 [(2, 2), (11, 1), (47, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime11
    · exact prime47
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime2113 : Nat.Prime 2113 := by
  apply prime_of_binary_lucas_certificate 2113 5 [(2, 6), (3, 1), (11, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime11
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime2161 : Nat.Prime 2161 := by
  apply prime_of_binary_lucas_certificate 2161 23 [(2, 4), (3, 3), (5, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime2221 : Nat.Prime 2221 := by
  apply prime_of_binary_lucas_certificate 2221 2 [(2, 2), (3, 1), (5, 1), (37, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime37
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime2531 : Nat.Prime 2531 := by
  apply prime_of_binary_lucas_certificate 2531 2 [(2, 1), (5, 1), (11, 1), (23, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime11
    · exact prime23
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime2539 : Nat.Prime 2539 := by
  apply prime_of_binary_lucas_certificate 2539 2 [(2, 1), (3, 3), (47, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime47
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime2549 : Nat.Prime 2549 := by
  apply prime_of_binary_lucas_certificate 2549 2 [(2, 2), (7, 2), (13, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime7
    · exact prime13
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime2677 : Nat.Prime 2677 := by
  apply prime_of_binary_lucas_certificate 2677 2 [(2, 2), (3, 1), (223, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime223
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime2711 : Nat.Prime 2711 := by
  apply prime_of_binary_lucas_certificate 2711 7 [(2, 1), (5, 1), (271, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime271
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime2777 : Nat.Prime 2777 := by
  apply prime_of_binary_lucas_certificate 2777 3 [(2, 3), (347, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime2
    · exact prime347
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime2861 : Nat.Prime 2861 := by
  apply prime_of_binary_lucas_certificate 2861 2 [(2, 2), (5, 1), (11, 1), (13, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime11
    · exact prime13
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime2909 : Nat.Prime 2909 := by
  apply prime_of_binary_lucas_certificate 2909 2 [(2, 2), (727, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime2
    · exact prime727
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime3067 : Nat.Prime 3067 := by
  apply prime_of_binary_lucas_certificate 3067 2 [(2, 1), (3, 1), (7, 1), (73, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime73
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime3079 : Nat.Prime 3079 := by
  apply prime_of_binary_lucas_certificate 3079 6 [(2, 1), (3, 4), (19, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime19
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime3191 : Nat.Prime 3191 := by
  apply prime_of_binary_lucas_certificate 3191 11 [(2, 1), (5, 1), (11, 1), (29, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime11
    · exact prime29
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime3449 : Nat.Prime 3449 := by
  apply prime_of_binary_lucas_certificate 3449 3 [(2, 3), (431, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime2
    · exact prime431
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime3539 : Nat.Prime 3539 := by
  apply prime_of_binary_lucas_certificate 3539 2 [(2, 1), (29, 1), (61, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime29
    · exact prime61
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime3643 : Nat.Prime 3643 := by
  apply prime_of_binary_lucas_certificate 3643 2 [(2, 1), (3, 1), (607, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime607
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime3793 : Nat.Prime 3793 := by
  apply prime_of_binary_lucas_certificate 3793 5 [(2, 4), (3, 1), (79, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime79
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime4159 : Nat.Prime 4159 := by
  apply prime_of_binary_lucas_certificate 4159 3 [(2, 1), (3, 3), (7, 1), (11, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime11
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime4289 : Nat.Prime 4289 := by
  apply prime_of_binary_lucas_certificate 4289 3 [(2, 6), (67, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime2
    · exact prime67
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime4421 : Nat.Prime 4421 := by
  apply prime_of_binary_lucas_certificate 4421 3 [(2, 2), (5, 1), (13, 1), (17, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime13
    · exact prime17
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime4969 : Nat.Prime 4969 := by
  apply prime_of_binary_lucas_certificate 4969 11 [(2, 3), (3, 3), (23, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime23
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime5417 : Nat.Prime 5417 := by
  apply prime_of_binary_lucas_certificate 5417 3 [(2, 3), (677, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime2
    · exact prime677
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime5813 : Nat.Prime 5813 := by
  apply prime_of_binary_lucas_certificate 5813 2 [(2, 2), (1453, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime2
    · exact prime1453
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime5851 : Nat.Prime 5851 := by
  apply prime_of_binary_lucas_certificate 5851 2 [(2, 1), (3, 2), (5, 2), (13, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime13
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime6197 : Nat.Prime 6197 := by
  apply prime_of_binary_lucas_certificate 6197 2 [(2, 2), (1549, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime2
    · exact prime1549
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime6679 : Nat.Prime 6679 := by
  apply prime_of_binary_lucas_certificate 6679 7 [(2, 1), (3, 2), (7, 1), (53, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime53
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime6899 : Nat.Prime 6899 := by
  apply prime_of_binary_lucas_certificate 6899 2 [(2, 1), (3449, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime2
    · exact prime3449
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime6971 : Nat.Prime 6971 := by
  apply prime_of_binary_lucas_certificate 6971 2 [(2, 1), (5, 1), (17, 1), (41, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime17
    · exact prime41
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime6997 : Nat.Prime 6997 := by
  apply prime_of_binary_lucas_certificate 6997 5 [(2, 2), (3, 1), (11, 1), (53, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime11
    · exact prime53
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime7079 : Nat.Prime 7079 := by
  apply prime_of_binary_lucas_certificate 7079 7 [(2, 1), (3539, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime2
    · exact prime3539
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime7309 : Nat.Prime 7309 := by
  apply prime_of_binary_lucas_certificate 7309 6 [(2, 2), (3, 2), (7, 1), (29, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime29
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime7481 : Nat.Prime 7481 := by
  apply prime_of_binary_lucas_certificate 7481 6 [(2, 3), (5, 1), (11, 1), (17, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime11
    · exact prime17
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime7873 : Nat.Prime 7873 := by
  apply prime_of_binary_lucas_certificate 7873 5 [(2, 6), (3, 1), (41, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime41
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime8009 : Nat.Prime 8009 := by
  apply prime_of_binary_lucas_certificate 8009 3 [(2, 3), (7, 1), (11, 1), (13, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime7
    · exact prime11
    · exact prime13
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime8741 : Nat.Prime 8741 := by
  apply prime_of_binary_lucas_certificate 8741 2 [(2, 2), (5, 1), (19, 1), (23, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime19
    · exact prime23
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime8929 : Nat.Prime 8929 := by
  apply prime_of_binary_lucas_certificate 8929 11 [(2, 5), (3, 2), (31, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime31
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime9277 : Nat.Prime 9277 := by
  apply prime_of_binary_lucas_certificate 9277 5 [(2, 2), (3, 1), (773, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime773
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime9293 : Nat.Prime 9293 := by
  apply prime_of_binary_lucas_certificate 9293 2 [(2, 2), (23, 1), (101, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime23
    · exact prime101
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime9311 : Nat.Prime 9311 := by
  apply prime_of_binary_lucas_certificate 9311 7 [(2, 1), (5, 1), (7, 2), (19, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime7
    · exact prime19
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime9803 : Nat.Prime 9803 := by
  apply prime_of_binary_lucas_certificate 9803 2 [(2, 1), (13, 2), (29, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime13
    · exact prime29
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime10099 : Nat.Prime 10099 := by
  apply prime_of_binary_lucas_certificate 10099 2 [(2, 1), (3, 3), (11, 1), (17, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime11
    · exact prime17
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime10709 : Nat.Prime 10709 := by
  apply prime_of_binary_lucas_certificate 10709 2 [(2, 2), (2677, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime2
    · exact prime2677
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime11909 : Nat.Prime 11909 := by
  apply prime_of_binary_lucas_certificate 11909 2 [(2, 2), (13, 1), (229, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime13
    · exact prime229
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime11927 : Nat.Prime 11927 := by
  apply prime_of_binary_lucas_certificate 11927 5 [(2, 1), (67, 1), (89, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime67
    · exact prime89
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime12143 : Nat.Prime 12143 := by
  apply prime_of_binary_lucas_certificate 12143 10 [(2, 1), (13, 1), (467, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime13
    · exact prime467
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime13627 : Nat.Prime 13627 := by
  apply prime_of_binary_lucas_certificate 13627 2 [(2, 1), (3, 2), (757, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime757
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime13799 : Nat.Prime 13799 := by
  apply prime_of_binary_lucas_certificate 13799 7 [(2, 1), (6899, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime2
    · exact prime6899
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime18587 : Nat.Prime 18587 := by
  apply prime_of_binary_lucas_certificate 18587 2 [(2, 1), (9293, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime2
    · exact prime9293
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime20249 : Nat.Prime 20249 := by
  apply prime_of_binary_lucas_certificate 20249 3 [(2, 3), (2531, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime2
    · exact prime2531
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime21419 : Nat.Prime 21419 := by
  apply prime_of_binary_lucas_certificate 21419 2 [(2, 1), (10709, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime2
    · exact prime10709
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime21433 : Nat.Prime 21433 := by
  apply prime_of_binary_lucas_certificate 21433 5 [(2, 3), (3, 1), (19, 1), (47, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime19
    · exact prime47
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime23593 : Nat.Prime 23593 := by
  apply prime_of_binary_lucas_certificate 23593 5 [(2, 3), (3, 1), (983, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime983
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime23819 : Nat.Prime 23819 := by
  apply prime_of_binary_lucas_certificate 23819 2 [(2, 1), (11909, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime2
    · exact prime11909
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime24133 : Nat.Prime 24133 := by
  apply prime_of_binary_lucas_certificate 24133 6 [(2, 2), (3, 1), (2011, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime2011
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime28843 : Nat.Prime 28843 := by
  apply prime_of_binary_lucas_certificate 28843 2 [(2, 1), (3, 1), (11, 1), (19, 1), (23, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime11
    · exact prime19
    · exact prime23
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime34439 : Nat.Prime 34439 := by
  apply prime_of_binary_lucas_certificate 34439 11 [(2, 1), (67, 1), (257, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime67
    · exact prime257
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime40499 : Nat.Prime 40499 := by
  apply prime_of_binary_lucas_certificate 40499 2 [(2, 1), (20249, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime2
    · exact prime20249
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime42019 : Nat.Prime 42019 := by
  apply prime_of_binary_lucas_certificate 42019 2 [(2, 1), (3, 1), (47, 1), (149, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime47
    · exact prime149
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime42839 : Nat.Prime 42839 := by
  apply prime_of_binary_lucas_certificate 42839 11 [(2, 1), (21419, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime2
    · exact prime21419
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime43093 : Nat.Prime 43093 := by
  apply prime_of_binary_lucas_certificate 43093 5 [(2, 2), (3, 4), (7, 1), (19, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime19
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime54833 : Nat.Prime 54833 := by
  apply prime_of_binary_lucas_certificate 54833 3 [(2, 4), (23, 1), (149, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime23
    · exact prime149
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime55663 : Nat.Prime 55663 := by
  apply prime_of_binary_lucas_certificate 55663 3 [(2, 1), (3, 1), (9277, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime9277
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime66791 : Nat.Prime 66791 := by
  apply prime_of_binary_lucas_certificate 66791 7 [(2, 1), (5, 1), (6679, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime6679
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime68879 : Nat.Prime 68879 := by
  apply prime_of_binary_lucas_certificate 68879 13 [(2, 1), (34439, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime2
    · exact prime34439
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime83071 : Nat.Prime 83071 := by
  apply prime_of_binary_lucas_certificate 83071 14 [(2, 1), (3, 2), (5, 1), (13, 1), (71, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime13
    · exact prime71
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime84377 : Nat.Prime 84377 := by
  apply prime_of_binary_lucas_certificate 84377 3 [(2, 3), (53, 1), (199, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime53
    · exact prime199
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime110543 : Nat.Prime 110543 := by
  apply prime_of_binary_lucas_certificate 110543 5 [(2, 1), (19, 1), (2909, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime19
    · exact prime2909
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime117731 : Nat.Prime 117731 := by
  apply prime_of_binary_lucas_certificate 117731 2 [(2, 1), (5, 1), (61, 1), (193, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime61
    · exact prime193
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime150203 : Nat.Prime 150203 := by
  apply prime_of_binary_lucas_certificate 150203 2 [(2, 1), (13, 1), (53, 1), (109, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime13
    · exact prime53
    · exact prime109
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime172373 : Nat.Prime 172373 := by
  apply prime_of_binary_lucas_certificate 172373 2 [(2, 2), (43093, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime2
    · exact prime43093
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime195053 : Nat.Prime 195053 := by
  apply prime_of_binary_lucas_certificate 195053 2 [(2, 2), (11, 2), (13, 1), (31, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime11
    · exact prime13
    · exact prime31
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime205319 : Nat.Prime 205319 := by
  apply prime_of_binary_lucas_certificate 205319 7 [(2, 1), (251, 1), (409, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime251
    · exact prime409
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime210491 : Nat.Prime 210491 := by
  apply prime_of_binary_lucas_certificate 210491 6 [(2, 1), (5, 1), (7, 1), (31, 1), (97, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime7
    · exact prime31
    · exact prime97
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime235273 : Nat.Prime 235273 := by
  apply prime_of_binary_lucas_certificate 235273 5 [(2, 3), (3, 1), (9803, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime9803
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime236471 : Nat.Prime 236471 := by
  apply prime_of_binary_lucas_certificate 236471 11 [(2, 1), (5, 1), (13, 1), (17, 1), (107, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime13
    · exact prime17
    · exact prime107
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime262079 : Nat.Prime 262079 := by
  apply prime_of_binary_lucas_certificate 262079 11 [(2, 1), (59, 1), (2221, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime59
    · exact prime2221
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime266239 : Nat.Prime 266239 := by
  apply prime_of_binary_lucas_certificate 266239 6 [(2, 1), (3, 2), (7, 1), (2113, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime2113
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime280513 : Nat.Prime 280513 := by
  apply prime_of_binary_lucas_certificate 280513 5 [(2, 6), (3, 2), (487, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime487
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime319321 : Nat.Prime 319321 := by
  apply prime_of_binary_lucas_certificate 319321 17 [(2, 3), (3, 2), (5, 1), (887, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime887
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime337871 : Nat.Prime 337871 := by
  apply prime_of_binary_lucas_certificate 337871 14 [(2, 1), (5, 1), (13, 1), (23, 1), (113, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime13
    · exact prime23
    · exact prime113
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime342929 : Nat.Prime 342929 := by
  apply prime_of_binary_lucas_certificate 342929 3 [(2, 4), (21433, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime2
    · exact prime21433
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime343061 : Nat.Prime 343061 := by
  apply prime_of_binary_lucas_certificate 343061 3 [(2, 2), (5, 1), (17, 1), (1009, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime17
    · exact prime1009
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime382763 : Nat.Prime 382763 := by
  apply prime_of_binary_lucas_certificate 382763 2 [(2, 1), (97, 1), (1973, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime97
    · exact prime1973
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime420191 : Nat.Prime 420191 := by
  apply prime_of_binary_lucas_certificate 420191 7 [(2, 1), (5, 1), (42019, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime42019
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime438899 : Nat.Prime 438899 := by
  apply prime_of_binary_lucas_certificate 438899 2 [(2, 1), (31, 1), (7079, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime31
    · exact prime7079
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime460051 : Nat.Prime 460051 := by
  apply prime_of_binary_lucas_certificate 460051 2 [(2, 1), (3, 1), (5, 2), (3067, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime3067
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime476381 : Nat.Prime 476381 := by
  apply prime_of_binary_lucas_certificate 476381 2 [(2, 2), (5, 1), (23819, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime23819
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime529979 : Nat.Prime 529979 := by
  apply prime_of_binary_lucas_certificate 529979 2 [(2, 1), (193, 1), (1373, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime193
    · exact prime1373
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime582181 : Nat.Prime 582181 := by
  apply prime_of_binary_lucas_certificate 582181 2 [(2, 2), (3, 1), (5, 1), (31, 1), (313, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime31
    · exact prime313
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime657719 : Nat.Prime 657719 := by
  apply prime_of_binary_lucas_certificate 657719 17 [(2, 1), (47, 1), (6997, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime47
    · exact prime6997
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime941093 : Nat.Prime 941093 := by
  apply prime_of_binary_lucas_certificate 941093 2 [(2, 2), (235273, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime2
    · exact prime235273
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime986207 : Nat.Prime 986207 := by
  apply prime_of_binary_lucas_certificate 986207 5 [(2, 1), (13, 1), (83, 1), (457, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime13
    · exact prime83
    · exact prime457
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime1399609 : Nat.Prime 1399609 := by
  apply prime_of_binary_lucas_certificate 1399609 11 [(2, 3), (3, 2), (7, 1), (2777, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime2777
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime1624349 : Nat.Prime 1624349 := by
  apply prime_of_binary_lucas_certificate 1624349 2 [(2, 2), (11, 1), (19, 1), (29, 1), (67, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime11
    · exact prime19
    · exact prime29
    · exact prime67
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime1784353 : Nat.Prime 1784353 := by
  apply prime_of_binary_lucas_certificate 1784353 15 [(2, 5), (3, 1), (18587, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime18587
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime3248699 : Nat.Prime 3248699 := by
  apply prime_of_binary_lucas_certificate 3248699 2 [(2, 1), (1624349, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime2
    · exact prime1624349
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime3410507 : Nat.Prime 3410507 := by
  apply prime_of_binary_lucas_certificate 3410507 2 [(2, 1), (11, 2), (17, 1), (829, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime11
    · exact prime17
    · exact prime829
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime3659401 : Nat.Prime 3659401 := by
  apply prime_of_binary_lucas_certificate 3659401 71 [(2, 3), (3, 2), (5, 2), (19, 1), (107, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime19
    · exact prime107
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime3916439 : Nat.Prime 3916439 := by
  apply prime_of_binary_lucas_certificate 3916439 7 [(2, 1), (83, 1), (23593, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime83
    · exact prime23593
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime3987409 : Nat.Prime 3987409 := by
  apply prime_of_binary_lucas_certificate 3987409 11 [(2, 4), (3, 1), (83071, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime83071
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime6497399 : Nat.Prime 6497399 := by
  apply prime_of_binary_lucas_certificate 6497399 19 [(2, 1), (3248699, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime2
    · exact prime3248699
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime7584413 : Nat.Prime 7584413 := by
  apply prime_of_binary_lucas_certificate 7584413 2 [(2, 2), (11, 1), (172373, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime11
    · exact prime172373
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime7696123 : Nat.Prime 7696123 := by
  apply prime_of_binary_lucas_certificate 7696123 2 [(2, 1), (3, 1), (7, 1), (23, 1), (31, 1), (257, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime23
    · exact prime31
    · exact prime257
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime8060497 : Nat.Prime 8060497 := by
  apply prime_of_binary_lucas_certificate 8060497 15 [(2, 4), (3, 1), (31, 1), (5417, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime31
    · exact prime5417
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime23154011 : Nat.Prime 23154011 := by
  apply prime_of_binary_lucas_certificate 23154011 2 [(2, 1), (5, 1), (11, 1), (210491, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime11
    · exact prime210491
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime30791399 : Nat.Prime 30791399 := by
  apply prime_of_binary_lucas_certificate 30791399 7 [(2, 1), (11, 1), (1399609, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime11
    · exact prime1399609
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime36594011 : Nat.Prime 36594011 := by
  apply prime_of_binary_lucas_certificate 36594011 2 [(2, 1), (5, 1), (3659401, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime3659401
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime46308023 : Nat.Prime 46308023 := by
  apply prime_of_binary_lucas_certificate 46308023 5 [(2, 1), (23154011, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime2
    · exact prime23154011
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime73188023 : Nat.Prime 73188023 := by
  apply prime_of_binary_lucas_certificate 73188023 5 [(2, 1), (36594011, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime2
    · exact prime36594011
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime76405079 : Nat.Prime 76405079 := by
  apply prime_of_binary_lucas_certificate 76405079 7 [(2, 1), (1583, 1), (24133, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime1583
    · exact prime24133
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime86694719 : Nat.Prime 86694719 := by
  apply prime_of_binary_lucas_certificate 86694719 11 [(2, 1), (11, 1), (59, 1), (66791, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime11
    · exact prime59
    · exact prime66791
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime91964449 : Nat.Prime 91964449 := by
  apply prime_of_binary_lucas_certificate 91964449 7 [(2, 5), (3, 2), (319321, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime319321
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime124493927 : Nat.Prime 124493927 := by
  apply prime_of_binary_lucas_certificate 124493927 5 [(2, 1), (29, 1), (53, 1), (40499, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime29
    · exact prime53
    · exact prime40499
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime160808357 : Nat.Prime 160808357 := by
  apply prime_of_binary_lucas_certificate 160808357 2 [(2, 2), (151, 1), (266239, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime151
    · exact prime266239
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime233130991 : Nat.Prime 233130991 := by
  apply prime_of_binary_lucas_certificate 233130991 6 [(2, 1), (3, 1), (5, 1), (23, 1), (337871, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime23
    · exact prime337871
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime336621041 : Nat.Prime 336621041 := by
  apply prime_of_binary_lucas_certificate 336621041 3 [(2, 4), (5, 1), (7, 1), (97, 1), (6197, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime7
    · exact prime97
    · exact prime6197
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime484165439 : Nat.Prime 484165439 := by
  apply prime_of_binary_lucas_certificate 484165439 7 [(2, 1), (863, 1), (280513, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime863
    · exact prime280513
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime968330879 : Nat.Prime 968330879 := by
  apply prime_of_binary_lucas_certificate 968330879 23 [(2, 1), (484165439, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime2
    · exact prime484165439
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime1562389079 : Nat.Prime 1562389079 := by
  apply prime_of_binary_lucas_certificate 1562389079 11 [(2, 1), (103, 1), (7584413, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime103
    · exact prime7584413
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime1742063759 : Nat.Prime 1742063759 := by
  apply prime_of_binary_lucas_certificate 1742063759 7 [(2, 1), (2539, 1), (343061, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime2539
    · exact prime343061
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime3484127519 : Nat.Prime 3484127519 := by
  apply prime_of_binary_lucas_certificate 3484127519 11 [(2, 1), (1742063759, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime2
    · exact prime1742063759
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime3859400569 : Nat.Prime 3859400569 := by
  apply prime_of_binary_lucas_certificate 3859400569 7 [(2, 3), (3, 1), (160808357, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime160808357
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime4648458293 : Nat.Prime 4648458293 := by
  apply prime_of_binary_lucas_certificate 4648458293 2 [(2, 2), (151, 1), (7696123, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime151
    · exact prime7696123
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime10716421099 : Nat.Prime 10716421099 := by
  apply prime_of_binary_lucas_certificate 10716421099 3 [(2, 1), (3, 1), (29, 1), (239, 1), (439, 1), (587, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime29
    · exact prime239
    · exact prime439
    · exact prime587
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime24107944793 : Nat.Prime 24107944793 := by
  apply prime_of_binary_lucas_certificate 24107944793 3 [(2, 3), (7873, 1), (382763, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime7873
    · exact prime382763
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime66381441983 : Nat.Prime 66381441983 := by
  apply prime_of_binary_lucas_certificate 66381441983 5 [(2, 1), (47, 1), (1213, 1), (582181, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime47
    · exact prime1213
    · exact prime582181
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime131093273123 : Nat.Prime 131093273123 := by
  apply prime_of_binary_lucas_certificate 131093273123 2 [(2, 1), (7, 1), (31, 1), (2011, 1), (150203, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime7
    · exact prime31
    · exact prime2011
    · exact prime150203
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime243153783311 : Nat.Prime 243153783311 := by
  apply prime_of_binary_lucas_certificate 243153783311 17 [(2, 1), (5, 1), (13627, 1), (1784353, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime13627
    · exact prime1784353
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime659103998279 : Nat.Prime 659103998279 := by
  apply prime_of_binary_lucas_certificate 659103998279 11 [(2, 1), (11, 1), (89, 1), (336621041, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime11
    · exact prime89
    · exact prime336621041
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime1515397403519 : Nat.Prime 1515397403519 := by
  apply prime_of_binary_lucas_certificate 1515397403519 17 [(2, 1), (163, 1), (4648458293, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime163
    · exact prime4648458293
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime1594517010193 : Nat.Prime 1594517010193 := by
  apply prime_of_binary_lucas_certificate 1594517010193 10 [(2, 4), (3, 2), (2777, 1), (3987409, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime2777
    · exact prime3987409
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime2788020563287 : Nat.Prime 2788020563287 := by
  apply prime_of_binary_lucas_certificate 2788020563287 3 [(2, 1), (3, 1), (7, 1), (66381441983, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime66381441983
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime20924440085561 : Nat.Prime 20924440085561 := by
  apply prime_of_binary_lucas_certificate 20924440085561 6 [(2, 3), (5, 1), (11, 1), (61, 1), (1471, 1), (529979, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime11
    · exact prime61
    · exact prime1471
    · exact prime529979
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime20925669885119 : Nat.Prime 20925669885119 := by
  apply prime_of_binary_lucas_certificate 20925669885119 17 [(2, 1), (2711, 1), (3859400569, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime2711
    · exact prime3859400569
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime22828003511039 : Nat.Prime 22828003511039 := by
  apply prime_of_binary_lucas_certificate 22828003511039 11 [(2, 1), (11, 1), (19, 1), (67, 1), (239, 1), (3410507, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime11
    · exact prime19
    · exact prime67
    · exact prime239
    · exact prime3410507
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime40422340385429 : Nat.Prime 40422340385429 := by
  apply prime_of_binary_lucas_certificate 40422340385429 2 [(2, 2), (23, 1), (41, 1), (10716421099, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime23
    · exact prime41
    · exact prime10716421099
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime47747057117759 : Nat.Prime 47747057117759 := by
  apply prime_of_binary_lucas_certificate 47747057117759 17 [(2, 1), (3643, 1), (55663, 1), (117731, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3643
    · exact prime55663
    · exact prime117731
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime63780680407721 : Nat.Prime 63780680407721 := by
  apply prime_of_binary_lucas_certificate 63780680407721 3 [(2, 3), (5, 1), (1594517010193, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime1594517010193
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime77285267579519 : Nat.Prime 77285267579519 := by
  apply prime_of_binary_lucas_certificate 77285267579519 41 [(2, 1), (420191, 1), (91964449, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime420191
    · exact prime91964449
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime93732179979479 : Nat.Prime 93732179979479 := by
  apply prime_of_binary_lucas_certificate 93732179979479 13 [(2, 1), (53, 1), (3793, 1), (233130991, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime53
    · exact prime3793
    · exact prime233130991
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime127561360815443 : Nat.Prime 127561360815443 := by
  apply prime_of_binary_lucas_certificate 127561360815443 2 [(2, 1), (63780680407721, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime2
    · exact prime63780680407721
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime257256702743039 : Nat.Prime 257256702743039 := by
  apply prime_of_binary_lucas_certificate 257256702743039 23 [(2, 1), (23, 2), (243153783311, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime23
    · exact prime243153783311
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime500502608147959 : Nat.Prime 500502608147959 := by
  apply prime_of_binary_lucas_certificate 500502608147959 3 [(2, 1), (3, 1), (13, 1), (467, 1), (28843, 1), (476381, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime13
    · exact prime467
    · exact prime28843
    · exact prime476381
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime554965566550919 : Nat.Prime 554965566550919 := by
  apply prime_of_binary_lucas_certificate 554965566550919 17 [(2, 1), (421, 1), (659103998279, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime421
    · exact prime659103998279
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime5339572260422399 : Nat.Prime 5339572260422399 := by
  apply prime_of_binary_lucas_certificate 5339572260422399 23 [(2, 1), (59, 1), (1877, 1), (24107944793, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime59
    · exact prime1877
    · exact prime24107944793
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime104333526511572773 : Nat.Prime 104333526511572773 := by
  apply prime_of_binary_lucas_certificate 104333526511572773 2 [(2, 2), (47, 1), (554965566550919, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime47
    · exact prime554965566550919
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime208667053023145547 : Nat.Prime 208667053023145547 := by
  apply prime_of_binary_lucas_certificate 208667053023145547 2 [(2, 1), (104333526511572773, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime2
    · exact prime104333526511572773
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime470489622136934399 : Nat.Prime 470489622136934399 := by
  apply prime_of_binary_lucas_certificate 470489622136934399 29 [(2, 1), (84377, 1), (2788020563287, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime84377
    · exact prime2788020563287
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime1388310987993114481 : Nat.Prime 1388310987993114481 := by
  apply prime_of_binary_lucas_certificate 1388310987993114481 22 [(2, 4), (3, 1), (5, 1), (101, 1), (124493927, 1), (460051, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime101
    · exact prime124493927
    · exact prime460051
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime19838415892656730351 : Nat.Prime 19838415892656730351 := by
  apply prime_of_binary_lucas_certificate 19838415892656730351 11 [(2, 1), (3, 1), (5, 2), (17, 1), (83, 1), (93732179979479, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime17
    · exact prime83
    · exact prime93732179979479
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime51104428900363238399 : Nat.Prime 51104428900363238399 := by
  apply prime_of_binary_lucas_certificate 51104428900363238399 19 [(2, 1), (53, 1), (11927, 1), (40422340385429, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime53
    · exact prime11927
    · exact prime40422340385429
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime102208857800726476799 : Nat.Prime 102208857800726476799 := by
  apply prime_of_binary_lucas_certificate 102208857800726476799 19 [(2, 1), (51104428900363238399, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime2
    · exact prime51104428900363238399
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime483958036105479935999 : Nat.Prime 483958036105479935999 := by
  apply prime_of_binary_lucas_certificate 483958036105479935999 31 [(2, 1), (229, 1), (8060497, 1), (131093273123, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime229
    · exact prime8060497
    · exact prime131093273123
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime609348119602011297587 : Nat.Prime 609348119602011297587 := by
  apply prime_of_binary_lucas_certificate 609348119602011297587 2 [(2, 1), (13, 1), (269, 1), (683, 1), (127561360815443, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime13
    · exact prime269
    · exact prime683
    · exact prime127561360815443
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime139772373649170779718119 : Nat.Prime 139772373649170779718119 := by
  apply prime_of_binary_lucas_certificate 139772373649170779718119 7 [(2, 1), (71, 1), (709, 1), (1388310987993114481, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime71
    · exact prime709
    · exact prime1388310987993114481
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime1956813231088390916053667 : Nat.Prime 1956813231088390916053667 := by
  apply prime_of_binary_lucas_certificate 1956813231088390916053667 2 [(2, 1), (7, 1), (139772373649170779718119, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime7
    · exact prime139772373649170779718119
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime53916693990528892723199999 : Nat.Prime 53916693990528892723199999 := by
  apply prime_of_binary_lucas_certificate 53916693990528892723199999 47 [(2, 1), (131, 1), (986207, 1), (208667053023145547, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime131
    · exact prime986207
    · exact prime208667053023145547
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime20945473673717965747415039999 : Nat.Prime 20945473673717965747415039999 := by
  apply prime_of_binary_lucas_certificate 20945473673717965747415039999 29 [(2, 1), (20924440085561, 1), (500502608147959, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime20924440085561
    · exact prime500502608147959
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime2457086738434511623464029336738567547729689881482997 : Nat.Prime 2457086738434511623464029336738567547729689881482997 := by
  apply prime_of_binary_lucas_certificate 2457086738434511623464029336738567547729689881482997 2 [(2, 2), (3, 1), (83, 1), (863, 1), (236471, 1), (19838415892656730351, 1), (609348119602011297587, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime83
    · exact prime863
    · exact prime236471
    · exact prime19838415892656730351
    · exact prime609348119602011297587
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime9616119679400945438902492042208761893612639344198400289475059620249599999999 : Nat.Prime 9616119679400945438902492042208761893612639344198400289475059620249599999999 := by
  apply prime_of_binary_lucas_certificate 9616119679400945438902492042208761893612639344198400289475059620249599999999 61 [(2, 1), (1956813231088390916053667, 1), (2457086738434511623464029336738567547729689881482997, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime2
    · exact prime1956813231088390916053667
    · exact prime2457086738434511623464029336738567547729689881482997
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value1 : block 1 3 - 1 = 5 := by decide +kernel

private theorem row1 : ∃ k : ℕ, 1 ≤ k ∧ (block 1 k - 1).Prime := by
  refine ⟨3, by decide, ?_⟩
  rw [value1]
  exact prime5

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value2 : block 2 2 - 1 = 5 := by decide +kernel

private theorem row2 : ∃ k : ℕ, 1 ≤ k ∧ (block 2 k - 1).Prime := by
  refine ⟨2, by decide, ?_⟩
  rw [value2]
  exact prime5

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value3 : block 3 1 - 1 = 2 := by decide +kernel

private theorem row3 : ∃ k : ℕ, 1 ≤ k ∧ (block 3 k - 1).Prime := by
  refine ⟨1, by decide, ?_⟩
  rw [value3]
  exact prime2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value4 : block 4 1 - 1 = 3 := by decide +kernel

private theorem row4 : ∃ k : ℕ, 1 ≤ k ∧ (block 4 k - 1).Prime := by
  refine ⟨1, by decide, ?_⟩
  rw [value4]
  exact prime3

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value5 : block 5 2 - 1 = 29 := by decide +kernel

private theorem row5 : ∃ k : ℕ, 1 ≤ k ∧ (block 5 k - 1).Prime := by
  refine ⟨2, by decide, ?_⟩
  rw [value5]
  exact prime29

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value6 : block 6 1 - 1 = 5 := by decide +kernel

private theorem row6 : ∃ k : ℕ, 1 ≤ k ∧ (block 6 k - 1).Prime := by
  refine ⟨1, by decide, ?_⟩
  rw [value6]
  exact prime5

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value7 : block 7 3 - 1 = 503 := by decide +kernel

private theorem row7 : ∃ k : ℕ, 1 ≤ k ∧ (block 7 k - 1).Prime := by
  refine ⟨3, by decide, ?_⟩
  rw [value7]
  exact prime503

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value8 : block 8 1 - 1 = 7 := by decide +kernel

private theorem row8 : ∃ k : ℕ, 1 ≤ k ∧ (block 8 k - 1).Prime := by
  refine ⟨1, by decide, ?_⟩
  rw [value8]
  exact prime7

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value9 : block 9 2 - 1 = 89 := by decide +kernel

private theorem row9 : ∃ k : ℕ, 1 ≤ k ∧ (block 9 k - 1).Prime := by
  refine ⟨2, by decide, ?_⟩
  rw [value9]
  exact prime89

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value10 : block 10 2 - 1 = 109 := by decide +kernel

private theorem row10 : ∃ k : ℕ, 1 ≤ k ∧ (block 10 k - 1).Prime := by
  refine ⟨2, by decide, ?_⟩
  rw [value10]
  exact prime109

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value11 : block 11 2 - 1 = 131 := by decide +kernel

private theorem row11 : ∃ k : ℕ, 1 ≤ k ∧ (block 11 k - 1).Prime := by
  refine ⟨2, by decide, ?_⟩
  rw [value11]
  exact prime131

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value12 : block 12 1 - 1 = 11 := by decide +kernel

private theorem row12 : ∃ k : ℕ, 1 ≤ k ∧ (block 12 k - 1).Prime := by
  refine ⟨1, by decide, ?_⟩
  rw [value12]
  exact prime11

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value13 : block 13 2 - 1 = 181 := by decide +kernel

private theorem row13 : ∃ k : ℕ, 1 ≤ k ∧ (block 13 k - 1).Prime := by
  refine ⟨2, by decide, ?_⟩
  rw [value13]
  exact prime181

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value14 : block 14 1 - 1 = 13 := by decide +kernel

private theorem row14 : ∃ k : ℕ, 1 ≤ k ∧ (block 14 k - 1).Prime := by
  refine ⟨1, by decide, ?_⟩
  rw [value14]
  exact prime13

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value15 : block 15 2 - 1 = 239 := by decide +kernel

private theorem row15 : ∃ k : ℕ, 1 ≤ k ∧ (block 15 k - 1).Prime := by
  refine ⟨2, by decide, ?_⟩
  rw [value15]
  exact prime239

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value16 : block 16 2 - 1 = 271 := by decide +kernel

private theorem row16 : ∃ k : ℕ, 1 ≤ k ∧ (block 16 k - 1).Prime := by
  refine ⟨2, by decide, ?_⟩
  rw [value16]
  exact prime271

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value17 : block 17 3 - 1 = 5813 := by decide +kernel

private theorem row17 : ∃ k : ℕ, 1 ≤ k ∧ (block 17 k - 1).Prime := by
  refine ⟨3, by decide, ?_⟩
  rw [value17]
  exact prime5813

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value18 : block 18 1 - 1 = 17 := by decide +kernel

private theorem row18 : ∃ k : ℕ, 1 ≤ k ∧ (block 18 k - 1).Prime := by
  refine ⟨1, by decide, ?_⟩
  rw [value18]
  exact prime17

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value19 : block 19 2 - 1 = 379 := by decide +kernel

private theorem row19 : ∃ k : ℕ, 1 ≤ k ∧ (block 19 k - 1).Prime := by
  refine ⟨2, by decide, ?_⟩
  rw [value19]
  exact prime379

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value20 : block 20 1 - 1 = 19 := by decide +kernel

private theorem row20 : ∃ k : ℕ, 1 ≤ k ∧ (block 20 k - 1).Prime := by
  refine ⟨1, by decide, ?_⟩
  rw [value20]
  exact prime19

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value21 : block 21 2 - 1 = 461 := by decide +kernel

private theorem row21 : ∃ k : ℕ, 1 ≤ k ∧ (block 21 k - 1).Prime := by
  refine ⟨2, by decide, ?_⟩
  rw [value21]
  exact prime461

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value22 : block 22 3 - 1 = 12143 := by decide +kernel

private theorem row22 : ∃ k : ℕ, 1 ≤ k ∧ (block 22 k - 1).Prime := by
  refine ⟨3, by decide, ?_⟩
  rw [value22]
  exact prime12143

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value23 : block 23 3 - 1 = 13799 := by decide +kernel

private theorem row23 : ∃ k : ℕ, 1 ≤ k ∧ (block 23 k - 1).Prime := by
  refine ⟨3, by decide, ?_⟩
  rw [value23]
  exact prime13799

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value24 : block 24 1 - 1 = 23 := by decide +kernel

private theorem row24 : ∃ k : ℕ, 1 ≤ k ∧ (block 24 k - 1).Prime := by
  refine ⟨1, by decide, ?_⟩
  rw [value24]
  exact prime23

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value25 : block 25 17 - 1 = 53916693990528892723199999 := by decide +kernel

private theorem row25 : ∃ k : ℕ, 1 ≤ k ∧ (block 25 k - 1).Prime := by
  refine ⟨17, by decide, ?_⟩
  rw [value25]
  exact prime53916693990528892723199999

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value26 : block 26 2 - 1 = 701 := by decide +kernel

private theorem row26 : ∃ k : ℕ, 1 ≤ k ∧ (block 26 k - 1).Prime := by
  refine ⟨2, by decide, ?_⟩
  rw [value26]
  exact prime701

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value27 : block 27 4 - 1 = 657719 := by decide +kernel

private theorem row27 : ∃ k : ℕ, 1 ≤ k ∧ (block 27 k - 1).Prime := by
  refine ⟨4, by decide, ?_⟩
  rw [value27]
  exact prime657719

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value28 : block 28 2 - 1 = 811 := by decide +kernel

private theorem row28 : ∃ k : ℕ, 1 ≤ k ∧ (block 28 k - 1).Prime := by
  refine ⟨2, by decide, ?_⟩
  rw [value28]
  exact prime811

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value29 : block 29 6 - 1 = 968330879 := by decide +kernel

private theorem row29 : ∃ k : ℕ, 1 ≤ k ∧ (block 29 k - 1).Prime := by
  refine ⟨6, by decide, ?_⟩
  rw [value29]
  exact prime968330879

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value30 : block 30 1 - 1 = 29 := by decide +kernel

private theorem row30 : ∃ k : ℕ, 1 ≤ k ∧ (block 30 k - 1).Prime := by
  refine ⟨1, by decide, ?_⟩
  rw [value30]
  exact prime29

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value31 : block 31 2 - 1 = 991 := by decide +kernel

private theorem row31 : ∃ k : ℕ, 1 ≤ k ∧ (block 31 k - 1).Prime := by
  refine ⟨2, by decide, ?_⟩
  rw [value31]
  exact prime991

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value32 : block 32 1 - 1 = 31 := by decide +kernel

private theorem row32 : ∃ k : ℕ, 1 ≤ k ∧ (block 32 k - 1).Prime := by
  refine ⟨1, by decide, ?_⟩
  rw [value32]
  exact prime31

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value33 : block 33 10 - 1 = 5339572260422399 := by decide +kernel

private theorem row33 : ∃ k : ℕ, 1 ≤ k ∧ (block 33 k - 1).Prime := by
  refine ⟨10, by decide, ?_⟩
  rw [value33]
  exact prime5339572260422399

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value34 : block 34 3 - 1 = 42839 := by decide +kernel

private theorem row34 : ∃ k : ℕ, 1 ≤ k ∧ (block 34 k - 1).Prime := by
  refine ⟨3, by decide, ?_⟩
  rw [value34]
  exact prime42839

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value35 : block 35 2 - 1 = 1259 := by decide +kernel

private theorem row35 : ∃ k : ℕ, 1 ≤ k ∧ (block 35 k - 1).Prime := by
  refine ⟨2, by decide, ?_⟩
  rw [value35]
  exact prime1259

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value36 : block 36 9 - 1 = 257256702743039 := by decide +kernel

private theorem row36 : ∃ k : ℕ, 1 ≤ k ∧ (block 36 k - 1).Prime := by
  refine ⟨9, by decide, ?_⟩
  rw [value36]
  exact prime257256702743039

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value37 : block 37 3 - 1 = 54833 := by decide +kernel

private theorem row37 : ∃ k : ℕ, 1 ≤ k ∧ (block 37 k - 1).Prime := by
  refine ⟨3, by decide, ?_⟩
  rw [value37]
  exact prime54833

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value38 : block 38 1 - 1 = 37 := by decide +kernel

private theorem row38 : ∃ k : ℕ, 1 ≤ k ∧ (block 38 k - 1).Prime := by
  refine ⟨1, by decide, ?_⟩
  rw [value38]
  exact prime37

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value39 : block 39 2 - 1 = 1559 := by decide +kernel

private theorem row39 : ∃ k : ℕ, 1 ≤ k ∧ (block 39 k - 1).Prime := by
  refine ⟨2, by decide, ?_⟩
  rw [value39]
  exact prime1559

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value40 : block 40 3 - 1 = 68879 := by decide +kernel

private theorem row40 : ∃ k : ℕ, 1 ≤ k ∧ (block 40 k - 1).Prime := by
  refine ⟨3, by decide, ?_⟩
  rw [value40]
  exact prime68879

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value41 : block 41 2 - 1 = 1721 := by decide +kernel

private theorem row41 : ∃ k : ℕ, 1 ≤ k ∧ (block 41 k - 1).Prime := by
  refine ⟨2, by decide, ?_⟩
  rw [value41]
  exact prime1721

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value42 : block 42 1 - 1 = 41 := by decide +kernel

private theorem row42 : ∃ k : ℕ, 1 ≤ k ∧ (block 42 k - 1).Prime := by
  refine ⟨1, by decide, ?_⟩
  rw [value42]
  exact prime41

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value43 : block 43 4 - 1 = 3916439 := by decide +kernel

private theorem row43 : ∃ k : ℕ, 1 ≤ k ∧ (block 43 k - 1).Prime := by
  refine ⟨4, by decide, ?_⟩
  rw [value43]
  exact prime3916439

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value44 : block 44 1 - 1 = 43 := by decide +kernel

private theorem row44 : ∃ k : ℕ, 1 ≤ k ∧ (block 44 k - 1).Prime := by
  refine ⟨1, by decide, ?_⟩
  rw [value44]
  exact prime43

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value45 : block 45 2 - 1 = 2069 := by decide +kernel

private theorem row45 : ∃ k : ℕ, 1 ≤ k ∧ (block 45 k - 1).Prime := by
  refine ⟨2, by decide, ?_⟩
  rw [value45]
  exact prime2069

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value46 : block 46 2 - 1 = 2161 := by decide +kernel

private theorem row46 : ∃ k : ℕ, 1 ≤ k ∧ (block 46 k - 1).Prime := by
  refine ⟨2, by decide, ?_⟩
  rw [value46]
  exact prime2161

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value47 : block 47 3 - 1 = 110543 := by decide +kernel

private theorem row47 : ∃ k : ℕ, 1 ≤ k ∧ (block 47 k - 1).Prime := by
  refine ⟨3, by decide, ?_⟩
  rw [value47]
  exact prime110543

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value48 : block 48 1 - 1 = 47 := by decide +kernel

private theorem row48 : ∃ k : ℕ, 1 ≤ k ∧ (block 48 k - 1).Prime := by
  refine ⟨1, by decide, ?_⟩
  rw [value48]
  exact prime47

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value49 : block 49 4 - 1 = 6497399 := by decide +kernel

private theorem row49 : ∃ k : ℕ, 1 ≤ k ∧ (block 49 k - 1).Prime := by
  refine ⟨4, by decide, ?_⟩
  rw [value49]
  exact prime6497399

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value50 : block 50 2 - 1 = 2549 := by decide +kernel

private theorem row50 : ∃ k : ℕ, 1 ≤ k ∧ (block 50 k - 1).Prime := by
  refine ⟨2, by decide, ?_⟩
  rw [value50]
  exact prime2549

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value51 : block 51 8 - 1 = 77285267579519 := by decide +kernel

private theorem row51 : ∃ k : ℕ, 1 ≤ k ∧ (block 51 k - 1).Prime := by
  refine ⟨8, by decide, ?_⟩
  rw [value51]
  exact prime77285267579519

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value52 : block 52 7 - 1 = 1515397403519 := by decide +kernel

private theorem row52 : ∃ k : ℕ, 1 ≤ k ∧ (block 52 k - 1).Prime := by
  refine ⟨7, by decide, ?_⟩
  rw [value52]
  exact prime1515397403519

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value53 : block 53 2 - 1 = 2861 := by decide +kernel

private theorem row53 : ∃ k : ℕ, 1 ≤ k ∧ (block 53 k - 1).Prime := by
  refine ⟨2, by decide, ?_⟩
  rw [value53]
  exact prime2861

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value54 : block 54 1 - 1 = 53 := by decide +kernel

private theorem row54 : ∃ k : ℕ, 1 ≤ k ∧ (block 54 k - 1).Prime := by
  refine ⟨1, by decide, ?_⟩
  rw [value54]
  exact prime53

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value55 : block 55 2 - 1 = 3079 := by decide +kernel

private theorem row55 : ∃ k : ℕ, 1 ≤ k ∧ (block 55 k - 1).Prime := by
  refine ⟨2, by decide, ?_⟩
  rw [value55]
  exact prime3079

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value56 : block 56 2 - 1 = 3191 := by decide +kernel

private theorem row56 : ∃ k : ℕ, 1 ≤ k ∧ (block 56 k - 1).Prime := by
  refine ⟨2, by decide, ?_⟩
  rw [value56]
  exact prime3191

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value57 : block 57 3 - 1 = 195053 := by decide +kernel

private theorem row57 : ∃ k : ℕ, 1 ≤ k ∧ (block 57 k - 1).Prime := by
  refine ⟨3, by decide, ?_⟩
  rw [value57]
  exact prime195053

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value58 : block 58 3 - 1 = 205319 := by decide +kernel

private theorem row58 : ∃ k : ℕ, 1 ≤ k ∧ (block 58 k - 1).Prime := by
  refine ⟨3, by decide, ?_⟩
  rw [value58]
  exact prime205319

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value59 : block 59 2 - 1 = 3539 := by decide +kernel

private theorem row59 : ∃ k : ℕ, 1 ≤ k ∧ (block 59 k - 1).Prime := by
  refine ⟨2, by decide, ?_⟩
  rw [value59]
  exact prime3539

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value60 : block 60 1 - 1 = 59 := by decide +kernel

private theorem row60 : ∃ k : ℕ, 1 ≤ k ∧ (block 60 k - 1).Prime := by
  refine ⟨1, by decide, ?_⟩
  rw [value60]
  exact prime59

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value61 : block 61 11 - 1 = 102208857800726476799 := by decide +kernel

private theorem row61 : ∃ k : ℕ, 1 ≤ k ∧ (block 61 k - 1).Prime := by
  refine ⟨11, by decide, ?_⟩
  rw [value61]
  exact prime102208857800726476799

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value62 : block 62 1 - 1 = 61 := by decide +kernel

private theorem row62 : ∃ k : ℕ, 1 ≤ k ∧ (block 62 k - 1).Prime := by
  refine ⟨1, by decide, ?_⟩
  rw [value62]
  exact prime61

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value63 : block 63 3 - 1 = 262079 := by decide +kernel

private theorem row63 : ∃ k : ℕ, 1 ≤ k ∧ (block 63 k - 1).Prime := by
  refine ⟨3, by decide, ?_⟩
  rw [value63]
  exact prime262079

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value64 : block 64 2 - 1 = 4159 := by decide +kernel

private theorem row64 : ∃ k : ℕ, 1 ≤ k ∧ (block 64 k - 1).Prime := by
  refine ⟨2, by decide, ?_⟩
  rw [value64]
  exact prime4159

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value65 : block 65 2 - 1 = 4289 := by decide +kernel

private theorem row65 : ∃ k : ℕ, 1 ≤ k ∧ (block 65 k - 1).Prime := by
  refine ⟨2, by decide, ?_⟩
  rw [value65]
  exact prime4289

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value66 : block 66 2 - 1 = 4421 := by decide +kernel

private theorem row66 : ∃ k : ℕ, 1 ≤ k ∧ (block 66 k - 1).Prime := by
  refine ⟨2, by decide, ?_⟩
  rw [value66]
  exact prime4421

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value67 : block 67 5 - 1 = 1562389079 := by decide +kernel

private theorem row67 : ∃ k : ℕ, 1 ≤ k ∧ (block 67 k - 1).Prime := by
  refine ⟨5, by decide, ?_⟩
  rw [value67]
  exact prime1562389079

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value68 : block 68 1 - 1 = 67 := by decide +kernel

private theorem row68 : ∃ k : ℕ, 1 ≤ k ∧ (block 68 k - 1).Prime := by
  refine ⟨1, by decide, ?_⟩
  rw [value68]
  exact prime67

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value69 : block 69 3 - 1 = 342929 := by decide +kernel

private theorem row69 : ∃ k : ℕ, 1 ≤ k ∧ (block 69 k - 1).Prime := by
  refine ⟨3, by decide, ?_⟩
  rw [value69]
  exact prime342929

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value70 : block 70 2 - 1 = 4969 := by decide +kernel

private theorem row70 : ∃ k : ℕ, 1 ≤ k ∧ (block 70 k - 1).Prime := by
  refine ⟨2, by decide, ?_⟩
  rw [value70]
  exact prime4969

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value71 : block 71 11 - 1 = 483958036105479935999 := by decide +kernel

private theorem row71 : ∃ k : ℕ, 1 ≤ k ∧ (block 71 k - 1).Prime := by
  refine ⟨11, by decide, ?_⟩
  rw [value71]
  exact prime483958036105479935999

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value72 : block 72 1 - 1 = 71 := by decide +kernel

private theorem row72 : ∃ k : ℕ, 1 ≤ k ∧ (block 72 k - 1).Prime := by
  refine ⟨1, by decide, ?_⟩
  rw [value72]
  exact prime71

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value73 : block 73 4 - 1 = 30791399 := by decide +kernel

private theorem row73 : ∃ k : ℕ, 1 ≤ k ∧ (block 73 k - 1).Prime := by
  refine ⟨4, by decide, ?_⟩
  rw [value73]
  exact prime30791399

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value74 : block 74 1 - 1 = 73 := by decide +kernel

private theorem row74 : ∃ k : ℕ, 1 ≤ k ∧ (block 74 k - 1).Prime := by
  refine ⟨1, by decide, ?_⟩
  rw [value74]
  exact prime73

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value75 : block 75 3 - 1 = 438899 := by decide +kernel

private theorem row75 : ∃ k : ℕ, 1 ≤ k ∧ (block 75 k - 1).Prime := by
  refine ⟨3, by decide, ?_⟩
  rw [value75]
  exact prime438899

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value76 : block 76 2 - 1 = 5851 := by decide +kernel

private theorem row76 : ∃ k : ℕ, 1 ≤ k ∧ (block 76 k - 1).Prime := by
  refine ⟨2, by decide, ?_⟩
  rw [value76]
  exact prime5851

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value77 : block 77 7 - 1 = 20925669885119 := by decide +kernel

private theorem row77 : ∃ k : ℕ, 1 ≤ k ∧ (block 77 k - 1).Prime := by
  refine ⟨7, by decide, ?_⟩
  rw [value77]
  exact prime20925669885119

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value78 : block 78 7 - 1 = 22828003511039 := by decide +kernel

private theorem row78 : ∃ k : ℕ, 1 ≤ k ∧ (block 78 k - 1).Prime := by
  refine ⟨7, by decide, ?_⟩
  rw [value78]
  exact prime22828003511039

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value79 : block 79 5 - 1 = 3484127519 := by decide +kernel

private theorem row79 : ∃ k : ℕ, 1 ≤ k ∧ (block 79 k - 1).Prime := by
  refine ⟨5, by decide, ?_⟩
  rw [value79]
  exact prime3484127519

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value80 : block 80 1 - 1 = 79 := by decide +kernel

private theorem row80 : ∃ k : ℕ, 1 ≤ k ∧ (block 80 k - 1).Prime := by
  refine ⟨1, by decide, ?_⟩
  rw [value80]
  exact prime79

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value81 : block 81 4 - 1 = 46308023 := by decide +kernel

private theorem row81 : ∃ k : ℕ, 1 ≤ k ∧ (block 81 k - 1).Prime := by
  refine ⟨4, by decide, ?_⟩
  rw [value81]
  exact prime46308023

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value82 : block 82 38 - 1 = 9616119679400945438902492042208761893612639344198400289475059620249599999999 := by decide +kernel

private theorem row82 : ∃ k : ℕ, 1 ≤ k ∧ (block 82 k - 1).Prime := by
  refine ⟨38, by decide, ?_⟩
  rw [value82]
  exact prime9616119679400945438902492042208761893612639344198400289475059620249599999999

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value83 : block 83 2 - 1 = 6971 := by decide +kernel

private theorem row83 : ∃ k : ℕ, 1 ≤ k ∧ (block 83 k - 1).Prime := by
  refine ⟨2, by decide, ?_⟩
  rw [value83]
  exact prime6971

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value84 : block 84 1 - 1 = 83 := by decide +kernel

private theorem row84 : ∃ k : ℕ, 1 ≤ k ∧ (block 84 k - 1).Prime := by
  refine ⟨1, by decide, ?_⟩
  rw [value84]
  exact prime83

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value85 : block 85 2 - 1 = 7309 := by decide +kernel

private theorem row85 : ∃ k : ℕ, 1 ≤ k ∧ (block 85 k - 1).Prime := by
  refine ⟨2, by decide, ?_⟩
  rw [value85]
  exact prime7309

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value86 : block 86 2 - 1 = 7481 := by decide +kernel

private theorem row86 : ∃ k : ℕ, 1 ≤ k ∧ (block 86 k - 1).Prime := by
  refine ⟨2, by decide, ?_⟩
  rw [value86]
  exact prime7481

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value87 : block 87 7 - 1 = 47747057117759 := by decide +kernel

private theorem row87 : ∃ k : ℕ, 1 ≤ k ∧ (block 87 k - 1).Prime := by
  refine ⟨7, by decide, ?_⟩
  rw [value87]
  exact prime47747057117759

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value88 : block 88 9 - 1 = 470489622136934399 := by decide +kernel

private theorem row88 : ∃ k : ℕ, 1 ≤ k ∧ (block 88 k - 1).Prime := by
  refine ⟨9, by decide, ?_⟩
  rw [value88]
  exact prime470489622136934399

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value89 : block 89 2 - 1 = 8009 := by decide +kernel

private theorem row89 : ∃ k : ℕ, 1 ≤ k ∧ (block 89 k - 1).Prime := by
  refine ⟨2, by decide, ?_⟩
  rw [value89]
  exact prime8009

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value90 : block 90 1 - 1 = 89 := by decide +kernel

private theorem row90 : ∃ k : ℕ, 1 ≤ k ∧ (block 90 k - 1).Prime := by
  refine ⟨1, by decide, ?_⟩
  rw [value90]
  exact prime89

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value91 : block 91 4 - 1 = 73188023 := by decide +kernel

private theorem row91 : ∃ k : ℕ, 1 ≤ k ∧ (block 91 k - 1).Prime := by
  refine ⟨4, by decide, ?_⟩
  rw [value91]
  exact prime73188023

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value92 : block 92 4 - 1 = 76405079 := by decide +kernel

private theorem row92 : ∃ k : ℕ, 1 ≤ k ∧ (block 92 k - 1).Prime := by
  refine ⟨4, by decide, ?_⟩
  rw [value92]
  exact prime76405079

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value93 : block 93 2 - 1 = 8741 := by decide +kernel

private theorem row93 : ∃ k : ℕ, 1 ≤ k ∧ (block 93 k - 1).Prime := by
  refine ⟨2, by decide, ?_⟩
  rw [value93]
  exact prime8741

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value94 : block 94 2 - 1 = 8929 := by decide +kernel

private theorem row94 : ∃ k : ℕ, 1 ≤ k ∧ (block 94 k - 1).Prime := by
  refine ⟨2, by decide, ?_⟩
  rw [value94]
  exact prime8929

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value95 : block 95 4 - 1 = 86694719 := by decide +kernel

private theorem row95 : ∃ k : ℕ, 1 ≤ k ∧ (block 95 k - 1).Prime := by
  refine ⟨4, by decide, ?_⟩
  rw [value95]
  exact prime86694719

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value96 : block 96 2 - 1 = 9311 := by decide +kernel

private theorem row96 : ∃ k : ℕ, 1 ≤ k ∧ (block 96 k - 1).Prime := by
  refine ⟨2, by decide, ?_⟩
  rw [value96]
  exact prime9311

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value97 : block 97 3 - 1 = 941093 := by decide +kernel

private theorem row97 : ∃ k : ℕ, 1 ≤ k ∧ (block 97 k - 1).Prime := by
  refine ⟨3, by decide, ?_⟩
  rw [value97]
  exact prime941093

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value98 : block 98 1 - 1 = 97 := by decide +kernel

private theorem row98 : ∃ k : ℕ, 1 ≤ k ∧ (block 98 k - 1).Prime := by
  refine ⟨1, by decide, ?_⟩
  rw [value98]
  exact prime97

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value99 : block 99 14 - 1 = 20945473673717965747415039999 := by decide +kernel

private theorem row99 : ∃ k : ℕ, 1 ≤ k ∧ (block 99 k - 1).Prime := by
  refine ⟨14, by decide, ?_⟩
  rw [value99]
  exact prime20945473673717965747415039999

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem value100 : block 100 2 - 1 = 10099 := by decide +kernel

private theorem row100 : ∃ k : ℕ, 1 ≤ k ∧ (block 100 k - 1).Prime := by
  refine ⟨2, by decide, ?_⟩
  rw [value100]
  exact prime10099

set_option maxHeartbeats 1500000 in
theorem lower : OMA.R_oeis_a172125_R1.H1 := by
  intro n hn hN
  interval_cases n
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
  · exact row24
  · exact row25
  · exact row26
  · exact row27
  · exact row28
  · exact row29
  · exact row30
  · exact row31
  · exact row32
  · exact row33
  · exact row34
  · exact row35
  · exact row36
  · exact row37
  · exact row38
  · exact row39
  · exact row40
  · exact row41
  · exact row42
  · exact row43
  · exact row44
  · exact row45
  · exact row46
  · exact row47
  · exact row48
  · exact row49
  · exact row50
  · exact row51
  · exact row52
  · exact row53
  · exact row54
  · exact row55
  · exact row56
  · exact row57
  · exact row58
  · exact row59
  · exact row60
  · exact row61
  · exact row62
  · exact row63
  · exact row64
  · exact row65
  · exact row66
  · exact row67
  · exact row68
  · exact row69
  · exact row70
  · exact row71
  · exact row72
  · exact row73
  · exact row74
  · exact row75
  · exact row76
  · exact row77
  · exact row78
  · exact row79
  · exact row80
  · exact row81
  · exact row82
  · exact row83
  · exact row84
  · exact row85
  · exact row86
  · exact row87
  · exact row88
  · exact row89
  · exact row90
  · exact row91
  · exact row92
  · exact row93
  · exact row94
  · exact row95
  · exact row96
  · exact row97
  · exact row98
  · exact row99
  · exact row100
end BlockPrimeCert

theorem OMA.solution : OMA.R_oeis_a172125_R1.H1 := BlockPrimeCert.lower
