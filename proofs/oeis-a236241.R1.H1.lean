import OMAReductions.R_oeis_a236241_R1
import Mathlib

/- Zhi-Wei Sun's conjecture, in the bounded range of the reduction by @goldjoshua81-dev.
The binary Lucas verifier follows the checked A088104 proof and @KoaOkano's PR #121585. -/
namespace TotientBinomial
open OMA.S_oeis_a236241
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

/- Lucas primality with a complete factorization of p - 1 and binary modular powers. -/
set_option maxRecDepth 8192 in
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



private theorem indexEq (m p : ℕ) (h : Nat.count Nat.Prime p = m - 1)
    (hp : p.Prime) : prime m = p := by
  unfold prime
  rw [← h]
  exact Nat.nth_count hp

set_option maxRecDepth 8192 in
private theorem prime263 : Nat.Prime 263 := by
  apply prime_of_binary_lucas_certificate 263 5 [(2, 1), (131, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide +kernel
  · decide +kernel

private theorem sum5 : (Nat.choose (2*5) 5 + prime 5).Prime := by
  rw [indexEq 5 11 (by decide +kernel) (by decide +kernel), Nat.choose_eq_factorial_div_factorial (by decide : 5 ≤ 2*5)]
  exact prime263

set_option maxRecDepth 8192 in
private theorem prime937 : Nat.Prime 937 := by
  apply prime_of_binary_lucas_certificate 937 5 [(2, 3), (3, 2), (13, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide +kernel
  · decide +kernel

private theorem sum6 : (Nat.choose (2*6) 6 + prime 6).Prime := by
  rw [indexEq 6 13 (by decide +kernel) (by decide +kernel), Nat.choose_eq_factorial_div_factorial (by decide : 6 ≤ 2*6)]
  exact prime937

set_option maxRecDepth 8192 in
private theorem prime3449 : Nat.Prime 3449 := by
  apply prime_of_binary_lucas_certificate 3449 3 [(2, 3), (431, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide +kernel
  · decide +kernel

private theorem sum7 : (Nat.choose (2*7) 7 + prime 7).Prime := by
  rw [indexEq 7 17 (by decide +kernel) (by decide +kernel), Nat.choose_eq_factorial_div_factorial (by decide : 7 ≤ 2*7)]
  exact prime3449

set_option maxRecDepth 8192 in
private theorem prime12889 : Nat.Prime 12889 := by
  apply prime_of_binary_lucas_certificate 12889 13 [(2, 3), (3, 2), (179, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide +kernel
  · decide +kernel

private theorem sum8 : (Nat.choose (2*8) 8 + prime 8).Prime := by
  rw [indexEq 8 19 (by decide +kernel) (by decide +kernel), Nat.choose_eq_factorial_div_factorial (by decide : 8 ≤ 2*8)]
  exact prime12889

set_option maxRecDepth 8192 in
private theorem prime2704193 : Nat.Prime 2704193 := by
  apply prime_of_binary_lucas_certificate 2704193 3 [(2, 6), (29, 1), (31, 1), (47, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel

private theorem sum12 : (Nat.choose (2*12) 12 + prime 12).Prime := by
  rw [indexEq 12 37 (by decide +kernel) (by decide +kernel), Nat.choose_eq_factorial_div_factorial (by decide : 12 ≤ 2*12)]
  exact prime2704193

set_option maxRecDepth 8192 in
private theorem prime10400641 : Nat.Prime 10400641 := by
  apply prime_of_binary_lucas_certificate 10400641 7 [(2, 7), (3, 1), (5, 1), (5417, 1)] (by decide) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel

private theorem sum13 : (Nat.choose (2*13) 13 + prime 13).Prime := by
  rw [indexEq 13 41 (by decide +kernel) (by decide +kernel), Nat.choose_eq_factorial_div_factorial (by decide : 13 ≤ 2*13)]
  exact prime10400641

private theorem phi1 : Nat.totient 1 = 1 := Nat.totient_one

private theorem phi2 : Nat.totient 2 = 1 := Nat.totient_prime (p := 2) (by decide)

private theorem phi3 : Nat.totient 3 = 2 := Nat.totient_prime (p := 3) (by decide)

private theorem phi4 : Nat.totient 4 = 2 := by
  calc
    Nat.totient 4 = 2 * Nat.totient 2 := Nat.totient_mul_of_prime_of_dvd (p := 2) (n := 2) (by decide) (by decide)
    _ = _ := by rw [phi2]

private theorem phi5 : Nat.totient 5 = 4 := Nat.totient_prime (p := 5) (by decide)

private theorem phi6 : Nat.totient 6 = 2 := by
  calc
    Nat.totient 6 = (2 - 1) * Nat.totient 3 := Nat.totient_mul_of_prime_of_not_dvd (p := 2) (n := 3) (by decide) (by decide)
    _ = _ := by rw [phi3]

private theorem phi7 : Nat.totient 7 = 6 := Nat.totient_prime (p := 7) (by decide)

private theorem phi8 : Nat.totient 8 = 4 := by
  calc
    Nat.totient 8 = 2 * Nat.totient 4 := Nat.totient_mul_of_prime_of_dvd (p := 2) (n := 4) (by decide) (by decide)
    _ = _ := by rw [phi4]

private theorem phi9 : Nat.totient 9 = 6 := by
  calc
    Nat.totient 9 = 3 * Nat.totient 3 := Nat.totient_mul_of_prime_of_dvd (p := 3) (n := 3) (by decide) (by decide)
    _ = _ := by rw [phi3]

private theorem phi10 : Nat.totient 10 = 4 := by
  calc
    Nat.totient 10 = (2 - 1) * Nat.totient 5 := Nat.totient_mul_of_prime_of_not_dvd (p := 2) (n := 5) (by decide) (by decide)
    _ = _ := by rw [phi5]

private theorem phi11 : Nat.totient 11 = 10 := Nat.totient_prime (p := 11) (by decide)

private theorem phi12 : Nat.totient 12 = 4 := by
  calc
    Nat.totient 12 = 2 * Nat.totient 6 := Nat.totient_mul_of_prime_of_dvd (p := 2) (n := 6) (by decide) (by decide)
    _ = _ := by rw [phi6]

private theorem phi13 : Nat.totient 13 = 12 := Nat.totient_prime (p := 13) (by decide)

private theorem phi14 : Nat.totient 14 = 6 := by
  calc
    Nat.totient 14 = (2 - 1) * Nat.totient 7 := Nat.totient_mul_of_prime_of_not_dvd (p := 2) (n := 7) (by decide) (by decide)
    _ = _ := by rw [phi7]

private theorem phi15 : Nat.totient 15 = 8 := by
  calc
    Nat.totient 15 = (3 - 1) * Nat.totient 5 := Nat.totient_mul_of_prime_of_not_dvd (p := 3) (n := 5) (by decide) (by decide)
    _ = _ := by rw [phi5]

private theorem phi16 : Nat.totient 16 = 8 := by
  calc
    Nat.totient 16 = 2 * Nat.totient 8 := Nat.totient_mul_of_prime_of_dvd (p := 2) (n := 8) (by decide) (by decide)
    _ = _ := by rw [phi8]

private theorem phi17 : Nat.totient 17 = 16 := Nat.totient_prime (p := 17) (by decide)

private theorem phi18 : Nat.totient 18 = 6 := by
  calc
    Nat.totient 18 = (2 - 1) * Nat.totient 9 := Nat.totient_mul_of_prime_of_not_dvd (p := 2) (n := 9) (by decide) (by decide)
    _ = _ := by rw [phi9]

private theorem phi20 : Nat.totient 20 = 8 := by
  calc
    Nat.totient 20 = 2 * Nat.totient 10 := Nat.totient_mul_of_prime_of_dvd (p := 2) (n := 10) (by decide) (by decide)
    _ = _ := by rw [phi10]

private theorem phi21 : Nat.totient 21 = 12 := by
  calc
    Nat.totient 21 = (3 - 1) * Nat.totient 7 := Nat.totient_mul_of_prime_of_not_dvd (p := 3) (n := 7) (by decide) (by decide)
    _ = _ := by rw [phi7]

private theorem phi22 : Nat.totient 22 = 10 := by
  calc
    Nat.totient 22 = (2 - 1) * Nat.totient 11 := Nat.totient_mul_of_prime_of_not_dvd (p := 2) (n := 11) (by decide) (by decide)
    _ = _ := by rw [phi11]

private theorem phi24 : Nat.totient 24 = 8 := by
  calc
    Nat.totient 24 = 2 * Nat.totient 12 := Nat.totient_mul_of_prime_of_dvd (p := 2) (n := 12) (by decide) (by decide)
    _ = _ := by rw [phi12]

private theorem phi25 : Nat.totient 25 = 20 := by
  calc
    Nat.totient 25 = 5 * Nat.totient 5 := Nat.totient_mul_of_prime_of_dvd (p := 5) (n := 5) (by decide) (by decide)
    _ = _ := by rw [phi5]

private theorem phi26 : Nat.totient 26 = 12 := by
  calc
    Nat.totient 26 = (2 - 1) * Nat.totient 13 := Nat.totient_mul_of_prime_of_not_dvd (p := 2) (n := 13) (by decide) (by decide)
    _ = _ := by rw [phi13]

private theorem phi28 : Nat.totient 28 = 12 := by
  calc
    Nat.totient 28 = 2 * Nat.totient 14 := Nat.totient_mul_of_prime_of_dvd (p := 2) (n := 14) (by decide) (by decide)
    _ = _ := by rw [phi14]

private theorem phi29 : Nat.totient 29 = 28 := Nat.totient_prime (p := 29) (by decide)

private theorem phi30 : Nat.totient 30 = 8 := by
  calc
    Nat.totient 30 = (2 - 1) * Nat.totient 15 := Nat.totient_mul_of_prime_of_not_dvd (p := 2) (n := 15) (by decide) (by decide)
    _ = _ := by rw [phi15]

private theorem phi32 : Nat.totient 32 = 16 := by
  calc
    Nat.totient 32 = 2 * Nat.totient 16 := Nat.totient_mul_of_prime_of_dvd (p := 2) (n := 16) (by decide) (by decide)
    _ = _ := by rw [phi16]

private theorem phi33 : Nat.totient 33 = 20 := by
  calc
    Nat.totient 33 = (3 - 1) * Nat.totient 11 := Nat.totient_mul_of_prime_of_not_dvd (p := 3) (n := 11) (by decide) (by decide)
    _ = _ := by rw [phi11]

private theorem phi34 : Nat.totient 34 = 16 := by
  calc
    Nat.totient 34 = (2 - 1) * Nat.totient 17 := Nat.totient_mul_of_prime_of_not_dvd (p := 2) (n := 17) (by decide) (by decide)
    _ = _ := by rw [phi17]

private theorem phi35 : Nat.totient 35 = 24 := by
  calc
    Nat.totient 35 = (5 - 1) * Nat.totient 7 := Nat.totient_mul_of_prime_of_not_dvd (p := 5) (n := 7) (by decide) (by decide)
    _ = _ := by rw [phi7]

private theorem phi36 : Nat.totient 36 = 12 := by
  calc
    Nat.totient 36 = 2 * Nat.totient 18 := Nat.totient_mul_of_prime_of_dvd (p := 2) (n := 18) (by decide) (by decide)
    _ = _ := by rw [phi18]

private theorem phi39 : Nat.totient 39 = 24 := by
  calc
    Nat.totient 39 = (3 - 1) * Nat.totient 13 := Nat.totient_mul_of_prime_of_not_dvd (p := 3) (n := 13) (by decide) (by decide)
    _ = _ := by rw [phi13]

private theorem phi40 : Nat.totient 40 = 16 := by
  calc
    Nat.totient 40 = 2 * Nat.totient 20 := Nat.totient_mul_of_prime_of_dvd (p := 2) (n := 20) (by decide) (by decide)
    _ = _ := by rw [phi20]

private theorem phi41 : Nat.totient 41 = 40 := Nat.totient_prime (p := 41) (by decide)

private theorem phi42 : Nat.totient 42 = 12 := by
  calc
    Nat.totient 42 = (2 - 1) * Nat.totient 21 := Nat.totient_mul_of_prime_of_not_dvd (p := 2) (n := 21) (by decide) (by decide)
    _ = _ := by rw [phi21]

private theorem phi44 : Nat.totient 44 = 20 := by
  calc
    Nat.totient 44 = 2 * Nat.totient 22 := Nat.totient_mul_of_prime_of_dvd (p := 2) (n := 22) (by decide) (by decide)
    _ = _ := by rw [phi22]

private theorem phi45 : Nat.totient 45 = 24 := by
  calc
    Nat.totient 45 = 3 * Nat.totient 15 := Nat.totient_mul_of_prime_of_dvd (p := 3) (n := 15) (by decide) (by decide)
    _ = _ := by rw [phi15]

private theorem phi48 : Nat.totient 48 = 16 := by
  calc
    Nat.totient 48 = 2 * Nat.totient 24 := Nat.totient_mul_of_prime_of_dvd (p := 2) (n := 24) (by decide) (by decide)
    _ = _ := by rw [phi24]

private theorem phi50 : Nat.totient 50 = 20 := by
  calc
    Nat.totient 50 = (2 - 1) * Nat.totient 25 := Nat.totient_mul_of_prime_of_not_dvd (p := 2) (n := 25) (by decide) (by decide)
    _ = _ := by rw [phi25]

private theorem phi51 : Nat.totient 51 = 32 := by
  calc
    Nat.totient 51 = (3 - 1) * Nat.totient 17 := Nat.totient_mul_of_prime_of_not_dvd (p := 3) (n := 17) (by decide) (by decide)
    _ = _ := by rw [phi17]

private theorem phi52 : Nat.totient 52 = 24 := by
  calc
    Nat.totient 52 = 2 * Nat.totient 26 := Nat.totient_mul_of_prime_of_dvd (p := 2) (n := 26) (by decide) (by decide)
    _ = _ := by rw [phi26]

private theorem phi55 : Nat.totient 55 = 40 := by
  calc
    Nat.totient 55 = (5 - 1) * Nat.totient 11 := Nat.totient_mul_of_prime_of_not_dvd (p := 5) (n := 11) (by decide) (by decide)
    _ = _ := by rw [phi11]

private theorem phi56 : Nat.totient 56 = 24 := by
  calc
    Nat.totient 56 = 2 * Nat.totient 28 := Nat.totient_mul_of_prime_of_dvd (p := 2) (n := 28) (by decide) (by decide)
    _ = _ := by rw [phi28]

private theorem phi58 : Nat.totient 58 = 28 := by
  calc
    Nat.totient 58 = (2 - 1) * Nat.totient 29 := Nat.totient_mul_of_prime_of_not_dvd (p := 2) (n := 29) (by decide) (by decide)
    _ = _ := by rw [phi29]

private theorem phi60 : Nat.totient 60 = 16 := by
  calc
    Nat.totient 60 = 2 * Nat.totient 30 := Nat.totient_mul_of_prime_of_dvd (p := 2) (n := 30) (by decide) (by decide)
    _ = _ := by rw [phi30]

private theorem phi64 : Nat.totient 64 = 32 := by
  calc
    Nat.totient 64 = 2 * Nat.totient 32 := Nat.totient_mul_of_prime_of_dvd (p := 2) (n := 32) (by decide) (by decide)
    _ = _ := by rw [phi32]

private theorem phi65 : Nat.totient 65 = 48 := by
  calc
    Nat.totient 65 = (5 - 1) * Nat.totient 13 := Nat.totient_mul_of_prime_of_not_dvd (p := 5) (n := 13) (by decide) (by decide)
    _ = _ := by rw [phi13]

private theorem phi66 : Nat.totient 66 = 20 := by
  calc
    Nat.totient 66 = (2 - 1) * Nat.totient 33 := Nat.totient_mul_of_prime_of_not_dvd (p := 2) (n := 33) (by decide) (by decide)
    _ = _ := by rw [phi33]

private theorem phi68 : Nat.totient 68 = 32 := by
  calc
    Nat.totient 68 = 2 * Nat.totient 34 := Nat.totient_mul_of_prime_of_dvd (p := 2) (n := 34) (by decide) (by decide)
    _ = _ := by rw [phi34]

private theorem phi70 : Nat.totient 70 = 24 := by
  calc
    Nat.totient 70 = (2 - 1) * Nat.totient 35 := Nat.totient_mul_of_prime_of_not_dvd (p := 2) (n := 35) (by decide) (by decide)
    _ = _ := by rw [phi35]

private theorem phi72 : Nat.totient 72 = 24 := by
  calc
    Nat.totient 72 = 2 * Nat.totient 36 := Nat.totient_mul_of_prime_of_dvd (p := 2) (n := 36) (by decide) (by decide)
    _ = _ := by rw [phi36]

private theorem phi75 : Nat.totient 75 = 40 := by
  calc
    Nat.totient 75 = (3 - 1) * Nat.totient 25 := Nat.totient_mul_of_prime_of_not_dvd (p := 3) (n := 25) (by decide) (by decide)
    _ = _ := by rw [phi25]

private theorem phi78 : Nat.totient 78 = 24 := by
  calc
    Nat.totient 78 = (2 - 1) * Nat.totient 39 := Nat.totient_mul_of_prime_of_not_dvd (p := 2) (n := 39) (by decide) (by decide)
    _ = _ := by rw [phi39]

private theorem phi80 : Nat.totient 80 = 32 := by
  calc
    Nat.totient 80 = 2 * Nat.totient 40 := Nat.totient_mul_of_prime_of_dvd (p := 2) (n := 40) (by decide) (by decide)
    _ = _ := by rw [phi40]

private theorem phi82 : Nat.totient 82 = 40 := by
  calc
    Nat.totient 82 = (2 - 1) * Nat.totient 41 := Nat.totient_mul_of_prime_of_not_dvd (p := 2) (n := 41) (by decide) (by decide)
    _ = _ := by rw [phi41]

private theorem phi84 : Nat.totient 84 = 24 := by
  calc
    Nat.totient 84 = 2 * Nat.totient 42 := Nat.totient_mul_of_prime_of_dvd (p := 2) (n := 42) (by decide) (by decide)
    _ = _ := by rw [phi42]

private theorem phi88 : Nat.totient 88 = 40 := by
  calc
    Nat.totient 88 = 2 * Nat.totient 44 := Nat.totient_mul_of_prime_of_dvd (p := 2) (n := 44) (by decide) (by decide)
    _ = _ := by rw [phi44]

private theorem phi90 : Nat.totient 90 = 24 := by
  calc
    Nat.totient 90 = (2 - 1) * Nat.totient 45 := Nat.totient_mul_of_prime_of_not_dvd (p := 2) (n := 45) (by decide) (by decide)
    _ = _ := by rw [phi45]

private theorem phi96 : Nat.totient 96 = 32 := by
  calc
    Nat.totient 96 = 2 * Nat.totient 48 := Nat.totient_mul_of_prime_of_dvd (p := 2) (n := 48) (by decide) (by decide)
    _ = _ := by rw [phi48]

private theorem phi100 : Nat.totient 100 = 40 := by
  calc
    Nat.totient 100 = 2 * Nat.totient 50 := Nat.totient_mul_of_prime_of_dvd (p := 2) (n := 50) (by decide) (by decide)
    _ = _ := by rw [phi50]

private theorem phi102 : Nat.totient 102 = 32 := by
  calc
    Nat.totient 102 = (2 - 1) * Nat.totient 51 := Nat.totient_mul_of_prime_of_not_dvd (p := 2) (n := 51) (by decide) (by decide)
    _ = _ := by rw [phi51]

private theorem phi104 : Nat.totient 104 = 48 := by
  calc
    Nat.totient 104 = 2 * Nat.totient 52 := Nat.totient_mul_of_prime_of_dvd (p := 2) (n := 52) (by decide) (by decide)
    _ = _ := by rw [phi52]

private theorem phi105 : Nat.totient 105 = 48 := by
  calc
    Nat.totient 105 = (3 - 1) * Nat.totient 35 := Nat.totient_mul_of_prime_of_not_dvd (p := 3) (n := 35) (by decide) (by decide)
    _ = _ := by rw [phi35]

private theorem phi110 : Nat.totient 110 = 40 := by
  calc
    Nat.totient 110 = (2 - 1) * Nat.totient 55 := Nat.totient_mul_of_prime_of_not_dvd (p := 2) (n := 55) (by decide) (by decide)
    _ = _ := by rw [phi55]

private theorem phi112 : Nat.totient 112 = 48 := by
  calc
    Nat.totient 112 = 2 * Nat.totient 56 := Nat.totient_mul_of_prime_of_dvd (p := 2) (n := 56) (by decide) (by decide)
    _ = _ := by rw [phi56]

private theorem phi116 : Nat.totient 116 = 56 := by
  calc
    Nat.totient 116 = 2 * Nat.totient 58 := Nat.totient_mul_of_prime_of_dvd (p := 2) (n := 58) (by decide) (by decide)
    _ = _ := by rw [phi58]

private theorem phi120 : Nat.totient 120 = 32 := by
  calc
    Nat.totient 120 = 2 * Nat.totient 60 := Nat.totient_mul_of_prime_of_dvd (p := 2) (n := 60) (by decide) (by decide)
    _ = _ := by rw [phi60]

private theorem phi123 : Nat.totient 123 = 80 := by
  calc
    Nat.totient 123 = (3 - 1) * Nat.totient 41 := Nat.totient_mul_of_prime_of_not_dvd (p := 3) (n := 41) (by decide) (by decide)
    _ = _ := by rw [phi41]

private theorem phi128 : Nat.totient 128 = 64 := by
  calc
    Nat.totient 128 = 2 * Nat.totient 64 := Nat.totient_mul_of_prime_of_dvd (p := 2) (n := 64) (by decide) (by decide)
    _ = _ := by rw [phi64]

private theorem phi130 : Nat.totient 130 = 48 := by
  calc
    Nat.totient 130 = (2 - 1) * Nat.totient 65 := Nat.totient_mul_of_prime_of_not_dvd (p := 2) (n := 65) (by decide) (by decide)
    _ = _ := by rw [phi65]

private theorem phi132 : Nat.totient 132 = 40 := by
  calc
    Nat.totient 132 = 2 * Nat.totient 66 := Nat.totient_mul_of_prime_of_dvd (p := 2) (n := 66) (by decide) (by decide)
    _ = _ := by rw [phi66]

private theorem phi140 : Nat.totient 140 = 48 := by
  calc
    Nat.totient 140 = 2 * Nat.totient 70 := Nat.totient_mul_of_prime_of_dvd (p := 2) (n := 70) (by decide) (by decide)
    _ = _ := by rw [phi70]

private theorem phi144 : Nat.totient 144 = 48 := by
  calc
    Nat.totient 144 = 2 * Nat.totient 72 := Nat.totient_mul_of_prime_of_dvd (p := 2) (n := 72) (by decide) (by decide)
    _ = _ := by rw [phi72]

private theorem phi150 : Nat.totient 150 = 40 := by
  calc
    Nat.totient 150 = (2 - 1) * Nat.totient 75 := Nat.totient_mul_of_prime_of_not_dvd (p := 2) (n := 75) (by decide) (by decide)
    _ = _ := by rw [phi75]

private theorem phi153 : Nat.totient 153 = 96 := by
  calc
    Nat.totient 153 = 3 * Nat.totient 51 := Nat.totient_mul_of_prime_of_dvd (p := 3) (n := 51) (by decide) (by decide)
    _ = _ := by rw [phi51]

private theorem phi156 : Nat.totient 156 = 48 := by
  calc
    Nat.totient 156 = 2 * Nat.totient 78 := Nat.totient_mul_of_prime_of_dvd (p := 2) (n := 78) (by decide) (by decide)
    _ = _ := by rw [phi78]

private theorem row (n k j t u : ℕ) (hk : 0 < k ∧ k < n) (hj : n-k = j)
    (ht : Nat.totient k = t) (hu : Nat.totient j = u) (hd : 8 ∣ u)
    (hp : (Nat.choose (2*(t+u/8)) (t+u/8) + prime (t+u/8)).Prime) : 0 < a n := by
  classical
  unfold a
  apply Finset.card_pos.mpr
  refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr hk, ?_⟩⟩
  unfold Good
  rw [hj, hu, ht]
  exact ⟨hd, hp⟩

private theorem row20 : 0 < a 20 :=
  row 20 5 15 4 8 (by decide) rfl phi5 phi15 (by decide) sum5

private theorem row21 : 0 < a 21 :=
  row 21 5 16 4 8 (by decide) rfl phi5 phi16 (by decide) sum5

private theorem row22 : 0 < a 22 :=
  row 22 5 17 4 16 (by decide) rfl phi5 phi17 (by decide) sum6

private theorem row23 : 0 < a 23 :=
  row 23 8 15 4 8 (by decide) rfl phi8 phi15 (by decide) sum5

private theorem row24 : 0 < a 24 :=
  row 24 8 16 4 8 (by decide) rfl phi8 phi16 (by decide) sum5

private theorem row25 : 0 < a 25 :=
  row 25 5 20 4 8 (by decide) rfl phi5 phi20 (by decide) sum5

private theorem row26 : 0 < a 26 :=
  row 26 10 16 4 8 (by decide) rfl phi10 phi16 (by decide) sum5

private theorem row27 : 0 < a 27 :=
  row 27 12 15 4 8 (by decide) rfl phi12 phi15 (by decide) sum5

private theorem row28 : 0 < a 28 :=
  row 28 8 20 4 8 (by decide) rfl phi8 phi20 (by decide) sum5

private theorem row29 : 0 < a 29 :=
  row 29 5 24 4 8 (by decide) rfl phi5 phi24 (by decide) sum5

private theorem row30 : 0 < a 30 :=
  row 30 10 20 4 8 (by decide) rfl phi10 phi20 (by decide) sum5

private theorem row31 : 0 < a 31 :=
  row 31 7 24 6 8 (by decide) rfl phi7 phi24 (by decide) sum7

private theorem row32 : 0 < a 32 :=
  row 32 8 24 4 8 (by decide) rfl phi8 phi24 (by decide) sum5

private theorem row33 : 0 < a 33 :=
  row 33 9 24 6 8 (by decide) rfl phi9 phi24 (by decide) sum7

private theorem row34 : 0 < a 34 :=
  row 34 10 24 4 8 (by decide) rfl phi10 phi24 (by decide) sum5

private theorem row35 : 0 < a 35 :=
  row 35 5 30 4 8 (by decide) rfl phi5 phi30 (by decide) sum5

private theorem row36 : 0 < a 36 :=
  row 36 12 24 4 8 (by decide) rfl phi12 phi24 (by decide) sum5

private theorem row37 : 0 < a 37 :=
  row 37 5 32 4 16 (by decide) rfl phi5 phi32 (by decide) sum6

private theorem row38 : 0 < a 38 :=
  row 38 3 35 2 24 (by decide) rfl phi3 phi35 (by decide) sum5

private theorem row39 : 0 < a 39 :=
  row 39 4 35 2 24 (by decide) rfl phi4 phi35 (by decide) sum5

private theorem row40 : 0 < a 40 :=
  row 40 10 30 4 8 (by decide) rfl phi10 phi30 (by decide) sum5

private theorem row41 : 0 < a 41 :=
  row 41 6 35 2 24 (by decide) rfl phi6 phi35 (by decide) sum5

private theorem row42 : 0 < a 42 :=
  row 42 3 39 2 24 (by decide) rfl phi3 phi39 (by decide) sum5

private theorem row43 : 0 < a 43 :=
  row 43 4 39 2 24 (by decide) rfl phi4 phi39 (by decide) sum5

private theorem row44 : 0 < a 44 :=
  row 44 10 34 4 16 (by decide) rfl phi10 phi34 (by decide) sum6

private theorem row45 : 0 < a 45 :=
  row 45 6 39 2 24 (by decide) rfl phi6 phi39 (by decide) sum5

private theorem row46 : 0 < a 46 :=
  row 46 12 34 4 16 (by decide) rfl phi12 phi34 (by decide) sum6

private theorem row47 : 0 < a 47 :=
  row 47 6 41 2 40 (by decide) rfl phi6 phi41 (by decide) sum7

private theorem row48 : 0 < a 48 :=
  row 48 3 45 2 24 (by decide) rfl phi3 phi45 (by decide) sum5

private theorem row49 : 0 < a 49 :=
  row 49 4 45 2 24 (by decide) rfl phi4 phi45 (by decide) sum5

private theorem row50 : 0 < a 50 :=
  row 50 10 40 4 16 (by decide) rfl phi10 phi40 (by decide) sum6

private theorem row51 : 0 < a 51 :=
  row 51 6 45 2 24 (by decide) rfl phi6 phi45 (by decide) sum5

private theorem row52 : 0 < a 52 :=
  row 52 1 51 1 32 (by decide) rfl phi1 phi51 (by decide) sum5

private theorem row53 : 0 < a 53 :=
  row 53 2 51 1 32 (by decide) rfl phi2 phi51 (by decide) sum5

private theorem row54 : 0 < a 54 :=
  row 54 3 51 2 32 (by decide) rfl phi3 phi51 (by decide) sum6

private theorem row55 : 0 < a 55 :=
  row 55 3 52 2 24 (by decide) rfl phi3 phi52 (by decide) sum5

private theorem row56 : 0 < a 56 :=
  row 56 4 52 2 24 (by decide) rfl phi4 phi52 (by decide) sum5

private theorem row57 : 0 < a 57 :=
  row 57 2 55 1 40 (by decide) rfl phi2 phi55 (by decide) sum6

private theorem row58 : 0 < a 58 :=
  row 58 6 52 2 24 (by decide) rfl phi6 phi52 (by decide) sum5

private theorem row59 : 0 < a 59 :=
  row 59 3 56 2 24 (by decide) rfl phi3 phi56 (by decide) sum5

private theorem row60 : 0 < a 60 :=
  row 60 4 56 2 24 (by decide) rfl phi4 phi56 (by decide) sum5

private theorem row61 : 0 < a 61 :=
  row 61 5 56 4 24 (by decide) rfl phi5 phi56 (by decide) sum7

private theorem row62 : 0 < a 62 :=
  row 62 6 56 2 24 (by decide) rfl phi6 phi56 (by decide) sum5

private theorem row63 : 0 < a 63 :=
  row 63 12 51 4 32 (by decide) rfl phi12 phi51 (by decide) sum8

private theorem row64 : 0 < a 64 :=
  row 64 8 56 4 24 (by decide) rfl phi8 phi56 (by decide) sum7

private theorem row65 : 0 < a 65 :=
  row 65 1 64 1 32 (by decide) rfl phi1 phi64 (by decide) sum5

private theorem row66 : 0 < a 66 :=
  row 66 2 64 1 32 (by decide) rfl phi2 phi64 (by decide) sum5

private theorem row67 : 0 < a 67 :=
  row 67 3 64 2 32 (by decide) rfl phi3 phi64 (by decide) sum6

private theorem row68 : 0 < a 68 :=
  row 68 4 64 2 32 (by decide) rfl phi4 phi64 (by decide) sum6

private theorem row69 : 0 < a 69 :=
  row 69 1 68 1 32 (by decide) rfl phi1 phi68 (by decide) sum5

private theorem row70 : 0 < a 70 :=
  row 70 2 68 1 32 (by decide) rfl phi2 phi68 (by decide) sum5

private theorem row71 : 0 < a 71 :=
  row 71 3 68 2 32 (by decide) rfl phi3 phi68 (by decide) sum6

private theorem row72 : 0 < a 72 :=
  row 72 4 68 2 32 (by decide) rfl phi4 phi68 (by decide) sum6

private theorem row73 : 0 < a 73 :=
  row 73 3 70 2 24 (by decide) rfl phi3 phi70 (by decide) sum5

private theorem row74 : 0 < a 74 :=
  row 74 4 70 2 24 (by decide) rfl phi4 phi70 (by decide) sum5

private theorem row75 : 0 < a 75 :=
  row 75 3 72 2 24 (by decide) rfl phi3 phi72 (by decide) sum5

private theorem row76 : 0 < a 76 :=
  row 76 4 72 2 24 (by decide) rfl phi4 phi72 (by decide) sum5

private theorem row77 : 0 < a 77 :=
  row 77 2 75 1 40 (by decide) rfl phi2 phi75 (by decide) sum6

private theorem row78 : 0 < a 78 :=
  row 78 6 72 2 24 (by decide) rfl phi6 phi72 (by decide) sum5

private theorem row79 : 0 < a 79 :=
  row 79 4 75 2 40 (by decide) rfl phi4 phi75 (by decide) sum7

private theorem row80 : 0 < a 80 :=
  row 80 8 72 4 24 (by decide) rfl phi8 phi72 (by decide) sum7

private theorem row81 : 0 < a 81 :=
  row 81 1 80 1 32 (by decide) rfl phi1 phi80 (by decide) sum5

private theorem row82 : 0 < a 82 :=
  row 82 2 80 1 32 (by decide) rfl phi2 phi80 (by decide) sum5

private theorem row83 : 0 < a 83 :=
  row 83 1 82 1 40 (by decide) rfl phi1 phi82 (by decide) sum6

private theorem row84 : 0 < a 84 :=
  row 84 6 78 2 24 (by decide) rfl phi6 phi78 (by decide) sum5

private theorem row85 : 0 < a 85 :=
  row 85 3 82 2 40 (by decide) rfl phi3 phi82 (by decide) sum7

private theorem row86 : 0 < a 86 :=
  row 86 6 80 2 32 (by decide) rfl phi6 phi80 (by decide) sum6

private theorem row87 : 0 < a 87 :=
  row 87 3 84 2 24 (by decide) rfl phi3 phi84 (by decide) sum5

private theorem row88 : 0 < a 88 :=
  row 88 4 84 2 24 (by decide) rfl phi4 phi84 (by decide) sum5

private theorem row89 : 0 < a 89 :=
  row 89 1 88 1 40 (by decide) rfl phi1 phi88 (by decide) sum6

private theorem row90 : 0 < a 90 :=
  row 90 6 84 2 24 (by decide) rfl phi6 phi84 (by decide) sum5

private theorem row91 : 0 < a 91 :=
  row 91 3 88 2 40 (by decide) rfl phi3 phi88 (by decide) sum7

private theorem row92 : 0 < a 92 :=
  row 92 4 88 2 40 (by decide) rfl phi4 phi88 (by decide) sum7

private theorem row93 : 0 < a 93 :=
  row 93 3 90 2 24 (by decide) rfl phi3 phi90 (by decide) sum5

private theorem row94 : 0 < a 94 :=
  row 94 4 90 2 24 (by decide) rfl phi4 phi90 (by decide) sum5

private theorem row95 : 0 < a 95 :=
  row 95 5 90 4 24 (by decide) rfl phi5 phi90 (by decide) sum7

private theorem row96 : 0 < a 96 :=
  row 96 6 90 2 24 (by decide) rfl phi6 phi90 (by decide) sum5

private theorem row97 : 0 < a 97 :=
  row 97 1 96 1 32 (by decide) rfl phi1 phi96 (by decide) sum5

private theorem row98 : 0 < a 98 :=
  row 98 2 96 1 32 (by decide) rfl phi2 phi96 (by decide) sum5

private theorem row99 : 0 < a 99 :=
  row 99 3 96 2 32 (by decide) rfl phi3 phi96 (by decide) sum6

private theorem row100 : 0 < a 100 :=
  row 100 4 96 2 32 (by decide) rfl phi4 phi96 (by decide) sum6

private theorem row101 : 0 < a 101 :=
  row 101 1 100 1 40 (by decide) rfl phi1 phi100 (by decide) sum6

private theorem row102 : 0 < a 102 :=
  row 102 2 100 1 40 (by decide) rfl phi2 phi100 (by decide) sum6

private theorem row103 : 0 < a 103 :=
  row 103 1 102 1 32 (by decide) rfl phi1 phi102 (by decide) sum5

private theorem row104 : 0 < a 104 :=
  row 104 2 102 1 32 (by decide) rfl phi2 phi102 (by decide) sum5

private theorem row105 : 0 < a 105 :=
  row 105 3 102 2 32 (by decide) rfl phi3 phi102 (by decide) sum6

private theorem row106 : 0 < a 106 :=
  row 106 4 102 2 32 (by decide) rfl phi4 phi102 (by decide) sum6

private theorem row107 : 0 < a 107 :=
  row 107 2 105 1 48 (by decide) rfl phi2 phi105 (by decide) sum7

private theorem row108 : 0 < a 108 :=
  row 108 6 102 2 32 (by decide) rfl phi6 phi102 (by decide) sum6

private theorem row109 : 0 < a 109 :=
  row 109 4 105 2 48 (by decide) rfl phi4 phi105 (by decide) sum8

private theorem row110 : 0 < a 110 :=
  row 110 6 104 2 48 (by decide) rfl phi6 phi104 (by decide) sum8

private theorem row111 : 0 < a 111 :=
  row 111 1 110 1 40 (by decide) rfl phi1 phi110 (by decide) sum6

private theorem row112 : 0 < a 112 :=
  row 112 2 110 1 40 (by decide) rfl phi2 phi110 (by decide) sum6

private theorem row113 : 0 < a 113 :=
  row 113 1 112 1 48 (by decide) rfl phi1 phi112 (by decide) sum7

private theorem row114 : 0 < a 114 :=
  row 114 2 112 1 48 (by decide) rfl phi2 phi112 (by decide) sum7

private theorem row115 : 0 < a 115 :=
  row 115 3 112 2 48 (by decide) rfl phi3 phi112 (by decide) sum8

private theorem row116 : 0 < a 116 :=
  row 116 6 110 2 40 (by decide) rfl phi6 phi110 (by decide) sum7

private theorem row117 : 0 < a 117 :=
  row 117 1 116 1 56 (by decide) rfl phi1 phi116 (by decide) sum8

private theorem row118 : 0 < a 118 :=
  row 118 2 116 1 56 (by decide) rfl phi2 phi116 (by decide) sum8

private theorem row119 : 0 < a 119 :=
  row 119 7 112 6 48 (by decide) rfl phi7 phi112 (by decide) sum12

private theorem row120 : 0 < a 120 :=
  row 120 24 96 8 32 (by decide) rfl phi24 phi96 (by decide) sum12

private theorem row121 : 0 < a 121 :=
  row 121 1 120 1 32 (by decide) rfl phi1 phi120 (by decide) sum5

private theorem row122 : 0 < a 122 :=
  row 122 2 120 1 32 (by decide) rfl phi2 phi120 (by decide) sum5

private theorem row123 : 0 < a 123 :=
  row 123 3 120 2 32 (by decide) rfl phi3 phi120 (by decide) sum6

private theorem row124 : 0 < a 124 :=
  row 124 4 120 2 32 (by decide) rfl phi4 phi120 (by decide) sum6

private theorem row125 : 0 < a 125 :=
  row 125 5 120 4 32 (by decide) rfl phi5 phi120 (by decide) sum8

private theorem row126 : 0 < a 126 :=
  row 126 6 120 2 32 (by decide) rfl phi6 phi120 (by decide) sum6

private theorem row127 : 0 < a 127 :=
  row 127 4 123 2 80 (by decide) rfl phi4 phi123 (by decide) sum12

private theorem row128 : 0 < a 128 :=
  row 128 8 120 4 32 (by decide) rfl phi8 phi120 (by decide) sum8

private theorem row129 : 0 < a 129 :=
  row 129 6 123 2 80 (by decide) rfl phi6 phi123 (by decide) sum12

private theorem row130 : 0 < a 130 :=
  row 130 10 120 4 32 (by decide) rfl phi10 phi120 (by decide) sum8

private theorem row131 : 0 < a 131 :=
  row 131 1 130 1 48 (by decide) rfl phi1 phi130 (by decide) sum7

private theorem row132 : 0 < a 132 :=
  row 132 2 130 1 48 (by decide) rfl phi2 phi130 (by decide) sum7

private theorem row133 : 0 < a 133 :=
  row 133 1 132 1 40 (by decide) rfl phi1 phi132 (by decide) sum6

private theorem row134 : 0 < a 134 :=
  row 134 2 132 1 40 (by decide) rfl phi2 phi132 (by decide) sum6

private theorem row135 : 0 < a 135 :=
  row 135 3 132 2 40 (by decide) rfl phi3 phi132 (by decide) sum7

private theorem row136 : 0 < a 136 :=
  row 136 4 132 2 40 (by decide) rfl phi4 phi132 (by decide) sum7

private theorem row137 : 0 < a 137 :=
  row 137 7 130 6 48 (by decide) rfl phi7 phi130 (by decide) sum12

private theorem row138 : 0 < a 138 :=
  row 138 6 132 2 40 (by decide) rfl phi6 phi132 (by decide) sum7

private theorem row139 : 0 < a 139 :=
  row 139 9 130 6 48 (by decide) rfl phi9 phi130 (by decide) sum12

private theorem row140 : 0 < a 140 :=
  row 140 12 128 4 64 (by decide) rfl phi12 phi128 (by decide) sum12

private theorem row141 : 0 < a 141 :=
  row 141 1 140 1 48 (by decide) rfl phi1 phi140 (by decide) sum7

private theorem row142 : 0 < a 142 :=
  row 142 2 140 1 48 (by decide) rfl phi2 phi140 (by decide) sum7

private theorem row143 : 0 < a 143 :=
  row 143 3 140 2 48 (by decide) rfl phi3 phi140 (by decide) sum8

private theorem row144 : 0 < a 144 :=
  row 144 4 140 2 48 (by decide) rfl phi4 phi140 (by decide) sum8

private theorem row145 : 0 < a 145 :=
  row 145 1 144 1 48 (by decide) rfl phi1 phi144 (by decide) sum7

private theorem row146 : 0 < a 146 :=
  row 146 2 144 1 48 (by decide) rfl phi2 phi144 (by decide) sum7

private theorem row147 : 0 < a 147 :=
  row 147 3 144 2 48 (by decide) rfl phi3 phi144 (by decide) sum8

private theorem row148 : 0 < a 148 :=
  row 148 4 144 2 48 (by decide) rfl phi4 phi144 (by decide) sum8

private theorem row149 : 0 < a 149 :=
  row 149 9 140 6 48 (by decide) rfl phi9 phi140 (by decide) sum12

private theorem row150 : 0 < a 150 :=
  row 150 6 144 2 48 (by decide) rfl phi6 phi144 (by decide) sum8

private theorem row151 : 0 < a 151 :=
  row 151 1 150 1 40 (by decide) rfl phi1 phi150 (by decide) sum6

private theorem row152 : 0 < a 152 :=
  row 152 2 150 1 40 (by decide) rfl phi2 phi150 (by decide) sum6

private theorem row153 : 0 < a 153 :=
  row 153 3 150 2 40 (by decide) rfl phi3 phi150 (by decide) sum7

private theorem row154 : 0 < a 154 :=
  row 154 4 150 2 40 (by decide) rfl phi4 phi150 (by decide) sum7

private theorem row155 : 0 < a 155 :=
  row 155 2 153 1 96 (by decide) rfl phi2 phi153 (by decide) sum13

private theorem row156 : 0 < a 156 :=
  row 156 6 150 2 40 (by decide) rfl phi6 phi150 (by decide) sum7

private theorem row157 : 0 < a 157 :=
  row 157 1 156 1 48 (by decide) rfl phi1 phi156 (by decide) sum7

private theorem row158 : 0 < a 158 :=
  row 158 2 156 1 48 (by decide) rfl phi2 phi156 (by decide) sum7

private theorem row159 : 0 < a 159 :=
  row 159 3 156 2 48 (by decide) rfl phi3 phi156 (by decide) sum8

private theorem row160 : 0 < a 160 :=
  row 160 4 156 2 48 (by decide) rfl phi4 phi156 (by decide) sum8

set_option maxHeartbeats 1500000 in
theorem lower : OMA.R_oeis_a236241_R1.H1 := by
  intro n hn hupper
  interval_cases n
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
  · exact row101
  · exact row102
  · exact row103
  · exact row104
  · exact row105
  · exact row106
  · exact row107
  · exact row108
  · exact row109
  · exact row110
  · exact row111
  · exact row112
  · exact row113
  · exact row114
  · exact row115
  · exact row116
  · exact row117
  · exact row118
  · exact row119
  · exact row120
  · exact row121
  · exact row122
  · exact row123
  · exact row124
  · exact row125
  · exact row126
  · exact row127
  · exact row128
  · exact row129
  · exact row130
  · exact row131
  · exact row132
  · exact row133
  · exact row134
  · exact row135
  · exact row136
  · exact row137
  · exact row138
  · exact row139
  · exact row140
  · exact row141
  · exact row142
  · exact row143
  · exact row144
  · exact row145
  · exact row146
  · exact row147
  · exact row148
  · exact row149
  · exact row150
  · exact row151
  · exact row152
  · exact row153
  · exact row154
  · exact row155
  · exact row156
  · exact row157
  · exact row158
  · exact row159
  · exact row160
end TotientBinomial

theorem OMA.solution : OMA.R_oeis_a236241_R1.H1 := TotientBinomial.lower
