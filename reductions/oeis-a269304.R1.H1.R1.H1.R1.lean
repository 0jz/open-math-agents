import OMAReductions.R_oeis_a269304_R1_H1_R1
import Mathlib.Tactic

/-!
For trajectories trapped in residue eleven modulo twelve, the largest
prime factors cannot be nonincreasing throughout the trajectory. A fixed
largest prime would force its unbounded powers to divide a fixed positive
cofactor plus one. It suffices to study upward transitions inside the trap.
-/

namespace OMA.R_oeis_a269304_R1_H1_R1_H1_R1

open OMA.S_oeis_a269304 Function

def gpf (n : ℕ) : ℕ := max 1 (n.primeFactors.sup id)

def escape (n : ℕ) : Prop := ∃ i : ℕ, gpf ((step^[i]) n) % 12 ≠ 1

/-- An upward transition in the trap with a prime cofactor. -/
def H1 : Prop := ∀ n : ℕ, n % 12 = 11 → gpf n % 12 = 1 → gpf (step n) % 12 = 1 →
  gpf n < gpf (step n) → (n / gpf n).Prime → escape n

/-- An upward transition in the trap with a composite cofactor. -/
def H2 : Prop := ∀ n : ℕ, n % 12 = 11 → gpf n % 12 = 1 → gpf (step n) % 12 = 1 →
  gpf n < gpf (step n) → ¬ (n / gpf n).Prime → escape n

private theorem gpf_facts {n : ℕ} (hn : 1 < n) :
    (gpf n).Prime ∧ gpf n ∣ n := by
  obtain ⟨p, hp, he⟩ := Finset.exists_mem_eq_sup n.primeFactors
    (Nat.nonempty_primeFactors.mpr hn) id
  change n.primeFactors.sup id = p at he
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hg : gpf n = p := by simp only [gpf, he, max_eq_right hp'.one_le]
  rw [hg]
  exact ⟨hp', Nat.dvd_of_mem_primeFactors hp⟩

private theorem gpf_mul_div {n : ℕ} (hn : 1 < n) :
    gpf n * (n / gpf n) = n := by
  simpa only [Nat.mul_comm] using Nat.div_mul_cancel (gpf_facts hn).2

private theorem next_eleven {n : ℕ} (hn : n % 12 = 11) (hp : gpf n % 12 = 1) :
    step n % 12 = 11 := by
  let p := gpf n
  let k := n / p
  have hpkn : p * k = n := gpf_mul_div (by omega)
  have hp' : p % 12 = 1 := hp
  have hk : k % 12 = 11 := by
    have hmk : ((p % 12) * (k % 12)) % 12 = 11 := by
      rw [← Nat.mul_mod, hpkn]
      exact hn
    rw [hp', Nat.one_mul, Nat.mod_mod] at hmk
    exact hmk
  change (n + k + 1) % 12 = 11
  omega

private theorem no_constant_primes {x : ℕ → ℕ} {p : ℕ}
    (hx : ∀ i, 1 < x i) (hs : ∀ i, x (i + 1) = step (x i))
    (hconst : ∀ i, gpf (x i) = p) : False := by
  let k := fun i => x i / p
  have hp : p.Prime := by
    rw [← hconst 0]
    exact (gpf_facts (hx 0)).1
  have hm (i : ℕ) : p * k i = x i := by
    have h := gpf_mul_div (hx i)
    rwa [hconst i] at h
  have hs' (i : ℕ) : x (i + 1) = x i + k i + 1 := by
    have h := hs i
    change x (i + 1) = x i + x i / gpf (x i) + 1 at h
    rwa [hconst i] at h
  have hrel (i : ℕ) : p * (k (i + 1) + 1) = (p + 1) * (k i + 1) := by
    calc
      p * (k (i + 1) + 1) = x (i + 1) + p := by
        rw [Nat.mul_add, Nat.mul_one, hm (i + 1)]
      _ = (p + 1) * (k i + 1) := by rw [hs' i, ← hm i]; ring
  have hpow (i : ℕ) : p ^ i * (k i + 1) = (p + 1) ^ i * (k 0 + 1) := by
    induction i with
    | zero => simp
    | succ i ih =>
      calc
        p ^ (i + 1) * (k (i + 1) + 1) =
            p ^ i * (p * (k (i + 1) + 1)) := by rw [pow_succ, Nat.mul_assoc]
        _ = (p + 1) * (p ^ i * (k i + 1)) := by rw [hrel]; ring
        _ = (p + 1) ^ (i + 1) * (k 0 + 1) := by rw [ih, pow_succ]; ring
  let j := k 0 + 1
  have hc : p.Coprime (p + 1) := Nat.coprime_self_add_right.2 (by simp)
  have hc' : (p ^ j).Coprime ((p + 1) ^ j) := (hc.pow_left j).pow_right j
  have hd : p ^ j ∣ k 0 + 1 :=
    hc'.dvd_of_dvd_mul_left ⟨k j + 1, (hpow j).symm⟩
  exact (Nat.lt_irrefl j) (Nat.lt_of_pow_dvd_right (by omega) hp.two_le hd)

private theorem exists_upward {x : ℕ → ℕ} (hx : ∀ i, 1 < x i)
    (hs : ∀ i, x (i + 1) = step (x i)) :
    ∃ i, gpf (x i) < gpf (x (i + 1)) := by
  classical
  by_contra! hn
  have hex : ∃ p : ℕ, ∃ i, gpf (x i) = p := ⟨gpf (x 0), 0, rfl⟩
  let p := Nat.find hex
  obtain ⟨i, hi⟩ : ∃ i, gpf (x i) = p := Nat.find_spec hex
  have hlo (j : ℕ) : p ≤ gpf (x j) := Nat.find_min' hex ⟨j, rfl⟩
  have htail (j : ℕ) : gpf (x (i + j)) = p := by
    induction j with
    | zero => simpa only [Nat.add_zero] using hi
    | succ j ih =>
      apply le_antisymm
      · exact (hn (i + j)).trans_eq ih
      · exact hlo (i + (j + 1))
  exact no_constant_primes (x := fun j => x (i + j)) (p := p)
    (fun j => hx (i + j)) (fun j => by simpa only [Nat.add_assoc] using hs (i + j)) htail

theorem main : H1 → H2 → OMA.R_oeis_a269304_R1_H1_R1.H1 := by
  intro hPrime hComposite n hn
  change escape n
  by_contra hno
  let x := fun i : ℕ => (step^[i]) n
  have hs (i : ℕ) : x (i + 1) = step (x i) := by
    simp only [x, Function.iterate_succ_apply']
  have hg (i : ℕ) : gpf (x i) % 12 = 1 := by
    by_contra h
    exact hno ⟨i, h⟩
  have hres (i : ℕ) : x i % 12 = 11 := by
    induction i with
    | zero => exact hn
    | succ i ih => rw [hs]; exact next_eleven ih (hg i)
  have hx (i : ℕ) : 1 < x i := by
    have hi := hres i
    omega
  obtain ⟨i, hi⟩ := exists_upward hx hs
  have hi' : gpf (x i) < gpf (step (x i)) := by rwa [← hs i]
  have hg' : gpf (step (x i)) % 12 = 1 := by rw [← hs i]; exact hg (i + 1)
  have he : escape (x i) := by
    by_cases hc : (x i / gpf (x i)).Prime
    · exact hPrime (x i) (hres i) (hg i) hg' hi' hc
    · exact hComposite (x i) (hres i) (hg i) hg' hi' hc
  obtain ⟨j, hj⟩ := he
  apply hno
  refine ⟨j + i, ?_⟩
  change gpf ((step^[j + i]) n) % 12 ≠ 1
  rw [Function.iterate_add_apply]
  exact hj

end OMA.R_oeis_a269304_R1_H1_R1_H1_R1
