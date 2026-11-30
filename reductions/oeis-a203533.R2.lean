import OMAStatements.S_oeis_a203533
/-!
# Composite pair sums at large odd moduli (OEIS A203533)

Let c(1),...,c(n) be the first n composite numbers. For every odd q, at least
n-q unordered pairs of distinct terms have sum divisible by q. Call an index
silent if it has no such partner at an earlier index. Once a term exceeds
2q+2, an earlier even composite supplies the opposite residue. In [3,2q+2],
use the residue of the term in the first block of q and its negative in the
second block. Two silent terms cannot have the same key. This bounds their
number by q, independently of the distribution of primes in residue classes.

For 2q ≥ n this pair bound covers the full q-level in Legendre's formula.
Consequently every odd prime p with 2p ≥ n occurs with sufficient multiplicity
in the numerator. The unresolved hypotheses cover the dyadic valuation and
small odd prime-power levels. The valuation decomposition follows the strategy
from @perturbedmuffin's desk note of 29 November 2026.
-/

namespace OMA.R_oeis_a203533_R2
open Finset OMA.S_oeis_a203533

lemma infinite_composites : (Set.ofPred (fun m : ℕ => 1 < m ∧ ¬m.Prime)).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro a
  refine ⟨2*(a+2),⟨by omega,fun h => ?_⟩,by omega⟩
  have e := h.even_iff.mp (even_two_mul _)
  omega

lemma c_ge_four (j : ℕ) : 4 ≤ c j := by
  have h := Nat.nth_mem_of_infinite infinite_composites (j-1)
  change 1 < c j ∧ ¬(c j).Prime at h
  have h2 : c j ≠ 2 := fun e => h.2 (e ▸ Nat.prime_two)
  have h3 : c j ≠ 3 := fun e => h.2 (e ▸ Nat.prime_three)
  omega

lemma c_lt {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) : c i < c j ↔ i < j := by
  unfold c
  rw [Nat.nth_lt_nth infinite_composites]
  omega

lemma earlier_even {j y : ℕ} (hj : 1 ≤ j) (hy : 3 ≤ y) (he : Even y) (lt : y < c j) :
    ∃ i ∈ Ico 1 j, c i = y := by
  let k := Nat.count (fun m : ℕ => 1 < m ∧ ¬m.Prime) y
  have comp : 1 < y ∧ ¬y.Prime := ⟨by omega, fun hp => (by have := hp.even_iff.mp he; omega)⟩
  have eq : c (k+1) = y := by simpa [c,k] using Nat.nth_count comp
  exact ⟨k+1,mem_Ico.mpr ⟨by omega,(c_lt (by omega) hj).mp (eq ▸ lt)⟩,eq⟩

/-- Every residue modulo an odd q has an even composite representative in [3,2q+2]. -/
lemma even_partner {q : ℕ} [NeZero q] (odd : Odd q) (x : ℕ) :
    ∃ y : ℕ, 3 ≤ y ∧ y ≤ 2*q+2 ∧ Even y ∧ q ∣ y+x := by
  let z : ZMod q := -(x : ZMod q)-3
  let u := 3+z.val
  have lt := z.val_lt
  have eq : (u : ZMod q) = -x := by
    dsimp only [u]
    push_cast
    rw [ZMod.natCast_zmod_val]
    dsimp [z]
    ring
  by_cases he : Even u
  · refine ⟨u,by dsimp [u]; omega,by dsimp [u]; omega,he,?_⟩
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simp [eq]
  · refine ⟨u+q,by dsimp [u]; omega,by dsimp [u]; omega,(Nat.not_even_iff_odd.mp he).add_odd odd,?_⟩
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simp [eq]

lemma cast_in_interval {q x y b : ℕ} [NeZero q] (hx : b ≤ x) (hy : b ≤ y)
    (hx' : x < b+q) (hy' : y < b+q) (e : (x : ZMod q) = y) : x=y := by
  have d : ((x-b : ℕ) : ZMod q) = ((y-b : ℕ) : ZMod q) := by
    rw [Nat.cast_sub hx,Nat.cast_sub hy,e]
  have h := congrArg ZMod.val d
  rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)] at h
  omega

/-- At most q composite terms can have no earlier partner whose sum is a multiple of q. -/
lemma silent_bound (n q : ℕ) (hq : 0 < q) (odd : Odd q) :
    ((Icc 1 n).filter (fun j => ((Ico 1 j).filter (fun i => q ∣ c i + c j)).card = 0)).card ≤ q := by
  classical
  let : NeZero q := ⟨hq.ne'⟩
  let silent := (Icc 1 n).filter (fun j => ((Ico 1 j).filter (fun i => q ∣ c i + c j)).card = 0)
  have pos {j : ℕ} (hj : j ∈ silent) := (mem_Icc.mp (mem_filter.mp hj).1).1
  have forb {j i : ℕ} (hj : j ∈ silent) (hi : 1 ≤ i) (lt : i < j) : ¬q ∣ c i + c j := by
    intro h
    have mem : i ∈ (Ico 1 j).filter (fun i => q ∣ c i + c j) := mem_filter.mpr ⟨mem_Ico.mpr ⟨hi,lt⟩,h⟩
    have z := (mem_filter.mp hj).2
    exact (card_pos.mpr ⟨i,mem⟩).ne' z
  have bound {j : ℕ} (hj : j ∈ silent) : c j ≤ 2*q+2 := by
    by_contra! lt
    obtain ⟨y,hy,hq',he,hd⟩ := even_partner odd (c j)
    obtain ⟨i,hi,eq⟩ := earlier_even (pos hj) hy he (hq'.trans_lt lt)
    exact forb hj (mem_Ico.mp hi).1 (mem_Ico.mp hi).2 (eq ▸ hd)
  let key (j : ℕ) : ZMod q := if c j ≤ q+2 then (c j : ZMod q) else -(c j : ZMod q)
  have strict {i j : ℕ} (hi : i ∈ silent) (hj : j ∈ silent) (lt : i < j) : key i ≠ key j := by
    have c_lt' := (c_lt (pos hi) (pos hj)).mpr lt
    have ci := c_ge_four i
    have cj := bound hj
    intro e
    by_cases lo : c i ≤ q+2
    · by_cases lo' : c j ≤ q+2
      · simp only [key,if_pos lo,if_pos lo'] at e
        exact c_lt'.ne (cast_in_interval (b:=3) (by omega) (by omega) (by omega) (by omega) e)
      · simp only [key,if_pos lo,if_neg lo'] at e
        apply forb hj (pos hi) lt
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        simp [e]
    · have hi' : ¬c j ≤ q+2 := by omega
      simp only [key,if_neg lo,if_neg hi',neg_inj] at e
      exact c_lt'.ne (cast_in_interval (b:=q+3) (by omega) (by omega) (by omega) (by omega) e)
  have h := card_le_card_of_injOn (s:=silent) (t:=(univ : Finset (ZMod q))) key
    (fun _ _ => mem_univ _) (by
      intro i hi j hj eq
      rcases lt_trichotomy i j with lt|e|lt
      · exact (strict hi hj lt eq).elim
      · exact e
      · exact (strict hj hi lt eq.symm).elim)
  simpa [ZMod.card,silent] using h

lemma pair_lower (n q : ℕ) (hq : 0 < q) (odd : Odd q) :
    n-q ≤ ∑ j ∈ Icc 1 n, ((Ico 1 j).filter (fun i => q ∣ c i + c j)).card := by
  let f (j : ℕ) := ((Ico 1 j).filter (fun i => q ∣ c i + c j)).card
  have b := silent_bound n q hq odd
  change ((Icc 1 n).filter (fun j => f j = 0)).card ≤ q at b
  have partition := card_filter_add_card_filter_not (s:=Icc 1 n) (fun j => f j = 0)
  have card : (Icc 1 n).card = n := by simp
  have le : ((Icc 1 n).filter (fun j => ¬f j = 0)).card ≤ ∑ j ∈ Icc 1 n, f j := by
    rw [card_filter]
    apply sum_le_sum
    intro j _
    split_ifs <;> omega
  change n-q ≤ ∑ j ∈ Icc 1 n, f j
  omega

/-- Legendre's contribution at a modulus at least half the prefix length. -/
lemma wide_floor (n q : ℕ) (h : n ≤ 2*q) : (∑ j ∈ range n, j/q) = n-q := by
  calc
    _ = ∑ j ∈ range n, if q ≤ j then 1 else 0 := by
      apply sum_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      split_ifs with le
      · apply Nat.div_eq_of_lt_le <;> omega
      · exact Nat.div_eq_of_lt (by omega)
    _ = ((range n).filter (fun j => q ≤ j)).card := sum_boole _ _
    _ = (Ico q n).card := by congr 1; ext j; simp [and_comm]
    _ = _ := Nat.card_Ico _ _

/-- The total dyadic multiplicity comparison. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → (sf (n-1)).factorization 2 ≤ (v n).factorization 2

/-- At odd prime powers strictly below half the prefix length, compare opposite
residues among composite values with equal residues among their indices. -/
def H2 : Prop := ∀ n p k : ℕ, p.Prime → p ≠ 2 → 1 ≤ k → 2*p^k < n →
    (∑ j ∈ range n, j/p^k) ≤ ∑ j ∈ Icc 1 n, ((Ico 1 j).filter
      (fun i => p^k ∣ c i+c j)).card

lemma all_levels (small : H2) {n p k : ℕ} (hp : p.Prime) (ho : p ≠ 2) (hk : 1 ≤ k) :
    (∑ j ∈ range n, j/p^k) ≤ ∑ j ∈ Icc 1 n, ((Ico 1 j).filter
      (fun i => p^k ∣ c i+c j)).card := by
  by_cases h : 2*p^k < n
  · exact small n p k hp ho hk h
  rw [wide_floor n _ (by omega)]
  exact pair_lower n _ (pow_pos hp.pos _) (hp.odd_of_ne_two ho).pow

lemma denominator_levels {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime) :
    (sf (n-1)).factorization p = ∑ k ∈ Ico 1 (n+1), ∑ j ∈ range n, j/p^k := by
  unfold sf
  rw [Nat.sub_add_cancel hn,Nat.factorization_prod_apply (fun j _ => Nat.factorial_ne_zero j),sum_comm]
  apply sum_congr rfl
  intro j hj
  exact Nat.factorization_factorial hp ((Nat.log_le_self p j).trans_lt (by have := mem_range.mp hj; omega))

lemma numerator_levels {n p : ℕ} (hp : p.Prime) :
    (∑ k ∈ Ico 1 (n+1), ∑ j ∈ Icc 1 n, ((Ico 1 j).filter (fun i => p^k ∣ c i+c j)).card)
      ≤ (v n).factorization p := by
  have nz (i j : ℕ) : c i+c j ≠ 0 := by have := c_ge_four i; omega
  unfold v
  rw [Nat.factorization_prod_apply (fun j _ => prod_ne_zero_iff.mpr fun i _ => nz i j),sum_comm]
  apply sum_le_sum
  intro j _
  rw [Nat.factorization_prod_apply (fun i _ => nz i j)]
  simp_rw [card_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [←card_filter,Nat.factorization_eq_card_pow_dvd _ hp]
  apply card_le_card
  intro k hk
  obtain ⟨hm,hd⟩ := mem_filter.mp hk
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨(mem_Ico.mp hm).1,Nat.lt_of_pow_dvd_right (nz i j) hp.two_le hd⟩,hd⟩

/-- Unconditional part of the original divisibility, including all powers of p. -/
lemma large_prime_valuation {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime) (ho : p ≠ 2)
    (large : n ≤ 2*p) : (sf (n-1)).factorization p ≤ (v n).factorization p := by
  rw [denominator_levels hn hp]
  apply le_trans _ (numerator_levels hp)
  apply sum_le_sum
  intro k hk
  have hk' := (mem_Ico.mp hk).1
  have grow := Nat.le_self_pow (n:=k) (by omega) p
  rw [wide_floor n (p^k) (by omega)]
  exact pair_lower n _ (pow_pos hp.pos _) (hp.odd_of_ne_two ho).pow

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a203533.main := by
  intro two small n hn
  have hs : sf (n-1) ≠ 0 := prod_ne_zero_iff.mpr (fun j _ => Nat.factorial_ne_zero j)
  have hv : v n ≠ 0 := prod_ne_zero_iff.mpr (fun j _ => prod_ne_zero_iff.mpr
    (fun i _ => by have := c_ge_four i; omega))
  apply (Nat.factorization_le_iff_dvd hs hv).mp
  intro p
  by_cases prime : p.Prime
  · by_cases even : p=2
    · subst p; exact two n hn
    by_cases large : n ≤ 2*p
    · exact large_prime_valuation hn prime even large
    rw [denominator_levels hn prime]
    exact (sum_le_sum (fun k hk => all_levels small prime even (mem_Ico.mp hk).1)).trans
      (numerator_levels prime)
  · simp [Nat.factorization_eq_zero_of_not_prime _ prime]

end OMA.R_oeis_a203533_R2
