import OMAReductions.R_oeis_a397501_R1_H2_R1
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
The parent reduction is by NicholasWierenga (PR #159238). A third
quarter block forces a partition into four quarters. The prime
predecessor case is proved here. To construct a third block in other
cases, it suffices to bisect the unmatched mirror coefficients.
-/

open Finset Nat

namespace OMA.R_oeis_a397501_R1_H2_R1_H2_R1

private theorem prime_predecessor {k : ℕ} (hp : (2*k+1).Prime) :
    ∀ A B C : Finset ℕ,
      A ⊆ range (4*k+2) → B ⊆ range (4*k+2) → C ⊆ range (4*k+2) →
      Disjoint A B → Disjoint A C → Disjoint B C →
      (∑ j ∈ A, (4*k+1).choose j) = 2^(4*k-1) →
      (∑ j ∈ B, (4*k+1).choose j) = 2^(4*k-1) →
      (∑ j ∈ C, (4*k+1).choose j) = 2^(4*k-1) → False := by
  let weight (n : ℕ) (S : Finset ℕ) : ℕ := ∑ j ∈ S, n.choose j

  let foldedCount (n : ℕ) (S : Finset ℕ) (i : ℕ) : ℕ :=
    (if i ∈ S then 1 else 0) + (if n-i ∈ S then 1 else 0)

  have folded_count_add_le_two {n : ℕ} {A B : Finset ℕ} (hd : Disjoint A B) (i : ℕ) :
      foldedCount n A i + foldedCount n B i ≤ 2 := by
    have at_most_one (j : ℕ) : (if j ∈ A then 1 else 0) + (if j ∈ B then 1 else 0) ≤ 1 := by
      by_cases hA : j ∈ A
      · simp [hA, fun hB => disjoint_left.mp hd hA hB]
      · by_cases hB : j ∈ B <;> simp [hA, hB]
    have h := Nat.add_le_add (at_most_one i) (at_most_one (n-i))
    simpa only [foldedCount, add_add_add_comm] using h

  have weight_eq_folded {m : ℕ} {S : Finset ℕ} (hS : S ⊆ range (2*m+2)) :
      weight (2*m+1) S =
        ∑ i ∈ range (m+1), foldedCount (2*m+1) S i * (2*m+1).choose i := by
    let n := 2*m+1
    have hlo : S.filter (fun i => i ≤ m) = (range (m+1)).filter (fun i => i ∈ S) := by
      ext i
      simp only [mem_filter, mem_range]
      exact ⟨fun ⟨h, hm⟩ => ⟨Nat.lt_succ_of_le hm, h⟩,
        fun ⟨hm, h⟩ => ⟨h, Nat.le_of_lt_succ hm⟩⟩
    have hhi : S.filter (fun i => ¬i ≤ m) =
        ((range (m+1)).filter (fun i => n-i ∈ S)).image (fun i => n-i) := by
      ext i
      simp only [mem_filter, mem_image, mem_range]
      constructor
      · rintro ⟨hi, him⟩
        have hn : i ≤ n := by have := mem_range.mp (hS hi); dsimp [n]; omega
        have hrefl : n - (n-i) = i := by omega
        exact ⟨n-i, ⟨by dsimp [n] at *; omega, by rwa [hrefl]⟩, hrefl⟩
      · rintro ⟨j, ⟨hj, hmem⟩, rfl⟩
        exact ⟨hmem, by dsimp [n]; omega⟩
    have hfold : ∑ i ∈ (range (m+1)).filter (fun i => n-i ∈ S), n.choose (n-i) =
        ∑ i ∈ (range (m+1)).filter (fun i => n-i ∈ S), n.choose i := by
      exact sum_congr rfl (fun i hi => Nat.choose_symm (by
        have := mem_range.mp (mem_filter.mp hi).1
        dsimp [n]
        omega))
    have hinj : Set.InjOn (fun i => n-i) ((range (m+1)).filter (fun i => n-i ∈ S)) := by
      intro i hi j hj h
      have hi' := mem_range.mp (mem_filter.mp hi).1
      have hj' := mem_range.mp (mem_filter.mp hj).1
      change n-i = n-j at h
      dsimp [n] at *
      omega
    change (∑ j ∈ S, n.choose j) = _
    rw [← sum_filter_add_sum_filter_not S (fun i => i ≤ m), hlo, hhi,
      sum_image hinj, hfold, sum_filter, sum_filter, ← sum_add_distrib]
    exact sum_congr rfl (fun i _ => by simp [n, foldedCount, add_mul, ite_mul])

  have sum_range_odd_even {M : Type} [AddCommMonoid M] (f : ℕ → M) (k : ℕ) :
      ∑ i ∈ range (2*k+1), f i = f 0 + ∑ j ∈ range k, (f (2*j+1) + f (2*j+2)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2*(k+1)+1 = (2*k+1)+1+1 by omega, sum_range_succ, sum_range_succ, ih,
        sum_range_succ]
      simp only [add_assoc]

  have sign_odd {R : Type} [Ring R] (j : ℕ) : (-1 : R)^(2*j+1) = -1 := by
    rw [pow_succ, pow_mul]
    simp

  have sign_even {R : Type} [Ring R] (j : ℕ) : (-1 : R)^(2*j+2) = 1 := by
    rw [show 2*j+2=2*(j+1) by omega, pow_mul]
    simp

  have choose_sub_one_cast {p : ℕ} (hp : p.Prime) {i : ℕ} (hi : i < p) :
      ((p-1).choose i : ZMod p) = (-1)^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hpos : 1 ≤ p := hp.one_lt.le
      have hsum : p.choose (i+1) = (p-1).choose i + (p-1).choose (i+1) := by
        nth_rw 1 [← Nat.sub_add_cancel hpos]
        rw [Nat.choose_succ_succ]
      have hdvd : p ∣ p.choose (i+1) := by
        simpa only [pow_one] using hp.dvd_choose_pow (n := 1) (k := i+1)
          (by omega) (by simpa only [pow_one] using (show i+1 ≠ p by omega))
      have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
      rw [hsum, Nat.cast_add, ih (by omega)] at hz
      rw [pow_succ, mul_neg_one, eq_neg_iff_add_eq_zero]
      simpa only [add_comm] using hz

  have choose_twice_sub_one_cast {p : ℕ} (hp : p.Prime) {i : ℕ} (hi : i < p) :
      ((2*p-1).choose i : ZMod p) = (-1)^i := by
    let _ : Fact p.Prime := ⟨hp⟩
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := 2*p-1) (k := i)
    have he : 2*p-1 = p*1+(p-1) := by omega
    have hr : p-1 < p := by have := hp.pos; omega
    rw [he, Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.mul_add_div hp.pos,
      Nat.div_eq_of_lt hr, add_zero, Nat.mod_eq_of_lt hi, Nat.div_eq_of_lt hi,
      Nat.choose_zero_right, mul_one] at h
    simp only [mul_one] at he h
    rw [← he] at h
    exact ((ZMod.natCast_eq_natCast_iff _ _ p).mpr h).trans (choose_sub_one_cast hp hi)

  let evenOccupancy (k : ℕ) (S : Finset ℕ) : ℕ :=
    foldedCount (4*k+1) S 0 + ∑ j ∈ range k, foldedCount (4*k+1) S (2*j+2)

  let oddOccupancy (k : ℕ) (S : Finset ℕ) : ℕ :=
    ∑ j ∈ range k, foldedCount (4*k+1) S (2*j+1)

  let parityImbalance (k : ℕ) (S : Finset ℕ) : ℤ :=
    (evenOccupancy k S : ℤ) - (oddOccupancy k S : ℤ)

  have quarter_cast {k : ℕ} (hp : (2*k+1).Prime) :
      (2 : ZMod (2*k+1))^(4*k-1) = ((k : ℕ) : ZMod (2*k+1))+1 := by
    let p := 2*k+1
    let _ : Fact p.Prime := ⟨hp⟩
    have hk : 0 < k := by have := hp.two_le; omega
    have hp2 : 2 < p := by dsimp [p]; omega
    have h2 : (2 : ZMod p) ≠ 0 := fun h =>
      (not_le_of_gt hp2) (Nat.le_of_dvd (by decide)
        ((ZMod.natCast_eq_zero_iff 2 p).mp h))
    change (2 : ZMod p)^(4*k-1) = (k : ZMod p)+1
    apply mul_right_cancel₀ h2
    have hpow : (2 : ZMod p)^(p-1) = 1 := ZMod.pow_card_sub_one_eq_one h2
    have hz : (2 : ZMod p)*(k : ZMod p)+1 = 0 := by
      simpa only [p, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using ZMod.natCast_self p
    rw [← pow_succ, show 4*k-1+1 = (p-1)*2 by dsimp [p]; omega,
      pow_mul, hpow, one_pow]
    linear_combination -hz

  have imbalance_mod {k : ℕ} (hp : (2*k+1).Prime) {S : Finset ℕ}
      (hS : S ⊆ range (4*k+2)) (hw : weight (4*k+1) S = 2^(4*k-1)) :
      parityImbalance k S ≡ (k:ℤ)+1 [ZMOD ((2*k+1:ℕ):ℤ)] := by
    let p := 2*k+1
    have he : 2*p-1=4*k+1 := by dsimp [p]; omega
    have hf := weight_eq_folded (m := 2*k) (S := S) (by simpa only [show 2*(2*k)+2=4*k+2 by omega] using hS)
    have hg := congrArg (fun a : ℕ => (a : ZMod p)) hf
    push_cast at hg
    have hterm : ∀ i ∈ range (2*k+1), ((4*k+1).choose i : ZMod p) = (-1)^i := by
      intro i hi
      rw [← he]
      exact choose_twice_sub_one_cast hp (mem_range.mp hi)
    have hm : ((weight (4*k+1) S : ℕ) : ZMod p) = (parityImbalance k S : ZMod p) := by
      calc
        _ = ∑ i ∈ range (2*k+1), (foldedCount (4*k+1) S i : ZMod p)*((4*k+1).choose i : ZMod p) := by
          simpa only [show 2*(2*k)+1=4*k+1 by omega] using hg
        _ = ∑ i ∈ range (2*k+1), (foldedCount (4*k+1) S i : ZMod p)*(-1)^i :=
          sum_congr rfl (fun i hi => by rw [hterm i hi])
        _ = _ := by
          rw [sum_range_odd_even]
          unfold parityImbalance evenOccupancy oddOccupancy
          push_cast
          simp only [pow_zero, sign_odd, sign_even, mul_neg_one, mul_one, sum_add_distrib,
            sum_neg_distrib]
          ring
    rw [hw, Nat.cast_pow, Nat.cast_ofNat, quarter_cast hp] at hm
    apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
    simpa only [Int.cast_add, Int.cast_natCast, Int.cast_one] using hm.symm

  have occupancy_caps {k : ℕ} {A B : Finset ℕ} (hAB : Disjoint A B) :
      evenOccupancy k A + evenOccupancy k B ≤ 2*k+2 ∧
        oddOccupancy k A + oddOccupancy k B ≤ 2*k := by
    constructor
    · unfold evenOccupancy
      rw [add_add_add_comm, ← sum_add_distrib]
      have hends := folded_count_add_le_two (n := 4*k+1) hAB 0
      have hrest : (∑ j ∈ range k, (foldedCount (4*k+1) A (2*j+2) +
          foldedCount (4*k+1) B (2*j+2))) ≤ 2*k :=
        (sum_le_sum fun j _ => folded_count_add_le_two hAB (2*j+2)).trans (by simp [mul_comm])
      omega
    · unfold oddOccupancy
      rw [← sum_add_distrib]
      exact (sum_le_sum fun j _ => folded_count_add_le_two hAB (2*j+1)).trans
        (by simp [mul_comm])

  have two_imbalances {k : ℕ} {s : ℤ} (hk : 0 < k) (hlo : -(2*k:ℤ) ≤ s)
      (hhi : s ≤ 2*k+2) (h : s ≡ (k:ℤ)+1 [ZMOD ((2*k+1:ℕ):ℤ)]) :
      s = (k:ℤ)+1 ∨ s = -(k:ℤ) := by
    obtain ⟨z,hz⟩ := Int.modEq_iff_add_fac.mp h
    push_cast at hz
    have hp : 0 < 2*(k:ℤ)+1 := by positivity
    have hz0 : 0 ≤ z := by
      by_contra! hn
      have hmul := mul_le_mul_of_nonneg_left (show z ≤ (-1:ℤ) by omega) hp.le
      simp only [mul_neg, mul_one] at hmul
      omega
    have hz1 : z ≤ 1 := by
      by_contra! hn
      have hmul := mul_le_mul_of_nonneg_left (show (2:ℤ) ≤ z by omega) hp.le
      rw [mul_two] at hmul
      omega
    have hz' : z=0 ∨ z=1 := by omega
    rcases hz' with rfl | rfl <;> simp at hz <;> omega

  have odd_weight_lt (k : ℕ) :
      ∑ j ∈ range k, (4*k+1).choose (2*j+1) < 2^(4*k-1) := by
    let n := 4*k+1
    have hc : 0 < (4*k).choose (2*k) := Nat.choose_pos (by omega)
    have htotal := Nat.sum_range_choose_halfway (2*k)
    have hAlt :
        (∑ i ∈ range (2*k+1), (-1:ℤ)^i*(n.choose i : ℤ)) = ((4*k).choose (2*k) : ℤ) := by
      simpa only [n, pow_mul, neg_one_sq, one_pow, one_mul] using
        (Int.alternating_sum_range_choose_eq_choose (n := 4*k) (m := 2*k))
    rw [sum_range_odd_even] at hAlt htotal
    simp only [n, pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, sign_odd, sign_even,
      neg_one_mul, sum_add_distrib, sum_neg_distrib] at hAlt
    simp only [show 2*(2*k)+1=n by dsimp [n]; omega, choose_zero_right, sum_add_distrib] at htotal
    have htotalz := congrArg (fun a : ℕ => (a:ℤ)) htotal
    simp only [n, Nat.cast_add, Nat.cast_one, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat] at htotalz
    by_cases hk : k=0
    · subst k
      decide
    have hpow : (4:ℤ)^(2*k) = 2*2^(4*k-1) := by
      rw [show (4:ℤ)=2^2 by norm_num, ← pow_mul, show 2*(2*k)=4*k-1+1 by omega,
        pow_add, pow_one, mul_comm]
    rw [hpow] at htotalz
    have hodd : (∑ j ∈ range k, (n.choose (2*j+1) : ℤ)) < (2:ℤ)^(4*k-1) := by
      dsimp only [n]
      omega
    exact_mod_cast hodd

  have weight_split {k : ℕ} {S : Finset ℕ} (hS : S ⊆ range (4*k+2)) :
      weight (4*k+1) S =
        foldedCount (4*k+1) S 0 +
          ((∑ j ∈ range k, foldedCount (4*k+1) S (2*j+1) * (4*k+1).choose (2*j+1)) +
            ∑ j ∈ range k, foldedCount (4*k+1) S (2*j+2) * (4*k+1).choose (2*j+2)) := by
    have hf := weight_eq_folded (m := 2*k) (S := S)
      (by simpa only [show 2*(2*k)+2=4*k+2 by omega] using hS)
    rw [show 2*(2*k)+1=4*k+1 by omega, sum_range_odd_even] at hf
    simpa only [Nat.choose_zero_right, mul_one, sum_add_distrib] using hf

  have even_zero_pointwise {k : ℕ} {S : Finset ℕ} (h : evenOccupancy k S = 0)
      {j : ℕ} (hj : j ∈ range k) : foldedCount (4*k+1) S (2*j+2) = 0 := by
    have ht := single_le_sum (f := fun i => foldedCount (4*k+1) S (2*i+2)) (fun _ _ => Nat.zero_le _) hj
    unfold evenOccupancy at h
    omega

  have cannot_both_be_negative {k : ℕ} {A B : Finset ℕ}
      (hA : A ⊆ range (4*k+2)) (hB : B ⊆ range (4*k+2)) (hd : Disjoint A B)
      (hwA : weight (4*k+1) A = 2^(4*k-1)) (hwB : weight (4*k+1) B = 2^(4*k-1))
      (hnegA : parityImbalance k A = -(k:ℤ)) (hnegB : parityImbalance k B = -(k:ℤ)) : False := by
    have hcap := (occupancy_caps (k := k) hd).2
    unfold parityImbalance at hnegA hnegB
    have hE₁ : evenOccupancy k A = 0 := by omega
    have hE₂ : evenOccupancy k B = 0 := by omega
    have hover := sum_le_sum (s := range k) (fun j _ =>
      Nat.mul_le_mul_right ((4*k+1).choose (2*j+1))
        (folded_count_add_le_two (n := 4*k+1) hd (2*j+1)))
    simp only [add_mul, sum_add_distrib, ← mul_sum] at hover
    have heven {S : Finset ℕ} (h : evenOccupancy k S = 0) :
        (∑ j ∈ range k, foldedCount (4*k+1) S (2*j+2) * (4*k+1).choose (2*j+2)) = 0 :=
      sum_eq_zero (fun j hj => by rw [even_zero_pointwise h hj, zero_mul])
    have hA0 : foldedCount (4*k+1) A 0 = 0 := by unfold evenOccupancy at hE₁; omega
    have hB0 : foldedCount (4*k+1) B 0 = 0 := by unfold evenOccupancy at hE₂; omega
    rw [weight_split hA, heven hE₁, add_zero, hA0, zero_add] at hwA
    rw [weight_split hB, heven hE₂, add_zero, hB0, zero_add] at hwB
    have hlt := odd_weight_lt k
    omega

  have cannot_both_be_positive {k : ℕ} (hk : 0 < k) {A B : Finset ℕ}
      (hA : A ⊆ range (4*k+2)) (hB : B ⊆ range (4*k+2)) (hd : Disjoint A B)
      (hwA : weight (4*k+1) A = 2^(4*k-1)) (hwB : weight (4*k+1) B = 2^(4*k-1))
      (hposA : parityImbalance k A = (k:ℤ)+1) (hposB : parityImbalance k B = (k:ℤ)+1) : False := by
    have hcap := (occupancy_caps (k := k) hd).1
    unfold parityImbalance at hposA hposB
    have hO₁ : oddOccupancy k A = 0 := by omega
    have hO₂ : oddOccupancy k B = 0 := by omega
    have hE : evenOccupancy k A + evenOccupancy k B = 2*k+2 := by omega
    let f := fun j => foldedCount (4*k+1) A (2*j+2) + foldedCount (4*k+1) B (2*j+2)
    have hf (j : ℕ) : f j ≤ 2 := folded_count_add_le_two hd (2*j+2)
    have hrest : (∑ j ∈ range k, f j) ≤ 2*k :=
      (sum_le_sum fun j _ => hf j).trans (by simp [mul_comm])
    have h0cap := folded_count_add_le_two (n := 4*k+1) hd 0
    unfold evenOccupancy at hE
    rw [add_add_add_comm, ← sum_add_distrib] at hE
    change foldedCount (4*k+1) A 0 + foldedCount (4*k+1) B 0 + (∑ j ∈ range k, f j) = 2*k+2 at hE
    have h0 : foldedCount (4*k+1) A 0 + foldedCount (4*k+1) B 0 = 2 := by omega
    have hsat : ∀ j ∈ range k, f j = 2 := by
      apply (sum_eq_sum_iff_of_le (fun j _ => hf j)).mp
      rw [show (∑ j ∈ range k, f j) = 2*k by omega]
      simp [mul_comm]
    have hodd {S : Finset ℕ} (h : oddOccupancy k S = 0) :
        (∑ j ∈ range k, foldedCount (4*k+1) S (2*j+1) * (4*k+1).choose (2*j+1)) = 0 := by
      apply sum_eq_zero
      intro j hj
      have hle := single_le_sum (f := fun i => foldedCount (4*k+1) S (2*i+1)) (fun _ _ => Nat.zero_le _) hj
      unfold oddOccupancy at h
      rw [show foldedCount (4*k+1) S (2*j+1) = 0 by omega, zero_mul]
    rw [weight_split hA, hodd hO₁, zero_add] at hwA
    rw [weight_split hB, hodd hO₂, zero_add] at hwB
    have hw := congrArg₂ (· + ·) hwA hwB
    rw [add_add_add_comm, h0, ← sum_add_distrib] at hw
    have hsum :
        (∑ j ∈ range k, (f j)*((4*k+1).choose (2*j+2))) =
          2*(∑ j ∈ range k, (4*k+1).choose (2*j+2)) := by
      rw [mul_sum]
      exact sum_congr rfl (fun j hj => by rw [hsat j hj])
    simp only [f, add_mul, sum_add_distrib] at hsum
    rw [sum_add_distrib, hsum] at hw
    have htotal := Nat.sum_range_choose_halfway (2*k)
    rw [show 2*(2*k)+1=4*k+1 by omega, sum_range_odd_even, sum_add_distrib, Nat.choose_zero_right] at htotal
    have hpow : (4:ℕ)^(2*k) = 2*2^(4*k-1) := calc
      _ = (2^2)^(2*k) := by norm_num only [Nat.reducePow]
      _ = _ := by rw [← pow_mul, show 2*(2*k)=4*k-1+1 by omega, pow_add, pow_one, mul_comm]
    rw [hpow] at htotal
    have hlt := odd_weight_lt k
    omega

  /- The two blocks in row 2p-1 have opposite parity imbalances. -/
  have opposite_parity_imbalances {k : ℕ} (hp : (2*k+1).Prime) {A B : Finset ℕ}
      (hA : A ⊆ range (4*k+2)) (hB : B ⊆ range (4*k+2)) (hd : Disjoint A B)
      (hwA : weight (4*k+1) A = 2^(4*k-1)) (hwB : weight (4*k+1) B = 2^(4*k-1)) :
      (parityImbalance k A = (k:ℤ)+1 ∧ parityImbalance k B = -(k:ℤ)) ∨
      (parityImbalance k A = -(k:ℤ) ∧ parityImbalance k B = (k:ℤ)+1) := by
    obtain ⟨he,ho⟩ := occupancy_caps (k := k) hd
    have hk : 0 < k := by have := hp.two_le; omega
    have hbound {S : Finset ℕ} (heS : evenOccupancy k S ≤ 2*k+2)
        (hoS : oddOccupancy k S ≤ 2*k) :
        -(2*k:ℤ) ≤ parityImbalance k S ∧ parityImbalance k S ≤ 2*k+2 := by
      unfold parityImbalance
      omega
    have ha := hbound (S := A) (by omega) (by omega)
    have hb := hbound (S := B) (by omega) (by omega)
    rcases two_imbalances hk ha.1 ha.2 (imbalance_mod hp hA hwA) with hap | han <;>
      rcases two_imbalances hk hb.1 hb.2 (imbalance_mod hp hB hwB) with hbp | hbn
    · exact False.elim (cannot_both_be_positive hk hA hB hd hwA hwB hap hbp)
    · exact Or.inl ⟨hap,hbn⟩
    · exact Or.inr ⟨han,hbp⟩
    · exact False.elim (cannot_both_be_negative hA hB hd hwA hwB han hbn)

  /- A row of index 2p-1, for odd prime p, cannot contain three disjoint
  quarter-weight blocks. In particular it cannot be partitioned into four quarters. -/
  have no_three_disjoint_quarters {k : ℕ} (hp : (2*k+1).Prime) {A B C : Finset ℕ}
      (hA : A ⊆ range (4*k+2)) (hB : B ⊆ range (4*k+2)) (hC : C ⊆ range (4*k+2))
      (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
      (hwA : weight (4*k+1) A = 2^(4*k-1)) (hwB : weight (4*k+1) B = 2^(4*k-1))
      (hwC : weight (4*k+1) C = 2^(4*k-1)) : False := by
    have h₁ := opposite_parity_imbalances hp hA hB hAB hwA hwB
    have h₂ := opposite_parity_imbalances hp hA hC hAC hwA hwC
    have h₃ := opposite_parity_imbalances hp hB hC hBC hwB hwC
    omega

  exact fun A B C => no_three_disjoint_quarters (A := A) (B := B) (C := C) hp

private theorem refine_unmatched {m : ℕ} (hm : 0 < m) {A B D : Finset ℕ}
    (hA : A ⊆ range (2*m+2)) (hB : B ⊆ range (2*m+2)) (hd : Disjoint A B)
    (hwA : (∑ i ∈ A, (2*m+1).choose i) = 2^(2*m-1))
    (hwB : (∑ i ∈ B, (2*m+1).choose i) = 2^(2*m-1))
    (hD : D ⊆ (range (m+1)).filter (fun i =>
      (i ∈ A∪B ∧ 2*m+1-i ∉ A∪B) ∨ (i ∉ A∪B ∧ 2*m+1-i ∈ A∪B)))
    (hhalf : 2*(∑ i ∈ D, (2*m+1).choose i) =
      ∑ i ∈ (range (m+1)).filter (fun i =>
        (i ∈ A∪B ∧ 2*m+1-i ∉ A∪B) ∨ (i ∉ A∪B ∧ 2*m+1-i ∈ A∪B)), (2*m+1).choose i) :
    ∃ C : Finset ℕ, C ⊆ range (2*m+2) ∧ Disjoint A C ∧ Disjoint B C ∧
      (∑ i ∈ C, (2*m+1).choose i) = 2^(2*m-1) := by
  let weight (n : ℕ) (S : Finset ℕ) : ℕ := ∑ j ∈ S, n.choose j

  let foldedCount (n : ℕ) (S : Finset ℕ) (i : ℕ) : ℕ :=
    (if i ∈ S then 1 else 0) + (if n-i ∈ S then 1 else 0)

  have weight_eq_folded {m : ℕ} {S : Finset ℕ} (hS : S ⊆ range (2*m+2)) :
      weight (2*m+1) S =
        ∑ i ∈ range (m+1), foldedCount (2*m+1) S i * (2*m+1).choose i := by
    let n := 2*m+1
    have hlo : S.filter (fun i => i ≤ m) = (range (m+1)).filter (fun i => i ∈ S) := by
      ext i
      simp only [mem_filter, mem_range]
      exact ⟨fun ⟨h, hm⟩ => ⟨Nat.lt_succ_of_le hm, h⟩,
        fun ⟨hm, h⟩ => ⟨h, Nat.le_of_lt_succ hm⟩⟩
    have hhi : S.filter (fun i => ¬i ≤ m) =
        ((range (m+1)).filter (fun i => n-i ∈ S)).image (fun i => n-i) := by
      ext i
      simp only [mem_filter, mem_image, mem_range]
      constructor
      · rintro ⟨hi, him⟩
        have hn : i ≤ n := by have := mem_range.mp (hS hi); dsimp [n]; omega
        have hrefl : n - (n-i) = i := by omega
        exact ⟨n-i, ⟨by dsimp [n] at *; omega, by rwa [hrefl]⟩, hrefl⟩
      · rintro ⟨j, ⟨hj, hmem⟩, rfl⟩
        exact ⟨hmem, by dsimp [n]; omega⟩
    have hfold : ∑ i ∈ (range (m+1)).filter (fun i => n-i ∈ S), n.choose (n-i) =
        ∑ i ∈ (range (m+1)).filter (fun i => n-i ∈ S), n.choose i := by
      exact sum_congr rfl (fun i hi => Nat.choose_symm (by
        have := mem_range.mp (mem_filter.mp hi).1
        dsimp [n]
        omega))
    have hinj : Set.InjOn (fun i => n-i) ((range (m+1)).filter (fun i => n-i ∈ S)) := by
      intro i hi j hj h
      have hi' := mem_range.mp (mem_filter.mp hi).1
      have hj' := mem_range.mp (mem_filter.mp hj).1
      change n-i = n-j at h
      dsimp [n] at *
      omega
    change (∑ j ∈ S, n.choose j) = _
    rw [← sum_filter_add_sum_filter_not S (fun i => i ≤ m), hlo, hhi,
      sum_image hinj, hfold, sum_filter, sum_filter, ← sum_add_distrib]
    exact sum_congr rfl (fun i _ => by simp [n, foldedCount, add_mul, ite_mul])

  let unmatched (m : ℕ) (S : Finset ℕ) : Finset ℕ :=
    (range (m+1)).filter (fun i =>
      (i ∈ S ∧ 2*m+1-i ∉ S) ∨ (i ∉ S ∧ 2*m+1-i ∈ S))

  have foldedCount_union {n : ℕ} {A B : Finset ℕ} (hd : Disjoint A B) (i : ℕ) :
      foldedCount n A i + foldedCount n B i = foldedCount n (A∪B) i := by
    have h (j : ℕ) :
        (if j ∈ A then 1 else 0) + (if j ∈ B then 1 else 0) = (if j ∈ A∪B then 1 else 0) := by
      by_cases ha : j ∈ A
      · simp [ha, fun hb => disjoint_left.mp hd ha hb]
      · by_cases hb : j ∈ B <;> simp [ha,hb]
    unfold foldedCount
    rw [add_add_add_comm, h, h]

  /- A bisection of the unmatched coefficients suffices to extract a third quarter. -/
  have third_quarter_of_bisected_unmatched {m : ℕ} (hm : 0 < m)
      {A B D : Finset ℕ} (hA : A ⊆ range (2*m+2)) (hB : B ⊆ range (2*m+2))
      (hAB : Disjoint A B) (hwA : weight (2*m+1) A = 2^(2*m-1))
      (hwB : weight (2*m+1) B = 2^(2*m-1))
      (hD : D ⊆ unmatched m (A∪B))
      (hhalf : 2 * weight (2*m+1) D = weight (2*m+1) (unmatched m (A∪B))) :
      ∃ C : Finset ℕ, C ⊆ range (2*m+2) ∧ Disjoint A C ∧ Disjoint B C ∧
        weight (2*m+1) C = 2^(2*m-1) := by
    let n := 2*m+1
    let U := A∪B
    let S := unmatched m U
    change D ⊆ S at hD
    change 2 * weight n D = weight n S at hhalf
    let E := (range (m+1)).filter (fun i => i∉U ∧ n-i∉U)
    let g (i : ℕ) := if i∈U then n-i else i
    let C := E ∪ D.image g
    have hS : S ⊆ range (m+1) := filter_subset _ _
    have hDl := hD.trans hS
    have hgbound {i : ℕ} (hi : i ∈ D) : g i ≤ n := by
      have hi' := mem_range.mp (hDl hi)
      by_cases h : i ∈ U <;> simp only [g, h, if_true, if_false] <;> dsimp [n] <;> omega
    have hgfree {i : ℕ} (hi : i ∈ D) : g i ∉ U := by
      rcases (mem_filter.mp (hD hi)).2 with ⟨h,h'⟩ | ⟨h,h'⟩
      · simpa only [g, if_pos h] using h'
      · simpa only [g, if_neg h] using h
    have hC : C ⊆ range (2*m+2) := by
      intro i hi
      rcases mem_union.mp hi with hi | hi
      · exact mem_range.mpr (by have := mem_range.mp (mem_filter.mp hi).1; omega)
      · obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
        exact mem_range.mpr (by have := hgbound hj; dsimp [n] at *; omega)
    have hCU : Disjoint U C := by
      rw [disjoint_left]
      intro i hi hci
      rcases mem_union.mp hci with he | he
      · exact (mem_filter.mp he).2.1 hi
      · obtain ⟨j,hj,rfl⟩ := mem_image.mp he
        exact hgfree hj hi
    have hAC : Disjoint A C := hCU.mono_left subset_union_left
    have hBC : Disjoint B C := hCU.mono_left subset_union_right
    have hmem_left {i : ℕ} (hi : i ∈ range (m+1)) :
        i ∈ C ↔ (i∉U ∧ n-i∉U) ∨ (i∈D ∧ i∉U) := by
      have hil := mem_range.mp hi
      constructor
      · intro h
        rcases mem_union.mp h with h | h
        · exact Or.inl (mem_filter.mp h).2
        · obtain ⟨j,hj,hji⟩ := mem_image.mp h
          have hjl := mem_range.mp (hDl hj)
          by_cases hju : j∈U
          · simp only [g, if_pos hju] at hji
            dsimp [n] at hji
            omega
          · simp only [g, if_neg hju] at hji
            exact Or.inr (hji ▸ ⟨hj,hju⟩)
      · rintro (h | ⟨hd,hu⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨hi,h⟩)
        · exact mem_union_right _ (mem_image.mpr ⟨i,hd,by simp only [g, if_neg hu]⟩)
    have hmem_right {i : ℕ} (hi : i ∈ range (m+1)) :
        n-i ∈ C ↔ i ∈ D ∧ i ∈ U := by
      have hil := mem_range.mp hi
      constructor
      · intro h
        rcases mem_union.mp h with h | h
        · have := mem_range.mp (mem_filter.mp h).1
          dsimp [n] at this
          omega
        · obtain ⟨j,hj,hji⟩ := mem_image.mp h
          have hjl := mem_range.mp (hDl hj)
          by_cases hju : j∈U
          · simp only [g, if_pos hju] at hji
            have heq : j=i := by dsimp [n] at hji; omega
            exact heq ▸ ⟨hj,hju⟩
          · simp only [g, if_neg hju] at hji
            dsimp [n] at hji
            omega
      · rintro ⟨hd,hu⟩
        exact mem_union_right _ (mem_image.mpr ⟨i,hd,by simp only [g, if_pos hu]⟩)
    have hpoint {i : ℕ} (hi : i ∈ range (m+1)) :
        (foldedCount n A i + foldedCount n B i + 2*foldedCount n C i) +
          (if i ∈ S then 1 else 0) = 2 + 2*(if i ∈ D then 1 else 0) := by
      have hs : (i ∈ S) ↔ (i∈U ∧ n-i∉U) ∨ (i∉U ∧ n-i∈U) := by
        simp only [S, unmatched, mem_filter, hi, true_and, n]
      rw [foldedCount_union hAB]
      change foldedCount n U i + 2*foldedCount n C i + (if i ∈ S then 1 else 0) =
        2 + 2*(if i ∈ D then 1 else 0)
      by_cases hleft : i∈U <;> by_cases hright : n-i∈U
      · have hnS : i∉S := by simp [hs, hleft, hright]
        have hnD : i∉D := fun h => hnS (hD h)
        simp [foldedCount, hmem_left hi, hmem_right hi, hleft, hright, hnS, hnD]
      · have hS' : i∈S := hs.mpr (Or.inl ⟨hleft,hright⟩)
        by_cases hd : i∈D <;>
          simp [foldedCount, hmem_left hi, hmem_right hi, hleft, hright, hS', hd]
      · have hS' : i∈S := hs.mpr (Or.inr ⟨hleft,hright⟩)
        by_cases hd : i∈D <;>
          simp [foldedCount, hmem_left hi, hmem_right hi, hleft, hright, hS', hd]
      · have hnS : i∉S := by simp [hs, hleft, hright]
        have hnD : i∉D := fun h => hnS (hD h)
        simp [foldedCount, hmem_left hi, hmem_right hi, hleft, hright, hnS, hnD]
    have hfold {V : Finset ℕ} (hV : V ⊆ range (2*m+2)) :
        weight n V = ∑ i ∈ range (m+1), foldedCount n V i * n.choose i := weight_eq_folded hV
    have hsubset_weight {V : Finset ℕ} (hV : V ⊆ range (m+1)) :
        weight n V = ∑ i ∈ range (m+1), (if i ∈ V then 1 else 0) * n.choose i := by
      have hf : (range (m+1)).filter (· ∈ V) = V := by
        ext i
        exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨hV h,h⟩⟩
      simp only [weight, ite_mul, one_mul, zero_mul, ← sum_filter, hf]
    have htotal : (∑ i ∈ range (m+1), n.choose i) = 2*(2^(2*m-1)) := by
      rw [Nat.sum_range_choose_halfway m]
      calc
        _ = (2^2)^m := by norm_num only [Nat.reducePow]
        _ = _ := by
          rw [← pow_mul]
          nth_rw 1 [show 2*m=2*m-1+1 by omega]
          rw [pow_add, pow_one, mul_comm]
    have hmass : weight n A + weight n B + 2*weight n C + weight n S =
        4*2^(2*m-1) + 2*weight n D := calc
      _ = ∑ i ∈ range (m+1),
            (foldedCount n A i + foldedCount n B i + 2*foldedCount n C i +
              (if i∈S then 1 else 0)) * n.choose i := by
          simp only [hfold hA, hfold hB, hfold hC, hsubset_weight hS, add_mul, mul_assoc,
            sum_add_distrib, ← mul_sum]
      _ = ∑ i ∈ range (m+1), (2 + 2*(if i∈D then 1 else 0))*n.choose i :=
        sum_congr rfl (fun _ hi => by rw [hpoint hi])
      _ = _ := by
        simp only [hsubset_weight hDl, add_mul, mul_assoc, sum_add_distrib, ← mul_sum, htotal]
        omega
    change weight n A = 2^(2*m-1) at hwA
    change weight n B = 2^(2*m-1) at hwB
    refine ⟨C,hC,hAC,hBC,?_⟩
    change weight n C = 2^(2*m-1)
    omega

  exact third_quarter_of_bisected_unmatched hm hA hB hd hwA hwB hD hhalf

/-- Three disjoint quarters leave a fourth equal block. Exclude this
case on the remaining rows not covered by the prime predecessor theorem. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → Odd n → ¬ IsPrimePow n →
    (∀ p e b : ℕ, p.Prime → 0 < e → 2 ≤ b → n = p^e*b →
      p ≤ 2^(b-1) ∧ ∃ U V : Finset ℕ,
      U ⊆ range (b+1) ∧ V ⊆ range (b+1) ∧ Disjoint U V ∧
      (∑ i ∈ U, b.choose i) ≡ 2^(b-2) [MOD p] ∧
      (∑ i ∈ V, b.choose i) ≡ 2^(b-2) [MOD p]) →
    (¬ ∃ k : ℕ, (2*k+1).Prime ∧ n = 4*k+1) →
    ∀ A B C : Finset ℕ,
      A ⊆ range (n+1) → B ⊆ range (n+1) → C ⊆ range (n+1) →
      Disjoint A B → Disjoint A C → Disjoint B C →
      (∑ i ∈ A, n.choose i) = 2^(n-2) →
      (∑ i ∈ B, n.choose i) = 2^(n-2) →
      (∑ i ∈ C, n.choose i) = 2^(n-2) → False

/-- Refine the complementary half by bisecting the coefficients of just
those mirror pairs met once by the union of the two given blocks. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m →
    let n := 2*m+1
    ¬ IsPrimePow n →
    (∀ p e b : ℕ, p.Prime → 0 < e → 2 ≤ b → n = p^e*b →
      p ≤ 2^(b-1) ∧ ∃ U V : Finset ℕ,
      U ⊆ range (b+1) ∧ V ⊆ range (b+1) ∧ Disjoint U V ∧
      (∑ i ∈ U, b.choose i) ≡ 2^(b-2) [MOD p] ∧
      (∑ i ∈ V, b.choose i) ≡ 2^(b-2) [MOD p]) →
    ∀ A B : Finset ℕ, A ⊆ Ioo 0 n → B ⊆ Ioo 0 n → Disjoint A B →
      (∑ i ∈ A, n.choose i) = 2^(n-2) →
      (∑ i ∈ B, n.choose i) = 2^(n-2) →
      let S := (range (m+1)).filter (fun i =>
        (i ∈ A∪B ∧ n-i ∉ A∪B) ∨ (i ∉ A∪B ∧ n-i ∈ A∪B))
      S.Nonempty → ∃ D : Finset ℕ, D ⊆ S ∧ (2*∑ i ∈ D, n.choose i) = ∑ i ∈ S, n.choose i

theorem main : H1 → H2 → OMA.R_oeis_a397501_R1_H2_R1.H2 := by
  intro h1 h2
  change ∀ n : ℕ,
    (2 ≤ n ∧ Odd n ∧ ¬ IsPrimePow n ∧
      (∀ p e b : ℕ, p.Prime → 0 < e → 2 ≤ b → n = p^e*b →
        p ≤ 2^(b-1) ∧ ∃ U V : Finset ℕ,
        U ⊆ range (b+1) ∧ V ⊆ range (b+1) ∧ Disjoint U V ∧
        (∑ i ∈ U, b.choose i) ≡ 2^(b-2) [MOD p] ∧
        (∑ i ∈ V, b.choose i) ≡ 2^(b-2) [MOD p])) →
    ∀ A B : Finset ℕ,
      (A ⊆ range (n+1) ∧ B ⊆ range (n+1) ∧ Disjoint A B ∧
        (∑ i ∈ A, n.choose i) = 2^(n-2) ∧ (∑ i ∈ B, n.choose i) = 2^(n-2)) →
      0 ∉ A∪B → n ∉ A∪B → False
  intro n ⟨hn, ho, hprime, hmod⟩ A B ⟨hAr,hBr,hd,hwA,hwB⟩ h0 hn'
  obtain ⟨m,hm'⟩ := ho
  have he : n=2*m+1 := by omega
  subst n
  have hm : 0 < m := by omega
  have heT : 2*m+1-2 = 2*m-1 := by omega
  have hinterior {S : Finset ℕ} (hrange : S ⊆ range (2*m+2))
      (hzero : 0 ∉ S) (hlast : 2*m+1 ∉ S) : S ⊆ Ioo 0 (2*m+1) := by
    intro i hi
    have hh := mem_range.mp (hrange hi)
    have hne₀ : i ≠ 0 := fun e => hzero (e ▸ hi)
    have hne₁ : i ≠ 2*m+1 := fun e => hlast (e ▸ hi)
    exact mem_Ioo.mpr ⟨by omega, by omega⟩
  have hAi := hinterior hAr (fun h => h0 (mem_union_left _ h)) (fun h => hn' (mem_union_left _ h))
  have hBi := hinterior hBr (fun h => h0 (mem_union_right _ h)) (fun h => hn' (mem_union_right _ h))
  let n := 2*m+1
  let S := (range (m+1)).filter (fun i =>
    (i ∈ A∪B ∧ n-i ∉ A∪B) ∨ (i ∉ A∪B ∧ n-i ∈ A∪B))
  have hbi : ∃ D : Finset ℕ, D ⊆ S ∧
      2*(∑ i ∈ D, n.choose i) = ∑ i ∈ S, n.choose i := by
    by_cases heS : S.Nonempty
    · exact h2 m hm hprime hmod A B hAi hBi hd hwA hwB heS
    · have heS' := not_nonempty_iff_eq_empty.mp heS
      exact ⟨∅, empty_subset _, by simp [heS']⟩
  obtain ⟨D,hD,hhalf⟩ := hbi
  obtain ⟨C,hC,hAC,hBC,hwC⟩ := refine_unmatched hm hAr hBr hd
    (by simpa only [heT] using hwA) (by simpa only [heT] using hwB) hD hhalf
  by_cases hshape : ∃ k : ℕ, (2*k+1).Prime ∧ 2*m+1 = 4*k+1
  · obtain ⟨k,hp,hk⟩ := hshape
    have hh : 2*m=4*k := by omega
    rw [heT, hh] at hwA hwB
    rw [hh] at hAr hBr hC hwC
    exact prime_predecessor hp A B C hAr hBr hC hd hAC hBC hwA hwB hwC
  · exact h1 (2*m+1) hn ⟨m, by omega⟩ hprime hmod hshape A B C hAr hBr hC hd hAC hBC hwA hwB
      (by simpa only [heT] using hwC)

end OMA.R_oeis_a397501_R1_H2_R1_H2_R1
