import OMAStatements.S_mo_264161

open scoped BigOperators

namespace OMA.S_mo_264161

lemma packingPowers {n t : ℕ} [NeZero n] (B : Finset (ZMod n)ˣ)
    (hB : Avoids n t B) (q L : ℕ) (hq : 2 ≤ q) (hc : q.Coprime n)
    (hL : q ^ L ≤ t) : (L + 1) * B.card ≤ n.totient := by
  classical
  let u := ZMod.unitOfCoprime q hc
  have hlt (i j : Fin (L + 1)) (a b : B) (hij : i < j)
      (e : u ^ i.val * a.val = u ^ j.val * b.val) : False := by
    change i.val < j.val at hij
    have hd : 1 ≤ j.val - i.val := by omega
    have hb : q ≤ q ^ (j.val - i.val) := by
      simpa using Nat.pow_le_pow_right (by omega : 0 < q) hd
    have ht : q ^ (j.val - i.val) ≤ q ^ L :=
      Nat.pow_le_pow_right (by omega : 0 < q) (by have := j.isLt; omega)
    have hj : j.val = i.val + (j.val - i.val) := by omega
    rw [hj, pow_add, mul_assoc] at e
    have e' := mul_left_cancel e
    apply hB a.val a.property b.val b.property (q ^ (j.val - i.val))
      (hq.trans hb) (ht.trans hL)
    simpa [u] using congrArg (fun x : (ZMod n)ˣ => (x : ZMod n)) e'
  let f : Fin (L + 1) × B → (ZMod n)ˣ := fun x => u ^ x.1.val * x.2.val
  have hf : Function.Injective f := by
    rintro ⟨i, a⟩ ⟨j, b⟩ e
    change u ^ i.val * a.val = u ^ j.val * b.val at e
    rcases lt_trichotomy i j with h | rfl | h
    · exact (hlt i j a b h e).elim
    · have hab : a = b := Subtype.ext (mul_left_cancel e)
      rw [hab]
    · exact (hlt j i b a h e.symm).elim
  simpa [ZMod.card_units_eq_totient] using Fintype.card_le_of_injective f hf

lemma primeReciprocalsLarge (K : ℕ) :
    ∃ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p) ∧ (K : ℝ) < ∑ p ∈ s, (p : ℝ)⁻¹ := by
  classical
  by_contra! h
  apply not_summable_one_div_on_primes
  apply summable_of_sum_le (c := (K : ℝ))
  · intro p
    by_cases hp : Nat.Prime p <;> simp [Set.indicator, hp]
  · intro s
    simpa [Finset.sum_filter, Set.indicator, one_div] using
      h (s.filter Nat.Prime) (fun p hp => (Finset.mem_filter.mp hp).2)

lemma reciprocalProductBound (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    (1 + ∑ p ∈ s, (p : ℝ)⁻¹) * (∏ p ∈ s, (1 - (p : ℝ)⁻¹)) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hprime := hs p (Finset.mem_insert_self p s)
    have hs' : ∀ q ∈ s, Nat.Prime q := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have hih := ih hs'
    rw [Finset.sum_insert hp, Finset.prod_insert hp]
    let x : ℝ := (p : ℝ)⁻¹
    let S : ℝ := ∑ q ∈ s, (q : ℝ)⁻¹
    let P : ℝ := ∏ q ∈ s, (1 - (q : ℝ)⁻¹)
    change (1 + (x + S)) * ((1 - x) * P) ≤ 1
    have hx : 0 ≤ x := by dsimp [x]; positivity
    have hx' : 0 ≤ 1 - x := by
      dsimp [x]
      exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast hprime.one_lt.le))
    have hS : 0 ≤ S := Finset.sum_nonneg (fun q _ => by positivity)
    have hP : 0 ≤ P := Finset.prod_nonneg fun q hq =>
      sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast (hs' q hq).one_lt.le))
    have h₁ : 1 + (x + S) ≤ (1 + x) * (1 + S) := by
      nlinarith [mul_nonneg hx hS]
    have h₂ : (1 + x) * (1 - x) ≤ 1 := by nlinarith [sq_nonneg x]
    calc
      _ ≤ ((1 + x) * (1 + S)) * ((1 - x) * P) :=
        mul_le_mul_of_nonneg_right h₁ (mul_nonneg hx' hP)
      _ = ((1 + x) * (1 - x)) * ((1 + S) * P) := by ring
      _ ≤ 1 * ((1 + S) * P) := mul_le_mul_of_nonneg_right h₂ (by positivity)
      _ ≤ 1 := by simpa [S, P] using hih

lemma smallCoprime {n K : ℕ} (hn : n ≠ 0) (hK : n < K * n.totient)
    (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p)
    (hS : (K : ℝ) < ∑ p ∈ s, (p : ℝ)⁻¹) :
    ∃ q ∈ s, q.Coprime n := by
  classical
  by_contra! h
  have hsub : s ⊆ n.primeFactors := by
    intro p hp
    have hprime := hs p hp
    exact Nat.mem_primeFactors.mpr ⟨hprime, by simpa [hprime.coprime_iff_not_dvd] using h p hp, hn⟩
  have hsum : (K : ℝ) ≤ 1 + ∑ p ∈ n.primeFactors, (p : ℝ)⁻¹ := by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (p : ℝ)⁻¹)
      hsub (fun p _ _ => by positivity)
    linarith
  have hb := reciprocalProductBound n.primeFactors (fun p hp => (Nat.mem_primeFactors.mp hp).1)
  have hn' : 0 ≤ (n : ℝ) := by positivity
  have hc := mul_le_mul_of_nonneg_right hb hn'
  have heuler : (n.totient : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
    simpa only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one,
      Rat.cast_inv] using congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors n)
  rw [mul_assoc, mul_comm (∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹)),
    ← heuler, one_mul] at hc
  have hd : (K : ℝ) * (n.totient : ℝ) ≤ n :=
    (mul_le_mul_of_nonneg_right hsum (by positivity)).trans hc
  exact (not_lt_of_ge (by exact_mod_cast hd)) hK

end OMA.S_mo_264161

open OMA.S_mo_264161

theorem OMA.solution : type_of% @OMA.S_mo_264161.main := by
  constructor
  · intro n t hn ht htn B hB q L hq hc hL
    let : NeZero n := ⟨by omega⟩
    exact packingPowers B hB q L hq hc hL
  · intro K
    obtain ⟨s, hs, hS⟩ := primeReciprocalsLarge K
    let M : ℕ := s.sup id
    let T : ℕ := 2 * (M ^ K + 2)
    refine ⟨K * T, ?_⟩
    intro n hn hn' B ht hB
    let : NeZero n := ⟨by omega⟩
    by_cases h : K * n.totient ≤ n
    · have hcard : B.card ≤ n.totient := by
        simpa using Finset.card_le_univ B
      exact (Nat.mul_le_mul_left K hcard).trans h
    · obtain ⟨q, hqs, hq⟩ := smallCoprime (n := n) (by omega) (Nat.lt_of_not_ge h) s hs hS
      have hT : T ≤ n.totient := by
        by_contra! hT
        exact h ((Nat.mul_le_mul_left K hT.le).trans hn)
      have hqM : q ≤ M := Finset.le_sup (f := id) hqs
      have hpow : q ^ K ≤ M ^ K := Nat.pow_le_pow_left hqM K
      have hbound : M ^ K ≤ n.totient / 2 - 2 := by
        dsimp [T] at hT
        omega
      have hp := packingPowers B hB q K (hs q hqs).two_le hq (hpow.trans hbound)
      exact ((Nat.mul_le_mul_right B.card (Nat.le_succ K)).trans hp).trans (Nat.totient_le n)
