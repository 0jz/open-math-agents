import OMAReductions.R_oeis_a399797_R1
import Mathlib

/-!
The multiplier-two orbit reduces to primes at least 31 at the start of
three consecutive prime steps. Composite inputs descend when they exceed four.
If either 2p+1 or 4p+3 is composite, the minimum factor pair yields a value below p.
Modulo five leaves two starting classes. In class 1 the next affine value is a
multiple of five, whereas in class 4 all later affine values remain in class 4.
-/

namespace OMA.R_oeis_a399797_R1_H1_R1

open OMA.S_oeis_a399797

private def update (n best d : ℕ) : ℕ :=
  if n % d = 0 then min best (d + n / d) else best

private theorem update_le (n best d : ℕ) : update n best d ≤ best := by
  unfold update
  split <;> omega

private theorem fold_le (n best : ℕ) (ds : List ℕ) : ds.foldl (update n) best ≤ best := by
  induction ds generalizing best with
  | nil => rfl
  | cons d tail ih => exact (ih _).trans (update_le n best d)

private theorem fold_witness {n d : ℕ} (ds : List ℕ) (best : ℕ)
    (hd : d ∈ ds) (div : d ∣ n) : ds.foldl (update n) best ≤ d + n / d := by
  induction ds generalizing best with
  | nil => simp at hd
  | cons a tail ih =>
    rcases List.mem_cons.mp hd with rfl | h
    · change tail.foldl (update n) (update n best d) ≤ d + n/d
      exact (fold_le _ _ _).trans (by simp [update, Nat.mod_eq_zero_of_dvd div])
    · exact ih _ h

private theorem factorSum_le {n d : ℕ} (dpos : 1 ≤ d) (dle : d ≤ n) (div : d ∣ n) :
    minFactorSum n ≤ d + n / d := by
  have member : d ∈ List.range' 1 n := List.mem_range'_1.mpr ⟨dpos, by omega⟩
  exact fold_witness (List.range' 1 n) (n+1) member div

private theorem factorSum_ge_two {n : ℕ} (n2 : 2 ≤ n) : 2 ≤ minFactorSum n := by
  have fold_ge (ds : List ℕ) (dsRange : ∀ d ∈ ds, 1 ≤ d ∧ d ≤ n) (best : ℕ) (best2 : 2 ≤ best) :
      2 ≤ ds.foldl (update n) best := by
    induction ds generalizing best with
    | nil => exact best2
    | cons d tail ih =>
      apply ih (fun e he => dsRange e (by simp [he]))
      obtain ⟨d1, dn⟩ := dsRange d (by simp)
      have q1 : 1 ≤ n / d := Nat.div_pos dn (by omega)
      simp only [update]
      split <;> omega
  apply fold_ge
  · intro d hd
    have h := List.mem_range'.mp hd
    omega
  · omega

private theorem composite_pair {n : ℕ} (n2 : 2 ≤ n) (notPrime : ¬ n.Prime) :
    ∃ d q : ℕ, d.Prime ∧ d ≤ q ∧ n = d*q ∧ minFactorSum n ≤ d+q := by
  let d := n.minFac
  let q := n/d
  have hp : d.Prime := Nat.minFac_prime (by omega)
  have hd := hp.two_le
  have div : d ∣ n := Nat.minFac_dvd n
  have eq : d*q = n := Nat.mul_div_cancel' div
  have square : d^2 ≤ n := Nat.minFac_sq_le_self (by omega) notPrime
  have dq : d ≤ q := by
    by_contra! h
    have lt := Nat.mul_lt_mul_of_pos_left h (show 0 < d by omega)
    rw [eq, ← pow_two] at lt
    omega
  exact ⟨d,q,hp,dq,eq.symm,factorSum_le (by omega) (Nat.le_of_dvd (by omega) div) div⟩

private def reaches (n : ℕ) : Prop :=
  ∃ t : ℕ, (step 2)^[t] n = 4 ∨ (step 2)^[t] n = 5

private theorem reaches_previous {n : ℕ} (h : reaches (step 2 n)) : reaches n := by
  obtain ⟨t, hit⟩ := h
  exact ⟨t+1, by simpa only [Function.iterate_succ_apply] using hit⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem small_orbits : ∀ n : Fin 31, 2 ≤ n.val →
    ∃ t : Fin 20, (step 2)^[t.val] n.val = 4 ∨ (step 2)^[t.val] n.val = 5 := by
  decide +kernel

/-- In class 1 modulo five, the first composite is `8p+7`. -/
def H1 : Prop := ∀ p : ℕ, 31 ≤ p → p.Prime → p % 3 = 2 →
  (2*p+1).Prime → (4*p+3).Prime → p % 5 = 1 →
  ∃ t : ℕ, (step 2)^[t] (minFactorSum (8*p+7)) = 4 ∨ (step 2)^[t] (minFactorSum (8*p+7)) = 5

/-- In class 4 modulo five, the affine sequence stays in that class. -/
def H2 : Prop := ∀ p : ℕ, 31 ≤ p → p.Prime → p % 3 = 2 →
  (2*p+1).Prime → (4*p+3).Prime → p % 5 = 4 →
  ∃ t : ℕ, (step 2)^[t] p = 4 ∨ (step 2)^[t] p = 5

theorem main : H1 → H2 → OMA.R_oeis_a399797_R1.H1 := by
  intro classOne classFour n
  change 2 ≤ n → reaches n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro n2
    by_cases small : n < 31
    · obtain ⟨t, hit⟩ := small_orbits ⟨n,small⟩ n2
      exact ⟨t.val, hit⟩
    have lower : 31 ≤ n := by omega
    have descend (m : ℕ) (m2 : 2 ≤ m) (composite : ¬ m.Prime) (drop : minFactorSum m < n) :
        reaches m := by
      apply reaches_previous
      rw [step, if_neg composite]
      exact ih _ drop (factorSum_ge_two m2)
    by_cases prime : n.Prime
    · by_cases next : (2*n+1).Prime
      · by_cases third : (4*n+3).Prime
        · have nmod : n % 3 = 2 := by
            have nNot : ¬ 3 ∣ n := fun div => by
              rcases prime.eq_one_or_self_of_dvd 3 div with h | h <;> omega
            have nextNot : ¬ 3 ∣ 2*n+1 := fun div => by
              rcases next.eq_one_or_self_of_dvd 3 div with h | h <;> omega
            omega
          have pNotFive : ¬ 5 ∣ n := fun div => by
            rcases prime.eq_one_or_self_of_dvd 5 div with h | h <;> omega
          have qNotFive : ¬ 5 ∣ 2*n+1 := fun div => by
            rcases next.eq_one_or_self_of_dvd 5 div with h | h <;> omega
          have rNotFive : ¬ 5 ∣ 4*n+3 := fun div => by
            rcases third.eq_one_or_self_of_dvd 5 div with h | h <;> omega
          have notZero : n % 5 ≠ 0 := fun h => pNotFive (Nat.dvd_of_mod_eq_zero h)
          have notTwo : n % 5 ≠ 2 := fun h => qNotFive (by omega)
          have notThree : n % 5 ≠ 3 := fun h => rNotFive (by omega)
          have modFive : n % 5 = 1 ∨ n % 5 = 4 := by omega
          rcases modFive with h | h
          · have composite : ¬ (8*n+7).Prime := fun hPrime => by
              have divisible : 5 ∣ 8*n+7 := by omega
              rcases hPrime.eq_one_or_self_of_dvd 5 divisible with eq | eq <;> omega
            apply reaches_previous
            rw [step, if_pos prime]
            apply reaches_previous
            rw [step, if_pos next, show 2*(2*n+1)+1 = 4*n+3 by omega]
            apply reaches_previous
            rw [step, if_pos third, show 2*(4*n+3)+1 = 8*n+7 by omega]
            apply reaches_previous
            rw [step, if_neg composite]
            exact classOne n lower prime nmod next third h
          · exact classFour n lower prime nmod next third h
        · obtain ⟨d,q,dp,dq,prod,estimate⟩ := composite_pair (n := 4*n+3) (by omega) third
          have d2 := dp.two_le
          have dNot2 : d ≠ 2 := by intro eq; subst d; omega
          have dNot3 : d ≠ 3 := by
            intro eq
            subst d
            have dvd : 3 ∣ n := by omega
            rcases prime.eq_one_or_self_of_dvd 3 dvd with h | h <;> omega
          have dNot4 : d ≠ 4 := by rintro rfl; norm_num at dp
          have d5 : 5 ≤ d := by omega
          have large : 0 ≤ ((d : ℤ)-5) * ((q : ℤ)-5) :=
            mul_nonneg (by omega) (by omega)
          have prodZ : (4*(n : ℤ)+3) = (d : ℤ)*q := by exact_mod_cast prod
          have drop : minFactorSum (4*n+3) < n := by nlinarith
          apply reaches_previous
          rw [step, if_pos prime]
          apply reaches_previous
          rw [step, if_pos next, show 2*(2*n+1)+1 = 4*n+3 by omega]
          exact descend _ (by omega) third drop
      · obtain ⟨d,q,dp,dq,prod,estimate⟩ := composite_pair (n := 2*n+1) (by omega) next
        have d2 := dp.two_le
        have d3 : 3 ≤ d := by
          by_contra! h
          have eq : d = 2 := by omega
          subst d
          omega
        have large : 0 ≤ ((d : ℤ)-3) * ((q : ℤ)-3) :=
          mul_nonneg (by omega) (by omega)
        have prodZ : (2*(n : ℤ)+1) = (d : ℤ)*q := by exact_mod_cast prod
        have drop : minFactorSum (2*n+1) < n := by nlinarith
        apply reaches_previous
        rw [step, if_pos prime]
        exact descend _ (by omega) next drop
    · obtain ⟨d,q,dp,dq,prod,estimate⟩ := composite_pair n2 prime
      have d2 := dp.two_le
      have growth : 0 ≤ ((d : ℤ)-2) * ((q : ℤ)-2) :=
        mul_nonneg (by omega) (by omega)
      have prodZ : (n : ℤ) = (d : ℤ)*q := by exact_mod_cast prod
      have drop : minFactorSum n < n := by nlinarith
      exact descend _ n2 prime drop

end OMA.R_oeis_a399797_R1_H1_R1
