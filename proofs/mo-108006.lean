import OMAStatements.S_mo_108006
import Mathlib

open Finset OMA.S_mo_108006

private lemma term_dvd (a i k : ℕ) (h : i < k) : a+i ∣ ∏ j ∈ range k, (a+j) :=
  dvd_prod_of_mem (fun j => a+j) (mem_range.mpr h)

private lemma bound_factor (n q k : ℕ) (hq : q.Prime) (h : q ∣ ∏ j ∈ range k, (n+1+j)) : q ≤ n+k := by
  induction k with
  | zero => simpa [hq.not_dvd_one] using h
  | succ k ih =>
    rw [prod_range_succ] at h
    rcases hq.dvd_mul.mp h with h|h
    · specialize ih h
      omega
    · have := Nat.le_of_dvd (by omega : 0 < n+1+k) h
      omega

theorem OMA.solution : type_of% @OMA.S_mo_108006.main := by
  classical
  constructor
  · intro m n hmn
    obtain ⟨p,hp,hm,hb⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
    have hd := term_dvd m (p-m) (p-m+1) (by omega)
    rw [show m+(p-m)=p by omega] at hd
    have hk : HasLargePrime m n (p-m+1) := ⟨p,hp,by omega,hd⟩
    have H : ∃ k, HasLargePrime m n k := ⟨_,hk⟩
    exact ⟨Nat.find H, le_trans (Nat.find_min' H hk) (by omega), Nat.find_spec H, fun _ => Nat.find_min H⟩
  · intro n p hn hp hnp _ hmin
    constructor
    · have hd := term_dvd (n+1) (p-n-1) (p-n) (by omega)
      rw [show n+1+(p-n-1)=p by omega] at hd
      exact ⟨p,hp,hnp,hd⟩
    · rintro j hj ⟨q,hq,hnq,hd⟩
      have := bound_factor n q j hq hd
      specialize hmin q hq hnq
      omega
