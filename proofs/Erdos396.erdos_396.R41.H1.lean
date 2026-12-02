import OMAReductions.R_Erdos396_erdos_396_R41

/-! Prime valuations of falling factorials along residue classes. -/

open Finset

-- The first power of p that fails to divide u still fails to divide its shift.
private theorem periodicValuation (p L q u : ℕ) (hp : p.Prime)
    (hu : 0 < u) (hL : u < p ^ L) :
    u.factorization p < L ∧ (p ^ L * q + u).factorization p = u.factorization p := by
  let a := u.factorization p
  have hshift : 0 < p ^ L * q + u := by omega
  have ha : a < L := by
    by_contra! hb
    have hd := (hp.pow_dvd_iff_le_factorization hu.ne').2 hb
    exact (not_le_of_gt hL) (Nat.le_of_dvd hu hd)
  have hdShift (j : ℕ) (hj : j ≤ L) : p ^ j ∣ p ^ L * q :=
    dvd_mul_of_dvd_left (pow_dvd_pow p hj) q
  have hf : a ≤ (p ^ L * q + u).factorization p := by
    apply (hp.pow_dvd_iff_le_factorization hshift.ne').1
    exact dvd_add (hdShift a ha.le) ((hp.pow_dvd_iff_le_factorization hu.ne').2 le_rfl)
  have hg : (p ^ L * q + u).factorization p ≤ a := by
    by_contra! hc
    have hd : p ^ (a+1) ∣ p ^ L * q + u :=
      (hp.pow_dvd_iff_le_factorization hshift.ne').2 (by omega)
    have hdu : p ^ (a+1) ∣ u := (Nat.dvd_add_iff_right (hdShift (a+1) ha)).2 hd
    have hin := (hp.pow_dvd_iff_le_factorization hu.ne').1 hdu
    change a + 1 ≤ a at hin
    omega
  exact ⟨ha, le_antisymm hg hf⟩

private theorem periodicFalling (p k L q m : ℕ) (hp : p.Prime)
    (hm : k < m) (hpL : m < p ^ L) :
    ((p ^ L * q + m).descFactorial (k+1)).factorization p =
      (m.descFactorial (k+1)).factorization p := by
  rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range]
  rw [Nat.factorization_prod_apply (fun i hi => by
      have hi' := mem_range.mp hi
      omega),
    Nat.factorization_prod_apply (fun i hi => by
      have hi' := mem_range.mp hi
      omega)]
  refine sum_congr rfl ?_
  intro i hi
  have hi' := mem_range.mp hi
  rw [show p ^ L * q + m - i = p ^ L * q + (m - i) by omega]
  exact (periodicValuation p L q (m-i) hp (by omega) (by omega)).2

private theorem factorialResidue (k n p L : ℕ) (hp : p.Prime)
    (hL : k+1 < p^L) (hr : n % p^L = k+1) :
    (n.descFactorial (k+1)).factorization p = ((k+1).factorial).factorization p := by
  have hn : p^L * (n / p^L) + (k+1) = n := by
    rw [← hr, add_comm, Nat.mod_add_div]
  have hf := periodicFalling p k L (n / p^L) (k+1) hp (by omega) hL
  rw [hn, Nat.descFactorial_self] at hf
  exact hf

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R41.H1 := by
  refine ⟨periodicValuation, periodicFalling, ?_⟩
  intro k n hkn
  have hf : (n.descFactorial (k+1)) ≠ 0 := (Nat.descFactorial_pos.2 (by omega)).ne'
  refine ⟨fun p => (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) hf).2
    (Nat.factorial_dvd_descFactorial n (k+1)) p, factorialResidue k n, ?_⟩
  intro h
  apply (Nat.factorization_prime_le_iff_dvd hf (Nat.centralBinom_pos n).ne').1
  intro p hp
  by_cases hd : p ∣ n.descFactorial (k+1)
  · rcases h p hp hd with ⟨L, hL, hr, hle⟩ | hp'
    · rw [factorialResidue k n p L hp hL hr]
      exact hle
    · exact hp'
  · rw [Nat.factorization_eq_zero_of_not_dvd hd]
    exact Nat.zero_le _
