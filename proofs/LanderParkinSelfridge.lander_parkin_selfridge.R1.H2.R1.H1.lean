import OMAReductions.R_LanderParkinSelfridge_lander_parkin_selfridge_R1_H2_R1

namespace OMA.LPSH1

theorem prim (k n m : ℕ) (x : Fin n → ℕ) (y : Fin m → ℕ) (hn : 0 < n)
    (hx : ∀ i, 0 < x i) (hxy : ∀ i j, x i ≠ y j)
    (heq : ∑ i, x i ^ k = ∑ j, y j ^ k) :
    ∃ (x' : Fin n → ℕ) (y' : Fin m → ℕ), (∀ i, 0 < x' i) ∧ (∀ i j, x' i ≠ y' j) ∧
      (∀ p : ℕ, p.Prime → (∃ i, ¬ p ∣ x' i) ∨ (∃ j, ¬ p ∣ y' j)) ∧
      ∑ i, x' i ^ k = ∑ j, y' j ^ k ∧ (∀ j, 0 < y j → 0 < y' j) := by
  set g := Nat.gcd (Finset.univ.gcd x) (Finset.univ.gcd y) with hg
  have hgx : ∀ i, g ∣ x i := fun i =>
    (Nat.gcd_dvd_left _ _).trans (Finset.gcd_dvd (Finset.mem_univ i))
  have hgy : ∀ j, g ∣ y j := fun j =>
    (Nat.gcd_dvd_right _ _).trans (Finset.gcd_dvd (Finset.mem_univ j))
  have hg0 : 0 < g := by
    rcases Nat.eq_zero_or_pos g with h0 | h0
    · have := hgx ⟨0, hn⟩
      rw [h0, zero_dvd_iff] at this
      exact absurd this (hx _).ne'
    · exact h0
  refine ⟨fun i => x i / g, fun j => y j / g, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact Nat.div_pos (Nat.le_of_dvd (hx i) (hgx i)) hg0
  · intro i j hij
    apply hxy i j
    rw [← Nat.div_mul_cancel (hgx i), ← Nat.div_mul_cancel (hgy j)]
    simp only at hij
    rw [hij]
  · intro p hp
    by_contra hc
    push Not at hc
    obtain ⟨h1, h2⟩ := hc
    have hpg : p * g ∣ g := by
      rw [hg]
      refine Nat.dvd_gcd (Finset.dvd_gcd fun i _ => ?_) (Finset.dvd_gcd fun j _ => ?_)
      · rw [← Nat.div_mul_cancel (hgx i)]; exact Nat.mul_dvd_mul_right (h1 i) g
      · rw [← Nat.div_mul_cancel (hgy j)]; exact Nat.mul_dvd_mul_right (h2 j) g
    have := Nat.le_of_dvd hg0 hpg
    have := hp.two_le
    nlinarith
  · have hgk : 0 < g ^ k := pow_pos hg0 k
    apply Nat.eq_of_mul_eq_mul_right hgk
    rw [Finset.sum_mul, Finset.sum_mul]
    simp only [← mul_pow, Nat.div_mul_cancel (hgx _), Nat.div_mul_cancel (hgy _)]
    exact heq
  · intro j hj
    exact Nat.div_pos (Nat.le_of_dvd hj (hgy j)) hg0

end OMA.LPSH1

theorem OMA.solution : OMA.R_LanderParkinSelfridge_lander_parkin_selfridge_R1_H2_R1.H1 := by
  intro h k n m x y hk hn hm hx hy hxy heq
  by_contra hlt
  push Not at hlt
  obtain ⟨x', y', hx', hxy', hpr, heq', hy'⟩ := OMA.LPSH1.prim k n m x y hn hx hxy heq
  rcases le_total n m with hnm | hmn
  · exact h k n m x' y' hk hn hnm hlt hx' (fun j => hy' j (hy j)) hxy' hpr heq'
  · refine h k m n y' x' hk hm hmn (by omega) (fun j => hy' j (hy j)) hx'
      (fun i j hij => hxy' j i hij.symm) (fun p hp => (hpr p hp).symm) heq'.symm
