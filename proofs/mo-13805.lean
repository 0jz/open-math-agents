import OMAStatements.S_mo_13805
import Mathlib

private lemma scale (a b k d : ℕ) (hd : d ∣ k) : (a*k)*(b*k)/d^2 = (a*(k/d))*(b*(k/d)) := by
  obtain ⟨c,rfl⟩ := hd
  by_cases h : d = 0
  · simp [h]
  · rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero h)]
    rw [show a*(d*c)*(b*(d*c)) = (a*c*(b*c))*d^2 by ring, Nat.mul_div_cancel _ (pow_pos (Nat.pos_of_ne_zero h) _)]

theorem OMA.solution : type_of% @OMA.S_mo_13805.main := by
  intro R _ T H m n hm hn
  let g := m.gcd n
  let a := m/g
  let b := n/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hm
  have ha : a*g = m := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have hb : b*g = n := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  have hc : a.gcd b = 1 := Nat.coprime_div_gcd_div_gcd hg
  let F := fun k => T ((a*k)*(b*k))
  let G := fun k => T (a*k)*T (b*k)
  have rel (k : ℕ) (hk : 0 < k) : G k = ∑ d ∈ k.divisors, F (k/d) := by
    have hap : 0 < a := by by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at ha; omega
    have hbp : 0 < b := by by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at hb; omega
    dsimp [G,F]
    rw [H _ _ (Nat.mul_pos hap hk) (Nat.mul_pos hbp hk), Nat.gcd_mul_right, hc, one_mul]
    apply Finset.sum_congr rfl
    intro d hd
    rw [scale _ _ _ _ (Nat.dvd_of_mem_divisors hd)]
  have rel' (k : ℕ) (hk : 0 < k) : ∑ d ∈ k.divisors, F d = G k := by
    rw [rel k hk]
    apply Finset.sum_nbij' (fun d => k/d) (fun d => k/d) <;> intro d hd <;> have h := Nat.dvd_of_mem_divisors hd <;> simp_all [Nat.mem_divisors, Nat.div_dvd_of_dvd, Nat.div_div_self]
  have inv := ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp rel' g hg
  change T (m*n) = ∑ d ∈ g.divisors, _
  calc
    _ = F g := by simp [F, ha, hb]
    _ = _ := inv.symm
    _ = _ := by
      apply Finset.sum_nbij' Prod.fst (fun d => (d,g/d))
      · rintro ⟨i,j⟩ hij
        obtain ⟨e,ne⟩ := Nat.mem_divisorsAntidiagonal.mp hij
        exact Nat.mem_divisors.mpr ⟨⟨j,e.symm⟩,ne⟩
      · intro d hd
        exact Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd),hg.ne'⟩
      · rintro ⟨i,j⟩ hij
        obtain ⟨e,ne⟩ := Nat.mem_divisorsAntidiagonal.mp hij
        change i*j = g at e
        have hi : 0 < i := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at e; omega
        simp [← e, Nat.mul_div_cancel_left _ hi]
      · simp
      · rintro ⟨i,j⟩ hij
        obtain ⟨e,ne⟩ := Nat.mem_divisorsAntidiagonal.mp hij
        change i*j = g at e
        have hi : 0 < i := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at e; omega
        simp [G, ← ha, ← hb, ← e, ← Nat.mul_assoc, Nat.mul_right_comm a i j, Nat.mul_right_comm b i j, Nat.mul_div_cancel _ hi]
