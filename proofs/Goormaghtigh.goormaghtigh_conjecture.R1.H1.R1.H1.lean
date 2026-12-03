import OMAReductions.R_Goormaghtigh_goormaghtigh_conjecture_R1_H1_R1

namespace OMA.GoH1

theorem rep3 (x : ℕ) : Goormaghtigh.repunit x 3 = x ^ 2 + x + 1 := by
  simp [Goormaghtigh.repunit, Finset.sum_range_succ]; ring

theorem rep_mul (y n : ℕ) (hy : 1 ≤ y) :
    Goormaghtigh.repunit y n * (y - 1) + 1 = y ^ n := by
  have h : ((Goormaghtigh.repunit y n : ℕ) : ℤ) * ((y : ℤ) - 1) = (y : ℤ) ^ n - 1 := by
    rw [Goormaghtigh.repunit, Nat.cast_sum]
    push_cast
    exact geom_sum_mul (y : ℤ) n
  have h1 : (1 : ℤ) ≤ (y : ℤ) ^ n := by exact_mod_cast Nat.one_le_pow _ _ hy
  zify [hy]
  linarith

theorem rep_ge (y n : ℕ) (hn : 4 ≤ n) :
    y ^ 3 + y ^ 2 + y + 1 ≤ Goormaghtigh.repunit y n := by
  have : Goormaghtigh.repunit y 4 ≤ Goormaghtigh.repunit y n := by
    unfold Goormaghtigh.repunit
    exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hn)
  refine le_trans (le_of_eq ?_) this
  simp [Goormaghtigh.repunit, Finset.sum_range_succ]; ring

end OMA.GoH1

theorem OMA.solution : OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H1_R1.H1 := by
  intro h x y n hx hy hxy hn hodd heq
  rw [OMA.GoH1.rep3] at heq ⊢
  obtain ⟨j, rfl⟩ := hodd
  rcases Nat.lt_or_ge j 2 with hj | hj
  · have hj1 : j = 1 := by omega
    subst hj1
    have h3 : Goormaghtigh.repunit y 3 = y ^ 2 + y + 1 := OMA.GoH1.rep3 y
    rw [show 2 * 1 + 1 = 3 by rfl, h3] at heq
    exfalso; apply hxy
    rcases lt_trichotomy x y with hl | hl | hl
    · have : x ^ 2 < y ^ 2 := Nat.pow_lt_pow_left hl (by norm_num)
      omega
    · exact hl
    · have : y ^ 2 < x ^ 2 := Nat.pow_lt_pow_left hl (by norm_num)
      omega
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
    have hge := OMA.GoH1.rep_ge y (2 * (k + 2) + 1) (by omega)
    have hyx : y < x := by
      by_contra hc
      push Not at hc
      have h1 : x ^ 2 ≤ y ^ 2 := Nat.pow_le_pow_left hc 2
      have h2 : 0 < y ^ 3 := by positivity
      omega
    have hm := OMA.GoH1.rep_mul y (2 * (k + 2) + 1) (by omega)
    rw [← heq] at hm
    rcases h x y k hy hyx (by rw [hm, show 2 * (k + 2) + 1 = 2 * k + 5 by ring]) with h5 | h90
    · left; subst h5; norm_num
    · right; subst h90; norm_num
