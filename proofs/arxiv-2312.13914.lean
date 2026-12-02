import OMAStatements.S_arxiv_2312_13914

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_13914.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y z hxyz hgcd
    have hcop : IsCoprime x y := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      by_contra hg
      have hp := Nat.minFac_prime hg
      have hpg : ((Nat.minFac (Int.gcd x y) : ℕ) : ℤ) ∣ ((Int.gcd x y : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.mpr (Nat.minFac_dvd _)
      have hpx := hpg.trans (Int.gcd_dvd_left x y)
      have hpy := hpg.trans (Int.gcd_dvd_right x y)
      have hpz : ((Nat.minFac (Int.gcd x y) : ℕ) : ℤ) ∣ z := by
        apply (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (n := 2)
        rw [← hxyz]
        exact hpx.mul_right y
      rcases Int.isUnit_iff.mp (hgcd _ hpx hpy hpz) with h | h
      · have : Nat.minFac (Int.gcd x y) = 1 := by exact_mod_cast h
        exact hp.one_lt.ne' this
      · have : (0 : ℤ) ≤ ((Nat.minFac (Int.gcd x y) : ℕ) : ℤ) := by positivity
        omega
    obtain ⟨u0, hu0⟩ := Int.sq_of_isCoprime hcop hxyz
    obtain ⟨v0, hv0⟩ := Int.sq_of_isCoprime hcop.symm (by rw [mul_comm]; exact hxyz)
    have hsign : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ x = ε * u0 ^ 2 ∧ y = ε * v0 ^ 2 := by
      rcases hu0 with hx | hx <;> rcases hv0 with hy | hy
      · exact ⟨1, Or.inl rfl, by rw [hx, one_mul], by rw [hy, one_mul]⟩
      · have h0 : u0 * v0 = 0 := by
          rw [hx, hy] at hxyz
          nlinarith [sq_nonneg z, sq_nonneg (u0 * v0)]
        rcases mul_eq_zero.mp h0 with h | h
        · exact ⟨-1, Or.inr rfl, by rw [hx, h]; ring, by rw [hy]; ring⟩
        · exact ⟨1, Or.inl rfl, by rw [hx]; ring, by rw [hy, h]; ring⟩
      · have h0 : u0 * v0 = 0 := by
          rw [hx, hy] at hxyz
          nlinarith [sq_nonneg z, sq_nonneg (u0 * v0)]
        rcases mul_eq_zero.mp h0 with h | h
        · exact ⟨1, Or.inl rfl, by rw [hx, h]; ring, by rw [hy]; ring⟩
        · exact ⟨-1, Or.inr rfl, by rw [hx]; ring, by rw [hy, h]; ring⟩
      · exact ⟨-1, Or.inr rfl, by rw [hx]; ring, by rw [hy]; ring⟩
    obtain ⟨ε, hε, hx, hy⟩ := hsign
    have hz2 : z ^ 2 = (u0 * v0) ^ 2 := by
      rw [← hxyz, hx, hy]
      rcases hε with rfl | rfl <;> ring
    have hcuv : IsCoprime u0 v0 := by
      rw [hx, hy] at hcop
      have h1 := hcop.of_mul_left_right
      have h2 := h1.symm.of_mul_left_right
      exact (IsCoprime.pow_iff (by norm_num) (by norm_num)).mp h2.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz2 with hz | hz
    · exact ⟨ε, u0, v0, hε, hcuv, hx, hy, hz⟩
    · refine ⟨ε, -u0, v0, hε, hcuv.neg_left, by rw [hx]; ring, hy, by rw [hz]; ring⟩
  · intro ε u v hε huv
    refine ⟨by rcases hε with rfl | rfl <;> ring, fun d h1 h2 _ => ?_⟩
    have hu : d ∣ u ^ 2 := by
      have := h1.mul_left ε
      rcases hε with rfl | rfl
      · simpa using this
      · simpa using this
    have hv : d ∣ v ^ 2 := by
      have := h2.mul_left ε
      rcases hε with rfl | rfl
      · simpa using this
      · simpa using this
    exact ((IsCoprime.pow_iff (by norm_num) (by norm_num)).mpr huv).isUnit_of_dvd' hu hv
  · intro ε u v ε' u' v' hε hε' hc hc' h1 h2 h3
    have hεeq : ε = ε' := by
      rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl
      · rfl
      · exfalso
        have hu : u = 0 := by nlinarith [sq_nonneg u, sq_nonneg u']
        have hv : v = 0 := by nlinarith [sq_nonneg v, sq_nonneg v']
        subst hu hv
        exact not_isCoprime_zero_zero hc
      · exfalso
        have hu : u = 0 := by nlinarith [sq_nonneg u, sq_nonneg u']
        have hv : v = 0 := by nlinarith [sq_nonneg v, sq_nonneg v']
        subst hu hv
        exact not_isCoprime_zero_zero hc
      · rfl
    subst hεeq
    have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
    have hu2 : u ^ 2 = u' ^ 2 := mul_left_cancel₀ hε0 h1
    have hv2 : v ^ 2 = v' ^ 2 := mul_left_cancel₀ hε0 h2
    refine ⟨rfl, ?_⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hu2 with hu | hu <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hv2 with hv | hv
    · exact Or.inl ⟨hu.symm, hv.symm⟩
    · have h0 : u' * v' = 0 := by rw [hu, hv] at h3; nlinarith [h3]
      rcases mul_eq_zero.mp h0 with h | h
      · right; constructor <;> [linarith; linarith]
      · left; constructor <;> [linarith; linarith]
    · have h0 : u' * v' = 0 := by rw [hu, hv] at h3; nlinarith [h3]
      rcases mul_eq_zero.mp h0 with h | h
      · left; constructor <;> [linarith; linarith]
      · right; constructor <;> [linarith; linarith]
    · exact Or.inr ⟨by linarith, by linarith⟩
