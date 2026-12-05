import OMAStatements.S_mo_179128

lemma OMA.archEmbed (L : Type*) [NormedField L] [CharZero L] [CompleteSpace L]
    (h : ∀ q : ℚ, ‖(q : L)‖ = ‖(q : ℝ)‖) : Nonempty (ℝ →+* L) := by
  have hi : Isometry (Rat.castHom ℝ) := by
    refine Isometry.of_dist_eq fun x y => ?_
    rw [dist_eq_norm, ← map_sub, dist_eq_norm]
    exact Rat.norm_cast_real _
  have hf : Isometry (Rat.castHom L) := by
    refine Isometry.of_dist_eq fun x y => ?_
    rw [dist_eq_norm, ← map_sub, dist_eq_norm]
    exact (h (x - y)).trans (Rat.norm_cast_real _)
  exact ⟨IsDenseInducing.extendRingHom hi.isUniformInducing Rat.denseRange_cast hf.uniformContinuous⟩

lemma OMA.quadAbs {K : Type*} [Field K] (a : AbsoluteValue K ℝ)
    (ultra : ∀ b c : K, a (b + c) ≤ max (a b) (a c)) {r : K} (hr : r ^ 2 = 3) :
    a (2 + r) ≤ 1 ∧ a (2 - r) ≤ 1 := by
  have h₂ : a (2 : K) ≤ 1 := by
    simpa only [one_add_one_eq_two, map_one, max_self] using ultra 1 1
  have h₃ : a (3 : K) ≤ 1 := by
    simpa only [show (2 : K) + 1 = 3 by norm_num] using
      (ultra 2 1).trans (max_le h₂ (by rw [map_one]))
  have hab : a r ^ 2 ≤ 1 := by rwa [← map_pow, hr]
  have hab' : a r ≤ 1 := by nlinarith [sq_nonneg (a r - 1)]
  refine ⟨(ultra 2 r).trans (max_le h₂ hab'), ?_⟩
  rw [sub_eq_add_neg]
  exact (ultra 2 (-r)).trans (max_le h₂ (by rwa [a.map_neg]))

theorem OMA.solution : type_of% @OMA.S_mo_179128.main := by
  rintro ⟨K, hK, h₀, v, hc, hrat, hp, hu, hpc, hprod⟩
  letI : NormedField K := hK
  letI : CharZero K := h₀
  letI : CompleteSpace K := hc
  obtain ⟨j⟩ := OMA.archEmbed K hrat
  let r : K := j (Real.sqrt 3)
  have hr : r ^ 2 = 3 := by
    calc
      r ^ 2 = j ((Real.sqrt 3) ^ 2) := (map_pow j _ _).symm
      _ = 3 := by rw [Real.sq_sqrt (by norm_num), map_ofNat]
  let x : K := 2 + r
  let y : K := 2 - r
  have hxy : x * y = 1 := by
    change (2 + r) * (2 - r) = 1
    linear_combination -hr
  have hx : x ≠ 0 := by
    intro hx
    simp [hx] at hxy
  have hy : y ≠ 0 := by
    intro hy
    simp [hy] at hxy
  have hboth (p : {p : ℕ // Nat.Prime p}) : v p x = 1 ∧ v p y = 1 := by
    obtain ⟨ha, hb⟩ : v p x ≤ 1 ∧ v p y ≤ 1 := OMA.quadAbs (v p) (hu p) hr
    have hm : v p x * v p y = 1 := by rw [← map_mul, hxy, map_one]
    constructor
    · exact le_antisymm ha (by simpa only [hm, mul_one] using mul_le_mul_of_nonneg_left hb ((v p).nonneg x))
    · exact le_antisymm hb (by simpa only [hm, one_mul] using mul_le_mul_of_nonneg_right ha ((v p).nonneg y))
  have hnorm (z : K) (hz : z ≠ 0) (h : ∀ p, v p z = 1) : ‖z‖ = 1 := by
    have hconst : HasProd (fun p => v p z) (1 : ℝ) := by simpa only [h] using hasProd_one
    simpa only [inv_inv, inv_one] using congrArg (fun t : ℝ => t⁻¹) ((hconst.unique (hprod z hz)).symm)
  have hadd := norm_add_le x y
  rw [hnorm x hx (fun p => (hboth p).1), hnorm y hy (fun p => (hboth p).2)] at hadd
  have hs : x + y = 4 := by
    change (2 + r) + (2 - r) = 4
    ring
  rw [hs] at hadd
  have h₄ := hrat 4
  norm_num at h₄
  linarith