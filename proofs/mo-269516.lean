import OMAStatements.S_mo_269516

open Polynomial OMA.S_mo_269516 in
theorem OMA.solution : type_of% @OMA.S_mo_269516.main := by
  set x : AdjoinRoot P := AdjoinRoot.of P X with hxdef
  set y : AdjoinRoot P := AdjoinRoot.root P with hydef
  have hy : y ^ 2 = x ^ 4 + x := by
    have h := AdjoinRoot.eval₂_root P
    simp only [P, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, eval₂_add, map_add, map_pow] at h
    rw [sub_eq_zero] at h
    exact h
  have hfac : (y - x ^ 2) * (y + x ^ 2) = x := by
    linear_combination hy
  -- the ideal equality
  have hspan : Ideal.span {y - x ^ 2} = Ideal.span {x, y} := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ rfl
      apply Ideal.sub_mem
      · exact Ideal.subset_span (by simp)
      · rw [pow_two]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · rw [Ideal.span_le]
      have hx : x ∈ Ideal.span {y - x ^ 2} := by
        have h1 : (y - x ^ 2) * (y + x ^ 2) ∈ Ideal.span {y - x ^ 2} :=
          Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
        rwa [hfac] at h1
      have hy' : y ∈ Ideal.span {y - x ^ 2} := by
        have h2 : (y - x ^ 2) + x * x ∈ Ideal.span {y - x ^ 2} :=
          Ideal.add_mem _ (Ideal.subset_span rfl) (Ideal.mul_mem_left _ _ hx)
        have e : (y - x ^ 2) + x * x = y := by ring
        rwa [e] at h2
      intro z hz
      rcases hz with h | h
      · rw [h]; exact hx
      · rw [Set.mem_singleton_iff.mp h]; exact hy'
  -- evaluation at the origin
  have hP0 : P.eval₂ (Polynomial.evalRingHom (0 : ℂ)) 0 = 0 := by
    rw [show P = X ^ 2 - C (X ^ 4 + X) from rfl, eval₂_sub, eval₂_X_pow, eval₂_C,
      coe_evalRingHom, eval_add, eval_pow, eval_X]
    simp
  let φ := AdjoinRoot.lift (Polynomial.evalRingHom (0 : ℂ)) 0 hP0
  have hker : RingHom.ker φ = Ideal.span {x, y} := by
    apply le_antisymm
    · intro z hz
      obtain ⟨F, rfl⟩ := AdjoinRoot.mk_surjective z
      obtain ⟨G, hG⟩ : X ∣ F - C (F.coeff 0) := by
        rw [Polynomial.X_dvd_iff]; simp
      obtain ⟨H, hH⟩ : X ∣ F.coeff 0 - C ((F.coeff 0).coeff 0) := by
        rw [Polynomial.X_dvd_iff]; simp
      set a := F.coeff 0 with ha
      set c := a.coeff 0 with hcdef
      clear_value a c
      have h1 : F = C a + X * G := by rw [← hG]; ring
      have h2 : a = C c + X * H := by rw [← hH]; ring
      have emk : AdjoinRoot.mk P F =
          AdjoinRoot.of P (C c) + x * AdjoinRoot.of P H + y * AdjoinRoot.mk P G := by
        rw [h1, h2]
        simp only [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X, hxdef, hydef]
      have hc : c = 0 := by
        have h0 : φ (AdjoinRoot.mk P F) = 0 := hz
        rw [emk, map_add, map_add, map_mul, map_mul] at h0
        simp [φ, AdjoinRoot.lift_of, AdjoinRoot.lift_root, hxdef, hydef] at h0
        exact h0
      rw [emk, hc, map_zero, map_zero, zero_add]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
    · rw [Ideal.span_le]
      intro z hz
      rcases hz with h | h
      · rw [h]
        show φ x = 0
        simp [φ, hxdef, AdjoinRoot.lift_of]
      · rw [Set.mem_singleton_iff.mp h]
        show φ y = 0
        simp [φ, hydef, AdjoinRoot.lift_root]
  have hprime : (Ideal.span {y - x ^ 2}).IsPrime := by
    rw [hspan, ← hker]
    exact RingHom.ker_isPrime φ
  have hne : y - x ^ 2 ≠ 0 := by
    intro h0
    have hx0 : x = 0 := by
      calc x = (y - x ^ 2) * (y + x ^ 2) := hfac.symm
        _ = 0 := by rw [h0, zero_mul]
    have hdeg : P.degree ≠ 0 := by
      have : P.degree = 2 := by
        simp only [P]
        rw [degree_X_pow_sub_C (by norm_num)]
        rfl
      rw [this]; decide
    have hinj := AdjoinRoot.of.injective_of_degree_ne_zero hdeg
    have : (X : ℂ[X]) = 0 := hinj (by rw [map_zero]; exact hx0)
    exact X_ne_zero this
  rw [map_pow, ← hxdef]
  exact ⟨(Ideal.span_singleton_prime hne).mp hprime, hspan⟩
