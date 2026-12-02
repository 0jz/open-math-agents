import OMAStatements.S_mo_325410

open Matrix OMA.S_mo_325410

theorem OMA.solution : type_of% @OMA.S_mo_325410.main := by
  intro m n e A d
  dsimp only
  set C : Matrix (Fin m) (Fin m) ℂ := Aᴴ * selected e * A + diagonal (fun i => (d i : ℂ))
  set U : Matrix (Fin n) (Fin m) ℂ := rows e A
  have hU : Aᴴ * selected e * A = Uᴴ * U := by
    ext j k
    simp only [Matrix.mul_apply, conjTranspose_apply, selected, diagonal_apply]
    have hsum : (∑ i : Fin m, (∑ i' : Fin m, star (A i' j) *
          (if i' = i then if i' ∈ Set.range e then (1 : ℂ) else 0 else 0)) * A i k) =
        ∑ i : Fin m, if i ∈ Set.range e then star (A i j) * A i k else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [mul_ite, mul_zero, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        ite_mul, zero_mul]
    rw [hsum]
    change (∑ i : Fin m, if i ∈ Set.range e then star (A i j) * A i k else 0) =
      ∑ r : Fin n, star (A (e r) j) * A (e r) k
    have himg : (∑ r : Fin n, star (A (e r) j) * A (e r) k) =
        ∑ i ∈ (Finset.univ : Finset (Fin n)).image e, star (A i j) * A i k := by
      rw [Finset.sum_image (fun r₁ _ r₂ _ h => e.injective h)]
    rw [himg, ← Finset.sum_filter]
    refine Finset.sum_congr (by ext x; simp) fun _ _ => rfl
  have hmain1 : ∀ t : ℂ, (∀ i, t ≠ (d i : ℂ)) →
      C.charpoly.eval t = (∏ i, (t - (d i : ℂ))) *
        (1 - U * diagonal (fun i => (t - (d i : ℂ))⁻¹) * Uᴴ).det := by
    intro t ht
    let Dt : Matrix (Fin m) (Fin m) ℂ := diagonal (fun i => t - (d i : ℂ))
    let Dinv : Matrix (Fin m) (Fin m) ℂ := diagonal (fun i => (t - (d i : ℂ))⁻¹)
    have hDmul : Dt * Dinv = 1 := by
      rw [diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [sub_ne_zero.mpr (ht i)]
      · simp [hij]
    have hCmat : scalar (Fin m) t - C = Dt * (1 - Dinv * Uᴴ * U) := by
      have hsc : scalar (Fin m) t - diagonal (fun i => (d i : ℂ)) = Dt := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp [Dt]
        · simp [Dt, hij]
      calc scalar (Fin m) t - C
          = (scalar (Fin m) t - diagonal (fun i => (d i : ℂ))) - Aᴴ * selected e * A := by
            simp only [C]; abel
        _ = Dt - Uᴴ * U := by rw [hsc, hU]
        _ = Dt * 1 - (Dt * Dinv) * (Uᴴ * U) := by rw [Matrix.mul_one, hDmul, Matrix.one_mul]
        _ = Dt * (1 - Dinv * Uᴴ * U) := by simp only [Matrix.mul_sub, Matrix.mul_assoc]
    have heval : C.charpoly.eval t = (scalar (Fin m) t - C).det := by
      have hmap := (Polynomial.evalRingHom t).map_det (Matrix.charmatrix C)
      have hmat : C.charmatrix.map (Polynomial.evalRingHom t) = scalar (Fin m) t - C := by
        ext i j
        by_cases hij : i = j <;> simp [Matrix.charmatrix, hij]
      rw [← hmat]
      exact hmap
    rw [heval, hCmat, det_mul, det_diagonal]
    congr 1
    have hcomm := Matrix.det_one_add_mul_comm (-(Dinv * Uᴴ)) U
    have h1 : (1 + (-(Dinv * Uᴴ)) * U) = 1 - Dinv * Uᴴ * U := by
      simp only [Matrix.neg_mul, Matrix.mul_assoc, sub_eq_add_neg]
    have h2 : (1 + U * (-(Dinv * Uᴴ))) = 1 - U * Dinv * Uᴴ := by
      simp only [Matrix.mul_neg, Matrix.mul_assoc, sub_eq_add_neg]
    rw [← h1, hcomm, h2]
  refine ⟨hmain1, ?_⟩
  intro p hp
  have hS : {t : ℂ | ∀ i, t ≠ (d i : ℂ)}.Infinite := by
    have hfin : (Set.range (fun i : Fin m => (d i : ℂ))).Finite := Set.finite_range _
    have hcompl : (Set.range (fun i : Fin m => (d i : ℂ)))ᶜ.Infinite := hfin.infinite_compl
    convert hcompl using 1
    ext t
    simp [Set.mem_range, eq_comm]
  refine Polynomial.eq_of_infinite_eval_eq p C.charpoly (hS.mono ?_)
  intro t ht
  rw [Set.mem_ofPred_eq, hp t ht, hmain1 t ht]
