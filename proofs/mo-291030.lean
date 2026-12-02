import OMAStatements.S_mo_291030

open MvPolynomial OMA.S_mo_291030

private lemma eval_normForm {d n p : ℕ} (hp : Even p)
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (v : Fin d → ℝ) :
    eval v (normForm p A) = ∑ i : Fin n, |A v i| ^ p := by
  simp only [normForm, map_sum, map_pow, map_mul, eval_C, eval_X]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hp.pow_abs]
  congr 1
  have hv : v = ∑ j : Fin d, v j • Pi.single j (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  calc ∑ j : Fin d, A (Pi.single j 1) i * v j
      = ∑ j : Fin d, (v j • A (Pi.single j 1)) i := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [mul_comm]
    _ = (∑ j : Fin d, v j • A (Pi.single j 1)) i := by simp
    _ = (A (∑ j : Fin d, v j • Pi.single j 1)) i := by simp [map_sum, map_smul]
    _ = A v i := by rw [← hv]

theorem OMA.solution : type_of% @OMA.S_mo_291030.main := by
  intro d n p _ hp A B hA hB
  let eA : (Fin d → ℝ) ≃ₗ[ℝ] LinearMap.range A := LinearEquiv.ofInjective A hA
  let eB : (Fin d → ℝ) ≃ₗ[ℝ] LinearMap.range B := LinearEquiv.ofInjective B hB
  constructor
  · rintro ⟨e, he⟩
    let T : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) := (eA.trans e).trans eB.symm
    refine ⟨T, ?_⟩
    refine MvPolynomial.funext fun v => ?_
    rw [eval_normForm hp A v, eval_normForm hp (B.comp T.toLinearMap) v]
    have hBT : B (T v) = (e (eA v) : Fin n → ℝ) := by
      have h1 : (eB (T v) : Fin n → ℝ) = B (T v) := rfl
      have h2 : eB (T v) = e (eA v) := by
        simp [T]
      rw [← h1, h2]
    have hAe : (eA v : Fin n → ℝ) = A v := rfl
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hBT]
    rw [he (eA v), hAe]
  · rintro ⟨T, hpoly⟩
    let e : LinearMap.range A ≃ₗ[ℝ] LinearMap.range B := (eA.symm.trans T).trans eB
    refine ⟨e, fun x => ?_⟩
    set v : Fin d → ℝ := eA.symm x
    have hv : (x : Fin n → ℝ) = A v := by
      have : eA v = x := eA.apply_symm_apply x
      rw [← this]
      rfl
    have hev : (e x : Fin n → ℝ) = B (T v) := by
      have : e x = eB (T v) := by simp [e, v]
      rw [this]
      rfl
    have heval := congr_arg (MvPolynomial.eval v) hpoly
    rw [eval_normForm hp A v, eval_normForm hp (B.comp T.toLinearMap) v] at heval
    simpa [hv, hev] using heval.symm
