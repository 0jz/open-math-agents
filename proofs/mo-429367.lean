import OMAStatements.S_mo_429367

open Polynomial

private lemma prod_linear_natDegree_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ) :
    (∏ i ∈ s, (C (f i) + C (g i) * X)).natDegree ≤ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    refine (natDegree_mul_le).trans ?_
    have h1 : (C (f a) + C (g a) * X).natDegree ≤ 1 := by
      refine (natDegree_add_le _ _).trans ?_
      simp only [natDegree_C, zero_le, sup_of_le_right]
      exact (natDegree_mul_le).trans (by simp [natDegree_C, natDegree_X])
    omega

private lemma prod_linear_coeff_card {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ) :
    (∏ i ∈ s, (C (f i) + C (g i) * X)).coeff s.card = ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Finset.prod_insert ha]
    set Q := ∏ i ∈ s, (C (f i) + C (g i) * X)
    have hdeg : Q.natDegree ≤ s.card := prod_linear_natDegree_le s f g
    have hzero : Q.coeff (s.card + 1) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by omega)
    rw [add_mul, mul_assoc, coeff_add, coeff_C_mul, hzero, mul_zero, zero_add,
      coeff_C_mul, coeff_X_mul, ih]

theorem OMA.solution : type_of% @OMA.S_mo_429367.main := by
  intro n A B t h
  let M : Matrix (Fin n) (Fin n) ℝ[X] :=
    Matrix.of (fun i j => C (A t i j) + C (B i j) * X)
  let P : ℝ[X] := M.det
  have heval : ∀ u : ℝ, P.eval u = (A t + u • B).det := by
    intro u
    change Polynomial.evalRingHom u M.det = (A t + u • B).det
    rw [RingHom.map_det]
    congr 1
    ext i j
    change eval u (M i j) = (A t + u • B) i j
    simp only [M, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
      eval_add, eval_mul, eval_C, eval_X, smul_eq_mul]
    ring
  refine ⟨P, heval, ?_, ?_, ?_⟩
  · rw [coeff_zero_eq_eval_zero, heval 0, zero_smul, add_zero]
  · let D : ℝ := ∑ σ : Equiv.Perm (Fin n),
      (Equiv.Perm.sign σ : ℝ) * ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, A t (σ j) j) * B (σ i) i
    have hderivA : HasDerivAt (fun s => (A s).det) D t := by
      have hdet : (fun s => (A s).det) = fun s =>
          ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin n, A s (σ i) i := by
        ext s
        simp [Matrix.det_apply']
      rw [hdet]
      refine HasDerivAt.fun_sum fun σ _ => ?_
      refine (HasDerivAt.fun_finsetProd fun i _ => h (σ i) i).const_mul _
    have hderivP : HasDerivAt (fun u => P.eval u) D 0 := by
      have hdet : (fun u => P.eval u) = fun u =>
          ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
            ∏ i : Fin n, (A t (σ i) i + u * B (σ i) i) := by
        ext u
        rw [heval u]
        simp [Matrix.det_apply']
      rw [hdet]
      refine HasDerivAt.fun_sum fun σ _ => ?_
      refine HasDerivAt.const_mul _ ?_
      have hprod := HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (Fin n)))
        (f := fun i u => A t (σ i) i + u * B (σ i) i) (f' := fun i => B (σ i) i) (x := 0)
        (fun i _ => by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (B (σ i) i)).const_add (A t (σ i) i))
      simpa using hprod
    have h1 : P.derivative.eval 0 = D := (P.hasDerivAt 0).unique hderivP
    rw [← coeff_zero_eq_eval_zero, coeff_derivative] at h1
    simp only [Nat.cast_zero, zero_add, mul_one] at h1
    rw [h1, hderivA.deriv]
  · dsimp only [P]
    rw [Matrix.det_apply']
    simp only [finsetSum_coeff, M, Matrix.of_apply]
    have hcard : n = (Finset.univ : Finset (Fin n)).card := (Fintype.card_fin n).symm
    have hterm : ∀ σ : Equiv.Perm (Fin n),
        (((Equiv.Perm.sign σ : ℤ) : ℝ[X]) *
          ∏ i : Fin n, (C (A t (σ i) i) + C (B (σ i) i) * X)).coeff n =
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, B (σ i) i := by
      intro σ
      have hs : ((Equiv.Perm.sign σ : ℤ) : ℝ[X]) = C ((Equiv.Perm.sign σ : ℤ) : ℝ) := by simp
      rw [hs, coeff_C_mul]
      congr 1
      conv_lhs => rhs; rw [hcard]
      exact prod_linear_coeff_card Finset.univ (fun i => A t (σ i) i) (fun i => B (σ i) i)
    rw [Finset.sum_congr rfl fun σ _ => hterm σ]
    simp [Matrix.det_apply']
