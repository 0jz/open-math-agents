import OMAStatements.S_mo_422031

open OMA.S_mo_422031

theorem OMA.solution : type_of% @OMA.S_mo_422031.main := by
  intro heq
  let g : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2) :=
    ⟨!![(0 : ZMod 2), 1; 1, 0], by simp [Matrix.det_fin_two]⟩
  have hg_rhs : g ∈ {x | ∀ s ∈ Sk, x * s = s * x} := by
    intro s hs
    obtain ⟨t, ht⟩ := hs
    have ht1 : t = 1 := by
      ext
      have ht_ne : (t : ZMod 2) ≠ 0 := t.isUnit.ne_zero
      exact (by decide : ∀ z : ZMod 2, z ≠ 0 → z = 1) (t : ZMod 2) ht_ne
    have hs1 : s = 1 := by
      ext i j
      have hmat := congrFun (congrFun ht i) j
      rw [ht1] at hmat
      fin_cases i <;> fin_cases j <;> simpa [diag] using hmat
    simp [hs1]
  rw [← heq] at hg_rhs
  let p : Polynomial K := Polynomial.X ^ 2 + Polynomial.X + 1
  have hp : p.degree ≠ 0 := by
    intro h
    have h2 := congrArg (fun q : Polynomial K => q.coeff 2) (Polynomial.eq_C_of_degree_le_zero h.le)
    simp [p, Polynomial.coeff_X] at h2
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root p hp
  have hx_eq : x ^ 2 + x + 1 = 0 := by
    simpa [p] using hx
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0] at hx_eq
    norm_num at hx_eq
  have h2 : (2 : K) = 0 := by
    calc (2 : K) = 1 + 1 := one_add_one_eq_two.symm
      _ = algebraMap (ZMod 2) K (1 + 1) := by simp
      _ = algebraMap (ZMod 2) K 0 := by rfl
      _ = 0 := map_zero _
  let u : Kˣ := Units.mk0 x hx0
  have hcomm := congrFun (congrFun (hg_rhs u) 0) 1
  simp only [g, diag, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    map_zero, map_one, one_mul, mul_zero, mul_one, zero_add, add_zero] at hcomm
  have hsq : x ^ 2 = 1 := by
    have hu : (u : K) = (u⁻¹ : Kˣ) := hcomm.symm
    have hx_inv : x = x⁻¹ := hu
    calc x ^ 2 = x * x := sq x
      _ = x * x⁻¹ := by conv_rhs => rw [← hx_inv]
      _ = 1 := mul_inv_cancel₀ hx0
  have hx_zero : x = 0 := by
    calc x = (x ^ 2 + x + 1) - x ^ 2 + 1 - 2 := by ring
      _ = 0 - 1 + 1 - 0 := by rw [hx_eq, hsq, h2]
      _ = 0 := by ring
  exact hx0 hx_zero
