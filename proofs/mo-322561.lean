import OMAStatements.S_mo_322561

open OMA.S_mo_322561
open Polynomial

private theorem quartic_in_subspace (S : Submodule ℂ (Fin 4 → ℂ))
    (hs : 1 < Module.finrank ℂ S) :
    ∃ v : Fin 4 → ℂ, v ∈ S ∧ v ≠ 0 ∧ ∑ i, v i ^ 4 = 0 := by
  classical
  obtain ⟨u, hu⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (show 0 < Module.finrank ℂ S by omega)
  obtain ⟨w, hw⟩ := exists_linearIndependent_pair_of_one_lt_finrank hs hu
  have hw' := linearIndependent_fin2.mp hw
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hw'
  have hwu : w ≠ 0 := hw'.1
  have hu' : (u : Fin 4 → ℂ) ≠ 0 := by
    intro h
    exact hu (Subtype.ext h)
  have hw'' : (w : Fin 4 → ℂ) ≠ 0 := by
    intro h
    exact hwu (Subtype.ext h)
  by_cases hz : ∑ i, (w : Fin 4 → ℂ) i ^ 4 = 0
  · exact ⟨w, w.property, hw'', hz⟩
  let a := (u : Fin 4 → ℂ)
  let b := (w : Fin 4 → ℂ)
  let p : ℂ[X] := ∑ i : Fin 4,
    (C (a i ^ 4) + C (4 * a i ^ 3 * b i) * X +
     C (6 * a i ^ 2 * b i ^ 2) * X ^ 2 +
     C (4 * a i * b i ^ 3) * X ^ 3 + C (b i ^ 4) * X ^ 4)
  have hp4 : p.coeff 4 = ∑ i, b i ^ 4 := by
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_add,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
      if_neg (show (4 : ℕ) ≠ 0 by decide), if_neg (show (4 : ℕ) ≠ 1 by decide),
      if_neg (show (4 : ℕ) ≠ 2 by decide), if_neg (show (4 : ℕ) ≠ 3 by decide),
      if_pos rfl, if_true, zero_add]
  have hpd : p.degree ≠ 0 := by
    intro he
    have hc : p.coeff 4 = 0 := Polynomial.coeff_eq_zero_of_degree_lt (by rw [he]; norm_num)
    exact hz (hp4.symm.trans hc)
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root p hpd
  refine ⟨a + t • b, S.add_mem u.property (S.smul_mem t w.property), ?_, ?_⟩
  · intro he
    apply hw'.2 (-t)
    apply Subtype.ext
    change (-t) • b = a
    calc
      (-t) • b = -(t • b) := neg_smul _ _
      _ = a := (eq_neg_of_add_eq_zero_left he).symm
  · change p.eval t = 0 at ht
    rw [← ht]
    dsimp [p]
    rw [Polynomial.eval_finsetSum]
    apply Finset.sum_congr rfl
    intro i hi
    simp [a, b, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_322561.main := by
  classical
  intro A c hc hA
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq c (n := 2) (by norm_num)
  have hr0 : r ≠ 0 := by
    intro he
    apply hc
    rw [← hr, he]
    norm_num
  let f := A.mulVecLin
  have hf (v : Fin 4 → ℂ) : f (f v) = c • v := by
    change A.mulVec (A.mulVec v) = _
    rw [Matrix.mulVec_mulVec, hA, Matrix.smul_mulVec, Matrix.one_mulVec]
  let P := Module.End.eigenspace f r
  let Q := Module.End.eigenspace f (-r)
  have htop : P ⊔ Q = ⊤ := by
    apply top_unique
    intro v hv
    have hp : f v + r • v ∈ P := by
      change _ ∈ Module.End.eigenspace f r
      rw [Module.End.mem_eigenspace_iff, map_add, map_smul, hf]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [← hr]
      ring
    have hq : r • v - f v ∈ Q := by
      change _ ∈ Module.End.eigenspace f (-r)
      rw [Module.End.mem_eigenspace_iff, map_sub, map_smul, hf]
      ext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [← hr]
      ring
    refine Submodule.mem_sup.mpr ⟨(2*r)⁻¹ • (f v + r • v),
      P.smul_mem _ hp, (2*r)⁻¹ • (r • v - f v), Q.smul_mem _ hq, ?_⟩
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    <;> ring
  have hd := Submodule.finrank_add_le_finrank_add_finrank P Q
  rw [htop, finrank_top, Module.finrank_pi] at hd
  norm_num at hd
  have hlarge : 1 < Module.finrank ℂ P ∨ 1 < Module.finrank ℂ Q := by omega
  rcases hlarge with hp | hq
  · obtain ⟨v, hv, hn, hz⟩ := quartic_in_subspace P hp
    exact ⟨v, hn, hz, r, Module.End.mem_eigenspace_iff.mp hv⟩
  · obtain ⟨v, hv, hn, hz⟩ := quartic_in_subspace Q hq
    exact ⟨v, hn, hz, -r, Module.End.mem_eigenspace_iff.mp hv⟩
