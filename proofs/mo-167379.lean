import OMAStatements.S_mo_167379

namespace OMA
open Submodule

section
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  [AddCommGroup F] [Module ℝ F]

lemma equiv_of_same_range_aux (f g : E →ₗ[ℝ] F) (h : f.range = g.range) :
    ∃ e : E ≃ₗ[ℝ] E, ∀ x, f (e x) = g x := by
  classical
  obtain ⟨p, hp⟩ := Submodule.exists_isCompl f.ker
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl g.ker
  have hd : Module.finrank ℝ ↥f.ker = Module.finrank ℝ ↥g.ker := by
    have hf := f.finrank_range_add_finrank_ker
    have hg := g.finrank_range_add_finrank_ker
    rw [h] at hf
    omega
  have hs (l : E →ₗ[ℝ] F) : l.rangeRestrict.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    rintro ⟨x, a, rfl⟩
    exact ⟨a, rfl⟩
  let ef := f.rangeRestrict.equivProdOfSurjectiveOfIsCompl (f.ker.projectionOnto p hp)
    (hs f) (by simp) (by simpa using hp)
  let eg := g.rangeRestrict.equivProdOfSurjectiveOfIsCompl (g.ker.projectionOnto q hq)
    (hs g) (by simp) (by simpa using hq)
  let c := LinearEquiv.prodCongr (LinearEquiv.ofEq _ _ h.symm) (LinearEquiv.ofFinrankEq _ _ hd.symm)
  refine ⟨eg.trans (c.trans ef.symm), fun x => ?_⟩
  change f (ef.symm (c (eg x))) = g x
  have h1 (y : E) : ((ef y).1 : F) = f y := by simp [ef]
  rw [← h1, ef.apply_symm_apply]
  simp [eg, c]
end

lemma matrix_row_equiv_aux {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    (M N : Matrix A B ℝ) :
    (∃ P : Matrix.GeneralLinearGroup A ℝ, (P : Matrix A A ℝ) * M = N) ↔
      span ℝ (Set.range M.row) = span ℝ (Set.range N.row) := by
  classical
  have hm : (Matrix.toLin' M.transpose).range = span ℝ (Set.range M.row) := Matrix.range_toLin' _
  have hn : (Matrix.toLin' N.transpose).range = span ℝ (Set.range N.row) := Matrix.range_toLin' _
  rw [← hm, ← hn]
  constructor
  · rintro ⟨P, rfl⟩
    rw [Matrix.transpose_mul, Matrix.toLin'_mul]
    have hP : Function.Surjective (Matrix.toLin' (↑P : Matrix A A ℝ).transpose) := by
      intro x
      refine ⟨Matrix.toLin' (↑(P⁻¹) : Matrix A A ℝ).transpose x, ?_⟩
      rw [← Matrix.toLin'_mul_apply, ← Matrix.transpose_mul]
      simp
    exact (LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hP)).symm
  · intro h
    obtain ⟨e, he⟩ := equiv_of_same_range_aux (Matrix.toLin' M.transpose) (Matrix.toLin' N.transpose) h
    let Q : Matrix.GeneralLinearGroup A ℝ := Matrix.GeneralLinearGroup.toLin.symm
      (LinearMap.GeneralLinearGroup.ofLinearEquiv e)
    have heq : Matrix.toLin' (↑Q : Matrix A A ℝ) = e.toLinearMap := by
      exact congrArg Units.val (Matrix.GeneralLinearGroup.toLin.apply_symm_apply (LinearMap.GeneralLinearGroup.ofLinearEquiv e))
    let P : Matrix.GeneralLinearGroup A ℝ :=
      ⟨(↑Q : Matrix A A ℝ).transpose, (↑(Q⁻¹) : Matrix A A ℝ).transpose,
       by rw [← Matrix.transpose_mul]; simp,
       by rw [← Matrix.transpose_mul]; simp⟩
    refine ⟨P, Matrix.transpose_injective (Matrix.toLin'.injective ?_)⟩
    rw [Matrix.transpose_mul, Matrix.toLin'_mul]
    change (Matrix.toLin' M.transpose).comp (Matrix.toLin' (↑Q : Matrix A A ℝ).transpose.transpose) = _
    rw [Matrix.transpose_transpose, heq]
    exact LinearMap.ext he
end OMA

theorem OMA.solution : type_of% @OMA.S_mo_167379.main := by
  classical
  intro m n M edge
  constructor
  · rintro ⟨P, ⟨Q, rfl⟩, h⟩
    exact ⟨((Q : Matrix (Fin m) (Fin m) ℝ) * M).row, h,
      ((OMA.matrix_row_equiv_aux M _).mp ⟨Q, rfl⟩).symm⟩
  · rintro ⟨rows, h, hspan⟩
    let N : Matrix (Fin m) (Fin n) ℝ := Matrix.of rows
    obtain ⟨P, hP⟩ := (OMA.matrix_row_equiv_aux M N).mpr hspan.symm
    exact ⟨P, P.isUnit, by rw [hP]; exact h⟩
