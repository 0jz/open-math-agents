import OMAStatements.S_mo_167379
import Mathlib

open Matrix

private lemma span_mul_le {m n : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) (M : Matrix (Fin m) (Fin n) ℝ) :
    Submodule.span ℝ (Set.range (P * M).row) ≤ Submodule.span ℝ (Set.range M.row) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  have h : (P * M).row i = ∑ k, P i k • M.row k := by
    ext j
    simp [Matrix.mul_apply, Matrix.row, Finset.sum_apply]
  rw [h]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k,rfl⟩)

private lemma split_map {V W : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] (f : V →ₗ[ℝ] W) : ∃ e : V ≃ₗ[ℝ] LinearMap.range f × LinearMap.ker f, ∀ x, (e x).1.val = f x := by
  obtain ⟨C,hC⟩ := (LinearMap.ker f).exists_isCompl
  have hs : Function.Surjective f.rangeRestrict := by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩
  let p := (LinearMap.ker f).projectionOnto C hC
  have hp : LinearMap.range p = ⊤ := by simp [p]
  have hc : IsCompl f.rangeRestrict.ker p.ker := by simpa [p] using hC
  let e := LinearMap.equivProdOfSurjectiveOfIsCompl f.rangeRestrict p (LinearMap.range_eq_top.mpr hs) hp hc
  exact ⟨e,fun x => rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_167379.main := by
  classical
  intro m n M edge
  constructor
  · rintro ⟨_, ⟨P,rfl⟩, h⟩
    refine ⟨(P.val * M).row, h, le_antisymm (span_mul_le _ _) ?_⟩
    have hh := span_mul_le (P⁻¹.val) (P.val * M)
    simpa [← Matrix.mul_assoc] using hh
  · rintro ⟨R,hR,h⟩
    let f := M.transpose.mulVecLin
    let g := (Matrix.transpose (R : Matrix (Fin m) (Fin n) ℝ)).mulVecLin
    have hr : LinearMap.range g = LinearMap.range f := by dsimp only [f,g]; rw [Matrix.range_mulVecLin,Matrix.range_mulVecLin]; exact h
    obtain ⟨a,ha⟩ := split_map f
    obtain ⟨b,hb⟩ := split_map g
    have hk : Module.finrank ℝ (LinearMap.ker g) = Module.finrank ℝ (LinearMap.ker f) := by
      have h1 := f.finrank_range_add_finrank_ker
      have h2 := g.finrank_range_add_finrank_ker
      rw [hr] at h2
      omega
    let E := b.trans (((LinearEquiv.ofEq _ _ hr).prodCongr (LinearEquiv.ofFinrankEq _ _ hk)).trans a.symm)
    have he (x) : f (E x) = g x := by rw [← ha, ← hb]; simp [E]
    let A := LinearMap.toMatrix' E.toLinearMap
    have hu : IsUnit A := by
      refine ⟨⟨A, LinearMap.toMatrix' E.symm.toLinearMap, ?_, ?_⟩,rfl⟩ <;> simp [A, ← LinearMap.toMatrix'_comp]
    have heq : M.transpose * A = Matrix.transpose R := by
      apply Matrix.toLin'.injective
      apply LinearMap.ext
      intro x
      rw [Matrix.toLin'_mul]
      simp [A]
      exact he x
    refine ⟨A.transpose, ?_, ?_⟩
    · simpa using hu
    · have hh := congrArg Matrix.transpose heq
      rw [Matrix.transpose_mul, Matrix.transpose_transpose] at hh
      have hRM : A.transpose * M = R := hh
      rw [hRM]
      exact hR
