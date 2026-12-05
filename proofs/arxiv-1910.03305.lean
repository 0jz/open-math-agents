import OMAStatements.S_arxiv_1910_03305
import Mathlib

open MvPolynomial OMA.S_arxiv_1910_03305

theorem OMA.aux_minors_1910 {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℂ) :
    (∃ β : Fin k → ℂ, β ≠ 0 ∧ M.mulVec β = 0) ↔
      ∀ rows : Fin k ↪ Fin m, (M.submatrix rows id).det = 0 := by
  constructor
  · rintro ⟨β, hβ, h⟩ rows
    refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨β, hβ, ?_⟩
    funext i
    exact congrFun h (rows i)
  · intro h
    by_contra hne
    have hinj : Function.Injective M.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro β hβ
      by_contra h0
      exact hne ⟨β, h0, hβ⟩
    have hrank : M.rank = k := by
      rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj]
      simp
    have hspan : Module.finrank ℂ (Submodule.span ℂ (Set.range M.row)) = k := by
      rw [← Matrix.rank_eq_finrank_span_row, hrank]
    have key := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range M.row)
    rw [hspan] at key
    obtain ⟨f, hfmem, -, hfli⟩ := key
    choose r hr using hfmem
    have hrinj : Function.Injective r := by
      intro i j hij
      apply hfli.injective
      rw [← hr i, ← hr j, hij]
    have hdet := h ⟨r, hrinj⟩
    have hrow : (M.submatrix r id).row = f := by
      funext i
      rw [← hr i]
      rfl
    have hunit : IsUnit (M.submatrix r id) :=
      Matrix.linearIndependent_rows_iff_isUnit.1 (by rw [hrow]; exact hfli)
    exact ((Matrix.isUnit_iff_isUnit_det _).1 hunit).ne_zero hdet

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_03305.main := by
  intro m n k a
  have hfit : fittingConfigurations (m := m) a = zeroLocus ℂ (minorIdeal (m := m) a) := by
    ext x
    rw [minorIdeal, zeroLocus_span]
    show (∃ β : Fin k → ℂ, β ≠ 0 ∧ ((monomialMatrix a).map (aeval x)).mulVec β = 0) ↔
      ∀ p ∈ Set.range (fun rows : Fin k ↪ Fin m =>
        ((monomialMatrix (m := m) a).submatrix rows id).det), aeval x p = 0
    rw [OMA.aux_minors_1910, Set.forall_mem_range]
    refine forall_congr' fun rows => ?_
    have hdet : aeval x ((monomialMatrix (m := m) a).submatrix rows id).det =
        (((monomialMatrix (m := m) a).submatrix rows id).map (aeval x)).det :=
      AlgHom.map_det (aeval x) _
    rw [hdet, Matrix.submatrix_map]
  rw [hfit]
  exact le_antisymm (zeroLocus_anti_mono (le_vanishingIdeal_zeroLocus _))
    (zeroLocus_vanishingIdeal_le _)
