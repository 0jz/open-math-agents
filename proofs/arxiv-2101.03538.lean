import OMAStatements.S_arxiv_2101_03538

/-!
# Disproof of `arxiv-2101.03538` (Looping bases for the generalized singular Hecke algebra)

Disproves `OMA.S_arxiv_2101_03538.main` at `q = 1`, `n = 2`, `d = 1`, `prime = false`.
We construct a 2-dimensional complex algebra representation `rep : Hecke 1 2 →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ`
sending both loop generators `t, t⁻¹` to the swap matrix `T = !![0, 1; 1, 0]`, both braid generators
`g, g⁻¹` to `1`, and the singular generator `p` to the rank-1 projection `P = !![1, 0; 0, 0]`.
Since `T^2 = 1`, `T * 1 * T * P = P = P * T * 1 * T`, so all `Relations 1 2` hold.
Every degree-1 type-A word maps to `P`, whose second column is zero, and left multiplication by any
matrix preserves the subspace of matrices with zero second column; hence every element of
`Submodule.span ℂ (candidates 1 2 1 false)` maps to a matrix with `(0, 1)` entry `0`.
In contrast, `p * t ∈ component 1 2 1` maps to `P * T = !![0, 1; 0, 0]`, whose `(0, 1)` entry is `1`.
-/

namespace OMA.D_arxiv_2101_03538

open OMA.S_arxiv_2101_03538

private def Tmat : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
private def Pmat : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]

private lemma Tmat_mul_Tmat : Tmat * Tmat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Tmat, Matrix.mul_apply, Fin.sum_univ_two]

private lemma Pmat_mul_Tmat_01 : (Pmat * Tmat) 0 1 = 1 := by
  simp [Pmat, Tmat, Matrix.mul_apply, Fin.sum_univ_two]

private def genMap : Generator 2 → Matrix (Fin 2) (Fin 2) ℂ
  | .loop _ => Tmat
  | .crossing (.braid _ _) => 1
  | .crossing (.singular _) => Pmat

private noncomputable def freeHom : Free 2 →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  FreeAlgebra.lift ℂ genMap

private lemma freeHom_rel (x y : Free 2) (h : Relations 1 2 x y) :
    freeHom x = freeHom y := by
  cases h with
  | tInv b =>
    simp [freeHom, t, genMap, Tmat_mul_Tmat]
  | gInv i b =>
    simp [freeHom, g, genMap]
  | gFar i j hfar =>
    have hi := i.isLt; have hj := j.isLt
    unfold farApart at hfar; omega
  | braid i j hadj =>
    have hi := i.isLt; have hj := j.isLt
    unfold adjacent at hadj; omega
  | pFar i j hfar =>
    have hi := i.isLt; have hj := j.isLt
    unfold farApart at hfar; omega
  | gPFar i j hfar =>
    have hi := i.isLt; have hj := j.isLt
    unfold farApart at hfar; omega
  | gPSame i =>
    simp [freeHom, g, p, genMap]
  | mixed i j hadj =>
    have hi := i.isLt; have hj := j.isLt
    unfold adjacent at hadj; omega
  | tGFar i hi =>
    have hlt := i.isLt; omega
  | tPFar i hi =>
    have hlt := i.isLt; omega
  | tBraid i _ =>
    simp [freeHom, t, g, genMap]
  | tMixed i _ =>
    simp only [freeHom, t, g, p, map_mul, FreeAlgebra.lift_ι_apply, genMap, mul_one]
    rw [Tmat_mul_Tmat, one_mul, mul_assoc, Tmat_mul_Tmat, mul_one]
  | quadratic i =>
    simp [freeHom, g, genMap]

private noncomputable def rep : Hecke 1 2 →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  RingQuot.liftAlgHom ℂ ⟨freeHom, freeHom_rel⟩

private lemma rep_word (w : List (Generator 2)) :
    rep (word 1 w) = (w.map genMap).prod := by
  unfold word
  induction w with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, ih]
    congr 1
    dsimp only [rep]
    rw [RingQuot.liftAlgHom_mkAlgHom_apply]
    exact FreeAlgebra.lift_ι_apply genMap x

private def colZero : Submodule ℂ (Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := {M | M 0 1 = 0 ∧ M 1 1 = 0}
  add_mem' {A B} hA hB := ⟨by simp [hA.1, hB.1], by simp [hA.2, hB.2]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' c {A} hA := ⟨by simp [hA.1], by simp [hA.2]⟩

private lemma left_mul_colZero (B M : Matrix (Fin 2) (Fin 2) ℂ) (hM : M ∈ colZero) :
    B * M ∈ colZero := by
  exact ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two, hM.1, hM.2],
    by simp [Matrix.mul_apply, Fin.sum_univ_two, hM.1, hM.2]⟩

private lemma Pmat_mem_colZero : Pmat ∈ colZero := by
  exact ⟨by simp [Pmat], by simp [Pmat]⟩

private lemma rep_crossing_deg_zero (w : List (Crossing 2))
    (hw : (w.map crossingDegree).sum = 0) :
    rep (word 1 (w.map Generator.crossing)) = 1 := by
  rw [rep_word]
  induction w with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.sum_cons] at hw
    cases c with
    | braid i inv =>
      simp only [crossingDegree, zero_add] at hw
      simp only [List.map_cons, List.prod_cons, genMap, one_mul]
      exact ih hw
    | singular i =>
      simp [crossingDegree] at hw

private lemma rep_crossing_deg_one (w : List (Crossing 2))
    (hw : (w.map crossingDegree).sum = 1) :
    rep (word 1 (w.map Generator.crossing)) ∈ colZero := by
  induction w with
  | nil => simp at hw
  | cons c cs ih =>
    simp only [List.map_cons, List.sum_cons] at hw
    cases c with
    | braid i inv =>
      simp only [crossingDegree, zero_add] at hw
      have h1 : word 1 ((Crossing.braid i inv :: cs).map Generator.crossing) =
          word 1 [.crossing (.braid i inv)] * word 1 (cs.map Generator.crossing) := by
        simp [word]
      rw [h1, map_mul, rep_word]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, genMap, mul_one, one_mul]
      exact ih hw
    | singular i =>
      simp only [crossingDegree] at hw
      have hcs : (cs.map crossingDegree).sum = 0 := by omega
      have h1 : word 1 ((Crossing.singular i :: cs).map Generator.crossing) =
          word 1 [.crossing (.singular i)] * word 1 (cs.map Generator.crossing) := by
        simp [word]
      rw [h1, map_mul, rep_crossing_deg_zero cs hcs, mul_one, rep_word]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, genMap, mul_one]
      exact Pmat_mem_colZero

private theorem disproof_main : ¬ (type_of% @OMA.S_arxiv_2101_03538.main) := by
  intro hmain
  have heq := hmain 1 2 1 (by decide) false
  have htypeA : typeA 1 2 1 ≤ colZero.comap rep.toLinearMap := by
    unfold typeA
    rw [Submodule.span_le]
    rintro v ⟨w, hw, rfl⟩
    exact rep_crossing_deg_one w hw
  have hcand : Submodule.span ℂ (candidates 1 2 1 false) ≤ colZero.comap rep.toLinearMap := by
    rw [Submodule.span_le]
    rintro v ⟨ks, a, _, ha, rfl⟩
    change rep (word 1 _ * a) ∈ colZero
    rw [map_mul]
    exact left_mul_colZero _ _ (htypeA ha)
  let x : Hecke 1 2 := word 1 [.crossing (.singular ⟨0, by decide⟩), .loop false]
  have hx_comp : x ∈ component 1 2 1 := by
    unfold component
    exact Submodule.subset_span ⟨[.crossing (.singular ⟨0, by decide⟩), .loop false], rfl, rfl⟩
  rw [← heq] at hx_comp
  have hx_zero : rep x ∈ colZero := hcand hx_comp
  have hrx : rep x = Pmat * Tmat := by
    dsimp only [x]
    rw [rep_word]
    simp [genMap]
  have h01 : (Pmat * Tmat) 0 1 = 0 := by
    have := hx_zero.1
    rwa [hrx] at this
  rw [Pmat_mul_Tmat_01] at h01
  norm_num at h01

end OMA.D_arxiv_2101_03538

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2101_03538.main) :=
  OMA.D_arxiv_2101_03538.disproof_main
