import OMAStatements.S_mo_132400
import Mathlib.RingTheory.Henselian
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

open scoped BigOperators
open Polynomial Matrix

namespace OMA.S_mo_132400

lemma simple_root {K : Type*} [Field K] {n : ℕ} (a : Fin n → K)
    (ha : Function.Injective a) (i : Fin n) :
    let p := ∏ j : Fin n, (X - C (a j))
    p.IsRoot (a i) ∧ p.derivative.eval (a i) ≠ 0 := by
  classical
  dsimp only
  rw [← Finset.mul_prod_erase Finset.univ (fun j => X - C (a j)) (Finset.mem_univ i)]
  constructor
  · simp [Polynomial.IsRoot]
  · rw [derivative_mul]
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero,
      derivative_sub, derivative_X, derivative_C, sub_zero, one_mul, eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j hj =>
      sub_ne_zero.mpr (fun h => (Finset.ne_of_mem_erase hj) (ha h).symm)

lemma lift_root {R : Type*} [CommRing R] [IsLocalRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] (p : Polynomial R) (hp : p.Monic)
    (a : IsLocalRing.ResidueField R) (ha : (p.map (IsLocalRing.residue R)).IsRoot a)
    (hd : (p.map (IsLocalRing.residue R)).derivative.eval a ≠ 0) :
    ∃ r : R, p.IsRoot r ∧ IsLocalRing.residue R r = a := by
  obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective (R := R) a
  have hEval (q : Polynomial R) :
      (q.map (IsLocalRing.residue R)).eval (IsLocalRing.residue R b) =
        IsLocalRing.residue R (q.eval b) := by
    rw [eval_map, eval₂_at_apply]
  rw [Polynomial.IsRoot, hEval] at ha
  rw [derivative_map, hEval] at hd
  obtain ⟨r, hr, hb⟩ := HenselianRing.is_henselian (I := IsLocalRing.maximalIdeal R)
    p hp b (Ideal.Quotient.eq_zero_iff_mem.mp ha) (isUnit_iff_ne_zero.mpr hd)
  refine ⟨r, hr, ?_⟩
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hb

lemma lift_eigen {R K : Type*} [CommRing R] [Field K] (f : R →+* K)
    {n : ℕ} (M : Matrix (Fin n) (Fin n) R) {b : R}
    (hb : M.charpoly.IsRoot b) (hd : (M.charpoly.map f).derivative.eval (f b) ≠ 0)
    (hv : Module.End.HasEigenvalue (Matrix.toLin' (M.map f)) (f b)) :
    ∃ v : Fin n → R, M.mulVec v = b • v ∧ (f ∘ v) ≠ 0 := by
  obtain ⟨q, hfac⟩ := Polynomial.dvd_iff_isRoot.mpr hb
  have hm : M.charpoly.map f = (X - C (f b)) * q.map f := by simp [hfac]
  have hq : (q.map f).eval (f b) ≠ 0 := by
    rw [hm, derivative_mul] at hd
    simpa using hd
  let B := aeval M q
  have hB : (M - algebraMap R (Matrix (Fin n) (Fin n) R) b) * B = 0 := by
    have h := congrArg (aeval M) hfac
    simpa only [B, Matrix.aeval_self_charpoly, map_mul, map_sub, aeval_X, aeval_C] using h.symm
  have hMap : B.map f = aeval (M.map f) (q.map f) := by
    change f.mapMatrix (aeval M q) = aeval (f.mapMatrix M) (q.map f)
    apply Polynomial.map_aeval_eq_aeval_map
    ext1 x
    ext i j
    by_cases h : i = j <;> simp [RingHom.mapMatrix_apply, Matrix.algebraMap_matrix_apply, h]
  obtain ⟨w, hw⟩ := hv.exists_hasEigenvector
  have hBne : B.map f ≠ 0 := by
    intro hz
    have hh := Module.End.aeval_apply_of_hasEigenvector (p := q.map f) hw
    have ht : aeval ((M.map f).toLin') (q.map f) = Matrix.toLin' (B.map f) := by
      rw [hMap]
      exact Polynomial.aeval_algHom_apply Matrix.toLinAlgEquiv' (M.map f) (q.map f)
    rw [ht, hz] at hh
    exact (smul_ne_zero hq (Module.End.hasEigenvector_iff.mp hw).2) (by simpa using hh.symm)
  obtain ⟨i, j, hij⟩ : ∃ i j, f (B i j) ≠ 0 := by
    by_contra! h
    exact hBne (Matrix.ext h)
  refine ⟨B.col j, ?_, ?_⟩
  · have h := congrArg (fun N : Matrix (Fin n) (Fin n) R => N.col j) hB
    change (M - algebraMap R (Matrix (Fin n) (Fin n) R) b).mulVec (B.col j) = 0 at h
    have hscalar : algebraMap R (Matrix (Fin n) (Fin n) R) b = diagonal (fun _ => b) := by
      ext i k
      simp [Matrix.algebraMap_matrix_apply, Matrix.diagonal_apply]
    rw [Matrix.sub_mulVec, hscalar, Matrix.diagonal_const_mulVec] at h
    exact sub_eq_zero.mp h
  · intro h
    exact hij (congrFun h i)

lemma triangular_of_simple {R : Type*} [CommRing R] [IsLocalRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] {n : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n) R) (a : Fin n → IsLocalRing.ResidueField R)
    (ha : Function.Injective a)
    (hf : (M.val.map (IsLocalRing.residue R)).charpoly = ∏ i, (X - C (a i))) :
    Triangularizable M := by
  classical
  let f := IsLocalRing.residue R
  let N := M.val
  let L : Module.End (IsLocalRing.ResidueField R) (Fin n → IsLocalRing.ResidueField R) :=
    (N.map f).toLin'
  have hchar : N.charpoly.map f = ∏ i, (X - C (a i)) := by
    rw [← Matrix.charpoly_map]
    exact hf
  have hroot (i : Fin n) : (N.charpoly.map f).IsRoot (a i) ∧
      (N.charpoly.map f).derivative.eval (a i) ≠ 0 := by
    rw [hchar]
    exact simple_root a ha i
  have hlift (i : Fin n) : ∃ b : R, N.charpoly.IsRoot b ∧ f b = a i :=
    lift_root N.charpoly N.charpoly_monic (a i) (hroot i).1 (hroot i).2
  choose b hb hab using hlift
  have hv (i : Fin n) : ∃ v : Fin n → R, N.mulVec v = b i • v ∧ (f ∘ v) ≠ 0 := by
    apply lift_eigen f N (hb i)
    · rw [hab i]
      exact (hroot i).2
    · change L.HasEigenvalue (f (b i))
      apply (Module.End.hasEigenvalue_iff_isRoot_charpoly L (f (b i))).mpr
      rw [show L.charpoly = (N.map f).charpoly by exact Matrix.charpoly_toLin' _,
        Matrix.charpoly_map, hab i]
      exact (hroot i).1
  choose v hv hne using hv
  let Q : Matrix (Fin n) (Fin n) R := Matrix.of fun i j => v j i
  have he (j : Fin n) : L.HasEigenvector (a j) ((Q.map f).col j) := by
    refine Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr ?_, hne j⟩
    funext i
    change ((N.map f).mulVec (f ∘ v j)) i = a j * f (v j i)
    rw [← f.map_mulVec, hv j, ← hab j]
    exact f.map_mul _ _
  have hQbar : IsUnit (Q.map f) := Matrix.linearIndependent_cols_iff_isUnit.mp
    (L.eigenvectors_linearIndependent' a ha (Q.map f).col he)
  have hQ : IsUnit Q.det := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    change f Q.det ≠ 0
    rw [f.map_det]
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hQbar)
  have hD : N * Q = Q * diagonal b := by
    ext i j
    rw [Matrix.mul_diagonal]
    change (N.mulVec (v j)) i = v j i * b j
    rw [hv j]
    exact mul_comm _ _
  let U : Matrix.GeneralLinearGroup (Fin n) R := Q.nonsingInvUnit hQ
  have hleft : (↑U⁻¹ : Matrix (Fin n) (Fin n) R) * Q = 1 :=
    congrArg (fun V : Matrix.GeneralLinearGroup (Fin n) R => V.val) (inv_mul_cancel U)
  have hconj : (↑(U⁻¹ * M * U) : Matrix (Fin n) (Fin n) R) = diagonal b := by
    change ((↑U⁻¹ : Matrix (Fin n) (Fin n) R) * N) * Q = diagonal b
    rw [mul_assoc, hD, ← mul_assoc, hleft, one_mul]
  refine ⟨U⁻¹, ?_⟩
  rw [inv_inv, hconj]
  intro i j hij
  exact Matrix.diagonal_apply_ne b (ne_of_gt hij)

end OMA.S_mo_132400

theorem OMA.solution : type_of% @OMA.S_mo_132400.main := by
  intro p hp E hE hPE hfin A hA hred hnoeth hloc hcomp halg n M htri hs
  obtain ⟨a, ha, hf⟩ := hs
  exact OMA.S_mo_132400.triangular_of_simple M a ha hf
