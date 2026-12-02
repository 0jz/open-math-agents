import OMAStatements.S_mo_162130
import Mathlib

namespace OMA.P162130

theorem sqrtPD {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) :
    ∃ Y : Matrix (Fin n) (Fin n) ℝ, Y.PosDef ∧ Y * Y = A := by
  have hspec := hA.1.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  obtain ⟨U, hU⟩ : ∃ U : Matrix (Fin n) (Fin n) ℝ, U = hA.1.eigenvectorUnitary := ⟨_, rfl⟩
  rw [← hU] at hspec
  have hUU : star U * U = 1 := by rw [hU]; exact Unitary.coe_star_mul_self _
  have hUU' : U * star U = 1 := by rw [hU]; exact Unitary.coe_mul_star_self _
  have hu : IsUnit (star U) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_left_inverse hUU')
  have hev : ∀ i, 0 < hA.1.eigenvalues i := hA.eigenvalues_pos
  set D := Matrix.diagonal (fun i => Real.sqrt (hA.1.eigenvalues i)) with hD
  refine ⟨U * D * star U, ?_, ?_⟩
  · have := (Matrix.IsUnit.posDef_star_left_conjugate_iff (x := D) hu).mpr
      (Matrix.PosDef.diagonal fun i => Real.sqrt_pos.mpr (hev i))
    simpa using this
  · calc U * D * star U * (U * D * star U) = U * D * (star U * U) * D * star U := by
          simp only [Matrix.mul_assoc]
      _ = U * (D * D) * star U := by rw [hUU, Matrix.mul_one, Matrix.mul_assoc U D D]
      _ = U * Matrix.diagonal (RCLike.ofReal ∘ hA.1.eigenvalues) * star U := by
          rw [hD, Matrix.diagonal_mul_diagonal]
          rw [show (fun i => Real.sqrt (hA.1.eigenvalues i) * Real.sqrt (hA.1.eigenvalues i)) =
            RCLike.ofReal ∘ hA.1.eigenvalues from
            funext fun i => by simp [Real.mul_self_sqrt (hev i).le]]
      _ = A := hspec.symm

theorem eigPD {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef) :
    ∃ O ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, ∃ d : Fin n → ℝ, (∀ i, 0 < d i) ∧
      S = O.transpose * Matrix.diagonal d * O := by
  have hspec := hS.1.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  obtain ⟨U, hU⟩ : ∃ U : Matrix (Fin n) (Fin n) ℝ, U = hS.1.eigenvectorUnitary := ⟨_, rfl⟩
  rw [← hU] at hspec
  have hUU : star U * U = 1 := by rw [hU]; exact Unitary.coe_star_mul_self _
  have hst : star U = U.transpose := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  set ev := hS.1.eigenvalues with hev'
  have hevpos : ∀ i, 0 < ev i := hS.eigenvalues_pos
  obtain ⟨O0, hO0⟩ : ∃ O0 : Matrix (Fin n) (Fin n) ℝ, O0 = U.transpose := ⟨_, rfl⟩
  have hUU0 : O0 * O0.transpose = 1 := by
    rw [hO0, Matrix.transpose_transpose, ← hst]; exact hUU
  have hS0 : S = O0.transpose * Matrix.diagonal ev * O0 := by
    rw [hO0, Matrix.transpose_transpose, ← hst, hspec]
    congr 2
  have hdet : O0.det = 1 ∨ O0.det = -1 := by
    have := congrArg Matrix.det hUU0
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
    exact mul_self_eq_one_iff.mp this
  rcases hdet with h1 | h1
  · exact ⟨O0, Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨(Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mpr hUU0, h1⟩, ev, hevpos, hS0⟩
  · cases n with
    | zero => exfalso; rw [Matrix.det_isEmpty] at h1; norm_num at h1
    | succ m =>
      set J : Matrix (Fin (m+1)) (Fin (m+1)) ℝ :=
        Matrix.diagonal (Fin.cons (-1) (fun _ => 1)) with hJ
      have hJJ : J * J = 1 := by
        rw [hJ, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        congr 1; funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
      have hJt : J.transpose = J := by rw [hJ, Matrix.diagonal_transpose]
      have hJdet : J.det = -1 := by
        rw [hJ, Matrix.det_diagonal, Fin.prod_univ_succ]; simp
      have hJD : J * Matrix.diagonal ev * J = Matrix.diagonal ev := by
        rw [hJ, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        congr 1; funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
      refine ⟨J * O0, Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨(Matrix.mem_orthogonalGroup_iff (Fin (m+1)) ℝ).mpr ?_, ?_⟩, ev, hevpos, ?_⟩
      · rw [Matrix.transpose_mul, hJt]
        calc J * O0 * (O0.transpose * J) = J * (O0 * O0.transpose) * J := by
              simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hUU0, Matrix.mul_one, hJJ]
      · rw [Matrix.det_mul, hJdet, h1]; norm_num
      · rw [Matrix.transpose_mul, hJt, hS0]
        calc O0.transpose * Matrix.diagonal ev * O0
            = O0.transpose * (J * Matrix.diagonal ev * J) * O0 := by rw [hJD]
          _ = O0.transpose * J * Matrix.diagonal ev * (J * O0) := by
              simp only [Matrix.mul_assoc]

theorem innerComb {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin n))
    (O : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    inner ℝ (∑ k, O i k • v k) (∑ k, O j k • v k) = (O * Matrix.gram ℝ v * O.transpose) i j := by
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, Matrix.mul_apply,
    Matrix.gram_apply, Matrix.transpose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

end OMA.P162130

theorem OMA.solution : type_of% @OMA.S_mo_162130.main := by
  intro n a' b' ha hb
  set Ga := Matrix.gram ℝ a' with hGa
  set Gb := Matrix.gram ℝ b' with hGb
  have hGaPD : Ga.PosDef := Matrix.posDef_gram_of_linearIndependent ha
  have hGbPD : Gb.PosDef := Matrix.posDef_gram_of_linearIndependent hb
  obtain ⟨Z, hZpd, hZZ⟩ := OMA.P162130.sqrtPD Gb hGbPD
  have hZu : IsUnit Z.det := (Matrix.isUnit_iff_isUnit_det Z).mp hZpd.isUnit
  set Zi := Z⁻¹ with hZi
  have hZZi : Z * Zi = 1 := Matrix.mul_nonsing_inv Z hZu
  have hZiZ : Zi * Z = 1 := Matrix.nonsing_inv_mul Z hZu
  have hZh : Z.conjTranspose = Z := hZpd.1.eq
  have hTpd : (Z * Ga * Z).PosDef := by
    have := hGaPD.conjTranspose_mul_mul_same (B := Z)
      (Matrix.mulVec_injective_of_isUnit hZpd.isUnit)
    rwa [hZh] at this
  obtain ⟨R, hRpd, hRR⟩ := OMA.P162130.sqrtPD _ hTpd
  have hZih : Zi.conjTranspose = Zi := by
    rw [hZi, Matrix.conjTranspose_nonsing_inv, hZh]
  have hZiu : IsUnit Zi := (Matrix.isUnit_nonsing_inv_iff).mpr hZpd.isUnit
  have hSpd : (Zi * R * Zi).PosDef := by
    have := hRpd.conjTranspose_mul_mul_same (B := Zi) (Matrix.mulVec_injective_of_isUnit hZiu)
    rwa [hZih] at this
  have hSGS : Zi * R * Zi * Gb * (Zi * R * Zi) = Ga := by
    rw [← hZZ]
    calc Zi * R * Zi * (Z * Z) * (Zi * R * Zi) = Zi * R * (Zi * Z) * (Z * Zi) * R * Zi := by
          simp only [Matrix.mul_assoc]
      _ = Zi * (R * R) * Zi := by rw [hZiZ, hZZi]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = Zi * (Z * Ga * Z) * Zi := by rw [hRR]
      _ = (Zi * Z) * Ga * (Z * Zi) := by simp only [Matrix.mul_assoc]
      _ = Ga := by rw [hZiZ, hZZi, Matrix.one_mul, Matrix.mul_one]
  obtain ⟨O, hO, d, hd, hS⟩ := OMA.P162130.eigPD _ hSpd
  refine ⟨O, hO, ?_⟩
  have hOO : O * O.transpose = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp (Matrix.mem_specialOrthogonalGroup_iff.mp hO).1
  have hmat : O * Ga * O.transpose =
      Matrix.diagonal d * (O * Gb * O.transpose) * Matrix.diagonal d := by
    rw [← hSGS, hS]
    calc O * (O.transpose * Matrix.diagonal d * O * Gb * (O.transpose * Matrix.diagonal d * O))
          * O.transpose
        = (O * O.transpose) * Matrix.diagonal d * (O * Gb * O.transpose) * Matrix.diagonal d
          * (O * O.transpose) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hOO, Matrix.one_mul, Matrix.mul_one]
  have key : ∀ i j, inner ℝ (∑ k, O i k • a' k) (∑ k, O j k • a' k) =
      d i * d j * inner ℝ (∑ k, O i k • b' k) (∑ k, O j k • b' k) := by
    intro i j
    rw [OMA.P162130.innerComb, OMA.P162130.innerComb, ← hGa, ← hGb, hmat,
      Matrix.mul_diagonal, Matrix.diagonal_mul]
    ring
  have hnorm : ∀ i, ‖∑ k, O i k • a' k‖ = d i * ‖∑ k, O i k • b' k‖ := by
    intro i
    have := key i i
    rw [real_inner_self_eq_norm_mul_norm, real_inner_self_eq_norm_mul_norm] at this
    exact (mul_self_inj (norm_nonneg _) (mul_nonneg (hd i).le (norm_nonneg _))).mp
      (by rw [this]; ring)
  intro i j
  unfold InnerProductGeometry.angle
  rw [key, hnorm, hnorm]
  congr 1
  rw [show d i * ‖∑ k, O i k • b' k‖ * (d j * ‖∑ k, O j k • b' k‖) =
      (d i * d j) * (‖∑ k, O i k • b' k‖ * ‖∑ k, O j k • b' k‖) by ring]
  exact mul_div_mul_left _ _ (mul_pos (hd i) (hd j)).ne'
