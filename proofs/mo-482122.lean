import OMAStatements.S_mo_482122
import Mathlib

open OMA.S_mo_482122 Matrix

private lemma zz {z : ℂ} (hz : ‖z‖ = 1) : z * star z = 1 := by
  rw [Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, hz]
  norm_num

private lemma us {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {z : ℂ}
    (hA : A ∈ Matrix.unitaryGroup (Fin n) ℂ) (hz : ‖z‖ = 1) :
    z • A ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  have h := zz hz
  have h' : star z * z = 1 := by rw [mul_comm, h]
  change star A * A = 1 ∧ A * star A = 1 at hA
  change star (z • A) * (z • A) = 1 ∧ (z • A) * star (z • A) = 1
  constructor
  · simp only [star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [h, hA.1, one_smul]
  · simp only [star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [h', hA.2, one_smul]

theorem OMA.solution : type_of% @OMA.S_mo_482122.main := by
  intro n hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w z hw hz
    exact us hw.1 (by simpa using hz)
  · intro w v z t
    simp only [ψ, star_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  · intro U hU
    have hdet : ‖U.det‖ = 1 := by
      have hd := Matrix.det_of_mem_unitary hU
      have hh := congrArg norm hd.2
      change ‖U.det * star U.det‖ = ‖(1 : ℂ)‖ at hh
      rw [norm_mul, norm_star, norm_one] at hh
      nlinarith [norm_nonneg U.det]
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (U.det⁻¹) (show 0 < n by omega)
    have hzn : ‖z‖ = 1 := by
      have hpow : ‖z‖ ^ n = 1 := by
        rw [← norm_pow, hz, norm_inv, hdet]
        norm_num
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega : n ≠ 0)).mp hpow
    refine ⟨z • U, z, ⟨?_, ?_⟩, hzn, ?_⟩
    · exact us hU hzn
    · have hne : U.det ≠ 0 := by
        intro e
        rw [e] at hdet
        norm_num at hdet
      simp [Matrix.det_smul, hz, hne]
    · have h' : star z * z = 1 := by rw [mul_comm, zz hzn]
      simp only [ψ, smul_smul, h', one_smul]
  · intro w z hw hz
    constructor
    · intro he
      have h : w = z • 1 := by
        rw [← he]
        simp only [ψ, smul_smul, zz hz, one_smul]
      refine ⟨?_, h⟩
      simpa [h, Matrix.det_smul] using hw.2
    · rintro ⟨_, rfl⟩
      have h' : star z * z = 1 := by rw [mul_comm, zz hz]
      simp only [ψ, smul_smul, h', one_smul]
