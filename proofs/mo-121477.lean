import OMAStatements.S_mo_121477
import Mathlib
open Matrix MeasureTheory
open scoped Matrix
open OMA.S_mo_121477

private lemma mulq (A H : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) :
    x ⬝ᵥ ((Aᵀ * H * A) *ᵥ x) = (A *ᵥ x) ⬝ᵥ (H *ᵥ (A *ᵥ x)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec, dotProduct_comm]

private lemma testA (H A : Matrix (Fin 2) (Fin 2) ℝ) (hH : H.PosDef) :
    (A.mulVec '' ellipse 1 ⊆ ellipse H) ↔ (1 - Aᵀ * H * A).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have hh : (1 - Aᵀ * H * A).IsHermitian := by
    apply Matrix.isHermitian_one.sub
    simpa using Matrix.isHermitian_conjTranspose_mul_mul A hH.isHermitian
  constructor
  · intro h
    refine ⟨hh, ?_⟩
    intro x
    by_cases hx : x = 0
    · simp [hx]
    have hp : 0 < x ⬝ᵥ x := by
      simp only [dotProduct, Fin.sum_univ_two]
      by_contra! hn
      apply hx
      ext i
      fin_cases i <;> simp <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    let r : ℝ := Real.sqrt (x ⬝ᵥ x)
    have hr : 0 < r := Real.sqrt_pos.2 hp
    have hr2 : r * r = x ⬝ᵥ x := Real.mul_self_sqrt hp.le
    have hs : r⁻¹ • x ∈ ellipse 1 := by
      simp only [ellipse, Set.mem_ofPred_eq, one_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      rw [← hr2]
      field_simp <;> norm_num
    have hz : A *ᵥ (r⁻¹ • x) ∈ ellipse H := h ⟨_, hs, rfl⟩
    change (A *ᵥ (r⁻¹ • x)) ⬝ᵥ (H *ᵥ (A *ᵥ (r⁻¹ • x))) ≤ 1 at hz
    simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at hz
    simp only [Matrix.sub_mulVec, one_mulVec, dotProduct_sub, mulq, star_trivial, sub_nonneg]
    rw [← hr2]
    field_simp at hz
    nlinarith
  · rintro ⟨_, h⟩ x ⟨y, hy, rfl⟩
    have hy' : y ⬝ᵥ y ≤ 1 := by simpa [ellipse] using hy
    have hz := h y
    simp only [Matrix.sub_mulVec, one_mulVec, dotProduct_sub, mulq, star_trivial] at hz
    change (A *ᵥ y) ⬝ᵥ (H *ᵥ (A *ᵥ y)) ≤ 1
    linarith

open scoped MatrixOrder
private lemma factor (H : Matrix (Fin 2) (Fin 2) ℝ) (hH : H.PosDef) : ∃ B, Bᵀ * B = H := by
  let B := CFC.sqrt H
  have h0 : 0 ≤ H := hH.posSemidef.nonneg
  have h1 : B * B = H := by
    first | exact CFC.sqrt_mul_sqrt_self H h0 | exact CFC.sqrt_mul_sqrt_self H | exact CFC.sqrt_mul_sqrt H h0 | simpa [B, pow_two] using CFC.sq_sqrt H h0
  have hh : IsSelfAdjoint B := (CFC.sqrt_nonneg H).isSelfAdjoint
  refine ⟨B, ?_⟩
  have ht : Bᵀ = B := by simpa [IsSelfAdjoint, Matrix.star_eq_conjTranspose] using hh
  rw [ht, h1]

private lemma testB (H : Matrix (Fin 2) (Fin 2) ℝ) (hH : H.PosDef) :
    volume (ellipse H) = ENNReal.ofReal (Real.sqrt H.det)⁻¹ * volume (ellipse 1) := by
  obtain ⟨B, hB⟩ := factor H hH
  have hd : B.det * B.det = H.det := by simpa using congrArg Matrix.det hB
  have hn : B.det ≠ 0 := by intro e; simp [e] at hd; linarith [hH.det_pos]
  have hs : ellipse H = B.mulVecLin ⁻¹' ellipse 1 := by
    ext x
    change (x ⬝ᵥ (H *ᵥ x) ≤ 1) ↔ _
    rw [← hB, ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec]
    simp [ellipse]
  have hdet : LinearMap.det B.mulVecLin = B.det := by
    change LinearMap.det (Matrix.toLin' B) = B.det
    simp
  rw [hs, MeasureTheory.Measure.addHaar_preimage_linearMap, hdet, ← hd, Real.sqrt_mul_self_eq_abs, abs_inv]
  · rwa [hdet]

theorem OMA.solution : type_of% @OMA.S_mo_121477.main := by
  intro H hH
  exact ⟨fun A => testA H A hH, testB H hH⟩
