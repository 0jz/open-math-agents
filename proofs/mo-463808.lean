import OMAStatements.S_mo_463808
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_463808.main := by
  intro n d B C hB _ _ μ hμ
  rw [spectrum.mem_iff] at hμ ⊢
  intro hU
  apply hμ
  set M := fromBlocks (diagonal d) B C.conjTranspose (-(diagonal d).conjTranspose) with hM
  set N := fromBlocks (diagonal d) B C (-(diagonal d).conjTranspose) with hN
  let T' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := fromBlocks 0 1 (-1) 0
  let T : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := fromBlocks 0 (-1) 1 0
  have h1 : T' * T = 1 := by
    simp only [T', T, fromBlocks_multiply]; simp [← fromBlocks_one]
  have h2 : T * T' = 1 := by
    simp only [T', T, fromBlocks_multiply]; simp [← fromBlocks_one]
  have hT' : IsUnit T' := ⟨⟨T', T, h1, h2⟩, rfl⟩
  have hT : IsUnit T := ⟨⟨T, T', h2, h1⟩, rfl⟩
  have key : algebraMap ℂ _ μ - N =
      T' * (-(star (algebraMap ℂ _ (-(starRingEnd ℂ μ)) - M))) * T := by
    simp only [Algebra.algebraMap_eq_smul_one, T', T, hM, hN, star_sub, star_smul,
      Matrix.star_eq_conjTranspose, fromBlocks_conjTranspose, conjTranspose_one]
    rw [← fromBlocks_one, fromBlocks_smul, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add,
      conjTranspose_neg, hB, conjTranspose_conjTranspose, fromBlocks_smul, sub_eq_add_neg,
      fromBlocks_neg, fromBlocks_add, fromBlocks_neg, fromBlocks_multiply, fromBlocks_multiply]
    congr 1 <;> simp [smul_one_eq_diagonal]
    all_goals intro _; ring
  rw [key]
  exact (hT'.mul (hU.star.neg)).mul hT
