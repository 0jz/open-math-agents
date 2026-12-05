import OMAStatements.S_mo_407935
import Mathlib

open AlgebraicGeometry CategoryTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_407935.main) := by
  intro h
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI hcp : CharP (AlgebraicClosure (ZMod 2)) 2 := inferInstance
  have hchar : ringChar (AlgebraicClosure (ZMod 2)) ≠ 0 := by
    rw [ringChar.eq (AlgebraicClosure (ZMod 2)) 2]
    norm_num
  let f : (∅ : Scheme) ⟶ OMA.S_mo_407935.projectiveSpace (AlgebraicClosure (ZMod 2)) 1 :=
    Scheme.emptyTo _
  have hproj : OMA.S_mo_407935.IsProjectiveVarietyOver (AlgebraicClosure (ZMod 2))
      (∅ : Scheme) := ⟨1, f, inferInstance⟩
  obtain ⟨s, -⟩ := h (AlgebraicClosure (ZMod 2)) ∅ f hchar hproj inferInstance inferInstance
  have hx : ¬ HomogeneousIdeal.irrelevant
      (MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) (AlgebraicClosure (ZMod 2))) ≤ ⊥ := by
    intro hle
    have hmem : (MvPolynomial.X 0 : MvPolynomial (Fin (1 + 1)) (AlgebraicClosure (ZMod 2))) ∈
        HomogeneousIdeal.irrelevant
          (MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) (AlgebraicClosure (ZMod 2))) := by
      rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply]
      exact DirectSum.decompose_of_mem_ne _
        (MvPolynomial.isHomogeneous_X (AlgebraicClosure (ZMod 2)) 0) (by norm_num)
    have h0 : (MvPolynomial.X 0 : MvPolynomial (Fin (1 + 1)) (AlgebraicClosure (ZMod 2))) ∈
        (⊥ : Ideal (MvPolynomial (Fin (1 + 1)) (AlgebraicClosure (ZMod 2)))) := hle hmem
    exact MvPolynomial.X_ne_zero 0 (Ideal.mem_bot.mp h0)
  let x : ProjectiveSpectrum
      (MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) (AlgebraicClosure (ZMod 2))) :=
    ⟨⊥, by rw [HomogeneousIdeal.toIdeal_bot]; exact Ideal.isPrime_bot, hx⟩
  let y : ↥(OMA.S_mo_407935.projectiveSpace (AlgebraicClosure (ZMod 2)) 1) := x
  exact IsEmpty.false (s y)
