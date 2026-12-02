import OMAStatements.S_mo_354277
import Mathlib

namespace OMA.W244

open MvPolynomial

abbrev PQ := MvPolynomial (Fin 2) ℚ

theorem pcomm (a : PQ) : pderiv 0 (pderiv 1 a) = pderiv 1 (pderiv 0 a) := by
  have h : ⁅(pderiv 0 : Derivation ℚ PQ PQ), (pderiv 1 : Derivation ℚ PQ PQ)⁆ = 0 := by
    apply MvPolynomial.derivation_ext
    intro i
    rw [Derivation.commutator_apply]
    simp only [pderiv_X, Pi.single_apply]
    split_ifs <;> simp
  have h2 := congrArg (fun D : Derivation ℚ PQ PQ => D a) h
  simp only [Derivation.commutator_apply] at h2
  exact sub_eq_zero.1 h2

noncomputable def br : PQ →ₗ[ℚ] PQ →ₗ[ℚ] PQ :=
  LinearMap.mk₂ ℚ (fun a b => pderiv 0 a * pderiv 1 b - pderiv 1 a * pderiv 0 b)
    (by intro a b c; simp only [map_add]; ring)
    (by intro c a b; show _ = c • (_ - _); rw [Derivation.map_smul, Derivation.map_smul, smul_mul_assoc, smul_mul_assoc, smul_sub])
    (by intro a b c; simp only [map_add]; ring)
    (by intro c a b; show _ = c • (_ - _); rw [Derivation.map_smul, Derivation.map_smul, mul_smul_comm, mul_smul_comm, smul_sub])

theorem br_apply (a b : PQ) :
    br a b = pderiv 0 a * pderiv 1 b - pderiv 1 a * pderiv 0 b := rfl

noncomputable def ff : Fin 2 → PQ := ![1, X 1]

theorem br_X : br (X 0) (ff 1) = 1 := by
  rw [br_apply]
  simp [ff, pderiv_X]

end OMA.W244

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_354277.main := by
  refine ⟨ℚ, inferInstance, inferInstance, 2, 2, OMA.W244.br, OMA.W244.ff, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro a
      rw [OMA.W244.br_apply]; ring
    · intro a b c
      simp only [OMA.W244.br_apply, map_sub, Derivation.leibniz, smul_eq_mul, OMA.W244.pcomm]
      ring
    · intro a b c
      simp only [OMA.W244.br_apply, Derivation.leibniz, smul_eq_mul]
      ring
    · intro a b c
      simp only [OMA.W244.br_apply, Derivation.leibniz, smul_eq_mul]
      ring
  · intro a _ b
    have : Ideal.span (Set.range OMA.W244.ff) = ⊤ :=
      (Ideal.eq_top_iff_one _).2 (Ideal.subset_span ⟨0, rfl⟩)
    rw [this]
    trivial
  · refine ⟨fun i j k => if k = 0 then OMA.W244.br (X i) (OMA.W244.ff j) else 0, ?_⟩
    intro i j
    rw [Fin.sum_univ_two]
    simp [OMA.W244.ff]
  · intro Z hZ
    by_contra hcon
    have hcon : ∀ i j k, Z i j k = 0 := fun i j k => by
      by_contra hne
      exact hcon ⟨i, j, k, hne⟩
    have h1 := hZ 0 1
    rw [OMA.W244.br_X] at h1
    simp only [hcon, zero_mul, Finset.sum_const_zero] at h1
    exact one_ne_zero h1
