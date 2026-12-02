import OMAStatements.S_mo_328687
import Mathlib

namespace OMA.W242

noncomputable def eqv (m t : ℕ) : (Fin m → Fin t → ℝ) ≃ₗ[ℝ] (Fin (m * t) → ℝ) :=
  (LinearEquiv.curry ℝ ℝ (Fin m) (Fin t)).symm.trans
    (LinearEquiv.funCongrLeft ℝ ℝ (finProdFinEquiv (m := m) (n := t)).symm)

end OMA.W242

open Set OMA.W242 in
theorem OMA.solution : type_of% @OMA.S_mo_328687.main := by
  refine ⟨1, 1, 1, 0, one_pos, one_pos, one_pos, ?_⟩
  intro m t v h _ hv P hP
  classical
  choose hpoly hcard hhalf using hP
  choose hne V hV using hpoly
  choose a b hab using hhalf
  refine ⟨m * t, m * h, (eqv m t) '' (univ.pi P), (eqv m t).toLinearMap, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact le_of_eq (by ring)
  · calc m * h ≤ m * h * v := Nat.le_mul_of_pos_right _ hv
      _ = 1 * h * v * m := by ring
  · refine ⟨(univ_pi_nonempty_iff.2 hne).image _, (Fintype.piFinset V).image (eqv m t), ?_⟩
    rw [Finset.coe_image, Fintype.coe_piFinset]
    have : univ.pi P = convexHull ℝ (univ.pi fun i => (V i : Set (Fin t → ℝ))) := by
      rw [convexHull_pi]
      congr 1
      funext i
      exact hV i
    rw [this]
    exact LinearMap.image_convexHull (eqv m t).toLinearMap _
  · refine ⟨fun k => (a (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) ∘ₗ
        (LinearMap.proj (finProdFinEquiv.symm k).1) ∘ₗ (eqv m t).symm.toLinearMap,
      fun k => b (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2, ?_⟩
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩ k
      have := hy (finProdFinEquiv.symm k).1 (mem_univ _)
      rw [hab] at this
      simpa using this (finProdFinEquiv.symm k).2
    · intro hx
      refine ⟨(eqv m t).symm x, ?_, (eqv m t).apply_symm_apply x⟩
      intro i _
      rw [hab i]
      intro j
      have := hx (finProdFinEquiv (i, j))
      simpa using this
  · rw [← image_extremePoints (eqv m t), extremePoints_pi,
      Set.ncard_image_of_injective _ (eqv m t).injective]
    have hfin : ∀ i, ((P i).extremePoints ℝ).Finite :=
      fun i => Set.finite_of_encard_eq_coe (hcard i)
    have h1 : (univ.pi fun i => (P i).extremePoints ℝ)
        = ↑(Fintype.piFinset fun i => (hfin i).toFinset) := by
      rw [Fintype.coe_piFinset]; simp
    have hc : ∀ i, (hfin i).toFinset.card = v := by
      intro i
      have := hcard i
      rw [(hfin i).encard_eq_coe_toFinset_card] at this
      exact_mod_cast this
    rw [h1, Set.ncard_coe_finset, Fintype.card_piFinset]
    simp [hc]
  · exact (eqv m t).injective
  · rintro x ⟨y, hy, rfl⟩
    exact ⟨y, rfl, fun i => hy i (mem_univ i)⟩
