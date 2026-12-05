import OMAStatements.S_mo_256412
import Mathlib.RingTheory.PrincipalIdealDomain

namespace OMA

open Polynomial S_mo_256412

lemma uniformFilteredLift (K M : Type) [Ring K] [AddCommGroup M] [Module K M]
    (F : ℕ → Submodule K M) (hF : Monotone F) (hex : ∀ x : M, ∃ n, x ∈ F n)
    (hn : ∀ i, IsNoetherian K (F i)) (φ : M →ₗ[K] M) (i : ℕ) :
    ∃ j, ∀ m ∈ F i, (∃ x, φ x = m) → ∃ x ∈ F j, φ x = m := by
  let C : ℕ →o Submodule K (F i) :=
    ⟨fun k => ((F k).map φ).comap (F i).subtype,
      fun _ _ h => Submodule.comap_mono (Submodule.map_mono (hF h))⟩
  obtain ⟨j, hj⟩ := (monotone_stabilizes_iff_noetherian.mpr (hn i)) C
  refine ⟨j, ?_⟩
  rintro m hm ⟨x, rfl⟩
  obtain ⟨k, hk⟩ := hex x
  have h : (⟨φ x, hm⟩ : F i) ∈ C (max j k) := by
    exact ⟨x, hF (le_max_right j k) hk, rfl⟩
  rw [← hj _ (le_max_left j k)] at h
  exact h

lemma planeFilteredExample :
    ∃ F : ℕ → Submodule ℚ PlaneRing,
      Monotone F ∧ (∀ x : PlaneRing, ∃ i, x ∈ F i) ∧
      (∀ x : PlaneRing, x ∈ F 0 ↔ ∃ c : ℚ, x = C (C c)) ∧
      (∀ i j, ∀ x ∈ F i, ∀ y ∈ F j, x * y ∈ F (i + j)) ∧
      ∀ j, ∃ m ∈ F 1, (∃ x : PlaneRing, X * x = m) ∧
        ∀ x ∈ F j, X * x ≠ m := by
  let f : PlaneRing →ₗ[ℚ] Polynomial ℚ := (lcoeff (Polynomial ℚ) 0).restrictScalars ℚ
  let F : ℕ → Submodule ℚ PlaneRing := fun n =>
    ((degreeLE (Polynomial ℚ) n).restrictScalars ℚ) ⊓ (degreeLE ℚ n).comap f
  have hmem (n : ℕ) (p : PlaneRing) : p ∈ F n ↔ p.natDegree ≤ n ∧ (p.coeff 0).natDegree ≤ n := by
    change (p ∈ degreeLE (Polynomial ℚ) n ∧ p.coeff 0 ∈ degreeLE ℚ n) ↔ _
    simp only [mem_degreeLE, natDegree_le_iff_degree_le]
  refine ⟨F, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij p hp
    obtain ⟨h₁, h₂⟩ := (hmem i p).mp hp
    exact (hmem j p).mpr ⟨h₁.trans hij, h₂.trans hij⟩
  · intro p
    exact ⟨_, (hmem _ p).mpr ⟨le_max_left p.natDegree (p.coeff 0).natDegree,
      le_max_right p.natDegree (p.coeff 0).natDegree⟩⟩
  · intro p
    rw [hmem]
    constructor
    · rintro ⟨hp, hq⟩
      exact ⟨(p.coeff 0).coeff 0, (eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hp)).trans
        (congrArg C (eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hq)))⟩
    · rintro ⟨c, rfl⟩
      simp
  · intro i j x hx y hy
    obtain ⟨hx₁, hx₂⟩ := (hmem i x).mp hx
    obtain ⟨hy₁, hy₂⟩ := (hmem j y).mp hy
    apply (hmem _ _).mpr
    refine ⟨natDegree_mul_le.trans (Nat.add_le_add hx₁ hy₁), ?_⟩
    rw [mul_coeff_zero]
    exact natDegree_mul_le.trans (Nat.add_le_add hx₂ hy₂)
  · intro j
    let q : PlaneRing := C ((X : Polynomial ℚ) ^ (j + 1))
    refine ⟨X * q, (hmem 1 _).mpr ⟨?_, ?_⟩, ⟨q, rfl⟩, ?_⟩
    · exact natDegree_mul_le.trans (by simp [q])
    · simp [coeff_X_mul_zero]
    · intro x hx he
      have e : x = q := mul_left_cancel₀ X_ne_zero he
      have h := ((hmem j x).mp hx).2
      simp only [e, q, coeff_C_zero, natDegree_X_pow] at h
      exact Nat.not_succ_le_self j h

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_256412.main := by
  exact ⟨OMA.uniformFilteredLift, inferInstance, inferInstance, OMA.planeFilteredExample⟩
