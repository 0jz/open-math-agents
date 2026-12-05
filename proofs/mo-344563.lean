import OMAStatements.S_mo_344563
import Mathlib

open OMA.S_mo_344563 Polynomial

noncomputable abbrev OMA.cusp : Subalgebra ℂ P := Algebra.adjoin ℂ ({X ^ 2, X ^ 4, X ^ 3} : Set P)

theorem OMA.cusp1 (p : P) (hp : p ∈ OMA.cusp) : p.coeff 1 = 0 := by
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl | rfl <;> simp [Polynomial.coeff_X_pow]
  | algebraMap r => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | mul x y _ _ hx hy => rw [Polynomial.mul_coeff_one, hx, hy]; simp

theorem OMA.cusp2 : ∀ i : ℕ, i ≠ 1 → (X : P) ^ i ∈ OMA.cusp := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · simp
    · by_cases h3 : i = 3
      · subst h3
        exact Algebra.subset_adjoin (by simp)
      · have h := ih (i - 2) (by omega) (by omega)
        have h2 : (X : P) ^ 2 ∈ OMA.cusp := Algebra.subset_adjoin (by simp)
        have e : (X : P) ^ i = X ^ (i - 2) * X ^ 2 := by
          rw [← pow_add]
          congr 1
          omega
        rw [e]
        exact Subalgebra.mul_mem _ h h2

theorem OMA.cusp3 (p : P) (hp : p.coeff 1 = 0) : p ∈ OMA.cusp := by
  rw [p.as_sum_support_C_mul_X_pow]
  apply Subalgebra.sum_mem
  intro i hi
  have hi1 : i ≠ 1 := by
    rintro rfl
    exact (Polynomial.mem_support_iff.mp hi) hp
  rw [← Polynomial.smul_eq_C_mul]
  exact Subalgebra.smul_mem _ (OMA.cusp2 i hi1) _

theorem OMA.cusp4 (p : P) : IsIntegral OMA.cusp p := by
  have hX : IsIntegral OMA.cusp (X : P) := by
    apply IsIntegral.of_pow (n := 2) (by norm_num)
    have h : (X : P) ^ 2 = algebraMap OMA.cusp P ⟨X ^ 2, Algebra.subset_adjoin (by simp)⟩ := rfl
    rw [h]
    exact isIntegral_algebraMap
  rw [p.as_sum_support_C_mul_X_pow]
  apply IsIntegral.sum
  intro i _
  apply IsIntegral.mul
  · have h : (C (p.coeff i) : P)
        = algebraMap OMA.cusp P ⟨C (p.coeff i), Subalgebra.algebraMap_mem _ _⟩ := rfl
    rw [h]
    exact isIntegral_algebraMap
  · exact hX.pow i

theorem OMA.finrankTop (S : Submodule ℂ P) (h : S = ⊤) : Module.finrank ℂ (P ⧸ S) = 0 := by
  subst h
  exact Module.finrank_zero_of_subsingleton

theorem OMA.finrankKer (S : Submodule ℂ P) (f : P →ₗ[ℂ] ℂ) (hf : Function.Surjective f)
    (h : S = LinearMap.ker f) : Module.finrank ℂ (P ⧸ S) = 1 := by
  subst h
  rw [(f.quotKerEquivOfSurjective hf).finrank_eq]
  exact Module.finrank_self ℂ

theorem OMA.solution : type_of% @OMA.S_mo_344563.main := by
  have hA : imageRing X X X = ⊤ := by
    unfold imageRing
    simp [Polynomial.adjoin_X]
  refine ⟨X, X, X, X ^ 2, X ^ 4, X ^ 3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [arc, sq]
  · simp [arc, ← pow_mul, ← pow_add]
  · rw [hA]
    refine ⟨inferInstance, ?_, ?_⟩
    · intro p
      have h : p = algebraMap (⊤ : Subalgebra ℂ P) P ⟨p, Algebra.mem_top⟩ := rfl
      rw [h]
      exact isIntegral_algebraMap
    · intro p
      exact ⟨1, Algebra.mem_top, one_ne_zero, Algebra.mem_top⟩
  · refine ⟨inferInstance, OMA.cusp4, ?_⟩
    intro p
    refine ⟨X ^ 2, Algebra.subset_adjoin (by simp), pow_ne_zero 2 Polynomial.X_ne_zero, ?_⟩
    apply OMA.cusp3
    rw [Polynomial.coeff_X_pow_mul']
    simp
  · rw [hA]
    exact OMA.finrankTop _ rfl
  · apply OMA.finrankKer _ (Polynomial.lcoeff ℂ 1)
    · intro c
      exact ⟨C c * X, by simp [Polynomial.lcoeff_apply]⟩
    · ext p
      rw [LinearMap.mem_ker, Polynomial.lcoeff_apply]
      exact ⟨OMA.cusp1 p, OMA.cusp3 p⟩
