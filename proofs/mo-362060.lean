import OMAStatements.S_mo_362060
import Mathlib

open Polynomial

namespace Aux362060
open OMA.S_mo_362060

lemma factors_monic (m : ℕ) (v : Fin m → ℂ) : (factors m v).Monic := by
  unfold factors
  exact monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C (v i))

lemma factors_natDegree (m : ℕ) (v : Fin m → ℂ) : (factors m v).natDegree = m := by
  unfold factors
  rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (v i))]
  simp

lemma base_natDegree (n m : ℕ) (v : Fin m → ℂ) (h : m < n) :
    (basePoly n m v).natDegree = n := by
  unfold basePoly
  rw [(monic_X_pow _).natDegree_mul (factors_monic m v), natDegree_X_pow, factors_natDegree]
  omega

lemma key (n m : ℕ) (v : Fin m → ℂ) (h : m < n) :
    derivative (basePoly n m v) = X ^ (n - m - 1) * criticalPart n m v := by
  obtain ⟨k, hk⟩ : ∃ k, n - m = k + 1 := ⟨n - m - 1, by omega⟩
  unfold basePoly criticalPart
  rw [hk, derivative_mul, derivative_X_pow]
  simp only [Nat.add_sub_cancel]
  ring

lemma cp_natDegree (n m : ℕ) (v : Fin m → ℂ) (h0 : 0 < m) (h : m < n) :
    criticalPart n m v ≠ 0 ∧ (criticalPart n m v).natDegree = m := by
  have hk := key n m v h
  have hd : (derivative (basePoly n m v)).natDegree = n - 1 := by
    rw [natDegree_derivative, base_natDegree n m v h]
  have hne : criticalPart n m v ≠ 0 := by
    intro h0'
    rw [h0', mul_zero] at hk
    rw [hk, natDegree_zero] at hd
    omega
  refine ⟨hne, ?_⟩
  rw [hk, natDegree_X_pow_mul _ hne] at hd
  omega

end Aux362060

theorem OMA.solution : type_of% @OMA.S_mo_362060.main := by
  intro n m v h0 h
  obtain ⟨hne, hdeg⟩ := Aux362060.cp_natDegree n m v h0 h
  have hcv : OMA.S_mo_362060.criticalValues n m v =
      (((OMA.S_mo_362060.criticalPart n m v).roots.map
        (fun w => (OMA.S_mo_362060.basePoly n m v).eval w)).map (fun a => X - C a)).prod := by
    unfold OMA.S_mo_362060.criticalValues
    rw [Multiset.map_map]
    rfl
  have hmonic : (OMA.S_mo_362060.criticalValues n m v).Monic := by
    rw [hcv]
    exact monic_multiset_prod_of_monic _ _ (fun a _ => monic_X_sub_C a)
  refine ⟨hmonic, ?_, ?_⟩
  · rw [hcv, natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map,
      IsAlgClosed.card_roots_eq_natDegree, hdeg]
  · intro z hz
    have hroot : (OMA.S_mo_362060.criticalValues n m v).eval (z ^ n) = 0 ↔
        ∃ w, (OMA.S_mo_362060.criticalPart n m v).IsRoot w ∧
          (OMA.S_mo_362060.basePoly n m v).eval w = z ^ n := by
      rw [← IsRoot.def, ← mem_roots hmonic.ne_zero, hcv, roots_multiset_prod_X_sub_C,
        Multiset.mem_map]
      constructor
      · rintro ⟨w, hw, he⟩
        exact ⟨w, (mem_roots hne).mp hw, he⟩
      · rintro ⟨w, hw, he⟩
        exact ⟨w, (mem_roots hne).mpr hw, he⟩
    have hder : derivative (OMA.S_mo_362060.shiftedPoly n m v z) =
        X ^ (n - m - 1) * OMA.S_mo_362060.criticalPart n m v := by
      unfold OMA.S_mo_362060.shiftedPoly
      rw [derivative_sub, derivative_C, sub_zero, Aux362060.key n m v h]
    have hsh : ∀ w, (OMA.S_mo_362060.shiftedPoly n m v z).IsRoot w ↔
        (OMA.S_mo_362060.basePoly n m v).eval w = z ^ n := by
      intro w
      unfold OMA.S_mo_362060.shiftedPoly
      rw [IsRoot.def, eval_sub, eval_C, sub_eq_zero]
    rw [Ne, hroot]
    constructor
    · rintro hall ⟨w, hw, he⟩
      apply hall w ((hsh w).mpr he)
      have hw' : eval w (OMA.S_mo_362060.criticalPart n m v) = 0 := hw
      rw [hder, IsRoot.def, eval_mul, hw', mul_zero]
    · intro hnot w hw hw'
      apply hnot
      have hbase := (hsh w).mp hw
      rw [hder, IsRoot.def, eval_mul, eval_pow, eval_X] at hw'
      have hw0 : w ≠ 0 := by
        intro hw0
        have hb0 : (OMA.S_mo_362060.basePoly n m v).eval w = 0 := by
          unfold OMA.S_mo_362060.basePoly
          rw [eval_mul, eval_pow, eval_X, hw0, zero_pow (by omega), zero_mul]
        rw [hb0] at hbase
        exact pow_ne_zero n hz hbase.symm
      rcases mul_eq_zero.mp hw' with h1 | h1
      · exact absurd h1 (pow_ne_zero _ hw0)
      · exact ⟨w, h1, hbase⟩
