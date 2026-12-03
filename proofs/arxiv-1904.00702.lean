import OMAStatements.S_arxiv_1904_00702
import Mathlib
open Polynomial
private noncomputable def cut (p : ℂ[X]) (k : ℕ) := X * derivative p - C (k : ℂ) * p
private lemma cc (p : ℂ[X]) (k n : ℕ) : (cut p k).coeff n = p.coeff n * ((n : ℂ) - k) := by
  cases n <;> simp [cut, coeff_derivative, coeff_X_mul] <;> ring
private lemma bound (p : ℂ[X]) (z : ℂ) (hp : p ≠ 0) (hz : z ≠ 0) : p.rootMultiplicity z < p.support.card := by
  classical
  obtain ⟨k,hk⟩ := (Polynomial.support_nonempty.mpr hp)
  by_cases h : cut p k = 0
  · have he : p = monomial k (p.coeff k) := by
      ext n
      by_cases hn : k = n
      · simp [hn]
      · have hh := cc p k n
        rw [h] at hh
        have hd : (n : ℂ) - k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm hn)
        simp [coeff_monomial, hn, (mul_eq_zero.mp (by simpa using hh.symm) : p.coeff n = 0 ∨ (n : ℂ) - k = 0).resolve_right hd]
    have hr : ¬p.IsRoot z := by
      rw [IsRoot, he, ← C_mul_X_pow_eq_monomial, eval_mul, eval_C, eval_pow, eval_X]
      exact mul_ne_zero (mem_support_iff.mp hk) (pow_ne_zero _ hz)
    simpa [rootMultiplicity_eq_zero hr] using Finset.card_pos.mpr ⟨k,hk⟩
  · have hs : (cut p k).support ⊂ p.support := by
      apply Finset.ssubset_iff_of_subset (show (cut p k).support ⊆ p.support from by
        intro n hn
        simp [mem_support_iff, cc] at hn
        exact mem_support_iff.mpr hn.1) |>.2
      exact ⟨k,hk,by simp [mem_support_iff, cc]⟩
    have hi := bound (cut p k) z h hz
    have hd := pow_rootMultiplicity_dvd p z
    have hm : (X - C z) ^ (p.rootMultiplicity z - 1) ∣ cut p k := by
      apply dvd_sub
      · apply dvd_mul_of_dvd_right
        exact pow_sub_one_dvd_derivative_of_pow_dvd hd
      · apply dvd_mul_of_dvd_right
        exact (pow_dvd_pow _ (Nat.sub_le _ _)).trans hd
    have hh := (le_rootMultiplicity_iff h).2 hm
    have := Finset.card_lt_card hs
    omega
termination_by p.support.card
decreasing_by exact Finset.card_lt_card hs

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_00702.main := by
  intro p z hp hz _
  have := bound p z hp hz
  omega
