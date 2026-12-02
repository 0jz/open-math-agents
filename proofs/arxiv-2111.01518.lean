import OMAStatements.S_arxiv_2111_01518
import Mathlib

open Polynomial

private lemma act_comp (f : ℝ →ₗ[ℚ] ℚ) (Q : ℝ[X]) (p : ℤ[X]) :
    ∃ T : ℚ[X], ∀ i, (T.comp (p.map (Int.castRingHom ℚ))).coeff i = f ((Q.comp (p.map (Int.castRingHom ℝ))).coeff i) := by
  induction Q using Polynomial.induction_on' with
  | add a b ha hb =>
    obtain ⟨A,hA⟩ := ha
    obtain ⟨B,hB⟩ := hb
    exact ⟨A+B, by simp [add_comp,hA,hB]⟩
  | monomial n a =>
    refine ⟨monomial n (f a), fun i => ?_⟩
    simp only [monomial_comp, coeff_C_mul, ← Polynomial.map_pow, coeff_map, Int.coe_castRingHom]
    let z := (p^n).coeff i
    change f a * (z : ℚ) = f (a * (z : ℝ))
    simpa [Algebra.smul_def, mul_comm, z] using (f.map_smul (z : ℚ) a).symm

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_01518.main := by
  classical
  intro P Q p hP hp hli
  let j : Fin (P.natDegree+1) := ⟨1, by omega⟩
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr hli)
  let f := (Finsupp.lapply (R := ℚ) j).comp g
  have hf (i : Fin (P.natDegree+1)) : f (if i.val = 0 then (1 : ℝ) else P.coeff i) = if i = j then 1 else 0 := by
    have e := LinearMap.congr_fun hg (Finsupp.single i (1 : ℚ))
    simpa [f, Finsupp.single_apply] using congrArg (fun x => x j) e
  have h0 : f 1 = 0 := by simpa [j, Fin.ext_iff] using hf 0
  have hcoeff (i : ℕ) (hi : i ≠ 0) : f (P.coeff i) = if i = 1 then 1 else 0 := by
    by_cases h : i ≤ P.natDegree
    · simpa [hi, j, Fin.ext_iff] using hf ⟨i, by omega⟩
    · simp [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i), show i ≠ 1 by omega]
  by_contra! hn
  obtain ⟨T, ht⟩ := act_comp f Q p
  let R := T.comp (p.map (Int.castRingHom ℚ))
  have hr (i : ℕ) (hi : 1 ≤ i) : R.coeff i = -(if i = 1 then 1 else 0) := by
    have h := hn i hi
    unfold Irrational at h
    obtain ⟨q,hq⟩ := Classical.not_not.mp h
    have eqr : f (q : ℝ) = 0 := by simpa [h0, Algebra.smul_def] using f.map_smul q (1 : ℝ)
    rw [hq, coeff_add, map_add, hcoeff i (by omega), ← ht] at eqr
    change R.coeff i = _
    linarith
  have hd : R.natDegree = 1 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro n hn'; simp [hr n (by omega), show n ≠ 1 by omega]
    · simp [hr 1 (by decide)]
  dsimp [R] at hd
  rw [natDegree_comp, natDegree_map_eq_of_injective (Int.cast_injective)] at hd
  rcases Nat.eq_one_of_dvd_one (show p.natDegree ∣ 1 from ⟨T.natDegree, by simpa [Nat.mul_comm] using hd.symm⟩) with e
  omega
