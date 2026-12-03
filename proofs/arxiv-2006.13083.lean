import OMAStatements.S_arxiv_2006_13083
import Mathlib

open Polynomial OMA.S_arxiv_2006_13083

private lemma vanish (g : ℤ[X]) (hg : g.coeff 0 = 0) {d k : ℕ} (hk : d < k) : (g^k).coeff d = 0 :=
  X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hg) k) d hk

private lemma expansion (g : ℤ[X]) (hg : g.coeff 0 = 0) (d n : ℕ) (hn : d ≤ n) :
    ((g+1)^n).coeff d = ∑ k ∈ Finset.range (d+1), (g^k).coeff d * (n.choose k : ℤ) := by
  rw [add_pow, finsetSum_coeff]
  simp only [one_pow, mul_one, coeff_mul_natCast]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro k hk h
  rw [vanish g hg (by simp only [Finset.mem_range] at h; omega), zero_mul]

private noncomputable def termPoly (g : ℤ[X]) (d k : ℕ) : ℚ[X] :=
  C (((g^k).coeff d : ℚ) / k.factorial) * descPochhammer ℚ k

private lemma termEval (g : ℤ[X]) (d k n : ℕ) :
    (termPoly g d k).eval (n : ℚ) = ((g^k).coeff d : ℚ) * n.choose k := by
  simp only [termPoly, eval_mul, eval_C, descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  field_simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_13083.main := by
  intro f hf j
  by_cases hj : 0 ≤ j
  · simp only [integerCoeff, if_pos hj]
    rcases hf with hf | hf
    · refine ⟨0, j.toNat+1, ?_⟩
      intro n hn
      simp [vanish f hf (by omega : j.toNat < n)]
    · let g := f-1
      have hg : g.coeff 0 = 0 := by simp [g, hf]
      have he : f = g+1 := by simp [g]
      refine ⟨∑ k ∈ Finset.range (j.toNat+1), termPoly g j.toNat k, j.toNat, ?_⟩
      intro n hn
      conv_rhs => rw [he, expansion g hg _ _ hn]
      simp [eval_finsetSum, termEval]
  · exact ⟨0, 0, fun n _ => by simp [integerCoeff, hj]⟩
