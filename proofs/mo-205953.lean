import OMAStatements.S_mo_205953
import Mathlib

open scoped BigOperators

lemma cubic_strict_mono : StrictMono (fun n : ℕ => 2 * n^3 + 1) := by
  intro a b hab
  have hpow : a^3 < b^3 := by
    zify at *
    gcongr
  grind

lemma cubic_le_iff (n t : ℕ) : 2*n^3+1 ≤ 2*t^3+1 ↔ n ≤ t := by
  constructor
  · intro h
    by_contra hnt
    have htn : t < n := by omega
    have hp : t^3 < n^3 := by
      gcongr
    omega
  · intro h
    have hp : n^3 ≤ t^3 := by
      gcongr
    omega

theorem OMA.solution : type_of% @OMA.S_mo_205953.main := by
  intro t
  constructor
  · rw [OMA.S_mo_205953.values]
    calc
      (Finset.image (fun n : ℕ => 2*n^3+1) (Finset.range (t+1))).card = (Finset.range (t+1)).card := by
        apply Finset.card_image_iff.mpr
        intro a ha b hb hab
        simp_all
      _ = t+1 := by simp
  · intro n
    exact cubic_le_iff n t
