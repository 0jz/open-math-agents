import OMAStatements.S_mo_220160

open Finset
open OMA.S_mo_220160

lemma OMA.mo220160_fiber_le {N : ℕ} (n : Fin N → ℕ) (hn : Function.Injective n)
    (v : ℤ) : A n v ≤ N := by
  unfold A
  calc
    _ ≤ (univ : Finset (Fin N)).card := by
      apply card_le_card_of_injOn Prod.fst
      · intro p hp
        exact mem_univ _
      · intro p hp q hq he
        have hp' := (mem_filter.mp hp).2.2
        have hq' := (mem_filter.mp hq).2.2
        apply Prod.ext he
        apply hn
        rw [he] at hp'
        omega
    _ = N := by simp

theorem OMA.solution : type_of% @OMA.S_mo_220160.main := by
  intro N n _ hn
  let S := (univ : Finset (Fin N × Fin N)).filter fun p => p.1 ≠ p.2
  let f (p : Fin N × Fin N) : ℤ := (n p.1 : ℤ) - n p.2
  have hA (v : ℤ) : A n v = (S.filter fun p => f p = v).card := by
    unfold A
    congr 1
    ext p
    simp [S, f]
  have hsum : ∑ v ∈ diffs n, A n v ≤ N^2 := by
    simp_rw [hA]
    rw [sum_card_fiberwise_eq_card_filter]
    calc
      _ ≤ (univ : Finset (Fin N × Fin N)).card :=
        (card_filter_le _ _).trans (card_filter_le _ _)
      _ = N^2 := by simp [pow_two, Fintype.card_prod]
  calc
    _ ≤ ∑ v ∈ diffs n, N * A n v := sum_le_sum fun v _ => by
      rw [pow_two]
      exact Nat.mul_le_mul_right _ (OMA.mo220160_fiber_le n hn v)
    _ = N * ∑ v ∈ diffs n, A n v := (mul_sum ..).symm
    _ ≤ N^3 := by
      rw [pow_succ']
      exact Nat.mul_le_mul_left _ hsum
