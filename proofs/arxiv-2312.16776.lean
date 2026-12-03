import OMAStatements.S_arxiv_2312_16776
import Mathlib

open OMA.S_arxiv_2312_16776

private lemma greatest {n} (i j : Fin n) (h : i ≠ j) (S : Finset (Fin n)) : IsGreatest {k : ℕ | (step i j)^[k] (some S) ≠ none} (lengthUp i j S) := by
  have hn (k : ℕ) : (step i j)^[k] none = none := Function.iterate_fixed (f := step i j) rfl k
  have aux (k : ℕ) : (step i j)^[k] (some S) ≠ none ↔ k ≤ lengthUp i j S := by
    rcases k with _|k <;> [skip; rcases k with _|k] <;> try rcases k with _|k
    all_goals by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [Function.iterate_succ_apply, step, lengthUp, hi, hj, h, Ne.symm h, hn]
  exact ⟨(aux _).2 le_rfl, fun k hk => (aux k).1 hk⟩

private lemma nonemp {n} (i j : Fin n) (h : i ≠ j) (S C : Finset (Fin n)) (hc : step i j (some S) = some C) : C.Nonempty := by
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp_all [step] <;> subst C <;> exact ⟨i, by simp_all⟩

private lemma revstep {n} (i j : Fin n) (h : i ≠ j) (S C : Finset (Fin n)) (hc : step i j (some S) = some C) : step j i (some C) = some S := by
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [step, hi, hj] at hc <;> subst C <;> simp [step, hi, hj, h, Ne.symm h]

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_16776.main := by
  intro n i j hij S _
  have h : i ≠ j := fun he => by subst j; omega
  refine ⟨greatest i j h S, greatest j i h.symm S, ?_, ?_, ?_, ?_⟩
  · by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> norm_num [lengthUp, hi, hj]
  · by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> norm_num [lengthUp, weight, hi, hj]
  · intro C hc
    exact hc.elim (nonemp i j h S C) (nonemp j i h.symm S C)
  · intro C
    refine ⟨⟨revstep i j h S C, revstep j i h.symm C S⟩, ?_⟩
    intro hc
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [step, hi, hj] at hc <;> subst C <;> ext x <;> by_cases hx : x = i <;> by_cases hy : x = j <;> simp_all [lengthUp, weight, Pi.single_apply, eq_comm]
