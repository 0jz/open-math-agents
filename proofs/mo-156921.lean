import OMAStatements.S_mo_156921
import Mathlib.Tactic.FinCases

open Finset OMA.S_mo_156921

lemma OMA.binary_injective {β : Type} (f : Fin 2 → β) (hne : f 0 ≠ f 1) :
    Function.Injective f := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first
  | rfl
  | exact (hne h).elim
  | exact (hne h.symm).elim

lemma OMA.binary_fiber {β : Type} [DecidableEq β] (f : Fin 2 → β)
    (hf : Function.Injective f) (b : Fin 2) :
    univ.filter (fun j => f j = f b) = {b} := by
  ext j
  simp [hf.eq_iff]

theorem OMA.solution : type_of% @OMA.S_mo_156921.main := by
  intro β inst p f _ htotal hdep hind
  have h01 : f 0 = f 1 := by
    by_contra hne
    obtain ⟨a, b, hab⟩ := hdep
    have h := hind a (f b)
    rw [OMA.binary_fiber f (OMA.binary_injective f hne) b] at h
    exact hab (by simpa only [Finset.sum_singleton] using h)
  have hconst (b : Fin 2) : f b = f 0 := by
    fin_cases b <;> first | rfl | exact h01.symm
  have hmass : ∑ b, pY p b = 1 := by
    unfold pY
    rw [Finset.sum_comm]
    exact htotal
  intro b z
  by_cases hz : f 0 = z <;> simp [hconst, hz, hmass]
