import OMAStatements.S_arxiv_2511_08515
import Mathlib

open FirstOrder
open scoped FirstOrder
open OMA.S_arxiv_2511_08515

private lemma changeTuple {L : Language} {A : Type*} [L.Structure A] {n} (r : L.Relations n) (x y : Fin n → A) (h : ∀ i, Indistinguishable (L := L) (x i) (y i)) : Language.Structure.RelMap r x ↔ Language.Structure.RelMap r y := by
  classical
  let t (s : Finset (Fin n)) := fun i => if i ∈ s then y i else x i
  have H (s : Finset (Fin n)) : Language.Structure.RelMap r x ↔ Language.Structure.RelMap r (t s) := by
    induction s using Finset.induction_on with
    | empty => simp [t]
    | @insert i s hi ih =>
      have h₁ : Function.update (t s) i (x i) = t s := by ext j; by_cases hj : j = i <;> simp_all [t, Function.update]
      have h₂ : Function.update (t s) i (y i) = t (insert i s) := by ext j; by_cases hj : j = i <;> simp_all [t, Function.update]
      exact ih.trans (by simpa only [h₁, h₂] using h i r (t s) i)
  simpa [t] using H Finset.univ

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_08515.main := by
  intro L hL A B _ _
  classical
  constructor
  · rintro ⟨f, hf, hfull⟩
    choose g hg using hf
    let e : B ↪[L] A := { toFun := g, inj' := Function.LeftInverse.injective hg, map_fun' := fun u _ => isEmptyElim u, map_rel'  := by
                            intro n r x
                            simpa [Function.comp_def, hg] using (hfull r (g ∘ x)).symm }
    refine ⟨e, fun a _ => ⟨f a, ?_⟩⟩
    intro n r x i
    change _ ↔ Language.Structure.RelMap r (Function.update x i (g (f a)))
    rw [← hfull r, ← hfull r (Function.update x i (g (f a))), Function.comp_update, Function.comp_update, hg]
  · rintro ⟨e, he⟩
    have H (a : A) : ∃ b : B, (a ∈ Set.range e → e b = a) ∧ Indistinguishable (L := L) a (e b) := by
      by_cases ha : a ∈ Set.range e
      · obtain ⟨b,rfl⟩ := ha
        exact ⟨b, fun _ => rfl, fun _ _ _ => Iff.rfl⟩
      · obtain ⟨b,h⟩ := he a ha
        exact ⟨b, fun hh => (ha hh).elim, h⟩
    choose f hf ht using H
    refine ⟨f, fun b => ⟨e b, e.injective (hf _ ⟨b,rfl⟩)⟩, ?_⟩
    intro n r x
    exact (e.map_rel r (f ∘ x)).symm.trans (changeTuple r x (e ∘ f ∘ x) (fun i => ht (x i))).symm
