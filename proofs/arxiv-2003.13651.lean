import OMAStatements.S_arxiv_2003_13651
import Mathlib

open OMA.S_arxiv_2003_13651

private theorem agree {W D C : Type*} {S : ℕ → Type*} (M : Model W D C S)
    (p : Formula C S) (w : W) (g h : ℕ → M.dom w)
    (a : ∀ x ∈ p.free, g x = h x) : M.holds p w g ↔ M.holds p w h := by
  induction p generalizing w with
  | truth => rfl
  | atom r ts =>
    unfold Model.holds
    apply iff_of_eq
    apply congrArg (M.rel w r)
    funext i
    cases e : ts i with
    | inl x => exact a x ⟨i,e⟩
    | inr c => rfl
  | conj p q ip iq =>
    exact and_congr (ip w g h (fun x hx => a x (Or.inl hx))) (iq w g h (fun x hx => a x (Or.inr hx)))
  | diamond p ih =>
    unfold Model.holds
    apply exists_congr
    intro v
    apply exists_congr
    intro hv
    apply ih
    intro x hx
    norm_num [Formula, Model] at *
    tauto
  | all x p ih =>
    unfold Model.holds
    apply forall_congr'
    intro d
    apply ih
    intro y hy
    by_cases e : y = x
    · subst y; simp
    · simpa [Function.update_of_ne e] using a y ⟨hy,e⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_13651.main := by
  intro W D C S M w g h Γ p hag hd
  exact agree M p w g h (fun x hx => hag x (Set.disjoint_left.mp hd hx))
