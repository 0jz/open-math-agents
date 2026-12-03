import OMAStatements.S_arxiv_2404_05899
import Mathlib

namespace OMA
open S_arxiv_2404_05899
private def ident : Term Empty Empty := .app (.app .s .k) .k
private def dup : Term Empty Empty := .app (.app .s ident) ident
private def gen : Term Empty Empty := .app (.app .s (.app (.app .s (.app .k .s)) .k)) (.app .k dup)
private def recTerm : Term Empty Empty := .app (.app .s (.app .k dup)) gen

private lemma fixed (A : Type) (M : S_arxiv_2404_05899.Applicative A) (e v : Empty → A) (f : A) :
    let y := M.app (recTerm.eval M.app M.k M.s e v) f
    y = M.app f y := by
  let E := fun t : Term Empty Empty => t.eval M.app M.k M.s e v
  have hd (x : A) : M.app (E dup) x = M.app x x := by
    simp [E, dup, ident, Term.eval, Applicative.s_rule, Applicative.k_rule]
  have hg (x : A) : M.app (M.app (E gen) f) x = M.app f (M.app x x) := by
    change M.app (M.app (M.app (M.app M.s (M.app (M.app M.s (M.app M.k M.s)) M.k)) (M.app M.k (E dup))) f) x = _
    simp only [Applicative.s_rule, Applicative.k_rule, hd]
  have hr : M.app (E recTerm) f = M.app (M.app (E gen) f) (M.app (E gen) f) := by
    change M.app (M.app (M.app M.s (M.app M.k (E dup))) (E gen)) f = _
    rw [M.s_rule, M.k_rule, hd]
  change M.app (E recTerm) f = M.app f (M.app (E recTerm) f)
  rw [hr]
  exact hg _

end OMA
open OMA.S_arxiv_2404_05899

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_05899.main := by
  constructor
  · intro C t
    induction t with
    | const a => exact ⟨.app .k (.const a), fun _ M c x => M.k_rule _ _⟩
    | k => exact ⟨.app .k .k, fun _ M c x => M.k_rule _ _⟩
    | s => exact ⟨.app .k .s, fun _ M c x => M.k_rule _ _⟩
    | var a =>
      refine ⟨.app (.app .s .k) .k, ?_⟩
      intro A M c x
      simp [Term.eval, Applicative.s_rule, Applicative.k_rule]
    | app t u ht hu =>
      obtain ⟨p,hp⟩ := ht
      obtain ⟨q,hq⟩ := hu
      refine ⟨.app (.app .s p) q, ?_⟩
      intro A M c x
      simp [Term.eval, Applicative.s_rule, hp, hq]
  · exact ⟨recTerm, fun A M f => fixed A M _ _ f⟩
