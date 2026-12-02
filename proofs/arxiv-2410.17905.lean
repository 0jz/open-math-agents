import OMAStatements.S_arxiv_2410_17905
import Mathlib
open OMA.S_arxiv_2410_17905
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2410_17905.main := by
  constructor
  · intro X inst
    unfold IsCircularOrder circOfLt
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> grind_order
  · intro X R ⟨cy, asymm, tr, tot⟩ z
    have rep (a b : X) : ¬ R a a b := fun h => asymm _ _ _ h h
    have chain (a b c : X) (h : R z a b) (k : R z b c) : R a b c := by
      exact cy _ _ _ (cy _ _ _ (tr b c z a (cy _ _ _ k) (cy _ _ _ (cy _ _ _ h))))
    unfold cutLt circOfLt
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro a; grind
    · intro a b c; grind
    · intro a b; specialize tot z a b; grind
    · grind
    · intro x y w
      have h := tot z x y
      have i := tot z y w
      have j := tot z w x
      grind
    · intro c d hd hn x
      grind
