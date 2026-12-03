import Mathlib

/-!
https://mathoverflow.net/questions/409257 asks about the automorphism group
spectra of the rational and real fields. We address the specific question
singled out in the post, whether these spectra are upwards-directed. The
posted answer gives examples of groups for the rationals and suggests real
analogues, without settling directedness.

A presentation is a finite first-order signature interpreted on a fixed
underlying set. We use operation symbols: a relation R of arity n can
equivalently be coded by the operation on n+2 arguments selecting its
penultimate or last argument according as R holds or fails. On either
field this preserves definability and precisely the same permutations.
The field language includes subtraction and selection by equality, both
definable in the usual field. Formulae can name individual parameters.
Mutual definability of the basic operation graphs is equivalent, by
substitution of their definitions, to equality of all relations definable
with parameters. Inclusion compares actual permutations of the same set.

Credit: @mjkang-estrella
-/

namespace OMA.S_mo_409257

open scoped Classical

structure Presentation (K : Type) where
  Symbol : Type
  finiteSymbols : Finite Symbol
  arity : Symbol → ℕ
  act : (i : Symbol) → (Fin (arity i) → K) → K

inductive Term {K : Type} (S : Presentation K) (V : Type) where
  | var (i : V)
  | param (c : K)
  | app (i : S.Symbol) (args : Fin (S.arity i) → Term S V)

def Term.eval {K V} {S : Presentation K} (v : V → K) : Term S V → K
  | .var i => v i
  | .param c => c
  | .app i args => S.act i (fun j => (args j).eval v)

inductive Formula {K : Type} (S : Presentation K) : Type → Type 1 where
  | eq {V} (a b : Term S V) : Formula S V
  | neg {V} (p : Formula S V) : Formula S V
  | conj {V} (p q : Formula S V) : Formula S V
  | all {V} (p : Formula S (Option V)) : Formula S V

def Formula.holds {K} {S : Presentation K} : {V : Type} → Formula S V → (V → K) → Prop
  | _, .eq a b, v => a.eval v = b.eval v
  | _, .neg p, v => ¬ p.holds v
  | _, .conj p q, v => p.holds v ∧ q.holds v
  | _, .all p, v => ∀ k, p.holds (fun i => i.elim k v)

def Defines {K} (S : Presentation K) {n : ℕ} (f : (Fin n → K) → K) : Prop :=
  ∃ p : Formula S (Option (Fin n)), ∀ x z,
    p.holds (fun i => i.elim z x) ↔ z = f x

def EquivWithParams {K} (S T : Presentation K) : Prop :=
  (∀ i, Defines S (T.act i)) ∧ (∀ i, Defines T (S.act i))

def Automorphisms {K} (S : Presentation K) : Set (Equiv.Perm K) :=
  {e | ∀ i x, e (S.act i x) = S.act i (fun j => e (x j))}

abbrev Bin := Fin 3

def Bin.plus : Bin := 0
def Bin.minus : Bin := 1
def Bin.times : Bin := 2

def Bin.run {K} [Field K] (g : Bin) : K → K → K :=
  ![(· + ·), (· - ·), (· * ·)] g

noncomputable def selectEq {K : Type} (x : Fin 4 → K) : K :=
  if x 0 = x 1 then x 2 else x 3

noncomputable def fieldPresentation (K : Type) [Field K] : Presentation K where
  Symbol := Option Bin
  finiteSymbols := inferInstance
  arity := fun i => i.elim 4 (fun _ => 2)
  act := fun i => match i with
    | none => selectEq
    | some g => fun (x : Fin 2 → K) => g.run (x 0) (x 1)

def DirectedSpectrum {K} (F : Presentation K) : Prop :=
  ∀ S T : Presentation K, EquivWithParams F S → EquivWithParams F T →
    ∃ U : Presentation K, EquivWithParams F U ∧
      Automorphisms S ⊆ Automorphisms U ∧ Automorphisms T ⊆ Automorphisms U

theorem main : DirectedSpectrum (fieldPresentation ℚ) ∧ DirectedSpectrum (fieldPresentation ℝ) := by
  sorry

end OMA.S_mo_409257
