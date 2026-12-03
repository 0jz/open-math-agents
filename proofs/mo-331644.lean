import OMAStatements.S_mo_331644
import Mathlib

open Equiv OMA.S_mo_331644

private lemma redList {k : ℕ} (l : List (Fin k)) : FreeGroup.reduce (l.map (fun i => (i,false))) = l.map (fun i => (i,false)) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, FreeGroup.reduce] at *
    rw [ih]
    cases xs <;> simp

private lemma wordInj {k : ℕ} : Function.Injective (@inverseWord k) := by
  intro a b h
  have hh := congrArg FreeGroup.toWord h
  simp only [inverseWord, FreeGroup.toWord_mk] at hh
  have hr (c : Perm (Fin k)) : FreeGroup.reduce (List.ofFn fun i => (c i,false)) = List.ofFn fun i => (c i,false) := by
    simpa [List.map_ofFn, Function.comp_def] using redList (List.ofFn c)
  rw [hr, hr] at hh
  exact Equiv.ext fun i => congrArg Prod.fst (congrFun (List.ofFn_injective hh) i)

private lemma laurentNZ (k : ℕ) : laurent k ≠ 0 := by
  classical
  intro h
  have he := congrArg (fun z => MonoidAlgebra.coeff z (inverseWord (1 : Perm (Fin k)))) h
  simp [laurent, Finsupp.single_apply, wordInj.eq_iff] at he

private lemma altZero {n : ℕ} (A : Degree n → Mat n) : alternatingProduct A = 0 := by
  classical
  let f := MultilinearMap.mkPiAlgebraFin ℂ (n*n+1) (Mat n)
  let g := f.alternatization
  have hd : ¬ LinearIndependent ℂ A := by
    intro hi
    have hh := hi.fintype_card_le_finrank
    simp [Mat, Degree, Module.finrank_matrix] at hh
  have hh : g A = 0 := by
    apply g.map_linearDependent
    exact hd
  simpa [g, f, MultilinearMap.alternatization_apply, alternatingProduct] using hh

theorem OMA.solution : type_of% @OMA.S_mo_331644.main := by
  intro n hn
  exact ⟨laurentNZ _, fun X Y _ => altZero _, fun _ => 1, fun _ => 0, by simp⟩
