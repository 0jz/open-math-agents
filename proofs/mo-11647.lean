import OMAStatements.S_mo_11647
import Mathlib

open OMA.S_mo_11647
private def point {V : Type} (v : V) (n : ℕ) : Formula V := .conj (.ltNum v (n+1)) (.neg (.ltNum v n))
private lemma point_spec {V : Type} (v : V) (n : ℕ) (a : V → ℕ) : (point v n).Holds a ↔ a v = n := by
  change (_ < _ ∧ ¬ _ < _) ↔ _
  omega
private lemma unary (A : Finset ℕ) : ∃ p : Formula Unit, ∀ x, p.Holds (one x) ↔ x ∈ A := by
  induction A using Finset.induction_on with
  | empty => exact ⟨.falsum, by simp [Formula.Holds]⟩
  | @insert a A ha ih =>
    obtain ⟨p,hp⟩ := ih
    exact ⟨.disj (point () a) p, fun x => by simp [Formula.Holds, point_spec, hp, one]⟩
private lemma binary (E : Finset (ℕ × ℕ)) : ∃ q : Formula Bool, ∀ x y, q.Holds (two x y) ↔ (x,y) ∈ E := by
  induction E using Finset.induction_on with
  | empty => exact ⟨.falsum, by simp [Formula.Holds]⟩
  | @insert e E he ih =>
    obtain ⟨q,hq⟩ := ih
    rcases e with ⟨a,b⟩
    refine ⟨.disj (.conj (point false a) (point true b)) q, ?_⟩
    intro x y
    simp [Formula.Holds, point_spec, hq, two, Prod.mk.injEq]

theorem OMA.solution : type_of% @OMA.S_mo_11647.main := by
  classical
  refine ⟨unary, binary, ?_⟩
  intro n R
  let E := ((Finset.range n).product (Finset.range n)).filter (fun z => if h : z.1 < n ∧ z.2 < n then R ⟨z.1,h.1⟩ ⟨z.2,h.2⟩ else False)
  obtain ⟨q,hq⟩ := binary E
  refine ⟨.ltNum () n, q, fun _ => Iff.rfl, ?_⟩
  intro i j
  rw [hq]
  simp [E, i.isLt, j.isLt]
