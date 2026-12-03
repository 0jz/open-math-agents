import OMAStatements.S_mo_470456
import Mathlib

open SimpleGraph OMA.S_mo_470456
namespace CrossAux
variable {V : Type} [Fintype V] {k : ℕ} (c : V → Fin k)
abbrev Inc := {x : V × V // c x.1 < c x.2}
abbrev Col := Fin k ⊕ Inc c
private def label (x : V × V) : Col c :=
  if h : c x.1 < c x.2 then .inr ⟨x,h⟩ else if h' : c x.2 < c x.1 then .inr ⟨(x.2,x.1),h'⟩ else .inl (c x.1)
private lemma cardCol : Fintype.card (Col c) = colorBound k c := by
  simp [Col, colorBound, Nat.card_eq_fintype_card]
private lemma upper (G H : SimpleGraph V) (hc : ∀ x y, (G ⊔ H).Adj x y → c x ≠ c y) :
    (crossed G H).chromaticNumber ≤ colorBound k c := by
  rw [← cardCol c]
  apply SimpleGraph.Colorable.chromaticNumber_le
  apply SimpleGraph.Coloring.colorable
  apply SimpleGraph.Coloring.mk (label c)
  rintro ⟨a,b⟩ ⟨d,e⟩ ⟨hn,ha⟩ he
  have ht : c a ≠ c e ∨ c b ≠ c d := ha.imp (hc _ _) (hc _ _)
  simp only [label] at he
  split at he <;> (try split at he) <;> (try split at he) <;> (try split at he) <;> simp_all <;> grind
end CrossAux

theorem OMA.solution : type_of% @OMA.S_mo_470456.main := by
  classical
  intro V _ G H
  have hh : (∃ x, rawAdjacent G H x x) ↔ ∃ a b, (G ⊔ H).Adj a b := by
    constructor
    · rintro ⟨⟨a,b⟩, h | h⟩
      · exact ⟨a,b,h⟩
      · exact ⟨b,a,h⟩
    · rintro ⟨a,b,h⟩
      exact ⟨(a,b), Or.inl h⟩
  refine ⟨hh, ?_, ?_, fun k c => CrossAux.upper c G H, ?_⟩
  · constructor
    · rintro ⟨k,f,h⟩ he
      obtain ⟨x,hx⟩ := hh.mpr he
      exact h x x hx rfl
    · intro hn
      refine ⟨1, fun _ => 0, ?_⟩
      rintro x y (h|h)
      · exact (hn ⟨_,_,h⟩).elim
      · exact (hn ⟨_,_,h⟩).elim
  · apply SimpleGraph.chromaticNumber_mono_of_hom
    exact ⟨fun v => (v,v), fun h => ⟨by simpa using h.ne, Or.inl h⟩⟩
  · intro k c hs hc
    apply le_antisymm (CrossAux.upper c G H fun a b => (hc a b).mp)
    rw [← CrossAux.cardCol c]
    let r := Function.surjInv hs
    have hr : ∀ i, c (r i) = i := Function.rightInverse_surjInv hs
    let f : CrossAux.Col c → V × V := Sum.elim (fun i => (r i,r i)) Subtype.val
    have hf : ∀ i j, i ≠ j → (crossed G H).Adj (f i) (f j) := by
      intro i j hn
      cases i with
      | inl i => cases j with
        | inl j =>
          have hij : i ≠ j := fun h => hn (congrArg Sum.inl h)
          have hrij : r i ≠ r j := by
            intro h
            apply hij
            calc
              i = c (r i) := (hr i).symm
              _ = c (r j) := congrArg c h
              _ = j := hr j
          simpa [f,crossed,rawAdjacent,hc,hr] using (show r i ≠ r j ∧ i ≠ j from ⟨hrij, hij⟩)
        | inr j => obtain ⟨⟨a,b⟩,hab⟩ := j; simp [f,crossed,rawAdjacent,hc,hr]; grind
      | inr i => cases j with
        | inl j => obtain ⟨⟨a,b⟩,hab⟩ := i; simp [f,crossed,rawAdjacent,hc,hr]; grind
        | inr j => obtain ⟨⟨a,b⟩,hab⟩ := i; obtain ⟨⟨d,e⟩,hde⟩ := j; simp_all [f,crossed,rawAdjacent,hc]; grind
    calc
      _ = (⊤ : SimpleGraph (CrossAux.Col c)).chromaticNumber := by simp
      _ ≤ _ := SimpleGraph.chromaticNumber_mono_of_hom ⟨f,fun h => hf _ _ h⟩
