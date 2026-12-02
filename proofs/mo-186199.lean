import OMAStatements.S_mo_186199
import Mathlib

namespace OMA.W253

open OMA.S_mo_186199

theorem le_bound {n : ℕ} (d : I n → I n → ℕ) (i j : I n) : d i j ≤ bound d := by
  unfold bound
  exact Finset.le_sup (f := fun p : I n × I n => d p.1 p.2) (Finset.mem_univ (i, j))

def toQ {n : ℕ} (d : I n → I n → ℕ) (v : {v : Board d // Admissible d v}) :
    Quotient (shiftSetoid d) :=
  Quotient.mk (shiftSetoid d) ⟨fun i => (v.1 i).val, v.2.1⟩

theorem toQ_inj {n : ℕ} (d : I n → I n → ℕ) : Function.Injective (toQ d) := by
  rintro ⟨v, hv, i0, hi0⟩ ⟨w, hw, j0, hj0⟩ h
  have h' := Quotient.exact h
  obtain ⟨c, hc⟩ := h'
  have h1 := hc i0
  have h2 := hc j0
  simp only at h1 h2
  have hc0 : c = 0 := by
    rw [hi0] at h1
    rw [hj0] at h2
    push_cast at h1 h2
    omega
  apply Subtype.ext
  funext i
  apply Fin.ext
  have h3 := hc i
  subst hc0
  show (v i).val = (w i).val
  have h4 : ((v i).val : ℤ) = ((w i).val : ℤ) + 0 := h3
  omega

theorem toQ_surj {n : ℕ} (d : I n → I n → ℕ) : Function.Surjective (toQ d) := by
  intro q
  induction q using Quotient.inductionOn with
  | _ t =>
  obtain ⟨t, ht⟩ := t
  obtain ⟨i0, -, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (I n)) t
    ⟨0, Finset.mem_univ _⟩
  have hb : ∀ i, t i - t i0 < bound d + 1 := by
    intro i
    have := (ht i i0).1
    have := le_bound d i i0
    omega
  refine ⟨⟨fun i => ⟨t i - t i0, hb i⟩, ?_, i0, by simp⟩, ?_⟩
  · intro i j
    have := ht i j
    have := hmin i (Finset.mem_univ _)
    have := hmin j (Finset.mem_univ _)
    simp only
    omega
  · apply Quotient.sound
    refine ⟨-(t i0 : ℤ), ?_⟩
    intro i
    have := hmin i (Finset.mem_univ _)
    simp only
    omega

theorem aux (n : ℕ) (d : I n → I n → ℕ) :
    Nat.card (Quotient (shiftSetoid d)) = answer d := by
  classical
  rw [← Nat.card_congr (Equiv.ofBijective (toQ d) ⟨toQ_inj d, toQ_surj d⟩)]
  unfold answer
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

end OMA.W253

theorem OMA.solution : type_of% @OMA.S_mo_186199.main :=
  fun n d _ _ _ => OMA.W253.aux n d
