import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R1_H1_R3
import Mathlib

/-!
# Proof of Strict Color-Class Cardinality Bound (`R1.H2.R3.H1.R2.H1.R2.H1.R1.H1.R3.H2`)

For any prime `p` and any coloring `g : ZMod p → ℕ` without a monochromatic 4-term arithmetic
progression of nonzero common difference, every color class `{x : ZMod p | g x = s}` has size
strictly less than `p`.
-/

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R1_H1_R3.H2 := by
  intro p q hp g hfree s
  have hprime : p.Prime := hp.out
  haveI : NeZero p := ⟨hprime.ne_zero⟩
  haveI : Fact (1 < p) := ⟨hprime.one_lt⟩
  have h1ne0 : (1 : ZMod p) ≠ 0 := one_ne_zero
  have hle : (Finset.univ.filter (fun x : ZMod p => g x = s)).card ≤ p := by
    calc (Finset.univ.filter (fun x : ZMod p => g x = s)).card
        ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_filter_le _ _
      _ = p := by rw [Finset.card_univ, ZMod.card]
  by_contra hlt
  have heq : (Finset.univ.filter (fun x : ZMod p => g x = s)).card =
      (Finset.univ : Finset (ZMod p)).card := by
    rw [Finset.card_univ, ZMod.card]
    omega
  have hfilter : Finset.univ.filter (fun x : ZMod p => g x = s) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) heq.ge
  have hconst : ∀ x : ZMod p, g x = s := by
    intro x
    have hx : x ∈ Finset.univ.filter (fun y : ZMod p => g y = s) := by
      rw [hfilter]; exact Finset.mem_univ x
    exact (Finset.mem_filter.mp hx).2
  exact hfree ⟨0, 1, h1ne0, fun i _ => by rw [hconst, hconst]⟩
