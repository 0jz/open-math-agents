import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R1_H1_R3
import Mathlib

/-!
# Proof of Color-Class Pigeonhole Bound (`R1.H2.R3.H1.R2.H1.R2.H1.R1.H1.R3.H1`)

For any prime `p` and any `q`-coloring `g : ZMod p → ℕ` without a monochromatic 4-term arithmetic
progression of nonzero step, at least two colors are required (`2 ≤ q`) and by pigeonhole some color
class `s < q` has cardinality at least `p / q`, i.e. `p ≤ q * #{x : ZMod p | g x = s}`.
-/

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R1_H1_R3.H1 := by
  intro p q hp g hg hfree
  have hprime : p.Prime := hp.out
  have : NeZero p := ⟨hprime.ne_zero⟩
  have : Fact (1 < p) := ⟨hprime.one_lt⟩
  have h1ne0 : (1 : ZMod p) ≠ 0 := one_ne_zero
  have hq2 : 2 ≤ q := by
    by_contra hqlt
    have hg0 : ∀ x : ZMod p, g x = 0 := fun x => by
      have hx := hg x
      omega
    exact hfree ⟨0, 1, h1ne0, fun i _ => by rw [hg0, hg0]⟩
  refine ⟨hq2, ?_⟩
  have hcover : (Finset.univ : Finset (ZMod p)) =
      (Finset.range q).biUnion (fun s => Finset.univ.filter (fun x : ZMod p => g x = s)) := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
      true_and, true_iff]
    exact ⟨g x, hg x, rfl⟩
  have hdisj : ((Finset.range q : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun s => Finset.univ.filter (fun x : ZMod p => g x = s)) := by
    intro s₁ _ s₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    exact hne (hx1.symm.trans hx2)
  have hsum : ∑ s ∈ Finset.range q, (Finset.univ.filter (fun x : ZMod p => g x = s)).card = p := by
    rw [← Finset.card_biUnion hdisj, ← hcover, Finset.card_univ, ZMod.card]
  by_contra hno
  push Not at hno
  have hne_q : (Finset.range q).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  have hsum_lt :
      ∑ s ∈ Finset.range q, q * (Finset.univ.filter (fun x : ZMod p => g x = s)).card <
      ∑ _s ∈ Finset.range q, p :=
    Finset.sum_lt_sum_of_nonempty hne_q (fun s hs => hno s (Finset.mem_range.mp hs))
  rw [← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum_lt
  omega
