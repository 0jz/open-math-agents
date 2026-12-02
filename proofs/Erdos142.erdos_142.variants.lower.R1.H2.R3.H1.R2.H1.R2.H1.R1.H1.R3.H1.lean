import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R1_H1_R3

theorem OMA.aux_main : ∀ (p q : ℕ) [Fact p.Prime] (g : ZMod p → ℕ), (∀ x, g x < q) →
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → g (a + (i : ZMod p) * d) = g a) →
    2 ≤ q ∧ ∃ s < q, p ≤ q * (Finset.univ.filter (fun x : ZMod p => g x = s)).card := by
  intro p q _ g hg h
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  have hq : 2 ≤ q := by
    by_contra hq
    apply h
    have hall : ∀ x : ZMod p, g x = 0 := fun x => by have := hg x; omega
    exact ⟨0, 1, one_ne_zero, fun i _ => by rw [hall, hall]⟩
  refine ⟨hq, ?_⟩
  by_contra hcon
  have hlt : ∀ s ∈ Finset.range q,
      q * (Finset.univ.filter (fun x : ZMod p => g x = s)).card < p := by
    intro s hs
    by_contra hc
    exact hcon ⟨s, Finset.mem_range.mp hs, not_lt.mp hc⟩
  have hfib := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (ZMod p)))
    (t := Finset.range q) (f := g) (fun x _ => Finset.mem_range.mpr (hg x))
  rw [Finset.card_univ, hcard] at hfib
  have hne : (Finset.range q).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hsum := Finset.sum_lt_sum_of_nonempty hne hlt
  rw [← Finset.mul_sum, ← hfib, Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
  exact lt_irrefl _ hsum

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R1_H1_R3.H1 := OMA.aux_main
