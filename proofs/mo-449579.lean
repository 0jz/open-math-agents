import OMAStatements.S_mo_449579
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_449579.main := by
  intro V _ G p hp cf
  classical
  obtain ⟨H, _, maxH⟩ := SimpleGraph.exists_isTuranMaximal (V := V) hp
  have h1 : G.edgeFinset.card ≤ H.edgeFinset.card := maxH.2 cf
  have h2 : H.edgeFinset.card = (SimpleGraph.turanGraph (Fintype.card V) p).edgeFinset.card :=
    ((SimpleGraph.isTuranMaximal_iff_nonempty_iso_turanGraph hp).mp maxH).some.card_edgeFinset_eq
  have h3 := SimpleGraph.mul_card_edgeFinset_turanGraph_le (n := Fintype.card V) (r := p)
  have h4 : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [h4]
  have h5 : 2 * p * G.edgeFinset.card ≤ (p - 1) * Fintype.card V ^ 2 := by
    rw [← h2] at h3
    exact (Nat.mul_le_mul_left _ h1).trans h3
  have h6 : ((2 * p * G.edgeFinset.card : ℕ) : ℝ) ≤ (((p - 1) * Fintype.card V ^ 2 : ℕ) : ℝ) :=
    by exact_mod_cast h5
  push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hp.ne')] at h6
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  rw [show (1 - 1 / (p:ℝ)) * (Fintype.card V : ℝ) ^ 2 / 2
      = ((p:ℝ) - 1) * (Fintype.card V : ℝ) ^ 2 / (2 * p) by field_simp]
  rw [le_div_iff₀ (by positivity)]
  linarith
