import OMAStatements.S_oeis_a387385

namespace OMA.S_oeis_a387385

lemma oma_zero_mem_offsets (c : ℕ) : 0 ∈ compositionOffsets c := by
  by_cases hc : c = 0
  · simp [hc, compositionOffsets]
  have hs : 0 < Nat.size c := Nat.size_pos.mpr (Nat.pos_of_ne_zero hc)
  have hj : Nat.size c - 1 + 1 = Nat.size c := by omega
  refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨Nat.size c - 1, ?_, by simp [hj]⟩)
  apply List.mem_toFinset.mpr
  apply Nat.mem_bitIndices.mpr
  apply Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt
  · exact Nat.lt_size.mp (by omega)
  · simpa only [hj] using Nat.lt_size_self c

lemma oma_admissible_even_pair (k : ℕ) : Admissible ({2 * (k + 1), 0} : Finset ℕ) := by
  intro q hq
  have hq2 := hq.two_le
  by_cases he : q = 2
  · subst q
    have hz : ((2 * (k + 1) : ℕ) : ZMod 2) = 0 := by
      rw [Nat.cast_mul, ZMod.natCast_self, zero_mul]
    refine ⟨1, fun h hh => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl
    · simpa only [hz] using (zero_ne_one : (0 : ZMod 2) ≠ 1)
    · simpa only [Nat.cast_zero] using (zero_ne_one : (0 : ZMod 2) ≠ 1)
  · have hv1 : (1 : ZMod q).val = 1 := by
      simpa only [Nat.cast_one] using (ZMod.val_natCast_of_lt (n := q) (a := 1) (by omega))
    have hv2 : (2 : ZMod q).val = 2 := ZMod.val_ofNat_of_lt (n := q) (a := 2) (by omega)
    by_cases hh : ((2 * (k + 1) : ℕ) : ZMod q) = 1
    · refine ⟨2, fun h hm hc => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      have hv := congrArg ZMod.val hc
      rcases hm with rfl | rfl
      · rw [hh, hv1, hv2] at hv
        omega
      · rw [Nat.cast_zero, ZMod.val_zero, hv2] at hv
        omega
    · refine ⟨1, fun h hm hc => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact hh hc
      · have hv := congrArg ZMod.val hc
        rw [Nat.cast_zero, ZMod.val_zero, hv1] at hv
        omega

lemma oma_infinite_admissible : (Set.ofPred fun c => Admissible (compositionOffsets c)).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 2 ^ (2 * k + 1)) ?_ ?_
  · intro i j hij
    have hs := congrArg Nat.size hij
    simp only [Nat.size_pow] at hs
    omega
  · intro k
    change Admissible (compositionOffsets (2 ^ (2 * k + 1)))
    simpa [compositionOffsets, Nat.size_pow, show 2 * k + 1 + 1 = 2 * (k + 1) by omega] using
      oma_admissible_even_pair k

lemma oma_prime_translate_exists (hl : HardyLittlewood) (H : Finset ℕ)
    (h0 : 0 ∈ H) (ha : Admissible H) : {p : ℕ | PrimeTranslate H p}.Nonempty := by
  classical
  obtain ⟨N, hN⟩ := ((hl H h0 ha).eventually_ne (one_ne_zero : (1 : ℝ) ≠ 0)).exists
  have hc : primeTupleCount H N ≠ 0 := by
    intro hc
    exact hN (by simp [hc])
  change ((Finset.range (N + 1)).filter (PrimeTranslate H)).card ≠ 0 at hc
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hc)
  exact ⟨p, (Finset.mem_filter.mp hp).2⟩

end OMA.S_oeis_a387385

open OMA.S_oeis_a387385

theorem OMA.solution : type_of% @OMA.S_oeis_a387385.main := by
  intro hl n _
  let c := Nat.nth (fun c => Admissible (compositionOffsets c)) (n - 1)
  have ha : Admissible (compositionOffsets c) := Nat.nth_mem_of_infinite oma_infinite_admissible (n - 1)
  have hp : PrimeTranslate (compositionOffsets c) (a n) :=
    Nat.sInf_mem (oma_prime_translate_exists hl _ (oma_zero_mem_offsets c) ha)
  exact hp.1.ne_zero
