import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2_H2_R2_H2_R1

theorem OMA.aux_main : ∀ k N p : ℕ, 2 ≤ k → 2 * N < p → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
    ∃ E : Finset (ZMod p), E.card = S.card ∧
      ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E := by
  intro k N p hk hp S hS hfree
  have hb : ∀ x ∈ S, 1 ≤ x ∧ x ≤ N := fun x hx => Finset.mem_Icc.mp (hS hx)
  have hinj : Set.InjOn (fun x : ℕ => (x : ZMod p)) (S : Set ℕ) := by
    intro x hx y hy hxy
    have h1 : x ≡ y [MOD p] := (ZMod.natCast_eq_natCast_iff x y p).mp hxy
    have hx' := hb x hx
    have hy' := hb y hy
    exact Nat.ModEq.eq_of_lt_of_lt h1 (by omega) (by omega)
  refine ⟨S.image (fun x : ℕ => (x : ZMod p)), Finset.card_image_of_injOn hinj, ?_⟩
  rintro ⟨a, d, hd, hap⟩
  have hex : ∀ i : ℕ, ∃ x : ℕ, i < k → x ∈ S ∧ (x : ZMod p) = a + (i : ZMod p) * d := by
    intro i
    by_cases hi : i < k
    · obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp (hap i hi)
      exact ⟨x, fun _ => ⟨hx, hxe⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose f hf using hex
  -- consecutive differences are congruent to d
  have hdiff : ∀ i, i + 1 < k → (((f (i + 1) : ℤ) - (f i : ℤ) : ℤ) : ZMod p) = d := by
    intro i hi
    have h1 := (hf (i + 1) hi).2
    have h2 := (hf i (by omega)).2
    push_cast
    rw [h1, h2]
    push_cast
    ring
  have hbd : ∀ i, i < k → (1 : ℤ) ≤ (f i : ℤ) ∧ (f i : ℤ) ≤ (N : ℤ) := by
    intro i hi
    have := hb (f i) (hf i hi).1
    exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
  have heq : ∀ i, i + 1 < k → (f (i + 1) : ℤ) - (f i : ℤ) = (f 1 : ℤ) - (f 0 : ℤ) := by
    intro i hi
    have h1 := hdiff i hi
    have h0 : (((f 1 : ℤ) - (f 0 : ℤ) : ℤ) : ZMod p) = d := hdiff 0 (by omega)
    have hz : ((((f (i + 1) : ℤ) - (f i : ℤ)) - ((f 1 : ℤ) - (f 0 : ℤ)) : ℤ) : ZMod p) = 0 := by
      rw [Int.cast_sub, h1, h0, sub_self]
    have hdvd : (p : ℤ) ∣ ((f (i + 1) : ℤ) - (f i : ℤ)) - ((f 1 : ℤ) - (f 0 : ℤ)) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz
    have b1 := hbd (i + 1) hi
    have b2 := hbd i (by omega)
    have b3 := hbd 1 (by omega)
    have b4 := hbd 0 (by omega)
    have habs : |((f (i + 1) : ℤ) - (f i : ℤ)) - ((f 1 : ℤ) - (f 0 : ℤ))| < (p : ℤ) := by
      rw [abs_lt]
      have hp' : (2 : ℤ) * N < p := by exact_mod_cast hp
      constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2]
    have := Int.eq_zero_of_abs_lt_dvd hdvd habs
    linarith
  have hne : (f 1 : ℤ) - (f 0 : ℤ) ≠ 0 := by
    intro h0
    have h1 : (((f 1 : ℤ) - (f 0 : ℤ) : ℤ) : ZMod p) = d := hdiff 0 (by omega)
    rw [h0] at h1
    exact hd (by rw [← h1]; simp)
  have hlin : ∀ i, i < k → (f i : ℤ) = (f 0 : ℤ) + (i : ℤ) * ((f 1 : ℤ) - (f 0 : ℤ)) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have h1 := heq i hi
      have h2 := ih (by omega)
      push_cast
      linarith
  apply hfree
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · -- decreasing: start from the last term
    refine ⟨f (k - 1), f 0 - f 1, ?_, ?_⟩
    · have : (f 1 : ℤ) < f 0 := by linarith
      have : f 1 < f 0 := by exact_mod_cast this
      omega
    · intro i hi
      have hmem := (hf (k - 1 - i) (by omega)).1
      have e1 := hlin (k - 1 - i) (by omega)
      have e2 := hlin (k - 1) (by omega)
      have hle : f 1 ≤ f 0 := by
        have : (f 1 : ℤ) < f 0 := by linarith
        exact_mod_cast this.le
      have hcast : ((k - 1 - i : ℕ) : ℤ) = ((k - 1 : ℕ) : ℤ) - (i : ℤ) := by
        have : i ≤ k - 1 := by omega
        push_cast [Nat.cast_sub this]
        ring
      have hfin : (f (k - 1) + i * (f 0 - f 1) : ℕ) = f (k - 1 - i) := by
        have : ((f (k - 1) + i * (f 0 - f 1) : ℕ) : ℤ) = (f (k - 1 - i) : ℤ) := by
          push_cast [Nat.cast_sub hle]
          rw [e1, e2, hcast]
          ring
        exact_mod_cast this
      rw [hfin]; exact hmem
  · refine ⟨f 0, f 1 - f 0, ?_, ?_⟩
    · have : (f 0 : ℤ) < f 1 := by linarith
      have : f 0 < f 1 := by exact_mod_cast this
      omega
    · intro i hi
      have hmem := (hf i hi).1
      have e1 := hlin i hi
      have hle : f 0 ≤ f 1 := by
        have : (f 0 : ℤ) < f 1 := by linarith
        exact_mod_cast this.le
      have hfin : (f 0 + i * (f 1 - f 0) : ℕ) = f i := by
        have : ((f 0 + i * (f 1 - f 0) : ℕ) : ℤ) = (f i : ℤ) := by
          push_cast [Nat.cast_sub hle]
          rw [e1]
        exact_mod_cast this
      rw [hfin]; exact hmem

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2_H2_R2_H2_R1.H1 := OMA.aux_main
