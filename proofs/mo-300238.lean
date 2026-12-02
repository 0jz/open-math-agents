import OMAStatements.S_mo_300238

open OMA.S_mo_300238

private lemma zmod6_pow_cube (a : ZMod 6) : a ^ 3 = a := by revert a; decide

private lemma zmod6_inv_eq (a b : ZMod 6) (h : a * b = 1) : b = a := by
  revert a b h
  decide

private lemma zmod6_pow_exists_fin3 (a : ZMod 6) (k : ℕ) :
    ∃ i : Fin 3, a ^ k = a ^ (i : ℕ) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases lt_or_ge k 3 with hk | hk
    · exact ⟨⟨k, hk⟩, rfl⟩
    · obtain ⟨i, hi⟩ := ih (k - 2) (by omega)
      refine ⟨i, ?_⟩
      have hk2 : k = (k - 3) + 3 := by omega
      have hk2' : k - 2 = (k - 3) + 1 := by omega
      rw [hk2, pow_add, zmod6_pow_cube, ← pow_succ, ← hk2', hi]

private lemma isIntegerPower_entry {s v : Matrix (Fin 1) (Fin 1) (ZMod 6)}
    (h : IsIntegerPower s v) : ∃ i : Fin 3, v 0 0 = (s 0 0) ^ (i : ℕ) := by
  have hentry : ∀ (m : Matrix (Fin 1) (Fin 1) (ZMod 6)) (k : ℕ), (m ^ k) 0 0 = (m 0 0) ^ k := by
    intro m k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_one, ih, pow_succ]
  rcases h with ⟨k, rfl⟩ | ⟨b, hab, _, k, rfl⟩
  · rw [hentry]
    exact zmod6_pow_exists_fin3 (s 0 0) k
  · have h1 : s 0 0 * b 0 0 = 1 := by
      have := congrArg (fun m : Matrix (Fin 1) (Fin 1) (ZMod 6) => m 0 0) hab
      simpa [Matrix.mul_apply, Fin.sum_univ_one] using this
    rw [hentry, zmod6_inv_eq (s 0 0) (b 0 0) h1]
    exact zmod6_pow_exists_fin3 (s 0 0) k

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_300238.main) := by
  intro hmain
  obtain ⟨s, t, hrep⟩ := hmain 2 3 1 Nat.prime_two Nat.prime_three Nat.one_pos
  have hdec : ∀ a b : ZMod 6, ∃ c : ZMod 6, ∀ i j : Fin 3, c ≠ a ^ (i : ℕ) * b ^ (j : ℕ) := by
    decide
  obtain ⟨c, hc⟩ := hdec (s 0 0) (t 0 0)
  obtain ⟨s₁, t₁, s₂, t₂, s₃, hs₁, ht₁, hs₂, ht₂, hs₃, hxeq⟩ := hrep (Matrix.of fun _ _ => c)
  obtain ⟨i₁, hi₁⟩ := isIntegerPower_entry hs₁
  obtain ⟨j₁, hj₁⟩ := isIntegerPower_entry ht₁
  obtain ⟨i₂, hi₂⟩ := isIntegerPower_entry hs₂
  obtain ⟨j₂, hj₂⟩ := isIntegerPower_entry ht₂
  obtain ⟨i₃, hi₃⟩ := isIntegerPower_entry hs₃
  have h00 := congrArg (fun m : Matrix (Fin 1) (Fin 1) (ZMod 6) => m 0 0) hxeq
  simp only [Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_one, hi₁, hj₁, hi₂, hj₂, hi₃] at h00
  have hpow : (s 0 0) ^ (i₁ : ℕ) * (t 0 0) ^ (j₁ : ℕ) * (s 0 0) ^ (i₂ : ℕ) *
      (t 0 0) ^ (j₂ : ℕ) * (s 0 0) ^ (i₃ : ℕ) =
      (s 0 0) ^ ((i₁ : ℕ) + (i₂ : ℕ) + (i₃ : ℕ)) * (t 0 0) ^ ((j₁ : ℕ) + (j₂ : ℕ)) := by
    ring
  rw [hpow] at h00
  obtain ⟨i, hi⟩ := zmod6_pow_exists_fin3 (s 0 0) ((i₁ : ℕ) + (i₂ : ℕ) + (i₃ : ℕ))
  obtain ⟨j, hj⟩ := zmod6_pow_exists_fin3 (t 0 0) ((j₁ : ℕ) + (j₂ : ℕ))
  rw [hi, hj] at h00
  exact hc i j h00
