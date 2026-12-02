import OMAStatements.S_mo_480027
import Mathlib

theorem OMA.aux480027_s0 : OMA.S_mo_480027.s 0 = 1 := by
  classical
  unfold OMA.S_mo_480027.s
  have h1 : (fun n : ℕ => 0 < n ∧ Squarefree n) 1 := ⟨Nat.one_pos, squarefree_one⟩
  have hc : Nat.count (fun n : ℕ => 0 < n ∧ Squarefree n) 1 = 0 := by
    rw [Nat.count_succ]; simp
  have := Nat.nth_count (p := fun n : ℕ => 0 < n ∧ Squarefree n) (n := 1) h1
  rw [hc] at this
  rw [this]; simp

theorem OMA.aux480027_card (R K : ℕ) :
    (OMA.S_mo_480027.values R (K + 1)).card ≤ (R + 1) ^ K := by
  classical
  unfold OMA.S_mo_480027.values
  have hsub : (Finset.univ.image fun a : Fin (K + 1) → Fin (R + 1) =>
      Int.fract (∑ i : Fin (K + 1), (a i : ℕ) * OMA.S_mo_480027.s i)) ⊆
      (Finset.univ.image fun b : Fin K → Fin (R + 1) =>
      Int.fract (∑ i : Fin K, (b i : ℕ) * OMA.S_mo_480027.s (i.succ : Fin (K + 1)))) := by
    intro y hy
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hy ⊢
    obtain ⟨a, rfl⟩ := hy
    refine ⟨fun i => a i.succ, ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, OMA.aux480027_s0, mul_one]
    rw [Int.fract_natCast_add]
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin K → Fin (R + 1))).card := Finset.card_image_le
    _ = (R + 1) ^ K := by simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_480027.main) := by
  rintro ⟨c, hc, N, h⟩
  have h1 := h (N + 1) (N + 1) (by omega) (by omega) (by omega) (by omega)
  have h2 := OMA.aux480027_card (N + 1) N
  have h3 : ((OMA.S_mo_480027.values (N + 1) (N + 1)).card : ℝ) ≤ ((N + 2 : ℕ) : ℝ) ^ N := by
    exact_mod_cast h2
  have hpos : (0 : ℝ) < ((N + 2 : ℕ) : ℝ) ^ N := by positivity
  have h4 : c * ((N + 2 : ℕ) : ℝ) ^ (N + 1) ≤ ((N + 2 : ℕ) : ℝ) ^ N := le_trans h1 h3
  rw [pow_succ] at h4
  have h5 : c * ((N + 2 : ℕ) : ℝ) ≤ 1 := by
    by_contra hh
    push Not at hh
    nlinarith
  have h6 : (2 : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  nlinarith
