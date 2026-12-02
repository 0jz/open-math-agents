import OMAStatements.S_arxiv_2308_02649
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2308_02649.main := by
  intro n σ hσ i hi
  have hrev : ∀ x : Fin (2 * n), (x : ℕ) + (Fin.rev x : ℕ) = 2 * n - 1 := by
    intro x
    have hx := x.isLt
    rw [Fin.val_rev]
    omega
  have hne_rev : ∀ x : Fin (2 * n), Fin.rev x ≠ x := by
    intro x h
    have h1 := hrev x
    have hx := x.isLt
    rw [h] at h1
    omega
  have hclaim : σ (Fin.rev i) = Fin.rev (σ i) := by
    by_contra hcl
    let μ : Fin (2 * n) → ℤ :=
      fun x => if x = σ i then 1 else if x = Fin.rev (σ i) then -1 else 0
    have m1 : μ (σ i) = 1 := if_pos rfl
    have m2 : μ (Fin.rev (σ i)) = -1 := by
      show (if Fin.rev (σ i) = σ i then (1 : ℤ) else
        if Fin.rev (σ i) = Fin.rev (σ i) then -1 else 0) = -1
      rw [if_neg (hne_rev _), if_pos rfl]
    have m0 : ∀ x, x ≠ σ i → x ≠ Fin.rev (σ i) → μ x = 0 := by
      intro x h1 h2
      show (if x = σ i then (1 : ℤ) else if x = Fin.rev (σ i) then -1 else 0) = 0
      rw [if_neg h1, if_neg h2]
    have hμ : μ ∈ OMA.S_arxiv_2308_02649.X0 n := by
      refine ⟨0, fun a _ => ?_⟩
      by_cases h1 : a = σ i
      · rw [h1, m1, m2]
        norm_num
      · by_cases h2 : a = Fin.rev (σ i)
        · rw [h2, Fin.rev_rev, m1, m2]
          norm_num
        · have h3 : Fin.rev a ≠ σ i := fun h => h2 (by rw [← h, Fin.rev_rev])
          have h4 : Fin.rev a ≠ Fin.rev (σ i) := fun h => h1 (Fin.rev_injective h)
          rw [m0 a h1 h2, m0 _ h3 h4]
          norm_num
    obtain ⟨w, hw⟩ := hσ μ hμ
    have hw' : ∀ a : Fin (2 * n), (a : ℕ) < n → μ (σ a) + μ (σ (Fin.rev a)) = w := hw
    have hw1 := hw' i hi
    have e1 : μ (σ (Fin.rev i)) = 0 :=
      m0 _ (fun h => hne_rev i (σ.injective h)) hcl
    rw [m1, e1] at hw1
    obtain ⟨b, hb⟩ : ∃ b, σ b = Fin.rev (σ i) := ⟨σ.symm _, σ.apply_symm_apply _⟩
    have hb_ne : b ≠ Fin.rev i := by
      intro h
      rw [h] at hb
      exact hcl hb
    have e2 : μ (σ (Fin.rev b)) = 0 := by
      apply m0
      · intro h
        apply hb_ne
        have h5 := σ.injective h
        rw [← h5, Fin.rev_rev]
      · intro h
        rw [← hb] at h
        exact hne_rev b (σ.injective h)
    have hsum := hrev b
    by_cases hbn : (b : ℕ) < n
    · have hw2 := hw' b hbn
      rw [hb, m2, e2] at hw2
      omega
    · have hbn' : ((Fin.rev b : Fin (2 * n)) : ℕ) < n := by omega
      have hw2 := hw' _ hbn'
      rw [Fin.rev_rev, hb, m2, e2] at hw2
      omega
  rw [hclaim]
  have h1 := hrev (σ i)
  omega
