import OMAStatements.S_arxiv_1805_02126
import Mathlib

namespace OMA.S_arxiv_1805_02126

lemma even_sum (j : ℕ) (hj : 1 ≤ j) :
    ∑ k ∈ (Finset.range (2 * j + 1)).filter Even, (2 * j).choose k = 2 ^ (2 * j - 1) := by
  have h1 := Int.alternating_sum_range_choose_of_ne (n := 2 * j) (by omega)
  have h2 := Nat.sum_range_choose (2 * j)
  have h3 := Finset.sum_filter_add_sum_filter_not (Finset.range (2 * j + 1)) Even
    (fun k => (2 * j).choose k)
  have h4 : ∑ k ∈ Finset.range (2 * j + 1), (-1 : ℤ) ^ k * ((2 * j).choose k : ℤ)
      = ((∑ k ∈ (Finset.range (2 * j + 1)).filter Even, (2 * j).choose k : ℕ) : ℤ)
        - ((∑ k ∈ (Finset.range (2 * j + 1)).filter (fun k => ¬ Even k), (2 * j).choose k : ℕ) : ℤ) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (2 * j + 1)) Even]
    push_cast
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · apply Finset.sum_congr rfl
      intro k hk
      rw [(Finset.mem_filter.1 hk).2.neg_one_pow]; simp
    · apply Finset.sum_congr rfl
      intro k hk
      have := (Finset.mem_filter.1 hk).2
      rw [Nat.not_even_iff_odd] at this
      rw [this.neg_one_pow]; simp
  have h5 : (2 : ℕ) ^ (2 * j) = 2 * 2 ^ (2 * j - 1) := by
    rw [← pow_succ']; congr 1; omega
  have h2' : (∑ k ∈ (Finset.range (2 * j + 1)).filter Even, (2 * j).choose k)
      + (∑ k ∈ (Finset.range (2 * j + 1)).filter (fun k => ¬ Even k), (2 * j).choose k)
      = 2 ^ (2 * j) := by rw [h3]; exact h2
  rw [h4] at h1
  omega

lemma inj_sum (j m : ℕ) (hj : 1 ≤ j) (g : Fin m → ℕ) (hg : Function.Injective g)
    (he : ∀ i, Even (g i)) : ∑ i, (2 * j).choose (g i) ≤ 2 ^ (2 * j - 1) := by
  rw [← even_sum j hj]
  rw [← Finset.sum_image (f := fun k => (2 * j).choose k) (s := Finset.univ) (g := g)
    (fun a _ b _ h => hg h)]
  rw [← Finset.sum_filter_of_ne (p := fun k => k < 2 * j + 1)]
  · apply Finset.sum_le_sum_of_subset
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hk ⊢
    obtain ⟨⟨i, rfl⟩, h⟩ := hk
    exact ⟨Finset.mem_range.2 h, he i⟩
  · intro k _ hne
    by_contra h
    exact hne (Nat.choose_eq_zero_of_lt (by omega))

theorem sol : ∀ N : ℕ, Even N → 6 ≤ N →
    (∀ j : Fin (N / 2 - 2), ∑ i ∈ Finset.univ.erase j, |M N i j| < |M N j j|) ∧
      (M N).det ≠ 0 := by
  intro N hN h6
  have hcol : ∀ j : Fin (N / 2 - 2), ∑ i ∈ Finset.univ.erase j, |M N i j| < |M N j j| := by
    intro j
    have hj : 1 ≤ j.val + 1 := by omega
    have hNe : N % 2 = 0 := Nat.even_iff.1 hN
    set J := j.val + 1 with hJ
    have hA := inj_sum J (N / 2 - 2) hj (fun i => 2 * (i.val + 1))
      (fun a b h => Fin.ext (by simp at h; omega)) (fun i => ⟨i.val + 1, by ring⟩)
    have hB := inj_sum J (N / 2 - 2) hj (fun i => N - 2 - 2 * (i.val + 1))
      (fun a b h => by
        have := a.2; have := b.2; simp at h; apply Fin.ext; omega)
      (fun i => by
        have := i.2
        exact ⟨(N - 2 - 2 * (i.val + 1)) / 2, by omega⟩)
    have hpow : (4 : ℝ) ≤ 2 ^ (2 * J) := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (2 * J) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hE : (2 : ℝ) ^ (2 * J) = 2 * 2 ^ (2 * J - 1) := by
      rw [← pow_succ']; congr 1 <;> omega
    have hAr : ∑ i : Fin (N / 2 - 2), ((2 * J).choose (2 * (i.val + 1)) : ℝ) ≤ 2 ^ (2 * J - 1) := by
      exact_mod_cast hA
    have hBr : ∑ i : Fin (N / 2 - 2), ((2 * J).choose (N - 2 - 2 * (i.val + 1)) : ℝ) ≤ 2 ^ (2 * J - 1) := by
      exact_mod_cast hB
    have hdiag : |M N j j| ≥ 2 ^ (2 * J + 1) - 2 := by
      have hc : (0 : ℝ) ≤ ((2 * J).choose (N - 2 - 2 * (j.val + 1)) : ℝ) := Nat.cast_nonneg _
      have : M N j j = ((2 * J).choose (2 * J) : ℝ) - ((2 * J).choose (N - 2 - 2 * (j.val + 1)) : ℝ)
          + (1 - 2 ^ (2 * J + 1)) := by
        simp [M, hJ]
      rw [this, Nat.choose_self]
      apply le_trans _ (neg_le_abs _)
      push_cast
      linarith
    have hoff : ∀ i ∈ Finset.univ.erase j, |M N i j| ≤
        ((2 * J).choose (2 * (i.val + 1)) : ℝ) + ((2 * J).choose (N - 2 - 2 * (i.val + 1)) : ℝ) := by
      intro i hi
      have hne : i ≠ j := Finset.ne_of_mem_erase hi
      have : M N i j = ((2 * J).choose (2 * (i.val + 1)) : ℝ)
          - ((2 * J).choose (N - 2 - 2 * (i.val + 1)) : ℝ) := by
        have : ¬ (2 * (i.val + 1) = 2 * (j.val + 1)) := by
          intro h; apply hne; apply Fin.ext; omega
        have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
        simp [M, hJ, this, hne']
      rw [this]
      have h1 : (0 : ℝ) ≤ ((2 * J).choose (2 * (i.val + 1)) : ℝ) := Nat.cast_nonneg _
      have h2 : (0 : ℝ) ≤ ((2 * J).choose (N - 2 - 2 * (i.val + 1)) : ℝ) := Nat.cast_nonneg _
      rw [abs_le]; constructor <;> linarith
    calc ∑ i ∈ Finset.univ.erase j, |M N i j|
        ≤ ∑ i ∈ Finset.univ.erase j, (((2 * J).choose (2 * (i.val + 1)) : ℝ)
            + ((2 * J).choose (N - 2 - 2 * (i.val + 1)) : ℝ)) := Finset.sum_le_sum hoff
      _ ≤ ∑ i : Fin (N / 2 - 2), (((2 * J).choose (2 * (i.val + 1)) : ℝ)
            + ((2 * J).choose (N - 2 - 2 * (i.val + 1)) : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            (fun i _ _ => by positivity)
      _ = _ := Finset.sum_add_distrib
      _ < |M N j j| := by
          have : (2 : ℝ) ^ (2 * J + 1) = 2 * 2 ^ (2 * J) := by ring
          linarith
  refine ⟨hcol, ?_⟩
  exact det_ne_zero_of_sum_col_lt_diag (fun k => by simpa using hcol k)

end OMA.S_arxiv_1805_02126

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_02126.main := OMA.S_arxiv_1805_02126.sol
