import OMAStatements.S_arxiv_2307_01356
import Mathlib

namespace OMA.S_arxiv_2307_01356.Aux

open Finset OMA.S_arxiv_2307_01356

/-- weight of one block -/
noncomputable def w (k : ℕ) (p : ℝ) (s : Finset (Fin k)) : ℝ :=
  p ^ s.card * (1 - p) ^ (k - s.card)

/-- weight of one block divided by its size -/
noncomputable def g (k : ℕ) (p : ℝ) (s : Finset (Fin k)) : ℝ :=
  w k p s / s.card

/-- total `g`-weight of the blocks containing `j` -/
noncomputable def c (k : ℕ) (p : ℝ) (j : Fin k) : ℝ :=
  ∑ s : Finset (Fin k), if j ∈ s then g k p s else 0

lemma c_symm (k : ℕ) (p : ℝ) (j j' : Fin k) : c k p j = c k p j' := by
  unfold c
  refine Fintype.sum_equiv (Equiv.finsetCongr (Equiv.swap j j')) _ _ ?_
  intro s
  have h1 : (j' ∈ (Equiv.finsetCongr (Equiv.swap j j')) s) ↔ j ∈ s := by
    rw [Equiv.finsetCongr_apply, Finset.mem_map_equiv]
    simp
  have h2 : g k p ((Equiv.finsetCongr (Equiv.swap j j')) s) = g k p s := by
    simp [g, w, Equiv.finsetCongr_apply]
  rw [h2]
  by_cases hj : j ∈ s
  · rw [if_pos hj, if_pos (h1.mpr hj)]
  · rw [if_neg hj, if_neg (fun h => hj (h1.mp h))]

lemma sum_w (k : ℕ) (p : ℝ) : ∑ s : Finset (Fin k), w k p s = 1 := by
  have h := Fintype.sum_pow_mul_eq_add_pow (Fin k) p (1 - p)
  simpa [w] using h

lemma sum_c (k : ℕ) (p : ℝ) : ∑ j : Fin k, c k p j = 1 - (1 - p) ^ k := by
  unfold c
  rw [Finset.sum_comm]
  have h : ∀ s : Finset (Fin k), (∑ j : Fin k, if j ∈ s then g k p s else 0)
      = w k p s - if s = ∅ then w k p ∅ else 0 := by
    intro s
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    by_cases hs : s = ∅
    · subst hs
      simp
    · rw [if_neg hs, sub_zero]
      have : (s.card : ℝ) ≠ 0 := by
        exact_mod_cast Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
      unfold g
      field_simp
  rw [Finset.sum_congr rfl (fun s _ => h s), Finset.sum_sub_distrib, sum_w]
  simp [w]

lemma c_eq (k : ℕ) (p : ℝ) (j : Fin k) : c k p j = (1 - (1 - p) ^ k) / k := by
  have h := sum_c k p
  have h2 : ∑ j' : Fin k, c k p j' = k * c k p j := by
    rw [Finset.sum_congr rfl (fun j' _ => c_symm k p j' j)]
    simp
  have hk : (k : ℝ) ≠ 0 := by
    have : 0 < k := j.pos
    positivity
  rw [eq_div_iff hk, mul_comm, ← h2, h]

lemma prod_c (n k : ℕ) (p : ℝ) (z : Fin n → Fin k) :
    ∑ x : Fin n → Finset (Fin k), (if ∀ i, z i ∈ x i then ∏ i, g k p (x i) else 0)
      = ∏ i, c k p (z i) := by
  unfold c
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : ∀ i, z i ∈ x i
  · rw [if_pos h]
    exact Finset.prod_congr rfl (fun i _ => (if_pos (h i)).symm)
  · rw [if_neg h]
    push_neg at h
    obtain ⟨i, hi⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).symm

lemma g_nonneg (k : ℕ) (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (s : Finset (Fin k)) :
    0 ≤ g k p s := by
  unfold g w
  have : 0 ≤ 1 - p := by linarith
  positivity

lemma g_mul_le (k : ℕ) (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (s : Finset (Fin k)) :
    g k p s * s.card ≤ w k p s := by
  have hw : 0 ≤ w k p s := by
    unfold w
    have : 0 ≤ 1 - p := by linarith
    positivity
  unfold g
  by_cases hs : (s.card : ℝ) = 0
  · rw [hs]
    simpa using hw
  · rw [div_mul_cancel₀ _ hs]

lemma weight_eq (n k : ℕ) (p : ℝ) (x : Fin n → Finset (Fin k)) :
    p ^ (∑ i, (x i).card) * (1 - p) ^ (n * k - ∑ i, (x i).card) = ∏ i, w k p (x i) := by
  unfold w
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
  have h1 : ∑ i : Fin n, (k - (x i).card) + ∑ i, (x i).card = n * k := by
    rw [← Finset.sum_add_distrib]
    have h2 : ∀ i : Fin n, k - (x i).card + (x i).card = k := fun i =>
      Nat.sub_add_cancel (by simpa using Finset.card_le_univ (x i))
    simp [h2]
  have h3 : ∑ i : Fin n, (k - (x i).card) = n * k - ∑ i, (x i).card := by omega
  rw [h3]

lemma key (n k : ℕ) (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (A : Finset (Fin n → Fin k)) :
    ∑ z ∈ A, ∏ i, c k p (z i) ≤ muP n k p (upClosure (embed A)) := by
  classical
  have hmu : muP n k p (upClosure (embed A)) = ∑ x : Fin n → Finset (Fin k),
      if x ∈ upClosure (embed A) then ∏ i, w k p (x i) else 0 := by
    unfold muP
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    exact Finset.sum_congr rfl fun x _ => weight_eq n k p x
  have h0 : ∑ z ∈ A, ∏ i, c k p (z i)
      = ∑ z ∈ A, ∑ x : Fin n → Finset (Fin k),
          (if ∀ i, z i ∈ x i then ∏ i, g k p (x i) else 0) :=
    Finset.sum_congr rfl fun z _ => (prod_c n k p z).symm
  rw [hmu, h0, Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  by_cases hx : x ∈ upClosure (embed A)
  · rw [if_pos hx]
    have hcard : (A.filter (fun z => ∀ i, z i ∈ x i)).card ≤ ∏ i, (x i).card := by
      rw [← Fintype.card_piFinset]
      apply Finset.card_le_card
      intro z hz
      rw [Finset.mem_filter] at hz
      rw [Fintype.mem_piFinset]
      exact hz.2
    have hcard' : (((A.filter (fun z => ∀ i, z i ∈ x i)).card : ℕ) : ℝ)
        ≤ ∏ i, ((x i).card : ℝ) := by
      exact_mod_cast hcard
    calc (((A.filter (fun z => ∀ i, z i ∈ x i)).card : ℕ) : ℝ) * ∏ i, g k p (x i)
        ≤ (∏ i, ((x i).card : ℝ)) * ∏ i, g k p (x i) :=
          mul_le_mul_of_nonneg_right hcard'
            (Finset.prod_nonneg fun i _ => g_nonneg k p hp hp1 _)
      _ = ∏ i, (g k p (x i) * (x i).card) := by
          rw [Finset.prod_mul_distrib, mul_comm]
      _ ≤ ∏ i, w k p (x i) :=
          Finset.prod_le_prod
            (fun i _ => mul_nonneg (g_nonneg k p hp hp1 _) (Nat.cast_nonneg _))
            (fun i _ => g_mul_le k p hp hp1 _)
  · rw [if_neg hx]
    have hemp : A.filter (fun z => ∀ i, z i ∈ x i) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro z hz hzx
      apply hx
      unfold upClosure embed
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun i => {z i}, ?_, fun i => ?_⟩
      · exact Finset.mem_image.mpr ⟨z, hz, rfl⟩
      · exact Finset.singleton_subset_iff.mpr (hzx i)
    rw [hemp]
    simp

end OMA.S_arxiv_2307_01356.Aux

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_01356.main := by
  intro k n p hp hp1 A
  have key := OMA.S_arxiv_2307_01356.Aux.key n k p hp hp1 A
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simpa using key
    · have hn' : n ≠ 0 := hn.ne'
      simp [hn']
  · have hD : 0 < 1 - (1 - p) ^ k := by
      have : (1 - p) ^ k < 1 := pow_lt_one₀ (by linarith) (by linarith) hk.ne'
      linarith
    have hc : ∑ z ∈ A, ∏ i, OMA.S_arxiv_2307_01356.Aux.c k p (z i)
        = A.card * ((1 - (1 - p) ^ k) / k) ^ n := by
      simp only [OMA.S_arxiv_2307_01356.Aux.c_eq, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, Finset.sum_const, nsmul_eq_mul]
    rw [hc] at key
    rw [le_div_iff₀ (pow_pos hD n)]
    calc (A.card : ℝ) / (k : ℝ) ^ n * (1 - (1 - p) ^ k) ^ n
        = A.card * ((1 - (1 - p) ^ k) / k) ^ n := by
          rw [div_pow]
          ring
      _ ≤ _ := key
