import OMAStatements.S_arxiv_2002_11999

open OMA.S_arxiv_2002_11999

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_11999.main := by
  intro a b
  let m : ℕ := min a b
  let F : Finset (ℕ × ℕ × ℕ) :=
    (Finset.range (m + 1)).biUnion fun k =>
      (Finset.range (a + b + 1 - 2 * k)).image fun j => (k, j, k)
  have hset : criticalPoints a b = (F : Set (ℕ × ℕ × ℕ)) := by
    ext ⟨x, j, y⟩
    simp only [criticalPoints, Set.mem_setOf_eq, Finset.mem_coe, F, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨hxa, hyb, hsum, hxy⟩
      refine ⟨x, by omega, j, by omega, rfl, rfl, hxy⟩
    · rintro ⟨k, hk, j', hj', rfl, rfl, rfl⟩
      omega
  rw [hset, Set.ncard_coe_finset]
  have hdisj : Set.PairwiseDisjoint (Finset.range (m + 1) : Set ℕ)
      (fun k => (Finset.range (a + b + 1 - 2 * k)).image fun j => (k, j, k)) := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p h1 h2
    rcases Finset.mem_image.mp h1 with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨j₂, _, hEq⟩
    exact hne (Prod.mk.inj hEq).1.symm
  rw [Finset.card_biUnion hdisj]
  have hcard_each : ∀ k ∈ Finset.range (m + 1),
      ((Finset.range (a + b + 1 - 2 * k)).image fun j => (k, j, k)).card = a + b + 1 - 2 * k := by
    intro k _
    rw [Finset.card_image_of_injective _ (fun j₁ j₂ h => (Prod.mk.inj (Prod.mk.inj h).2).1),
      Finset.card_range]
  rw [Finset.sum_congr rfl hcard_each]
  have hadd : (∑ k ∈ Finset.range (m + 1), (a + b + 1 - 2 * k)) +
      ∑ k ∈ Finset.range (m + 1), 2 * k =
      ∑ _ ∈ Finset.range (m + 1), (a + b + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    omega
  have hsum_k : ∑ k ∈ Finset.range (m + 1), 2 * k = m * (m + 1) := by
    rw [← Finset.mul_sum, mul_comm, Finset.sum_range_id_mul_two (m + 1)]
    simp [mul_comm]
  have hsum_const : ∑ _ ∈ Finset.range (m + 1), (a + b + 1) = (m + 1) * (a + b + 1) := by
    simp
  rw [hsum_k, hsum_const] at hadd
  have hmul : (m + 1) * (a + b + 1) = (a + 1) * (b + 1) + m * (m + 1) := by
    rcases le_total a b with hab | hba
    · have hm : m = a := min_eq_left hab
      rw [hm]; ring
    · have hm : m = b := min_eq_right hba
      rw [hm]; ring
  omega
