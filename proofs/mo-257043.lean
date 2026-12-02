import OMAStatements.S_mo_257043
import Mathlib

theorem OMA.W231.sumsupp {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (xs : Fin n → ℝ)
    (v : Fin n → ℝ) (hv : ∀ i, xs i = 0 → v i = 0) (r : Fin m) :
    (∑ i : OMA.S_mo_257043.supp xs, v i • OMA.S_mo_257043.cols A xs i) r = A.mulVec v r := by
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, OMA.S_mo_257043.cols, Matrix.mulVec, dotProduct]
  rw [Finset.sum_coe_sort (OMA.S_mo_257043.supp xs) (fun j => v j * A r j)]
  rw [Finset.sum_subset (Finset.subset_univ _)]
  · exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  · intro j _ hj
    have : xs j = 0 := by
      by_contra h
      exact hj (by simp [OMA.S_mo_257043.supp, h])
    simp [hv j this]

theorem OMA.W231.aux257043 (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) (xs : Fin n → ℝ)
    (_hmn : m < n) (_hA : ∀ r i, 0 ≤ A r i) (_hy : ∀ r, 0 ≤ y r) (hxs : ∀ i, 0 ≤ xs i)
    (hAx : A.mulVec xs = y) :
    (¬ LinearIndependent ℝ (OMA.S_mo_257043.cols A xs) →
      ∃ x : Fin n → ℝ, (∀ i, 0 ≤ x i) ∧ A.mulVec x = y ∧ x ≠ xs) ∧
    (LinearIndependent ℝ (OMA.S_mo_257043.cols A xs) →
      ((∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → A.mulVec x = y → x = xs) ↔
        (∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → A.mulVec x = y →
          OMA.S_mo_257043.dvec xs ⬝ᵥ x ≤ OMA.S_mo_257043.dvec xs ⬝ᵥ xs))) := by
  constructor
  · intro hli
    rw [Fintype.not_linearIndependent_iff] at hli
    obtain ⟨g, hg, i0, hi0⟩ := hli
    let v : Fin n → ℝ := fun i => if h : i ∈ OMA.S_mo_257043.supp xs then g ⟨i, h⟩ else 0
    have hv : ∀ i, xs i = 0 → v i = 0 := by
      intro i hi
      have : i ∉ OMA.S_mo_257043.supp xs := by simp [OMA.S_mo_257043.supp, hi]
      simp [v, this]
    have hvg : ∀ i : OMA.S_mo_257043.supp xs, v i = g i := by
      intro i
      simp [v, i.2]
    have hAv : A.mulVec v = 0 := by
      funext r
      rw [← OMA.W231.sumsupp A xs v hv r]
      have : (∑ i : OMA.S_mo_257043.supp xs, v i • OMA.S_mo_257043.cols A xs i) =
          ∑ i : OMA.S_mo_257043.supp xs, g i • OMA.S_mo_257043.cols A xs i :=
        Finset.sum_congr rfl (fun i _ => by rw [hvg i])
      rw [this, hg]
    have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ i, 0 ≤ xs i + t * v i := by
      rw [Filter.eventually_all]
      intro i
      by_cases hi : xs i = 0
      · simp [hi, hv i hi]
      · have hpos : 0 < xs i := lt_of_le_of_ne (hxs i) (Ne.symm hi)
        have hc : Filter.Tendsto (fun t : ℝ => xs i + t * v i) (nhds 0) (nhds (xs i + 0 * v i)) :=
          (continuous_const.add (continuous_id.mul continuous_const)).tendsto 0
        rw [zero_mul, add_zero] at hc
        have := hc.eventually (lt_mem_nhds hpos)
        exact (this.filter_mono nhdsWithin_le_nhds).mono (fun t ht => le_of_lt ht)
    obtain ⟨t, ht, htpos⟩ := (hev.and self_mem_nhdsWithin).exists
    have htpos' : (0:ℝ) < t := htpos
    refine ⟨xs + t • v, ?_, ?_, ?_⟩
    · intro i
      simpa using ht i
    · rw [Matrix.mulVec_add, Matrix.mulVec_smul, hAv, hAx]
      simp
    · intro h
      have h2 := congrFun h i0
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_eq_left, mul_eq_zero] at h2
      rcases h2 with h2 | h2
      · exact htpos'.ne' h2
      · rw [hvg i0] at h2
        exact hi0 h2
  · intro hli
    constructor
    · intro h x hx hAx'
      rw [h x hx hAx']
    · intro h x hx hAx'
      have h0 : OMA.S_mo_257043.dvec xs ⬝ᵥ xs = 0 := by
        simp only [dotProduct, OMA.S_mo_257043.dvec]
        apply Finset.sum_eq_zero
        intro i _
        by_cases hi : xs i = 0 <;> simp [hi]
      have h1 := h x hx hAx'
      rw [h0] at h1
      have hnn : ∀ i ∈ Finset.univ, 0 ≤ OMA.S_mo_257043.dvec xs i * x i := by
        intro i _
        simp only [OMA.S_mo_257043.dvec]
        by_cases hi : xs i = 0 <;> simp [hi, hx i]
      have hz : ∑ i, OMA.S_mo_257043.dvec xs i * x i = 0 :=
        le_antisymm h1 (Finset.sum_nonneg hnn)
      rw [Finset.sum_eq_zero_iff_of_nonneg hnn] at hz
      have hw : ∀ i, xs i = 0 → (x - xs) i = 0 := by
        intro i hi
        have := hz i (Finset.mem_univ i)
        simp only [OMA.S_mo_257043.dvec, hi, if_true, one_mul] at this
        simp [this, hi]
      have hsum : (∑ i : OMA.S_mo_257043.supp xs, (x - xs) i • OMA.S_mo_257043.cols A xs i) = 0 := by
        funext r
        rw [OMA.W231.sumsupp A xs (x - xs) hw r, Matrix.mulVec_sub, hAx', hAx]
        simp
      rw [Fintype.linearIndependent_iff] at hli
      have hall := hli (fun i => (x - xs) i) hsum
      funext i
      by_cases hi : xs i = 0
      · have := hw i hi
        simpa [sub_eq_zero] using this
      · have hmem : i ∈ OMA.S_mo_257043.supp xs := by simp [OMA.S_mo_257043.supp, hi]
        have := hall ⟨i, hmem⟩
        simpa [sub_eq_zero] using this

theorem OMA.solution : type_of% @OMA.S_mo_257043.main := OMA.W231.aux257043
