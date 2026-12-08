import OMAStatements.S_arxiv_1806_05168

open OMA.S_arxiv_1806_05168

namespace OMA.P_arxiv_1806_05168

theorem merge_low {W T : Type*} [AddCommGroup W] [AddCommGroup T]
    (s : W →+ W) (ν : T →+ T) (m : Labels W →+ T)
    (hm : ∀ x, ν (m x) = m (lowerOne s x)) (x : TwoLabels W) :
    m (merge (lowerTwo s x)) = ν (m (merge x)) + m (turnerMerge x) + m (turnerMerge x) := by
  rw [hm, ← map_add, ← map_add]
  congr 1
  obtain ⟨⟨a, b⟩, ⟨c, e⟩⟩ := x
  simp only [merge, lowerTwo, lowerOne, turnerMerge, Prod.mk_add_mk, map_add, add_zero]
  refine Prod.ext ?_ ?_ <;> simp only <;> abel

theorem split_low {W T : Type*} [AddCommGroup W] [AddCommGroup T]
    (s : W →+ W) (ν : T →+ T) (d : TwoLabels W →+ T)
    (hd : ∀ y, ν (d y) = d (lowerTwo s y)) (y : Labels W) :
    d (split (lowerOne s y)) = ν (d (split y)) - d (turnerSplit y) - d (turnerSplit y) := by
  rw [hd, ← map_sub, ← map_sub]
  congr 1
  obtain ⟨p, q⟩ := y
  simp only [split, lowerTwo, lowerOne, turnerSplit, map_zero, zero_add]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> simp <;> abel

end OMA.P_arxiv_1806_05168

theorem OMA.solution : type_of% @OMA.S_arxiv_1806_05168.main := by
  intro I W T _ _ _ s ν m d hm hd x y B h
  have h1 : ∀ i, m i (merge (lowerTwo (s i) (x i))) =
      ν (m i (merge (x i))) + m i (turnerMerge (x i)) + m i (turnerMerge (x i)) :=
    fun i => OMA.P_arxiv_1806_05168.merge_low (s i) ν (m i) (hm i) (x i)
  have h2 : ∀ i, d i (split (lowerOne (s i) (y i))) =
      ν (d i (split (y i))) - d i (turnerSplit (y i)) - d i (turnerSplit (y i)) :=
    fun i => OMA.P_arxiv_1806_05168.split_low (s i) ν (d i) (hd i) (y i)
  have hν : ν (differential m d x y) = ν B + ν B := by rw [h, map_add]
  unfold differential at hν ⊢
  rw [map_add, map_sum, map_sum] at hν
  refine ⟨ν B + (∑ i, m i (turnerMerge (x i))) - ∑ i, d i (turnerSplit (y i)),
    ν B - ∑ i, d i (turnerSplit (y i)), ?_, ?_⟩
  · simp only [h1, h2, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [← sub_eq_zero]
    have : (∑ i, ν (m i (merge (x i)))) = ν B + ν B - ∑ i, ν (d i (split (y i))) := by
      rw [← hν]; abel
    rw [this]; abel
  · abel
