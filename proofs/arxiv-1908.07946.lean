import OMAStatements.S_arxiv_1908_07946
import Mathlib

namespace OMA
open OMA.S_arxiv_1908_07946

private lemma expandL {X : Type*} (a : X →₀ ℚ) {s : Finset X} (h : a.support ⊆ s) : l1 a = ∑ i ∈ s, |a i| :=
  a.sum_of_support_subset h _ (by simp)
private lemma triL {X : Type*} (a b : X →₀ ℚ) : l1 (a+b) ≤ l1 a + l1 b := by
  classical
  rw [expandL (a+b) Finsupp.support_add, expandL a (Finset.subset_union_left (s₂ := b.support)), expandL b (Finset.subset_union_right (s₁ := a.support)), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => abs_add_le (a i) (b i)
private lemma scaleL {X : Type*} (q : ℚ) (a : X →₀ ℚ) : l1 (q • a) = |q| * l1 a := by
  classical
  have hs : (q • a).support ⊆ a.support := by
    intro i hi
    contrapose! hi
    simp_all [Finsupp.notMem_support_iff]
  rw [expandL _ hs, l1, Finsupp.sum, Finset.mul_sum]
  simp [abs_mul]
private lemma insertL {X : Type*} (i : X) (q : ℚ) (f : X →₀ ℚ) (h : i ∉ f.support) : l1 (Finsupp.single i q + f) = |q| + l1 f := by
  classical
  have hs : (Finsupp.single i q + f).support ⊆ insert i f.support := by
    intro j hj
    contrapose! hj
    simp only [Finset.mem_insert, not_or] at hj
    simp [Finsupp.notMem_support_iff, Finsupp.single_eq_of_ne hj.1, Finsupp.notMem_support_iff.mp hj.2]
  rw [expandL _ hs, Finset.sum_insert h]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp h, add_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  simp [Finsupp.single_eq_of_ne (show j ≠ i by rintro rfl; contradiction)]
end OMA

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_07946.main := by
  classical
  intro G X Y _ _ _ R S hR hS φ heq
  let K : ℚ := ∑ r ∈ R, OMA.S_arxiv_1908_07946.l1 (φ (Finsupp.single r 1))
  have hn (v : Y →₀ ℚ) : 0 ≤ OMA.S_arxiv_1908_07946.l1 v := by
    rw [OMA.expandL v (Finset.Subset.rfl)]
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hk : 0 ≤ K := Finset.sum_nonneg fun _ _ => hn _
  have hb (i : X) : OMA.S_arxiv_1908_07946.l1 (φ (Finsupp.single i 1)) ≤ K := by
    obtain ⟨r, hr, g, rfl⟩ := hR i
    have he := heq g (Finsupp.single r 1)
    rw [Finsupp.equivMapDomain_single] at he
    change φ (Finsupp.single (g • r) 1) = _ at he
    rw [he]
    have hs := Finset.single_le_sum (f := fun r => OMA.S_arxiv_1908_07946.l1 (φ (Finsupp.single r 1))) (fun _ _ => hn _) hr
    simpa [K, OMA.S_arxiv_1908_07946.l1, Finsupp.sum_equivMapDomain] using hs
  refine ⟨K+1, by linarith, ?_⟩
  intro v
  induction v using Finsupp.induction with
  | zero => simp [OMA.S_arxiv_1908_07946.l1]
  | single_add i q f hi hq ih =>
    have he : Finsupp.single i q = q • (Finsupp.single i 1 : X →₀ ℚ) := by simp [Finsupp.smul_single]
    calc
      OMA.S_arxiv_1908_07946.l1 (φ (Finsupp.single i q + f)) = OMA.S_arxiv_1908_07946.l1 (φ (Finsupp.single i q) + φ f) := by rw [map_add]
      _ ≤ OMA.S_arxiv_1908_07946.l1 (φ (Finsupp.single i q)) + OMA.S_arxiv_1908_07946.l1 (φ f) := OMA.triL _ _
      _ ≤ |q| * K + (K+1) * OMA.S_arxiv_1908_07946.l1 f := by
        rw [he, map_smul, OMA.scaleL]
        exact add_le_add (mul_le_mul_of_nonneg_left (hb i) (abs_nonneg _)) ih
      _ ≤ (K+1) * OMA.S_arxiv_1908_07946.l1 (Finsupp.single i q + f) := by
        rw [OMA.insertL _ _ _ hi]
        grind
