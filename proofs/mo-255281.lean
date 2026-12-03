import OMAStatements.S_mo_255281
import Mathlib

open scoped Matrix BigOperators
open Sym2

private lemma incidence_sum {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (a : Sym2 V → ℝ) (ha : ∀ v ∉ G.edgeSet, a v = 0) (i : V) :
    (G.incMatrix ℝ *ᵥ a) i = ∑ j, a s(i,j) := by
  classical
  let N : Finset V := Finset.univ.filter (G.Adj i)
  let T : Finset (Sym2 V) := Finset.univ.filter (fun e => e ∈ G.incidenceSet i)
  have hbij : (∑ j ∈ N, a s(i,j)) = ∑ e ∈ T, a e := by
    apply Finset.sum_bij (fun j _ => s(i,j))
    · intro j hj
      simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (G.mem_incidenceSet i j).2 hj
    · intro j₁ hj₁ j₂ hj₂ heq
      grind
    · intro e he
      have hin := (Finset.mem_filter.mp he).2
      induction e using Sym2.inductionOn with
      | _ x y =>
        have hm : i ∈ s(x,y) := hin.2
        rcases Sym2.mem_iff.mp hm with h | h
        · subst i
          refine ⟨y, ?_, rfl⟩
          simpa [N] using (G.mem_incidenceSet x y).1 hin
        · subst i
          rw [Sym2.eq_swap (a := x) (b := y)] at hin ⊢
          refine ⟨x, ?_, rfl⟩
          simpa [N] using (G.mem_incidenceSet y x).1 hin
    · intro j hj
      rfl
  have htotal : (∑ j, a s(i,j)) = ∑ j ∈ N, a s(i,j) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j hjN hjnot
    apply ha
    intro he
    apply hjnot
    simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
    exact G.mem_edgeSet.mp he
  have hmatrix : (G.incMatrix ℝ *ᵥ a) i = ∑ e ∈ T, a e := by
    change (∑ e, G.incMatrix ℝ i e * a e) = _
    rw [show T = Finset.univ.filter (fun e => e ∈ G.incidenceSet i) from rfl, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : e ∈ G.incidenceSet i <;> simp [SimpleGraph.incMatrix, h]
  rw [hmatrix, ← hbij, ← htotal]

theorem OMA.solution : type_of% @OMA.S_mo_255281.main := by
  classical
  intro V hV hD G hA
  let f : {a : Sym2 V → ℝ // (∀ v ∉ G.edgeSet, a v = 0) ∧ G.incMatrix ℝ *ᵥ a = 0} →
      {b : V → V → ℝ // (∀ i j, b i j = b j i) ∧
        (∀ i j, ¬ G.Adj i j → b i j = 0) ∧
        (∀ i, ∑ j, b i j = 0) ∧ (∀ j, ∑ i, b i j = 0)} := by
    intro a
    have hrow (i : V) : (∑ j, a.1 s(i,j)) = 0 := by
      rw [← incidence_sum G a.1 a.2.1 i]
      exact congrFun a.2.2 i
    refine ⟨fun i j => a.1 s(i,j), ?_, ?_, hrow, ?_⟩
    · intro i j
      grind
    · intro i j hij
      exact a.2.1 _ (fun hs => hij (G.mem_edgeSet.mp hs))
    · intro j
      convert hrow j using 1
      apply Finset.sum_congr rfl
      intro i _
      rw [Sym2.eq_swap]
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      apply Subtype.ext
      funext e
      induction e using Sym2.inductionOn with
      | _ i j =>
          have h := congrFun (congrArg Subtype.val hab) i
          exact congrFun h j
    · intro b
      let a : Sym2 V → ℝ := Sym2.lift ⟨b.1, b.2.1⟩
      have ha : ∀ v ∉ G.edgeSet, a v = 0 := by
        intro e
        induction e using Sym2.inductionOn with
        | _ i j =>
          intro he
          exact b.2.2.1 i j (fun hij => he (G.mem_edgeSet.mpr hij))
      have hzero : G.incMatrix ℝ *ᵥ a = 0 := by
        funext i
        rw [incidence_sum G a ha]
        exact b.2.2.2.1 i
      exact ⟨⟨a, ha, hzero⟩, Subtype.ext rfl⟩
  exact ⟨Equiv.ofBijective f hf, fun _ _ _ => rfl⟩
