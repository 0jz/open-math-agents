import OMAStatements.S_arxiv_2602_11999
import Mathlib

namespace OMA.S_arxiv_2602_11999

open MeasureTheory

private lemma integral_swap_neg {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (ν1 : Measure X) (ν2 : Measure Y) [SFinite ν1] [SFinite ν2]
    (f : X × Y → ℝ) (g : Y × X → ℝ) (hfg : ∀ z, f z = -g z.swap) :
    (∫ z, f z ∂ν1.prod ν2) = -(∫ z, g z ∂ν2.prod ν1) := by
  have h1 : (∫ z, f z ∂ν1.prod ν2) = -(∫ z, g z.swap ∂ν1.prod ν2) := by
    simp_rw [hfg, integral_neg]
  rw [h1, integral_prod_swap]

private lemma pairing_antisymm {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ1 μ1' : Measure X) (μ2 μ2' : Measure Y)
    [IsProbabilityMeasure μ1] [IsProbabilityMeasure μ1']
    [IsProbabilityMeasure μ2] [IsProbabilityMeasure μ2']
    (f : X × Y → ℝ) (g : Y × X → ℝ) (hfg : ∀ z, f z = -g z.swap) :
    differencePairing μ1 μ1' μ2 μ2' f = -differencePairing μ2 μ2' μ1 μ1' g := by
  unfold differencePairing
  rw [integral_swap_neg μ1 μ2 f g hfg, integral_swap_neg μ1 μ2' f g hfg,
    integral_swap_neg μ1' μ2 f g hfg, integral_swap_neg μ1' μ2' f g hfg]
  ring

private theorem main_proof : ∀ (I : Type) [Fintype I] (X : I → Type) [∀ i, MeasurableSpace (X i)]
    (μ μ' : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (μ' i)] (k : ∀ i j, X i × X j → ℝ),
    (∀ i j z, k i j z = -k j i z.swap) →
    (∀ i j, Integrable (k i j) ((μ i).prod (μ j)) ∧
      Integrable (k i j) ((μ i).prod (μ' j)) ∧
      Integrable (k i j) ((μ' i).prod (μ j)) ∧
      Integrable (k i j) ((μ' i).prod (μ' j))) →
    (∑ i, ∑ j, differencePairing (μ i) (μ' i) (μ j) (μ' j) (k i j)) = 0 := by
  intro I _ X _ μ μ' _ _ k hanti _
  let a : I → I → ℝ := fun i j => differencePairing (μ i) (μ' i) (μ j) (μ' j) (k i j)
  have ha : ∀ i j, a i j = -a j i := fun i j =>
    pairing_antisymm (μ i) (μ' i) (μ j) (μ' j) (k i j) (k j i) (hanti i j)
  have hS : (∑ i : I, ∑ j : I, a i j) = -(∑ i : I, ∑ j : I, a i j) := by
    calc (∑ i : I, ∑ j : I, a i j)
        = ∑ i : I, ∑ j : I, (-a j i) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ha i j
      _ = -(∑ i : I, ∑ j : I, a j i) := by simp only [Finset.sum_neg_distrib]
      _ = -(∑ j : I, ∑ i : I, a j i) := by rw [Finset.sum_comm]
  linarith

end OMA.S_arxiv_2602_11999

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_11999.main := OMA.S_arxiv_2602_11999.main_proof
