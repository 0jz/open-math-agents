import OMAStatements.S_arxiv_1804_10183
import Mathlib

open MeasureTheory ProbabilityTheory Set

namespace OMA.S_arxiv_1804_10183

/-- The law of any finite injectively-indexed subvector of an i.i.d. sequence is the product law. -/
lemma law_eq {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x : ℕ → Ω → ℤ) (hm : ∀ i, Measurable (x i)) (hind : iIndepFun x μ)
    (hid : ∀ i, IdentDistrib (x i) (x 0) μ μ) (m : ℕ) (σ : Fin m → ℕ)
    (hσ : Function.Injective σ) :
    μ.map (fun ω (i : Fin m) => x (σ i) ω) = Measure.pi (fun _ : Fin m => μ.map (x 0)) := by
  have h1 : iIndepFun (fun i : Fin m => x (σ i)) μ := hind.precomp hσ
  have h2 := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hm (σ i)).aemeasurable)).1 h1
  rw [h2]
  congr 1
  funext i
  exact (hid (σ i)).map_eq

/-- Events depending on two injectively-indexed subvectors of the same length through the same
set have the same probability. -/
lemma meas_eq {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x : ℕ → Ω → ℤ) (hm : ∀ i, Measurable (x i)) (hind : iIndepFun x μ)
    (hid : ∀ i, IdentDistrib (x i) (x 0) μ μ) (m : ℕ) (S : Set (Fin m → ℤ))
    (σ τ : Fin m → ℕ) (hσ : Function.Injective σ) (hτ : Function.Injective τ) :
    μ {ω | (fun i : Fin m => x (σ i) ω) ∈ S} = μ {ω | (fun i : Fin m => x (τ i) ω) ∈ S} := by
  have hS : MeasurableSet S := S.to_countable.measurableSet
  have hmσ : Measurable (fun ω (i : Fin m) => x (σ i) ω) :=
    measurable_pi_lambda _ (fun i => hm (σ i))
  have hmτ : Measurable (fun ω (i : Fin m) => x (τ i) ω) :=
    measurable_pi_lambda _ (fun i => hm (τ i))
  have e1 : μ {ω | (fun i : Fin m => x (σ i) ω) ∈ S}
      = μ.map (fun ω (i : Fin m) => x (σ i) ω) S := (Measure.map_apply hmσ hS).symm
  have e2 : μ {ω | (fun i : Fin m => x (τ i) ω) ∈ S}
      = μ.map (fun ω (i : Fin m) => x (τ i) ω) S := (Measure.map_apply hmτ hS).symm
  rw [e1, e2, law_eq μ x hm hind hid m σ hσ, law_eq μ x hm hind hid m τ hτ]

end OMA.S_arxiv_1804_10183

open OMA.S_arxiv_1804_10183 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1804_10183.main := by
  intro Ω _ μ _ x hm hind hid j n hjn
  intro record survives firstLadderAfter lastLadder
  have hrs : μ record = μ survives :=
    meas_eq μ x hm hind hid j {a : Fin j → ℤ | ∀ k : Fin j, 0 ≤ prefixSum a k}
      (fun i => i.rev.val) (fun i => i.val)
      (fun a b h => Fin.rev_injective (Fin.ext h)) (fun a b h => Fin.ext h)
  refine ⟨?_, by rw [hrs]⟩
  have hB : μ {ω : Ω | ∀ k : Fin (n - j),
      prefixSum (fun i : Fin (n - j) => x (j + i.val) ω) k < 0} = μ firstLadderAfter :=
    meas_eq μ x hm hind hid (n - j) {a : Fin (n - j) → ℤ | ∀ k : Fin (n - j), prefixSum a k < 0}
      (fun i => j + i.val) (fun i => i.val)
      (fun a b h => Fin.ext (by simpa using h)) (fun a b h => Fin.ext h)
  rw [← hB]
  have hdisj : Disjoint (Finset.range j) (Finset.Ico j n) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    rw [Finset.mem_range] at ha
    rw [Finset.mem_Ico] at hb
    omega
  have hindep := hind.indepFun_finset (Finset.range j) (Finset.Ico j n) hdisj hm
  have hφ : Measurable (fun (g : (Finset.range j) → ℤ) (i : Fin j) =>
      g ⟨i.rev.val, Finset.mem_range.2 i.rev.isLt⟩) :=
    measurable_pi_lambda _ (fun i => measurable_pi_apply _)
  have hψ : Measurable (fun (g : (Finset.Ico j n) → ℤ) (i : Fin (n - j)) =>
      g ⟨j + i.val, Finset.mem_Ico.2 ⟨Nat.le_add_right _ _, by have := i.isLt; omega⟩⟩) :=
    measurable_pi_lambda _ (fun i => measurable_pi_apply _)
  have hcomp := hindep.comp hφ hψ
  exact hcomp.measure_inter_preimage_eq_mul
    {a : Fin j → ℤ | ∀ k : Fin j, 0 ≤ prefixSum a k}
    {a : Fin (n - j) → ℤ | ∀ k : Fin (n - j), prefixSum a k < 0}
    (Set.to_countable _).measurableSet (Set.to_countable _).measurableSet
