import FormalConjectures.Wikipedia.Mandelbrot

-- Reduction Mandelbrot.volume_frontier_mandelbrotSet_eq_zero.R1 of the zero-area Mandelbrot boundary conjecture
-- Credit: @green-notes
-- Combines density of hyperbolicity (H1), Fatou's theorem that hyperbolic parameters lie in the Mandelbrot set (H2, a known 1919 theorem), and zero area of the boundary of the hyperbolic locus (H3), proving Mandelbrot = closure(hyperbolic locus) and frontier(closure S) subset frontier S.

namespace OMA.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R1

open Topology Set Filter Bornology Metric MeasureTheory

private lemma continuous_orbit (k : ℕ) :
    Continuous (fun c : ℂ => (fun z : ℂ => z ^ 2 + c)^[k] 0) := by
  induction k with
  | zero =>
    simpa using continuous_const
  | succ k ih =>
    have hfun : (fun c : ℂ => (fun z : ℂ => z ^ 2 + c)^[k + 1] 0) =
        fun c : ℂ => ((fun z : ℂ => z ^ 2 + c)^[k] 0) ^ 2 + c := by
      funext c
      exact Function.iterate_succ_apply' (fun z : ℂ => z ^ 2 + c) k 0
    rw [hfun]
    exact (ih.pow 2).add continuous_id

private lemma isClosed_mandelbrotSet : IsClosed Mandelbrot.mandelbrotSet := by
  rw [Mandelbrot.mandelbrotSet_eq]
  have heq : {c : ℂ | ∀ k, ‖(fun z : ℂ => z ^ 2 + c)^[k] 0‖ ≤ 2} =
      ⋂ k : ℕ, (fun c : ℂ => ‖(fun z : ℂ => z ^ 2 + c)^[k] 0‖) ⁻¹' Set.Iic (2 : ℝ) := by
    ext c
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_Iic]
  rw [heq]
  refine isClosed_iInter fun k => ?_
  exact isClosed_Iic.preimage (continuous_norm.comp (continuous_orbit k))

def H1 : Prop :=
  Mandelbrot.mandelbrotSet ⊆
    closure {c : ℂ | ∃ m z, Mandelbrot.IsAttractingCycle (fun w ↦ w ^ 2 + c) m z}

def H2 : Prop :=
  ∀ c : ℂ, (∃ m z, Mandelbrot.IsAttractingCycle (fun w ↦ w ^ 2 + c) m z) →
    c ∈ Mandelbrot.mandelbrotSet

def H3 : Prop :=
  MeasureTheory.volume
    (frontier {c : ℂ | ∃ m z, Mandelbrot.IsAttractingCycle (fun w ↦ w ^ 2 + c) m z}) = 0

theorem main : H1 → H2 → H3 → type_of% @Mandelbrot.volume_frontier_mandelbrotSet_eq_zero := by
  intro h1 h2 h3
  let S : Set ℂ := {c : ℂ | ∃ m z, Mandelbrot.IsAttractingCycle (fun w ↦ w ^ 2 + c) m z}
  have hsub : S ⊆ Mandelbrot.mandelbrotSet := fun c hc => h2 c hc
  have hclos : closure S ⊆ Mandelbrot.mandelbrotSet :=
    isClosed_mandelbrotSet.closure_subset_iff.mpr hsub
  have heq : Mandelbrot.mandelbrotSet = closure S :=
    Set.Subset.antisymm h1 hclos
  have hfront : frontier Mandelbrot.mandelbrotSet ⊆ frontier S := by
    rw [heq]
    intro x hx
    change x ∈ closure (closure S) \ interior (closure S) at hx
    rw [closure_closure] at hx
    exact ⟨hx.1, fun hix => hx.2 (interior_mono subset_closure hix)⟩
  exact MeasureTheory.measure_mono_null hfront h3

end OMA.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R1
