import OMAStatements.S_arxiv_2206_11111
import Mathlib

open CategoryTheory CategoryTheory.Limits Polynomial Matrix MvPolynomial
open scoped BigOperators TensorProduct

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_11111.main := by
  intro k _ n M _ _ _ N
  let R := OMA.S_arxiv_2206_11111.GroupRing k n
  have h : Module.annihilator R M ≤ Module.annihilator R N := by
    intro r hr
    rw [Module.mem_annihilator]
    intro x
    apply Subtype.ext
    exact (Module.mem_annihilator.mp hr) (x : M)
  exact ringKrullDim_le_of_surjective
    (Ideal.Quotient.factor h)
    (Ideal.Quotient.factor_surjective h)
