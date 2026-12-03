import OMAStatements.S_arxiv_2608_28484
import Mathlib

namespace OMA.S_arxiv_2608_28484

private lemma main_proof : ∀ (ι R : Type) [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (E : ι → ι → Type) [∀ i j, Fintype (E i j)] (w : ∀ i j, E i j → R),
    (∑ m : (Σ σ : Equiv.Perm ι, ∀ j, E (σ j) j), ∏ j, w (m.1 j) j (m.2 j)) =
      Matrix.permanent (fun i j => ∑ e, w i j e : Matrix ι ι R) := by
  intro ι R _ _ _ E _ w
  rw [Fintype.sum_sigma]
  unfold Matrix.permanent
  refine Finset.sum_congr rfl fun σ _ => ?_
  symm
  exact Fintype.prod_sum (fun j e => w (σ j) j e)

end OMA.S_arxiv_2608_28484

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_28484.main := OMA.S_arxiv_2608_28484.main_proof
