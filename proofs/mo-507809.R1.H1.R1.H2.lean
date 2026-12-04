import OMAReductions.R_mo_507809_R1_H1_R1
import Mathlib

/-!
Step `mo-507809.R1.H1.R1.H2`.
MO 507809 asks whether every positive odd integer occurs in the Collatz-style layers
`layer 0 = {1}` and `layer (n + 1) = (layer n).image (fun x => (3 * x + 1).divMaxPow 2) ∪
(layer n).image (fun x => (3 * x + 3).divMaxPow 2)`. This step only needs five concrete odd
numbers to occur somewhere. Iterating the layer map gives `57 ∈ layer 17`, `43 ∈ layer 18`,
`65 ∈ layer 19`, `49 ∈ layer 20` and `37 ∈ layer 21`; every layer up to index `21` has at most
`522` elements, so each membership is a literal `Finset` computation discharged by `decide`.
-/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_mo_507809_R1_H1_R1.H2 := by
  exact ⟨⟨21, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩⟩
