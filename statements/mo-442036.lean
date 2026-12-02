import Mathlib
/-! # Intersection of Stein opens admits a Stein neighborhood basis?
https://mathoverflow.net/questions/442036

We use the analytic-polyhedron exhaustion characterization for domains in a Stein
manifold. An open analytic polyhedron has compact closure and is cut out on a
neighborhood of its closure by finitely many strict holomorphic inequalities.
-/
namespace OMA.S_mo_442036
open Set Topology
open scoped Manifold ContDiff
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace X] [ChartedSpace E X]
def Poly (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Type*} [TopologicalSpace X] [ChartedSpace E X] (P : Set X) : Prop := IsOpen P ∧ IsCompact (closure P) ∧ ∃ W : Set X, IsOpen W ∧ closure P ⊆ W ∧ ∃ F : Finset (X → ℂ), (∀ f ∈ F, ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ,ℂ) ω f W) ∧ P = {x ∈ W | ∀ f ∈ F, ‖f x‖ < 1}
def SteinOpen (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Type*} [TopologicalSpace X] [ChartedSpace E X] (U : Set X) : Prop := IsOpen U ∧ ∀ L : Set X, IsCompact L → L ⊆ U → ∃ P : Set X, Poly E P ∧ L ⊆ P ∧ closure P ⊆ U
def SteinAmbient (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Type*} [TopologicalSpace X] [ChartedSpace E X] : Prop := ∃ n : ℕ, ∃ f : X → (Fin n → ℂ), Topology.IsClosedEmbedding f ∧ ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,(Fin n → ℂ)) ω f ∧ ∀ x, Function.Injective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,(Fin n → ℂ)) f x)
theorem main : ∀ (E X : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ω X], SteinAmbient (X := X) E → SteinOpen E (univ : Set X) → ∀ K : Set X, IsCompact K → (∃ F : Set (Set X), (∀ U ∈ F, SteinOpen E U) ∧ K = ⋂₀ F) → ∀ O : Set X, IsOpen O → K ⊆ O → ∃ V : Set X, SteinOpen E V ∧ K ⊆ V ∧ V ⊆ O := by sorry
end OMA.S_mo_442036
