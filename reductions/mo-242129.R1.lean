import OMAStatements.S_mo_242129

/-!
The complete bipartite and clique limits use different extremal arguments.
The rank-one density identity also gives the monomial example by a single
one-dimensional integral at each vertex.
-/

namespace OMA.R_mo_242129_R1

open Filter MeasureTheory OMA.S_mo_242129
open scoped BigOperators ENNReal Topology

def H1 : Prop := ∀ W : Kernel, IsGraphon W → ∀ omitMatching : Bool,
  Tendsto (fun n : ℕ => (bipartiteDensity omitMatching W n) ^
    (1 / (n : ℝ) ^ 2)) atTop (𝓝 (essSup W (unitLaw.prod unitLaw)))

def H2 : Prop := ∀ W : Kernel, IsGraphon W →
  (∃ δ : ℝ, 0 < δ ∧ ∀ᵐ z ∂(unitLaw.prod unitLaw), δ ≤ W z) →
  Tendsto (fun n : ℕ => Real.log (density (⊤ : SimpleGraph (Fin n)) W) /
    (n.choose 2 : ℝ)) atTop (𝓝 (cliqueEnergy W))

def H3 : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (f : ℝ → ℝ),
  Measurable f → (∀ x ∈ Set.Icc (0 : ℝ) 1, f x ∈ Set.Icc 0 1) →
  density G (fun z => f z.1 * f z.2) =
    ∏ v : Fin n, ∫ x, (f x) ^ Nat.card (G.neighborSet v) ∂unitLaw

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_242129.main := by
  intro bipartite clique rankOne
  refine ⟨fun W hW => ⟨bipartite W hW, clique W hW⟩, rankOne, ?_⟩
  intro n G
  have monomial := rankOne n G id measurable_id (fun _ hx => hx)
  change density G (fun z => z.1 * z.2) =
    ∏ v : Fin n, ∫ x, x ^ Nat.card (G.neighborSet v) ∂unitLaw at monomial
  rw [monomial]
  apply Finset.prod_congr rfl
  intro v _
  dsimp [unitLaw, id]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_pow]
  simp [zero_pow (Nat.succ_ne_zero _), Nat.cast_succ]

end OMA.R_mo_242129_R1
