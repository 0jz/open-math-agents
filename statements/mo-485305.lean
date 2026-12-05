import Mathlib

/-!
# Questions about dense injective curves in the plane

Source: https://mathoverflow.net/questions/485305
Credit: @bufoproover

Fix a differentiability order r in {0, 1, 2, …, ∞, ω}. Order 0 means
continuity, ∞ means smoothness, and ω means real analyticity. In
`WithTop ENat`, the inner top represents ∞ and the outer top represents ω.
A map from ℝ to the Euclidean plane is COD at order r if it is C^r,
injective, and has dense range. No immersion or embedding is required.

For two COD maps f and g of the same fixed order r, the source asks:

1. Are the complements of their ranges necessarily homeomorphic, with
   the subspace topologies?
2. If Question 1 has an affirmative answer at this order, does there
   always exist a homeomorphism of the plane carrying the range of f
   onto the range of g? The homeomorphism need not match the
   parametrizations.
3. Is there always a jointly continuous map F from ℝ × [0, 1] to the
   plane such that every slice x ↦ F (x, t) is COD at order r, and the
   slices at 0 and 1 equal f and g as functions, respectively? The
   interval is closed and the domain has the product topology. No
   differentiability in t is required.

The answers may depend on r. The index q in `Fin 3` selects one question:
0 selects Question 1, 1 selects Question 2, and 2 selects Question 3.
For a fixed r and q, `main` gives the affirmative formulation of that
question. The Question 2 case takes an affirmative answer to Question 1
at the same order as a hypothesis.
-/

namespace OMA.S_mo_485305

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def COD (r : WithTop ENat) (f : ℝ → Plane) : Prop :=
  ContDiff ℝ r f ∧ Function.Injective f ∧ DenseRange f

def ComplementsHomeomorphic (r : WithTop ENat) : Prop :=
  ∀ f g : ℝ → Plane, COD r f → COD r g →
    Nonempty (↥((Set.range f)ᶜ) ≃ₜ ↥((Set.range g)ᶜ))

def AmbientHomeomorphismQuestion (r : WithTop ENat) : Prop :=
  ComplementsHomeomorphic r →
    ∀ f g : ℝ → Plane, COD r f → COD r g →
      ∃ h : Plane ≃ₜ Plane, Set.image (fun p => h p) (Set.range f) = Set.range g

def HasCODFamilies (r : WithTop ENat) : Prop :=
  ∀ f g : ℝ → Plane, COD r f → COD r g →
    ∃ F : ℝ × ↥unitInterval → Plane,
      Continuous F ∧
      (∀ t : ↥unitInterval, COD r (fun x => F (x, t))) ∧
      (fun x => F (x, 0)) = f ∧
      (fun x => F (x, 1)) = g

def Question (r : WithTop ENat) (q : Fin 3) : Prop :=
  match q.val with
  | 0 => ComplementsHomeomorphic r
  | 1 => AmbientHomeomorphismQuestion r
  | _ => HasCODFamilies r

variable (r : WithTop ENat) (q : Fin 3)

theorem main : Question r q := by
  sorry

end OMA.S_mo_485305
