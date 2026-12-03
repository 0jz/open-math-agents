import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# When is the essential extension commutes with colimits(or push forward)

Source: https://mathoverflow.net/questions/8865

Let $R$ be a hereditary ring, expressed by projectivity of every left ideal.
We use left modules. Applying the result to the opposite ring gives the
right-module version.
Write $j : R \to E(R)$ for an injective hull of the regular module and
$i : R^I \to E(R)^I$ for the coordinatewise map. For any index type $I$
and any surjection $p : R^I \to M$, form the pushout as
$N = E(R)^I / i(\ker p)$. Its two maps are the quotient projection from
$E(R)^I$ and the map $f : M \to N$ sending $p(x)$ to the class of $i(x)$.

The pushout realizes an injective hull of $M$ via $f$ exactly when every
$e$ outside $i(R^I)$ has a scalar multiple $re = i(x)$ with $p(x) \ne 0$.
If $i$ is essential as in the post, injectivity of $\ker p$ is a sufficient
additional condition. The criterion applies to arbitrary index types.
-/

namespace OMA.S_mo_8865

open scoped Quotient

universe u v w z

variable {R A B M : Type*} [Ring R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup M] [Module R M]

/-- An injection whose image meets every nonzero cyclic submodule nontrivially. -/
def EssentialEmbedding (f : A →ₗ[R] B) : Prop :=
  Function.Injective f ∧ ∀ b : B, b ≠ 0 → ∃ (r : R) (a : A), r • b = f a ∧ a ≠ 0

/-- An injective hull is an essential embedding into an injective module. -/
def IsInjectiveHull (f : A →ₗ[R] B) : Prop :=
  EssentialEmbedding f ∧ Module.Injective R B

/-- The quotient model of the pushout of `i` and a surjection `p`. -/
abbrev PushoutModule (i : A →ₗ[R] B) (p : A →ₗ[R] M) :=
  B ⧸ (LinearMap.ker p).map i

/-- The map from the target of `p` into the quotient model of the pushout. -/
noncomputable def pushoutInclusion (i : A →ₗ[R] B) (p : A →ₗ[R] M)
    (hp : Function.Surjective p) : M →ₗ[R] PushoutModule i p :=
  ((LinearMap.ker p).mapQ ((LinearMap.ker p).map i) i
    (fun _ hx ↦ Submodule.mem_map_of_mem hx)).comp
      (p.quotKerEquivOfSurjective hp).symm.toLinearMap

/-- A criterion and a sufficient condition for the pushout to be an injective hull. -/
theorem main :
    ∀ {R : Type u} [Ring R], (∀ J : Ideal R, Module.Projective R J) →
    ∀ {I : Type v} {E : Type w} [AddCommGroup E] [Module R E]
      (j : R →ₗ[R] E), IsInjectiveHull j →
    ∀ {M : Type z} [AddCommGroup M] [Module R M]
      (p : (I → R) →ₗ[R] M) (hp : Function.Surjective p),
      let i := j.compLeft I
      let f := pushoutInclusion i p hp
      (IsInjectiveHull f ↔
        ∀ e : I → E, e ∉ LinearMap.range i →
          ∃ (r : R) (x : I → R), r • e = i x ∧ p x ≠ 0) ∧
      (EssentialEmbedding i → Module.Injective R (LinearMap.ker p) → IsInjectiveHull f) := by
  sorry

end OMA.S_mo_8865
